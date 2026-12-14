"""Run from a built checkout. All generated files live in a temporary directory."""

from ctypes import CDLL, c_uint32
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from alias import check_alias
from caller import check_caller
from guard import check_guards
from memory import check_memory
from observe import observe

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CLI = ROOT / ".lake/build/bin/v"
DRIVER = ["lake", "env", "lean", "--run", HERE / "Feedback.lean"]
SOURCE = HERE / "offset.vlib"


def invoke(*args, reject=None):
    result = run(args, cwd=ROOT, text=True, capture_output=True)
    log = result.stdout + result.stderr
    if (result.returncode != 0) != (reject is not None) or (reject and reject not in log):
        raise RuntimeError(f"{args} returned {result.returncode}\n{log}")
    return log


def native(module, offset):
    library = module.with_suffix(".so")
    invoke("clang-21", "-O0", "-shared", "-fPIC", module, "-o", library)
    kernel = CDLL(str(library)).kernel
    kernel.argtypes, kernel.restype = [c_uint32], c_uint32
    for word in [0, 1, 2**31 - 1, 2**31, 2**32 - 8, 2**32 - 7, 2**32 - 1]:
        if kernel(word) != (word + offset) % 2**32:
            raise RuntimeError(f"{module.name} disagrees at input {word}")


def replay(tmp):
    invoke(CLI, "check", SOURCE, reject="cannot prove 6 ≤ 4")
    text = SOURCE.read_text()
    for name, delta, steps in [("fold", 8, 4), ("cancel", 1, 2), ("negative", 0, 4)]:
        src, out = SOURCE, tmp / name
        if name != "fold":
            src = tmp / f"{name}.vlib"
            src.write_text(text.replace("+ 8;", f"+ {delta};").replace("most 4", f"most {steps}"))
        log = invoke(*DRIVER, src, out)
        if f"replacement accepted: {steps} V steps" not in log:
            raise RuntimeError(log)
        print(log, end="")
        invoke(CLI, "check", out / "optimized.vlib")
        for stage in ["annotated", "source"]:
            invoke("llvm-as-21", out / f"{stage}.ll", "-o", out / f"{stage}.bc")
        if (out / "annotated.bc").read_bytes() != (out / "source.bc").read_bytes():
            raise RuntimeError("erasure changed assembled LLVM bitcode")
        for stage in ["annotated", "source", "optimized"]:
            native(out / f"{stage}.ll", delta - 1)

    check_caller(invoke, CLI, SOURCE, tmp / "fold")
    check_guards(invoke, CLI, tmp)
    check_memory(invoke, CLI, tmp)
    check_alias(invoke, CLI, tmp)
    report = observe(tmp / "fold")
    if (report["function"], report["source"]["v_body_steps"], report["optimized"]["v_body_steps"],
            report["steps_at_most"]) != ("offset", 6, 4, 4):
        raise RuntimeError(report)
    public = tmp / "public.vlib"
    public.write_text("export offset;\n" + text)
    invoke(*DRIVER, public, tmp / "public", reject="without imports or exports")
    good = (tmp / "fold/optimized.ll").read_text()
    for name, candidate, reason in [
        ("changed", good.replace(", 7", ", 9"), "semantic mismatch at input 0"),
        ("flag", good.replace("add i32", "add nsw i32"), "unflagged i32 add"),
        ("extra", good + "@secret = global i32 0\n", "unexpected LLVM body"),
    ]:
        path = tmp / f"{name}.ll"
        path.write_text(candidate)
        invoke(*DRIVER, SOURCE, tmp / name, path, reject=reason)
    tight = tmp / "tight.vlib"
    tight.write_text(text.replace("most 4", "most 3"))
    invoke(*DRIVER, tight, tmp / "tight", reject="cannot prove 4 ≤ 3")
    for case in ["changed", "flag", "extra", "tight"]:
        if list((tmp / case).glob("optimized.*")) or (tmp / case / "feedback.json").exists():
            raise RuntimeError(f"{case} published a rejected candidate")
    print("Native samples agree. Changed value, poison flag, extra global and tight budget rejected.")


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        replay(Path(directory))
