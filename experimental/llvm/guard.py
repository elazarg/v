"""Cross-check packed LLVM exits against two paths through actual V pools."""

from ctypes import CDLL, c_uint32, c_uint64
from pathlib import Path


HERE = Path(__file__).resolve().parent
DRIVER = ["lake", "env", "lean", "--run", HERE / "Guard.lean"]
RADIX = 2**32


def native(invoke, module, key, first):
    library = module.with_suffix(".so")
    invoke("clang-21", "-O0", "-shared", "-fPIC", module, "-o", library)
    kernel = CDLL(str(library)).kernel
    kernel.argtypes, kernel.restype = [c_uint32], c_uint64
    for word in {0, 1, 2**31 - 1, 2**31, RADIX - 1, key, first}:
        expected = RADIX + first if word == key else word
        if kernel(word) != expected:
            raise RuntimeError(f"{module} disagrees on exit or value at {word}")


def trace(invoke, cli, folder, source, word, limit, spent, value):
    pool = folder / f"guard-{limit}-{word}.v"
    pool.write_text(f"""pool steps {6 + limit} cells 2 slots 0 frames 1 {{
  {source}
  draw {6 + limit};
  array a;
  push a 77;
  call classify(a, {word});
  read a 0;
  drop a;
}}
""")
    log = invoke(cli, "trace", pool)
    refund = limit - spent
    if (f"ok result={value} reserved={limit} spent={spent} returned={refund} "
            "length=1 capacity=1 words=[77]" not in log
            or "read a 0 -> 77" not in log
            or f"total host=0 free={refund} work={6 + spent} burned=0" not in log):
        raise RuntimeError(log)


def check_guards(invoke, cli, tmp):
    source = HERE / "guard.vlib"
    original = source.read_text()
    invoke(cli, "check", source, reject="cannot prove 4 ≤ 3")
    for name, key in [("guard", RADIX - 1), ("equal", 5)]:
        src, out = tmp / f"{name}.vlib", tmp / name
        src.write_text(original.replace(str(RADIX - 1), str(key)))
        print(invoke(*DRIVER, src, out), end="")
        invoke(cli, "check", out / "optimized.vlib")
        for stage in ("source", "optimized"):
            native(invoke, out / f"{stage}.ll", key, 5)
        baseline = src.read_text().replace("at_most 3", "infer")
        replacement = (out / "optimized.vlib").read_text()
        for word in (key, 0):
            answer = 5 if word == key else word
            trace(invoke, cli, out, baseline, word, 4, 3 if word == key else 4, answer)
            trace(invoke, cli, out, replacement, word, 3, 3, answer)

    good = (tmp / "guard/optimized.ll").read_text()
    for name, ir, reason in [
        ("predicate", good.replace("i32 %x, -1", "i32 %x, -2"), "changed guard predicate"),
        ("value", good.replace("4294967301", "4294967302"), "changed early return"),
        ("exit", good.replace("4294967301", "8589934597"), "changed exit tag"),
        ("flagged", good.replace("zext i32", "zext nneg i32"), "expected unflagged select"),
    ]:
        path = tmp / f"{name}.ll"
        path.write_text(ir)
        invoke(*DRIVER, source, tmp / name, path, reject=reason)
        if list((tmp / name).glob("optimized.*")):
            raise RuntimeError(f"{name} published a rejected candidate")

    live = tmp / "live.vlib"
    live.write_text(original.replace("4294967295 { return 6", "0 { return 6"))
    invoke(*DRIVER, live, tmp / "live", tmp / "guard/optimized.ll", reject="expected repeated guard")
    tight = tmp / "guard-tight.vlib"
    tight.write_text(original.replace("at_most 3", "at_most 2"))
    invoke(*DRIVER, tight, tmp / "guard-tight", reject="cannot prove 3 ≤ 2")
    print("Guard exits agree. V work early 3 -> 3, fallback 4 -> 3. Invalid rewrites rejected.")
