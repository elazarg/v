"""Ask GVN to reuse a load across a checked store. Try forging reuse too."""

from ctypes import CDLL, POINTER, c_uint32, c_uint64
from pathlib import Path

HERE = Path(__file__).resolve().parent
DRIVER = ["lake", "env", "lean", "--run", HERE / "Alias.lean"]
MAX = 2**32 - 1


def native(invoke, path, fixed, reload):
    library = path.with_suffix(".so")
    invoke("clang-21", "-O0", "-shared", "-fPIC", path, "-o", library)
    kernel = CDLL(str(library)).kernel
    kernel.argtypes = [POINTER(c_uint32), c_uint64, c_uint32, c_uint32, c_uint32]
    kernel.restype = c_uint32
    for length in (0, 1, 3):
        for x in (0, 1, 2, 3, MAX):
            for delta in (0, 1, MAX):
                j = (x + (1 if fixed else delta)) & MAX
                expected = [MAX, 7, 12, 99]
                data = (c_uint32 * len(expected))(*expected)
                answer = 42
                if x < length and j < length:
                    old = expected[x]
                    expected[j] = (old + 1) & MAX
                    answer = expected[x] if reload else old
                result = kernel(data if length else None, length, x, delta, 42)
                if result != answer or list(data) != expected:
                    raise RuntimeError((path, length, x, delta, result, list(data)))


def check_alias(invoke, cli, tmp):
    for fixed in (True, False):
        folder = tmp / ("fixed" if fixed else "dynamic")
        folder.mkdir()
        source = (HERE / "alias.vlib").read_text()
        ir = (HERE / "alias.ll").read_text()
        if not fixed:
            source = source.replace("x + 1", "x + delta")
            ir = ir.replace("add i32 %x, 1", "add i32 %x, %delta")
        src, dst = folder / "source.vlib", folder / "candidate.vlib"
        src.write_text(source)
        before, load, after = source.rpartition("      load data[sourceIndex] into fallback;\n")
        if not load:
            raise RuntimeError("missing reload")
        dst.write_text(before + after)
        invoke(cli, "check", src, reject="cannot prove 17 ≤ 15")
        invoke(cli, "check", dst)
        raw, proposed = folder / "source.ll", folder / "gvn.ll"
        raw.write_text(ir)
        invoke("opt-21", "-S", "-passes=gvn", raw, "-o", proposed)
        # Compare canonical LLVM text before and after just the GVN pass.
        baseline = invoke("opt-21", "-S", raw, "-o", "-")
        reuse = baseline.replace("  %again = load i32, ptr %src, align 4\n  ret i32 %again",
                                 "  ret i32 %old")
        if reuse == baseline or proposed.read_text() != (reuse if fixed else baseline):
            raise RuntimeError(proposed.read_text())
        native(invoke, raw, fixed, True)
        native(invoke, proposed, fixed, not fixed)
        if fixed:
            print(invoke(*DRIVER, src, dst), end="")
        else:
            forged = folder / "forged.ll"
            forged.write_text(reuse)
            native(invoke, forged, False, False)
            invoke(*DRIVER, src, dst, reject="alias counterexample")
            # Execute the same witness as safe_iff through the ordinary V CLI.
            for lib, value, cost in [(src, 2, 17), (dst, 1, 15)]:
                pool = lib.with_suffix(".v")
                pool.write_text(f"""pool steps 23 cells 2 slots 0 frames 1 {{
  {lib.read_text().replace("at_most 15", "infer") if lib == src else lib.read_text()}
  draw 23;
  array a;
  push a 1;
  call copyNext(a, 0, 0, 1);
  read a 0;
  drop a;
}}
""")
                log = invoke(cli, "trace-index", pool)
                accesses = [s for s in log.splitlines() if s.startswith(("load ", "store "))]
                if (accesses != ["load 0", "store 0"] + (["load 0"] if lib == src else [])
                        or f"ok result={value} reserved={cost} spent={cost} returned=0" not in log
                        or "read a 0 -> 2" not in log):
                    raise RuntimeError(log)
            print("GVN kept the dynamic reload. V validation rejected forced reuse.")
