"""Validate checked loads, the observable store, and the miss path."""

from ctypes import CDLL, POINTER, c_uint32, c_uint64
from pathlib import Path

HERE = Path(__file__).resolve().parent
DRIVER = ["lake", "env", "lean", "--run", HERE / "Memory.lean"]
RADIX = 2**32


def native(invoke, module):
    library = module.with_suffix(".so")
    invoke("clang-21", "-O0", "-shared", "-fPIC", module, "-o", library)
    kernel = CDLL(str(library)).kernel
    kernel.argtypes = [POINTER(c_uint32), c_uint64, c_uint32, c_uint32]
    kernel.restype = c_uint64
    for length in (0, 1, 3):
        for index in (0, 1, 2, 3, 2**31, RADIX - 1):
            expected = [0, 2**31, RADIX - 1, 222]
            data = (c_uint32 * len(expected))(*expected)
            # The old word can equal the fallback. The tag must still differ.
            fallback = 0 if length == 1 else 42
            result = kernel(data if length else None, length, index, fallback)
            answer = fallback
            if index < length:
                answer = RADIX + expected[index]
                expected[index] = 2 * expected[index] % RADIX
            if result != answer or list(data) != expected:
                raise RuntimeError(f"{module} differs at length {length}, index {index}")


def trace(invoke, cli, folder, source, limit, index):
    pool = folder / f"memory-{limit}-{index}.v"
    pool.write_text(f"""pool steps {10 + limit} cells 4 slots 0 frames 1 {{
  {source}
  draw {10 + limit};
  array a;
  push a 9;
  push a 4294967295;
  call doubleAt(a, {index}, 42);
  read a 0;
  read a 1;
  drop a;
}}
""")
    log = invoke(cli, "trace-index", pool)
    hit = index == 1
    accesses = [s for s in log.splitlines() if s.startswith(("load ", "store "))]
    expected = ["load 1"] * (2 if limit == 13 else 1) + ["store 1"] if hit else []
    spent, value, last = (limit, RADIX - 1, RADIX - 2) if hit else (4, 42, RADIX - 1)
    if (accesses != expected
            or f"ok result={value} reserved={limit} spent={spent} returned={limit - spent} "
            f"length=2 capacity=2 words=[9, {last}]" not in log
            or "read a 0 -> 9" not in log or f"read a 1 -> {last}" not in log
            or f"total host=0 free={limit - spent} work={10 + spent} burned=0" not in log):
        raise RuntimeError(log)


def check_memory(invoke, cli, tmp):
    src, out = HERE / "memory.vlib", tmp / "memory"
    original = src.read_text()
    invoke(cli, "check", src, reject="cannot prove 13 ≤ 11")
    print(invoke(*DRIVER, src, out), end="")
    invoke(cli, "check", out / "optimized.vlib")
    for stage in ("source", "optimized"):
        native(invoke, out / f"{stage}.ll")
    for index in (1, 2):
        trace(invoke, cli, out, original.replace("at_most 11", "infer"), 13, index)
        trace(invoke, cli, out, (out / "optimized.vlib").read_text(), 11, index)

    good = (out / "optimized.ll").read_text()
    for name, before, after in [
        ("boundary", "icmp ult", "icmp ule"),
        ("address", "ptr %data, i64 %index", "ptr %data, i64 0"),
        ("store", "store i32 %sum", "store i32 %old"),
        ("miss", "zext i32 %fallback", "zext i32 %x"),
        ("speculate", "  br i1", "  %unsafe = load i32, ptr %data, align 4\n  br i1"),
    ]:
        path = out / f"{name}.ll"
        path.write_text(good.replace(before, after))
        invoke("llvm-as-21", path, "-o", out / f"{name}.bc")
        invoke(*DRIVER, src, out / name, path, reject="expected canonical single-load")
        if list((out / name).glob("optimized.*")):
            raise RuntimeError(f"{name} published a rejected candidate")

    for name, change, reason in [
        ("intervening", original.replace("    load data[position] into x;",
                                        "    store data[position] 0;\n    load data[position] into x;"),
         "unexpected checked update"),
        ("tight", original.replace("at_most 11", "at_most 10"), "cannot prove 11 ≤ 10"),
    ]:
        source = out / f"{name}.vlib"
        source.write_text(change)
        invoke(*DRIVER, source, out / name, out / "optimized.ll", reject=reason)
        if list((out / name).glob("optimized.*")):
            raise RuntimeError(f"{name} published a rejected candidate")
    print("Checked update and miss agree. Unsafe loads and changed memory effects rejected.")
