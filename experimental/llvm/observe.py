"""Attach target observations to one freshly generated LLVM experiment."""

import json
from pathlib import Path
import subprocess
import sys


TARGET = "x86_64-pc-linux-gnu"


def inspect(directory, symbol, stage, level):
    obj = directory / f"{stage}.{level}.o"
    subprocess.run(["clang-21", "-target", TARGET, "-Wno-override-module", f"-{level}",
                    "-c", "-fstack-size-section", directory / f"{stage}.ll", "-o", obj], check=True)
    info, = json.loads(subprocess.check_output([
        "llvm-readobj-21", "--elf-output-style=JSON", "--sections", "--symbols", "--stack-sizes", obj]))
    fn, = (s["Symbol"] for s in info["Symbols"] if s["Symbol"]["Name"]["Name"] == symbol)
    text, = (s["Section"] for s in info["Sections"] if s["Section"]["Name"]["Name"] == ".text")
    frame, = (s["Entry"] for s in info["StackSizes"] if s["Entry"]["Functions"] == [symbol])
    # For this isolated, relocation-free leaf, the ELF symbol spans just
    # the machine instructions. Leave section padding out of the report.
    if fn["Section"]["Name"] != ".text" or not 0 < fn["Value"] + fn["Size"] <= text["Size"]:
        raise ValueError("expected a single defined kernel in .text")
    start = text["Offset"] + fn["Value"]
    code = obj.read_bytes()[start:start + fn["Size"]]
    if not code or len(code) != fn["Size"]:
        raise ValueError("invalid kernel extent")
    return {"code_bytes": len(code), "code_hex": code.hex(), "reported_stack_bytes": frame["Size"]}


def observe(directory):
    report = json.loads((directory / "feedback.json").read_text())
    report["target"] = TARGET
    report["compiler"] = subprocess.check_output(["clang-21", "--version"], text=True).splitlines()[0]
    print(f"{report['file']}:{report['line']} {report['function']} -> {report['symbol']} ({TARGET})")
    for level in ("O0", "O2"):
        before, after = (inspect(directory, report["symbol"], stage, level)
                         for stage in ("source", "optimized"))
        report.setdefault("observations", {})[level] = {"source": before, "optimized": after}
        print(f"{level} code bytes {before['code_bytes']} -> {after['code_bytes']}, "
              f"reported stack bytes {before['reported_stack_bytes']} -> {after['reported_stack_bytes']}, "
              f"identical code: {before['code_hex'] == after['code_hex']}")
    (directory / "observations.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


if __name__ == "__main__":
    observe(Path(sys.argv[1]))
