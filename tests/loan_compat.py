"""Measure legacy library acceptance and fixed-length array coverage.

The whole-file pass feeds each unmodified library to v check. The
declaration pass isolates top-level array functions and their dependencies.
It excludes ownership declarations and separates functions that grow buffers
or stream output, including transitive calls to such functions.

The extractor is intentionally specific to this corpus. Bodies use balanced
braces and // comments. Source outside fn declarations has no bearing on
the isolated checks. This measures elaboration, not data equivalence.
"""

import argparse
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parents[1]
FUNCTION = re.compile(r"^fn\s+(\w+)\s*\(([^)]*)\)", re.M)
REFERENCES = re.compile(r"\b(\w+)\s*\(")
CEILING = re.compile(r"steps\s+at_most\s+[^\n{]+")


@dataclass(frozen=True)
class Function:
    body: str
    array: bool
    dependencies: tuple


def declarations(src):
    """Extract the complete body, including the original step annotation."""
    for match in FUNCTION.finditer(src):
        start = src.index("{", match.end())
        balance = 0
        for pos in range(start, len(src)):
            balance += (src[pos] == "{") - (src[pos] == "}")
            if balance == 0:
                yield match[1], match[2].startswith("mut array"), src[match.start():pos+1]
                break
        else:
            raise SystemExit(f"Unclosed function {match[1]}")


def corpus(library):
    bodies = {}
    imports = {}
    for path in sorted(library.glob("*.vlib")):
        src = re.sub(r"//[^\n]*", "", path.read_text())
        imports[path.name] = re.findall(r'^use\s+"([^"]+)";', src, re.M)
        for name, is_array, body in declarations(src):
            bodies[path.name, name] = (body, is_array)

    functions = {}
    for (file, name), (body, is_array) in bodies.items():
        deps = []
        for ref in REFERENCES.findall(body[body.index("{"):]):
            for source in [file, *imports[file]]:
                if (source, ref) in bodies:
                    deps.append((source, ref))
                    break
        functions[file, name] = Function(body, is_array, tuple(dict.fromkeys(deps)))
    return functions


def closure(functions, key):
    seen, ordered = set(), []

    def visit(k):
        if k in seen:
            return
        seen.add(k)
        for dep in functions[k].dependencies:
            visit(dep)
        ordered.append(functions[k].body)

    visit(key)
    return "\n".join(ordered)


def check(binary, path):
    run = subprocess.run([binary, "check", path.name], cwd=path.parent, capture_output=True,
                         text=True, timeout=10)
    if run.returncode not in (0, 1):
        raise SystemExit(f"v exited {run.returncode} checking {path.name}")
    if run.returncode:
        return (run.stderr or run.stdout).strip().splitlines()[0].split(path.name + ": ")[-1]
    return None


def measure(binary, library, directory, verbose):
    functions = corpus(library)
    arrays = [k for k, f in functions.items() if f.array]
    files = {file for file, name in arrays}
    if not files:
        raise SystemExit("No legacy array functions found")
    modules = sorted(library.glob("*.vlib"))
    passed = set()
    for module in modules:
        error = check(binary, module)
        if error is None:
            passed.add(module.name)
        elif verbose:
            print(f"{module.name} (whole file) {error}")
    print(f"Unmodified legacy libraries accepted {len(passed)}/{len(modules)}")
    accepted = len(passed & files)
    print(f"Unmodified libraries with mut array declarations accepted {accepted}/{len(files)}")

    stats = Counter()
    probe = directory / "isolated.v"
    for key in arrays:
        src = closure(functions, key)
        issue = ""
        if re.search(r"\b(emit|commit)\b", src):
            result = "stream or commit"
        elif re.search(r"\b(reserve|push|pop|truncate)\b", src):
            result = "resize"
        else:
            priced = bool(CEILING.search(functions[key].body))
            stats["explicit" if priced else "infer"] += 1
            probe.write_text(src)
            issue = check(binary, probe)
            if issue is None:
                result = "accepted"
                stats["explicit_pass" if priced else "infer_pass"] += 1
            else:
                probe.write_text(CEILING.sub("steps infer ", src))
                retry = check(binary, probe)
                result = "price" if retry is None else "unsupported"
                if retry:
                    issue = retry
        stats[result] += 1
        if verbose or result in ("price", "unsupported"):
            print(f"{key[0]} {key[1]} [{result}] {issue or ''}".rstrip())

    fixed = stats["accepted"] + stats["price"] + stats["unsupported"]
    print(f"{len(arrays)} array functions, {fixed} fixed-length candidates, "
          f"{stats['resize']} resize, {stats['stream or commit']} stream or commit")
    print(f"Isolated fixed-length declarations accepted {stats['accepted']}/{fixed}, "
          f"{stats['price']} more with inferred steps, {stats['unsupported']} unsupported")
    print(f"Original annotations: {stats['infer_pass']}/{stats['infer']} inferred, "
          f"{stats['explicit_pass']}/{stats['explicit']} explicit ceilings")
    return accepted, stats


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--v", type=Path, default=HERE / ".lake/build/bin/v")
    parser.add_argument("--library", type=Path, required=True, help="legacy examples/library directory")
    parser.add_argument("--verbose", action="store_true")
    parser.add_argument("--strict", action="store_true",
                        help="Fail if coverage of the pre-greenfield corpus regresses")
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        accepted, stats = measure(args.v.resolve(), args.library.resolve(), Path(folder), args.verbose)
        if args.strict and (accepted < 17 or stats["accepted"] < 75
                            or stats["explicit_pass"] < 11 or stats["unsupported"]):
            raise SystemExit("Legacy loan coverage regressed")


if __name__ == "__main__":
    main()
