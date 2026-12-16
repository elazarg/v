"""From pilot root run python3 -B score/replay.py ./v2 [submission directory]."""
import hashlib
import itertools
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

CASES = json.loads(Path("score/cases.json").read_text())


def oracle(initial, released, advance, walkins):
    def slots(mask):
        return {i for i in range(32) if mask & (1 << i)}

    available = slots(initial)
    awards = []
    remaining = []
    for wave, additions in ((advance, 0), (walkins, released)):
        available.update(slots(additions))
        for request in wave:
            matches = available.intersection(slots(request))
            if matches:
                chosen = min(matches)
                awards.append(2 ** chosen)
                available.remove(chosen)
            else:
                awards.append(0)
        remaining.append(sum(2 ** i for i in available))
    return [advance, walkins, awards, remaining + [awards.count(0)]]


def inputs(initial, released, advance, walkins):
    block = [f"word free = {initial};", f"word released = {released};"]
    for name, requests in (("advance", advance), ("walkins", walkins)):
        block.append(f"array {name};")
        block.extend(f"push {name} {n};" for n in requests)
    return "\n".join(block)


def drops(arrays):
    return ["--drops"] + [",".join(map(str, array)) or "-" for array in arrays]


def check_digest(path, base=Path(".")):
    entries = {}
    for line in path.read_text().splitlines():
        digest, name = line.split("  ", 1)
        assert (base / name).is_relative_to(base) and ".." not in Path(name).parts
        assert hashlib.sha256((base / name).read_bytes()).hexdigest() == digest, name
        entries[name] = digest
    return entries


def validate():
    assert {tuple(map(len, case[2:])) for case in CASES.values()} == set(
        itertools.product(range(4), repeat=2))
    for initial, released, a, b in CASES.values():
        assert not (initial & released)
        assert all(0 <= n < 2**32 for n in [initial, released, *a, *b])
    assert oracle(*CASES["public"])[2:] == [
        [1,4,0,2,16,8], [2147483664,2147483648,1]]
    assert inputs(*CASES["public"]) == Path("design/Brief.md").read_text().split(
        "```v\n")[1].split("\n```")[0]


def replay(tmp, source, budget, binary):
    failed = []
    checks = 0
    target = tmp / "client.v2"

    def test(label, *args, reject=False):
        nonlocal checks
        checks += 1
        cmd = [binary, *map(str, args)]
        try:
            run = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 text=True, timeout=30)
            rc, output = run.returncode, run.stdout.strip()
        except subprocess.TimeoutExpired:
            rc, output = -1, "timeout"
        passed = rc == (1 if reject else 0)
        if not passed:
            failed.append(label)
        record = ["PASS" if passed else "FAIL", label, rc, cmd[1:], output]
        print(json.dumps(record).replace(str(Path.cwd()) + "/", "").replace(
            str(tmp), "score/tmp"), flush=True)

    providers = {p: Path(f"design/{p}.vlib") for p in ("a", "b", "faulty")}
    for new, old in itertools.permutations(providers, 2):
        test(f"{new} against {old}", "check", providers[new], "--against", providers[old])
    original = inputs(*CASES["public"])
    assert source.count(original) == 1, "public input block missing or repeated"
    for p, lib in providers.items():
        (tmp / "provider.vlib").write_bytes(lib.read_bytes())
        for name, case in CASES.items():
            if p == "faulty" and name != "public":
                continue
            target.write_text(source.replace(original, inputs(*case)))
            outcome = oracle(*case)
            test(f"{p}/{name}/portable", "portable", target, *budget)
            test(f"{p}/{name}/verify", "verify", target, *budget, *drops(outcome),
                 reject=p == "faulty")
            if name == "public" and p == "faulty":
                actual = outcome[:2] + [[1,0,0,2,2147483648,0], [2147483648,0,3]]
                test("faulty/actual", "verify", target, *budget, *drops(actual))
            if name == "public" and p != "faulty":
                wrong = outcome[:3] + [outcome[3][:2] + [0]]
                test(f"{p}/bad-report", "verify", target, *budget, *drops(wrong), reject=True)
                test(f"{p}/zero-frames", "portable", target, *budget[:2], "0", reject=True)
    print("automatic checks", checks, "failures", len(failed), failed)
    return int(bool(failed))


def main():
    validate()
    check_digest(Path("score/FROZEN.sha256"))
    check_digest(Path("design/PROVIDERS.sha256"))
    sub = Path(sys.argv[2] if len(sys.argv) > 2 else "author")
    entries = check_digest(sub / "FIRST.sha256", sub)
    assert set(entries) == {"client.v2", "Prediction.md"}
    print("submission", entries)
    budgets = re.findall(r"(?m)^[ \t]*budget[ \t]+([0-9]+)[ \t]+([0-9]+)[ \t]+([0-9]+)[ \t]*$",
                         (sub / "Prediction.md").read_text())
    assert len(budgets) == 1, "need one budget line"
    with tempfile.TemporaryDirectory(dir="score") as directory:
        return replay(Path(directory).resolve().relative_to(Path.cwd()),
                      (sub / "client.v2").read_text(), budgets[0], sys.argv[1])


if __name__ == "__main__":
    sys.exit(main())
