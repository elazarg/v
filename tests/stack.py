"""Check an opaque stack and a client that spends a released slot."""

from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from source import ROOT, expect, expanded, invoke

STACK = ROOT / "lib/stack.vlib"
ADAPTER = ROOT / "examples/lib/stack-replace.vlib"
CLIENT = ROOT / "examples/stack.v"
MAX = 2**32 - 1


def boundary(root):
    expect("verified steps=35 cells>=4 frames=2", invoke("check", CLIENT))
    expect("steps<=42 cells<=14 frames<=2", invoke("portable", CLIENT, 42, 14, 2))
    for budget, why in [((34, 4, 2), "need 35 steps"), ((35, 3, 2), "need 4 cells"),
                        ((35, 4, 1), "need 2 frames")]:
        expect(why, invoke("verify", CLIENT, *budget, "--drops", "4,31", "8", reject=True))

    # The same full stack has no room to extend until the new block fits.
    path = root / "extend.v"
    path.write_text("""use "lib/stack.vlib";
pool {
  array s; push s 0; push s 4294967295; call asStack(s);
  call stackPush(s, 5);
  match s {
    left  { call stackItems(s); drop s; array ok; push ok 1; }
    right { call stackItems(s); drop s; array ok; push ok 0; }
  }
  drop ok;
}""")
    table = invoke("explore", path, 4)
    expect("cells=4..6 draw=20 work=20 peak=4 frames=1 drops=[[0,4294967295],[0]]", table)
    expect("cells=7..inf draw=24 work=24 peak=7 frames=1 drops=[[0,4294967295,5],[1]]", table)


def contracts(root):
    wrapper = root / "examples/lib/stack-replace.vlib"
    replacement = root / "lib/stack.vlib"
    original = expanded(STACK, replacement)
    replacement.write_text(original.replace("s.room - 1", "s.room"))
    expect("cannot prove ensures s.left.room >= s.room", invoke("check", replacement, reject=True))
    for strong, weak, lost in [
        (">= s.room + 1", ">= s.room", "s.left when s.depth >= 1"),
        (">= s.room + 1", ">= 1", "s.left.room >= s.room"),
        (">= s.depth - 1", ">= s.depth - 2", "s.left.depth >= s.depth"),
        ("<= s.depth - 1", "<= s.depth", "s.left.depth <= s.depth"),
    ]:
        # The original code still runs. Weakening just the public promise
        # must break both provider replacement and the client's own proof.
        replacement.write_text(original.replace(strong, weak))
        invoke("check", STACK, "--against", replacement)
        expect("does not preserve ensures", invoke("check", replacement, "--against", STACK, reject=True))
        expect("cannot prove ensures " + lost, invoke("check", wrapper, reject=True))

    # The exchange needs no tag clauses of its own. It does need the
    # provider to rule out a successful pop from an empty stack.
    replacement.write_text(original)
    wrapper.write_text("\n".join(line for line in ADAPTER.read_text().splitlines()
                                 if " when " not in line))
    invoke("check", wrapper)
    replacement.write_text(original.replace("ensures s.right when s.depth <= 0", ""))
    invoke("check", replacement)
    expect("cannot prove ensures s.left.depth <= s.depth", invoke("check", wrapper, reject=True))

    # Charging for the same operations cannot ensure the right word came back.
    replacement.write_text(STACK.read_text().replace("set item = top;", "set item = 0;"))
    invoke("check", replacement, "--against", STACK)
    expect("observed drops=[[4,31],[0]]", invoke("relink", CLIENT, STACK, replacement, reject=True))


def shifted(root):
    # Three removals followed by a different number of pushes. Both
    # shifted targets need the full excluded interval, including length 2.
    provider = root / "cut.vlib"
    client = root / "refill.vlib"
    source = """export cut;
proc cut(array a) returns ((array | array) a)
    ensures a.right when a.length <= 2
    ensures a.left.length == a.length - 3 {
  trim a; trim a;
  if pop x = a { left a array; } else { right a array; }
}"""
    for count, shift in [(2, "- 1"), (4, "+ 1")]:
        client.write_text(f"""use "cut.vlib";
proc refill(array a) returns ((array | array) a)
    ensures a.left.length == a.length {shift} {{
  call cut(a);
  match a {{
    left {{ repeat {count} {{ push a 7; }} left a array; }}
    right {{ right a array; }}
  }}
}}""")
        provider.write_text(source)
        invoke("check", client)
        provider.write_text(source.replace("<= 2", "<= 1"))
        expect(f"cannot prove ensures a.left.length <= a.length {shift}",
               invoke("check", client, reject=True))


def histories(root):
    # Observe the tag and saved word after each operation, including empty
    # pops, empty exchanges, and successful pops of zero and UINT32_MAX.
    path = root / "examples/history.v"
    for actions in product(("push", "pop", "replace"), repeat=3):
        lines = ['use "../lib/stack.vlib";', 'use "lib/stack-replace.vlib";',
                 'pool { array s; call asStack(s); word item = 7; array events;']
        stack, item, events = [], 7, []
        for op, value in zip(actions, [0, MAX, 9]):
            ok = op == "push" or bool(stack)
            if op == "push":
                stack.append(value)
                lines.append(f"call stackPush(s, {value});")
            elif op == "pop":
                if stack:
                    item = stack.pop()
                lines.append("call stackPop(s, item);")
            else:
                if stack:
                    item, stack[-1] = stack[-1], value
                lines.append(f"call replaceTop(s, item, {value});")
            events.extend([int(ok), item])
            lines.append("match s { left { push events 1; } right { push events 0; } } push events item;")
        lines.append("call stackItems(s); drop s; drop item; drop events; }")
        path.write_text("\n".join(lines))
        invoke("verify", path, 300, 24, 2, "--drops",
               ",".join(map(str, stack)) or "-", ",".join(map(str, events)))


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "lib").mkdir()
        (root / "examples/lib").mkdir(parents=True)
        (root / "lib/stack.vlib").write_text(STACK.read_text())
        (root / "examples/lib/stack-replace.vlib").write_text(ADAPTER.read_text())
        boundary(root)
        histories(root)
        contracts(root)
        shifted(root)
    print("Stack contracts, refusal, slot reuse and 27 operation histories passed")
