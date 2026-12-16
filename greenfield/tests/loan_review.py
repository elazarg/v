"""Regression cases for bounded price checks, source grammar and kernel replacement."""

from tempfile import TemporaryDirectory
from pathlib import Path

from source import expect, invoke


def ceilings(path):
    # Even this small expression exceeds the comparison budget. Avoid
    # relying on a particular time or memory threshold for the test.
    price = "(n+bits(n)+1)"
    forms = [
        "fn f(mut array a) steps at_most %s + 8 { for x in a { set x = x + 1; } }",
        "proc f(array a) budget steps s + %s + 8 cells 2*s + 0 frames 1 growth 0 {}",
    ]
    for _ in range(3):
        price = f"({price}*{price})"
    for form in forms:
        path.write_text(form % price)
        invoke("check", path)
        path.write_text(form % f"({price}*{price})")
        expect("polynomial comparison work limit", invoke("check", path, reject=True))


def syntax(path):
    for header in ["a", "reverse a", "0 .. len(a)", "reverse 1 .. len(a)", "1 a"]:
        path.write_text(f"fn f(mut array a) {{ for x in {header} {{}} }}")
        invoke("check", path, reject=header == "1 a")


def addresses(path):
    # The continuation can reuse a successful branch's temporary name.
    # Exercise it through a nested prefix call and a grouped reader.
    path.write_text("""fn swapPairs(mut array a, array r) {
  for i in 0 .. len(a) / 2 {
    let v = 0;
    if index j = i in r { load r[j] into v; } else { break; }
    if index j = i in a { store a[2*i+1] v; }
    swap a[2*i] a[2*i+1];
  }
}
fn edit(mut array a, array r) {
  if index k = 2 in a { call swapPairs(a[0 .. k], r); }
}
pool {
  array a; push a 11; push a 22; push a 33;
  array r; push r 42;
  call edit(a, r);
  drop r; drop a;
}
""")
    expect("[42,11,33]", invoke("trace", path, 10000, 256, 5))
    for bad in [
        "let i = 10; store a[i] 0;",
        "if index i = 0 in r { store a[i] 0; }",
        "if index i = 0 in a { set i = 7; store a[i] 0; }",
        "for i in 0 .. len(a) / 2 { swap a[2*i] a[2*i+2]; }",
        "if index i = 0 in a {} store a[i] 0;",
    ]:
        path.write_text(f"fn edit(mut array a, array r) {{ {bad} }}")
        invoke("check", path, reject=True)


def replacement(root):
    kernels = {}
    for more in [False, True]:
        for swap in [False, True]:
            before = "set x = x + 1;" if more else ""
            arms = ["set x = 7;", "for v in a { set v = x; }"]
            if swap:
                arms.reverse()
            path = root / f"k_{int(more)}_{int(swap)}.vlib"
            path.write_text(f"""export k;
fn k(mut array a, word w) steps infer {{
  let x = w;
  {before}
  if x {{ {arms[0]} }} else {{ {arms[1]} }}
}}
""")
            kernels[more, swap] = path
    for (candidate, _), new in kernels.items():
        for (baseline, _), old in kernels.items():
            fail = candidate and not baseline
            reply = invoke("check", new, "--against", old, reject=fail)
            expect("price unproved" if fail else "checked signatures", reply)


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        ceilings(root / "price.v2")
        syntax(root / "syntax.v2")
        addresses(root / "addresses.v2")
        replacement(root)
    print("Checked bounded comparisons, traversal grammar, array addresses and branch-order independence")
