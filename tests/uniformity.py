"""Cross-context checks for prices, scalar domains and admission limits."""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from loan import reject
from selection_baseline import fields
from shortlist import invoke, require


def guards(v, path):
    for sign in ('==', '!='):
        for x, y in [('k', '4294967296'), ('4294967296', 'k')]:
            path.write_text(f'''pool steps 5 cells 1 slots 0 frames 0 {{
  draw 5; word k = 2;
  if {x} {sign} {y} {{}} else {{}};
  drop k;
}}''')
            out = invoke(v, 'trace', path)
            require(f'if 2 {sign} 4294967296 -> {str(sign == "!=").lower()} | work=2' in out, out)

    for guard in ('k == 0', '0 == k', 'k != 0 {} else', '0 != k {} else'):
        path.write_text(f'''pool steps 8 cells 1 slots 0 frames 1 {{
  fn test(mut array t, word k) steps at_most 2 {{ if {guard} {{ return; }} }}
  draw 8; array t; call test(t, 0); call test(t, 1); drop t;
}}''')
        lines = invoke(v, 'trace', path).splitlines()
        require([fields(l)['spent'] for l in lines if l.startswith('call test')] == [2, 1], lines)


def expressions(v, path):
    path.write_text('''pool steps 40 cells 5 slots 0 frames 1 {
  fn next(word x) returns word steps infer { return x + 1; }
  fn record(mut array log, word last) steps infer {
    try reserve log else return;
    push log next(last);
    return;
  }
  draw 40; array log; word last = 4294967295;
  push log next(last);
  call record(log, word last);
  drop last; drop log;
}''')
    out = invoke(v, 'trace', path)
    for fact in ('words=[0] reads=5 | work=7', 'spent=8 returned=0', 'words=[0, 0]', 'work=22'):
        require(fact in out, out)
    # Link even the untaken branch, attributing the error to the nested instruction.
    path.write_text('''pool steps 10 cells 1 slots 0 frames 0 {
  fn ident(word x) returns word steps infer { return x; }
  draw 10; array a;
  if 1 { drop a; } else {
    push a ident(4294967296);
  };
}''')
    reject(v, path, 'word operand 4294967296 exceeds')
    reject(v, path, f'{path}:5: push a')
    for body, reason in [('return len(a);', 'array word expressions cannot read len'),
                         ('if len(a) == 0 { return 1; } return 0;', 'array length guards require')]:
        path.write_text('pool steps 0 cells 0 slots 0 frames 0 { '
                        'fn size(mut array a) returns word steps infer { ' + body + ' } }')
        reject(v, path, reason)


def resources(v, path):
    # A trace taking the cheaper arm still had to reserve enough frames to enter.
    for peak, body in [
        (2, '''own fn inner(array) returns array {}
          own fn outer(array) returns array {
            word k = min(len(self), 1);
            if k { call inner(); } else {}
          } draw 100; array a; let a = call outer(a); drop a;'''),
        (100, '''own fn inner(array) returns array prove {
            grant <= 1, extra_cells <= 0, frames <= 99; progress with 0 free_cells;
          } {}
          own fn outer(array) returns array { call contract inner(); }
          draw 100; array a; let a = call outer(a); drop a;'''),
        (2, '''fn inner(mut array a) steps infer {}
          fn outer(mut array a, word k) steps infer { if k == 0 { return; } call inner(a); }
          draw 100; array a; call outer(a, 0); drop a;''')]:
        source = f'pool steps 100 cells 1 slots 0 frames {peak} {{ {body} }}'
        path.write_text(source)
        out = invoke(v, 'check', path)
        require(out.rstrip().endswith(f'frames={peak}'), out)
        invoke(v, 'trace', path)
        path.write_text(source.replace(f'frames {peak}', f'frames {peak-1}'))
        reject(v, path, f'needs {peak} frames')

    path.write_text('''pool steps 10 cells 3 slots 0 frames 0 {
      draw 10; queue q; push q 4294967296; push q 2; drop q;
    }''')
    out = invoke(v, 'trace', path)
    require('drop q returned=4 | work=3' in out and 'free=4 work=6' in out, out)
    path.write_text(path.read_text().replace('draw 10', 'draw 9'))
    reject(v, path, 'need 3 free steps')
    path.write_text(path.read_text().replace('queue q', 'array q'))
    reject(v, path, 'exceeds 4294967295')

    step = 'fn step(n) steps exact 1 { inc; }'
    path.write_text(step + '''pool steps 4 cells 0 slots 1 frames 0 {
      draw 4; spawn j step(0, 2); grant j 1; dispatch j;
    }''')
    invoke(v, 'trace', path)
    path.write_text(step + '''terminal tally steps 4 frames 1 {
      state total = 2;
      start {}
      on square { set total = total * total; }
      on read { show "result " total; }
      on add { call step(0, total) into total; }
    }''')
    out = subprocess.run([v, 'play', path, '--meter'], check=True, capture_output=True,
                         text=True, input='square\n'*10 + 'read\nadd\nquit\n', timeout=10).stdout
    require(str(2**1024) in out and out.count('meter steps 4/4 frames 0/1') == 10 and
            'meter steps 3/4 frames 1/1' in out, out)


if __name__ == '__main__':
    with TemporaryDirectory() as tmp:
        for test in (guards, expressions, resources):
            test(sys.argv[1], Path(tmp) / 'meter.v')
