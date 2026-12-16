#!/usr/bin/env -S python3 -B
"""Controls for the core review. Check outcomes, never wall-clock thresholds."""

from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

from selection_baseline import fields, trace_event, array_words
from shortlist import require


def checks(cli, folder):
    def invoke(command, source, *args, reject=False, library=True):
        path = folder / ('test.vlib' if library else 'test.v')
        path.write_bytes(source.encode())
        result = run([cli, command, path.name, *map(str, args)], cwd=folder,
                     text=True, capture_output=True, timeout=20)
        require(result.returncode == int(reject) and
                (not result.stdout if reject else not result.stderr),
                (command, source[:150], result.returncode, result.stdout[:500], result.stderr[:500]))
        return result.stderr if reject else result.stdout

    def error(source, text, **kw):
        msg = invoke('check', source, reject=True, **kw)
        require(text in msg, msg)
        return msg

    first = 'fn one() returns word steps infer { return 1; }'
    second = 'fn two() returns word steps infer { return 0xFf; }'
    for sep in ['\r', '\r\n', '\n']:
        src = sep.join([first, '// ignored', second])
        require('two()' in invoke('check', src), sep)
        error(src + sep + '@', 'line 4:')
    error(first.replace('1;', '9cells;'), 'separator')
    error(first.replace('1;', '0x;'), 'hexadecimal')
    error(first.replace('1;', '0x100000000;'), 'exceeds 4294967295')
    error(first.replace('1;', '9'*200_000 + ';'), '4096 digits')
    error(first.replace('1;', '('*5_000_000 + '1' + ')'*5_000_000 + ';'), 'nesting')
    error(first.replace('1;', '1+'*5000 + '1;'), 'operators')

    # Failing word declarations must not mask independent passes or
    # make their transitive dependents appear to be missing functions.
    broken = """fn bad(word x) returns word steps infer {
      return miss1;
    }
    fn badarray(mut array a) steps infer {
      set miss2 = 2;
    }
    own fn badowner(array) returns array {
      reserve miss3;
    }
    fn dependent(mut array a) steps infer { set unknown = bad(2); }
    own fn downstream(array) returns array { borrow badarray(); }
    """
    for library in [True, False]:
        source = broken if library else 'pool steps 2 cells 2 slots 0 frames 2 {\n' + broken + '}'
        msg = error(source, 'miss1', library=library)
        path = 'test.vlib' if library else 'test.v'
        for name, line in [('bad', 2), ('badarray', 5), ('badowner', 8)]:
            require(f'{path}: in {name}:' in msg and f'at line {line + int(not library)}' in msg, msg)
        require(str(folder) not in msg and 'dependent' not in msg and 'downstream' not in msg, msg)

    types = 'linear T0 { A(array); }\n' + ''.join(
        f'linear T{i} {{ A(T{i-1}, T{i-1}); }}\n' for i in range(1, 41))
    invoke('check', types + 'own fn f(T40, T40) returns (T40, T40) {}')
    error(types + 'own fn f(T40, T40) returns (T40, T39) {}', 'expected')
    locals_ = ''.join(f'word w{i} = 1; ' for i in range(400))
    require('grant at_most 801' in invoke('check',
            'own fn f(array) returns array { ' + locals_ + '}'), 'owner grant')

    names = '''fn read(mut array dst, array src) steps infer {
      if index i = 0 in src {}
    }
    fn mark(mut array dst, word n) steps infer {
      for x in dst limit n { set x = 1; }
    }
    own fn demo(array, array) returns (array, array) {
      owners (d, s);
      borrow read();
      borrow d.mark(2);
    }'''
    summary = invoke('check', names)
    require('3*n(array) + 2' in summary and 'with_words steps at_most 3*n + 2' in summary, summary)

    chain = '''own fn f0(array, word n) returns array {
      reserve n; match { ready { fill 0; } refused {} }
    }''' + ''.join(f'\nown fn f{i}(array, word n) returns array {{ call f{i-1}(n); call f{i-1}(n); }}'
                  for i in range(1, 31))
    error(chain, 'coefficient limit')

    def exact(post, body):
        return f'fn f(word x, word y) returns word steps infer ensures result == ({post}) {{ {body} }}'

    for a, b in [('x == y', 'y == x'), ('x != y', 'y != x'), ('x >= y', 'y <= x'),
                 ('x != 0', '0 < x')]:
        invoke('check', exact(a, f'return {b};'))
    error(exact('x < y', 'return y < x;'), 'cannot prove')
    edits = 'let a = x; ' + 'set a = a + 1; '*4000 + 'return a;'
    invoke('check', exact('x + 4000', edits))
    error(exact('x + 3999', edits), 'cannot prove')
    choices = 'let a = x; ' + 'if x == 0 { set a = a; } else { set a = a; } '*32
    invoke('check', exact('x', choices + 'return a;'))
    error(exact('x', choices + 'if y == 0 { set a = 1; } return a;'), 'cannot prove')

    for post, body in [
        ('select(x != 7, 10, x)', 'if x == 7 { return x; } else { return 10; }'),
        ('select(x >= 7, 10, x)', 'if x < 7 { return x; } return 10;'),
        ('x != 7', 'if x != 7 { return 1; } else { return 0; }'),
        ('x >= 7', 'if x >= 7 { return 1; } else { return 0; }'),
        ('(x*(x+1))/2', 'let a=x*(x+1); return a/2;'),
        ('select(y,x+2,x+1)', 'let r=x; if y { set r=r+1; } return r+1;'),
        ('x+1', 'let r=x; if y { set r=r+2; } if y {set r=r-1;} else {set r=r+1;} return r;'),
        ('0', 'return x / 0;'), ('x', 'return x % 0;'),
        ('1', 'return x == x;'), ('0', 'return x < x;'),
        ('x + 251*y', 'let r=x; repeat 251 { set r=r+y; } return r;'),
        ('8192*x', 'let r=x; repeat 13 { set r=r+r; } return r;'),
        ('0', 'let r=x; repeat 4000 { set r=r+r; } return r;'),
        ('x + 4000*y', 'let r=x; ' + 'set r=r+y; '*4000 + 'return r;'),
        ('select(y,x+1000,x)', 'let r=x; ' + 'if y { set r=r+1; } '*1000 + 'return r;'),
        ('select(y,x+400,x)', 'let r=x; repeat 400 { if y { set r=r+1; } } return r;'),
    ]:
        invoke('check', exact(post, body))
        error(exact(f'({post})+1', body), 'cannot prove result')
    # Changing a guard slot invalidates the earlier path information.
    error(exact('select(y,x+2,x)', 'let g=y; let r=x; if g { set r=r+1; set g=0; } '
                'if g { set r=r+1; } return r;'), 'cannot prove result')

    def pool(decls, body, cells=20):
        return f'pool steps 1000 cells {cells} slots 0 frames 2 {{ {decls} draw 1000; {body} }}'

    add = '''fn addw(mut array a, word x, word y) steps infer {
        for e in a { set e = e + x * 10 + y; }
    }'''
    (folder / 'add.vlib').write_text(add)
    for decls in [add, 'use "add.vlib";']:
        for args, out in [('x, 2', 43), ('2, x', 25), ('word x, 2', 43),
                          ('x + 1, x', 55), ('x, x', 45)]:
            src = pool(decls, f'''array a; push a 1; word x = 4;
              if x == 4 {{ call addw(a, {args}); }} else {{}}; drop a; drop x;''')
            trace = invoke('trace', src, library=False)
            require(f'words=[{out}]' in trace, trace)
    error(pool(add, 'array a; call addw(a, 1); drop a;'), 'expects 2 word', library=False)

    pick = '''fn pick(mut array out, array src) steps infer {
        for x in src { if x % 2 == 0 { emit out x; } }
    }'''
    adjust = '''fn adjust(mut array out, array src, word n) steps infer {
        for x in src {
          if x < n { set n = n + 1; emit out n; }
          else { if x != 4 { emit out x; emit out 0; } }
        }
    }'''
    invoke('check', pick + adjust)
    error(pick.replace('emit out x;', 'set x = 3;'), 'read-only')
    error(pick.replace('emit out x;', 'emit src x;'), 'borrowed array')
    # Eight cells suffice for the final buffers. The second append also
    # needs the old destination until copying is complete.
    body = '''array d; array s; push s 1; push s 2; push s 4;
              call pick(d, s) else {}; drop d; drop s;'''
    for cells, status, spent, out in [(8, 'full', 28, []), (9, 'ok', 56, [2, 4])]:
        trace = invoke('trace', pool(pick, body, cells), library=False)
        event, ledger = trace_event(trace.splitlines(), 'call pick')
        require(f'-> {status} reserved=67 spent={spent} returned={67 - spent}' in event, event)
        require(fields(ledger)['work'] == spent + 1, ledger)
        require(array_words(event) == out, event)
    for fn, expected in [('pick(d, word)', [2, 4]), ('adjust(d, word, n)', [3, 4, 5, 0])]:
        for fits in [True, False]:
            client = pool(pick + adjust, f'''array d; array word; word n = 2;
                push word 1; push word 2; push word 4; push word 5;
                call {fn} else {{}}; drop d; drop word; drop n;''', 24 if fits else 9)
            lines = invoke('trace', client, library=False).splitlines()
            event, _ = trace_event(lines, 'call ')
            require(('-> ok' if fits else '-> full') in event, event)
            require(array_words(event) == (expected if fits else []), event)
            price = fields(event)
            require(price['spent'] + price['returned'] == price['reserved'], event)
    error(pool(pick, 'array a; call pick(a, a); drop a;'), 'both output and input', library=False)
    error(pool(pick, 'array a; call pick(a); drop a;'), 'read-only arrays, got 0', library=False)
    msg = error(pick + '\nfn bad(mut array a) steps infer {\n call pick(a, a);\n}\n'
                'fn other(mut array b) steps infer { set missing = 1; }', 'single-array helper')
    require('line 5: call pick' in msg and 'in other' in msg, msg)

    # The same price and result are insufficient when refusals differ.
    commit = '''fn write(mut array dst, array a, array b) steps infer {
        state t { count = 0; }
        for x in a, y in b prefer x <= y as item { set t.count = t.count + 1; }
        commit dst(t.count);
    }'''
    grow = '''fn write(mut array dst, array a, array b) steps infer {
        for x in a { emit dst x; }
    }'''
    body = '''array d; array a; array b; push a 1;
              call write(d, a, b) else {}; drop d; drop a; drop b;'''
    (folder / 'other.v').write_text(pool(grow, body, 4))
    msg = invoke('compare', pool(commit, body, 4), 'other.v', reject=True, library=False)
    require('exit short vs full' in msg, msg)
    (folder / 'other.v').write_text(pool('', 'array b; drop b;'))
    msg = invoke('compare', pool('', 'array a; drop a;'), 'other.v', reject=True, library=False)
    require('action array a vs array b' in msg, msg)

    source = '''fn insert(mut array d, word x) steps at_most 20*n*n + 30 {
      try reserve d else return; push d x;
    }
    fn batch(mut array d, array s) steps infer { for x in s { call insert(d, x); } }'''
    for d, m in [(0, 0), (0, 1), (3, 7), (21, 8), (0, 10_000_000)]:
        result = invoke('quote', source, 'batch', 'direct', d, d, m)
        def squares(n):
            return (n-1)*n*(2*n-1)//6
        expected = 2 + 33*m + 20*(squares(d+m)-squares(d)) + (d if m else 0)
        require(fields(result)['reserved'] == expected, (d, m, expected, result))
    msg = invoke('quote', source, 'batch', 'direct', 0, 0, '1_0', reject=True)
    require('natural number' in msg, msg)


if __name__ == '__main__':
    with TemporaryDirectory() as tmp:
        checks(Path(sys.argv[1]).resolve(), Path(tmp))
    print('Core language regression checks passed.')
