#!/usr/bin/env -S python3 -B
"""Check visit limits, loop exits, and pricing for mutable array scans."""

import argparse
from pathlib import Path
import subprocess
import tempfile

from selection_baseline import array_words, fields, trace_event
from shortlist import LIBRARY, MODES, ROOT, invoke, require


SCANS = """
fn markPrefix(mut array buf, word count) returns word steps infer {
  let visits = 0;
  for item in buf limit count {
    set item = item + 10;
    set visits = visits + 1;
    set count = 0;
  }
  return visits;
}

fn markSuffix(mut array buf, word count) returns word steps infer {
  let budget = count;
  let visits = 0;
  for item in reverse buf limit budget {
    set item = item + 20;
    set visits = visits + 1;
    set budget = 4294967295;
  }
  return visits;
}

fn stopPrefix(mut array buf, word count) returns word steps infer {
  for item in buf limit count {
    set item = item + 1;
    if item == 3 { return item; }
  }
  return 99;
}

fn stopSuffix(mut array buf, word count) steps infer {
  for item in reverse buf limit count {
    set item = item + 1;
    if item == 3 { return; }
  }
  for item in buf limit 1 { set item = 99; }
}

fn markTwice(mut array buf, word count) steps infer {
  for item in buf limit count { set item = 10; }
  set count = count + 1;
  for item in reverse buf limit count { set item = 20; }
}

fn markLiterals(mut array buf, word amount) steps infer {
  for item in reverse buf limit 4294967295 { set item = item + amount; }
  for item in buf limit 0 { set item = 0; }
}
"""


def check_scan(cli, client, name, count, data, expected, result=None):
    pushes = ''.join(f'  push buf {word};\n' for word in data)
    client.write_text(f'''pool steps 256 cells 16 slots 0 frames 1 {{
  use "scans.vlib";
  draw 256;
  array buf;
{pushes}  call {name}(buf, {count});
  drop buf;
}}
''')
    lines = invoke(cli, 'trace', client).splitlines()
    call, _ = trace_event(lines, f'call {name}(buf, {count}) -> ok ')
    dropped, _ = trace_event(lines, 'drop buf ')
    require(array_words(call) == array_words(dropped) == expected, (call, dropped))
    require(fields(call).get('result') == result, call)


def check_visits(cli, client):
    for data in ([], [4], [4, 5, 6, 7, 8]):
        for count in (0, 1, 3, 9, 4294967295):
            visits = min(len(data), count)
            prefix = [word + 10 if i < visits else word for i, word in enumerate(data)]
            suffix = [word + 20 if i >= len(data) - visits else word for i, word in enumerate(data)]
            check_scan(cli, client, 'markPrefix', count, data, prefix, visits)
            check_scan(cli, client, 'markSuffix', count, data, suffix, visits)
    check_scan(cli, client, 'markTwice', 1, [1, 2, 3, 4], [10, 2, 20, 20])
    check_scan(cli, client, 'markLiterals', 1, [1, 2, 3], [2, 3, 4])


def check_returns(cli, client):
    for count, words, result in ((0, [1, 2, 4], 99), (1, [2, 2, 4], 99), (3, [2, 3, 4], 3)):
        check_scan(cli, client, 'stopPrefix', count, [1, 2, 4], words, result)
    for count, words in ((0, [99, 2, 4]), (1, [99, 2, 5]), (3, [1, 3, 5])):
        check_scan(cli, client, 'stopSuffix', count, [1, 2, 4], words)


def check_rejections(cli, folder):
    invalid = (
        ('mut array buf', 'for item in buf limit missing {}', "unknown word 'missing'"),
        ('mut array buf', 'for item in buf limit 4294967296 {}', 'exceeds 4294967295'),
        ('mut array buf, word count', 'for item in buf limit count + 1 {}', "found '+'"),
        ('mut array buf, array input', 'for item in input limit 3 {}',
         'limit requires a single mutable array'),
        ('mut array buf, array left, array right',
         'for x in left, y in right prefer x <= y as item limit 3 {}', "found 'limit'"),
    )
    library = folder / 'invalid.vlib'
    for params, loop, message in invalid:
        library.write_text(f'fn scan({params}) steps infer {{ {loop} }}\n')
        error = invoke(cli, 'check', library, accept=False)
        require(message in error, error)


def check_quotes(cli, library):
    for mode in MODES:
        common = (cli, 'quote', library, 'stopPrefix', mode)
        unknown = fields(invoke(*common, '20', '32'))
        zero = fields(invoke(*common, '20', '32', '--words', '0'))
        capped = fields(invoke(*common, '20', '32', '--words', '2'))
        short = fields(invoke(*common, '2', '32', '--words', '20'))
        require(zero['reserved'] < capped['reserved'] == short['reserved'] < unknown['reserved'],
                (mode, unknown, zero, capped, short))


def check_composition(cli, folder):
    # The count changes position and name and crosses a guard, local and
    # library boundary. The client can use only the verified owner contract.
    source = """own fn labelWindow(array, word width) returns array
prove { grant <= 3*width + 11, extra_cells <= 0, frames <= 3; } {
  borrow relay(width);
}
fn stamp(mut array buf, word value, word width) steps infer {
  let slots = width;
  if value == 0 { return; }
  for item in buf limit slots { set item = value; }
}
fn relay(mut array buf, word count) steps infer {
  call stamp(buf, 7, count);
}
"""
    helper = folder / 'labels.vlib'
    helper.write_text(source)
    client = folder / 'labels.v'
    client.write_text("""pool steps 29 cells 7 slots 0 frames 4 {
  use "labels.vlib";
  own fn mark(array) returns array
  prove { grant <= 18, extra_cells <= 0, frames <= 4; } {
    call contract labelWindow(2);
  }
  draw 29;
  array buf;
  push buf 1;
  push buf 2;
  push buf 3;
  let buf = call mark(buf);
  drop buf;
}
""")
    checked = invoke(cli, 'check', client)
    require('uses contract labelWindow' in checked, checked)
    require('with_words steps at_most 3*count + 8' in checked, checked)
    event, _ = trace_event(invoke(cli, 'trace', client).splitlines(), 'drop buf ')
    require(array_words(event) == [7, 7, 3], event)
    for change in [source.replace('3*width + 11', '3*width + 10'),
                   source.replace('limit slots', 'limit value'),
                   source.replace('steps infer', 'steps at_most 3*n + 5', 1),
                   source.replace('let slots = width;', 'let slots = width + 1;')]:
        helper.write_text(change)
        error = invoke(cli, 'check', client, accept=False)
        require('grant: cannot prove' in error, error)


def check_private_limit(cli, folder):
    # The first element is private and may be any word. The array length
    # still bounds the work of the subsequent scan.
    helper = folder / 'private.vlib'
    client = folder / 'private.v'
    for signature, result, binding, base in [
        ('', '', '', 11), ('returns word', 'return width;', ' into result', 14),
    ]:
        source = f"""
fn amount(mut array b) returns word steps infer {{
  for item in b {{ return item; }}
  return 0;
}}
fn stamp(mut array b, word width) {signature} steps infer {{
  for item in b limit width {{ set item = 7; }}
  {result}
}}
own fn mark(array) returns array
prove {{ grant <= 3*capacity + {base}, extra_cells <= 0, frames <= 2; }} {{
  borrow amount() into count;
  borrow stamp(count){binding};
}}
"""
        helper.write_text(source)
        checked = invoke(cli, 'check', helper)
        require(f'grant at_most 3*capacity + {base} ' in checked, checked)
        for count, expected in [(0, [0, 4]), (1, [7, 4]), (4294967295, [7, 7])]:
            client.write_text(f"""pool steps 50 cells 5 slots 0 frames 2 {{
  use "private.vlib";
  draw 50;
  array b;
  push b {count};
  push b 4;
  let b = call mark(b);
  drop b;
}}
""")
            dropped, _ = trace_event(invoke(cli, 'trace', client).splitlines(), 'drop b ')
            require(array_words(dropped) == expected, dropped)
        helper.write_text(source.replace(f'capacity + {base}', f'capacity + {base-1}'))
        error = invoke(cli, 'check', helper, accept=False)
        require('grant: cannot prove' in error, error)


def check_example(cli):
    library = LIBRARY / 'window.vlib'
    lines = invoke(cli, 'check', library).splitlines()
    require(any('verified grant <= 15*count + 15, extra_cells <= 0, frames <= 2' in line
                for line in lines), lines)
    require(any('verified grant <= 28, extra_cells <= 0, frames <= 2' in line for line in lines), lines)
    lines = invoke(cli, 'trace', LIBRARY / 'window.v').splitlines()
    opening, _ = trace_event(lines, 'call acknowledgeOpeningWindow(log, 2) -> opening array ')
    require(fields(opening)['need'] == 45, opening)
    trace_event(lines, 'read opening 0 -> 2 ')
    trace_event(lines, 'read opening 2 -> 1 ')
    recent, _ = trace_event(lines, 'call acknowledgeWindow(opening) -> acknowledged array ')
    require(fields(recent)['need'] == 28, recent)
    dropped, _ = trace_event(lines, 'drop acknowledged ')
    require(array_words(dropped) == [2, 0, 1, 0, 2, 0, 2], dropped)

    for mode in MODES:
        def quote(length, capacity):
            output = invoke(cli, 'quote', library, 'acknowledgeRecentAlerts', mode,
                            str(length), str(capacity))
            return fields(output)

        empty = quote(0, 8)
        short = quote(2, 8)
        full = quote(3, 8)
        long = quote(2000, 4096)
        require(empty['reserved'] < short['reserved'] < full['reserved'] == long['reserved'],
                (mode, empty, short, full, long))
        require(empty['ceiling'] == short['ceiling'] == full['ceiling'] == long['ceiling'],
                (mode, empty, short, full, long))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        library = folder / 'scans.vlib'
        library.write_text(SCANS)
        client = folder / 'client.v'
        check_visits(cli, client)
        check_returns(cli, client)
        check_quotes(cli, library)
        check_rejections(cli, folder)
        check_composition(cli, folder)
        check_private_limit(cli, folder)
    check_example(cli)
    print('Limited scan checks passed.')


if __name__ == '__main__':
    try:
        main()
    except (KeyError, OSError, ValueError, subprocess.TimeoutExpired) as error:
        raise SystemExit(str(error)) from error
