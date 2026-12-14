"""Link the same V traversal and client against each layout and order."""
from pathlib import Path
from shutil import copyfile
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tests'))
from loan import check_array, fixture, receipt, reject, total
from selection_baseline import array_words, fields, trace_event
from shortlist import invoke, require


SAMPLE = [7, 18, 2, 19, 2, 31, 0]
MAX = 4294967295
CASES = [[], [MAX], [0, MAX], [1, 2, 1, 3], [MAX, 1, 0, 7, MAX, 0], SAMPLE]


def probe(cli, path, words, width, pick):
    # Use complete records only. Python's min and max keep the first tie.
    records = [words[i:i + width] for i in range(0, len(words) - width + 1, width)]
    expected = pick(records, key=lambda r: r[0])[-1] if records else 0
    pushes = ''.join(f'push data {x}; ' for x in words)
    fixture(path, 'use "choose.vlib";',
            f'array data; {pushes}call choose(data) then word result; drop result; drop data;',
            cells=13, frames=1)
    lines = invoke(cli, 'trace', path).splitlines()
    event, ledger = trace_event(lines, 'call choose(data) -> ok ')
    # A separate key costs seven. Completing a record costs 22, plus six
    # when its key sets a new strict extreme (including the first record).
    keys = [r[0] for r in records]
    wins = sum(i == 0 or pick(keys[:i + 1]) != pick(keys[:i]) for i in range(len(keys)))
    spent = 16 + 7 * (len(words) - len(records)) + 22 * len(records) + 6 * wins
    charge = 28 * len(words) + 16
    detail = fields(event)
    require(detail['result'] == expected and array_words(event) == words, event)
    require(detail['reserved'] == charge and detail['spent'] == spent, event)
    require(detail['returned'] == charge - spent, event)
    require(fields(ledger)['work'] == spent + 1, ledger)


def check_client(cli, client, answer, work):
    summary = invoke(cli, 'check', client)
    require('uses contract report' in summary and
            f'pool work<={work} host=0 free>={238-work} burned=0 peak cells=13 slots=0 frames=3' in summary,
            summary)
    lines = invoke(cli, 'trace', client).splitlines()
    # The input and output setup spends 22 steps. Dropping both costs two.
    spent = work - 24
    receipt(lines, 'publish', need=216, spent=spent, returned=216-spent, cells=11)
    check_array(lines, 'drop output ', [answer], 1)
    check_array(lines, 'drop data ', SAMPLE, 8)
    total(lines, free=238-work, work=work)
    error = invoke(cli, 'check', client, '--frames', '2', accept=False)
    require('dispatch needs 3 frames' in error, error)
    error = invoke(cli, 'check', client, '--draw', '237', accept=False)
    require('need 216 free steps, only 215 guaranteed' in error, error)


def functional(cli, work):
    cases = [('layout', 2, [(19, 157), (18, 151)]), ('words', 1, [(0, 223), (31, 229)])]
    for layout, width, answers in cases:
        copyfile(HERE / f'{layout}.vlib', work / 'layout.vlib')
        for (order, pick), (answer, steps) in zip([('order', min), ('descending', max)], answers):
            copyfile(HERE / f'{order}.vlib', work / 'order.vlib')
            invoke(cli, 'check', work / 'choose.vlib', '--against', HERE / 'choose.vlib', 'report')
            check_client(cli, work / 'client.v', answer, steps)
            for words in CASES:
                probe(cli, work / 'probe.v', words, width, pick)
            print(f'width {width}, {pick.__name__} returns {answer}, {steps} steps, 13 cells, 3 frames')

    copyfile(HERE / 'expensive.vlib', work / 'order.vlib')
    reject(cli, work / 'client.v', 'in better: cannot prove 9 ≤ 7')


def main(cli):
    with TemporaryDirectory() as directory:
        work = Path(directory)
        for name in ('choose.vlib', 'client.v'):
            copyfile(HERE / name, work / name)
        functional(cli, work)
    invoke(cli, 'check', HERE / 'words.vlib', '--against', HERE / 'layout.vlib', 'hasPayload')
    invoke(cli, 'check', HERE / 'descending.vlib', '--against', HERE / 'order.vlib', 'precedes')
    invoke(cli, 'check', HERE / 'expensive.vlib')
    error = invoke(cli, 'check', HERE / 'expensive.vlib', '--against', HERE / 'order.vlib',
                   'precedes', accept=False)
    require('in precedes: cannot prove 6 ≤ 4 steps' in error, error)
    print('over-budget comparison rejected at the word boundary and in the linked client')


if __name__ == '__main__':
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / '.lake/build/bin/v')
