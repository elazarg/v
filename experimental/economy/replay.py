"""Opt-in V trace replay. All prices and deadlines are external observations."""

import argparse
from dataclasses import dataclass
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tests'))
from selection_baseline import array_words, fields, trace_event
from shortlist import LIBRARY, invoke, require


def run(cli, path, source):
    path.write_text(source)
    checked = invoke(cli, 'check', path)
    lines = invoke(cli, 'trace', path).splitlines()
    return checked, lines


def refusal(cli, path):
    original = (LIBRARY / 'telemetry.v').read_text()
    call = 'call record_samples(log, readings, 2, 2)'
    retry = f'{call} else {{\n    drop scratch;\n    {call};\n  }};'
    require(retry in original, 'telemetry client changed')
    release = f'drop scratch;\n  {call};'
    print('cells  refusals  scratch cell-steps  total work')
    for count, cells, block in [
        (0, 9, release),
        (1, 9, retry),
        (2, 9, f'{call} else {{}};\n  {retry}'),
        (0, 10, f'{call};\n  drop scratch;'),
    ]:
        budget = 106 + 4 * count
        source = original.replace(retry, block).replace('cells 9', f'cells {cells}')
        checked, lines = run(cli, path, source.replace('110', str(budget)))
        if count == 1:
            require(lines == (LIBRARY / 'telemetry.out').read_text().splitlines(), lines)
        calls = [line.split(' | ') for line in lines if line.startswith(call)]
        require(len(calls) == count + 2, calls)
        for event, ledger in calls[:count]:
            require('-> full reserved=46 spent=3 returned=43' in event, event)
            require(array_words(event) == [10] and fields(event)['capacity'] == 1, event)
            require(fields(ledger)['work'] == 4 and fields(ledger)['cells'] == 8, ledger)
        first, second = calls[count:]
        require('-> ok' in first[0] and array_words(first[0]) == [150, 20], first)
        require('-> ok' in second[0] and array_words(second[0]) == [330, 20], second)
        require(array_words(trace_event(lines, 'drop readings ')[0]) == [20, 30, 40], lines)
        require(f'pool work<={budget} ' in checked and f'peak cells={cells} ' in checked, checked)
        total = fields(lines[-1])
        require(total == dict(host=0, free=0, work=budget, burned=0), total)

        # Only work strictly between header acquisition and drop counts here.
        start = fields(trace_event(lines, 'array scratch ')[1])['free']
        end = fields(trace_event(lines, 'drop scratch ')[1])
        occupied = start - end['free'] - end['work']
        require(occupied == (39 if cells == 10 else 4 * count), occupied)
        # One step short blocks cleanup. With two probes, 106 already
        # fails at entry to the second successful call.
        for short in ([budget - 1, 106] if count else [budget - 1]):
            path.write_text(source.replace('110', str(short)))
            reason = ('need 46 free steps, only 43 guaranteed' if count == 2 and short == 106
                      else 'need 1 free steps, only 0 guaranteed')
            for command in ('check', 'trace'):
                error = invoke(cli, command, path, accept=False)
                require(reason in error, error)
        print(f'{cells:5}  {count:8}  {occupied:18}  {total["work"]:10}')


def batch(cli, path, source, samples, log, grant, cost, peak=9):
    checked, lines = run(cli, path, source)
    event, ledger = trace_event(lines, 'call recordBatch(')
    receipt = fields(event)
    require(receipt == dict(need=grant, spent=cost, returned=grant - cost, held=0), event)
    state = fields(ledger)
    require(state['work'] == cost and state.get('during', state['cells']) == peak, ledger)
    require(array_words(trace_event(lines, 'drop log ')[0]) == log, lines)
    require(array_words(trace_event(lines, 'drop samples ')[0]) == samples, lines)
    public = [line for line in checked.splitlines()
              if line.startswith(('appendLog(', 'own ', '  ', 'pool '))]
    return receipt, public, lines


def refusal_terms(cli, path):
    """Test the promise available to a replacement-independent buyer."""
    interface = path.with_name('contract-log.vlib')
    original = interface.read_text()
    buyer = path.with_name('buyer.vlib')
    buyer.write_text("""use "contract-log.vlib";
own fn buyer(array, array, word preferred, word compact) returns ContractLog
prove { on Refused net_debit <= 19; } {
  call contract recordBatch(preferred, compact);
}
""")
    error = invoke(cli, 'check', buyer, accept=False)
    require('in buyer: on Refused: all inputs: net_debit: cannot prove' in error, error)
    # Test the same body with an explicit clause, in the temporary kit only.
    published = original.replace('frames <= 4;', 'frames <= 4; on Refused net_debit <= 18;')
    interface.write_text(published)
    try:
        checked = invoke(cli, 'check', buyer)
        require('on ContractLog.Refused verified net_debit <= 19' in checked, checked)
        buyer.write_text(buyer.read_text().replace('<= 19;', '<= 18;'))
        error = invoke(cli, 'check', buyer, accept=False)
        require('in buyer: on Refused: all inputs: net_debit: cannot prove 19 ≤ 18' in error, error)
    finally:
        interface.write_text(original)
    print('Refusal debit published at 18, buyer verified at 19 including dispatch.')


@dataclass(frozen=True, eq=False)
class Settlement:
    """A trace occurrence and an explicit minimum refund for the external agreement."""
    need: int
    spent: int
    returned: int
    held: int
    guaranteed: int


def delivery(cli, path):
    library = path.with_name('telemetry.vlib')
    original = library.read_text()
    # Same positive-limit variants as tests/nested.py.
    fast = original.replace('  if limit == 0 { return; }', '')
    slow = original.replace('  for first in log {\n    set first = first + sample * weight;',
                            '  let contribution = sample * weight;\n'
                            '  for first in log {\n    set first = first + contribution;')
    source = (LIBRARY / 'contract-log.v').read_text()
    inputs = [20, 30, 40]
    output = [80, 20]
    base, _, lines = batch(cli, path, source, inputs, output, 90, 53)
    require(lines == (LIBRARY / 'contract-log.out').read_text().splitlines(), lines)
    refused, summary, _ = batch(cli, path, source.replace('cells 9', 'cells 7'),
                                inputs, [10], 88, 18, peak=7)
    require(any(line.startswith('  on ContractLog.Refused ') and 'net_debit at_most 18 ' in line
                for line in summary), summary)
    refusal_terms(cli, path)

    client = source.replace('107', '109').replace('  drop log;', '  read log 0;\n  drop log;')
    public, deadlines = [], []
    print('\nprovider   cost  V refund  margin at 60  log read first/second  total work')
    for name, body, cost in [('fast', fast, 51), ('original', original, 53), ('slow', slow, 57)]:
        library.write_text(body)
        times = []
        for anchor in ('drop log;', 'let result'):
            program = client.replace(anchor, 'read samples 0;\n  ' + anchor)
            receipt, summary, lines = batch(cli, path, program, inputs, output, 90, cost)
            public.append(summary)
            trace_event(lines, 'read samples 0 -> 20 ')
            _, ledger = trace_event(lines, 'read log 0 -> 80 ')
            times.append(109 - fields(ledger)['free'])
            total = fields(lines[-1])
            require(total == dict(host=0, free=90 - cost, work=19 + cost, burned=0), total)
        require(times == [16 + cost, 17 + cost], times)
        deadlines.append(tuple(t <= 69 for t in times))
        print(f'{name:8}  {cost:5}  {receipt["returned"]:8}  {60-cost:12}  '
              f'{times[0]:10}/{times[1]:<10}  {total["work"]:10}')
    require(all(summary == public[0] for summary in public), public)
    require(any(line.startswith('pool work<=109 ') for line in public[0]), public[0])
    require(deadlines == [(True, True), (True, False), (False, False)], deadlines)

    library.write_text(original)
    larger = source.replace('107', '126').replace('push samples 40;', 'push samples 40; push samples 50;')
    big, _, _ = batch(cli, path, larger, inputs + [50], [130, 20], 108, 67)
    interface = path.with_name('contract-log.vlib')
    inline = interface.read_text()
    for limit in ('preferred', 'compact'):
        inline = inline.replace(f'call recordAttempt({limit});', f'borrow appendLog({limit}, 1);')
    interface.write_text(inline)
    merged, _, _ = batch(cli, path, source, inputs, output, 88, 51)
    print(f'Inlined helper: grant {merged["need"]}, cost {merged["spent"]}')
    print(f'Fourth sample: grant {big["need"]}, cost {big["spent"]}')
    return (Settlement(**base, guaranteed=0), Settlement(**big, guaranteed=0),
            Settlement(**refused, guaranteed=refused['need'] - 18))


class Reserve:
    """One hypothetical account. Only the current holder can authorize a transition."""

    def __init__(self, capital=0):
        self.owner = object()
        self.settled = set()
        self.free = self.funded = capital
        self.pledged = self.refunded = self.spent = 0

    def apply(self, holder, action, arg=None):
        if holder is None or holder is not self.owner:
            return False
        if action == 'settle':
            if not isinstance(arg, Settlement) or arg in self.settled:
                return False
            refund = arg.need - 60
            if (arg.held or min(arg.guaranteed, arg.spent, arg.returned) < 0
                    or arg.need != arg.spent + arg.returned or refund < arg.guaranteed
                    or self.free + arg.returned < refund):
                return False
            self.settled.add(arg)
            self.funded += arg.need
            self.spent += arg.spent
            self.refunded += refund
            self.free += arg.returned - refund
        elif action == 'transfer':
            self.owner = object()
        elif action == 'pledge' and 0 < arg <= self.free:
            self.free -= arg
            self.pledged += arg
        elif action == 'cancel' and self.pledged:
            self.free += self.pledged
            self.pledged = 0
        elif action == 'close' and self.free == self.pledged == 0:
            self.owner = None
        else:
            return False
        require(self.funded == self.free + self.pledged + self.spent + self.refunded, action)
        return True


def ownership(base, big, refused):
    fund = Reserve()
    first = fund.owner
    require(not fund.apply(first, 'settle', big), 'unsecured shortfall')
    require(not fund.apply(first, 'settle', refused), 'diverted a guaranteed refund')
    require(fund.apply(first, 'settle', base) and fund.free == 7, 'missing margin')
    require(fund.apply(first, 'pledge', 7) and fund.apply(first, 'transfer'), 'transfer failed')
    second = fund.owner
    require(not fund.apply(first, 'cancel'), 'stale holder')
    require(not fund.apply(second, 'settle', base), 'settled a receipt twice')
    require(not fund.apply(second, 'settle', big), 'double use of pledged credits')
    require(not fund.apply(second, 'close'), 'stranded pledge')
    require(fund.apply(second, 'cancel') and fund.free == 7, 'pledge lost')
    require(fund.apply(second, 'settle', big) and fund.free == 0, 'unpaid shortfall')
    require(fund.apply(second, 'close') and not fund.apply(second, 'settle', base), 'reuse')
    require((fund.funded, fund.spent, fund.refunded) == (198, 120, 78), 'unbalanced account')
    reverse = Reserve(7)
    for receipt, remaining in [(big, 0), (base, 7)]:
        require(reverse.apply(reverse.owner, 'settle', receipt) and reverse.free == remaining,
                'starting capital failed to cover the reversed order')
    print('Provider account closed: 198 funded, 120 spent, 78 refunded.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cli', nargs='?', type=Path, default=ROOT / '.lake/build/bin/v')
    cli = parser.parse_args().cli.resolve()
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        for name in ('telemetry.vlib', 'contract-log.vlib'):
            shutil.copyfile(LIBRARY / name, folder / name)
        path = folder / 'client.v'
        refusal(cli, path)
        ownership(*delivery(cli, path))
        print('At 60 each, only the smaller batch first clears both settlements from zero.')


if __name__ == '__main__':
    main()
