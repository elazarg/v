#!/usr/bin/env -S python3 -B
"""Interpret generated owner and pool syntax before submitting it to V."""

from dataclasses import dataclass, field
import os
import random
import secrets

from library_cases import cli_path, client_path
from selection_baseline import array_words, fields
from shortlist import invoke, require


# The input to both interpreters is a tree. The V side goes through a
# printer, parser, linker and checker. The reference uses mutable arrays
# and signed balances. No checker output enters the reference calculation.
def block(code):
    def statement(op):
        match op:
            case (('linked' | 'contract') as mode, fn, *args):
                call = 'call contract' if mode == 'contract' else 'call'
                return f'{call} {fn}({", ".join(map(str, args))});'
            case ('test', expr, _, yes, no):
                return f'if {expr} {block(yes)} else {block(no)}'
            case ('match', arms):
                return 'match { ' + ' '.join(tag + ' ' + block(b) for tag, b in arms.items()) + ' }'
            case ('focus', slot, body):
                return f'focus {slot} ' + block(body)
            case ('owners', a, b):
                return f'owners ({a}, {b});'
            case ('swap',):
                return 'reorder (x, y) to (y, x);'
            case ('wrap', tag):
                return f'wrap Run.{tag};'
            case ('reserve' | 'fill' | 'cancel', *_):
                return ' '.join(map(str, op)) + ';'
        raise ValueError(op)
    return '{ ' + ' '.join(map(statement, code)) + ' }'


def source(functions, ops, steps, cells, frames):
    lines = [f'pool steps {steps} cells {cells} slots 0 frames {frames} {{',
             'exits Run { Open(pending); Closed(array); }']
    for name, (args, result, code, *promises) in functions.items():
        proof = ' prove { ' + ' '.join(promises) + ' }' if promises else ''
        lines.append(f'own fn {name}({args}) returns {result}{proof} {block(code)}')
    lines.append(f'draw {steps};')
    for op in ops:
        match op:
            case ('call', name, inputs, outputs):
                dest = outputs[0] if len(outputs) == 1 else '(' + ', '.join(outputs) + ')'
                lines.append(f'let {dest} = call {name}({", ".join(inputs)});')
            case _:
                lines.append(' '.join(map(str, op)) + ';')
    return '\n'.join(lines + ['}', ''])


@dataclass
class Buffer:
    words: list = field(default_factory=list)
    capacity: int = 0
    pending: int | None = None
    tag: str | None = None

    @property
    def held(self):
        return 0 if self.pending is None else self.pending + 1


class Machine:
    def __init__(self, cells):
        self.limit = cells
        self.live = {}
        self.work = self.burned = self.host = 0
        self.minimum = self.peak = 0
        self.depth = self.frames = 0
        self.events = []

    @property
    def cells(self):
        return sum(1 + b.capacity for b in self.live.values())

    @property
    def held(self):
        return sum(b.held for b in self.live.values())

    @property
    def used(self):
        return self.host + self.work + self.burned + self.held

    def gate(self, extra=0):
        # Maximize total committed credits, even at an unsuccessful
        # allocation. A later drop in this value is a reusable refund.
        self.high = max(self.high, self.used + extra)
        self.during = max(self.during, self.cells)

    def reserve(self, b, count):
        size = len(b.words)
        target = size + count
        copying = target > b.capacity
        # The entry check precedes both the allocation and any refund.
        self.gate(2 + count + (size if copying else 0))
        if copying:
            new = max(2 * b.capacity, target)
            if self.cells + new > self.limit:
                self.work += 2
                b.tag = 'refused'
                return
            self.during = max(self.during, self.cells + new)
            b.capacity = new
            self.work += size
        self.work += 1
        b.pending = count
        b.tag = 'ready'

    def dispatch(self, name, owners, functions, args=()):
        self.depth += 1
        self.frames = max(self.frames, self.depth)
        self.work += 1
        self.gate()
        self.run(functions[name][2], owners, functions, args)
        self.depth -= 1

    def run(self, code, owners, functions, args=()):
        for op in code:
            b = owners[0]
            match op:
                case ('linked' | 'contract', name, *values):
                    self.dispatch(name, owners, functions, values)
                case ('test', _, on_zero, yes, no):
                    self.work += 1
                    self.gate()
                    take = (args[0] == 0) == on_zero
                    self.run(yes if take else no, owners, functions, args)
                case ('owners', *names):
                    slots = dict(zip(names, owners, strict=True))
                case ('focus', name, body):
                    self.work += 1
                    self.gate()
                    self.run(body, [slots[name]], functions, args)
                case ('swap',):
                    self.work += 1
                    owners.reverse()
                case ('match', arms):
                    tag, b.tag = b.tag, None
                    self.work += 1
                    self.gate()
                    self.run(arms[tag], owners, functions, args)
                case ('wrap', tag):
                    self.work += 1
                    b.tag = tag
                case ('reserve', count):
                    self.reserve(b, count)
                case ('fill', value):
                    b.words.extend([value] * b.pending)
                    self.work += b.held
                    b.pending = None
                case ('cancel',):
                    self.work += 1
                    b.pending = None
                case _:
                    raise ValueError(op)
            self.gate()

    def step(self, op, functions):
        before, start = self.used, self.work
        self.high, self.during = before, self.cells
        detail, buffer = {}, None
        match op:
            case ('release', n):
                self.host += n
            case ('draw', n):
                self.host -= n
            case ('burn', n):
                self.burned += n
            case ('array', name):
                self.live[name] = buffer = Buffer()
                self.work += 1
            case ('push', name, word):
                buffer = self.live[name]
                if len(buffer.words) == buffer.capacity:
                    new = max(1, 2 * buffer.capacity)
                    self.during = self.cells + new
                    self.work += 1 + len(buffer.words)
                    buffer.capacity = new
                self.work += 1
                buffer.words.append(word)
            case ('drop', name):
                buffer = self.live.pop(name)
                self.work += 1
                self.during = self.cells
            case ('call', name, inputs, outputs):
                owners = [self.live[k] for k in inputs]
                self.dispatch(name, owners, functions)
                for k in inputs:
                    del self.live[k]
                self.live.update(zip(outputs, owners, strict=True))
                detail = dict(need=self.high - before, spent=self.work - start,
                              returned=self.high - self.used, held=sum(b.held for b in owners))
            case _:
                raise ValueError(op)
        self.gate()
        if self.high > self.minimum:
            self.minimum = self.high
            self.limiting = len(self.events) + 2  # initial draw is transfer one
            self.request = self.high - before
        self.peak = max(self.peak, self.during)
        ledger = dict(work=self.work - start, cells=self.cells, held=self.held,
                      slots=0, host=self.host, burned=self.burned)
        if self.during != self.cells:
            ledger['during'] = self.during
        if buffer is not None:
            detail = dict(length=len(buffer.words), capacity=buffer.capacity)
        self.events.append((op, self.used, ledger, detail, None if buffer is None else buffer.words.copy()))


def frame_bound(functions, ops):
    # Admission needs the callee's full frame bound, including a deeper
    # match arm that this particular request may never take.
    depth = {}

    def visit(op):
        match op:
            case ('linked' | 'contract', name, *_):
                return depth[name]
            case ('test', _, _, yes, no):
                return max(block_depth(yes), block_depth(no))
            case ('match', arms):
                return max(block_depth(body) for body in arms.values())
            case ('focus', _, body):
                return block_depth(body)
            case _:
                return 0

    def block_depth(body):
        return max(map(visit, body), default=0)

    for name, (_, _, body, *_) in functions.items():
        depth[name] = 1 + block_depth(body)
    return max((depth[op[1]] for op in ops if op[0] == 'call'), default=0)


def check(cli, path, functions, ops, cells):
    m = Machine(cells)
    for op in ops:
        m.step(op, functions)
    require(not m.live and m.peak <= cells, 'bad generated pool')
    frames = frame_bound(functions, ops)
    require(m.frames <= frames, 'invalid call depth')
    if frames > m.frames:
        path.write_text(source(functions, ops, m.minimum, cells, frames - 1))
        require(f'dispatch needs {frames} frames' in invoke(cli, 'check', path, accept=False), path)
    path.write_text(source(functions, ops, m.minimum, cells, frames))
    lines = invoke(cli, 'trace', path).splitlines()
    require(len(lines) == len(m.events) + 2, lines)
    require(fields(lines[0]) == dict(work=0, host=0, free=m.minimum, held=0,
                                     cells=0, slots=0, burned=0), lines[0])
    for line, (op, used, ledger, detail, words) in zip(lines[1:-1], m.events, strict=True):
        message, row = line.split(' | ')
        ledger['free'] = m.minimum - used
        action = f'call {op[1]}(' if op[0] == 'call' else ' '.join(map(str, op))
        require(message.startswith(action) and fields(message) == detail
                and fields(row) == ledger, (op, line, detail, ledger))
        if words is not None:
            require(array_words(message) == words, (message, words))
    require(fields(lines[-1]) == dict(host=m.host, free=m.minimum - m.used,
                                      work=m.work, burned=m.burned), lines[-1])
    funding = invoke(cli, 'funding', path).strip()
    key = 'minimum-first-draw' if any(op[0] in ('release', 'draw') for op in ops) else 'minimum-initial'
    require(f'{key}={m.minimum} ' in funding and
            f'limiting-transfer={m.limiting} gate={m.request}' in funding, funding)
    require(f'peak cells={m.peak} slots=0 frames={frames}' in invoke(cli, 'check', path), path)
    path.write_text(source(functions, ops, m.minimum - 1, cells, frames))
    error = invoke(cli, 'check', path, accept=False)
    require(f'pool operation {m.limiting}:' in error and
            f'need {m.request} free steps, only {m.request-1} guaranteed' in error, error)


def repeated(cancel, pair):
    # The sibling stays live while each reservation competes for cells.
    one = [('reserve', 2), ('match', {'ready': [('cancel',) if cancel else ('fill', 7)],
                                      'refused': []})]
    if pair:
        one = [('owners', 'left', 'right'), ('focus', 'left', one), ('focus', 'right', one)]
    shape = ('array, array', '(array, array)') if pair else ('array', 'array')
    functions = {'f0': (*shape, one)}
    for i in range(1, 4):
        functions[f'f{i}'] = (*shape, [('linked', f'f{i-1}')] * 2)
    names = 'ab' if pair else 'a'
    ops = [('array', name) for name in names] + [('push', 'a', 41), ('call', 'f3', names, names)]
    return functions, ops + [('drop', name) for name in names]


def retry(width, cancel):
    # The first helper returns a live reservation. On refusal, try a
    # narrower request with the returned credits. Reverse the arm order
    # for this nested match and close both possible obligations by call.
    close = ('cancel',) if cancel else ('fill', 17)
    fallback = [('reserve', 1),
                ('match', {'ready': [('linked', 'appendOne')], 'refused': []})]
    functions = {
        'book': ('array', 'reservation', [('reserve', width)]),
        'settle': ('pending', 'array', [close]),
        'appendOne': ('pending', 'array', [('fill', 99)]),
        'resolve': ('reservation', 'array', [('match', {
            'refused': fallback, 'ready': [('linked', 'settle')]})]),
        'twice': ('array', 'array', [('linked', 'book'), ('linked', 'resolve')] * 2),
    }
    return functions, [('array', 'a'), ('push', 'a', 41),
                       ('call', 'twice', 'a', 'a'), ('drop', 'a')]


def guarded(test, on_zero, flag, mode):
    # The pending obligation leaves the helper through exactly one arm.
    # A second reservation observes the first arm's refund and spare slots.
    functions = {
        'finish': ('pending, word flag', 'array',
                   [('test', test, on_zero, [('fill', 23)], [('cancel',)])],
                   'grant <= 100, extra_cells <= 0, frames <= 1;',
                   'progress with 0 free_cells; amortized steps <= 2, slots <= 0;'),
        'write': ('array', 'array', [
            ('reserve', 3), ('match', {'ready': [(mode, 'finish', flag)], 'refused': []}),
            ('reserve', 2), ('match', {'refused': [], 'ready': [('fill', 29)]})]),
    }
    return functions, [('array', 'a'), ('push', 'a', 41),
                       ('call', 'write', 'a', 'a'), ('drop', 'a')]


def program(rng, width, cancel):
    def settle():
        return ('cancel',) if rng.randrange(2) else ('fill', rng.getrandbits(32))

    def visit(slot):
        return ('focus', slot, [('reserve', rng.randrange(8)),
                                ('match', {'ready': [settle()], 'refused': []})])

    edits = []
    for _ in range(rng.randint(1, 3)):
        names = rng.sample(['left', 'right'], 2)
        edits += [('owners', *names), visit('left'), visit('right'), ('swap',)]
    functions = {
        'begin': ('array', 'Run', [('reserve', width),
                  ('match', {'ready': [('wrap', 'Open')], 'refused': [('wrap', 'Closed')]})]),
        'endRun': ('Run', 'array', [('match', {'Closed': [], 'Open': [
            ('cancel',) if cancel else ('fill', rng.getrandbits(32))]})]),
        'edit': ('array, array', '(array, array)', edits),
    }
    ops = []
    for name in 'abc':
        ops.append(('array', name))
        ops.extend(('push', name, rng.getrandbits(32)) for _ in range(rng.randrange(4)))
    ops += [('call', 'begin', 'a', 't'), ('release', 3), ('burn', 2),
            ('call', 'edit', 'bc', 'bc'), ('draw', 2),
            ('call', 'endRun', 't', 'a'), ('call', 'edit', 'ab', 'ba')]
    ops += [('drop', name) for name in 'abc']
    return functions, ops


if __name__ == '__main__':
    cli = cli_path(__doc__)
    seed = int(os.environ.get('V_TEST_SEED', secrets.randbits(63)))
    print(f'Owner and pool interpreter using V_TEST_SEED={seed}', flush=True)
    rng = random.Random(seed)
    with client_path() as client:
        for pair in (False, True):
            for cancel in (False, True):
                for cells in (3, 5, 6, 10, 15, 32, 96):
                    check(cli, client, *repeated(cancel, pair), cells)
        for width in (0, 4):
            for cancel in (False, True):
                for cells in (2, 4, 7, 12, 20):
                    check(cli, client, *retry(width, cancel), cells)
        for expr in ('flag', 'flag == 0', '0 == flag', 'flag != 0', '0 != flag'):
            for flag in (0, 2**32 - 1):
                for cells in (5, 6, 12, 13, 14):
                    for mode in ('linked', 'contract'):
                        check(cli, client, *guarded(expr, '==' in expr, flag, mode), cells)
        for width in (0, 1, 5, 20):
            for cancel in (False, True):
                functions, ops = program(rng, width, cancel)
                for cells in (18, rng.randrange(19, 45), 128):
                    try:
                        check(cli, client, functions, ops, cells)
                    except Exception:
                        print(client.read_text())
                        raise
