#!/usr/bin/env -S python3 -B
"""Check streaming Kruskal outcomes and independently compute its total with Prim."""

from heapq import heappop, heappush
from random import Random

from library_cases import cli_path, client_path, push_capacity
from selection_baseline import array_words, fields
from shortlist import invoke, require


MAX = 2**32 - 1
CHOSEN, REDUNDANT, INVALID, OUT_OF_ORDER = range(1, 5)


def prim(graph):
    """Start a fresh priority queue for each connected component."""
    seen = set()
    total = 0
    for root in range(len(graph)):
        if root in seen:
            continue
        queue = [(0, root)]
        while queue:
            weight, vertex = heappop(queue)
            if vertex in seen:
                continue
            total += weight
            seen.add(vertex)
            for neighbor, cost in graph[vertex]:
                if neighbor not in seen:
                    heappush(queue, (cost, neighbor))
    return total


def reachable(graph, left, right):
    seen = {left}
    pending = [left]
    while pending:
        vertex = pending.pop()
        if vertex == right:
            return True
        for neighbor, _ in graph[vertex]:
            if neighbor not in seen:
                seen.add(neighbor)
                pending.append(neighbor)
    return False


def expected(length, edges):
    graph = [[] for _ in range(length)]
    outcomes = []
    last = 0
    for left, right, weight in edges:
        if left >= length or right >= length:
            outcomes.append(INVALID)
        elif weight < last:
            outcomes.append(OUT_OF_ORDER)
        else:
            last = weight
            outcomes.append(REDUNDANT if reachable(graph, left, right) else CHOSEN)
            graph[left].append((right, weight))
            graph[right].append((left, weight))
    return outcomes, prim(graph)


AUDIT = """
  own fn observe(KruskalEdge, array, word position) returns (Kruskal, array) {
    match first {
      Chosen { second { borrow record(position, 1); } }
      Redundant { second { borrow record(position, 2); } }
      Invalid { second { borrow record(position, 3); } }
      OutOfOrder { second { borrow record(position, 4); } }
    }
  }

  fn record(mut array result, word position, word marker) steps infer {
    if index item = position in result { store result[item] marker; }
  }

  own fn closeReport(KruskalReport) returns (array, array) {
    match {
      Written {}
      TooMany {}
      Short {
        second { reserve 2; match { ready { fill 0; } refused {} } }
        call contract finishKruskal();
        match {
          Written {}
          TooMany {}
          Short { first { call contract discardKruskal(); } }
        }
      }
    }
  }
"""


def probe(cli, path, length, edges, retry=False):
    size = push_capacity(length)
    audit = push_capacity(len(edges))
    report_size = 2 if retry else 4
    peak = max(1 + size + size // 2, size + 2 + audit + audit // 2,
               size + audit + report_size + report_size // 2 + 3,
               size + audit + report_size + 6)
    path.write_text('\n'.join([
        f'pool steps 100000 cells {peak} slots 0 frames 4 {{',
        '  use "kruskal.vlib";',
        AUDIT,
        '  draw 100000;',
        '  array forest;',
        *('  push forest 97;' for _ in range(length)),
        '  array audit;',
        *('  push audit 0;' for _ in edges),
        '  array report;',
        *([] if retry else ['  push report 91;', '  push report 92;', '  push report 93;']),
        '  let graph = call startKruskal(forest);',
        *(line for position, (left, right, weight) in enumerate(edges) for line in (
            f'  let edge = call offerEdge(graph, {left}, {right}, {weight});',
            f'  let (graph, audit) = call observe(edge, audit, {position});',
        )),
        '  let result = call finishKruskal(graph, report);',
        '  let (forest, report) = call closeReport(result);',
        '  drop report;',
        '  drop audit;',
        '  drop forest;',
        '}',
    ]))

    outcomes, total = expected(length, edges)
    lines = invoke(cli, 'trace', path).splitlines()
    report, = [line for line in lines if line.startswith('drop report ')]
    markers, = [line for line in lines if line.startswith('drop audit ')]
    require(array_words(report) == [total >> 32, total & MAX] + ([] if retry else [93]), report)
    require(array_words(markers) == outcomes, (edges, outcomes, markers))

    details = [line.split(' | ') for line in lines if line.startswith('call offerEdge(')]
    require(len(details) == len(outcomes), lines)
    bits = max(1, length.bit_length())
    grants = {CHOSEN: 58 * bits + 128, REDUNDANT: 58 * bits + 128,
              INVALID: 16, OUT_OF_ORDER: 23}
    for (event, ledger), outcome in zip(details, outcomes):
        bill = fields(event)
        usage = fields(ledger)
        require(bill['need'] == grants[outcome] == bill['spent'] + bill['returned'], event)
        require(usage['held'] == 3 and usage['slots'] == usage['burned'] == 0, ledger)
        require(usage['cells'] == size + audit + (0 if retry else report_size) + 6, ledger)
        require('during' not in usage, ledger)
    finish, = [line.split(' | ')[0] for line in lines if line.startswith('call finishKruskal(')]
    require(fields(finish)['held'] == (3 if retry else 0), finish)
    totals = fields(lines[-1])
    require(totals['free'] + totals['work'] == 100000 and totals['burned'] == 0, lines[-1])


def check_opaque(cli, path):
    path.write_text('''
pool steps 100 cells 8 slots 0 frames 2 {
  use "kruskal.vlib";
  own fn openPrivate(Kruskal) returns array {
    match {
      Active { take last; take high; take low; }
      Oversize {}
    }
  }
  draw 100;
}
''')
    message = invoke(cli, 'check', path, accept=False)
    require('private' in message, message)


def generated(length):
    rng = Random(length)
    # Leave the final vertex isolated and use parallel edges and self-loops.
    vertices = range(max(1, length - 1))
    edges = [(rng.choice(vertices), rng.choice(vertices), rng.choice((0, 1, 8, MAX)))
             for _ in range(length * 5)]
    return sorted(edges, key=lambda edge: edge[2])


if __name__ == '__main__':
    cli = cli_path(__doc__)
    with client_path('kruskal', 'forest') as path:
        probe(cli, path, 0, [])
        probe(cli, path, 0, [(0, 0, MAX)])
        probe(cli, path, 1, [(0, 0, 2), (0, 0, 1), (MAX, 0, 0)])
        probe(cli, path, 4, [(0, 1, 1), (0, 0, 4), (1, 2, 3), (1, MAX, MAX),
                             (1, 2, 4), (MAX, 2, 0), (2, 3, 5)])
        probe(cli, path, 4, [(0, 1, MAX), (1, 2, MAX), (2, 3, MAX)], retry=True)
        for length in (2, 3, 7, 8, 9, 16, 33):
            probe(cli, path, length, generated(length))
        check_opaque(cli, path)
    print('Kruskal outcomes, exact Prim totals and resource bounds passed.')
