"""Exercise the Kruskal session against reachability and Prim's algorithm."""

import heapq
import json
from pathlib import Path
import random
import re
import shutil
from tempfile import TemporaryDirectory

from source import ROOT, expect, invoke, quote, run

GRAPH = ROOT / "examples/graph"
CLIENT = GRAPH / "kruskal.v2"
TAG = 1 << 31
MAX = (1 << 32) - 1


def reachable(adj, start):
    seen, pending = {start}, [start]
    while pending:
        for _, v in adj[pending.pop()]:
            if v not in seen:
                seen.add(v)
                pending.append(v)
    return seen


def minimum_forest(adj):
    """Grow a cheapest tree from each still-unvisited vertex."""
    visited = set()
    total = 0
    for start in range(len(adj)):
        if start in visited:
            continue
        queue = [(0, start)]
        while queue:
            cost, vertex = heapq.heappop(queue)
            if vertex in visited:
                continue
            total += cost
            visited.add(vertex)
            for edge in adj[vertex]:
                heapq.heappush(queue, edge)
    return total


def reference(n, edges):
    adj = [[] for _ in range(n)]
    previous, outcomes = 0, []
    for u, v, cost in edges:
        if u >= n or v >= n:
            outcomes.append(2)
        elif cost < previous:
            outcomes.append(3)
        else:
            previous = cost
            outcomes.append(int(v not in reachable(adj, u)))
            # Include redundant edges too. Prim receives the complete graph.
            adj[u].append((cost, v))
            adj[v].append((cost, u))
    return adj, outcomes, minimum_forest(adj)


def check_components(tree, adj):
    """Any representation of the right components is acceptable."""
    if len(tree) != len(adj):
        raise AssertionError("vertex count changed")
    groups = {}
    for i in range(len(tree)):
        root = i
        for _ in range(len(tree).bit_length()):
            if root >= len(tree):
                raise AssertionError(f"invalid parent {root} in {tree}")
            if tree[root] >= TAG:
                break
            root = tree[root]
        else:
            raise AssertionError(f"cyclic or over-deep component in {tree}")
        groups.setdefault(root, set()).add(i)
    for root, members in groups.items():
        if members != reachable(adj, root) or tree[root] != TAG + len(members) - 1:
            raise AssertionError(f"bad component {members} in {tree}")


def trace(path, *budget):
    output = invoke("trace", path, *budget)
    return [json.loads(xs) for xs in re.findall(r"^drop .*?words=(\[.*?\])", output, re.M)]


def example():
    quote(CLIENT, 1606, 45, 3)
    run(CLIENT, 26, 597, 597, 26, 3)
    invoke("trace", CLIENT, 597, 25, 3, reject=True)
    expect("verified steps=597 cells>=26 frames=3", invoke("check", CLIENT))
    report, verdicts, tree = trace(CLIENT)
    if report != [1, 19] or verdicts != [1, 1, 0, 3, 2, 1]:
        raise AssertionError((report, verdicts))
    # The original pool publishes just the report and forest for this graph.
    fixture = ROOT.parent / "examples/library/kruskal.out"
    if fixture.is_file():
        old = re.findall(r"^drop (?:forest|report) .*?words=(\[.*?\])", fixture.read_text(), re.M)
        if [json.loads(xs) for xs in old[:2]] != [report, tree]:
            raise AssertionError("legacy session differs")


def client(n, edges, initial, retry):
    submissions = "\n".join(f"call record(graph, decisions, {a}, {b}, {cost});"
                            for a, b, cost in edges)
    prepare = "\n".join(f"push report {x};" for x in initial)
    short = "call discardGraph(graph) as (graph);"
    if retry:
        grow = "push report 0; " * (2 - len(initial))
        short = f"""{grow}
          call record(graph, decisions, 0, 1, {MAX});
          call finishGraph(graph, report);
          match graph {{ left {{}} right {{ {short} }} }}"""
    return f'''use "kruskal.vlib";
    pool {{
      array tree;
      repeat {n} {{ push tree 99; }}
      call startGraph(tree);
      array decisions;
      {submissions}
      array report;
      {prepare}
      call finishGraph(graph, report);
      match graph {{ left {{}} right {{ {short} }} }}
      drop report;
      drop decisions;
      drop graph;
    }}'''


def cases():
    yield 0, [], [], False
    yield 1, [(0, 0, MAX), (0, 1, 0), (0, 0, 1)], [55], False
    yield 2, [(0, 2, MAX), (0, 1, 9)], [13, 9, 71, 99], False
    yield 4, [(0, 1, 10), (1, 0, 20), (1, 2, 19), (2, 3, 21)], [17], True
    yield 8, [(i, i+1, MAX) for i in range(7)], [0, 0], False
    yield 16, [(i, i+stride, stride) for stride in [1, 2, 4, 8]
               for i in range(0, 16, 2*stride)] + [(15, 0, 10)], [0, 0], False
    rng = random.Random(1509)
    for i in range(32):
        n = rng.randrange(16)
        weights = [rng.choice([0, MAX, rng.randrange(15), rng.getrandbits(32)])
                   for _ in range(rng.randrange(24))]
        if i % 3:
            weights.sort()
        edges = [(rng.randrange(n+1), rng.randrange(n+1), w) for w in weights]
        yield n, edges, [rng.getrandbits(32) for _ in range(i % 5)], i % 2 == 1


def main():
    example()
    count = 0
    with TemporaryDirectory() as tmp:
        shutil.copy(GRAPH / "kruskal.vlib", tmp)
        path = Path(tmp) / "graph.v2"
        for n, edges, initial, retry in cases():
            path.write_text(client(n, edges, initial, retry))
            report, verdicts, tree = trace(path, 1_000_000, 4096, 5)
            if len(initial) < 2 and retry:
                edges = [*edges, (0, 1, MAX)]
            adj, expected, total = reference(n, edges)
            answer = [total >> 32, total & MAX, *initial[2:]] if len(initial) >= 2 or retry else initial
            if (report, verdicts) != (answer, expected):
                raise AssertionError((n, edges, report, answer, verdicts, expected))
            check_components(tree, adj)
            count += 1
        # A report that is too short must preserve ownership of the session.
        bad = client(2, [], [], False).replace("call discardGraph(graph) as (graph);", "")
        path.write_text(bad)
        invoke("check", path, reject=True)
        path.write_text(CLIENT.read_text().replace("[1,19]", "[0,19]"))
        expect("observed", invoke("check", path, reject=True))
    print(f"Verified the Kruskal example and checked {count} graph sessions with Prim's algorithm.")


if __name__ == "__main__":
    main()
