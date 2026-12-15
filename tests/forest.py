#!/usr/bin/env -S python3 -B
"""Compare the fixed-size forest's operations with a flat component model."""

from collections import Counter
from random import Random

from library_cases import cli_path, client_path, push_capacity
from selection_baseline import array_words, fields
from shortlist import invoke, require


ROOT_MARKER = 2**31
INVALID = 2**32 - 1


def cases(length):
    # Equal-size merges build paths to the full logarithmic depth.
    operations = [('init',)]
    width = 1
    while width < length:
        operations.extend(('union', left, left + width)
                          for left in range(0, length - width, 2 * width))
        width *= 2
    operations.extend(('find', vertex) for vertex in reversed(range(length)))
    operations.extend([
        ('connected', 0, 0), ('union', 0, 0),
        ('union', 0, length), ('union', length, 0),
        ('connected', length, length), ('find', length),
        ('find', ROOT_MARKER), ('find', INVALID),
    ])
    operations.append(('init',))
    if length >= 3:
        # Merge an isolated first vertex into a larger second component.
        operations.extend([('union', 0, 1), ('union', 2, 1)])
    random = Random(length)
    vertices = [*range(length), length, ROOT_MARKER, INVALID]
    for _ in range(80):
        name = random.choice(('find', 'union', 'connected'))
        first = random.choice(vertices)
        if name == 'find':
            operations.append((name, first))
        else:
            operations.append((name, first, random.choice(vertices)))
    return operations


def call_text(operation):
    name, *arguments = operation
    operands = ''.join(f', {word}' for word in arguments)
    return f'call forest_{name}(forest{operands})'


def path_to_root(words, start):
    path = [start]
    while words[path[-1]] < ROOT_MARKER:
        parent = words[path[-1]]
        require(parent < len(words) and parent not in path, (start, path, words))
        path.append(parent)
    return path


def check_case(cli, path, length):
    operations = cases(length)
    capacity = push_capacity(length)
    peak = 1 + capacity + capacity // 2
    path.write_text('\n'.join([
        f'pool steps 100000 cells {peak} slots 0 frames 2 {{',
        '  use "forest.vlib";',
        '  draw 100000;',
        '  array forest;',
        *('  push forest 97;' for _ in range(length)),
        *(f'  {call_text(operation)};' for operation in operations),
        '  drop forest;',
        '}',
    ]))
    lines = invoke(cli, 'trace', path).splitlines()
    events = [line for line in lines if line.startswith('call ')]
    require(len(events) == len(operations), events)

    # The oracle uses a flat label per vertex. A merge replaces every
    # occurrence of the losing label, independent of the forest's links.
    labels = list(range(length))
    previous = [97] * length
    bits = max(1, length.bit_length())
    grants = {'init': 3 * length + 1, 'find': 29 * bits + 19,
              'union': 58 * bits + 107, 'connected': 58 * bits + 77}
    for operation, event in zip(operations, events):
        name, *arguments = operation
        detail, ledger = map(fields, event.split(' | ', 1))
        require(event.startswith(f'{call_text(operation)} -> ok '), event)
        require(detail['reserved'] == grants[name] == detail['spent'] + detail['returned'], event)
        require(detail['capacity'] == capacity and detail['length'] == length, event)
        require(ledger['cells'] == capacity + 1 and 'during' not in ledger, event)
        require(ledger['work'] == detail['spent'] + 1 and ledger['slots'] == 0, event)
        require(ledger['host'] == ledger['held'] == ledger['burned'] == 0, event)

        words = array_words(event)
        require(len(words) == length, event)
        valid = all(vertex < length for vertex in arguments)
        compressed = {}
        if name == 'init':
            labels = list(range(length))
            require('result' not in detail, event)
        elif not valid:
            require(words == previous, event)
            require(detail['result'] == (INVALID if name == 'find' else 0), event)
        else:
            for vertex in arguments:
                old_path = path_to_root(previous, vertex)
                compressed.update((node, old_path[-1]) for node in old_path[:-1])
            first = labels[arguments[0]]
            if name == 'find':
                require(detail['result'] == first, event)
            else:
                second = labels[arguments[1]]
                if name == 'connected':
                    require(detail['result'] == (first == second), event)
                else:
                    require(detail['result'] == (first != second), event)
                    if first != second:
                        if labels.count(first) < labels.count(second):
                            first, second = second, first
                        labels = [first if label == second else label for label in labels]
                        compressed[second] = first

        sizes = Counter(labels)
        for vertex, label in enumerate(labels):
            links = path_to_root(words, vertex)
            require(len(links) <= bits and links[-1] == label, event)
            require(words[label] == ROOT_MARKER + sizes[label] - 1, event)
        for vertex, parent in compressed.items():
            require(words[vertex] == parent, event)
        previous = words

    drop = lines[-2]
    require(drop.startswith('drop forest ') and fields(drop)['cells'] == 0, drop)
    total = fields(lines[-1])
    require(total['free'] + total['work'] == 100000 and total['burned'] == 0, lines[-1])
    frame_error = invoke(cli, 'check', path, '--frames', '1', accept=False)
    require('frame' in frame_error, frame_error)


if __name__ == '__main__':
    cli = cli_path(__doc__)
    with client_path('forest') as path:
        for length in (0, 1, 2, 3, 7, 8, 9, 31, 32, 33, 64, 129):
            check_case(cli, path, length)
    print('Disjoint-set partitions, compression and resource bounds passed.')
