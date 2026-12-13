"""Replay a prefix without encoding any of the policy or oracle in the pool."""

NAMES = ('primary', 'overflow')


def program(case, count):
    lines = [
        f"pool steps 10000000 cells {case['pool_cells']} slots 0 frames 64 {{",
        '  use "client.vlib";',
        '  draw 10000000;',
    ]
    for name in NAMES:
        lines.append(f'  array {name};')
    for name, words in zip(NAMES, case['initial'], strict=True):
        lines.extend(f'  push {name} {word};' for word in words)
    for call in case['calls'][:count]:
        args = ', '.join(map(str, call['args']))
        lines.append(f"  let (primary, overflow) = call {call['name']}(primary, overflow, {args});")
    lines.extend(f'  drop {name};' for name in NAMES)
    return '\n'.join(lines + ['}', ''])
