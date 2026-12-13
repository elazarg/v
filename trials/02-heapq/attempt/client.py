"""Bind literal inputs and the scalar K to fixed V pool operations."""
from pathlib import Path

NAMES = {'nsmallest': ['values'], 'nlargest': ['values'], 'merge': ['left', 'right'],
         'cheapest_quotes': ['first', 'second'], 'highest_readings': ['readings']}

def render(operation, args, budget=10000000, cells=8192):
    template = Path(__file__).with_name(operation + '.pool').read_text()
    names = NAMES[operation]
    if operation != 'merge':
        k, *args = args
        template = template.replace('K', str(k))
    lines = [f'pool steps {budget} cells {cells} slots 0 frames 2 {{',
             '  use "selection.vlib";', f'  draw {budget};']
    for name, words in zip(names, args, strict=True):
        lines.append(f'  array {name};')
        lines.extend(f'  push {name} {word};' for word in words)
    lines.append('  array out;')
    lines.extend('  ' + line for line in template.splitlines())
    lines.append('  drop out;')
    lines.extend(f'  drop {name};' for name in reversed(names))
    return '\n'.join([*lines, '}', ''])
