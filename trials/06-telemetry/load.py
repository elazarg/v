"""Fixed pool generator for the blind trial. All traversal state lives in Session."""


def program(data, args):
    return '\n'.join([
        'pool steps 1000000 cells 1024 slots 0 frames 64 {',
        '  use "session.vlib";',
        '  draw 1000000;',
        '  array data;',
        *(f'  push data {x};' for x in data),
        '  let s = call openSession(data);',
        *(f'  let s = call tick(s, {arg});' for arg in args),
        '  let data = call closeSession(s);',
        '  drop data;',
        '}',
    ])
