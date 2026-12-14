"""Alternative proofs propagate across linked calls and stop at a public boundary."""
from pathlib import Path
import sys
import tempfile

from shortlist import invoke, require


LINKED = """
own fn cut(array, word n) returns patch { trim n; }
own fn middle(array, word n) returns patch { call cut(n); }
own fn narrow(array, word n) returns patch
prove { grant <= n + 5, extra_cells <= 0, frames <= 3; } { call middle(n); }
own fn wide(array, word n) returns patch
prove { grant <= capacity + 5, extra_cells <= 0, frames <= 3; } { call middle(n); }
"""
PUBLIC = """
own fn published(array, word n) returns patch
prove { grant <= n + 3, extra_cells <= 0, frames <= 1; progress with 0 free_cells; } {
  trim n;
}
own fn client(array, word n) returns patch
prove { grant <= capacity + 4, extra_cells <= 0, frames <= 2; } {
  call contract published(n);
}
"""


def main(cli, path):
    path.write_text(LINKED)
    summary = invoke(cli, 'check', path)
    for name, cost in [('narrow', 'n + 5'), ('wide', 'capacity + 5')]:
        require(f'own {name}(array, word n) returns patch grant at_most {cost} ' in summary, summary)
    path.write_text(LINKED.replace('grant <= capacity + 5', 'net_debit <= capacity + 5'))
    invoke(cli, 'check', path)
    # Even when both private prices fit a looser published grant, only
    # the published grant is available to the caller.
    for source in (LINKED.replace('capacity + 5', 'capacity + 4'), PUBLIC,
                   PUBLIC.replace('n + 3', 'n + capacity + 3')):
        path.write_text(source)
        require('grant: cannot prove' in invoke(cli, 'check', path, accept=False), source)
    # The implementation qualifies once it publishes the capacity price.
    path.write_text(PUBLIC.replace('n + 3', 'capacity + 3'))
    invoke(cli, 'check', path)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        main(Path(sys.argv[1]), Path(tmp) / 'trims.vlib')
