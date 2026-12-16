#!/usr/bin/env bash
# Run after lake build. Each command regenerates the development report
# from V source and fixed input data without modifying the recorded files.
set -euo pipefail
# Frozen reports compare the original one-line diagnostics. Source
# locations for generated fixtures are checked separately by the CLI suite.
export V_DIAGNOSTICS=short
if [[ $# == 2 && $1 == --baseline ]]; then
  baseline=$(cd -- "$2" && pwd)
elif [[ $# != 0 ]]; then
  printf 'usage: bash tests/replay.sh [--baseline DIR]\n' >&2
  exit 2
fi
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
# Keep the same executable for every case, even if another build relinks v.
v="$scratch/v"
if [[ $# == 2 ]]; then
  # Verify the actual copy passed to every scorer. A missing archive or
  # a changed checkout cannot fall back to the development executable.
  cp "$baseline/v" "$v"
  cp "$baseline/before.json" "$scratch/before.json"
  python3 -B tests/freeze_trial.py verify "$scratch/before.json" "$v"
  printf 'Replaying with the verified snapshot checker.\n'
else
  cp .lake/build/bin/v "$v"
  printf 'Compatibility replay with the current checker.\n'
fi

replay() {
  local expected=$1 script=$2
  shift 2
  python3 -B "$script" "$v" "$@" >"$scratch/result.json"
  diff -u "$expected" "$scratch/result.json"
}

replay trials/01-bisect/search-spare.json trials/01-bisect/score.py --search
printf 'Sorted-array development replay matched.\n'
replay trials/02-heapq/guards-spare.json trials/02-heapq/development.py --guards
printf 'Selection and merge development replay matched.\n'
replay trials/02-heapq/bounded-spare.json trials/02-heapq/development.py --bounded
printf 'Bounded selection development replay matched.\n'
replay trials/02-heapq/heap.json trials/02-heapq/development.py --heap
printf 'Heap selection development replay matched.\n'
replay trials/03-parcel-audit/results.json trials/03-parcel-audit/score.py
printf 'Parcel client replay matched both providers.\n'
replay trials/03-parcel-audit/development.json trials/03-parcel-audit/development.py
printf 'Computed parcel audit matched both providers.\n'
replay trials/04-latency/results.json trials/04-latency/score.py
replay trials/04-latency/boundaries.json trials/04-latency/boundaries.py
printf 'Latency review matched both providers and all three budget boundaries.\n'
replay trials/05-clipping/results.json trials/05-clipping/score.py
replay trials/05-clipping/boundaries.json trials/05-clipping/boundaries.py
printf 'Sensor clipping matched both providers, call ranks, work bounds and resource boundaries.\n'
# Keep the original observation. One empty run reached depth 1 but
# needed the 2-frame tick reservation to pass the entry gate.
python3 -B - trials/06-telemetry/results.json >"$scratch/telemetry.json" <<'PYTHON'
import json, sys
with open(sys.argv[1]) as file:
    report = json.load(file)
case, = (c for c in report['primary']['cases'] if c['id'] == 'empty_with_commands')
if case['frames'] != 1:
    raise ValueError('archived telemetry frame count changed')
case['frames'] = 2
print(json.dumps(report, sort_keys=True, indent=2))
PYTHON
replay "$scratch/telemetry.json" trials/06-telemetry/score.py
replay trials/06-telemetry/contrast.json trials/06-telemetry/contrast.py
printf 'Telemetry ownership results and prefix observations reproduced.\n'
replay trials/06-telemetry/development/results.json trials/06-telemetry/development/replay.py
printf 'Telemetry development layout, prefix results and storage overhead reproduced.\n'
replay trials/06-telemetry/private/results-progress.json trials/06-telemetry/private/replay.py
printf 'Private telemetry state, access traces and prefix results reproduced.\n'
replay trials/07-intake/results.json trials/07-intake/score.py
printf 'Frozen intake attempt reproduced with both providers.\n'
# Reordering and matching a sibling now retain reservation potential.
# Check the archived bounds before projecting the tighter constants into
# temporary expectations. Every other field, including receipts, must match.
python3 -B - "$scratch" <<'PYTHON'
import json, sys
from pathlib import Path
archive = Path('trials/07-intake/development')
report = json.loads((archive / 'results.json').read_text())
limited = json.loads((archive / 'limited.json').read_text())

def finish(grant, peak, mode='original'):
    rates = '31*capacity + 17*actual' if mode == 'original' else '15*capacity + 15*actual'
    return ('own finishBatch((array, array), word actual) returns (array, array) '
            f'grant at_most {rates} + {grant} extra_cells at_most 23*capacity + actual + {peak} frames 5')

for provider, old, new in [('direct', 103, 91), ('tickets', 112, 100)]:
    contracts = report[provider]['frozen']['contracts']
    bounds = limited['providers'][provider]['finish_bounds']
    for rows, key, mode in [(contracts, 1, 'original'), (bounds, 'original', 'original'),
                            (bounds, 'limited', 'limited')]:
        if rows[key] != finish(old, 42, mode):
            raise ValueError(f'archived {provider} intake bound changed')
        rows[key] = finish(new, 18, mode)

for name, data in [('intake', report), ('limited', limited)]:
    (Path(sys.argv[1]) / (name + '.json')).write_text(json.dumps(data, sort_keys=True, indent=2) + '\n')
PYTHON
replay "$scratch/intake.json" trials/07-intake/development/replay.py
printf 'Intake development replay matched both providers, including suffix work probes.\n'
replay trials/07-intake/development/modular.json trials/07-intake/development/modular.py
printf 'Intake contract proofs and provider-specific receipts matched.\n'
replay trials/07-intake/development/residuals.json trials/07-intake/development/residuals.py
printf 'Intake net debit and growth comparisons reproduced.\n'
replay "$scratch/limited.json" trials/07-intake/development/limited.py
printf 'Limited intake scans and admission boundaries reproduced.\n'
replay trials/08-reports/results.json trials/08-reports/score.py
printf 'Audited device reports matched both providers and all shared-space outcomes.\n'
stock=trials/09-stock
(
  cd "$stock"
  sha256sum --quiet -c protocol.sha256 hidden/task.sha256 scorer.sha256 submission.sha256 audit.sha256 results.sha256
  python3 -B hidden/oracle.py | cmp - hidden/cases.json
)
replay "$stock/results.json" "$stock/score.py"
replay "$stock/prefixes.json" "$stock/audit.py"
replay "$stock/modular.json" "$stock/modular.py"
printf 'Stock transfers matched both submissions, all prefixes and the contract control.\n'
queue=trials/10-print
(
  cd "$queue"
  sha256sum --quiet -c protocol.sha256 scorer.sha256 submission.sha256 results.sha256
  (cd task && sha256sum --quiet -c SHA256SUMS)
)
replay "$queue/provider-probes.json" "$queue/providers.py"
# The archived rejection requires the frozen checker. Current V accepts the same source.
replay "$queue/development/unchanged.json" "$queue/score.py"
replay "$queue/development/funding.json" "$queue/audit.py"
replay "$queue/development/compact.json" "$queue/development.py"
replay "$queue/development/scalar.json" "$queue/scalar.py"
printf 'Print queue matched both providers, all prefixes and opening credit boundaries.\n'

python3 -B trials/11-histogram/replay.py "$v"
python3 -B trials/12-changes/replay.py "$v"

# Trial 13 records diagnostics with locations. Replay both the independent
# submission and the separately authored development implementation.
(
  unset V_DIAGNOSTICS
  cd trials/13-cross-model
  sha256sum --quiet -c frozen.sha256 submission.sha256
  replay results.json score.py "$(cat final.txt)"
  replay development/results.json score.py development/table.vlib
  replay development/results.json score.py development/amortized.vlib
  python3 -B development/compare.py "$v"
  python3 -B development/regression.py "$v"
)
printf 'Descriptor shaping matched the archived score, controls and cost comparison.\n'

(
  cd trials/14-enrollment
  sha256sum --quiet -c inputs.sha256
  replay results.json score.py
)
printf 'Enrollment summaries, owner distribution, cleanup and control reproduced.\n'

(
  cd trials/15-queue-service
  sha256sum --quiet -c inputs.sha256
  replay results.json score.py attempt-1.vlib
  replay control.json score.py ignore-limit.vlib
  "$v" trace ticks.v | grep -Fx 'total host=0 free=0 work=144 burned=0'
  "$v" trace delivered.v | grep -Fx 'total host=0 free=0 work=148 burned=0'
  if "$v" trace ticks.v --draw 143 >"$scratch/short" 2>&1; then exit 1; fi
  grep -Fx 'ticks.v: pool operation 9: need 1 free steps, only 0 guaranteed' "$scratch/short"
  if "$v" trace ticks.v --cells 6 >"$scratch/short" 2>&1; then exit 1; fi
  grep -Fx 'ticks.v: pool operation 5: need 7 cells, capacity 6 (5 after + 2 temporary)' "$scratch/short"
)
printf 'Queue service data, funding, cleanup and the faulty control reproduced.\n'

if [[ $# == 2 ]]; then
  # Catch edits to the copied checker or recorded inputs during scoring.
  python3 -B tests/freeze_trial.py verify "$scratch/before.json" "$v"
fi
