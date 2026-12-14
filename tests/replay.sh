#!/usr/bin/env bash
# Run after lake build. Each command regenerates the development report
# from V source and fixed input data without modifying the recorded files.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
v=.lake/build/bin/v
python3 -B trials/01-bisect/score.py "$v" --search >"$scratch/search-spare.json"
diff -u trials/01-bisect/search-spare.json "$scratch/search-spare.json"
printf 'Sorted-array development replay matched.\n'
python3 -B trials/02-heapq/development.py "$v" --guards >"$scratch/guards-spare.json"
diff -u trials/02-heapq/guards-spare.json "$scratch/guards-spare.json"
printf 'Selection and merge development replay matched.\n'
python3 -B trials/02-heapq/development.py "$v" --bounded >"$scratch/bounded-spare.json"
diff -u trials/02-heapq/bounded-spare.json "$scratch/bounded-spare.json"
printf 'Bounded selection development replay matched.\n'
python3 -B trials/02-heapq/development.py "$v" --heap >"$scratch/heap.json"
diff -u trials/02-heapq/heap.json "$scratch/heap.json"
printf 'Heap selection development replay matched.\n'
python3 -B trials/03-parcel-audit/score.py "$v" >"$scratch/parcel.json"
diff -u trials/03-parcel-audit/results.json "$scratch/parcel.json"
printf 'Parcel client replay matched both providers.\n'
python3 -B trials/03-parcel-audit/development.py "$v" >"$scratch/parcel-development.json"
diff -u trials/03-parcel-audit/development.json "$scratch/parcel-development.json"
printf 'Computed parcel audit matched both providers.\n'
python3 -B trials/04-latency/score.py "$v" >"$scratch/latency.json"
diff -u trials/04-latency/results.json "$scratch/latency.json"
python3 -B trials/04-latency/boundaries.py "$v" >"$scratch/latency-boundaries.json"
diff -u trials/04-latency/boundaries.json "$scratch/latency-boundaries.json"
printf 'Latency review matched both providers and all three budget boundaries.\n'
python3 -B trials/05-clipping/score.py "$v" >"$scratch/clipping.json"
diff -u trials/05-clipping/results.json "$scratch/clipping.json"
python3 -B trials/05-clipping/boundaries.py "$v" >"$scratch/clipping-boundaries.json"
diff -u trials/05-clipping/boundaries.json "$scratch/clipping-boundaries.json"
printf 'Sensor clipping matched both providers, call ranks, work bounds and resource boundaries.\n'
python3 -B trials/06-telemetry/score.py "$v" >"$scratch/telemetry.json"
diff -u trials/06-telemetry/results.json "$scratch/telemetry.json"
python3 -B trials/06-telemetry/contrast.py "$v" >"$scratch/contrast.json"
diff -u trials/06-telemetry/contrast.json "$scratch/contrast.json"
printf 'Telemetry ownership results and prefix observations reproduced.\n'
python3 -B trials/06-telemetry/development/replay.py "$v" >"$scratch/telemetry-development.json"
diff -u trials/06-telemetry/development/results.json "$scratch/telemetry-development.json"
printf 'Telemetry development layout, prefix results and storage overhead reproduced.\n'
python3 -B trials/06-telemetry/private/replay.py "$v" >"$scratch/telemetry-private.json"
diff -u trials/06-telemetry/private/results.json "$scratch/telemetry-private.json"
printf 'Private telemetry state, access traces and prefix results reproduced.\n'
python3 -B trials/07-intake/score.py "$v" >"$scratch/intake.json"
diff -u trials/07-intake/results.json "$scratch/intake.json"
printf 'Frozen intake attempt reproduced with both providers.\n'
python3 -B trials/07-intake/development/replay.py "$v" >"$scratch/intake-development.json"
diff -u trials/07-intake/development/results.json "$scratch/intake-development.json"
printf 'Intake development replay matched both providers, including suffix work probes.\n'
python3 -B trials/07-intake/development/modular.py "$v" >"$scratch/intake-modular.json"
diff -u trials/07-intake/development/modular.json "$scratch/intake-modular.json"
printf 'Intake contract proofs and provider-specific receipts matched.\n'
python3 -B trials/07-intake/development/residuals.py "$v" >"$scratch/intake-residuals.json"
diff -u trials/07-intake/development/residuals.json "$scratch/intake-residuals.json"
printf 'Intake net debit and growth comparisons reproduced.\n'
python3 -B trials/07-intake/development/limited.py "$v" >"$scratch/intake-limited.json"
diff -u trials/07-intake/development/limited.json "$scratch/intake-limited.json"
printf 'Limited intake scans and admission boundaries reproduced.\n'
python3 -B trials/08-reports/score.py "$v" >"$scratch/reports.json"
diff -u trials/08-reports/results.json "$scratch/reports.json"
printf 'Audited device reports matched both providers and all shared-space outcomes.\n'
stock=trials/09-stock
(
  cd "$stock"
  sha256sum --quiet -c protocol.sha256 hidden/task.sha256 scorer.sha256 submission.sha256 audit.sha256 results.sha256
  python3 -B hidden/oracle.py | cmp - hidden/cases.json
)
python3 -B "$stock/score.py" "$v" >"$scratch/stock.json"
diff -u "$stock/results.json" "$scratch/stock.json"
for test in audit modular; do
  python3 -B "$stock/$test.py" "$v" >"$scratch/$test.json"
done
diff -u "$stock/prefixes.json" "$scratch/audit.json"
diff -u "$stock/modular.json" "$scratch/modular.json"
printf 'Stock transfers matched both submissions, all prefixes and the contract control.\n'
