use "submit.vlib";

// Archive one representative of this run even when all four copies fit.
// The compact fallback needs the scratch record retired by this caller.
pool steps 50 cells 7 frames 2 delivers ([41,52], []) {
  array log;
  push log 41;
  array scratch;
  push scratch 9;
  call submitSamples(log, scratch, 52);
  if len(log) == 5 {
    repeat 3 { trim log; }
  } else {
    trim scratch;
  }
  drop log;
  drop scratch;
}
