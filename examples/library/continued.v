// Retry a blocked journal append, then verify the newly grown buffer.
pool steps 69 cells 5 slots 0 frames 4 {
  use "continued.vlib";

  draw 69;
  array log;
  push log 4294967295;
  queue checks;
  array scratch;
  push scratch 17;

  call appendAndVerify(log, 1) then push checks else {
    drop scratch;
    call appendAndVerify(log, 1) then push checks;
  };

  // The scan includes the newly appended 1, so verification returns zero.
  pop checks;
  drop checks;
  drop log;
}
