fn step(n) steps exact 1 {
  inc;
}

// Leave two steps of slack in the exported budget.
fn worker(n) steps at_most 3*n + 3 frames 1 {
  repeat n { call step; }
}

pool steps 25 cells 0 slots 1 frames 1 {
  draw 20;
  spawn job worker(3, 4);
  grant job 13;
  dispatch job;
  release 5;
}
