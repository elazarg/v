// A positive entry needs a budget of four. The final register reveals what was spent.
fn settle(n) steps infer frames 0 spent ifzero(2, 4) {
  dec;
  ifzero {} else { inc; inc; }
}

// The inferred receipt includes the call tick.
fn forward(n) steps infer frames 1 {
  call settle;
}

// A zero result leaves two extra steps for the continuation.
fn balance(n) steps exact 6 frames 1 {
  call settle;
  ifzero { inc; inc; } else {}
}

// The two totals differ, but neither execution requires seven steps.
fn unequal(n) steps infer {
  call settle;
  ifzero { inc; } else {}
}
