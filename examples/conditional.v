// Set the register to one when it is zero. An already positive value costs one step to inspect.
fn ensure_positive(n) steps exact ifzero(2, 1) {
  ifzero { inc; } else {}
}

// The first iteration can change the cost of later iterations.
fn ensure_each_iteration(n) steps at_most ifzero(1 + 3*n, 1 + 2*n) {
  repeat n {
    ifzero { inc; } else {}
  }
}
