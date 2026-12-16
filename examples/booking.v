// One-slot booking. The ticket holds the closing credit until cancellation.
fn order(buffer) {
  reserve 1;
  match {
    left  { tick 3; left buffer; }
    right { tick 2; right pending; }
  }
}

fn releaseTicket(pending) {
  tick 1;
  cancel;
}

fn prepare(buffer) {
  call order;
  tick 1;
  match {
    left  { call releaseTicket; tick 1; left buffer; }
    right { tick 1; right buffer; }
  }
}

// Widths and fill words are literals in this surface language.
fn install8(buffer) {
  call prepare;
  tick 1;
  match {
    left {
      reserve 1;
      tick 1;
      match { left { fill 8; } right {} }
    }
    right {}
  }
}

fn install7(buffer) {
  call prepare;
  tick 1;
  match {
    left {
      reserve 1;
      tick 1;
      match { left { fill 7; } right {} }
    }
    right {}
  }
}

fn main() {
  new;
  push 9;
  call install8;

  // A sibling header uses the last cell of a four-cell budget.
  unit;
  second { new; }
  first { call install7; }

  first { drop; }
  second { drop; }
  ununit;
}
