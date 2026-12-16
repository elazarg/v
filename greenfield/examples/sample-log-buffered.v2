fn appendFour(buffer) {
  unit;
  second { save 52; }
  tick 2;
  first { reserve 4; }
  dist;
  tick 2;
  match {
    left  { fillSaved; left buffer; }
    right { second { release; } ununit; right buffer; }
  }
}

fn appendOne(buffer) {
  unit;
  second { save 52; }
  tick 2;
  first { reserve 1; }
  dist;
  tick 2;
  match {
    left  { fillSaved; left buffer; }
    right { second { release; } ununit; right buffer; }
  }
}

// The client is identical for both providers.
fn submit((buffer, buffer)) {
  tick 1;
  first { call appendFour; }
  tick 1;
  dist;
  match {
    left {
      tick 2;
      second { trim; }
    }
    right {
      tick 1;
      first {
        call appendOne;
        tick 1;
        match { left {} right {} }
      }
    }
  }
}

fn main() {
  new;
  push 41;
  unit;
  second { new; push 9; }
  call submit;
  first { drop; }
  second { drop; }
  ununit;
}
