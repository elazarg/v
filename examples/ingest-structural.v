// The structural experiment charges a full loan gate before the sample test.
fn appendReading(buffer) {
  loanGate 5;
  tick 1;
  reserve 1;
  match {
    left { fill 31; tick 1; left buffer; }
    right { right buffer; }
  }
}

fn tryReading(buffer) {
  tick 1;
  call appendReading;
}

fn submit((buffer, buffer)) {
  tick 1;
  first { call tryReading; }
  tick 1;
  dist;
  match {
    left { tick 1; second { trim; } tick 1; }
    right {}
  }
}

fn appendHeartbeat(buffer) {
  loanGate 5;
  tick 3;
  left buffer;
}

fn heartbeat(buffer) {
  loanGate 12;
  tick 3;
  call appendHeartbeat;
  match { left { tick 3; } right { tick 1; } }
}

fn main() {
  new; push 11; push 23;
  unit; second { new; push 42; }
  unit; second { new; push 99; }
  first {
    call submit;
    swap; first { testLen 1; } dist;
    match {
      left { swap; left (buffer, buffer); }
      right { swap; right (buffer, buffer); }
    }
  }
  dist;
  match {
    left { second { drop; } ununit; call submit; }
    right { second { drop; } ununit; }
  }
  first { call heartbeat; }
  second { drop; } ununit; drop;
}
