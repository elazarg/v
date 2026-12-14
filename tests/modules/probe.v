pool steps 16 cells 5 slots 0 frames 2 {
  use "prepare.vlib";
  own fn recover(Attempt) returns array {
    match { Ready { call contract releaseTicket(); } Refused {} }
  }
  draw 16;
  array a;
  push a 9;
  let request = call order(a, 2);
  let a = call recover(request);
  drop a;
}
