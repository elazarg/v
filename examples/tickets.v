pool steps 37 cells 10 slots 0 frames 2 {
  use "library/tickets.vlib";

  own fn record(Attempt, word x) returns array {
    match {
      Ready { call commit(x); }
      Refused {}
    }
  }
  own fn rollback(Attempt) returns array {
    match {
      Ready { call abort(); }
      Refused {}
    }
  }

  draw 37;
  array a;
  push a 9;
  array b;
  push b 2;

  let older = call begin(a, 2);
  let newer = call acquireThree(b);
  let a = call record(older, 5);
  let b = call rollback(newer);

  read a 0;
  read a 1;
  read a 2;
  read b 0;
  drop a;
  drop b;
}
