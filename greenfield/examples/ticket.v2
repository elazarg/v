use "lib/ticket.vlib";

proc submit((Ticket | array) attempt, word sample) returns (array attempt) {
  match attempt {
    left  { call redeem(attempt, sample); }
    right { push attempt sample; }
  }
}

pool {
  array log;
  push log 41;
  call order(log);
  call submit(log, 52);
  drop log;
}
