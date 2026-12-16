// A reservation may outlive its issuer. Exactly one consumer must close it.
proc prepare(array log) returns ((pending | array) log) {
  issue log 4;
}

proc finish(pending slots, word value) returns (array slots) {
  fill slots value;
}

proc append(array log, word value) {
  call prepare(log);
  match log {
    left { call finish(log, value); }
    right { reserve log 1 { fill log value; } else {} }
  }
}

pool {
  array log;
  push log 41;
  array scratch;
  push scratch 9;
  pack log scratch as pair;
  unpack pair as data temp;
  call append(data, len(temp) + 51);
  drop data;
  drop temp;
}
