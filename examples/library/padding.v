// Padding is optional. If a nonempty pad fails, try to write one marker.
// A zero count must work in the two-frame mode even with no spare storage.
pool steps 12 cells 1 slots 0 frames 2 {
  use "tickets.vlib";

  own fn marker(array) returns array {
    call begin(1);
    match {
      Ready { call commit(255); }
      Refused {}
    }
  }

  own fn pad(array, word count) returns array
  prove { when count == 0 infer; } {
    call begin(count);
    match {
      Ready { call commit(0); }
      Refused { call marker(); }
    }
  }

  draw 12;
  array bytes;
  let bytes = call pad(bytes, 0);
  drop bytes;
}
