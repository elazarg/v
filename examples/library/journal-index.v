// Appending 7 to [2^32 - 7] makes the new check word exactly zero.
// With one fewer cell, refusal leaves both the log and the old check intact.
pool steps 47 cells 6 slots 0 frames 5 {
  use "journal-index.vlib";

  own fn record(array, array, word item) returns (array, array)
  prove { progress with 0 free_cells; } {
    call contract appendIndexed(item);
    match {
      Indexed {}
      Unindexed {}
      Full {}
    }
  }

  draw 47;
  array log;
  push log 4294967289;
  array index;
  push index 7;
  let (log, index) = call record(log, index, 7);
  drop log;
  drop index;
}
