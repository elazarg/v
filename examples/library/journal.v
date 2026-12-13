// A zero record still appends successfully and produces a zero receipt.
pool steps 56 cells 6 slots 0 frames 3 {
  use "journal.vlib";

  draw 56;
  array log;
  queue receipts;
  call appendRecord(log, 0) then push receipts;
  call appendRecord(log, 5) then push receipts;
  pop receipts;
  pop receipts;
  drop receipts;
  drop log;
}
