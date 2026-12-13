// A scratch record blocks growth. Only the successful retry queues a receipt.
pool steps 69 cells 5 slots 0 frames 3 {
  use "journal.vlib";

  draw 43;
  array log;
  push log 4294967295;
  queue receipts;
  array scratch;
  push scratch 17;
  call appendRecord(log, 1) then push receipts else {
    drop scratch;
    call appendRecord(log, 1) then push receipts;
  };

  // Inspect the checksum of the committed two-word journal.
  draw 26;
  call checksum(log, 0);
  pop receipts;
  drop receipts;
  drop log;
}
