// A checksum can itself be zero. Use the sum to report whether we appended.
fn checksum(mut array records, word seed) returns word steps infer {
  for x in records { set seed = seed + x; }
  return 0 - seed;
}

proc append(array records, saved check, word value, word seed)
    returns ((array | array) records, saved check) {
  issue records 1;
  match records {
    left {
      fill records value;
      call checksum(records, seed) into check;
      left records array;
    }
    right { right records array; }
  }
}

// Reserve a receipt first. If appending fails, cancel without publishing it.
proc record(array data, array receipts, saved last, word value) {
  reserve receipts 1 {
    call append(data, last, value, 0) as (data, last);
    match data {
      left  { fill receipts last; }
      right { cancel receipts; }
    }
  } else {}
}

pool {
  array journal;
  array receipts;
  word check = 42;
  // At thirteen cells all three records and their receipts fit.
  call record(journal, receipts, check, 0);
  call record(journal, receipts, check, 5);
  call record(journal, receipts, check, 4294967295);
  drop journal;
  drop receipts;
  drop check;
}
