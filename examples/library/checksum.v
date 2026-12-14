// Append a check word so the page number, payload and check word sum to zero.
pool steps 100 cells 8 slots 0 frames 2 {
  fn sum(mut array data, word seed) returns word steps infer {
    for item in data { set seed = seed + item; }
    return seed;
  }

  exits Page { Sealed(array); Full(array); }

  own fn seal(array, word page) returns Page
  prove {
    grant <= 6*capacity + 16, frames <= 2;
    on Full net_debit <= 5*capacity + 11, extra_cells <= 0;
    progress with 0 free_cells;
  } {
    borrow sum(page) into total;
    reserve 1;
    match {
      ready { fill 0 - total; wrap Page.Sealed; }
      refused { wrap Page.Full; }
    }
  }

  own fn unpack(Page) returns array {
    match { Sealed {} Full {} }
  }

  draw 100;
  array data;
  push data 7;
  push data 10;
  word previous = 40;
  if len(data) > 0 {
    let result = call seal(data, word previous + 1);
    let data = call unpack(result);
    call sum(data, word previous + 1) then word residue;
    drop residue;
  } else {};
  drop previous;
  drop data;
}
