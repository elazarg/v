// Each pair holds a meter ID and its pending count. Leave a lone ID untouched.
pool steps 120 cells 13 slots 0 frames 2 {
  fn clearAt(mut array meters, word pos) returns word steps infer {
    let count = 0;
    if index i = pos in meters {
      load meters[i] into count;
      store meters[i] 0;
    }
    return count;
  }

  fn collectCounts(mut array meters, word pos) returns word steps infer {
    let total = 0;
    let count = 0;
    repeat len(meters) prove { amortize pos by 2; } {
      if pos > 4294967293 { break; }
      if index slot = pos + 1 in meters {
        call clearAt(meters, pos + 1) into count;
        set total = total + count;
        set pos = pos + 2;
      } else { break; }
      next;
    }
    return total;
  }

  draw 120;
  array meters;
  push meters 11;
  push meters 9;
  push meters 25;
  push meters 4;
  push meters 38;
  call collectCounts(meters, 0);
  drop meters;
}
