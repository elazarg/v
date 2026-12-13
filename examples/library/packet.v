// Append a check word so the packet sums to zero modulo 2^32.
pool steps 80 cells 8 slots 0 frames 1 {
  fn checkword(mut array buf, word sum) returns word steps infer {
    for word in buf {
      set sum = sum + word;
    }
    return 0 - sum;
  }

  draw 80;
  array payload;
  push payload 4294967295;
  push payload 3;
  call checkword(payload, 0) then push payload;

  // Record the intact packet's check, then alter one word and check again.
  queue checks;
  call checkword(payload, 0) then push checks;
  write payload 1 4;
  call checkword(payload, 0) then push checks;
  pop checks;
  pop checks;
  drop checks;
  drop payload;
}
