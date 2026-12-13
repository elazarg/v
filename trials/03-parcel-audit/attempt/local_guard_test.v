pool steps 30 cells 3 slots 0 frames 1 {
  fn audit_guard_probe(mut array dst, array input, word size_low, word size_high) steps infer {
    let pair_possible = ((size_low >= 2) + (size_high != 0)) != 0;
    if pair_possible == 0 { return; }
    for x in input { emit dst x; }
  }
  draw 30;
  array dst;
  array input;
  call audit_guard_probe(dst, input, 1, 0);
  drop input;
  drop dst;
}
