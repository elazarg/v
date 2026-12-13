pool steps 1000 cells 8 slots 0 frames 3 {
  use "shortlist.vlib";
  fn audit_limit(mut array report, word k, word n) returns word steps infer {
    return select(k < (n / 2), k, n / 2);
  }
  draw 1000;
  array report;
  array low;
  array weights;
  let p = call audit_limit(report, 3, 4);
  call smallest(low, weights, p);
  drop low;
  drop weights;
  drop report;
}
