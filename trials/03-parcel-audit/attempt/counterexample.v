pool steps 1000 cells 8 slots 0 frames 4 {
  use "shortlist.vlib";

  fn audit_attempt(mut array dst, array weights, word limit) steps infer {
    try call smallest(dst, weights, limit) else return;
  }
}
