use "recover.vlib";

// Keep just the fresh offset reservation from a completed batch.
pool steps 48 cells 26 frames 4 delivers ([], [42,42]) {
  array records;
  array index;
  call recover(records, index);
  match index {
    left {
      match index {
        left  { fill index 42; }
        right {}
      }
    }
    right {}
  }
  drop records;
  drop index;
}
