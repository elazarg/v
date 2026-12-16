// One variable request followed by a fixed one through the same contract.
pool steps 32 cells 7 slots 0 frames 2 {
  use "batch-ticket.vlib";

  own fn appendTail(array, word count) returns array
  prove {
    progress with 0 free_cells;
    amortized steps <= 3*count + 16, slots <= count + 1;
  } {
    call contract batch(count);
    call contract batch(1);
  }

  draw 32;
  array a;
  let a = call appendTail(a, 2);
  drop a;
}
