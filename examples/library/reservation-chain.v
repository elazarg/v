pool steps 56 cells 15 slots 0 frames 4 {
  use "reservation-chain.vlib";
  draw 56;
  array a;
  push a 41;
  let a = call eight(a, 2);
  drop a;
}
