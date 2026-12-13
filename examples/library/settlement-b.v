pool steps 100 cells 8 slots 0 frames 2 {
  use "exchange.vlib";
  draw 100;
  array a;
  push a 9;
  array b;
  push b 2;
  let rightRequest = call begin(b, 2);
  let leftRequest = call begin(a, 2);
  let (a, b) = call settle(leftRequest, rightRequest, 5, 7);
  let pendingA = call begin(a, 2);
  let a = call retry(pendingA, 8);
  drop a;
  drop b;
}
