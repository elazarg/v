pool steps 91 cells 68 slots 0 frames 2 {
  use "exchange.vlib";
  draw 89;
  array a;
  array b;
  let leftRequest = call begin(a, 33);
  let rightRequest = call begin(b, 33);
  let (a, b) = call settle(leftRequest, rightRequest, 5, 7);
  draw 2;
  drop a;
  drop b;
}
