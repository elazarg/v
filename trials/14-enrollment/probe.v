pool steps 508 cells 6 slots 0 frames 3 {
  use "client.vlib";
  draw 508;
  array a;
  push a 7;
  array b;
  push b 9;
  let (a,b) = call enroll(a,b,42);
  drop a;
  drop b;
}
