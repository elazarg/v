pool steps 18974 cells 23 slots 0 frames 7 {
  use "recheck.vlib";

  draw 18974;
  array weights;
  push weights 30;
  push weights 4;
  push weights 18;
  push weights 4;
  push weights 10;
  push weights 21;
  push weights 12;
  array strict;
  push strict 91;
  push strict 42;
  array loose;
  push loose 91;
  push loose 42;

  let (weights, (strict, loose)) = call compareAudits(weights, (strict, loose), 3, 10, 20);
  drop weights;
  drop strict;
  drop loose;
}
