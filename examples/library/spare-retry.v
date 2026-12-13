pool steps 128 cells 5 slots 0 frames 2 {
  use "spare-retry.vlib";

  own fn retrySpare(SpareSettlement, word marker) returns (array, array) {
    match {
      Both {}
      Kept {
        first { reserve 3; }
        match first { ready { first { fill marker; } } refused {} }
      }
      Other {
        second { reserve 3; }
        match second { ready { second { fill marker; } } refused {} }
      }
      Neither {}
    }
  }

  draw 128;

  // Two headers and the first allocation use all five cells.
  array a;
  array b;
  let leftSettlement = call settleSpare(a, b, 7);
  let (a, b) = call retrySpare(leftSettlement, 8);
  drop a;
  drop b;

  // Acquire the second owner first and return both in their original order.
  array c;
  array d;
  let rightSettlement = call settleSpareRight(c, d, 7);
  let (c, d) = call retrySpare(rightSettlement, 8);
  drop c;
  drop d;
}
