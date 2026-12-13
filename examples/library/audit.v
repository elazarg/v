pool steps 9487 cells 21 slots 0 frames 4 {
  use "audit.vlib";

  own fn unpackAudit(Audit) returns ((array, (array, array)), array) {
    match { Ready {} Short {} LowFull {} HighFull {} }
  }

  draw 9487;
  array weights;
  push weights 30;
  push weights 4;
  push weights 18;
  push weights 4;
  push weights 10;
  push weights 21;
  push weights 12;
  array report;
  push report 91;
  push report 42;
  word count = min(3, len(weights) / 2);
  array low;
  array high;

  let result = call audit((low, weights), (high, report), word count, 10);
  let ((report, (low, high)), weights) = call unpackAudit(result);
  drop low;
  drop high;
  drop weights;
  drop report;
  drop count;
}
