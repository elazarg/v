pool steps 500 cells 16 slots 0 frames 3 {
  fn audit_scan(mut array report, array low, array high, word tolerance, word field) returns word steps infer {
    let side = 0;
    let light = 0;
    let width = 0;
    let excess = 0;
    let count = 0;
    let total = 0;
    let next_total = 0;
    for left in low, right in high prefer side == 0 as item {
      set width = item - light;
      set excess = select(side * (width > tolerance), width - tolerance, 0);
      set count = count + (excess != 0);
      set next_total = total + excess;
      set total = select(next_total < total, 4294967295, next_total);
      set light = select(side, light, item);
      set side = 1 - side;
    }
    return select(field, total, count);
  }

  draw 500;
  array report;
  array low;
  array high;
  push low 4;
  push low 4;
  push low 10;
  push high 30;
  push high 21;
  push high 18;
  call audit_scan(report, low, high, 10, 0);
  call audit_scan(report, low, high, 10, 1);
  drop low;
  drop high;
  drop report;
}
