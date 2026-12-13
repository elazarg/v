pool steps 15544 cells 20 slots 0 frames 3 {
  use "shortlist.vlib";

  fn audit_load_weights(mut array weights, array once, array empty) steps infer {
    for a in once, b in empty prefer 1 as item {
      emit weights 30;
      emit weights 4;
      emit weights 18;
      emit weights 4;
      emit weights 10;
      emit weights 21;
      emit weights 12;
    }
  }

  fn audit_clear_empty_report(mut array report, word k, word size) steps infer {
    let has_pairs = (k != 0) * (size >= 2);
    if has_pairs == 1 { return; }
    for field in report { set field = 0; }
  }

  // The empty input fits without allocation. The original nonempty input
  // always exceeds the bounded free capacity of the audit pool.
  fn audit_gate(mut array probe, array left, array right, word k, word size) steps infer {
    if k == 0 { return; }
    if size == 0 { return; }
    if size == 1 { return; }
    for a in left, b in right prefer 1 as item {
      emit probe 0;
      emit probe 0;
    }
  }

  fn audit_scan(mut array report, array low, array high, word tolerance, word k, word size_low, word size_high, word field) returns word steps infer {
    let half_size = select(size_high >= 2, 4294967295, size_high * 2147483648 + size_low / 2);
    let limit = select(k < half_size, k, half_size);
    let side = 0;
    let light = 0;
    let width = 0;
    let excess = 0;
    let count = 0;
    let total = 0;
    let next_total = 0;
    for left in low, right in high prefer side == 0 as item {
      set width = item - light;
      set excess = select(side * (limit != 0) * (width > tolerance), width - tolerance, 0);
      set count = count + (excess != 0);
      set next_total = total + excess;
      set total = select(next_total < total, 4294967295, next_total);
      set limit = limit - (side * (limit != 0));
      set light = select(side, light, item);
      set side = 1 - side;
    }
    return select(field, total, count);
  }

  draw 15544;
  array weights;
  array empty;
  array once;
  push once 0;
  call audit_load_weights(weights, once, empty);
  drop once;
  drop empty;
  array report;
  push report 91;
  push report 42;

  call audit_clear_empty_report(report, 3, 3);
  call audit_gate(report, weights, weights, 3, 3) else {
    array low;
    array high;
    array spare;
    call smallest(low, weights, 3) else {
      move weights held;
      move spare weights;
      move held spare;
    };
    call audit_gate(report, weights, weights, 3, 3) else {
      call largest(high, weights, 3) else {
        move weights held;
        move spare weights;
        move held spare;
      };
      call audit_gate(report, weights, weights, 3, 3) else {
        // Compute both fields before replacing the caller's two words.
        call audit_scan(report, low, high, 10, 3, 7, 0, 0);
        pop report;
        pop report;
        call audit_scan(report, low, high, 10, 3, 7, 0, 0) then push report;
        call audit_scan(report, low, high, 10, 3, 7, 0, 1) then push report;
      };
    };
    call audit_gate(report, spare, spare, 3, 3) else {
      move weights held;
      move spare weights;
      move held spare;
    };
    drop spare;
    drop high;
    drop low;
  };
  read report 0;
  read report 1;
  drop weights;
  drop report;
}
