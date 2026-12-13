pool steps 10168 cells 21 slots 0 frames 3 {
  use "shortlist.vlib";

  // Load the fixture in one allocation with no spare capacity.
  fn load_parcels(mut array weights, array once, array empty) steps infer {
    for seed in once, unused in empty prefer 1 as item {
      emit weights 30;
      emit weights 4;
      emit weights 18;
      emit weights 4;
      emit weights 10;
      emit weights 21;
      emit weights 12;
    }
  }

  fn audit_scan(mut array report, array low, array high, word tolerance) steps infer {
    let have_light = 0;
    let light = 0;
    let width = 0;
    let excess = 0;
    let over_limit = 0;
    let total_excess = 0;
    let sum = 0;

    // The two shortlists have equal length. Alternate light and heavy ranks.
    for left in low, right in high prefer have_light == 0 as item {
      set width = item - light;
      set excess = select(have_light * (width > tolerance), width - tolerance, 0);
      set over_limit = over_limit + (excess != 0);
      set sum = total_excess + excess;
      set total_excess = select(sum < total_excess, 4294967295, sum);
      set light = select(have_light, light, item);
      set have_light = 1 - have_light;
    }
    commit report(over_limit, total_excess);
  }

  draw 10168;
  array weights;
  array once;
  array empty;
  push once 0;
  call load_parcels(weights, once, empty);
  drop empty;
  drop once;
  array report;
  push report 91;
  push report 42;

  // Status 0 means the report is ready. Status 1 means a shortlist refused.
  word status = 0;
  if min(3, len(weights) / 2) == 0 {
    write report 0 0;
    write report 1 0;
  } else {
    word count = min(3, len(weights) / 2);
    array low;
    array high;
    call smallest(low, weights, word count) then {
      call largest(high, weights, word count) then {
        call audit_scan(report, low, high, 10);
      } else {
        set status = 1;
      };
    } else {
      set status = 1;
    };
    drop high;
    drop low;
    drop count;
  };
  read report 0;
  read report 1;
  drop status;
  drop weights;
  drop report;
}
