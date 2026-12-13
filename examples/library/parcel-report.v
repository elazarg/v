pool steps 9492 cells 23 slots 0 frames 3 {
  use "shortlist.vlib";
  use "parcel-report.vlib";

  // Recover the report and both shortlists even if the report is too short.
  own fn auditParcels(array, (array, array), word tolerance) returns (array, (array, array)) {
    call summarize(tolerance);
    match { ok {} short {} }
  }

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

  draw 9492;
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
  push report 202; // Parcel batch identifier.
  word count = min(3, len(weights) / 2);
  word tolerance = 10;
  array low;
  array high;
  call smallest(low, weights, word count) then {
    call largest(high, weights, word count) then {
      let (report, (low, high)) = call auditParcels(report, (low, high), word tolerance);
    };
  };

  read report 0;
  read report 1;
  drop high;
  drop low;
  drop tolerance;
  drop count;
  drop weights;
  drop report;
}
