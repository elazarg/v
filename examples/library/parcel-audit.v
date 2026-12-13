pool steps 9494 cells 20 slots 0 frames 5 {
  use "parcel-audit.vlib";

  own fn unpackParcel(ParcelAudit) returns (array, array) {
    match { Ready {} Short {} LowFull {} HighFull {} }
  }

  draw 9494;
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

  let result = call auditWeights(weights, report, 3, 10);
  let (weights, report) = call unpackParcel(result);
  drop weights;
  drop report;
}
