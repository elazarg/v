// Compare a disabled poll, an enabled poll without a report and a full update.
pool steps 357 cells 25 slots 0 frames 2 {
  use "heartbeat-policy.vlib";

  own fn collect(HeartbeatUpdate) returns (array, (array, array)) {
    match { Skipped {} Written {} Short {} }
  }

  draw 357;
  array north;
  push north 2;
  push north 13;
  array south;
  push south 10;
  push south 25;
  push south 40;
  push south 43;
  push south 99;
  array report;

  let result = call updateHeartbeats(report, (north, south), 0, 10);
  let (report, (north, south)) = call collect(result);
  let result = call updateHeartbeats(report, (north, south), 1, 10);
  let (report, (north, south)) = call collect(result);

  push report 7;
  push report 8;
  push report 9;
  push report 10;
  push report 81;
  push report 82;
  let result = call updateHeartbeats(report, (north, south), 1, 10);
  let (report, (north, south)) = call collect(result);

  drop report;
  drop north;
  drop south;
}
