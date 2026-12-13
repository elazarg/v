// Report the longest silence visible across two heartbeat collectors.
pool steps 343 cells 23 slots 0 frames 2 {
  use "heartbeat.vlib";

  own fn collectHeartbeatReport(commit) returns (array, (array, array)) {
    match { ok {} short {} }
  }

  draw 343;
  array north;
  push north 3;
  push north 14;
  push north 29;
  push north 40;
  array south;
  push south 10;
  push south 21;
  push south 55;
  array report;
  push report 0;
  push report 0;
  push report 0;
  push report 0;
  push report 2701; // Station identifier stays after the four summary fields.

  let result = call summarizeHeartbeats(report, (north, south), 10);
  let (report, (north, south)) = call collectHeartbeatReport(result);
  drop report;
  drop north;
  drop south;
}
