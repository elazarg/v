// Replace a rejected run of log entries with a missing-entry marker.
pool steps 64 cells 7 slots 0 frames 2 {
  use "rollback.vlib";

  own fn replaceRejected(array, word width, word marker) returns array
  prove { grant <= 2*width + 10, extra_cells <= 0, frames <= 2; } {
    call rollbackSuffix(width);
    match {
      Removed { reserve width; match { ready { fill marker; } refused {} } }
      Short {}
    }
  }

  draw 64;
  array log;
  push log 11;
  push log 23;
  push log 42;
  push log 45;
  // The live log, ballast and width word occupy all seven cells.
  array ballast;
  word width = 2;
  let log = call replaceRejected(log, 0, 255);
  let log = call replaceRejected(log, word width, 255);
  let log = call replaceRejected(log, 5, 254);
  drop width;
  drop log;
  drop ballast;
}
