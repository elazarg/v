// The cap admits just 4 from [4, 99], bringing the log's wrapping sum to zero.
// With eight cells the preallocation is refused and the old checksum is preserved.
pool steps 75 cells 9 slots 0 frames 3 {
  use "sample-capture.vlib";

  own fn releaseCapture(CaptureResult) returns ((array, array), array) {
    match { Captured {} MissingChecksumSlot {} Full {} }
  }

  draw 75;
  array log;
  push log 4294967292;
  array readings;
  push readings 4;
  push readings 99;
  array checksum;
  push checksum 4294967292;

  let result = call captureWithChecksum((log, readings), checksum, 2);
  let ((log, readings), checksum) = call releaseCapture(result);
  drop log;
  drop readings;
  drop checksum;
}
