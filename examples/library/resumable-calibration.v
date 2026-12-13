// Calibrate a batch a reading at a time when background readings arrive.
pool steps 237 cells 12 slots 0 frames 2 {
  use "resumable-calibration.vlib";

  draw 237;
  array north;
  push north 0;
  push north 90;
  push north 28;
  push north 4;
  // Resume North after the reading already calibrated at position 1.
  let northern = call beginCalibration(north, 2);
  let northern = call calibrateNext(northern, 10);

  // South is read while North is paused. End South's review after one reading.
  array south;
  push south 0;
  push south 21;
  push south 70;
  let southern = call beginCalibration(south, 1);
  let southern = call calibrateNext(southern, 3);
  let south = call finishCalibration(southern);
  drop south;

  let northern = call calibrateNext(northern, 7);
  let northern = call calibrateNext(northern, 5);
  let north = call finishCalibration(northern);
  drop north;
}
