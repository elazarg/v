pool steps 110 cells 9 slots 0 frames 2 {
  use "telemetry.vlib";

  draw 110;
  array readings;
  push readings 20;
  push readings 30;
  push readings 40;
  array log;
  push log 10;
  array scratch;

  // Growing by one needs two free cells while the old slot is live.
  call record_samples(log, readings, 2, 2) else {
    drop scratch;
    call record_samples(log, readings, 2, 2);
  };

  // The full log can still process every reading with zero free cells.
  array occupied;
  call record_samples(log, readings, 2, 2);
  read log 0;
  read log 1;
  drop occupied;
  drop log;
  drop readings;
}
