pool steps 95 cells 13 slots 0 frames 2 {
  use "window.vlib";

  draw 95;
  array log;
  push log 1;
  push log 0;
  push log 1;
  push log 0;
  push log 1;
  push log 0;
  push log 1;
  let opening = call acknowledgeOpeningWindow(log, 2);
  read opening 0;
  read opening 2;
  let acknowledged = call acknowledgeWindow(opening);
  drop acknowledged;
}
