use "lib/booking.vlib";

proc prepare(array log, word count, saved width)
    returns ((array | array) log, saved width)
    ensures log.left.spare >= count
    ensures log.left.spare >= log.spare
    ensures log.left.contents == log.contents
    ensures log.left.length == log.length
    ensures log.right.contents == log.contents
    ensures log.right.spare == log.spare
    ensures log.right.length == log.length {
  call orderSlots(log, count);
  match log {
    left {
      call releaseSlots(log, width);
      left log array;
    }
    right { right log array; }
  }
}

pool steps 36 cells 11 frames 2 delivers ([12,7,7,7,7], [4,0]) {
  array log;
  push log 12;
  word width = 0;
  call prepare(log, 4, width);
  match log {
    left  { reserve log width upto 8 { fill log 7; } else {} }
    right {}
  }
  array report;
  push report width;
  push report log.spare;
  drop log;
  drop report;
  drop width;
}
