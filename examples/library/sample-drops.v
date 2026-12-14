pool steps 254 cells 13 slots 0 frames 1 {
  use "sample-drops.vlib";
  draw 254;

  array packet;
  push packet 20;
  push packet 6;
  push packet 4294967295;
  push packet 7;
  push packet 4;
  push packet 0;
  push packet 30;
  call encodeSampleDrops(packet, 3);
  drop packet;

  array shortPacket;
  push shortPacket 9;
  call encodeSampleDrops(shortPacket, 3);
  drop shortPacket;
}
