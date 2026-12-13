// Issue two append requests against the same source blocks with different
// order and seed. Each call starts with independent checksum state.
pool steps 265 cells 35 slots 0 frames 1 {
  use "concatenate.vlib";
  draw 265;
  array header;
  push header 17;
  push header 240;
  array body;
  push body 12;
  push body 34;
  push body 56;
  array packet;
  array checksums;

  call appendChecked(packet, header, body, 0) then push checksums;
  call appendChecked(packet, body, header, 1) then push checksums;

  read packet 0;
  read packet 5;
  read checksums 0;
  read checksums 1;
  read header 1;
  read body 2;
  drop packet;
  drop checksums;
  drop header;
  drop body;
}
