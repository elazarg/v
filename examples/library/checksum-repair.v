// Repair a packet's checksum field and confirm that a second repair skips it.
pool steps 66 cells 7 slots 0 frames 2 {
  use "checksum-repair.vlib";

  draw 66;
  array packet;
  push packet 4294967295;
  push packet 10;
  push packet 12;
  let repaired = call repairChecksum(packet, 0);
  let checked = call repairChecksum(repaired, 0);
  drop checked;
}
