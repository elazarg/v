pool steps 1920 cells 18 slots 0 frames 1 {
  use "cobs.vlib";
  draw 1920;

  array payload;
  push payload 7;
  push payload 0;
  push payload 8;

  array body;
  push body 99;
  push body 99;
  push body 99;
  push body 99;
  push body 999;
  call encodeCobs(body, payload) then word size;
  drop payload;

  array decoded;
  push decoded 42;
  push decoded 42;
  push decoded 42;
  push decoded 42;
  call decodeCobs(decoded, body, word size);
  // Extending the supplied length to include the non-byte tail fails.
  call decodeCobs(decoded, body, word size + 1);
  drop size;
  drop decoded;
  drop body;
}
