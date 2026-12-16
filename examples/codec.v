use "../lib/codec.vlib";

pool {
  array deltas;
  push deltas 4294967295;
  push deltas 2;
  push deltas 2;
  push deltas 0;
  call encode(deltas, 5);
  drop deltas; // [4294967290, 3, 0, 4294967294]

  array samples;
  push samples 4294967295;
  push samples 2;
  push samples 2;
  push samples 0;
  call encodeTwice(samples);
  call decodeTwice(samples);
  drop samples; // [4294967295, 2, 2, 0]
}
