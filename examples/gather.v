use "../lib/gather.vlib";

pool {
  array out;
  array values;
  array positions;
  push values 42;
  push values 11;
  push positions 1;
  push positions 3;
  push positions 0;
  word errors = 0;
  call gather(out, values, positions) into errors upto 3 {
    push out errors;
  } else {
    push out 99;
  }
  drop out;
  drop values;
  drop positions;
  drop errors;
}
