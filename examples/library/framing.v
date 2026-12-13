// Escape a payload and keep its original length beside the outgoing frame.
pool steps 258 cells 35 slots 0 frames 1 {
  use "framing.vlib";
  draw 258;

  // This staging buffer retains its allocation even after its contents are used.
  array staging;
  push staging 1;
  push staging 2;
  push staging 3;
  push staging 4;
  push staging 5;
  push staging 6;
  push staging 7;
  push staging 8;
  push staging 9;

  array payload;
  push payload 23;
  push payload 0;
  push payload 42;
  push payload 0;
  push payload 13;
  array wire;
  array lengths;

  // Release the unused staging allocation if it prevents output growth.
  call stuffFrame(wire, payload) then push lengths else {
    drop staging;
    call stuffFrame(wire, payload) then push lengths;
  };

  read lengths 0;
  read wire 1;
  read wire 2;
  read wire 8;
  read payload 2;
  drop wire;
  drop lengths;
  drop payload;
}
