pool steps 238 cells 13 slots 0 frames 2 {
  use "links.vlib";

  draw 238;
  array links;
  push links 3;
  push links 2;
  push links 1;
  push links 4;
  push links 4;

  // Shorten 0 -> 3 -> 4. The cycle 1 -> 2 -> 1 stays as it was.
  let links = call compressPath(links, 0);
  let links = call compressPath(links, 1);
  drop links;
}
