pool steps 64 cells 4 slots 0 frames 2 {
  // Take every full box of six and return the original count.
  fn takeBoxes(mut array stock, word bin) returns word steps infer {
    let count = 0;
    if index i = bin in stock {
      load stock[i] into count;
      store stock[i] count % 6;
    }
    return count;
  }

  fn unitsShipped(mut array stock, word bin) returns word steps infer {
    let original = 0;
    let remaining = 0;
    if index shelf = bin in stock {
      call takeBoxes(stock, bin) into original;
      load stock[shelf] into remaining;
    }
    return original - remaining;
  }

  draw 64;
  array stock;
  push stock 8;
  push stock 17;
  call unitsShipped(stock, 1);
  call unitsShipped(stock, 2);
  drop stock;
}
