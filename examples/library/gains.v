// Apply gain stages to a block of small samples. Truncate at each stage.
// The order matters, so combining the percentages loses information.
pool steps 61 cells 7 slots 0 frames 2 {
  fn scale(mut array samples, word percent) steps infer {
    for x in samples {
      set x = (x * percent) / 100;
    }
  }

  fn cascade(mut array samples, array stages, word trim) steps infer {
    let adjustment = trim;
    for gain in stages {
      call scale(samples, gain + adjustment);
    }
  }

  draw 61;
  array samples;
  push samples 5;
  push samples 10;
  array stages;
  push stages 49;
  push stages 199;
  call cascade(samples, stages, 1);
  read samples 0;
  read samples 1;
  drop samples;
  drop stages;
}
