// Callers see the declared bound of addTwo.
fn addTwo(n) steps at_most 4 {
  inc;
  inc;
}

fn adjust(n) steps infer {
  repeat n {
    call addTwo;
    dec;
  }
}
