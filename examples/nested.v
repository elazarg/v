// At each iteration, the inner loop calls step n times.
fn step(n) steps exact 1 {
  inc;
}

fn nested(n) steps exact 1 + n * (2 + n * 3) {
  repeat n {
    repeat n {
      call step;
    }
  }
}
