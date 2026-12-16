// Try four copies. On refusal, request a single copy instead.
fn append(buffer) {
  reserve 4;
  match {
    left { fill 52; }
    right {
      reserve 1;
      match {
        left { fill 52; }
        right {}
      }
    }
  }
}

fn main() {
  new;
  push 41;
  repeat 2 { call append; }
  drop;
}
