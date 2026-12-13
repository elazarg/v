// Publish four frames so callers can keep their budgets if this body grows.
fn step(n) steps exact 1 frames 4 {
  inc;
}

// Each call reserves one frame plus the exported capacity of step.
fn twice(n) steps exact 4 frames 5 {
  call step;
  call step;
}

// A call to twice keeps its own frame while either inner call runs.
fn nested(n) steps exact 5 {
  call twice;
}
