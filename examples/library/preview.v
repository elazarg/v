pool steps 2000 cells 13 slots 0 frames 4 {
  use "preview.vlib";

  own fn releasePreview(Preview) returns (array, array) {
    match { Ready {} Empty {} Refused {} }
  }

  draw 2000;
  array jobs;
  push jobs 19;
  push jobs 2;
  push jobs 8;
  push jobs 5;
  array report;
  push report 901; // Queue identifier.

  let attempt = call previewJobs(jobs, report, 8);
  let (jobs, report) = call releasePreview(attempt);
  read report 1;
  read report 2;
  drop report;
  drop jobs;
}
