pool steps 1719 cells 8 slots 0 frames 5 {
  use "ranked.vlib";

  own fn releaseRanking(RankedJobs) returns (array, array) {
    match { Longest {} Shortest {} Refused {} }
  }

  draw 1719;
  array jobs;
  push jobs 8;
  push jobs 2;
  push jobs 7;
  push jobs 4;
  array report;

  let ranking = call rankJobs(report, jobs, 4, 2);
  let (report, jobs) = call releaseRanking(ranking);
  drop report;
  drop jobs;
}
