pool steps 1716 cells 9 slots 0 frames 4 {
  use "forecast.vlib";

  own fn releaseForecast(Forecast) returns (array, array) {
    match { Ready {} ReportFull {} InputFull {} }
  }

  draw 1716;
  array jobs;
  push jobs 8;
  push jobs 2;
  array report;
  let result = call forecast(report, jobs, 2, 6, 3);
  let (report, jobs) = call releaseForecast(result);
  drop jobs;
  drop report;
}
