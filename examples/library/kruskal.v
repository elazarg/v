pool steps 4000 cells 15 slots 0 frames 4 {
  use "kruskal.vlib";

  own fn nextEdge(KruskalEdge, word left, word right, word weight) returns KruskalEdge {
    match { Chosen {} Redundant {} Invalid {} OutOfOrder {} }
    call contract offerEdge(left, right, weight);
  }

  own fn reportGraph(KruskalEdge, array) returns KruskalReport {
    match first { Chosen {} Redundant {} Invalid {} OutOfOrder {} }
    call contract finishKruskal();
  }

  own fn closeReport(KruskalReport) returns (array, array) {
    match {
      Written {}
      TooMany {}
      Short { first { call contract discardKruskal(); } }
    }
  }

  draw 4000;
  array forest;
  push forest 0;
  push forest 0;
  push forest 0;
  push forest 0;
  push forest 0;
  array report;
  push report 0;
  push report 0;
  let graph = call startKruskal(forest);
  let edge = call offerEdge(graph, 0, 1, 10);
  let edge = call nextEdge(edge, 1, 2, 10);
  let edge = call nextEdge(edge, 0, 2, 18);
  let edge = call nextEdge(edge, 2, 3, 17);
  let edge = call nextEdge(edge, 2, 99, 19);
  let edge = call nextEdge(edge, 2, 3, 4294967295);
  let result = call reportGraph(edge, report);
  let (forest, report) = call closeReport(result);
  drop report;
  drop forest;

  // A report with one initialized word leaves the session open.
  array forest;
  array shortReport;
  push shortReport 77;
  let graph = call startKruskal(forest);
  let result = call finishKruskal(graph, shortReport);
  let (forest, shortReport) = call closeReport(result);
  drop shortReport;
  drop forest;
}
