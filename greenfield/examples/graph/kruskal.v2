use "kruskal.vlib";

// Vertex four stays isolated. The chosen edges weigh 10, 10 and
// 4294967295. The two-word total must carry into the high word.
pool steps 597 cells 26 frames 3
    delivers ([1,19], [1,1,0,3,2,1], [2147483651,0,0,0,2147483648]) {
  array tree;
  repeat 5 { push tree 0; }
  call startGraph(tree);
  array decisions;
  call record(graph, decisions, 0, 1, 10);
  call record(graph, decisions, 1, 2, 10);
  call record(graph, decisions, 0, 2, 18);
  call record(graph, decisions, 2, 3, 17);
  call record(graph, decisions, 2, 99, 19);
  call record(graph, decisions, 2, 3, 4294967295);

  // Try a one-word report. A retry must use the returned session.
  array report;
  push report 77;
  call finishGraph(graph, report);
  match graph {
    left {}
    right {
      push report 0;
      call finishGraph(graph, report);
      match graph {
        left {}
        right { call discardGraph(graph) as (graph); }
      }
    }
  }
  drop report;    // [1,19]
  drop decisions; // [1,1,0,3,2,1]
  drop graph;     // [2147483651,0,0,0,2147483648]
}
