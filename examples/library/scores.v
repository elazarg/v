pool steps 274 cells 10 slots 0 frames 4 {
  use "selection.vlib";

  // One rule handles both live scores and a batch from another machine.
  fn submit(mut array board, word score, word places) steps at_most 20*n + 24 {
    if len(board) < places { call insert_high(board, score); }
    else { call replace_high(board, score); }
  }

  fn import_scores(mut array board, array remote, word places) steps infer {
    if places == 0 { return; }
    for score in remote { call submit(board, score, places); }
  }

  draw 274;
  array board;
  call submit(board, 70, 3);
  array remote;
  push remote 30;
  push remote 90;
  push remote 40;
  call import_scores(board, remote, 3);
  call submit(board, 80, 3);
  drop remote;
  drop board;
}
