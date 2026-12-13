pool steps 349 cells 25 slots 0 frames 1 {
  use "descent.vlib";

  draw 349;
  array heap;
  // The root moves through indices 0, 2, 5, and 12.
  push heap 0;
  push heap 70;
  push heap 90;
  push heap 60;
  push heap 50;
  push heap 80;
  push heap 75;
  push heap 40;
  push heap 30;
  push heap 25;
  push heap 20;
  push heap 65;
  push heap 79;
  push heap 45;
  push heap 35;
  call siftDown(heap);
  read heap 0;
  read heap 2;
  read heap 5;
  read heap 12;
  drop heap;

  array tree;
  push tree 8;
  push tree 4;
  push tree 12;
  push tree 2;
  push tree 6;
  push tree 10;
  push tree 14;
  push tree 1;
  push tree 3;
  push tree 5;
  push tree 7;
  push tree 9;
  push tree 11;
  push tree 13;
  push tree 15;
  queue answers;
  // Both lookups descend to the bottom level.
  call treeContains(tree, 11) then push answers;
  pop answers;
  call treeContains(tree, 16) then push answers;
  pop answers;
  drop answers;
  drop tree;
}
