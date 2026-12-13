// Admit work against per-channel credits and queue decisions for delivery.
pool steps 115 cells 10 slots 0 frames 1 {
  use "channel-quota.vlib";

  draw 115;
  array balances;
  push balances 8;
  push balances 2;
  push balances 4294967295;
  queue decisions;

  call debitChannel(balances, 0, 5) then push decisions;
  call debitChannel(balances, 0, 4) then push decisions;
  call debitChannel(balances, 3, 1) then push decisions;
  call debitChannel(balances, 2, 4294967295) then push decisions;

  pop decisions;
  pop decisions;
  pop decisions;
  pop decisions;
  drop decisions;
  drop balances;
}
