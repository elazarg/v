import V.OwnerBridge

open V V.Owned

namespace Workloads.Ownership

/-- Two reservations coexist. The older closes first. Either refusal
    leaves its original owner available to the caller. -/
def twoOwners (m n : Nat) (x : Word) : Action (Buffer × Buffer) (Buffer × Buffer) :=
  (acquire m).first.seq ((acquire n).second.seq
    ((resolve x).first.seq release.second))

-- These errors must be rejected at composition time. No runtime input
-- can make a second close or use of the transferred buffer valid.
#guard_msgs (drop info) in
#check_failure (resolve ⟨3, by decide⟩).seq release

#guard_msgs (drop info) in
#check_failure (acquire 2).seq (reserve 3)

#guard_msgs (drop info) in
#check_failure (acquire 2).settle Buffer.empty 10 10 1

private def checkCase (ok : Bool) (label : String) : IO Unit :=
  unless ok do throw (IO.userError s!"ownership experiment: {label}")

def run : IO Unit := do
  let a : Buffer := ⟨#[⟨9, by decide⟩], 1, by decide⟩
  let b : Buffer := ⟨#[⟨2, by decide⟩], 1, by decide⟩
  let x : Word := ⟨5, by decide⟩
  let client := twoOwners 2 3 x
  let .ok ⟨r, _⟩ := client.settle (a,b) 13 6 1
    | throw (IO.userError "exact ownership budget should suffice")
  checkCase (r.out.1.data.toList.map Fin.val == [9,5,5] && r.out.1.capacity == 3 &&
    r.out.2.data == b.data && r.out.2.capacity == 4) "older finish and newer cancellation"
  checkCase (r.need == 13 && r.give == 3 && r.work == 10 && r.peak == 6 && r.frames == 1)
    "cleanup was prepaid and the frame reused"
  checkCase ((client.settle (a,b) 12 6 1).isOk == false &&
    (client.settle (a,b) 13 6 0).isOk == false) "short grant and frame limit"
  let refused := client.run (a,b) 5
  checkCase (refused.out.1.data == r.out.1.data && refused.out.2.data == b.data &&
    refused.out.2.capacity == 1 && refused.give == 4 && refused.peak == 3)
    "second refusal leaves the older reservation live"
  let direct := (acquire 2).seq (resolve x)
  let inline := (reserve 2).seq (resolve x)
  for capacity in [1,2,3,4] do
    let b : Buffer := ⟨a.data, max 1 capacity, Nat.le_max_left 1 capacity⟩
    for space in [0:6] do
      let d := direct.run b space
      let i := inline.run b space
      checkCase (d.out.data == i.out.data && d.out.capacity == i.out.capacity &&
        d.peak == i.peak && d.give == i.give && d.work == i.work + 1 &&
        d.need == i.need + 1 && d.frames == 1 && i.frames == 0) "separate call substitution"
      let stop := ((reserve 2).seq release).run b space
      checkCase (stop.out.data == b.data && stop.out.capacity == i.out.capacity)
        "cancel preserves the original prefix and keeps acquired capacity"

end Workloads.Ownership
