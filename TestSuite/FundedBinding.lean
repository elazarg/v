import V.FundedBinding

namespace V.Pool
open Linear

private def bookingPool : Pool := { steps := 64, cells := 4, slots := 0, frames := 3, body := [] }
private def bookingInput : Buffer := ⟨#[⟨9, by decide⟩], 1, by decide⟩
private def bookingWords : Vector Word 2 := #v[⟨1, by decide⟩, ⟨8, by decide⟩]

private def beforeInstall (table : Borrow.Table) : Plan bookingPool where
  functions := table
  state := {
    store := ⟨[("a", .buffer bookingInput)], by simp⟩
    host := 0, free := 61, work := 3, burned := 0
    peakCells := 2, peakSlots := 0, peakFrames := 0
    funding := ((({} : Funding).push ⟨0,64⟩ 64 0).push ⟨1,0⟩ 0 0).push ⟨2,0⟩ 0 0
    funded := (((Funding.valid_empty 64).push ⟨0,64⟩ 64 0 (by decide) (by decide)).push
      ⟨1,0⟩ 0 0 (by decide) (by decide)).push ⟨2,0⟩ 0 0 (by decide) (by decide)
    conserved := rfl, cellCapacity := by decide, slotCapacity := by decide, frameCapacity := by decide }
  execute _ := ⟨3, 0, [], rfl⟩

-- The first install in examples/library/booking.v, for any resolved body
-- satisfying its allowance and reservation at this entry.
example (table : Borrow.Table) (body : Body 2 .array .array) {req : Form 2}
    (lookup : ResolvesOwner table.owners "install" [1,8] (a := .array) (b := .array) bookingWords body)
    (ready : body.Ready req) (space : req.eval 1 bookingWords ≤ 2)
    (steps : ((body.charge 1).estimate bookingWords bookingInput).grant.eval 1 bookingWords ≤ 61)
    (frames : ((body.charge 1).estimate bookingWords bookingInput).depth ≤ 3) :
    ∃ next, (beforeInstall table).append []
      (.bindOwner (.name "a") "install" (.name "a") [.lit 1, .lit 8]) = .ok next := by
  let c : OwnerBinding (beforeInstall table).state.store .array .array := {
    dest := .name "a", fn := "install", source := .name "a", args := [.lit 1, .lit 8]
    arguments := .full [1,8] 0, inputs := .leaf "a", outputs := .leaf "a"
    taken := ⟨bookingInput, .empty, .refl _⟩
    read := rfl, input := rfl, output := rfl, take := rfl
    fresh := by simp [Pattern.names, Store.empty] }
  have funded := (beforeInstall table).portable_bindWithSpace [] table c bookingWords
    lookup lookup (Code.PortableAt.refl ready) space (by rw [show c.reads = 0 from rfl, Nat.zero_add]; exact steps) frames
  obtain ⟨_, next, _, ok, _⟩ := funded.1
  exact ⟨next, ok⟩

end V.Pool
