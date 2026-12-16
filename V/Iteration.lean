import V.Flow
import V.Core

/-!
# Bounded iteration of owner facts

One pass maps every possible entry shape through the body. Equal outcomes
are merged before continuing. Fuel is split first across visits and then
across the surviving alternatives. Losing a fact cannot suppress an exit.
-/
namespace V.Fact
namespace Analysis

private def advance (body : Analysis) (slice : Nat) (ms : List Mark) : List Mark :=
  let fuel := slice / ms.length
  if fuel = 0 then [.unknown] else
    (cap (ms.flatMap fun m => cap (body fuel m))).eraseDups

private def passes (body : Analysis) (slice : Nat) : Nat → List Mark → List Mark
  | 0, ms => ms
  | n + 1, ms => passes body slice n (advance body slice ms)

def loop (count : Nat) (body : Analysis) : Analysis := fun fuel m =>
  if count ≤ fuel then passes body (fuel / count) count [m] else forget m

private theorem advance_sound {root x y : Tree} {m : Mark} {ms : List Mark} {body : Analysis}
    (ok : ∀ n, Describes (body n) x y) (slice : Nat) (mem : m ∈ ms) (holds : Holds root m x) :
    ∃ o ∈ advance body slice ms, Holds root o y := by
  simp only [advance]
  split
  · exact ⟨.unknown, List.mem_singleton_self _, trivial⟩
  · obtain ⟨out, seen, valid⟩ := ok (slice / ms.length) root m holds
    obtain ⟨next, seen, valid⟩ := mem_cap seen valid
    obtain ⟨last, seen, valid⟩ := mem_cap
      (ms := ms.flatMap fun i => cap (body (slice / ms.length) i))
      (List.mem_flatMap.mpr ⟨m,mem,seen⟩) valid
    exact ⟨last, List.mem_eraseDups.mpr seen, valid⟩

private theorem passes_sound {α : Type} (view : α → Tree) (step : α → Nat → α × Usage)
    (body : Analysis) (ok : ∀ n a s, Describes (body n) (view a) (view (step a s).1))
    (root : Tree) (slice count : Nat) (a : α) (s : Nat)
    {m : Mark} {ms : List Mark} (mem : m ∈ ms) (holds : Holds root m (view a)) :
    ∃ o ∈ passes body slice count ms, Holds root o (view (Prog.iter step count a s).1) := by
  induction count generalizing a s m ms with
  | zero => exact ⟨m,mem,holds⟩
  | succ n ih =>
    obtain ⟨out, seen, valid⟩ := advance_sound (fun k => ok k a s) slice mem holds
    exact ih (step a s).1 ((step a s).2.cells.remaining s) seen valid

theorem loop_sound {α : Type} (view : α → Tree) (step : α → Nat → α × Usage)
    (body : Analysis) (ok : ∀ n a s, Describes (body n) (view a) (view (step a s).1))
    (count fuel : Nat) (a : α) (s : Nat) :
    Describes (loop count body fuel) (view a) (view (Prog.iter step count a s).1) := by
  intro root m h
  unfold loop
  split
  · exact passes_sound view step body ok root _ count a s (List.mem_singleton_self _) h
  · exact forget_sound _ _ root m h

end Analysis
end V.Fact
