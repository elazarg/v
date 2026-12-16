import V.ReservationLibrary

namespace V.Linear.ReservationSemantics.Source

/-- The reported need passed the prefix gate. A zero-cost continuation
    may rely on the zero request already covered by its predecessor. -/
def Gated (m : Model k) : Prop :=
  ∀ xs i s gate o, gate 0 = .ok () → m xs i s gate = .ok o → gate o.need = .ok ()

namespace Gated
variable {k : Nat} {m n : Model k}

theorem skip : Gated (Model.skip (k := k)) := by
  intro xs i s gate o init ok
  cases ok
  exact init

theorem close (v : Option (Operand k)) : Gated (Model.close v) := by
  intro xs i s gate o init ok
  unfold Model.close at ok
  split at ok <;> try contradiction
  cases ok
  cases v <;> exact init

theorem reserve (op : Operand k) : Gated (Model.reserve op) := by
  intro xs i s gate o _ ok
  simp only [Model.reserve, request] at ok
  split at ok
  · obtain ⟨⟨⟩, paid, done⟩ := fromBind ok
    cases done
    exact paid
  · obtain ⟨⟨⟩, paid, done⟩ := fromBind ok
    split at done <;> cases done <;> exact paid

theorem seq (h : Gated m) (t : Gated n) : Gated (m.seq n) := by
  intro xs i s gate o init ok
  obtain ⟨a, first, rest⟩ := fromBind ok
  obtain ⟨b, second, done⟩ := fromBind rest
  cases done
  have paid := h _ _ _ _ _ init first
  exact t _ _ _ (fun need => gate (a.need + (need - a.give))) b (by simpa using paid) second

theorem entry (h : Gated m) {xs i s gate o frames}
    (ok : m.charge frames 1 xs i s gate = .ok o) : gate o.need = .ok () := by
  obtain ⟨⟨⟩, first, rest⟩ := fromBind ok
  obtain ⟨b, second, done⟩ := fromBind rest
  cases done
  exact h _ _ _ (fun need => gate (1 + need)) b first second

theorem charge (h : Gated m) (frames : Nat) : Gated (m.charge frames) :=
  fun _ _ _ _ _ _ ok => h.entry ok

theorem select (h : Gated m) (l : Gated n) : Gated (m.select n) := by
  intro xs i s gate o init ok
  unfold Model.select at ok
  split at ok
  · exact h _ _ _ _ _ init ok
  · exact l _ _ _ _ _ init ok

theorem pick (op : Operand k) (h : Gated m) (l : Gated n) : Gated (Source.pick op m n) := by
  intro xs i s gate o init ok
  unfold Source.pick at ok
  split at ok
  · exact h _ _ _ _ _ init ok
  · exact l _ _ _ _ _ init ok

theorem branch (op : Operand k) (zero : Bool) (h : Gated m) (l : Gated n) :
    Gated (decideArm op zero m n) := by
  cases zero
  · exact pick op l h
  · exact pick op h l

theorem call (h : Gated m) (pass : Vector (Operand j) k) : Gated (m.call pass) :=
  fun _ _ _ _ _ _ ok => h.entry ok

end Gated

theorem Meaning.gated {arrays : Borrow.Table} {decls : List OwnFn} {names : List String} {body : List OwnStmt}
    {m : Model names.length} (h : Meaning arrays decls names body m) : Gated m := by
  induction h with
  | done => exact .skip
  | reserve _ _ next => exact (Gated.reserve _).seq next
  | fill _ _ next | cancel _ next => exact (Gated.close _).seq next
  | select _ _ _ l r next => exact ((l.select r).charge 0).seq next
  | branch _ _ _ _ _ l r next => exact ((Gated.branch _ _ l r).charge 0).seq next
  | @word expr _ _ _ _ _ _ next =>
    intro xs i space gate o _ ok
    obtain ⟨⟨⟩,paid,rest⟩ := fromBind ok
    obtain ⟨r,run,done⟩ := fromBind rest
    cases done
    refine next _ i space (fun n => gate (expr.cost + 1 + n)) r ?_ run
    exact paid
  | borrow loan _ next =>
    cases loan with
    | fixed =>
      apply Gated.seq _ next
      intro xs i space gate o _ ok
      unfold edit at ok
      split at ok
      · obtain ⟨⟨⟩,paid,done⟩ := fromBind ok
        cases done
        exact paid
      · contradiction
  | call _ _ _ _ _ _ inside next => exact (inside.call _).seq next

end V.Linear.ReservationSemantics.Source
