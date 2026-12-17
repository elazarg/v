import V.Proof

/-! The contract observes only the public sequence and the caller's cell. -/
namespace V.Library.Stack
open Named Static Store

def source := include_str "../lib/stack.vlib"

def items : PublicSequence source "Stack" "items" .buffer where
  path := [.snd]
  published := by decide +kernel
  read := Buffer.data
  sound _ := rfl

abbrev stack := items.owner
abbrev choice := Kind.sum stack stack

def pop : Export source "stackPop" [("s", stack), ("item", .saved)]
    [("s", choice), ("item", .saved)] := ⟨by decide +kernel, by decide +kernel⟩

def Pop (xs : List Word) (saved : Word) (out : Sum (List Word) (List Word)) (item : Word) : Prop :=
  match out with
  | .inl rest => xs = rest ++ [item]
  | .inr same => xs = [] ∧ same = xs ∧ item = saved

def law : pop.api.Law := fun (s, saved, _) _ (out, item, _) =>
  Pop (items.read s) saved.value (out.map items.read items.read) item.value

def inspect (b : Buffer) : Sum (Word × Buffer) Buffer :=
  match b.data.getLast? with
  | some x => .inl (x,b)
  | none => .inr b

theorem cases_eq : pop.casesOf = fun x _ Q =>
    (inspect x.1).elim (fun wb => Q (.inl (trim wb.2), ⟨wb.1⟩, ()))
                       (fun b => Q (.inr b, x.2)) := by kernel_rfl

theorem certified : pop.api.certifies law pop.provider := by
  apply pop.certify
  rintro ⟨(b : Buffer),w,_⟩ s
  rw [cases_eq]
  unfold inspect
  cases h : b.data.getLast? with
  | none =>
    erw [h]
    exact ⟨List.getLast?_eq_none_iff.mp h, rfl, rfl⟩
  | some y =>
    erw [h]
    change b.data = b.data.dropLast ++ [y]
    obtain ⟨ys, e⟩ := List.getLast?_eq_some_iff.mp h
    simp [e]

def push : Export source "stackPush" [("s", stack), ("value", .word)]
    [("s", choice)] := ⟨by decide +kernel, by decide +kernel⟩

def Push (xs : List Word) (v : Word) : Sum (List Word) (List Word) → Prop
  | .inl out => out = xs ++ [v]
  | .inr old => old = xs

def pushLaw : push.api.Law := fun (s, value, _) _ (out, _) =>
  Push (items.read s) value (out.map items.read items.read)

theorem push_cases : push.casesOf = fun x s Q =>
    (x.1.reserve 1 s).elim (fun p => Q (.inl (write p (fun _ => x.2.1)), ()))
                           (fun b => Q (.inr b, ())) := by kernel_rfl

theorem push_certified : push.api.certifies pushLaw push.provider := by
  apply push.certify
  rintro ⟨(b : Buffer), (v : Word), _⟩ s
  rw [push_cases]
  apply b.reserve_cases 1 s
  · intro p _ h
    change (write p (fun _ => v)).data = b.data ++ [v]
    obtain ⟨same, width, _⟩ := Buffer.ready_spec h
    simp [write, same, width]
  · intro _
    rfl

/-- The observable LIFO property follows from the two laws alone. -/
theorem lifo {xs more : List Word} {v saved item : Word} {out}
    (put : Push xs v (.inl more)) (take : Pop more saved out item) :
    out = .inl xs ∧ item = v := by
  change more = xs ++ [v] at put
  subst more
  cases out <;> simp [Pop] at take ⊢
  exact ⟨take.1.symm,take.2.symm⟩

theorem push_pop {start more : Buffer} {v : Word} {saved item : Saved} {s t : Nat}
    {out : Sum Buffer Buffer}
    (put : push.output (start,v,()) s = (.inl more, ()))
    (take : pop.output (more,saved,()) t = (out,item,())) :
    out.map items.read items.read = .inl (items.read start) ∧ item.value = v :=
  lifo (xs := items.read start) (more := items.read more) (v := v) (saved := saved.value)
    (push.satisfies_of_eq push_certified put) (pop.satisfies_of_eq certified take)

end V.Library.Stack
