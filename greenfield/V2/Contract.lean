import V2.Core

/-!
# Contracts for open programs

An imported operation declares when the caller may use it and a relation
on the possible results and receipts. The checker of a continuation must
accept every permitted combination of data, exit and receipt. In particular
it cannot combine the cost of one exit with the postcondition of another.

The precondition transformer is a proposition. A Lean proof can discharge
an obligation for all inputs even when the automatic price checker cannot.
-/
namespace V2

structure Contract (α β : Type) where
  requires : α → Nat → Prop
  ensures : α → Nat → β × Usage → Prop

abbrev Rules (Op : Type → Type → Type) :=
  ∀ {α β : Type}, Op α β → Contract α β

variable {Op : Type → Type → Type} {α β : Type}

def Contract.Models (C : Contract α β) (f : α → Nat → β × Usage) : Prop :=
  ∀ a s, C.requires a s → C.ensures a s (f a s)

def Contract.Refines (new old : Contract α β) : Prop :=
  ∀ a s, old.requires a s → new.requires a s ∧
    ∀ r, new.ensures a s r → old.ensures a s r

theorem Contract.Refines.use {new old : Contract α β} {f : α → Nat → β × Usage}
    (refine : new.Refines old) (h : new.Models f) : old.Models f := by
  intro a s ok
  obtain ⟨pre, post⟩ := refine a s ok
  exact post _ (h a s pre)

def Implements (sem : Sem Op) (api : Rules Op) : Prop :=
  ∀ {A B} (op : Op A B), (api op).Models (sem op)

namespace Prog

abbrev Post (β : Type) := β × Usage → Prop

def follow (u : Usage) (Q : Post β) : Post β := fun r => Q (r.1, u.seq r.2)

def repeatWP (step : α → Nat → Post α → Prop) : Nat → α → Nat → Post α → Prop
  | 0, a, _, Q => Q (a, .zero)
  | n+1, a, s, Q =>
    step a s fun r => repeatWP step n r.1 (r.2.cells.remaining s) (follow r.2 Q)

/-- Check every legal result of every import. The context available to the
suffix includes exactly the owners and space returned by that result. -/
def wp (api : Rules Op) {α β : Type} : Prog Op α β → α → Nat → Post β → Prop
  | .skip, a, _, Q => Q (a, .zero)
  | .tick n, a, _, Q => Q (a, .tick n)
  | .prim op, a, s, Q => (api op).requires a s ∧ ∀ r, (api op).ensures a s r → Q r
  | .seq x y, a, s, Q =>
    x.wp api a s fun r => y.wp api r.1 (r.2.cells.remaining s) (follow r.2 Q)
  | .first x, (a,b), s, Q => x.wp api a s fun r => Q ((r.1,b),r.2)
  | .swap, (a,b), _, Q => Q ((b,a), .zero)
  | .unit, a, _, Q => Q ((a,()), .zero)
  | .ununit, (a,_), _, Q => Q (a, .zero)
  | .dist, (x,y), _, Q => Q (x.elim (fun a => .inl (a,y)) (fun b => .inr (b,y)), .zero)
  | .assoc, ((a,b),c), _, Q => Q ((a,b,c), .zero)
  | .inl, a, _, Q => Q (.inl a, .zero)
  | .inr, b, _, Q => Q (.inr b, .zero)
  | .branch x y, choice, s, Q =>
    choice.elim (fun a => x.wp api a s Q) (fun b => y.wp api b s Q)
  | .loop n body, a, s, Q => repeatWP (body.wp api) n a s Q
  | .call body, a, s, Q => body.wp api a s fun r => Q (r.1,r.2.invoke)

theorem wp_sound {api : Rules Op} {sem : Sem Op} (impl : Implements sem api)
    (p : Prog Op α β) (a : α) (s : Nat) (Q : Post β) (ok : p.wp api a s Q) :
    Q (p.run sem a s) := by
  induction p generalizing s with
  | skip | tick | swap | unit | ununit | dist | assoc | inl | inr => exact ok
  | prim op =>
    rw [wp] at ok
    exact ok.2 _ (impl op a s ok.1)
  | seq x y ih ik =>
    rw [wp] at ok
    have rest := ih a s _ ok
    exact ik _ _ _ rest
  | first x ih =>
    rw [wp] at ok
    exact ih _ _ _ ok
  | branch x y ih ik =>
    cases a with
    | inl a => exact ih a s Q ok
    | inr b => exact ik b s Q ok
  | loop n body ih =>
    rw [wp] at ok
    rw [run]
    induction n generalizing a s Q with
    | zero => exact ok
    | succ n hk =>
      rw [repeatWP] at ok
      exact hk _ _ _ (ih a s _ ok)
  | call body ih =>
    rw [wp] at ok
    exact ih _ _ _ ok

def Verified (p : Prog Op α β) (api : Rules Op) (C : Contract α β) : Prop :=
  ∀ a s, C.requires a s → p.wp api a s (C.ensures a s)

/-- An unchanged client certificate works for any provider table satisfying
the imports, even if the two implementations choose different exits. -/
theorem substitute {p : Prog Op α β} {api : Rules Op} {C : Contract α β}
    (checked : p.Verified api C) {sem : Sem Op} (impl : Implements sem api) :
    C.Models (p.run sem) := fun a s pre => wp_sound impl p a s _ (checked a s pre)

end Prog
end V2

namespace V2

/-- Separate compilation substitutes typed code for each import slot. -/
abbrev Link (Op Impl : Type → Type → Type) :=
  ∀ {α β : Type}, Op α β → Prog Impl α β

namespace Prog
variable {Op Impl : Type → Type → Type} {α β : Type}

def link (table : Link Op Impl) {α β : Type} : Prog Op α β → Prog Impl α β
  | .prim op => table op
  | .skip => .skip
  | .tick n => .tick n
  | .seq x y => .seq (x.link table) (y.link table)
  | .first x => .first (x.link table)
  | .swap => .swap
  | .unit => .unit
  | .ununit => .ununit
  | .dist => .dist
  | .assoc => .assoc
  | .inl => .inl
  | .inr => .inr
  | .branch l r => .branch (l.link table) (r.link table)
  | .loop n body => .loop n (body.link table)
  | .call body => .call (body.link table)

def linked (sem : Sem Impl) (table : Link Op Impl) : Sem Op :=
  fun op => (table op).run sem

theorem run_link (table : Link Op Impl) (sem : Sem Impl) (p : Prog Op α β) :
    (p.link table).run sem = p.run (linked sem table) := by
  induction p <;> (funext a s; simp_all only [run, link, linked])

theorem link_sound {p : Prog Op α β} {api : Rules Op} {C : Contract α β}
    (checked : p.Verified api C) {sem : Sem Impl} {table : Link Op Impl}
    (impl : Implements (linked sem table) api) : C.Models ((p.link table).run sem) := by
  rw [run_link]
  exact substitute checked impl

end Prog
end V2
