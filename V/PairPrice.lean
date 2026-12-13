import V.LinearFlow

namespace V.Linear
open Owned

namespace Form

/-- Both components may use the same words, but they divide the incoming
    capacity. Each cell contributes at most the larger capacity coefficient. -/
def together (f g : Form k) : Form k :=
  { f.add g with cap := max f.cap g.cap }

private theorem eval_at_zero (f : Form k) (c : Nat) (xs : Vector Word k) :
    f.eval c xs = f.eval 0 xs + f.cap * c := by
  simp only [eval, Nat.mul_zero]
  omega

theorem eval_together (f g : Form k) (x y c : Nat) (xs : Vector Word k) (h : x + y ≤ c) :
    f.eval x xs + g.eval y xs ≤ (f.together g).eval c xs := by
  have zero : (f.together g).eval 0 xs = (f.add g).eval 0 xs := rfl
  have left := Nat.mul_le_mul_right x (Nat.le_max_left f.cap g.cap)
  have right := Nat.mul_le_mul_right y (Nat.le_max_right f.cap g.cap)
  have both := Nat.mul_le_mul_left (max f.cap g.cap) h
  rw [Nat.mul_add] at both
  rw [eval_at_zero f x, eval_at_zero g y, eval_at_zero (f.together g) c, zero,
    eval_add, show (f.together g).cap = max f.cap g.cap from rfl]
  omega

end Form

namespace Time

def together (f g : Time k) : Time k :=
  ⟨f.linear.together g.linear, Terms.together f.terms g.terms⟩

theorem eval_together (f g : Time k) (x y c : Nat) (xs : Vector Word k) (h : x + y ≤ c) :
    f.eval x xs + g.eval y xs ≤ (f.together g).eval c xs := by
  have := Form.eval_together f.linear g.linear x y c xs h
  have := Terms.eval_together f.terms g.terms x y c xs h
  simp only [eval, together]
  omega

end Time

namespace Effect

/-- Sequence actions on disjoint inputs. The second action sees its own
    original input even when the first action grows its result. -/
def together (f g : Effect k) : Effect k where
  grant := .single (f.grant.collapse.together g.grant.collapse)
  debit := f.debit.together g.debit
  peak := .single (f.peak.collapse.together g.peak.collapse)
  growth := f.growth.together g.growth
  depth := max f.depth g.depth

theorem Covers.together {A B C D E F : Type}
    [Footprint A] [Footprint B] [Footprint C] [Footprint D] [Footprint E] [Footprint F]
    {a : A} {b : B} {input : E} {s t w : Nat} {f g : Effect k} {xs : Vector Word k}
    {u : Receipt a C s} {v : Receipt b D t} {r : Receipt input F w}
    (hu : f.Covers xs u) (hv : g.Covers xs v)
    (need : r.need ≤ u.need + v.need)
    (debit : r.need + u.give + v.give ≤ r.give + u.need + v.need)
    (peak : r.peak ≤ u.peak + v.peak)
    (out : cells r.out = cells u.out + cells v.out)
    (frames : r.frames ≤ max u.frames v.frames)
    (split : cells input = cells a + cells b) :
    (f.together g).Covers xs r := by
  have cap : cells a - 1 + (cells b - 1) ≤ cells input - 1 := by omega
  have := Time.eval_together f.grant.collapse g.grant.collapse _ _ _ xs cap
  have := Time.eval_together f.debit g.debit _ _ _ xs cap
  have := Time.eval_together f.peak.collapse g.peak.collapse _ _ _ xs cap
  have := Form.eval_together f.growth g.growth _ _ _ xs cap
  have left := hu.collapse
  have right := hv.collapse
  simp only [Covers, Effect.collapse, Effect.together, Upper.eval_single] at left right ⊢
  omega

end Effect
end V.Linear
