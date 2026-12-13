import V.LinearUpper
import V.LinearFacts
import V.Owned

namespace V.Linear
open Owned

/-- A peak requirement and the amount still in use on return. -/
structure Demand (k : Nat) where
  peak : Upper k
  residual : Time k

namespace Demand

/-- Both resources see the same change of capacity. Only the residual of
    this resource shifts the next peak. -/
def seq (f g : Demand k) (growth : Form k) : Demand k where
  peak := f.peak.join (g.peak.follow f.residual growth)
  residual := f.residual.add (g.residual.after growth)

/-- The second operation can start at any capacity within the growth bound. -/
theorem seq_bounds (f g : Demand k) {growth : Form k} {c d : Nat} {xs : Vector Word k}
    (cap : d ≤ c + growth.eval c xs) :
    max (f.peak.eval c xs) (f.residual.eval c xs + g.peak.eval d xs) ≤
      (f.seq g growth).peak.eval c xs ∧
    f.residual.eval c xs + g.residual.eval d xs ≤ (f.seq g growth).residual.eval c xs := by
  simp only [seq, Upper.eval_join, Upper.eval_follow, Time.eval_add, Time.eval_after]
  have := g.peak.mono xs cap
  have := g.residual.mono xs cap
  omega

end Demand

/-- The maximum required during a call differs from what is still tied up at
    its return. Both pairs use the incoming capacity as their baseline. -/
structure Effect (k : Nat) where
  grant : Upper k := .single (.const 0)
  debit : Time k := .const 0
  peak : Upper k := .single (.const 0)
  growth : Form k := .const 0
  depth : Nat := 0
  facts : Facts k := {}

namespace Effect

variable {A B C : Type} [Footprint A] [Footprint B] [Footprint C]
  {a : A} {space : Nat} {xs : Vector Word k} {f g : Effect k}

def Covers (e : Effect k) (xs : Vector Word k) (r : Receipt a B space) : Prop :=
  let c := cells a - 1
  r.need ≤ e.grant.eval c xs ∧
  r.need ≤ r.give + e.debit.eval c xs ∧
  r.peak ≤ e.peak.eval c xs ∧
  cells r.out ≤ cells a + e.growth.eval c xs ∧
  r.frames ≤ e.depth

def time (f : Effect k) : Demand k := ⟨f.grant, f.debit⟩
def memory (f : Effect k) : Demand k := ⟨f.peak, .ofForm f.growth⟩

def seq (f g : Effect k) : Effect k :=
  let t := f.time.seq g.time f.growth
  let m := f.memory.seq g.memory f.growth
  { grant := t.peak, debit := t.residual
    peak := m.peak, growth := m.residual.linear
    depth := max f.depth g.depth, facts := f.facts.seq g.facts }

theorem time_seq (f g : Effect k) : (f.seq g).time = f.time.seq g.time f.growth := rfl

/-- Affine growth stays affine under sequencing, so projecting the linear
    part of the memory residual preserves the entire demand. -/
theorem memory_seq (f g : Effect k) : (f.seq g).memory = f.memory.seq g.memory f.growth := rfl

theorem Covers.seq {u : Receipt a B space}
    {v : Receipt u.out C (cells a + space - cells u.out)}
    (hu : f.Covers xs u) (hv : g.Covers xs v) : (f.seq g).Covers xs (u.seq v) := by
  obtain ⟨grant₁, debit₁, peak₁, growth₁, frames₁⟩ := hu
  obtain ⟨grant₂, debit₂, peak₂, growth₂, frames₂⟩ := hv
  have cap : cells u.out - 1 ≤ cells a - 1 + f.growth.eval (cells a - 1) xs := by omega
  have timeBound := f.time.seq_bounds g.time cap
  have memBound := f.memory.seq_bounds g.memory cap
  rw [← time_seq] at timeBound
  rw [← memory_seq] at memBound
  simp only [time, memory, Time.eval_ofForm] at timeBound memBound
  have credit := u.credit.seq_bounds v.credit grant₁ debit₁ grant₂ debit₂
  refine ⟨Nat.le_trans credit.1 timeBound.1,
    Nat.le_trans credit.2 (Nat.add_le_add_left timeBound.2 _), ?_, ?_, ?_⟩
  · apply Nat.le_trans _ memBound.1
    simp only [Receipt.seq]
    omega
  · apply Nat.le_trans _ (Nat.add_le_add_left memBound.2 (cells a))
    simp only [Receipt.seq]
    omega
  · change max u.frames v.frames ≤ max f.depth g.depth
    omega

def charge (frames : Nat) (f : Effect k) (cost : Nat := 1) : Effect k :=
  { f with grant := f.grant.follow (.const cost) (.const 0),
           debit := (Time.const cost).add f.debit, depth := frames + f.depth }

theorem Covers.charge {r : Receipt a B space} (h : f.Covers xs r) (frames : Nat) (cost : Nat := 1) :
    (f.charge frames cost).Covers xs (r.charge frames cost) := by
  simp only [Covers, Effect.charge, Receipt.charge,
    Upper.eval_follow, Form.eval_const, Time.eval_const, Time.eval_add, Nat.add_zero] at *
  omega

def pass (f : Effect j) (args : Vector (Operand k) j) : Effect k where
  grant := f.grant.pass args
  debit := f.debit.pass args
  peak := f.peak.pass args
  growth := f.growth.pass args
  depth := f.depth
  facts := f.facts.pass args

theorem Covers.pass {r : Receipt a B space} {e : Effect j} {args : Vector (Operand k) j}
    (h : e.Covers (args.map (Operand.read xs)) r) : (e.pass args).Covers xs r := by
  simpa only [Covers, Effect.pass, Form.eval_pass, Time.eval_pass, Upper.eval_pass] using h

def join (f g : Effect k) : Effect k where
  grant := f.grant.join g.grant
  debit := f.debit.join g.debit
  peak := f.peak.join g.peak
  growth := f.growth.join g.growth
  depth := max f.depth g.depth

theorem covers_join {r : Receipt a B space} (h : f.Covers xs r ∨ g.Covers xs r) :
    (f.join g).Covers xs r := by
  have := Time.eval_join f.debit g.debit (cells a - 1) xs
  have := Form.eval_join f.growth g.growth (cells a - 1) xs
  simp only [Covers, join, Upper.eval_join] at h ⊢
  omega

def collapse (f : Effect k) : Effect k :=
  { f with grant := .single f.grant.collapse, peak := .single f.peak.collapse }

theorem Covers.collapse {r : Receipt a B space} (h : f.Covers xs r) :
    f.collapse.Covers xs r := by
  have := f.grant.le_collapse (cells a - 1) xs
  have := f.peak.le_collapse (cells a - 1) xs
  simp only [Covers, Effect.collapse, Upper.eval_single] at h ⊢
  omega

end Effect
end V.Linear
