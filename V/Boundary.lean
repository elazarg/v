import V.Interface
import V.Contract

/-!
# Keeping procedure boundaries available to proofs

Elaboration already computes a linker for each block. Present the same
program to a proof with each direct call kept as one typed instruction.
The continuation encoding makes this field proof-only. No additional
program tree needs to be built or traversed by the executable.
-/
namespace V.Static
open Store

inductive Boundary (α β : Type) where
  | localOp (op : Op α β)
  | invoke (b : Named.Signature) (sameIn : α = b.Input) (sameOut : β = b.Output)
      (run : b.Input → Nat → b.Output × Usage)

def Boundary.sem : Sem Boundary
  | _, _, .localOp op => Store.sem op
  | _, _, .invoke _ hi ho run => by subst_vars; exact run

structure View {α β : Type} (link : Providers → Prog Op α β) where
  check : Providers → (Prog Boundary α β → Prop) → Prop
  sound : ∀ env Q, check env Q →
    ∃ p, p.run Boundary.sem = (link env).run Store.sem ∧ Q p

namespace View

variable {α β γ δ : Type}

def closed (p : Prog Op α β) : View (fun _ => p) where
  check _ Q := Q (p.link (fun op => .prim (.localOp op)))
  sound _ _ h := ⟨_, Prog.run_link _ _ p, h⟩

def invoke (b : Named.Signature) (link : Providers → Prog Op b.Input b.Output) :
    View link where
  check env Q := Q (.prim (.invoke b rfl rfl ((link env).run Store.sem)))
  sound _ _ h := ⟨_, rfl, h⟩

variable {x : Providers → Prog Op α β} {y : Providers → Prog Op γ δ}

def map (a : View x) (op : ∀ {Ω : Type → Type → Type}, Prog Ω α β → Prog Ω γ δ)
    (same : ∀ (p : Prog Boundary α β) (q : Prog Op α β),
      p.run Boundary.sem = q.run Store.sem → (op p).run Boundary.sem = (op q).run Store.sem) :
    View (fun env => op (x env)) where
  check e Q := a.check e fun p => Q (op p)
  sound e _ h := by
    obtain ⟨p, eq, ok⟩ := a.sound e _ h
    exact ⟨_, same p _ eq, ok⟩

def join {ι κ : Type} (a : View x) (b : View y)
    (op : ∀ {Ω : Type → Type → Type}, Prog Ω α β → Prog Ω γ δ → Prog Ω ι κ)
    (same : ∀ (p : Prog Boundary α β) (q : Prog Op α β)
        (r : Prog Boundary γ δ) (s : Prog Op γ δ),
      p.run Boundary.sem = q.run Store.sem → r.run Boundary.sem = s.run Store.sem →
      (op p r).run Boundary.sem = (op q s).run Store.sem) :
    View (fun env => op (x env) (y env)) where
  check e Q := a.check e fun p => b.check e fun r => Q (op p r)
  sound e _ h := by
    obtain ⟨p, ep, h⟩ := a.sound e _ h
    obtain ⟨r, er, ok⟩ := b.sound e _ h
    exact ⟨_, same p _ r _ ep er, ok⟩

end View
end V.Static
