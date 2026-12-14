import V.TimeAtom

namespace V.Linear

/-- Sparse degree-two terms supplement the existing affine representation.
    Only time may be quadratic. All substitutions are affine. -/
structure Time (k : Nat) where
  linear : Form k
  terms : Terms k

namespace Time

def ofForm (a : Form k) : Time k := ⟨a, []⟩
def const (n : Nat) : Time k := ofForm (.const n)
def capacity : Time k := ofForm .capacity

def eval (p : Time k) (c : Nat) (xs : Vector Word k) :=
  p.linear.eval c xs + Terms.eval p.terms c xs

theorem mono (p : Time k) (xs : Vector Word k) (h : c ≤ d) :
    p.eval c xs ≤ p.eval d xs :=
  Nat.add_le_add (p.linear.mono xs h) (Terms.mono p.terms xs h)

@[simp] theorem eval_ofForm (a : Form k) (c : Nat) (xs : Vector Word k) :
    (ofForm a).eval c xs = a.eval c xs := rfl

@[simp] theorem eval_const (n c : Nat) (xs : Vector Word k) :
    (const n).eval c xs = n := by simp [const]

@[simp] theorem eval_capacity (c : Nat) (xs : Vector Word k) :
    capacity.eval c xs = c := by simp [capacity]

def poly (base slope square : Nat) : Time k :=
  ⟨(Form.const base).add (Form.capacity.scale slope),
    if square == 0 then [] else [((.capacity, .capacity), square)]⟩

@[simp] theorem eval_poly (base slope square c : Nat) (xs : Vector Word k) :
    (poly base slope square).eval c xs = base + slope * c + square * c * c := by
  cases square <;> simp [poly, eval, Terms.eval, Atom.eval]

def prettyWith (p : Time k) (names : List String) (sizeName : String) : String :=
  if p.terms.isEmpty then p.linear.prettyWith names sizeName
  else
    let name := fun a => match (a : Atom k) with
      | .capacity => sizeName
      | .param i => names[i.val]?.getD "?"
    let products := p.terms.map fun ((x, y), n) =>
      (if n == 1 then "" else s!"{n}*") ++ s!"{name x}*{name y}"
    let rest := p.linear.prettyWith names sizeName
    String.intercalate " + " (products ++ if rest == "0" then [] else [rest])

def pretty (p : Time k) (names : List String) : String :=
  p.prettyWith names (if names.contains "capacity" then "capacity(owner)" else "capacity")

end Time
end V.Linear
