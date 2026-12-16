import V.IndexProof

namespace V.Borrow.Indexed.AddressMachine

/-- Postfix address evaluation. The instruction count is the price.
    Addresses are natural numbers, including intermediate products. -/
inductive Op where
  | push (x : Nat)
  | cursor
  | size
  | add
  | sub
  | mul
  | div

def emit : IndexExpr → List Op → List Op
  | .lit x, rest => .push x :: rest
  | .var _, rest => .cursor :: rest
  | .length _, rest => .size :: rest
  | .add a b, rest => emit a (emit b (.add :: rest))
  | .sub a b, rest => emit a (emit b (.sub :: rest))
  | .mul a b, rest => emit a (emit b (.mul :: rest))
  | .div a d, rest => emit a (.push d :: .div :: rest)

def run (i n : Nat) : List Op → List Nat → Option (List Nat)
  | [], s => some s
  | .push x :: ops, s => run i n ops (x :: s)
  | .cursor :: ops, s => run i n ops (i :: s)
  | .size :: ops, s => run i n ops (n :: s)
  | .add :: ops, y :: x :: s => run i n ops ((x + y) :: s)
  | .sub :: ops, y :: x :: s => run i n ops ((x - y) :: s)
  | .mul :: ops, y :: x :: s => run i n ops ((x * y) :: s)
  | .div :: ops, y :: x :: s => run i n ops ((x / y) :: s)
  | _, _ => none

theorem push (i n : Nat) (e : IndexExpr) (ops : List Op) (s : List Nat) :
    run i n (emit e ops) s = run i n ops (addressValue i n e :: s) := by
  induction e generalizing ops s <;> simp only [emit, addressValue, run, *]

def price (e : IndexExpr) := (emit e []).length

theorem price_eq (e : IndexExpr) : price e = addressCost e := by
  suffices ∀ ops, (emit e ops).length = addressCost e + ops.length from this []
  intro ops
  induction e generalizing ops <;> simp only [emit, List.length_cons, addressCost, *] <;> omega

def locate (n i : Nat) (e : IndexExpr) : Option (Fin n) := do
  let [j] ← run i n (emit e []) [] | none
  if h : j < n then some ⟨j, h⟩ else none

theorem resolve {n d : Nat} {cursor array : String} {pos : 0 < d} {e : IndexExpr} {a : Address d}
    (ok : compileAddress cursor array d pos e = .ok a) (i : Fin (n / d)) :
    locate n i.val e = some (a.read i) := by
  have h := (compileAddress_spec ok).2 i
  simp only [locate, push, run, bind, Option.bind, ← h, dite_eq_left (a.read i).isLt]

end V.Borrow.Indexed.AddressMachine
