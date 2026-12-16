import V.Buffer

namespace V

inductive Bin where
  | add | sub | mul | div | mod
  deriving Repr, Inhabited, DecidableEq

inductive Cmp where
  | eq | ne | lt | le | gt | ge
  deriving Repr, Inhabited, DecidableEq

def Cmp.test : Cmp → Nat → Nat → Bool
  | .eq => (· == ·)
  | .ne => (· != ·)
  | .lt => (· < ·)
  | .le => (· ≤ ·)
  | .gt => (· > ·)
  | .ge => (· ≥ ·)

/-- Word operators have the same semantics in every frame. -/
def Bin.evalWord (op : Bin) (x y : Word) : Word :=
  let v := match op with
    | .add => x.val + y.val
    | .sub => x.val + radix - y.val
    | .mul => x.val * y.val
    | .div => x.val / y.val
    | .mod => x.val % y.val
  ⟨v % radix, Nat.mod_lt _ (by decide)⟩

def Cmp.evalWord (op : Cmp) (x y : Word) : Word :=
  if op.test x.val y.val then ⟨1, by decide⟩ else ⟨0, by decide⟩

theorem Cmp.evalWord_le (op : Cmp) (x y : Word) : (op.evalWord x y).val ≤ 1 := by
  unfold evalWord
  split <;> decide

def Word.select (test yes no : Word) : Word := if test.val != 0 then yes else no

/-- Public formulas have positional variables and no function table.
    An implementation cannot change their meaning by rebinding a helper. -/
inductive WordTerm (k : Nat) where
  | arg (i : Fin k)
  | lit (w : Word)
  | bin (op : Bin) (a b : WordTerm k)
  | cmp (op : Cmp) (a b : WordTerm k)
  | minimum (a b : WordTerm k)
  | choose (test yes no : WordTerm k)
  deriving DecidableEq, Repr

namespace WordTerm

variable {j k : Nat}

def eval (xs : Vector Word k) : WordTerm k → Word
  | .arg i => xs[i]
  | .lit w => w
  | .bin op a b => op.evalWord (eval xs a) (eval xs b)
  | .cmp op a b => op.evalWord (eval xs a) (eval xs b)
  | .minimum a b => min (eval xs a) (eval xs b)
  | .choose t a b => Word.select (eval xs t) (eval xs a) (eval xs b)

def subst (args : Vector (WordTerm j) k) : WordTerm k → WordTerm j
  | .arg i => args[i]
  | .lit w => .lit w
  | .bin op a b => .bin op (subst args a) (subst args b)
  | .cmp op a b => .cmp op (subst args a) (subst args b)
  | .minimum a b => .minimum (subst args a) (subst args b)
  | .choose t a b => .choose (subst args t) (subst args a) (subst args b)

theorem eval_subst (args : Vector (WordTerm j) k) (xs : Vector Word j) (t : WordTerm k) :
    (t.subst args).eval xs = t.eval (args.map (eval xs)) := by
  induction t <;> simp [subst, eval, *]

def render (names : List String) : WordTerm k → String
  | .arg i => names[i.val]?.getD s!"arg{i.val}"
  | .lit w => toString w.val
  | .bin op a b =>
    let sym := match op with
      | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%"
    s!"({render names a} {sym} {render names b})"
  | .cmp op a b =>
    let sym := match op with
      | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="
    s!"({render names a} {sym} {render names b})"
  | .minimum a b => s!"min({render names a}, {render names b})"
  | .choose t a b => s!"select({render names t}, {render names a}, {render names b})"

end WordTerm
end V
