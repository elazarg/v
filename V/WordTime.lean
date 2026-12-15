import V.WordExpr

namespace V

mutual
/-- The flag only selects the fast path for ordinary fixed-price formulas. -/
def Expr.variableCost : Expr → Bool
  | .invoke _ args code => (code.map WordCode.variableCost).getD false || variableArgs args
  | .bin _ l r | .compare _ l r | .min l r => l.variableCost || r.variableCost
  | .select c y n => c.variableCost || y.variableCost || n.variableCost
  | _ => false
termination_by structural e => e

private def Expr.variableArgs : List Expr → Bool
  | [] => false
  | e :: rest => e.variableCost || variableArgs rest
termination_by structural es => es
end

namespace Timed

def add (x : Timed α m) (n : Nat) : Timed α (m + n) :=
  ⟨x.val, x.spent + n, Nat.add_le_add_right x.paid n⟩

def binary (op : Word → Word → Word) (x : Timed Word m) (y : Timed Word n) :
    Timed Word (m + n + 1) :=
  (x.bind fun a => y.map (op a)).add 1

def choose (test : Timed Word c) (yes : Timed Word m) (no : Timed Word n) :
    Timed Word (c + m + n + 1) :=
  ⟨Word.select test.val yes.val no.val, test.spent + yes.spent + no.spent + 1,
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add test.paid yes.paid) no.paid) _⟩

end Timed

/-- Compile the variable-price part of a word expression. The surrounding
    context still checks each fixed subtree (including count conversions).
    Values and work travel together, so pricing never replays a call. -/
abbrev WordReader (ρ : Type) := Expr → Except String (ρ → Word)

private def fixed (read : WordReader ρ) (e : Expr) :
    Except String (ρ → Timed Word e.cost) := do
  let get ← read e
  return fun env => .full (get env) e.cost

-- Counts may exceed a word. Keep a narrowing operation intact when a
-- child requires its count context, before compiling any of its operands.
private def Expr.mayBeCount : Expr → Bool
  | .length _ => true
  | .lit n => n ≥ radix
  | .min x y => x.mayBeCount && y.mayBeCount
  | .bin .div x (.lit (_ + 1)) => x.mayBeCount
  | _ => false

mutual
def Expr.timed (read : WordReader ρ) (e : Expr) :
    Except String (ρ → Timed Word e.cost) :=
  if !e.variableCost then fixed read e else
  match e with
  | .invoke name args (some code) => do
    if h : args.length = code.params.length then
      let inputs ← Expr.timedArgs read args
      return fun env => (inputs env).bind fun xs =>
        code.run ⟨xs.val.toArray, by simp [xs.property, h]⟩
    else throw s!"wrong number of arguments for word function '{name}'"
  | .bin op l r => do
    if op matches .div then
      if r.mayBeCount then return ← fixed read (.bin op l r)
    let a ← l.timed read
    let b ← r.timed read
    return fun env => Timed.binary op.evalWord (a env) (b env)
  | .compare op l r => do
    let a ← l.timed read
    let b ← r.timed read
    return fun env => Timed.binary op.evalWord (a env) (b env)
  | .min l r => do
    -- A minimum may also narrow an unbounded count. Let the context
    -- handle the whole conversion if either input alone is not a word.
    if l.mayBeCount || r.mayBeCount then return ← fixed read (.min l r)
    let a ← l.timed read
    let b ← r.timed read
    return fun env => Timed.binary Min.min (a env) (b env)
  | .select c y n => do
    let test ← c.timed read
    let yes ← y.timed read
    let no ← n.timed read
    return fun env => Timed.choose (test env) (yes env) (no env)
  | other => fixed read other
termination_by structural e

-- Cons once per argument, then pack the vector once at the call.
def Expr.timedArgs (read : WordReader ρ) (args : List Expr) :
    Except String (ρ → Timed { xs : List Word // xs.length = args.length } (Expr.argsCost args)) :=
  match args with
  | [] => pure <| fun _ => .full ⟨[], rfl⟩ 0
  | x :: xs => do
    let head ← x.timed read
    let tail ← Expr.timedArgs read xs
    return fun env => (head env).bind fun w =>
      (tail env).map fun ws => ⟨w :: ws.val, by simp [ws.property]⟩
termination_by structural args
end

end V
