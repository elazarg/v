import V.ArrayExpr
import V.WordTime

namespace V.Borrow

def timedFormula {ρ : Type} (resolve : String → Except String (ρ → Word)) (expr : Expr) :
    Except String (ρ → Timed Word expr.cost) :=
  expr.timed fun e => return (← formula resolve e).read

/-- The guard uses one transfer step after evaluating the expression.
    Its maximum is reserved even when the expression returns early. -/
def compileCondition (resolve : String → Except String (α → Word)) (expr : Expr) :
    Except String (Condition α) := do
  let read ← timedFormula resolve expr
  return ⟨expr.cost + 1, fun env => ((read env).map fun w => w.val != 0).add 1⟩

def compileExit (resolve : String → Except String (α → Word)) :
    (r : Bool) → Option Expr → Except String (Exit α r)
  | false, none => .ok .bare
  | true, some expr => do return .word (← timedFormula resolve expr)
  | false, some _ => .error "returning a value requires 'returns word'"
  | true, none => .error "expected a word after 'return'"

def implicitExit : (r : Bool) → Except String (Exit α r)
  | false => .ok ⟨0, fun _ => .full .done 0⟩
  | true => .error "word function requires a result on success"

mutual

/-- Return and forwarding leave the function. A scan can be empty, so
    a return inside its body cannot by itself close the enclosing path. -/
private def endsBlock : List ArrayStmt → Bool
  | [] => false
  | stmt :: rest => endsStatement stmt || endsBlock rest
termination_by structural stmts => stmts

private def endsStatement : ArrayStmt → Bool
  | .ret .. | .forward .. => true
  | .branch _ yes no => endsBlock yes && endsBlock no
  | _ => false
termination_by structural stmt => stmt

end

def checkReachable (yes no : List ArrayStmt) (last : Bool) : Except String Unit :=
  if !last && endsBlock yes && endsBlock no then
    throw "unreachable statement after both arms return"
  else pure ()

/-- Control flow for a block with a fixed borrowing environment. A
    terminating arm never forces a missing-return error in its suffix. -/
structure BlockRules (ρ β : Type) (r : Bool) where
  resolve : String → Except String (ρ → Word)
  exit : Exit ρ r → β
  branch : Condition ρ → β → β → β
  step : ArrayStmt → Except String (β → β)

/-- Each interpretation supplies its own computation and pricing rules.
    Reachability and fallthrough are identical for scans and pure words. -/
structure ControlRules (β : Type u) where
  exit : Option Expr → Except String β
  test : Expr → Except String (β → β → β)
  immediate : String → Nat → Except String (β → β → β)
  step : ArrayStmt → Except String (β → β)

namespace ControlRules
variable {β : Type u}
mutual

def compile (rules : ControlRules β) (ending : Except String β) : List ArrayStmt → Except String β
  | [] => ending
  | stmt :: rest => rules.statement rest.isEmpty (fun _ => rules.compile ending rest) stmt
termination_by structural stmts => stmts

private def statement (rules : ControlRules β) (last : Bool) (next : Unit → Except String β) :
    ArrayStmt → Except String β
  | .ret v => do
    unless last do throw "return must end its block"
    rules.exit v
  | .branch test yes no => do
    (checkReachable yes no last).bind fun _ => do
      let choose ← rules.test test
      let join := next ()
      return choose (← rules.compile join yes) (← rules.compile join no)
  | .guardEq word value result => do
    let choose ← rules.immediate word value
    return choose (← rules.exit result) (← next ())
  | stmt => do return (← rules.step stmt) (← next ())
termination_by structural stmt => stmt

end
end ControlRules

def BlockRules.compile (rules : BlockRules ρ β r) : Except String β → List ArrayStmt → Except String β :=
  ControlRules.compile {
    exit e := do return rules.exit (← compileExit rules.resolve r e)
    test expr := do return rules.branch (← compileCondition rules.resolve expr)
    immediate word n := do return rules.branch (.eqLit (← rules.resolve word) (← wordLiteral n))
    step := rules.step }

end V.Borrow
