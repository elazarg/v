import V.ArrayExpr

namespace V.Borrow

def compileExit (resolve : String → Except String (α → Word)) :
    (r : Bool) → Option Expr → Except String (Exit α r)
  | false, none => .ok .bare
  | true, some expr => do
    let v ← formula resolve expr
    return ⟨1 + v.cost, fun vars => .word (v.read vars)⟩
  | false, some _ => .error "returning a value requires 'returns word'"
  | true, none => .error "expected a word after 'return'"

def implicitExit : (r : Bool) → Except String (Exit α r)
  | false => .ok ⟨0, fun _ => .done⟩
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

namespace BlockRules
mutual

def compile (rules : BlockRules ρ β r) (ending : Except String β) : List ArrayStmt → Except String β
  | [] => ending
  | stmt :: rest => rules.statement rest.isEmpty (fun _ => rules.compile ending rest) stmt
termination_by structural stmts => stmts

private def statement (rules : BlockRules ρ β r) (last : Bool) (next : Unit → Except String β) :
    ArrayStmt → Except String β
  | .ret v => do
    unless last do throw "return must end its block"
    return rules.exit (← compileExit rules.resolve r v)
  | .branch test yes no => do
    checkReachable yes no last
    let test ← formula rules.resolve test
    let join := next ()
    return rules.branch test.condition (← rules.compile join yes) (← rules.compile join no)
  | .guardEq word value result => do
    let read ← rules.resolve word
    let value ← wordLiteral value
    let ret ← compileExit rules.resolve r result
    return rules.branch (.eqLit read value) (rules.exit ret) (← next ())
  | stmt => do return (← rules.step stmt) (← next ())
termination_by structural stmt => stmt

end
end BlockRules
end V.Borrow
