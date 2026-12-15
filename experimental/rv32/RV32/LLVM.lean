import RV32.IR
import RV32.Loop

/- Emit ordinary LLVM. Only the entry is externally visible. No arithmetic
   carries overflow flags. Word indices refer to the saved probe value. -/
namespace RV32.LLVM
open V

private structure Output where
  lines : Array String := #[]
  next : Nat := 0
  deriving Inhabited

private abbrev Emit := StateT Output (Except String)

private def line (s : String) : Emit Unit :=
  modify fun out => {out with lines := out.lines.push s}

private def fresh : Emit String := do
  let n := (← get).next
  modify fun out => {out with next := n + 1}
  return s!"t{n}"

private def instr (s : String) : Emit String := do
  let id := "%" ++ (← fresh)
  line s!"  {id} = {s}"
  return id

private def cmp (op x y : String) := instr s!"icmp {op} i32 {x}, {y}"
private def choose (p x y : String) := instr s!"select i1 {p}, i32 {x}, i32 {y}"

private def binary (op : Bin) (x y : String) : Emit String := do
  match op with
  | .add => instr s!"add i32 {x}, {y}"
  | .sub => instr s!"sub i32 {x}, {y}"
  | .mul => instr s!"mul i32 {x}, {y}"
  | .div | .mod =>
    -- Never issue division by zero, even on an unselected path.
    let zero ← cmp "eq" y "0"
    let safe ← choose zero "1" y
    let (opcode, fallback) := match op with
      | .div => ("udiv", "0")
      | _ => ("urem", x)
    let v ← instr s!"{opcode} i32 {x}, {safe}"
    choose zero fallback v

private def pred : Cmp → String
  | .eq => "eq" | .ne => "ne" | .lt => "ult" | .le => "ule" | .gt => "ugt" | .ge => "uge"

private abbrev ReadSlot := Place → Emit String

private def args (xs : List String) := xs.map ("i32 " ++ ·)

private partial def term (read : ReadSlot) : Term → Emit String
  | .lit x => pure (toString x.val)
  | .read p => read p
  | .bin op a b => do binary op (← term read a) (← term read b)
  | .cmp op a b => do
    let p ← cmp (pred op) (← term read a) (← term read b)
    instr s!"zext i1 {p} to i32"
  | .min a b => do
    let x ← term read a
    let y ← term read b
    choose (← cmp "ult" x y) x y
  | .choose p y n => do
    let test ← cmp "ne" (← term read p) "0"
    choose test (← term read y) (← term read n)
  | .call i xs => do
    let actual := String.intercalate ", " (args (← xs.mapM (term read)))
    instr s!"call i32 @word{i}({actual})"

/-- Each arm reports whether it already ended in a return. Only continuing
    predecessors branch to the join. -/
private def branch (p : String) (yes no : Emit Bool) : Emit Bool := do
  let y ← fresh
  let n ← fresh
  let join ← fresh
  line s!"  br i1 {p}, label %{y}, label %{n}"
  line s!"{y}:"
  let yDone ← yes
  unless yDone do line s!"  br label %{join}"
  line s!"{n}:"
  let nDone ← no
  unless nDone do line s!"  br label %{join}"
  if yDone && nDone then return true
  line s!"{join}:"
  return false

private def lookup (xs : Array String) (i : Nat) : Emit String := do
  let some value := xs[i]? | throw s!"unbound IR slot {i}"
  return value

private def address (addresses : Array String) : Place → Emit String
  | .slot i => pure s!"%s{i}"
  | .element depth => lookup addresses depth

private def load (addresses : Array String) (p : Place) : Emit String := do
  let ptr ← address addresses p
  instr s!"load i32, ptr {ptr}, align 4"

private def store (v ptr : String) := line s!"  store i32 {v}, ptr {ptr}, align 4"

private def mac (addresses : Array String) (item factor carry : Place) : Emit Unit := do
  let wide := fun p => do
    let v ← load addresses p
    instr s!"zext i32 {v} to i64"
  let x ← wide item
  let m ← wide factor
  let c ← wide carry
  let product ← instr s!"mul i64 {x}, {m}"
  let total ← instr s!"add i64 {product}, {c}"
  let high ← instr s!"lshr i64 {total}, 32"
  store (← instr s!"trunc i64 {total} to i32") (← address addresses item)
  store (← instr s!"trunc i64 {high} to i32") (← address addresses carry)

private def count (read : ReadSlot) : Extent → Emit String
  | .all | .divided 1 => pure "%length"
  | .divided d => do
    unless 0 < d && d < radix do throw "invalid scan divisor"
    instr s!"udiv i32 %length, {d}"
  | .limit e => do
    let x ← term read e
    choose (← cmp "ult" x "%length") x "%length"

/-- Capture the count in the preheader. The latch advances the offset only
    after a continuing visit. A return exits the kernel from the body. -/
private def scan (reverse : Bool) (visits : String) (visit : String → Emit Bool) : Emit Unit := do
  let pre ← fresh
  let header ← fresh
  let body ← fresh
  let latch ← fresh
  let done ← fresh
  let next ← fresh
  line s!"  br label %{pre}"
  line s!"{pre}:"
  line s!"  br label %{header}"
  line s!"{header}:"
  let offset ← instr s!"phi i32 [0, %{pre}], [%{next}, %{latch}]"
  let live ← cmp "ult" offset visits
  line s!"  br i1 {live}, label %{body}, label %{done}"
  line s!"{body}:"
  let i ← Loop.address (binary .sub) "1" "%length" offset reverse
  let ptr ← instr s!"getelementptr i32, ptr %data, i32 {i}"
  unless ← visit ptr do line s!"  br label %{latch}"
  line s!"{latch}:"
  line s!"  %{next} = add i32 {offset}, 1"
  line s!"  br label %{header}"
  line s!"{done}:"

private partial def block (addresses : Array String) (body : List Stmt) : Emit Bool := do
  let read := load addresses
  for op in body do
    match op with
    | .assign dest e => store (← term read e) (← address addresses dest)
    | .branch test y n =>
      let p ← cmp "ne" (← term read test) "0"
      if ← branch p (block addresses y) (block addresses n) then return true
    | .probe e y n =>
      let offset ← term read e
      let hit := do
        let a ← instr s!"getelementptr i32, ptr %data, i32 {offset}"
        block (addresses.push a) y
      if ← branch (← cmp "ult" offset "%length") hit (block addresses n) then return true
    | .scan reverse extent stmts =>
      scan reverse (← count read extent) fun ptr => block (addresses.push ptr) stmts
    | .mac item factor carry => mac addresses item factor carry
    | .ret e =>
      let v ← term read e
      line s!"  ret i32 {v}"
      return true
  return false

private def kernel (k : Kernel) (symbol : String) (edit : Bool) (md : Nat) : Emit Unit := do
  let params := (List.range k.arity).map fun i => s!"%a{i}"
  let region := if edit then ["ptr %data", "i32 %length"] else []
  let sig := String.intercalate ", " (region ++ args params)
  line (s!"define internal i32 @{symbol}({sig}) !v.steps !{md} " ++ "{")
  for i in [:k.slots] do
    line s!"  %s{i} = alloca i32, align 4"
    store (if i < k.arity then s!"%a{i}" else "0") s!"%s{i}"
  unless ← block #[] k.body do line "  ret i32 0"
  line "}"

private def param (vars : Array String) : ReadSlot
  | .slot i => lookup vars i
  | .element _ => throw "no active loan"

private def route (width : Nat) (vars : Array String) : Route → Emit Bool
  | .exit tag => do
    line s!"  ret i32 {tag.code}"
    return true
  | .bind e next => do
    let v ← term (param vars) e
    route width (vars.push v) next
  | .branch test y n => do
    let v ← term (param vars) test
    branch (← cmp "ne" v "0") (route width vars y) (route width vars n)
  | .lend side i ts bindResult next => do
    let values ← ts.mapM (term (param vars))
    let region := match side with
      | .state => ["ptr %state", "i32 4"]
      | .output => ["ptr %output", s!"i32 {width}"]
    let actual := String.intercalate ", " (region ++ args values)
    let v ← instr s!"call i32 @edit{i}({actual})"
    route width (if bindResult then vars.push v else vars) next

private def emit (m : Image) : Emit Unit := do
  line "target triple = \"riscv32-unknown-none-elf\""
  for k in m.words, i in [:m.words.size] do kernel k s!"word{i}" false (i + 1)
  for k in m.edits, i in [:m.edits.size] do kernel k s!"edit{i}" true (m.words.size + i + 1)
  line "define i32 @v_step(ptr %state, ptr %output, i32 %event) !v.entry !0 {"
  discard <| route m.width #["%event"] m.router
  line "}"
  line ("!0 = !{" ++ s!"!\"grant frames cells width\", i64 {m.grant}, i64 {m.frames}, i64 {m.cells}, i32 {m.width}" ++ "}")
  for (k, i) in (m.words ++ m.edits).toList.zipIdx do
    line (s!"!{i+1} = !" ++ "{" ++ s!"!\"state output\", i64 {k.steps.1}, i64 {k.steps.2}" ++ "}")

def render (m : Image) : Except String String := do
  let (_, out) ← (emit m).run {}
  return String.intercalate "\n" out.lines.toList ++ "\n"

end RV32.LLVM
