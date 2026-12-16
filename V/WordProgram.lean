import V.WordSource

namespace V.WordSource

/-! Interpret resolved word statements directly. Missing bindings and
    unsupported operations have no execution. A well-formed function never
    reaches the absent return at the end of its outer block. -/

abbrev Run (α β : Type) := α → Option (β × Nat)
abbrev Frame (ns : List String) := Vector Word ns.length
abbrev Pass (ns : List String) := Run (Frame ns) (Frame ns × Bool)
abbrev Body (ns : List String) := Run (Frame ns) Word

def followed (f : Run α β) (g : Run β γ) : Run α γ := fun x => do
  let (y, a) ← f x
  let (z, b) ← g y
  return (z, a + b)

def choose (test : Run α Bool) (yes no : Run α β) : Run α β := fun x => do
  let (take, a) ← test x
  let (z, b) ← if take then yes x else no x
  return (z, a + b)

/-- Count actual visits with an explicit running total. The last edit
    before a break survives. The inner repeat can only stop itself. -/
def iterate (body : Run α (α × Bool)) : Nat → Nat → α → Option (α × Nat)
  | 0, paid, x => some (x, paid)
  | n+1, paid, x => do
    let ((y, more), ticks) ← body x
    if more then iterate body n (paid + ticks) y else return (y, paid + ticks)

def repeatBody (limit : RepeatBound) (body : Run α (α × Bool)) : Run α α :=
  match limit with
  | .fixed n => iterate body n 2
  | _ => fun _ => none

variable (ns : List String)

def store (name : String) (e : Expr) : Run (Frame ns) (Frame ns) := fun xs => do
  let (w, ticks) ← eval ns xs e
  let i := ns.idxOf name
  if h : i < ns.length then return (xs.set i w h, ticks + 1) else none

def truth (e : Expr) : Run (Frame ns) Bool := fun xs => do
  let (w, ticks) ← eval ns xs e
  let work := match e with
    | .compare _ (.lit _) (.var _) | .compare _ (.var _) (.lit _) => 1
    | _ => ticks + 1
  return (w.val != 0, work)

def immediate (name : String) (n : Nat) : Run (Frame ns) Bool := fun xs => do
  let w ← xs[ns.idxOf name]?
  return (w.val == n, 1)

def leave (more : Bool) : Pass ns := fun xs => some ((xs, more), 1)

def visit (tail : Pass ns) : RepeatStmt → Pass ns
  | .done => tail
  | .stop => leave ns false
  | .next _ => leave ns true
  | .step (.set name e) rest => followed (store ns name e) (visit tail rest)
  | .nested bound inner rest =>
    followed (repeatBody bound (visit (leave ns true) inner)) (visit tail rest)
  | .branch test yes no rest =>
    let join := visit tail rest
    choose (truth ns test) (visit join yes) (visit join no)
  | .step .. | .probe .. => fun _ => none

def returnWord (e : Option Expr) : Body ns := fun xs => do
  let (w, ticks) ← eval ns xs (← e)
  return (w, ticks + 1)

def block (tail : Body ns) : List ArrayStmt → Body ns
  | [] => tail
  | .ret e :: _ => returnWord ns e
  | .guardEq name n result :: rest =>
    choose (immediate ns name n) (returnWord ns result) (block tail rest)
  | .branch test yes no :: rest =>
    let join := block tail rest
    choose (truth ns test) (block join yes) (block join no)
  | .set name e :: rest => followed (store ns name e) (block tail rest)
  | .bounded bound body :: rest =>
    followed (repeatBody bound (visit ns (leave ns true) body)) (block tail rest)
  | _ :: _ => fun _ => none
termination_by stmts => sizeOf stmts
decreasing_by all_goals simp_wf; omega

def localValue (name : String) (e : Expr) : Run (Frame ns) (Frame (ns ++ [name])) := fun xs => do
  let (w, ticks) ← eval ns xs e
  return ((xs.push w).cast (by simp), ticks + 1)

def program (stmts : List ArrayStmt) (names : List String) :
    List (String × Expr) → Body names
  | [] => block names (fun _ => none) stmts
  | (name, e) :: rest =>
    followed (localValue names name e) (program stmts (names ++ [name]) rest)

/-- Agreement with the interpreter of lowered code includes actual
    work, even for code with a loose bound. -/
def Models (source : Run α β) (model : Core.Model α β) : Prop :=
  ∀ x, source x = some (model x)

namespace Models

theorem seq {a : Run α β} {b : Run β γ} {x : Core.Model α β} {y : Core.Model β γ}
    (l : Models a x) (r : Models b y) : Models (followed a b) (x.seq y) := by
  intro s
  simp only [followed, l s, bind, Option.bind, r _, Core.Model.seq]
  rfl

theorem branch {c : Run α Bool} {a b : Run α β} {t : Core.Model α Bool} {x y : Core.Model α β}
    (h : Models c t) (l : Models a x) (r : Models b y) :
    Models (choose c a b) (t.branch x y) := by
  intro s
  simp only [choose, h s, bind, Option.bind, l s, r s, Core.Model.branch]
  split <;> rfl

theorem loop {a : Run α (α × Bool)} {x : Core.Model α (α × Bool)}
    (h : Models a x) (n : Nat) : Models (repeatBody (.fixed n) a) (Core.Model.loop n x) := by
  suffices ∀ s t, iterate a n t s =
      some ((Core.Model.visits x s n).1, t + (Core.Model.visits x s n).2) from fun s => this s 2
  induction n with
  | zero => simp [iterate, Core.Model.visits]
  | succ n ih =>
    intro s t
    rw [iterate, h s, Core.Model.visits]
    simp only [bind, Option.bind]
    split <;> simp [ih, Nat.add_assoc]

end Models
end V.WordSource
