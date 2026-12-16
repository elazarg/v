import V.LinearTransfer
import V.ArrayChecker
import V.PoolWord

namespace V.Pool

/-- A deterministic operation charges exactly its stated work. -/
private def fixed {s : Store} (next : Store) (need give work : Nat) (message : String)
    (balance : s.held + need = next.held + give + work) (scalar : Option Nat := none) : Transfer s where
  after := next
  need := need
  give := give
  work := work
  settle _ := ⟨message, 0, work, rfl, scalar⟩
  balance := balance

private def boundary (s : Store) (draw release burn : Nat) (message : String) :
    Transfer s where
  after := s
  need := release + burn
  give := draw
  work := 0
  draw := draw
  release := release
  burn := burn
  settle _ := ⟨message, 0, 0, rfl, none⟩
  balance := by omega

private def wordLiteral (value : Nat) : Except String Word :=
  match Word.ofNat? value with
  | some word => .ok word
  | none => .error s!"word literal {value} exceeds 4294967295"

private def bufferDetails (b : Buffer) : String :=
  s!"length={b.data.size} capacity={b.capacity} words={b.data.toList.map Fin.val}"

private def bufferFixed {s : Store} (next : Store) (work scratch : Nat) (message : Unit → String)
    (held : s.held = next.held) (scalar : Option Nat := none) : Transfer s where
  after := next
  need := work
  give := 0
  work := work
  scratch := scratch
  settle _ := ⟨message (), 0, work, rfl, scalar⟩
  balance := by simp [held]

private def bufferChanged {s : Store} {name : String} (owner : Store.Taken s name)
    {before : Buffer} (h : owner.asset = .buffer before) (after : Buffer) (work scratch : Nat)
    (operation : String) (scalar : Option Nat := none) : Transfer s :=
  bufferFixed (owner.rest.put name (.buffer after) owner.gone) work scratch
    (fun _ => s!"{operation} {bufferDetails after}") (by
      rw [owner.held_eq, h]
      simp [Store.held, Asset.held]) scalar

private def launch (s : Store) (name : String) (entry : Entry) (n x : Nat) :
    Except String (Transfer s) := do
  if h : s.Fresh name then
    let j : Job := ⟨entry, n, x, 0⟩
    return fixed (s.put name (.job j) h) 1 0 1
      s!"spawn {name} {entry.name}({n}, {x}) private=0 required={j.required}"
      (by simp [Store.held, Asset.held, j])
  else throw s!"handle '{name}' is already live"

private def schedule {s : Store} {name : String} (t : Store.Taken s name)
    (j : Job) (h : t.asset = .job j) : Except String (Transfer s) := do
  if hf : j.required ≤ j.fuel then
    return {
      after := t.rest
      need := 1
      give := j.fuel - j.required
      work := 1 + j.required
      frames := j.entry.frames
      settle := fun _ =>
        let out := j.dispatch j.entry.frames hf (Nat.le_refl _)
        let slack := out.left - (j.fuel - j.required)
        ⟨s!"dispatch {name} -> {out.result} returned={out.left}", slack, 1 + (j.fuel - out.left), by
          have enough := (j.entry.sound j.n j.x).1
          change j.entry.code.work j.n j.x ≤ j.required at enough
          have acc := out.accounted
          unfold slack
          omega, some out.result⟩
      balance := by
        have eq := t.held_eq
        rw [h, Asset.held] at eq
        omega
    }
  else throw s!"job '{name}' needs {j.required} private steps, granted {j.fuel}"

/-- A loan pays one call tick and temporarily transfers the exported bound.
    Recovery sees the guaranteed refund. Execution settles the difference
    between the guaranteed debit and the provider's actual work. -/
private def loan {s : Store} {name : String} (owner : Store.Taken s name)
    {b : Buffer} (hb : owner.asset = .buffer b) (fn : String) (inputs : List String)
    (words : List Word) (reserved frames : Nat) {r : Bool} (result : Borrow.Completion r)
    (after : Buffer) (work scratch spent : Nat) (covered : spent ≤ work) (paid : work ≤ reserved) : Transfer s :=
  let next := owner.rest.put name (.buffer after) owner.gone
  { after := if result.isFull then s else next
    need := 1 + reserved
    give := reserved - work
    work := 1 + work
    frames := frames
    scratch := scratch
    full := result.isFull
    result := result.word?
    settle := fun _ =>
      let args := String.intercalate ", " (name :: inputs ++ words.map (toString ·.val))
      let status := if result.isFull then "full" else "ok"
      let value := match result.word? with
        | none => ""
        | some x => s!" result={x.val}"
      let msg := s!"call {fn}({args}) -> {status}{value} reserved={reserved} spent={spent} returned={reserved-spent}"
      ⟨s!"{msg} {bufferDetails after}", work - spent, 1 + spent, by omega, none⟩
    balance := by
      have keep : s.held = next.held := by
        rw [owner.held_eq, hb]
        simp [next, Store.held, Asset.held]
      split <;> omega }

private def lend {s : Store} {name : String} (owner : Store.Taken s name)
    {b : Buffer} (hb : owner.asset = .buffer b) (f : Borrow.Function)
    (words : Vector Word f.decl.params.length) (space : Nat) : Transfer s :=
  let out := f.code.run b words space
  loan owner hb f.decl.name [] words.toList (f.entryCost b.data.size b.capacity words) (1 + f.code.depth)
    out.result out.after out.work out.scratch out.work (Nat.le_refl _) (f.entryPaid b words space)

/-- All source loans come from the residual store, where the destination
    name is provably absent. A source may be read more than once. -/
def readers (s : Store) (names : List String) : Except String (List Buffer) :=
  names.mapM fun key => do
    let t ← s.take key
    let .buffer b := t.asset | throw s!"'{key}' is not an array"
    return b

def stream (table : Borrow.Table) (s : Store) (space : Nat) (fn name : String)
    (names : List String) (args : List Nat) (preflight : Nat → Nat → Except String Unit) :
    Except String (Transfer s) := do
  let ⟨f, words⟩ ← Borrow.resolveStream table fn name names args
  let owner ← s.take name
  match h : owner.asset with
  | .buffer b =>
    let inputs ← readers owner.rest names
    let reserved := f.plan.eval b inputs words.toList
    preflight (1 + reserved) (1 + f.depth)
    let out := f.run b inputs words space
    let debit := f.debit reserved out.work out.result.isFull
    have valid := f.debit_sound b inputs words space
    return loan owner h fn names words.toList reserved (1 + f.depth)
      out.result out.after debit out.scratch out.work valid.1 valid.2
  | _ => throw s!"'{name}' is not an array"

def invoke (table : Borrow.Table) (s : Store) (space : Nat) (fn name : String)
    (args : List Nat) (preflight : Nat → Nat → Except String Unit) : Except String (Transfer s) := do
  let ⟨f, words⟩ ← Borrow.resolve table fn args
  let owner ← s.take name
  match h : owner.asset with
  | .buffer b =>
    -- The exact refund requires evaluating the body. Check its advertised
    -- reservation first, even when the actual path might return immediately.
    preflight (1 + f.entryCost b.data.size b.capacity words) (1 + f.code.depth)
    return lend owner h f words space
  | _ => throw s!"'{name}' is not an array"

/-- Resolve all word arguments before transferring owners. Charge reads
    at each admission check and once in the final receipt. -/
private def withArguments (s : Store) (args : List Expr)
    (preflight : Nat → Nat → Except String Unit)
    (run : List Nat → (Nat → Nat → Except String Unit) → Except String (Transfer s)) :
    Except String (Transfer s) := do
  let reads := (args.map Expr.readCost).sum
  -- Quoting a call needs its argument values. Gate their work first,
  -- since even a compact expression can invoke a large computation.
  preflight reads 0
  let values ← Expr.readArgs s args
  let t ← run values.val (fun need frames => preflight (reads + need) frames)
  return t.withReads values

private theorem argument_resources {s : Store} {args : List Expr}
    {preflight : Nat → Nat → Except String Unit}
    {run : List Nat → (Nat → Nat → Except String Unit) → Except String (Transfer s)}
    {t : Transfer s} (h : withArguments s args preflight run = .ok t) :
    let reads := (args.map Expr.readCost).sum
    ∃ values loan, Expr.readArgs s args = .ok values ∧
      run values.val (fun need frames => preflight (reads + need) frames) = .ok loan ∧
      t = loan.withReads values := by
  let reads := (args.map Expr.readCost).sum
  cases hp : preflight (args.map Expr.readCost).sum 0
  · simp [withArguments, hp, Bind.bind, Except.bind] at h
  cases hv : Expr.readArgs s args with
  | error => simp [withArguments, hp, hv, Bind.bind, Except.bind] at h
  | ok values =>
    let check := fun need frames => preflight (reads + need) frames
    have eq : (run values.val check >>= fun loan => pure (loan.withReads values)) = .ok t := by
      simpa [withArguments, hp, hv, check, reads, Bind.bind, Except.bind] using h
    cases hq : run values.val check with
    | error => simp [hq, Bind.bind, Except.bind] at eq
    | ok loan =>
      rw [hq] at eq
      exact ⟨values, loan, rfl, hq, (Except.ok.inj eq).symm⟩

/-- Pool commands provide no operation to copy an owner or read its hidden
    potential as liquid fuel. A move changes the name attached to one asset. -/
def quote (env : List Entry) (s : Store) (op : Op)
    (table : Borrow.Table := {}) (space : Nat := 0)
    (preflight : Nat → Nat → Except String Unit := fun _ _ => .ok ()) : Except String (Transfer s) := do
  match op with
  | .word name expr =>
    preflight (expr.cost + 1) 0
    bindTimedWord s name ((← expr.timedPool s).add 1)
  | .assign name expr =>
    preflight (expr.cost + 1) 0
    assignWord s name expr
  | .branch test _ _ =>
    preflight (conditionCost test) 0
    testCondition s test
  | .apply fn name inputs args _ _ _ =>
    withArguments s args preflight fun values check =>
      if inputs.isEmpty then invoke table s space fn name values check
      else stream table s space fn name inputs values check
  | .bindOwner dest fn source args =>
    withArguments s args preflight (bindOwner table.owners s space dest fn source)
  | .draw k => return boundary s k 0 0 s!"draw {k}"
  | .release k => return boundary s 0 k 0 s!"release {k}"
  | .burn k => return boundary s 0 0 k s!"burn {k}"
  | .queue name =>
    if h : s.Fresh name then
      return fixed (s.put name (.queue .empty) h) 1 0 1 s!"queue {name}"
        (by simp [Store.held, Asset.held, Queue.empty, Queue.potential])
    else throw s!"handle '{name}' is already live"
  | .array name =>
    if h : s.Fresh name then
      return bufferFixed (s.put name (.buffer .empty) h) 1 0
        (fun _ => s!"array {name} {bufferDetails .empty}") (by simp [Store.held, Asset.held])
    else throw s!"handle '{name}' is already live"
  | .move name dest =>
    let t ← s.take name
    if h : t.rest.Fresh dest then
      if name = dest then throw "move requires a different destination"
      return fixed (t.rest.put dest t.asset h) 1 0 1 s!"move {name} {dest}" (by
        rw [t.held_eq]
        simp [Store.held])
    else throw s!"handle '{dest}' is already live"
  | .push name expr =>
    -- As for call arguments, fund the read before evaluating any helper.
    -- The combined transfer below still charges that read just once.
    preflight expr.readCost 0
    let operand ← expr.readOperand s false
    let value := operand.val
    let t ← s.take name
    match h : t.asset with
    | .queue q =>
      return (fixed (t.rest.put name (.queue (q.push value)) t.gone) 3 0 1
        s!"push {name} {value}" (by
          rw [t.held_eq, h]
          simp only [Store.held, Store.total_put, Asset.held, Queue.push_potential]
          omega)).withReads operand
    | .buffer b =>
      let word ← wordLiteral value
      let edit := b.push word
      return (bufferChanged t h edit.after edit.work edit.scratch s!"push {name} {value}").withReads operand
    | .linear p _ => throw s!"'{name}' is a linear '{p.name}'"
    | .word _ | .job _ => throw s!"'{name}' is not a queue"
  | .pop name =>
    let t ← s.take name
    match h : t.asset with
    | .queue q =>
      match hp : q.pop with
      | none => throw s!"queue '{name}' is empty"
      | some (v, q') =>
        return fixed (t.rest.put name (.queue q') t.gone) 1 0 q.popWork
          s!"pop {name} -> {v}" (by
            rw [t.held_eq, h]
            simp only [Store.held, Store.total_put, Asset.held]
            have := Queue.pop_balance hp
            omega) (some v)
    | .buffer b =>
      if hp : 0 < b.data.size then
        let word := b.data.back hp
        return bufferChanged t h (b.pop hp) 1 0 s!"pop {name} -> {word.val}" (some word.val)
      else throw s!"array '{name}' is empty"
    | .linear p _ => throw s!"'{name}' is a linear '{p.name}'"
    | .word _ | .job _ => throw s!"'{name}' is not a queue"
  | .read name index =>
    let t ← s.take name
    match t.asset with
    | .buffer b =>
      if hi : index < b.data.size then
        return bufferFixed s 1 0 (fun _ => s!"read {name} {index} -> {b.data[index].val} {bufferDetails b}") rfl (some b.data[index].val)
      else throw s!"array '{name}' index {index} out of bounds (length {b.data.size})"
    | _ => throw s!"'{name}' is not an array"
  | .write name index value =>
    let t ← s.take name
    match h : t.asset with
    | .buffer b =>
      if hi : index < b.data.size then
        let word ← wordLiteral value
        return bufferChanged t h (b.write index word hi) 1 0 s!"write {name} {index} {value}"
      else throw s!"array '{name}' index {index} out of bounds (length {b.data.size})"
    | _ => throw s!"'{name}' is not an array"
  | .muladd name factor addend =>
    let t ← s.take name
    match h : t.asset with
    | .buffer b =>
      let m ← wordLiteral factor
      let a ← wordLiteral addend
      let edit := b.muladd m a
      return bufferChanged t h edit.after edit.work edit.scratch s!"muladd {name} {factor} {addend}"
    | _ => throw s!"'{name}' is not an array"
  | .drop name =>
    let t ← s.take name
    match h : t.asset with
    | .queue q =>
      return fixed t.rest (1 + q.size) q.potential (1 + q.size)
        s!"drop {name} returned={q.potential}" (by
          rw [t.held_eq, h, Asset.held]
          omega)
    | .word w =>
      return fixed t.rest 1 0 1 s!"drop {name} value={w.val}"
        (by rw [t.held_eq, h]; simp [Asset.held])
    | .linear p _ => throw s!"cannot drop '{name}', consume '{p.name}' with an ownership function"
    | .job _ => throw s!"'{name}' is a job, use cancel or dispatch"
    | .buffer b =>
      return bufferFixed t.rest 1 0 (fun _ => s!"drop {name} {bufferDetails b}")
        (by simp [t.held_eq, h, Asset.held])
  | .spawn name fn n x =>
    let some entry := lookup env fn | throw s!"unknown function '{fn}'"
    launch s name entry n x
  | .spawnFrom name fn n source =>
    let some entry := lookup env fn | throw s!"unknown function '{fn}'"
    let t ← s.take source
    match h : t.asset with
    | .word _ | .job _ | .buffer _ | .linear .. => throw s!"'{source}' is not a queue"
    | .queue q =>
      match hp : q.pop with
      | none => throw s!"queue '{source}' is empty"
      | some (x, q') =>
        let next := t.rest.put source (.queue q') t.gone
        if hf : next.Fresh name then
          let j : Job := ⟨entry, n, x, 0⟩
          return fixed (next.put name (.job j) hf) 2 0 (q.popWork + 1)
            s!"pop {source} -> {x}, spawn {name} {fn}({n}, {x}) private=0 required={j.required}" (by
              rw [t.held_eq, h]
              simp only [next, Store.held, Store.total_put, Asset.held, j]
              have := Queue.pop_balance hp
              omega)
        else throw s!"handle '{name}' is already live"
  | .grant name k =>
    let t ← s.take name
    match h : t.asset with
    | .job j =>
      let updated := { j with fuel := j.fuel + k }
      return fixed (t.rest.put name (.job updated) t.gone) (1 + k) 0 1
        s!"grant {name} {k} private={updated.fuel}" (by
          rw [t.held_eq, h]
          simp only [Store.held, Store.total_put, Asset.held, updated]
          omega)
    | .word _ | .queue _ | .buffer _ | .linear .. => throw s!"'{name}' is not a job"
  | .dispatch name =>
    let t ← s.take name
    match h : t.asset with
    | .job j => schedule t j h
    | .word _ | .queue _ | .buffer _ | .linear .. => throw s!"'{name}' is not a job"
  | .cancel name =>
    let t ← s.take name
    match h : t.asset with
    | .job j =>
      return fixed t.rest 1 j.fuel 1 s!"cancel {name} returned={j.fuel}" (by
        rw [t.held_eq, h, Asset.held]
        omega)
    | .word _ | .queue _ | .buffer _ | .linear .. => throw s!"'{name}' is not a job"


/-- Either exit pays the same dispatch tick and returns every unused step
    of the selected entry grant. Failure also preserves the entire store,
    including every unrelated owner, in its original order. -/
theorem invoke_resources {s : Store} {fn name : String}
    {args : List Nat} {table : Borrow.Table}
    {space : Nat} {t : Transfer s}
    {preflight : Nat → Nat → Except String Unit}
    (h : invoke table s space fn name args preflight = .ok t) :
    1 ≤ t.frames ∧ t.need = t.work + t.give ∧ (t.settle ()).spent = t.work ∧
    (t.full = true → t.after = s ∧ t.scratch = 0) ∧
    ∃ (owner : Store.Taken s name) (b : Buffer) (f : Borrow.Function)
      (words : Vector Word f.decl.params.length),
      let out := f.code.run b words space
      Borrow.resolve table fn args = .ok ⟨f, words⟩ ∧ owner.asset = .buffer b ∧
      t.need = 1 + f.entryCost b.data.size b.capacity words ∧
      t.give = f.entryCost b.data.size b.capacity words - out.work ∧
      t.work = 1 + out.work ∧ t.full = out.full ∧ t.result = out.result.word? ∧
      t.frames = 1 + f.code.depth ∧ 1 + out.peak.val ≤ t.frames ∧
      (t.full = false → t.after.live = (name, .buffer out.after) :: owner.rest.live) := by
  cases hr : Borrow.resolve table fn args with
  | error => simp [invoke, Bind.bind, Except.bind, hr] at h
  | ok args' =>
    obtain ⟨f, words⟩ := args'
    cases ht : s.take name with
    | error => simp [invoke, Bind.bind, Except.bind, hr, ht] at h
    | ok owner =>
      simp only [invoke, Bind.bind, Except.bind, hr, ht] at h
      split at h
      · rename_i b hb
        cases hp : preflight (1 + f.entryCost b.data.size b.capacity words) (1 + f.code.depth) <;>
          simp only [hp] at h
        · contradiction
        cases Except.ok.inj h
        let out := f.code.run b words space
        refine ⟨Nat.le_add_right _ _, ?_, rfl, ?_, owner, b, f, words, rfl, hb, rfl, rfl, rfl, rfl,
          rfl, rfl, Nat.add_le_add_left (Nat.le_of_lt_succ out.peak.isLt) _, ?_⟩
        · have paid := f.entryPaid b words space
          change 1 + f.entryCost b.data.size b.capacity words =
            1 + out.work + (f.entryCost b.data.size b.capacity words - out.work)
          unfold out
          omega
        · intro full
          exact ⟨ite_eq_left full, (out.unchanged full).2⟩
        · intro ok
          simp only [lend, loan] at ok ⊢
          rw [ite_eq_right (by simp [ok])]
          rfl
      · contradiction

/-- The stream reads only the residual store, refunds unused work, and
    commits a single replacement of the output owner on success. -/
theorem stream_resources {s : Store} {fn name : String}
    {names : List String} {args : List Nat}
    {table : Borrow.Table} {space : Nat} {t : Transfer s}
    {preflight : Nat → Nat → Except String Unit}
    (h : stream table s space fn name names args preflight = .ok t) :
    1 ≤ t.frames ∧ t.need = t.work + t.give ∧ (t.settle ()).spent ≤ t.work ∧
    (t.full = true → t.after = s ∧ t.scratch = 0) ∧
    ∃ (owner : Store.Taken s name) (b : Buffer) (f : Borrow.StreamFn)
      (words : Vector Word f.decl.params.length) (inputs : List Buffer),
      let out := f.run b inputs words space
      Borrow.resolveStream table fn name names args = .ok ⟨f, words⟩ ∧
      owner.asset = .buffer b ∧ readers owner.rest names = .ok inputs ∧
      t.need = 1 + f.plan.eval b inputs words.toList ∧
      t.work = 1 + f.debit (f.plan.eval b inputs words.toList) out.work out.result.isFull ∧
      (t.settle ()).spent = 1 + out.work ∧ t.full = out.result.isFull ∧ t.result = out.result.word? ∧
      t.frames = 1 + f.depth ∧ 1 + out.peak.val ≤ t.frames ∧
      t.scratch = out.scratch ∧ out.after.capacity + t.scratch ≤ b.capacity + space ∧
      (t.full = false → t.after.live = (name, .buffer out.after) :: owner.rest.live) := by
  cases hr : Borrow.resolveStream table fn name names args with
  | error => simp [stream, Bind.bind, Except.bind, hr] at h
  | ok args' =>
    obtain ⟨f, words⟩ := args'
    cases ht : s.take name with
    | error => simp [stream, Bind.bind, Except.bind, hr, ht] at h
    | ok owner =>
      simp only [stream, Bind.bind, Except.bind, hr, ht] at h
      split at h
      · rename_i b hb
        cases hi : readers owner.rest names with
        | error => simp [hi] at h
        | ok inputs =>
          cases hp : preflight (1 + f.plan.eval b inputs words.toList) (1 + f.depth) <;>
            simp only [hi, hp] at h
          · contradiction
          cases Except.ok.inj h
          let out := f.run b inputs words space
          have valid := f.debit_sound b inputs words space
          refine ⟨Nat.le_add_right _ _, ?_, Nat.add_le_add_left valid.1 _, ?_, owner, b, f, words, inputs, rfl, hb, hi,
            rfl, rfl, rfl, rfl, rfl, rfl, Nat.add_le_add_left (Nat.le_of_lt_succ out.peak.isLt) _,
            rfl, out.fits, ?_⟩
          · exact (congrArg (1 + ·) (Nat.add_sub_of_le valid.2).symm).trans (Nat.add_assoc ..).symm
          · intro full
            exact ⟨ite_eq_left full, (out.unchanged full).2⟩
          · intro ok
            simp only [loan] at ok ⊢
            rw [ite_eq_right (by simp [ok])]
            rfl
      · contradiction

/-- Resolving a computed call uses the same loan as the corresponding
    literal call. Preflight includes every argument read before entry.
    Both exits inherit the loan's refund and preservation guarantees. -/
theorem apply_resources {env : List Entry} {s : Store} {fn name : String}
    {inputs : List String} {args : List Expr} {delivery : Delivery}
    {success : List Op} {fallback : Option (List Op)} {table : Borrow.Table}
    {space : Nat} {t : Transfer s} {preflight : Nat → Nat → Except String Unit}
    (h : quote env s (.apply fn name inputs args delivery success fallback)
      table space preflight = .ok t) :
    let reads := (args.map Expr.readCost).sum
    ∃ values loan, Expr.readArgs s args = .ok values ∧
      (let check := fun need frames => preflight (reads + need) frames
       if inputs.isEmpty then invoke table s space fn name values.val check
       else stream table s space fn name inputs values.val check) = .ok loan ∧
      t = loan.withReads values :=
  argument_resources (run := fun values check =>
    if inputs.isEmpty then invoke table s space fn name values check
    else stream table s space fn name inputs values check) h

/-- The owned call observes exactly the same read surcharge as an array
    call, including when it returns an owner with outstanding credits. -/
theorem bindOwner_resources {env : List Entry} {s : Store} {fn : String}
    {dest source : OwnShape} {args : List Expr} {table : Borrow.Table}
    {space : Nat} {t : Transfer s} {preflight : Nat → Nat → Except String Unit}
    (h : quote env s (.bindOwner dest fn source args) table space preflight = .ok t) :
    let reads := (args.map Expr.readCost).sum
    ∃ values loan, Expr.readArgs s args = .ok values ∧
      bindOwner table.owners s space dest fn source values.val
        (fun need frames => preflight (reads + need) frames) = .ok loan ∧
      t = loan.withReads values :=
  argument_resources (run := bindOwner table.owners s space dest fn source) h

private theorem wordLiteral_val {x : Nat} {w : Word} (h : wordLiteral x = .ok w) : w.val = x := by
  by_cases hx : x < radix <;> simp [wordLiteral, Word.ofNat?, hx] at h
  cases h
  rfl

/-- The quoted pool operation updates the unique owner with the mathematical
    product plus addend. The charge and simultaneous footprint include any
    final carry and preserve the cells belonging to unrelated handles. -/
theorem muladd_resources {env : List Entry} {s : Store} {name : String}
    {factor addend : Nat} {t : Transfer s}
    (h : quote env s (.muladd name factor addend) = .ok t) :
    ∃ (owner : Store.Taken s name) (b : Buffer) (m a : Word),
      let e := b.muladd m a
      owner.asset = .buffer b ∧ m.val = factor ∧ a.val = addend ∧
      t.after.live = (name, .buffer e.after) :: owner.rest.live ∧
      e.after.toNat = b.toNat * factor + addend ∧
      t.need = e.work ∧ (t.settle ()).spent = e.work ∧
      t.after.cells + t.scratch = owner.rest.cells + 1 + e.after.capacity + e.scratch := by
  cases ht : s.take name with
  | error err => simp [quote, Bind.bind, Except.bind, ht] at h
  | ok owner =>
    simp only [quote, Bind.bind, Except.bind, ht] at h
    split at h
    · rename_i b hb
      cases hm : wordLiteral factor with
      | error => simp [hm] at h
      | ok m =>
        cases ha : wordLiteral addend with
        | error => simp [hm, ha] at h
        | ok a =>
          simp only [hm, ha] at h
          cases Except.ok.inj h
          refine ⟨owner, b, m, a, hb, wordLiteral_val hm, wordLiteral_val ha, rfl, ?_, rfl, rfl, ?_⟩
          · rw [← wordLiteral_val hm, ← wordLiteral_val ha]
            exact (b.muladd_spec m a).1
          · simp only [bufferChanged, bufferFixed, Store.cells, Store.total_put, Asset.cells]
            omega
    · contradiction

/-- Spawning creates exactly one pending job with a zero private balance.
    The only work is the single administrative step. -/
theorem spawn_resources {env : List Entry} {s : Store} {name fn : String}
    {n x : Nat} {t : Transfer s} (h : quote env s (.spawn name fn n x) = .ok t) :
    t.after.slots = s.slots + 1 ∧ t.after.held = s.held ∧
    t.frames = 0 ∧ t.need = 1 ∧ (t.settle ()).spent = 1 ∧
    ∃ e, lookup env fn = some e ∧
      t.after.live = (name, .job ⟨e, n, x, 0⟩) :: s.live := by
  cases he : lookup env fn with
  | none => simp [quote, he] at h
  | some e =>
    by_cases hf : s.Fresh name
    · simp [quote, he, launch, hf] at h
      cases Except.ok.inj h
      simp [fixed, Store.slots, Store.held, Asset.slots, Asset.held, Nat.add_comm]
      rfl
    · simp [quote, he, launch, hf] at h

/-- Queue-backed spawn consumes the FIFO head, returns one cell and uses
    one slot. The new job starts with the head value and no private fuel. -/
theorem spawnFrom_resources {env : List Entry} {s : Store} {name fn source : String}
    {n : Nat} {t : Transfer s} (h : quote env s (.spawnFrom name fn n source) = .ok t) :
    t.after.slots = s.slots + 1 ∧ t.after.cells + 1 = s.cells ∧
    t.frames = 0 ∧ t.need = 2 ∧
    ∃ (owner : Store.Taken s source) (q q' : Queue) (x : Nat) (e : Entry),
      owner.asset = .queue q ∧ q.items = x :: q'.items ∧ lookup env fn = some e ∧
      t.after.live = (name, .job ⟨e, n, x, 0⟩) :: (source, .queue q') :: owner.rest.live ∧
      (t.settle ()).spent = q.popWork + 1 := by
  cases he : lookup env fn with
  | none => simp [quote, he] at h
  | some e =>
    cases ht : s.take source with
    | error err => simp [quote, he, Bind.bind, Except.bind, ht] at h
    | ok owner =>
      simp only [quote, he, Bind.bind, Except.bind, ht] at h
      split at h <;> try contradiction
      rename_i q hq
      split at h
      · contradiction
      · rename_i x q' hp
        split at h
        · cases Except.ok.inj h
          refine ⟨?_, ?_, rfl, rfl, owner, q, q', x, e, hq, Queue.pop_items hp, rfl, rfl, rfl⟩
          · simp only [fixed, Store.slots, Store.total_put, owner.total_eq, hq, Asset.slots]
            omega
          · simp only [fixed, Store.cells, Store.total_put, owner.total_eq, hq, Asset.cells]
            have := Queue.pop_size hp
            omega
        · contradiction

/-- The dispatch transition spends the actual work of the selected body plus
    one administrative step, and relinquishes exactly one slot. -/
theorem dispatch_resources {env : List Entry} {s : Store} {name : String}
    {t : Transfer s} (h : quote env s (.dispatch name) = .ok t) :
    ∃ (owner : Store.Taken s name) (j : Job), owner.asset = .job j ∧
      j.required ≤ j.fuel ∧ s.slots = 1 + t.after.slots ∧
      (t.settle ()).spent = 1 + j.entry.code.work j.n j.x := by
  cases ht : s.take name with
  | error err => simp [quote, Bind.bind, Except.bind, ht] at h
  | ok owner =>
    simp only [quote, Bind.bind, Except.bind, ht] at h
    split at h <;> try contradiction
    rename_i j hj
    unfold schedule at h
    split at h
    · rename_i hf
      cases Except.ok.inj h
      refine ⟨owner, j, hj, hf, ?_, ?_⟩
      · change s.slots = 1 + owner.rest.slots
        rw [Store.slots, owner.total_eq, hj]
        rfl
      · let out := j.dispatch j.entry.frames hf (Nat.le_refl _)
        change 1 + (j.fuel - out.left) = _
        have := out.accounted
        omega
    · contradiction

end V.Pool
