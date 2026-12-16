import V2.Buffer
import V2.Admission

/-!
# Fixed-length scans

The scan lends exactly one word to its body. The private cursor is a zipper
over the initialized part of a buffer. Its two lists denote disjoint ranges
of that buffer, measured in V cells independently of the host interpreter's
list representation. A hole remembers where to put the edited word.

A scan consists of ordinary core instructions. The only operations inside a
codec body are assignments to the focused word and one scalar register.
-/

namespace V2.Codec

abbrev Word := BitVec 32

structure Registers where
  item : Word
  reg : Word
  deriving Repr, DecidableEq

inductive Slot where
  | item
  | reg

inductive Expr where
  | read (slot : Slot)
  | add (a b : Expr)
  | sub (a b : Expr)

def Expr.eval (r : Registers) : Expr → Word
  | .read .item => r.item
  | .read .reg => r.reg
  | .add a b => a.eval r + b.eval r
  | .sub a b => a.eval r - b.eval r

def Expr.cost : Expr → Nat
  | .read _ => 1
  | .add a b | .sub a b => a.cost + b.cost + 1

def Registers.write (r : Registers) (dst : Slot) (value : Word) : Registers :=
  match dst with
  | .item => {r with item := value}
  | .reg => {r with reg := value}

structure Cursor where
  doneRev : List Word
  todo : List Word
  reg : Word
  cap : Nat
  fits : doneRev.length + todo.length ≤ cap

structure Hole where
  doneRev : List Word
  rest : List Word
  cap : Nat
  fits : doneRev.length + (rest.length + 1) ≤ cap

def beginScan (input : Buffer × Word) : Cursor :=
  ⟨[], input.1.data, input.2, input.1.cap, by simpa using input.1.fits⟩

def focus : Cursor → Sum (Registers × Hole) Cursor
  | ⟨out, x :: xs, r, cap, h⟩ => .inl (⟨x, r⟩, ⟨out, xs, cap, h⟩)
  | c => .inr c

def commit (input : Registers × Hole) : Cursor :=
  let (r, hole) := input
  ⟨r.item :: hole.doneRev, hole.rest, r.reg, hole.cap,
    by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hole.fits⟩

def finish (c : Cursor) : Buffer :=
  ⟨c.doneRev.reverse ++ c.todo, c.cap, by simpa using c.fits⟩

inductive Op : Type → Type → Type where
  | beginScan : Op (Buffer × Word) Cursor
  | focus : Op Cursor (Sum (Registers × Hole) Cursor)
  | assign (dst : Slot) (e : Expr) : Op Registers Registers
  | commit : Op (Registers × Hole) Cursor
  | finish : Op Cursor Buffer
  | literal (x : Word) : Op Buffer (Buffer × Word)

/-- One setup, one advance per visit, one write per assignment. -/
def price : Price Op
  | _, _, .beginScan => .tick 1
  | _, _, .focus => .tick 1
  | _, _, .assign _ e => .tick (e.cost + 1)
  | _, _, .commit => .zero
  | _, _, .finish => .zero
  | _, _, .literal _ => .tick 1

def sem : Sem Op
  | _, _, .beginScan, input, _ => (beginScan input, .tick 1)
  | _, _, .focus, c, _ => (focus c, .tick 1)
  | _, _, .assign dst e, r, _ => (r.write dst (e.eval r), .tick (e.cost + 1))
  | _, _, .commit, input, _ => (commit input, .zero)
  | _, _, .finish, c, _ => (finish c, .zero)
  | _, _, .literal x, b, _ => ((b, x), .tick 1)

abbrev Edit := Prog Op Registers Registers

def visit (body : Edit) : Prog Op Cursor Cursor :=
  .seq (.prim .focus) (.branch (.seq (.first body) (.prim .commit)) .skip)

def scan (n : Nat) (body : Edit) : Prog Op (Buffer × Word) Buffer :=
  .seq (.prim .beginScan) (.seq (.loop n (visit body)) (.prim .finish))

def encodeEdit : Edit :=
  .seq (.prim (.assign .item (.sub (.read .item) (.read .reg))))
       (.prim (.assign .reg (.add (.read .reg) (.read .item))))

def decodeEdit : Edit :=
  .seq (.prim (.assign .item (.add (.read .reg) (.read .item))))
       (.prim (.assign .reg (.read .item)))

def encodeProg (n : Nat) := scan n encodeEdit
def decodeProg (n : Nat) := scan n decodeEdit

def encode (b : Buffer) (previous : Word) : Buffer :=
  (Prog.run sem (encodeProg b.data.length) (b, previous) 0).1

def decode (b : Buffer) (previous : Word) : Buffer :=
  (Prog.run sem (decodeProg b.data.length) (b, previous) 0).1

theorem valid : Prog.Valid sem := by
  intro α β op a s
  cases op <;> simp [sem]

theorem priced : Prog.Priced sem price := by
  intro α β op a s
  cases op <;> exact .refl _

theorem quote_scan (n rate : Nat) (body : Edit) (h : body.quote price = Usage.tick rate) :
    (scan n body).quote price = Usage.tick ((1 + rate) * n + 1) := by
  have choose : (Usage.tick rate).join .zero = Usage.tick rate := by
    simp [Usage.join, Usage.tick, Usage.zero, Demand.join, Demand.ofGate, Demand.zero]
  have step : (visit body).quote price = Usage.tick (1 + rate) := by
    simp only [visit, Prog.quote, price, h, Usage.seq_zero (Usage.valid_tick _), choose, Usage.tick_seq]
  have endPrice : price .finish = Usage.tick 0 := rfl
  simp only [scan, Prog.quote, step, Usage.times_tick, endPrice]
  change (Usage.tick 1).seq ((Usage.tick _).seq (.tick 0)) = _
  rw [Usage.tick_seq, Nat.add_zero, Usage.tick_seq, Nat.add_comm]

theorem quote_encode (n : Nat) : (encodeProg n).quote price = Usage.tick (9*n + 1) :=
  quote_scan n 8 encodeEdit rfl

theorem quote_decode (n : Nat) : (decodeProg n).quote price = Usage.tick (7*n + 1) :=
  quote_scan n 6 decodeEdit rfl

/-- The estimate is tight even on an empty input. -/
theorem reject_too_cheap (n : Nat) :
    Prog.check price (encodeProg n) (Usage.tick (9*n)) = false := by
  simp only [Prog.check, quote_encode, decide_eq_false_iff_not, Usage.Le, Demand.Le,
    Usage.tick, Demand.ofGate]
  omega

/-- Functional reference for a left-to-right scan, without any cursor state. -/
def transform (edit : Registers → Registers) (reg : Word) : List Word → List Word
  | [] => []
  | x :: xs =>
    let next := edit ⟨x, reg⟩
    next.item :: transform edit next.reg xs

theorem transform_length (edit : Registers → Registers) (reg : Word) (xs : List Word) :
    (transform edit reg xs).length = xs.length := by
  induction xs generalizing reg with
  | nil => rfl
  | cons x xs ih => simp only [transform, List.length_cons, ih]

def Edit.Agrees (body : Edit) (f : Registers → Registers) (rate : Nat) : Prop :=
  ∀ r s, body.run sem r s = (f r, Usage.tick rate)

private theorem visit_cons (body : Edit) (f : Registers → Registers) (rate : Nat)
    (h : body.Agrees f rate) (out xs : List Word) (x r : Word) (cap s : Nat)
    (fit : out.length + (x :: xs).length ≤ cap) :
    let next := f ⟨x,r⟩
    (visit body).run sem ⟨out, x :: xs, r, cap, fit⟩ s =
      (⟨next.item :: out, xs, next.reg, cap,
        by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using fit⟩,
        Usage.tick (1 + rate)) := by
  unfold Edit.Agrees at h
  simp only [visit, Prog.run, sem, focus, Sum.elim_inl, Prog.thenRun, h, commit,
    Usage.seq_zero (Usage.valid_tick _), Usage.tick_seq]

private theorem visits (body : Edit) (f : Registers → Registers) (rate : Nat)
    (h : body.Agrees f rate) (out xs : List Word) (reg : Word) (cap s : Nat)
    (fit : out.length + xs.length ≤ cap) :
    ∃ c, Prog.iter ((visit body).run sem) xs.length ⟨out, xs, reg, cap, fit⟩ s =
        (c, Usage.tick ((1 + rate) * xs.length)) ∧
      (finish c).data = out.reverse ++ transform f reg xs ∧ (finish c).cap = cap := by
  induction xs generalizing out reg s with
  | nil =>
    refine ⟨⟨out, [], reg, cap, fit⟩, ?_, rfl, rfl⟩
    simp [Prog.iter]
  | cons x xs ih =>
    let next := f ⟨x, reg⟩
    have rest : (next.item :: out).length + xs.length ≤ cap := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using fit
    obtain ⟨c, run, data, size⟩ := ih (next.item :: out) next.reg
      ((Usage.tick (1 + rate)).cells.remaining s) rest
    refine ⟨c, ?_, ?_, size⟩
    · dsimp only [next] at run
      simp only [List.length_cons, Prog.iter, Prog.thenRun, visit_cons body f rate h,
        run, Usage.tick_seq, Nat.mul_succ]
      rw [Nat.add_comm (1 + rate)]
    · simpa [transform, next] using data

theorem scan_exact (body : Edit) (f : Registers → Registers) (rate : Nat)
    (h : body.Agrees f rate) (b : Buffer) (prev : Word) (s : Nat) :
    let result := (scan b.data.length body).run sem (b, prev) s
    result.1.data = transform f prev b.data ∧ result.1.cap = b.cap ∧
      result.2 = Usage.tick ((1 + rate) * b.data.length + 1) := by
  obtain ⟨c, run, data, size⟩ := visits body f rate h [] b.data prev b.cap
    ((Usage.tick 1).cells.remaining s) (by simpa using b.fits)
  simp only [scan, Prog.run, Prog.thenRun, sem, beginScan, run, Usage.seq_zero (Usage.valid_tick _), Usage.tick_seq]
  exact ⟨data, size, by rw [Nat.add_comm]⟩

def difference (r : Registers) : Registers := ⟨r.item - r.reg, r.item⟩

def accumulate (r : Registers) : Registers := ⟨r.reg + r.item, r.reg + r.item⟩

theorem encode_agrees : encodeEdit.Agrees difference 8 := by
  intro r s
  change (Registers.mk (r.item - r.reg) (r.reg + (r.item - r.reg)), Usage.tick 8) = _
  rw [BitVec.add_comm, BitVec.sub_add_cancel]
  rfl

theorem decode_agrees : decodeEdit.Agrees accumulate 6 := fun _ _ => rfl

theorem encode_exact (b : Buffer) (prev : Word) (s : Nat) :
    let result := (encodeProg b.data.length).run sem (b, prev) s
    result.1.data = transform difference prev b.data ∧ result.1.cap = b.cap ∧
      result.2 = Usage.tick (9 * b.data.length + 1) :=
  scan_exact _ _ _ encode_agrees b prev s

theorem decode_exact (b : Buffer) (prev : Word) (s : Nat) :
    let result := (decodeProg b.data.length).run sem (b, prev) s
    result.1.data = transform accumulate prev b.data ∧ result.1.cap = b.cap ∧
      result.2 = Usage.tick (7 * b.data.length + 1) :=
  scan_exact _ _ _ decode_agrees b prev s

/-- Dispatch requires one more step and one available frame. No additional
cells are required, regardless of spare capacity. -/
theorem admit_encode (b : Buffer) (prev : Word) (budget : Budget) :
    (∃ out, (Prog.call (encodeProg b.data.length)).admit sem (b, prev) budget = some out) ↔
    9 * b.data.length + 2 ≤ budget.steps ∧ 1 ≤ budget.frames := by
  simp only [Prog.admit_iff valid, exists_eq_left']
  simp only [Prog.run, (encode_exact b prev budget.cells).2.2, Usage.Fits, Usage.invoke,
    Usage.tick, Demand.ofGate, Demand.zero, Demand.seq]
  omega

theorem encode_data (b : Buffer) (prev : Word) :
    (encode b prev).data = transform difference prev b.data :=
  (encode_exact b prev 0).1

theorem decode_data (b : Buffer) (prev : Word) :
    (decode b prev).data = transform accumulate prev b.data :=
  (decode_exact b prev 0).1

theorem encode_cap (b : Buffer) (prev : Word) : (encode b prev).cap = b.cap :=
  (encode_exact b prev 0).2.1

theorem decode_cap (b : Buffer) (prev : Word) : (decode b prev).cap = b.cap :=
  (decode_exact b prev 0).2.1

theorem encode_length (b : Buffer) (prev : Word) : (encode b prev).data.length = b.data.length := by
  rw [encode_data, transform_length]

theorem decode_length (b : Buffer) (prev : Word) : (decode b prev).data.length = b.data.length := by
  rw [decode_data, transform_length]

private theorem recover (prev : Word) (xs : List Word) :
    transform accumulate prev (transform difference prev xs) = xs := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih =>
    simp only [transform, difference, accumulate]
    rw [BitVec.add_comm, BitVec.sub_add_cancel, ih]

private theorem recover_deltas (prev : Word) (xs : List Word) :
    transform difference prev (transform accumulate prev xs) = xs := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih =>
    simp only [transform, difference, accumulate]
    rw [ih, BitVec.add_comm, BitVec.add_sub_cancel]

private theorem buffer_eq {a b : Buffer} (data : a.data = b.data) (cap : a.cap = b.cap) :
    a = b := by
  cases a; cases b; simp_all

/-- The round trip preserves initialized words and capacity, including spare
slots. Arithmetic wraps at 32 bits in both directions. -/
theorem decode_encode (b : Buffer) (prev : Word) : decode (encode b prev) prev = b := by
  apply buffer_eq
  · rw [decode_data, encode_data, recover]
  · rw [decode_cap, encode_cap]

theorem encode_decode (b : Buffer) (prev : Word) : encode (decode b prev) prev = b := by
  apply buffer_eq
  · rw [encode_data, decode_data, recover_deltas]
  · rw [encode_cap, decode_cap]

/-- A caller reads the zero argument and pays one dispatch at each call. -/
def twice (f : Prog Op (Buffer × Word) Buffer) : Prog Op Buffer Buffer :=
  let once := Prog.seq (.prim (.literal 0)) (.call f)
  .seq once once

def encodeTwiceProg (n : Nat) := twice (encodeProg n)
def decodeTwiceProg (n : Nat) := twice (decodeProg n)

/-- Price before charging the wrapper's own dispatch and frame. -/
private theorem quote_twice (p : Prog Op (Buffer × Word) Buffer) (m : Nat)
    (h : p.quote price = Usage.tick m) :
    (twice p).quote price = ⟨.ofGate (2*m + 4) 0, .zero, ⟨1, 0⟩⟩ := by
  simp only [twice, Prog.quote, price, h, Usage.invoke, Usage.tick, Usage.seq,
    Demand.ofGate, Demand.zero, Demand.seq, Usage.mk.injEq, Demand.mk.injEq]
  omega

theorem quote_encodeTwice (n : Nat) : (encodeTwiceProg n).quote price =
    ⟨.ofGate (18*n + 6) 0, .zero, ⟨1, 0⟩⟩ := by
  rw [encodeTwiceProg, quote_twice _ _ (quote_encode n), show 2*(9*n+1)+4 = 18*n+6 by omega]

theorem quote_decodeTwice (n : Nat) : (decodeTwiceProg n).quote price =
    ⟨.ofGate (14*n + 6) 0, .zero, ⟨1, 0⟩⟩ := by
  rw [decodeTwiceProg, quote_twice _ _ (quote_decode n), show 2*(7*n+1)+4 = 14*n+6 by omega]

theorem encodeTwice_data (b : Buffer) (s : Nat) :
    ((encodeTwiceProg b.data.length).run sem b s).1 = encode (encode b 0) 0 := by
  have once (b : Buffer) (s : Nat) :
      ((encodeProg b.data.length).run sem (b, 0) s).1 = encode b 0 :=
    buffer_eq ((encode_exact b 0 s).1.trans (encode_data b 0).symm)
      ((encode_exact b 0 s).2.1.trans (encode_cap b 0).symm)
  simp only [encodeTwiceProg, twice, Prog.run, sem, Prog.thenRun, once]
  simpa only [encode_length] using once (encode b 0) _

theorem decodeTwice_data (b : Buffer) (s : Nat) :
    ((decodeTwiceProg b.data.length).run sem b s).1 = decode (decode b 0) 0 := by
  have once (b : Buffer) (s : Nat) :
      ((decodeProg b.data.length).run sem (b, 0) s).1 = decode b 0 :=
    buffer_eq ((decode_exact b 0 s).1.trans (decode_data b 0).symm)
      ((decode_exact b 0 s).2.1.trans (decode_cap b 0).symm)
  simp only [decodeTwiceProg, twice, Prog.run, sem, Prog.thenRun, once]
  simpa only [decode_length] using once (decode b 0) _

theorem roundtrip_twice (b : Buffer) (s : Nat) :
    let out := ((encodeTwiceProg b.data.length).run sem b s).1
    ((decodeTwiceProg out.data.length).run sem out s).1 = b := by
  simp only [decodeTwice_data, encodeTwice_data, decode_encode]

end V2.Codec
