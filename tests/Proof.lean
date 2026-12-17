import V.Proof

open V V.Named V.Store

def assign := vproc "assign" from
  "proc assign(saved dst, word value) returns (saved dst) { set dst = value; }"

/--
info: ∀ (dst : Saved) (value : BitVec 32) (free : Nat) (post : assign.api.Output → Prop),
  assign.casesOf (dst, value, ()) free post = post ({ value := value }, ())
-/
#guard_msgs (whitespace := lax) in
#v_cases assign

-- The same equation can still be submitted manually.
example : ∀ (dst : Saved) (value : Word) (free : Nat) (post : assign.api.Output → Prop),
    assign.casesOf (dst, value, ()) free post = post (Saved.mk value, ()) := by
  kernel_rfl

/-- error: expected a V procedure export -/
#guard_msgs in
#v_cases assign.provider

-- Keep the comparison unsigned, use the outer branch's hypothesis,
-- and leave the addition in the same 32-bit word type.
def bump := vproc "bump" from
  "proc bump(saved dst, word x, word y) returns (saved dst) {
     if x < y { if x < y { set dst = x + 1; } }
   }"

/--
info: ∀ (dst : Saved) (x y : BitVec 32) (free : Nat) (post : bump.api.Output → Prop),
  bump.casesOf (dst, x, y, ()) free post = if x < y then post ({ value := x + 1#32 }, ()) else post (dst, ())
-/
#guard_msgs (whitespace := lax) in
#v_cases bump

example : True := by
  fail_if_success v_cases
  trivial

private def library := "export setWord;
  proc setWord(saved dst, word value) returns (saved dst) { set dst = value; }
  proc hidden(saved dst) returns (saved dst) {}"

private def client := "use \"a\"; export copy;
  proc copy(saved dst, word value) returns (saved dst) { call setWord(dst, value); }"

private def graph : Named.Source := ⟨"b", [("a", library), ("b", client)]⟩
def copyWord := vproc "copy" from graph
def setWord := vproc "setWord" from library

/--
info: ∀ (env : Static.Providers) (dst : Saved) (value : BitVec 32) (free : Nat) (post : copyWord.api.Output → Prop),
  copyWord.body.casesOf env (dst, value, ()) free post =
    setWord.call env (dst, value, ()) fun setWord => post (setWord.fst.fst, ())
-/
#guard_msgs (whitespace := lax) in
#v_cases copyWord using [setWord]

/-- error: missing V export for call to 'setWord' -/
#guard_msgs in
#v_cases copyWord using [assign]

/-- error: duplicate V export for call to 'setWord' -/
#guard_msgs in
#v_cases copyWord using [setWord, setWord]

-- Matching the name, fields and price is insufficient. The original
-- fallback in the generated equation must match the actual dependency.
def differentWord := vproc "setWord" from
  "proc setWord(saved dst, word value) returns (saved dst) { set dst = 0; }"

def written : Saved × Word × Unit → Nat → Saved × Unit → Prop :=
  fun (_, w, _) _ (dst, _) => dst.value = w

set_option maxRecDepth 4096 in
example {env : Static.Providers} (ok : setWord.assumes env written) :
    (copyWord.body.linked env).realizes written := by
  refine copyWord.certifyLinked ?_
  rintro ⟨dst,w,⟨⟩⟩ s
  fail_if_success v_cases using [differentWord]
  v_cases using [setWord]
  refine setWord.useLaw (law := written) ok ?_
  rintro ⟨_, _⟩ _ _ h
  exact h

example : (Source.single library).procedure "setWord" = embedded library "setWord" := rfl
example : (graph.procedure "hidden").isNone := by decide +kernel
example : (graph.procedure "setWord").isNone := by decide +kernel

private def invalid (files : List (String × String)) : Bool :=
  (Named.Source.project ⟨"b", files⟩).isNone

example : invalid [("b", client)] := by decide +kernel
example : invalid [("a", library), ("a", library), ("b", client)] := by decide +kernel
example : invalid [("a", "use \"b\";"), ("b", client)] := by decide +kernel
example : invalid [("a", library), ("b", "pool {}")] := by decide +kernel
example : invalid [("a", library), ("b", "use \"a\"; proc bad(saved x) returns (saved x)
  { call hidden(x); }")] := by decide +kernel
example : invalid [("a", library), ("b", "use \"a\"; proc bad(array x) returns (array x)
  { call setWord(x, 1); }")] := by decide +kernel

namespace Forward
open V.Static

-- A progress law depends on the actual entry balance.
def base := "proc tryIt(array x) returns ((pending | array) x) { issue x 1; }"
def grab := vproc "tryIt" from base
def source : Named.Source := ⟨"b", [("a", base),
  ("b", "use \"a\"; proc forward(array x) returns ((pending | array) x) { call tryIt(x); }")]⟩
def forward := vproc "forward" from source

theorem cases : ∀ (env : Providers) (a : Buffer) (s : Nat) (post : forward.api.Output → Prop),
    forward.body.check Eq env (a,()) s post =
    grab.callAt env (a,()) s (fun r =>
      r.1.1.elim (fun p => post (.inl p, ())) (fun b => post (.inr b, ()))) := by
  kernel_rfl

def progress : grab.api.Law := fun (b,_) free (r,_) =>
  b.required 1 ≤ free → ∃ p, r = .inl p

theorem linked {env : Providers} (ok : grab.assumes env progress) :
    (forward.body.linked env).realizes progress := by
  refine forward.certifyAt ?_
  rintro ⟨a,⟨⟩⟩ s
  refine (cases env a s (progress (a,()) s)).mpr ?_
  apply grab.useLawAt ok
  rintro ⟨(_ | _),⟨⟩⟩ _ h <;> exact h

end Forward

def main : IO Unit := IO.println "V proof commands passed"
