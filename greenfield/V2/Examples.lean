import V2.Scan
import V2.Retry

/-!
# Source evidence for the example guarantees

Bundle the exact source at build time. A successful check returns a
certificate about elaboration of those bytes, including the admission
threshold and the observed arrays. No equality with a hand-built model
is assumed.
-/
namespace V2.Examples
open Store

def direct := include_str "../examples/sample-log-direct.v2"
def buffered := include_str "../examples/sample-log-buffered.v2"
def ingest := include_str "../examples/ingest-structural.v2"

def Witness (src : String) (cells frames draw : Nat) (out : List (List Word)) : Prop :=
  ∃ p, Source.compile src = .ok p ∧ (drops p cells).map Buffer.data = out ∧
    ∀ n, p.admit sem () ⟨n,cells,frames⟩ = some (p.run sem () cells) ↔ draw ≤ n

structure Report (src : String) (cells frames : Nat) where
  draw : Nat
  out : List (List Word)
  proof : Witness src cells frames draw out

def report (src : String) (cells frames : Nat) : Except String (Report src cells frames) := do
  match parsed : Source.check src with
  | .error msg => throw msg
  | .ok p =>
    let r ← Evaluate.run p.code () cells none Evaluate.allowance
    if valid : r.out.2.cells.peak ≤ cells ∧ r.out.2.frames.peak ≤ frames then
      return ⟨r.out.2.steps.peak,(r.log.filterMap Event.buffer?).map Buffer.data, by
        refine ⟨p.code, by rw [Source.compile,parsed]; rfl, ?_, ?_⟩
        · rw [drops,events_eq,r.exactLog]
        · intro n
          simp only [Prog.admit_iff Store.valid, r.exactRun, Usage.Fits, valid.1, valid.2,
            eq_self, true_and, and_true]⟩
    else throw "example exceeds its cell or frame limit"

def logDrops (k : Nat) : List (List Word) :=
  [41 :: List.replicate k 52, if k = 4 then [] else [9]]

def Covered (src : String) (cells : Nat) : Prop :=
  ∃ k ∈ SampleLog.copies cells, ∃ draw ≤ SampleLog.allowance cells,
    Witness src cells 2 draw (logDrops k)

private def cover (src : String) (cells : Nat) : Except String (PLift (Covered src cells)) := do
  let r ← report src cells 2
  if h : ∃ k ∈ SampleLog.copies cells, r.out = logDrops k then
    if enough : r.draw ≤ SampleLog.allowance cells then
      return ⟨by
        obtain ⟨k,hk,out⟩ := h
        exact ⟨k,hk,r.draw,enough,out ▸ r.proof⟩⟩
    throw "sample log exceeds the common allowance"
  throw "sample log violates the common delivery promise"

def log (cells : Nat) :
    Except String (PLift (Covered direct cells ∧ Covered buffered cells)) := do
  let a ← cover direct cells
  let b ← cover buffered cells
  return ⟨a.down,b.down⟩

def ingestDrops (delivered : Bool) : List (List Word) :=
  if delivered then [[99],[],[11,23,31]] else [[99],[42],[11,23]]

def reading (cells : Nat) :
    Except String {r : Nat × Bool // Witness ingest cells 3 r.1 (ingestDrops r.2)} := do
  let r ← report ingest cells 3
  if h : r.out = ingestDrops true then return ⟨(r.draw,true),h ▸ r.proof⟩
  if h : r.out = ingestDrops false then return ⟨(r.draw,false),h ▸ r.proof⟩
  throw "unexpected ingest output"

end V2.Examples
