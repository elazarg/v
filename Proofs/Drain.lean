import V.Proof

/-! A drain yields words from the end of its sequence. Cancelling
recovers exactly the remaining prefix. -/
namespace V.Library.Drain
open Named Static Store

def source := include_str "../examples/lib/drain.vlib"
abbrev handle := Kind.sealed "Drain" .buffer
abbrev Handle := Buffer

def start : Export source "start" [("data", .buffer)] [("data", handle)] :=
  vproc "start" from source
def takeLast : Export source "takeLast" [("job", handle)]
    [("job", .sum (.pair .saved handle) .buffer)] :=
  vproc "takeLast" from source
def stop : Export source "stop" [("job", handle)] [("job", .buffer)] :=
  vproc "stop" from source

def Started (read : Handle → List Word) (b : Buffer) (h : Handle) : Prop :=
  read h = b.data

def Taken (read : Handle → List Word) (h : Handle) : Sum (Saved × Handle) Buffer → Prop
  | .inl (x, rest) => read h = read rest ++ [x.value]
  | .inr b => read h = [] ∧ b.data = read h

def Stopped (read : Handle → List Word) (h : Handle) (b : Buffer) : Prop :=
  b.data = read h

def startLaw (read : Handle → List Word) : start.api.Law :=
  fun (b, _) _ (h, _) => Started read b h

def takeLaw (read : Handle → List Word) : takeLast.api.Law :=
  fun (h, _) _ (out, _) => Taken read h out

def stopLaw (read : Handle → List Word) : stop.api.Law :=
  fun (h, _) _ (b, _) => Stopped read h b

theorem started : start.api.certifies (startLaw Buffer.data) start.provider := by
  apply start.certify
  rintro ⟨(b : Buffer), _⟩ s
  v_cases
  rfl

theorem taken : takeLast.api.certifies (takeLaw Buffer.data) takeLast.provider := by
  apply takeLast.certify
  rintro ⟨(b : Buffer), _⟩ s
  v_cases
  unfold peekLast
  cases h : b.data.getLast? with
  | none => exact ⟨List.getLast?_eq_none_iff.mp h, rfl⟩
  | some x =>
    change b.data = b.data.dropLast ++ [x]
    obtain ⟨xs, e⟩ := List.getLast?_eq_some_iff.mp h
    simp [e]

theorem stopped : stop.api.certifies (stopLaw Buffer.data) stop.provider := by
  apply stop.certify
  rintro ⟨(b : Buffer), _⟩ s
  v_cases
  rfl

end V.Library.Drain
