import V.LinearComposition
import V.LinearDistribute

namespace V.Linear.Report
open Code

variable {k : Nat}

private abbrev owners := Port.pair .array .array
private abbrev Step (k : Nat) := Body k owners owners
private abbrev Attempt (k : Nat) := Body k .array arrayLoanResult

private def routeFirst (k : Nat) :=
  (distributeFirst (k := k) arrayLoanResult .array).toOption.get (by rfl)

private def routeSecond (k : Nat) :=
  (distributeSecond (k := k) arrayLoanResult .array).toOption.get (by rfl)

private theorem routeFirst_responsive : (routeFirst k).Responsive := by
  intro xs x s
  exact ⟨_, fun _ _ => rfl⟩

private theorem routeSecond_responsive : (routeSecond k).Responsive := by
  intro xs x s
  exact ⟨_, fun _ _ => rfl⟩

private def arms (ok full : Step k) :=
  branch ok (branch full absurd)

private def onFirst (f : Attempt k) (ok full : Step k) : Step k :=
  ((first (c := .array) (f.seq skip)).charge 0).seq
    ((((routeFirst k).seq (arms ok full)).charge 0).seq skip)

private def onSecond (f : Attempt k) (ok full : Step k) : Step k :=
  ((second (c := .array) (f.seq skip)).charge 0).seq
    ((((routeSecond k).seq (arms ok full)).charge 0).seq skip)

private theorem arms_portable {ok ok' full full' : Step k}
    (h : Portable ok ok') (r : Portable full full') :
    Portable (arms ok full) (arms ok' full') :=
  h.branch (r.branch (Portable.refl Responsive.absurd))

private theorem onFirst_portable {f g : Attempt k} {ok ok' full full' : Step k}
    (call : Portable f g) (h : Portable ok ok') (r : Portable full full') :
    Portable (onFirst f ok full) (onFirst g ok' full') :=
  let done := Portable.refl (Responsive.skip (k := k) (A := owners.El))
  let body := (call.seq (Portable.refl Responsive.skip)).first (c := .array)
  let cases := (Portable.refl routeFirst_responsive).seq (arms_portable h r)
  (body.charge 0).seq ((cases.charge 0).seq done)

private theorem onSecond_portable {f g : Attempt k} {ok ok' full full' : Step k}
    (call : Portable f g) (h : Portable ok ok') (r : Portable full full') :
    Portable (onSecond f ok full) (onSecond g ok' full') :=
  let done := Portable.refl (Responsive.skip (k := k) (A := owners.El))
  let body := (call.seq (Portable.refl Responsive.skip)).second (c := .array)
  let cases := (Portable.refl routeSecond_responsive).seq (arms_portable h r)
  (body.charge 0).seq ((cases.charge 0).seq done)

/-- The typed combinators for recordReport, including the caller's dispatch.
    Each supplied provider includes its own dispatch. -/
def recordReport {spec : Interface 1} (p : Body 1 .array arrayLoanResult)
    (accepts : spec.Accepts .array arrayLoanResult p.flow)
    (sample received dropped : Vector (Operand k) 1) :
    Body k (.pair .array .array) (.pair .array .array) :=
  let attempt := spec.link p accepts
  let markDrop := onSecond (attempt dropped) skip skip
  let readSample := onFirst (attempt sample) skip markDrop
  (onSecond (attempt received) readSample skip).charge 1

/-- The same interface suffices at all three sites, even if providers
    select different branches on the same inputs. -/
theorem recordReport_portable {spec : Interface 1} {p q : Body 1 .array arrayLoanResult}
    (hp : p.Responsive) (hq : q.Responsive)
    (accp : spec.Accepts .array arrayLoanResult p.flow)
    (accq : spec.Accepts .array arrayLoanResult q.flow)
    (sample received dropped : Vector (Operand k) 1) :
    Portable (recordReport p accp sample received dropped)
      (recordReport q accq sample received dropped) :=
  let attempt := Portable.link hp hq accp accq
  let done := Portable.refl (Responsive.skip (k := k) (A := owners.El))
  let markDrop := onSecond_portable (attempt dropped) done done
  let readSample := onFirst_portable (attempt sample) done markDrop
  (onSecond_portable (attempt received) readSample done).charge 1

end V.Linear.Report
