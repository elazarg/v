import Proofs.Drain

/-! Each proof abstracts over both the observation function on the
reader and the implementations selected by the linker. -/
namespace V.Library.Duet
open Static Named Store

def source : Named.Source :=
  ⟨"duet.vlib", [("drain.vlib", Drain.source),
    ("duet.vlib", include_str "../examples/lib/duet.vlib")]⟩

def stopPair := vproc "stopPair" from source

def stepPair := vproc "stepPair" from source
def startPair := vproc "startPair" from source

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

abbrev Result := Sum ((Saved × Saved) × Drain.Handle × Drain.Handle)
                     (Sum (Buffer × Buffer) (Buffer × Buffer))

variable (read : Drain.Handle → List Word)

def paired (a b : Drain.Handle) : Result → Prop
  | .inl ((x,y),u,v) => read a = read u ++ [x.value] ∧ read b = read v ++ [y.value]
  | .inr (.inl (u,v)) => read a = [] ∧ u.data = read a ∧ v.data = read b
  | .inr (.inr (u,v)) => read a ≠ [] ∧ read b = [] ∧ u.data = read a ∧ v.data = read b

def stepLaw : stepPair.api.Law := fun ((a,b),_) _ (r,_) => paired read a b r
def startLaw : startPair.api.Law := fun (a,b,_) _ ((u,v),_) => read u = a.data ∧ read v = b.data
def stopLaw : stopPair.api.Law := fun ((u,v),_) _ (a,b,_) => a.data = read u ∧ b.data = read v

theorem pushed (a : Buffer) (x : Word) :
    (push a x).1.data = a.data ++ [x] := by
  unfold push
  split <;> rfl

variable {read} {env : Providers}

theorem stepLinked (take : Drain.takeLast.assumes env (Drain.takeLaw read))
    (stop : Drain.stop.assumes env (Drain.stopLaw read)) :
    (stepPair.body.linked env).realizes (stepLaw read) := by
  refine stepPair.certifyLinked ?_
  rintro ⟨⟨a,b⟩,⟨⟩⟩ s
  v_cases using [Drain.takeLast, Drain.stop]
  apply Drain.takeLast.useLaw take
  rintro ⟨(⟨x,u⟩ | empty), _⟩ _ _ ha
  · apply Drain.takeLast.useLaw take
    rintro ⟨(⟨y,v⟩ | empty), _⟩ _ _ hb
    · exact ⟨ha, hb⟩
    · apply Drain.stop.useLaw stop
      rintro ⟨(left : Buffer),_⟩ _ _ hl
      change read a = read u ++ [x.value] at ha
      refine ⟨by simp [ha], hb.1, ?_, hb.2⟩
      exact (pushed left x.value).trans ((congrArg (· ++ [x.value]) hl).trans ha.symm)
  · apply Drain.stop.useLaw stop
    rintro ⟨right,_⟩ _ _ hr
    exact ⟨ha.1, ha.2, hr⟩

theorem startLinked (start : Drain.start.assumes env (Drain.startLaw read)) :
    (startPair.body.linked env).realizes (startLaw read) := by
  refine startPair.certifyLinked ?_
  rintro ⟨a,b,⟨⟩⟩ s
  v_cases using [Drain.start]
  apply Drain.start.useLaw start
  rintro ⟨u,_⟩ _ _ ha
  apply Drain.start.useLaw start
  rintro ⟨v,_⟩ _ _ hb
  exact ⟨ha,hb⟩

theorem stopLinked (stop : Drain.stop.assumes env (Drain.stopLaw read)) :
    (stopPair.body.linked env).realizes (stopLaw read) := by
  refine stopPair.certifyLinked ?_
  rintro ⟨⟨a,b⟩,⟨⟩⟩ s
  v_cases using [Drain.stop]
  apply Drain.stop.useLaw stop
  rintro ⟨u,_⟩ _ _ ha
  apply Drain.stop.useLaw stop
  rintro ⟨v,_⟩ _ _ hb
  exact ⟨ha,hb⟩

theorem started : startPair.api.certifies (startLaw Buffer.data) startPair.provider :=
  startPair.certifyOriginal (startLinked (Drain.start.originalLaw Drain.started))

theorem stepped : stepPair.api.certifies (stepLaw Buffer.data) stepPair.provider :=
  stepPair.certifyOriginal (stepLinked (Drain.takeLast.originalLaw Drain.taken)
    (Drain.stop.originalLaw Drain.stopped))

theorem stopped : stopPair.api.certifies (stopLaw Buffer.data) stopPair.provider :=
  stopPair.certifyOriginal (stopLinked (Drain.stop.originalLaw Drain.stopped))

end V.Library.Duet
