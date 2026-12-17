import Proofs.Duet

/-! A caller of Duet needs only its start and step laws. It can also
discharge both of those imports transitively with the laws of Drain. -/
namespace V.Library.Primed
open Static Named Store

def source : Named.Source := ⟨"primed.vlib",
  Duet.source.files ++ [("primed.vlib", include_str "../examples/lib/primed.vlib")]⟩

def primed := vproc "primed" from source

def law (read : Drain.Handle → List Word) : primed.api.Law :=
  fun (a,b,x,y,_) _ (r,_) => ∃ u v, r = .inl ((Saved.mk x, Saved.mk y), u, v) ∧
    read u = a.data ∧ read v = b.data

variable {read : Drain.Handle → List Word} {env : Providers}

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem linked (start : Duet.startPair.assumes env (Duet.startLaw read))
    (step : Duet.stepPair.assumes env (Duet.stepLaw read)) :
    (primed.body.linked env).realizes (law read) := by
  refine primed.certifyLinked ?_
  rintro ⟨(a : Buffer), (b : Buffer), (x : Word), (y : Word), ⟨⟩⟩ s
  v_cases using [Duet.startPair, Duet.stepPair]
  apply Duet.startPair.useLaw start
  rintro ⟨⟨u,v⟩,⟨⟩⟩ _ _ h
  simp only [Duet.startLaw, Duet.pushed] at h
  apply Duet.stepPair.useLaw step
  rintro ⟨(⟨⟨⟨x'⟩,⟨y'⟩⟩,l,r⟩ | (⟨l,r⟩ | ⟨l,r⟩)),⟨⟩⟩ _ _ hstep <;>
    simp [Duet.stepLaw, Duet.paired, h.1, h.2] at hstep
  rcases hstep with ⟨⟨ha,rfl⟩,⟨hb,rfl⟩⟩
  exact ⟨l,r,rfl,ha.symm,hb.symm⟩

theorem fromDrain (keepStart : env.lookup Duet.startPair.api = none)
    (keepStep : env.lookup Duet.stepPair.api = none)
    (start : Drain.start.assumes env (Drain.startLaw read))
    (take : Drain.takeLast.assumes env (Drain.takeLaw read))
    (stop : Drain.stop.assumes env (Drain.stopLaw read)) :
    (primed.body.linked env).realizes (law read) :=
  linked (Duet.startPair.assumes_of_linked keepStart (Duet.startLinked start))
    (Duet.stepPair.assumes_of_linked keepStep (Duet.stepLinked take stop))

theorem certified : primed.api.certifies (law Buffer.data) primed.provider :=
  primed.certifyOriginal (fromDrain (env := .original) rfl rfl
    (Drain.start.originalLaw Drain.started) (Drain.takeLast.originalLaw Drain.taken)
    (Drain.stop.originalLaw Drain.stopped))

end V.Library.Primed
