import V2.Fact

/-!
# Symbolic transfer through products, sums and sequencing

A transfer may return several possible outputs for one input. The
interpreter divides an allowance across subterms and, for sequencing,
between the continuations of different outcomes. Running out of
allowance loses information but preserves every reachable exit.
-/
namespace V2.Fact

abbrev Analysis := Nat → Flow

namespace Analysis

def allowance : Nat := 131072

/-- Give each subtree a share proportional to its expanded weight. -/
private def share (left right fuel : Nat) := fuel * left / (left + right)

/-- An atomic transfer, including an already proved public summary,
takes a single unit of the analysis allowance. -/
def single (f : Flow) : Analysis
  | 0 => forget
  | _+1 => f

def call (x : Analysis) : Analysis
  | 0 => forget
  | n+1 => x n

def seq (left right : Nat) (x y : Analysis) : Analysis
  | 0 => forget
  | n+1 => fun m =>
    let a := share left right n
    let mid := cap (x a m)
    let b := (n - a) / mid.length
    cap (mid.flatMap fun j => cap (y b j))

def first (x : Analysis) : Analysis
  | 0 => forget
  | n+1 => fun m => cap ((cap (x n m.fst)).map fun y => .pair y m.snd)

def branch (left right : Nat) (x y : Analysis) : Analysis
  | 0 => forget
  | n+1 => fun m =>
    match m with
    | .inl a => cap (x n a)
    | .inr b => cap (y n b)
    | _ =>
      let a := share left right n
      cap (cap (x a .unknown) ++ cap (y (n - a) .unknown))

end Analysis

namespace Flow

def same : Flow := fun m => [m]
def swap : Flow := fun m => [.pair m.snd m.fst]
def unit : Flow := fun m => [.pair m (.atom (.lit 0) true)]
def ununit : Flow := fun m => [m.fst]
def assoc : Flow := fun m => [.pair m.fst.fst (.pair m.fst.snd m.snd)]
def inl : Flow := fun m => [.inl m]
def inr : Flow := fun m => [.inr m]

def dist : Flow := fun m =>
  match m.fst with
  | .inl a => [.inl (.pair a m.snd)]
  | .inr b => [.inr (.pair b m.snd)]
  | _ => [.inl (.pair .unknown m.snd), .inr (.pair .unknown m.snd)]

end Flow

namespace Describes
variable {x y z c : Tree} {f g : Analysis}

theorem single {p : Flow} (h : Describes p x y) (fuel : Nat) :
    Describes (Analysis.single p fuel) x y := by
  cases fuel
  · exact forget_sound _ _
  · exact h

theorem call (h : ∀ n, Describes (f n) x y) (fuel : Nat) :
    Describes (Analysis.call f fuel) x y := by
  cases fuel
  · exact forget_sound _ _
  · exact h _

theorem seq (hx : ∀ n, Describes (f n) x y) (hy : ∀ n, Describes (g n) y z)
    (left right fuel : Nat) : Describes (Analysis.seq left right f g fuel) x z := by
  cases fuel with
  | zero => exact forget_sound _ _
  | succ n =>
    intro root m hm
    let a := Analysis.share left right n
    obtain ⟨u,mem,ok⟩ := hx a root m hm
    obtain ⟨v,mv,hv⟩ := mem_cap mem ok
    obtain ⟨w,mw,hw⟩ := hy ((n-a)/(cap (f a m)).length) root v hv
    obtain ⟨q,mq,hq⟩ := mem_cap mw hw
    exact mem_cap (List.mem_flatMap.mpr ⟨v,mv,mq⟩) hq

theorem first (h : ∀ n, Describes (f n) x y) (c : Tree) (fuel : Nat) :
    Describes (Analysis.first f fuel) (.pair x c) (.pair y c) := by
  cases fuel with
  | zero => exact forget_sound _ _
  | succ n =>
    intro root m hm
    obtain ⟨a,mem,ok⟩ := h n root m.fst hm.fst
    obtain ⟨b,mb,hb⟩ := mem_cap mem ok
    exact mem_cap (m := .pair b m.snd) (List.mem_map.mpr ⟨b,mb,rfl⟩) ⟨hb,hm.snd⟩

theorem branchLeft (h : ∀ n, Describes (f n) x y) (g : Analysis) (left right fuel : Nat) :
    Describes (Analysis.branch left right f g fuel) (.inl x) y := by
  cases fuel with
  | zero => exact forget_sound _ _
  | succ n =>
    intro root m hm
    cases m with
    | inl a =>
      obtain ⟨b,mb,hb⟩ := h n root a hm
      exact mem_cap mb hb
    | unknown =>
      obtain ⟨b,mb,hb⟩ := h (Analysis.share left right n) root .unknown trivial
      obtain ⟨c,mc,hc⟩ := mem_cap mb hb
      exact mem_cap (List.mem_append_left _ mc) hc
    | _ => contradiction

theorem branchRight (h : ∀ n, Describes (g n) x y) (f : Analysis) (left right fuel : Nat) :
    Describes (Analysis.branch left right f g fuel) (.inr x) y := by
  cases fuel with
  | zero => exact forget_sound _ _
  | succ n =>
    intro root m hm
    cases m with
    | inr a =>
      obtain ⟨b,mb,hb⟩ := h n root a hm
      exact mem_cap mb hb
    | unknown =>
      obtain ⟨b,mb,hb⟩ := h (n - Analysis.share left right n) root .unknown trivial
      obtain ⟨c,mc,hc⟩ := mem_cap mb hb
      exact mem_cap (List.mem_append_right _ mc) hc
    | _ => contradiction

theorem same (x : Tree) : Describes Flow.same x x :=
  fun _ m h => ⟨m,by simp [Flow.same],h⟩

theorem swap (x y : Tree) : Describes Flow.swap (.pair x y) (.pair y x) :=
  fun _ m h => ⟨.pair m.snd m.fst,by simp [Flow.swap],h.snd,h.fst⟩

theorem unit (x : Tree) : Describes Flow.unit x (.pair x (.atom 0)) :=
  fun _ m h => ⟨.pair m (.atom (.lit 0) true),by simp [Flow.unit],h,Nat.le_refl _,fun _ => rfl⟩

theorem ununit (x : Tree) : Describes Flow.ununit (.pair x (.atom 0)) x :=
  fun _ m h => ⟨m.fst,by simp [Flow.ununit],h.fst⟩

theorem assoc (x y z : Tree) :
    Describes Flow.assoc (.pair (.pair x y) z) (.pair x (.pair y z)) :=
  fun _ m h => ⟨.pair m.fst.fst (.pair m.fst.snd m.snd),by simp [Flow.assoc],
    h.fst.fst,h.fst.snd,h.snd⟩

theorem inl (x : Tree) : Describes Flow.inl x (.inl x) :=
  fun _ m h => ⟨.inl m,by simp [Flow.inl],h⟩

theorem inr (x : Tree) : Describes Flow.inr x (.inr x) :=
  fun _ m h => ⟨.inr m,by simp [Flow.inr],h⟩

theorem distLeft (x c : Tree) :
    Describes Flow.dist (.pair (.inl x) c) (.inl (.pair x c)) := by
  intro root m h
  have left := h.fst
  cases hfst : m.fst <;> rw [hfst] at left
  case unknown =>
    exact ⟨.inl (.pair .unknown m.snd),by simp [Flow.dist,hfst],trivial,h.snd⟩
  case inl a => exact ⟨.inl (.pair a m.snd),by simp [Flow.dist,hfst],left,h.snd⟩
  all_goals contradiction

theorem distRight (x c : Tree) :
    Describes Flow.dist (.pair (.inr x) c) (.inr (.pair x c)) := by
  intro root m h
  have left := h.fst
  cases hfst : m.fst <;> rw [hfst] at left
  case unknown =>
    exact ⟨.inr (.pair .unknown m.snd),by simp [Flow.dist,hfst],trivial,h.snd⟩
  case inr a => exact ⟨.inr (.pair a m.snd),by simp [Flow.dist,hfst],left,h.snd⟩
  all_goals contradiction

end Describes

end V2.Fact
