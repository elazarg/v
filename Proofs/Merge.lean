import V.Proof
import V.Stream.Merge

/-! Exact output of the exported two-reader stream, for a single pass. -/
namespace V.Library.Merge
open Named V.Stream Scalar

def source := include_str "../lib/merge.vlib"
def stream : StreamExport source ⟨"mergeSorted", 2, 0, false⟩ where
  found := by decide +kernel
  matchesSig := by decide +kernel

def merge (xs ys : List Word) := stream.output #v[xs,ys] #v[]

def heads : Stream.Merge.Heads :=
  ⟨"x", "y", .bin .le (.var "x") (.var "y"), "item"⟩

theorem body : stream.provider.body = heads.block := by kernel_rfl

def before (x y : Word) : Bool := decide (x ≤ y)

theorem agrees : heads.agrees before := by
  intro f x y
  simp [heads, Expr.eval, Expr.run, Bin.eval, Frame.write, Frame.env, List.lookup, flag, before]
  split <;> simp_all

theorem exact_output (xs ys : List Word) :
    (merge xs ys) = List.merge xs ys before :=
  Stream.Merge.run stream.provider heads body agrees xs ys []

theorem preserves (xs ys : List Word) :
    (merge xs ys).Perm (xs ++ ys) := by
  rw [exact_output]
  exact List.merge_perm_append before

theorem sorted {xs ys : List Word} (left : xs.Pairwise (· ≤ ·)) (right : ys.Pairwise (· ≤ ·)) :
    (merge xs ys).Pairwise (· ≤ ·) := by
  have trans : ∀ a b c, before a b → before b c → before a c := by
    simp only [before, decide_eq_true_eq]
    exact fun _ _ _ => BitVec.le_trans
  have total : ∀ a b, before a b || before b a := by
    simp only [before, Bool.or_eq_true, decide_eq_true_eq]
    exact fun _ _ => BitVec.le_total _ _
  rw [exact_output]
  simpa [before] using List.pairwise_merge trans total xs ys (by simpa [before]) (by simpa [before])

end V.Library.Merge
