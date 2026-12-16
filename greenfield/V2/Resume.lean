import V2.Bill

/-!
# The next call of a suspended owner

A continuation contract is a public procedure signature with one owner
and any number of word inputs. The handle supplies the entire size index.
This lets its holder quote a call before choosing the words to pass.
-/
namespace V2.Named
open Static

def Signature.takes (b : Signature) (owner : Kind) : Bool :=
  match b.params with
  | [] => false
  | (_,k) :: more => decide (k = owner) && more.all (fun field => decide (field.2 = Kind.word))

structure Next (owner : Kind) where
  signature : Signature
  takes : signature.takes owner = true

def Next.budget {owner : Kind} (c : Next owner) (h : owner.denote) : Budget :=
  c.signature.bill.budget (owner.measure.size h)

end V2.Named
