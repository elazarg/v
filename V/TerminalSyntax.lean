import V.PoolSyntax

namespace V

inductive Count where
  | lit (n : Nat)
  | capped (value : Expr) (limit : Nat)
  deriving Repr, Inhabited

inductive Stmt where
  | skip
  | seq (a b : Stmt)
  | set (name : String) (value : Expr)
  | say (text : String)
  | showNum (label : String) (value : Expr)
  | branch (op : Cmp) (a b : Expr) (yes no : Stmt)
  | times (count : Count) (body : Stmt)
  | call (fn : String) (n : Count) (x : Expr) (dest : String)
  | stop
  deriving Repr, Inhabited

structure Handler where
  name : String
  param : Option String
  body : Stmt
  deriving Repr, Inhabited

structure Terminal where
  name : String
  fields : List (String × Nat)
  steps : Nat
  frames : Nat
  start : Stmt
  handlers : List Handler
  deriving Repr, Inhabited

inductive Driver where
  | none
  | pool (p : Pool)
  | terminal (t : Terminal)
  deriving Repr, Inhabited

end V
