import "branch_collision"
import "outer_fragment"

def Pair (A : Type) (B : A → Type) : Type ≔ sig ( fst : A, snd : B fst )

def Tree (A B : Type) : Type ≔ codata [
| x .recv : A
| x .send : B → Tree A B ]

def constant_tree (A B : Type) (a : A) : Tree A B ≔ [
| .recv ↦ a
| .send ↦ b ↦ constant_tree A B a]

def expose (B : Type) (b : B) : Tree B B ≔ [
| .recv ↦ b
| .send ↦ c ↦ constant_tree B B c]

def Compare (B C : Type) (R : B → C → Type) (x : Tree B B) (y : Tree B C)
  : Type
  ≔ codata [
| z .label : eq B (y .recv) (x .recv)
| z .child
  : (b : B) (c : C) → R b c → Compare B C R (x .send b) (y .send c) ]

def tree_collision (B C : Type) (R : B → C → Type)
  (lift : (x : Tree B B) → Pair (Tree B C) (y ↦ Compare B C R x y))
  (b b' : B) (c : C) (r : R b c) (r' : R b' c)
  : eq B b b'
  ≔
  let z ≔ lift (expose B b) in
  branch_collision B C R (d ↦ z .fst .send d .recv)
    (u v w ↦ z .snd .child u v w .label) b b' c r r'
