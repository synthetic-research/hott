import "outer_fragment"
import "tree_collision"
import "hereditary"
import "outer11"

def Bool : Type ≔ data [ t. | f. ]

def Unit : Type ≔ sig #(transparent) ()

def Empty : Type ≔ data []

def Sharp (A : Type) : Type ≔ sig ( (_ :♭| _) .unsharp : A )

def K : Type ≔ Sharp Bool

def k0 : K ≔ (unsharp ≔ t.)

def k1 : K ≔ (unsharp ≔ f.)

def link (x y : K) : Br K x y ≔ ()

echo k0

echo k1

def hereditary_unit : Hereditary Unit
  ≔ hereditary_from_contr Unit ((), x ↦ rfl.)

def hereditary_k : Hereditary K ≔ [
| .centre ↦ k0
| .id.p ↦ a b ↦ hereditary_from_contr (Br K a b) ((), x ↦ rfl.)]

def R : K → Unit → Type ≔ a b ↦ Unit

def counter_bisim : isBisim K Unit R
  ≔ all_bisim K Unit R hereditary_k hereditary_unit (a b ↦ hereditary_unit)

def sharp_ap (x y :♭| K) (p :♭| eq K x y)
  : eq Bool ((x :♭| _) .unsharp) ((y :♭| _) .unsharp)
  ≔ match p [ rfl. ↦ rfl. ]

def Tag : Bool → Type ≔ [ t. ↦ Unit | f. ↦ Empty ]

def tag_tr (b : Bool) (p : eq Bool t. b) : Tag b ≔ match p [ rfl. ↦ () ]

def bool_ne (p : eq Bool t. f.) : Empty ≔ tag_tr f. p

def separate_crisp (p :♭| eq K k0 k1) : Empty ≔ bool_ne (sharp_ap k0 k1 p)

def no_crisp_lift
  (lift :♭| (x : Tree K K) → Pair (Tree K Unit) (y ↦ Compare K Unit R x y))
  : Empty
  ≔ separate_crisp (tree_collision K Unit R lift k0 k1 () () ())

def no_crisp_generic
  (lift :♭| (B C : Type) (S : B → C → Type) → isBisim B C S →
            (x : Tree B B)
            → Pair (Tree B C) (y ↦ Compare B C S x y))
  : Empty
  ≔ no_crisp_lift (lift K Unit R counter_bisim)

def label_bisim : isBisim K K (a b ↦ eq K b a) ≔ diagonal_bisim K

def no_crisp_componentwise
  (lift :♭| (B C : Type) (S : B → C → Type) → isBisim B B (a b ↦ eq B b a) →
            isBisim B C S → (x : Tree B B)
            → Pair (Tree B C) (y ↦ Compare B C S x y))
  : Empty
  ≔ no_crisp_lift (lift K Unit R label_bisim counter_bisim)
