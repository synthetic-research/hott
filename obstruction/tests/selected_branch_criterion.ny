import "tree_collision"
import "outer_fragment"
import "hereditary"
import "indexed"

def reindex_tree (B C : Type) (s : C → B) (x : Tree B B) : Tree B C ≔ [
| .recv ↦ x .recv
| .send ↦ c ↦ reindex_tree B C s (x .send (s c))]

def cast_source (B C : Type) (R : B → C → Type) (x : Tree B B)
  (y : Tree B C) (d b : B) (p : eq B d b) (w : Compare B C R (x .send d) y)
  : Compare B C R (x .send b) y
  ≔ match p [ rfl. ↦ w ]

def reindex_lift (B C : Type) (R : B → C → Type) (s : C → B)
  (h : (b : B) (c : C) → R b c → eq B (s c) b) (x : Tree B B)
  : Compare B C R x (reindex_tree B C s x)
  ≔ [
| .label ↦ rfl.
| .child ↦ b c r ↦
    cast_source B C R x (reindex_tree B C s (x .send (s c))) (s c) b
      (h b c r) (reindex_lift B C R s h (x .send (s c)))]

def UniqueSourcePartners (B C : Type) (R : B → C → Type) : Type
  ≔ (b b' : B) (c : C) → R b c → R b' c → eq B b b'

def TreeForward (B C : Type) (R : B → C → Type) : Type
  ≔ (x : Tree B B) → Pair (Tree B C) (y ↦ Compare B C R x y)

def sufficient_selected (B C : Type) (R : B → C → Type) (s : C → B)
  (lambda : (c : C) → R (s c) c) (unique : UniqueSourcePartners B C R)
  : TreeForward B C R
  ≔ x ↦ (
  reindex_tree B C s x,
  reindex_lift B C R s (b c r ↦ unique (s c) b c (lambda c) r) x)

def sufficient (B C : Type) (R : B → C → Type) (sb : isBisim B C R)
  (unique : UniqueSourcePartners B C R)
  : TreeForward B C R
  ≔ sufficient_selected B C R (sb .trl) (sb .liftl) unique

def necessary (B C : Type) (R : B → C → Type) (lift : TreeForward B C R)
  : UniqueSourcePartners B C R
  ≔ tree_collision B C R lift

{` The forward-only original claim also forces target uniqueness, by reversing the raw bisimulation. `}
def reverse_bisim (B C : Type) (R : B → C → Type) (sb : isBisim B C R)
  : isBisim C B (c b ↦ R b c)
  ≔ [
| .trr ↦ sb .trl
| .trl ↦ sb .trr
| .liftr ↦ sb .liftl
| .liftl ↦ sb .liftr
| .id.p ↦ c0 b0 r0 c1 b1 r1 ↦
    reverse_bisim (B.2 b0 b1) (C.2 c0 c1) (b2 c2 ↦ R.2 b2 c2 r0 r1)
      (sb.2 .id b0 c0 r0 b1 c1 r1)]

def unique_right_partner (claim : IndexedForwardLifting) (B C : Type)
  (R : B → C → Type) (sb : isBisim B C R) (b : B) (c c' : C) (r : R b c)
  (r' : R b c')
  : eq C c c'
  ≔ forward_collision claim C B (c b ↦ R b c) (reverse_bisim B C R sb) c c'
      b r r'

def forward_inverse (claim : IndexedForwardLifting) (B C : Type)
  (R : B → C → Type) (sb : isBisim B C R)
  : OuterInverse B C (sb .trr) (sb .trl)
  ≔ (
  gf ≔ b ↦
    forward_collision claim B C R sb (sb .trl (sb .trr b)) b (sb .trr b)
      (sb .liftl (sb .trr b)) (sb .liftr b),
  fg ≔ c ↦
    unique_right_partner claim B C R sb (sb .trl c) (sb .trr (sb .trl c)) c
      (sb .liftr (sb .trl c)) (sb .liftl c))

def contr_from_hereditary_forward (claim : IndexedForwardLifting)
  (A : Type) (ta : Hereditary A)
  : Contr A
  ≔
  let beta
    ≔ all_bisim A I (a b ↦ I) ta hereditary_i (a b ↦ hereditary_i) in
  (centre ≔ ta .centre,
   contract ≔ a ↦
     forward_collision claim A I (a b ↦ I) beta a (ta .centre) () () ())
