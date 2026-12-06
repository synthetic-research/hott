import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../comparison/backward_specs"
import "hereditary_inhabitance"
import "uniform_selection"

{` A family and the transformation which adds one arbitrary prescribed
boundary. The witness data are part of the base of the new family. `}
def Family : Type ≔ sig ( base : Type, fibre : base → Type )

def BoundaryBase (G : Family) : Type ≔ sig (
  s0 : G .base,
  s1 : G .base,
  s2 : Br (G .base) s0 s1,
  z0 : G .fibre s0,
  z1 : G .fibre s1 )

def BoundaryFibre (G : Family) (r : BoundaryBase G) : Type
  ≔ rel (G .fibre) (r .s2) (r .z0) (r .z1)

def boundary_family (G : Family) : Family ≔ (
  base ≔ BoundaryBase G,
  fibre ≔ BoundaryFibre G)

def boundary_n (n : Dim) (G : Family) : Family ≔ match n [
| zero. ↦ G
| suc. k ↦ boundary_family (boundary_n k G)]

def AllFillers (G : Family) : Type
  ≔ (n : Dim) (s : (boundary_n n G) .base) → (boundary_n n G) .fibre s

def AllHereditary (G : Family) : Type
  ≔ (s : G .base) → Hereditary (G .fibre s)

def boundary_hereditary (G : Family) (t : AllHereditary G)
  : AllHereditary (boundary_family G)
  ≔ r ↦ (rel t (r .s2)) .id (r .z0) (r .z1)

def boundary_hereditary_n (n : Dim) (G : Family) (t : AllHereditary G)
  : AllHereditary (boundary_n n G)
  ≔ match n [
| zero. ↦ t
| suc. k ↦
    boundary_hereditary (boundary_n k G) (boundary_hereditary_n k G t)]

def all_fillers_from_hereditary (G : Family) (t : AllHereditary G)
  : AllFillers G
  ≔ n s ↦ boundary_hereditary_n n G t s .centre

{` A varying dimension index is not assumed to be definitionally
constant. Eliminate its bridge by induction on its constructors. `}
def dim_bridge_elim (P : (a b : Dim) → Br Dim a b → Type)
  (r : (a : Dim) → P a a (rel a)) (a b : Dim) (d : Br Dim a b)
  : P a b d
  ≔ match d [
| zero. ⤇ r zero.
| suc. k ⤇
    dim_bridge_elim (a b h ↦ P (suc. a) (suc. b) (suc. h)) (a ↦ r (suc. a))
      k.0 k.1 k.2]

def TowerBase (G : Family) : Type ≔ sig (
  n : Dim,
  s : (boundary_n n G) .base )

def TowerFibre (G : Family) (s : TowerBase G) : Type
  ≔ (boundary_n (s .n) G) .fibre (s .s)

def tower_choose (G : Family) (f : AllFillers G) (s : TowerBase G)
  : TowerFibre G s
  ≔ f (s .n) (s .s)

{` Diagonalise the dimension bridge only, not the mathematical base
or the supplied endpoint witnesses. Those remain arbitrary. `}
def TowerNext (G : Family) (n0 n1 : Dim) (d : Br Dim n0 n1) : Type
  ≔ (s0 : (boundary_n n0 G) .base) (s1 : (boundary_n n1 G) .base)
    (s2 : Br (n ↦ (boundary_n n G) .base) d s0 s1)
    (z0 : (boundary_n n0 G) .fibre s0) (z1 : (boundary_n n1 G) .fibre s1)
    → Pair (TowerBase G)
        (s ↦
         Eqv (TowerFibre G s)
           ((rel (n ↦ (boundary_n n G) .fibre) d) s2 z0 z1))

def tower_next_at (G : Family) (n0 n1 : Dim) (d : Br Dim n0 n1)
  : TowerNext G n0 n1 d
  ≔ dim_bridge_elim (TowerNext G)
      (n s0 s1 s2 z0 z1 ↦
       let s : TowerBase G ≔ (
         n ≔ suc. n,
         s ≔ (s0 ≔ s0, s1 ≔ s1, s2 ≔ s2, z0 ≔ z0, z1 ≔ z1)) in
       (s, id_eqv (TowerFibre G s))) n0 n1 d

def tower_next (G : Family) (s0 s1 : TowerBase G)
  (s2 : Br (TowerBase G) s0 s1) (z0 : TowerFibre G s0)
  (z1 : TowerFibre G s1)
  : Pair (TowerBase G)
      (s ↦ Eqv (TowerFibre G s) (rel (TowerFibre G) s2 z0 z1))
  ≔ tower_next_at G (s0 .n) (s1 .n) (s2 .n) (s0 .s) (s1 .s) (s2 .s) z0 z1
