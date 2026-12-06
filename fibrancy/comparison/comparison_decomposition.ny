import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/fibrancy_transfer"
import "../foundations/bridge_equivalence"
import "backward_specs"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/dependent_boundary"
import "comparison_tower"
import "forward"
import "backward"
import "fresh_first_factor"

{` The zero-depth decomposition is literally the original dependent
pair. The comparison code at successor depth is its relative bridge. `}
def forward_first : FamMap ForwardFamily FibrancyFamily ≔ (
  base ≔ s ↦ s .B,
  fibre ≔ s z ↦ z .fst)

def forward_dep_split : DepSplit ForwardFamily FibrancyFamily ≔ (
  base ≔ s ↦ s .B,
  code ≔ s ↦ FibrancyComparison (s .A) (s .B) (s .e) (s .Af),
  equiv ≔ s ↦ id_eqv (ForwardFibre s))

def backward_dep_split : DepSplit BackwardFamily FibrancyFamily ≔ (
  base ≔ s ↦ s .A,
  code ≔ s a ↦ FibrancyComparison (s .A) (s .B) (s .e) a (s .Bf),
  equiv ≔ s ↦ id_eqv (BackwardFibre s))

def forward_first_law
  : eq (FamMap ForwardFamily FibrancyFamily)
      (split_first_map ForwardFamily FibrancyFamily forward_dep_split)
      forward_first
  ≔ rfl.

def backward_first_law
  : eq (FamMap BackwardFamily FibrancyFamily)
      (split_first_map BackwardFamily FibrancyFamily backward_dep_split)
      backward_first
  ≔ rfl.

def ForwardSplit (n : Dim)
  : OverSplit (boundary_n n ForwardFamily) (boundary_n n FibrancyFamily)
      (map_n n ForwardFamily FibrancyFamily forward_first)
  ≔ dep_over_n n ForwardFamily FibrancyFamily forward_dep_split

def BackwardSplit (n : Dim)
  : OverSplit (boundary_n n BackwardFamily) (boundary_n n FibrancyFamily)
      (map_n n BackwardFamily FibrancyFamily backward_first)
  ≔ dep_over_n n BackwardFamily FibrancyFamily backward_dep_split

def ForwardFirstAt (n : Dim) (s : (boundary_n n ForwardFamily) .base)
  : Type
  ≔ (boundary_n n FibrancyFamily) .fibre
      ((map_n n ForwardFamily FibrancyFamily forward_first) .base s)

def ForwardCodeAt (n : Dim) (s : (boundary_n n ForwardFamily) .base)
  (v : ForwardFirstAt n s)
  : Type
  ≔ ForwardSplit n .code s v

def BackwardCodeAt (n : Dim) (s : (boundary_n n BackwardFamily) .base)
  (v : BackwardFirstAt n s)
  : Type
  ≔ BackwardSplit n .code s v

def forward_unpack (n : Dim) (s : (boundary_n n ForwardFamily) .base)
  : Eqv ((boundary_n n ForwardFamily) .fibre s)
      (Pair (ForwardFirstAt n s) (ForwardCodeAt n s))
  ≔ ForwardSplit n .equiv s

def backward_unpack (n : Dim) (s : (boundary_n n BackwardFamily) .base)
  : Eqv ((boundary_n n BackwardFamily) .fibre s)
      (Pair (BackwardFirstAt n s) (BackwardCodeAt n s))
  ≔ BackwardSplit n .equiv s

def forward_unpack_first (n : Dim) (s : (boundary_n n ForwardFamily) .base)
  (z : (boundary_n n ForwardFamily) .fibre s)
  : eq (ForwardFirstAt n s) (forward_unpack n s .to z .fst)
      ((map_n n ForwardFamily FibrancyFamily forward_first) .fibre s z)
  ≔ ForwardSplit n .first s z

def backward_unpack_first (n : Dim)
  (s : (boundary_n n BackwardFamily) .base)
  (z : (boundary_n n BackwardFamily) .fibre s)
  : eq (BackwardFirstAt n s) (backward_unpack n s .to z .fst)
      (backward_first_value n s z)
  ≔ BackwardSplit n .first s z

def forward_pack_first (n : Dim) (s : (boundary_n n ForwardFamily) .base)
  (v : ForwardFirstAt n s) (c : ForwardCodeAt n s v)
  : eq (ForwardFirstAt n s)
      ((map_n n ForwardFamily FibrancyFamily forward_first) .fibre s
         (forward_unpack n s .fro (v, c))) v
  ≔ over_pack_first (boundary_n n ForwardFamily)
      (boundary_n n FibrancyFamily)
      (map_n n ForwardFamily FibrancyFamily forward_first) (ForwardSplit n)
      s v c

def backward_pack_first (n : Dim) (s : (boundary_n n BackwardFamily) .base)
  (v : BackwardFirstAt n s) (c : BackwardCodeAt n s v)
  : eq (BackwardFirstAt n s)
      (backward_first_value n s (backward_unpack n s .fro (v, c))) v
  ≔ over_pack_first (boundary_n n BackwardFamily)
      (boundary_n n FibrancyFamily)
      (map_n n BackwardFamily FibrancyFamily backward_first)
      (BackwardSplit n) s v c
