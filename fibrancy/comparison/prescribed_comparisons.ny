import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/fibrancy_transfer"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/dependent_boundary"
import "../boundary/dependent_sections"
import "comparison_tower"
import "fresh_first_factor"
import "fresh_backward_alignment"
import "comparison_decomposition"

{` Exact first and dependent comparison interfaces at arbitrary depth. `}
def ForwardFirstFill (n : Dim) : Type
  ≔ (s : (boundary_n n ForwardFamily) .base) → ForwardFirstAt n s

def ForwardCompareFill (n : Dim) (f : ForwardFirstFill n) : Type
  ≔ (s : (boundary_n n ForwardFamily) .base) → ForwardCodeAt n s (f s)

def BackwardCompareFill (n : Dim) (f : BackwardFirstFill n) : Type
  ≔ (s : (boundary_n n BackwardFamily) .base) → BackwardCodeAt n s (f s)

def BackwardPathCompare (n : Dim) (f : BackwardFirstFill n) : Type
  ≔ (s : (boundary_n n BackwardFamily) .base) (v : BackwardFirstAt n s) →
    eq (BackwardFirstAt n s) (f s) v
    → BackwardCodeAt n s v

def backward_compare_path_section (n : Dim) (f : BackwardFirstFill n)
  (c : BackwardCompareFill n f)
  : BackwardPathCompare n f
  ≔ path_section (boundary_n n BackwardFamily)
      (boundary_n n FibrancyFamily)
      (map_n n BackwardFamily FibrancyFamily backward_first)
      (BackwardSplit n) f c

def backward_prescribed_code (n : Dim) (f : BackwardFirstFill n)
  (c : BackwardPathCompare n f) (r : BackwardPrescribedFirst n f)
  : BackwardCodeAt n (r .state) (r .first)
  ≔ c (r .state) (r .first) (r .path)

{` This invokes a supplied path-aware comparison section at the exact
same-depth fresh request. It does not construct that section. `}
def backward_fresh_code (n : Dim) (f : BackwardFirstFill n)
  (c : BackwardPathCompare n f)
  (x : Cell ((boundary_n n BackwardFamily) .base)) (b : BackwardFreshB n x)
  : BackwardCodeAt n (backward_required_child n x b)
      (backward_required_first n x b f)
  ≔ backward_prescribed_code n f c
      (backward_fresh_prescribed_first n f x b)

def ForwardSplitFill (n : Dim) : Type
  ≔ Pair (ForwardFirstFill n) (ForwardCompareFill n)

def BackwardSplitFill (n : Dim) : Type
  ≔ Pair (BackwardFirstFill n) (BackwardCompareFill n)

def BackwardPathFill (n : Dim) : Type
  ≔ Pair (BackwardFirstFill n) (BackwardPathCompare n)

def forward_join (n : Dim) (z : ForwardSplitFill n)
  : FillAt n ForwardFamily
  ≔ section_join (boundary_n n ForwardFamily) (boundary_n n FibrancyFamily)
      (map_n n ForwardFamily FibrancyFamily forward_first) (ForwardSplit n)
      z

def forward_unjoin (n : Dim) (z : FillAt n ForwardFamily)
  : ForwardSplitFill n
  ≔ section_unjoin (boundary_n n ForwardFamily)
      (boundary_n n FibrancyFamily)
      (map_n n ForwardFamily FibrancyFamily forward_first) (ForwardSplit n)
      z

def backward_join (n : Dim) (z : BackwardSplitFill n)
  : FillAt n BackwardFamily
  ≔ section_join (boundary_n n BackwardFamily)
      (boundary_n n FibrancyFamily)
      (map_n n BackwardFamily FibrancyFamily backward_first)
      (BackwardSplit n) z

def backward_unjoin (n : Dim) (z : FillAt n BackwardFamily)
  : BackwardSplitFill n
  ≔ section_unjoin (boundary_n n BackwardFamily)
      (boundary_n n FibrancyFamily)
      (map_n n BackwardFamily FibrancyFamily backward_first)
      (BackwardSplit n) z

def backward_path_join (n : Dim) (z : BackwardPathFill n)
  : FillAt n BackwardFamily
  ≔ backward_join n (z .fst, s ↦ z .snd s (z .fst s) rfl.)

def backward_path_unjoin (n : Dim) (z : FillAt n BackwardFamily)
  : BackwardPathFill n
  ≔
  let w ≔ backward_unjoin n z in
  (w .fst, backward_compare_path_section n (w .fst) (w .snd))

def forward_join_round (n : Dim) (z : FillAt n ForwardFamily)
  (s : (boundary_n n ForwardFamily) .base)
  : eq ((boundary_n n ForwardFamily) .fibre s)
      (forward_join n (forward_unjoin n z) s) (z s)
  ≔ section_join_round (boundary_n n ForwardFamily)
      (boundary_n n FibrancyFamily)
      (map_n n ForwardFamily FibrancyFamily forward_first) (ForwardSplit n)
      z s

def backward_join_round (n : Dim) (z : FillAt n BackwardFamily)
  (s : (boundary_n n BackwardFamily) .base)
  : eq ((boundary_n n BackwardFamily) .fibre s)
      (backward_path_join n (backward_path_unjoin n z) s) (z s)
  ≔ section_join_round (boundary_n n BackwardFamily)
      (boundary_n n FibrancyFamily)
      (map_n n BackwardFamily FibrancyFamily backward_first)
      (BackwardSplit n) z s

{` Separating first and comparison construction does not strengthen or
weaken the remaining all-dimensional existence problem. `}
def SplitComparisonFillers : Type ≔ sig (
  forward : (n : Dim) → ForwardSplitFill n,
  backward : (n : Dim) → BackwardPathFill n )

def comparison_join_all (z : SplitComparisonFillers) : ComparisonFillers
  ≔ (
  forward ≔ n ↦ forward_join n (z .forward n),
  backward ≔ n ↦ backward_path_join n (z .backward n))

def comparison_unjoin_all (z : ComparisonFillers) : SplitComparisonFillers
  ≔ (
  forward ≔ n ↦ forward_unjoin n (z .forward n),
  backward ≔ n ↦ backward_path_unjoin n (z .backward n))

def split_bisim (z : SplitComparisonFillers) : ComparisonBisimulation
  ≔ comparison_bisim_from_fillers (comparison_join_all z)

def split_from_bisim (z : ComparisonBisimulation) : SplitComparisonFillers
  ≔ comparison_unjoin_all (fillers_from_comparison_bisim z)
