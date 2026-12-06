import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/fresh_boundary"
import "../boundary/boundary_decoration"
import "../obstructions/root_eta"
import "observation_families"
import "local_tuple_agreement"
import "mixed_observation_requests"
import "indexed_observation_clauses"
import "guarded_clause_machine"
import "comparison_tower"
import "fresh_child_uniform"
import "fresh_local_uniform"
import "diagonal_lifts"

{` A relation at a shared state; its proof may depend on
the whole state and both programs, not a finite control index. `}
def MachineRelation (G : Family) : Type
  ≔ (s : TowerBase G) → ClauseMachine G s → ClauseMachine G s → Type

def MachineGuard (G : Family) (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G)
  (R : MachineRelation G)
  : Type
  ≔ (s : TowerBase G) (x y : ClauseMachine G s) → R s x y →
    (mark : MarkedAxis (s .n)) (p : ClauseParameter (s .n) mark G I (s .s))
    → R (clause_child_state (s .n) mark G I m (s .s) p)
        (machine_child G I m s x mark p) (machine_child G I m s y mark p)

def MachineLocalLaw (G : Family)
  (l : FamMap (CompleteFamily G) CompatibleSectionFamily)
  (R : MachineRelation G)
  : Type
  ≔ (s : TowerBase G) (x y : ClauseMachine G s) → R s x y →
    (mark : MarkedAxis (s .n))
    (p : ClauseParameter (s .n) mark G (RequestLocalInput G l) (s .s))
    → eq
        ((boundary_n (remaining_dimension (s .n) mark) LocalTupleFamily)
           .fibre
           (clause_base (s .n) mark G LocalTupleFamily
              (RequestLocalInput G l) (request_local_map G l) (s .s) p))
        (machine_local G l s x mark p) (machine_local G l s y mark p)

def MachineCertificate (G : Family) (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G)
  (l r : FamMap (CompleteFamily G) CompatibleSectionFamily)
  : Type
  ≔ sig (
  relation : MachineRelation G,
  guard : MachineGuard G I m relation,
  left : MachineLocalLaw G l relation,
  right : MachineLocalLaw G r relation )

{` Soundness of a supplied symbolic certificate for any finite
dependent request. This is a proof checker interface, not a
search for a relation, or equality reflection. `}
def certified_machine_run (k : Dim) (G : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G)
  (l : FamMap (CompleteFamily G) CompatibleSectionFamily)
  (R : MachineRelation G) (g : MachineGuard G I m R)
  (h : MachineLocalLaw G l R) (s : TowerBase G)
  (p : MachineRequest k G I m l s) (x y : ClauseMachine G s) (w : R s x y)
  : eq (TowerFibre LocalTupleFamily (machine_end k G I m l s p))
      (machine_run k G I m l s p x) (machine_run k G I m l s p y)
  ≔ match k [
| zero. ↦ h s x y w (p .fst) (p .snd)
| suc. j ↦
    certified_machine_run j G I m l R g h
      (clause_child_state (s .n) (p .fst) G I m (s .s) (p .snd .fst))
      (p .snd .snd) (machine_child G I m s x (p .fst) (p .snd .fst))
      (machine_child G I m s y (p .fst) (p .snd .fst))
      (g s x y w (p .fst) (p .snd .fst))]

def TotalMachineRelation (G : Family) : MachineRelation G ≔ s x y ↦ Unit

{` Complete tuples are contractible at the boundary.
Compare two arbitrary modes directly, without requiring a
native interior to construct either answer. `}
def total_machine_local (G : Family)
  (l : FamMap (CompleteFamily G) CompatibleSectionFamily)
  : MachineLocalLaw G l (TotalMachineRelation G)
  ≔ s x y w mark p ↦
  let d ≔ remaining_dimension (s .n) mark in
  let t
    ≔ clause_base (s .n) mark G LocalTupleFamily (RequestLocalInput G l)
        (request_local_map G l) (s .s) p in
  let T ≔ (boundary_n d LocalTupleFamily) .fibre t in
  let c ≔ boundary_contraction_n d LocalTupleFamily local_tuple_contr t in
  let a ≔ machine_local G l s x mark p in
  let b ≔ machine_local G l s y mark p in
  eq.cat T a (c .centre) b (c .contract a)
    (eq.inv T b (c .centre) (c .contract b))

def total_machine_certificate (G : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G)
  (l r : FamMap (CompleteFamily G) CompatibleSectionFamily)
  : MachineCertificate G I m l r
  ≔ (
  relation ≔ TotalMachineRelation G,
  guard ≔ s x y w mark p ↦ (),
  left ≔ total_machine_local G l,
  right ≔ total_machine_local G r)

def forward_symbolic_certificate
  : MachineCertificate ForwardFamily ForwardFreshInput forward_child_map
      forward_cell_left forward_cell_right
  ≔ total_machine_certificate ForwardFamily ForwardFreshInput
      forward_child_map forward_cell_left forward_cell_right

def backward_symbolic_certificate
  : MachineCertificate BackwardFamily BackwardFreshInput backward_child_map
      backward_cell_left backward_cell_right
  ≔ total_machine_certificate BackwardFamily BackwardFreshInput
      backward_child_map backward_cell_left backward_cell_right

{` A realisation must produce the interior, and preserve
existing witnesses. This interface deliberately imposes no
observation beta law. Even this weak interface is equivalent
to all-dimensional filling as an inhabitation condition. `}
def MachineRealisation (G : Family) : Type ≔ sig (
  realise : (s : TowerBase G) → ClauseMachine G s → TowerFibre G s,
  witness_law : (s : TowerBase G) (w : TowerFibre G s)
                → eq (TowerFibre G s) (realise s (machine_witness. w)) w )

def realise_with_fillers (G : Family) (f : AllFillers G) (s : TowerBase G)
  (x : ClauseMachine G s)
  : TowerFibre G s
  ≔ match x [
| machine_canonical. ↦ f (s .n) (s .s)
| machine_witness. w ↦ w]

def realisation_from_fillers (G : Family) (f : AllFillers G)
  : MachineRealisation G
  ≔ (realise ≔ realise_with_fillers G f, witness_law ≔ s w ↦ rfl.)

def fillers_from_realisation (G : Family) (h : MachineRealisation G)
  : AllFillers G
  ≔ n r ↦ h .realise (n ≔ n, s ≔ r) machine_canonical.

def ComparisonRealisations : Type ≔ sig (
  forward : MachineRealisation ForwardFamily,
  backward : MachineRealisation BackwardFamily )

def comparison_realisations_from_lifts (l : ComparisonDiagonalLifts)
  : ComparisonRealisations
  ≔
  let f ≔ fillers_from_comparison_bisim (diagonal_comparison_bisim l) in
  (forward ≔ realisation_from_fillers ForwardFamily (f .forward),
   backward ≔ realisation_from_fillers BackwardFamily (f .backward))

def comparison_lifts_from_realisations (r : ComparisonRealisations)
  : ComparisonDiagonalLifts
  ≔ (
  forward ≔
    diagonal_from_fillers ForwardFamily
      (fillers_from_realisation ForwardFamily (r .forward)),
  backward ≔
    diagonal_from_fillers BackwardFamily
      (fillers_from_realisation BackwardFamily (r .backward)))
