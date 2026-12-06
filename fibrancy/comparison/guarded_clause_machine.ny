import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../boundary/uniform_selection"
import "../boundary/boundary_tower"
import "../boundary/boundary_rep"
import "../boundary/fresh_boundary"
import "../boundary/boundary_decoration"
import "observation_families"
import "local_tuple_agreement"
import "mixed_observation_requests"
import "indexed_observation_clauses"
import "comparison_tower"
import "fresh_child_uniform"
import "fresh_local_uniform"

{` The canonical state is syntax, not an inhabitant of TowerFibre.
A witness state carries its native witness at the same
given boundary. `}
def ClauseMachine (G : Family) (s : TowerBase G) : Type ≔ data [
| machine_canonical.
| machine_witness. (w : TowerFibre G s) ]

def machine_child (G : Family) (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G) (s : TowerBase G)
  (x : ClauseMachine G s) (mark : MarkedAxis (s .n))
  (p : ClauseParameter (s .n) mark G I (s .s))
  : ClauseMachine G (clause_child_state (s .n) mark G I m (s .s) p)
  ≔ match x [
| machine_canonical. ↦ machine_canonical.
| machine_witness. w ↦
    machine_witness. (clause_child_witness (s .n) mark G I m (s .s) p w)]

def machine_local (G : Family)
  (l : FamMap (CompleteFamily G) CompatibleSectionFamily) (s : TowerBase G)
  (x : ClauseMachine G s)
  : ClauseLocalTable (s .n) G l (s .s)
  ≔ match x [
| machine_canonical. ↦ canonical_clause_table (s .n) G l (s .s)
| machine_witness. w ↦ witness_clause_table (s .n) G l (s .s) w]

{` Fuel counts child requests. Every next input is typed at the previous
child state. The terminal mark may be any bounded existing axis or the
fresh one, even at remaining dimension zero. `}
def MachineRequest (k : Dim) (G : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G)
  (l : FamMap (CompleteFamily G) CompatibleSectionFamily) (s : TowerBase G)
  : Type
  ≔ match k [
| zero. ↦
    Pair (MarkedAxis (s .n))
      (mark ↦ ClauseParameter (s .n) mark G (RequestLocalInput G l) (s .s))
| suc. j ↦
    Pair (MarkedAxis (s .n))
      (mark ↦
       Pair (ClauseParameter (s .n) mark G I (s .s))
         (p ↦
          MachineRequest j G I m l
            (clause_child_state (s .n) mark G I m (s .s) p)))]

def machine_end (k : Dim) (G : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G)
  (l : FamMap (CompleteFamily G) CompatibleSectionFamily) (s : TowerBase G)
  (p : MachineRequest k G I m l s)
  : TowerBase LocalTupleFamily
  ≔ match k [
| zero. ↦ (
    n ≔ remaining_dimension (s .n) (p .fst),
    s ≔
      clause_base (s .n) (p .fst) G LocalTupleFamily
        (RequestLocalInput G l) (request_local_map G l) (s .s) (p .snd))
| suc. j ↦
    machine_end j G I m l
      (clause_child_state (s .n) (p .fst) G I m (s .s) (p .snd .fst))
      (p .snd .snd)]

def machine_run (k : Dim) (G : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G)
  (l : FamMap (CompleteFamily G) CompatibleSectionFamily) (s : TowerBase G)
  (p : MachineRequest k G I m l s) (x : ClauseMachine G s)
  : TowerFibre LocalTupleFamily (machine_end k G I m l s p)
  ≔ match k [
| zero. ↦ machine_local G l s x (p .fst) (p .snd)
| suc. j ↦
    machine_run j G I m l
      (clause_child_state (s .n) (p .fst) G I m (s .s) (p .snd .fst))
      (p .snd .snd) (machine_child G I m s x (p .fst) (p .snd .fst))]

{` Exact one-step computation of each introduction form.
Reusing a child does not replace its native interior with
the canonical tuple centre. `}
def machine_canonical_child_law (G : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G) (s : TowerBase G)
  (mark : MarkedAxis (s .n)) (p : ClauseParameter (s .n) mark G I (s .s))
  : eq (ClauseMachine G (clause_child_state (s .n) mark G I m (s .s) p))
      (machine_child G I m s machine_canonical. mark p) machine_canonical.
  ≔ rfl.

def machine_witness_child_law (G : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G) (s : TowerBase G)
  (w : TowerFibre G s) (mark : MarkedAxis (s .n))
  (p : ClauseParameter (s .n) mark G I (s .s))
  : eq (ClauseMachine G (clause_child_state (s .n) mark G I m (s .s) p))
      (machine_child G I m s (machine_witness. w) mark p)
      (machine_witness. (clause_child_witness (s .n) mark G I m (s .s) p w))
  ≔ rfl.

{` The terminal result type is fixed by the request, not the
machine mode. Hence the canonical and witness runs agree at
their complete local tuple, for arbitrary bounded-axis histories.
This is not equality of the machine states or of native interiors. `}
def machine_run_agrees (k : Dim) (G : Family)
  (I : (CompleteFamily G) .base → Type)
  (m : FamMap (DecoratedFamily (CompleteFamily G) I) G)
  (l : FamMap (CompleteFamily G) CompatibleSectionFamily) (s : TowerBase G)
  (p : MachineRequest k G I m l s) (w : TowerFibre G s)
  : eq (TowerFibre LocalTupleFamily (machine_end k G I m l s p))
      (machine_run k G I m l s p (machine_witness. w))
      (machine_run k G I m l s p machine_canonical.)
  ≔ match k [
| zero. ↦ clause_table_agrees (s .n) G l (s .s) w (p .fst) (p .snd)
| suc. j ↦
    machine_run_agrees j G I m l
      (clause_child_state (s .n) (p .fst) G I m (s .s) (p .snd .fst))
      (p .snd .snd)
      (clause_child_witness (s .n) (p .fst) G I m (s .s) (p .snd .fst) w)]

{` Four comparison computations at arbitrary fuel and
starting boundary. The caller supplies only the request, not a
native interior or a lower-dimensional filler. `}
def forward_right_machine (k : Dim) (s : TowerBase ForwardFamily)
  (p : MachineRequest k ForwardFamily ForwardFreshInput forward_child_map
         forward_cell_right s)
  : TowerFibre LocalTupleFamily
      (machine_end k ForwardFamily ForwardFreshInput forward_child_map
         forward_cell_right s p)
  ≔ machine_run k ForwardFamily ForwardFreshInput forward_child_map
      forward_cell_right s p machine_canonical.

def forward_left_machine (k : Dim) (s : TowerBase ForwardFamily)
  (p : MachineRequest k ForwardFamily ForwardFreshInput forward_child_map
         forward_cell_left s)
  : TowerFibre LocalTupleFamily
      (machine_end k ForwardFamily ForwardFreshInput forward_child_map
         forward_cell_left s p)
  ≔ machine_run k ForwardFamily ForwardFreshInput forward_child_map
      forward_cell_left s p machine_canonical.

def backward_right_machine (k : Dim) (s : TowerBase BackwardFamily)
  (p : MachineRequest k BackwardFamily BackwardFreshInput
         backward_child_map backward_cell_right s)
  : TowerFibre LocalTupleFamily
      (machine_end k BackwardFamily BackwardFreshInput backward_child_map
         backward_cell_right s p)
  ≔ machine_run k BackwardFamily BackwardFreshInput backward_child_map
      backward_cell_right s p machine_canonical.

def backward_left_machine (k : Dim) (s : TowerBase BackwardFamily)
  (p : MachineRequest k BackwardFamily BackwardFreshInput
         backward_child_map backward_cell_left s)
  : TowerFibre LocalTupleFamily
      (machine_end k BackwardFamily BackwardFreshInput backward_child_map
         backward_cell_left s p)
  ≔ machine_run k BackwardFamily BackwardFreshInput backward_child_map
      backward_cell_left s p machine_canonical.
