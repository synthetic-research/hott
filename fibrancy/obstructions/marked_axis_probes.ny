import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "root_eta"
import "joint_projection_obstruction"

{` A fresh observation is not an ordinary projection of a cell.
It can be read at a degenerate extension of that cell. `}
def root_fresh_value (x : Root) : Type ≔ (rel x) .root

def root_fresh_r : eq Type (root_fresh_value r) Unit ≔ rfl.

def edge_fresh_value (x : Edge) : Br Type Unit Unit
  ≔ rel root_fresh_value x

def edge_fresh_e
  : eq (Br Type Unit Unit) (edge_fresh_value e) (rel Unit)
  ≔ rfl.

{` A deleted marked coordinate selects fresh data, not the old
ordinary component. Check with different values in the two slots. `}
def marked_edge : Edge ≔ [
| .root.1 ↦ Unit
| .root.p ↦ Gel Unit Unit (a b ↦ Empty)]

def marked_edge_present
  : eq Type (RootCode marked_edge) Unit
  ≔ rfl.

def marked_edge_fresh
  : eq (Br Type Unit Unit) (edge_fresh_value marked_edge)
      (Gel Unit Unit (a b ↦ Empty))
  ≔ rfl.

{` Predicted present and fresh components of the extension,
with the newly introduced coordinate last. `}
def edge_degenerate_present (x : Edge)
  : eq (Br Type (RootCode x) (RootCode x))
      ((rel x) .root.1) (rel (RootCode x))
  ≔ rfl.

def edge_degenerate_fresh (x : Edge)
  : eq (Br Type Unit Unit) ((rel x) .root.2) (edge_fresh_value x)
  ≔ rfl.

def edge_degenerate_swapped (x : Edge)
  : eq (Br Type Unit Unit) ((sym (rel x)) .root.1) (edge_fresh_value x)
  ≔ rfl.

{` Fresh data distinguish the two squares missed by all their
ordinary projectable fields. This is a direct semantic test,
not an assumed eta rule. `}
def SquareFreshType : Type
  ≔ Type⁽ᵖᵖ⁾ Unit⁽ᵖ⁾ Unit⁽ᵖ⁾ Unit⁽ᵖ⁾ Unit⁽ᵖ⁾

def square_fresh_value (x : Square) : SquareFreshType
  ≔ rel edge_fresh_value x

def square_fresh_good
  : eq SquareFreshType (square_fresh_value fresh_good) Unit⁽ᵖᵖ⁾
  ≔ rfl.

def square_fresh_bad
  : eq SquareFreshType (square_fresh_value fresh_bad)
      (sig (x .ungel : Empty))
  ≔ rfl.

def square_fresh_separates
  (q : eq SquareFreshType (square_fresh_value fresh_good)
        (square_fresh_value fresh_bad))
  : Empty
  ≔
  let v : rel Unit () () ≔ () in
  (outer.tr SquareFreshType (Q ↦ Q v v v v)
      (square_fresh_value fresh_good) (square_fresh_value fresh_bad) q ())
    .ungel
