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

{` The higher action of the fresh observer at square dimension.
The named bad-square conversion is a separate regression test. `}
def SquareFreshType : Type
  ≔ Type⁽ᵖᵖ⁾ Unit⁽ᵖ⁾ Unit⁽ᵖ⁾ Unit⁽ᵖ⁾ Unit⁽ᵖ⁾

def square_fresh_value (x : Square) : SquareFreshType
  ≔ rel edge_fresh_value x

def square_fresh_good
  : eq SquareFreshType (square_fresh_value fresh_good) Unit⁽ᵖᵖ⁾
  ≔ rfl.

{` Compare the observer with the newly exposed ordinary field
without requiring reduction of a named closed higher comatch. `}
def square_degenerate_fresh (x : Square)
  : eq SquareFreshType ((rel x) .root.3) (square_fresh_value x)
  ≔ rfl.

{` Already at Edge, the actual fresh observer distinguishes
ordinary-identical values. No higher universe alias elimination. `}
def marked_edge_fresh_separates
  (q : eq (Br Type Unit Unit) (edge_fresh_value e)
        (edge_fresh_value marked_edge))
  : Empty
  ≔
  (outer.tr (Br Type Unit Unit) (Q ↦ Q () ())
     (edge_fresh_value e) (edge_fresh_value marked_edge) q ()) .ungel
