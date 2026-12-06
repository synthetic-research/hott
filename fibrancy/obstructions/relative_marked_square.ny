import "../foundations/outer_fragment"
import "root_eta"
import "relative_marked_decoder"

{` Arbitrary compatible four edges, not edges constructed by applying
the higher action of relative_marked_decode. The lower-dimensional
child calls fill their actual projected boundaries. The fresh child
is a guarded recursive call at the same dimension. `}
def relative_marked_square_fill (x00 x01 x10 x11 : MarkedDecoder)
  (u : Br MarkedDecoder x00 x01) (v : Br MarkedDecoder x10 x11)
  (w : Br MarkedDecoder x00 x10) (t : Br MarkedDecoder x01 x11)
  (z : MarkedDecoder)
  : MarkedDecoder⁽ᵖᵖ⁾ u v w t
  ≔ [
| .label.1 ↦ Gel (w .label) (t .label) (a b ↦ Unit)
| .label.2 ↦ Gel (u .label) (v .label) (a b ↦ Unit)
| .child.1 ↦ relative_marked_decode (w .child) (t .child) Unit z
| .child.2 ↦ relative_marked_decode (u .child) (v .child) Unit z
| .label.p ↦ sig (
    x .ungel : Unit )
| .child.p ↦
    relative_marked_square_fill (x00.2 .child) (x01.2 .child)
      (x10.2 .child) (x11.2 .child) (u.2 .child.2) (v.2 .child.2)
      (w.2 .child.2) (t.2 .child.2) z.0]

{` The present fields can instead be supplied independently at their
actual dependent types. The fresh child still uses the four actual
fresh child faces, rather than replacing the original boundary. `}
def relative_marked_square_reuse (x00 x01 x10 x11 : MarkedDecoder)
  (u : Br MarkedDecoder x00 x01) (v : Br MarkedDecoder x10 x11)
  (w : Br MarkedDecoder x00 x10) (t : Br MarkedDecoder x01 x11)
  (A : Br Type (w .label) (t .label)) (B : Br Type (u .label) (v .label))
  (a : Br MarkedDecoder (w .child) (t .child))
  (b : Br MarkedDecoder (u .child) (v .child)) (z : MarkedDecoder)
  : MarkedDecoder⁽ᵖᵖ⁾ u v w t
  ≔ [
| .label.1 ↦ A
| .label.2 ↦ B
| .child.1 ↦ a
| .child.2 ↦ b
| .label.p ↦ sig (
    x .ungel : Unit )
| .child.p ↦
    relative_marked_square_fill (x00.2 .child) (x01.2 .child)
      (x10.2 .child) (x11.2 .child) (u.2 .child.2) (v.2 .child.2)
      (w.2 .child.2) (t.2 .child.2) z.0]

def relative_marked_square_label_1 (x00 x01 x10 x11 : MarkedDecoder)
  (u : Br MarkedDecoder x00 x01) (v : Br MarkedDecoder x10 x11)
  (w : Br MarkedDecoder x00 x10) (t : Br MarkedDecoder x01 x11)
  (A : Br Type (w .label) (t .label)) (B : Br Type (u .label) (v .label))
  (a : Br MarkedDecoder (w .child) (t .child))
  (b : Br MarkedDecoder (u .child) (v .child)) (z : MarkedDecoder)
  : eq (Br Type (w .label) (t .label))
      ((relative_marked_square_reuse x00 x01 x10 x11 u v w t A B a b z)
         .label.1) A
  ≔ rfl.

def relative_marked_square_label_2 (x00 x01 x10 x11 : MarkedDecoder)
  (u : Br MarkedDecoder x00 x01) (v : Br MarkedDecoder x10 x11)
  (w : Br MarkedDecoder x00 x10) (t : Br MarkedDecoder x01 x11)
  (A : Br Type (w .label) (t .label)) (B : Br Type (u .label) (v .label))
  (a : Br MarkedDecoder (w .child) (t .child))
  (b : Br MarkedDecoder (u .child) (v .child)) (z : MarkedDecoder)
  : eq (Br Type (u .label) (v .label))
      ((relative_marked_square_reuse x00 x01 x10 x11 u v w t A B a b z)
         .label.2) B
  ≔ rfl.

def relative_marked_square_child_1 (x00 x01 x10 x11 : MarkedDecoder)
  (u : Br MarkedDecoder x00 x01) (v : Br MarkedDecoder x10 x11)
  (w : Br MarkedDecoder x00 x10) (t : Br MarkedDecoder x01 x11)
  (A : Br Type (w .label) (t .label)) (B : Br Type (u .label) (v .label))
  (a : Br MarkedDecoder (w .child) (t .child))
  (b : Br MarkedDecoder (u .child) (v .child)) (z : MarkedDecoder)
  : eq (Br MarkedDecoder (w .child) (t .child))
      ((relative_marked_square_reuse x00 x01 x10 x11 u v w t A B a b z)
         .child.1) a
  ≔ rfl.

def relative_marked_square_child_2 (x00 x01 x10 x11 : MarkedDecoder)
  (u : Br MarkedDecoder x00 x01) (v : Br MarkedDecoder x10 x11)
  (w : Br MarkedDecoder x00 x10) (t : Br MarkedDecoder x01 x11)
  (A : Br Type (w .label) (t .label)) (B : Br Type (u .label) (v .label))
  (a : Br MarkedDecoder (w .child) (t .child))
  (b : Br MarkedDecoder (u .child) (v .child)) (z : MarkedDecoder)
  : eq (Br MarkedDecoder (u .child) (v .child))
      ((relative_marked_square_reuse x00 x01 x10 x11 u v w t A B a b z)
         .child.2) b
  ≔ rfl.
