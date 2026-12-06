import "../foundations/outer_fragment"
import "root_eta"

{` Small nonterminal higher signature. Its labels are types, not
contractible observations. This is a separate native calibration,
not a representation of either comparison family. `}
def MarkedDecoder : Type ≔ codata [
| x .label.p : Type
| x .child.p : MarkedDecoder ]

{` The present child is an existing value. The fresh child is
generated recursively at the actual child of each supplied face.
Only the fresh local relation is chosen; neither face is replaced. `}
def relative_marked_decode (x y : MarkedDecoder) (A : Type)
  (z : MarkedDecoder)
  : Br MarkedDecoder x y
  ≔ [
| .label.1 ↦ A
| .child.1 ↦ z
| .label.p ↦ Gel (x.2 .label) (y.2 .label) (a b ↦ Unit)
| .child.p ↦ relative_marked_decode (x.2 .child) (y.2 .child) A.0 z.0]

def relative_marked_label (x y : MarkedDecoder) (A : Type)
  (z : MarkedDecoder)
  : eq Type ((relative_marked_decode x y A z) .label) A
  ≔ rfl.

def relative_marked_reuse (x y : MarkedDecoder) (A : Type)
  (z : MarkedDecoder)
  : eq MarkedDecoder ((relative_marked_decode x y A z) .child) z
  ≔ rfl.

{` Test both axes of a nondegenerate action, not just degeneration
of a closed generated value. The two axes have different roles. `}
def relative_marked_present_label (x0 x1 y0 y1 : MarkedDecoder)
  (u : Br MarkedDecoder x0 x1) (v : Br MarkedDecoder y0 y1)
  (A0 A1 : Type) (A2 : Br Type A0 A1) (z0 z1 : MarkedDecoder)
  (z2 : Br MarkedDecoder z0 z1)
  : eq (Br Type A0 A1) ((rel relative_marked_decode u v A2 z2) .label.1)
      A2
  ≔ rfl.

def relative_marked_present_child (x0 x1 y0 y1 : MarkedDecoder)
  (u : Br MarkedDecoder x0 x1) (v : Br MarkedDecoder y0 y1)
  (A0 A1 : Type) (A2 : Br Type A0 A1) (z0 z1 : MarkedDecoder)
  (z2 : Br MarkedDecoder z0 z1)
  : eq (Br MarkedDecoder z0 z1)
      ((rel relative_marked_decode u v A2 z2) .child.1) z2
  ≔ rfl.

def relative_marked_fresh_label (x0 x1 y0 y1 : MarkedDecoder)
  (u : Br MarkedDecoder x0 x1) (v : Br MarkedDecoder y0 y1)
  (A0 A1 : Type) (A2 : Br Type A0 A1) (z0 z1 : MarkedDecoder)
  (z2 : Br MarkedDecoder z0 z1)
  : eq (Br Type (u .label) (v .label))
      ((rel relative_marked_decode u v A2 z2) .label.2)
      (Gel (u .label) (v .label) (a b ↦ Unit))
  ≔ rfl.

def relative_marked_fresh_child (x0 x1 y0 y1 : MarkedDecoder)
  (u : Br MarkedDecoder x0 x1) (v : Br MarkedDecoder y0 y1)
  (A0 A1 : Type) (A2 : Br Type A0 A1) (z0 z1 : MarkedDecoder)
  (z2 : Br MarkedDecoder z0 z1)
  : eq (Br MarkedDecoder (u .child) (v .child))
      ((rel relative_marked_decode u v A2 z2) .child.2)
      (relative_marked_decode (u .child) (v .child) A0 z0)
  ≔ rfl.
