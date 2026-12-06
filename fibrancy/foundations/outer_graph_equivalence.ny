import "outer_fragment"
import "dependent_equality"
import "bridge_equivalence"
import "contraction"

{` The graph conversion in bridge_equivalence already has one
round trip. The converse is elimination of the actual higher
constructor of outer eq, not an assumption of proof irrelevance. `}
def graph_round_back (A0 A1 : Type) (A2 : Br Type A0 A1)
  (x0 y0 : A0) (x1 y1 : A1)
  (p0 : eq A0 x0 y0) (p1 : eq A1 x1 y1)
  (u : A2 x0 x1) (v : A2 y0 y1) (p : Br eq A2 u v p0 p1)
  : eq (Br eq A2 u v p0 p1)
      (graph_unbridge A0 A1 A2 x0 y0 x1 y1 p0 p1 u v
        (graph_bridge A0 A1 A2 x0 y0 x1 y1 p0 p1 u v p)) p
  ≔ match p [ rfl. ⤇ rfl. ]

{` A specified coherent equivalence, including the triangle law.
The proof of the triangle uses the higher constructor itself. `}
def graph_bridge_eqv (A0 A1 : Type) (A2 : Br Type A0 A1)
  (x0 y0 : A0) (x1 y1 : A1)
  (p0 : eq A0 x0 y0) (p1 : eq A1 x1 y1)
  (u : A2 x0 x1) (v : A2 y0 y1)
  : Eqv (Br eq A2 u v p0 p1)
      (eq (A2 y0 y1) (tr2 A0 A1 A2 x0 y0 x1 y1 p0 p1 u) v)
  ≔ (
  to ≔ graph_bridge A0 A1 A2 x0 y0 x1 y1 p0 p1 u v,
  fro ≔ graph_unbridge A0 A1 A2 x0 y0 x1 y1 p0 p1 u v,
  fro_to ≔ graph_round_back A0 A1 A2 x0 y0 x1 y1 p0 p1 u v,
  to_fro ≔ graph_round A0 A1 A2 x0 y0 x1 y1 p0 p1 u v,
  to_fro_to ≔ p ↦ match p [ rfl. ⤇ rfl. ])

{` At unchanged prescribed endpoints, higher outer equality
is equivalent to ordinary outer equality in the relative fibre.
No fibrancy, endpoint replacement, or codata eta is needed. `}
def fixed_face_eqv (A0 A1 : Type) (A2 : Br Type A0 A1)
  (a0 : A0) (a1 : A1) (u v : A2 a0 a1)
  : Eqv (Br eq A2 u v rfl. rfl.) (eq (A2 a0 a1) u v)
  ≔ graph_bridge_eqv A0 A1 A2 a0 a0 a1 a1 rfl. rfl. u v

{` The actual higher action of outer.tr at fixed endpoints
agrees with transport in the relative fibre. The motive P2
can depend on an arbitrary nondegenerate base bridge. `}
def fixed_face_transport (A0 A1 : Type) (A2 : Br Type A0 A1)
  (P0 : A0 → Type) (P1 : A1 → Type)
  (P2 : Br ((X ↦ X → Type) : Type → Type) A2 P0 P1)
  (a0 : A0) (a1 : A1) (u v : A2 a0 a1)
  (p : eq (A2 a0 a1) u v)
  (z0 : P0 a0) (z1 : P1 a1) (z : P2 u z0 z1)
  : eq (P2 v z0 z1)
      (rel outer.tr A2 P2 u v (graph_unbridge A0 A1 A2
        a0 a0 a1 a1 rfl. rfl. u v p) z)
      (outer.tr (A2 a0 a1) (t ↦ P2 t z0 z1) u v p z)
  ≔ match p [ rfl. ↦ rfl. ]

{` A square-level application is obtained by treating an
arbitrary bridge type as the base of the same construction,
rather than matching on a particular generated dimension. `}
def relative_face_eqv (A0 A1 : Type) (A2 : Br Type A0 A1)
  (a0 a0' : A0) (a1 a1' : A1)
  (p0 : eq A0 a0 a0') (p1 : eq A1 a1 a1')
  (u : A2 a0 a1) (v : A2 a0' a1')
  : Eqv (Br eq A2 u v p0 p1)
      (eq (A2 a0' a1') (tr2 A0 A1 A2 a0 a0' a1 a1' p0 p1 u) v)
  ≔ graph_bridge_eqv A0 A1 A2 a0 a0' a1 a1' p0 p1 u v
