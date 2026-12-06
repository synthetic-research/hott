import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "hereditary_inhabitance"

{` Hereditary inhabitance is preserved by a proof-relevant outer retraction.
The homotopy is a supplied term, not an axiom or function extensionality. `}
def hereditary_retract (A B : Type) (f : A → B) (g : B → A)
  (h : (b : B) → eq B (f (g b)) b) (t : Hereditary A)
  : Hereditary B
  ≔ [
| .centre ↦ f (t .centre)
| .id.p ↦ b0 b1 ↦
    let a0 ≔ g.0 b0 in
    let a1 ≔ g.1 b1 in
    let X ≔ A.2 a0 a1 in
    let Y ≔ B.2 b0 b1 in
    let F : X → Y
      ≔ u ↦
        tr2 B.0 B.1 B.2 (f.0 a0) b0 (f.1 a1) b1 (h.0 b0) (h.1 b1) (f.2 u)
      in
    let G : Y → X ≔ v ↦ g.2 v in
    hereditary_retract X Y F G
      (v ↦
       graph_bridge B.0 B.1 B.2 (f.0 a0) b0 (f.1 a1) b1 (h.0 b0) (h.1 b1)
         (f.2 (g.2 v)) v (h.2 v)) (t.2 .id a0 a1)]
