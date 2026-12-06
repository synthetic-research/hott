import "../foundations/fibrancy_transfer"
import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/bridge_equivalence"
import "../foundations/contraction"

{` A graph square gives the equality of lifts after changing only the first source coordinate. `}
def align_right (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (f0 : A0 → B0) (f1 : A1 → B1)
  (F : (a0 : A0) (a1 : A1) → A2 a0 a1 → B2 (f0 a0) (f1 a1)) (x0 y0 : A0)
  (x1 : A1) (y1 : B1) (p : eq A0 x0 y0) (q : eq B1 (f1 x1) y1)
  (u : A2 x0 x1) (v : B2 (f0 y0) y1)
  (h : Br eq B2 (F x0 x1 u) v (outer.ap A0 B0 f0 x0 y0 p) q)
  : eqd B1 (b ↦ B2 (f0 y0) b) (f1 x1) y1 q
      (F y0 x1 (outer.tr A0 (a ↦ A2 a x1) x0 y0 p u)) v
  ≔ match p, q [
| rfl., rfl. ↦
    graph_bridge B0 B1 B2 (f0 x0) (f0 x0) (f1 x1) (f1 x1) rfl. rfl.
      (F x0 x1 u) v h]

def pull_right (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (a0 : A0) (b1 : B1) (v : B2 (e0 .to a0) b1)
  : A2 a0 (e1 .fro b1)
  ≔ outer.tr A0 (a ↦ A2 a (e1 .fro b1)) (e0 .fro (e0 .to a0)) a0
      (e0 .fro_to a0) (e2 .fro v)

def pull_right_compare (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (a0 : A0) (b1 : B1) (v : B2 (e0 .to a0) b1)
  : eqd B1 (b ↦ B2 (e0 .to a0) b) (e1 .to (e1 .fro b1)) b1 (e1 .to_fro b1)
      (e2 .to (pull_right A0 A1 B0 B1 A2 B2 e0 e1 e2 a0 b1 v)) v
  ≔
  let x0 ≔ e0 .fro (e0 .to a0) in
  let p ≔ e0 .fro_to a0 in
  let q ≔ e1 .to_fro b1 in
  let u ≔ e2 .fro v in
  align_right A0 A1 B0 B1 A2 B2 (e0 .to) (e1 .to) (a b z ↦ e2 .to z) x0 a0
    (e1 .fro b1) b1 p q u v
    (outer.tr (eq B0 (e0 .to x0) (e0 .to a0))
       (r ↦ Br eq B2 (e2 .to u) v r q) (e0 .to_fro (e0 .to a0))
       (outer.ap A0 B0 (e0 .to) x0 a0 p)
       (eq.inv (eq B0 (e0 .to x0) (e0 .to a0))
          (outer.ap A0 B0 (e0 .to) x0 a0 p) (e0 .to_fro (e0 .to a0))
          (e0 .to_fro_to a0)) (e2 .to_fro v))

def align_left (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (f0 : A0 → B0) (f1 : A1 → B1)
  (F : (a0 : A0) (a1 : A1) → A2 a0 a1 → B2 (f0 a0) (f1 a1)) (x0 : A0)
  (y0 : B0) (x1 y1 : A1) (p : eq A1 x1 y1) (q : eq B0 (f0 x0) y0)
  (u : A2 x0 x1) (v : B2 y0 (f1 y1))
  (h : Br eq B2 (F x0 x1 u) v q (outer.ap A1 B1 f1 x1 y1 p))
  : eqd B0 (b ↦ B2 b (f1 y1)) (f0 x0) y0 q
      (F x0 y1 (outer.tr A1 (a ↦ A2 x0 a) x1 y1 p u)) v
  ≔ match p, q [
| rfl., rfl. ↦
    graph_bridge B0 B1 B2 (f0 x0) (f0 x0) (f1 x1) (f1 x1) rfl. rfl.
      (F x0 x1 u) v h]

def pull_left (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (a1 : A1) (b0 : B0) (v : B2 b0 (e1 .to a1))
  : A2 (e0 .fro b0) a1
  ≔ outer.tr A1 (a ↦ A2 (e0 .fro b0) a) (e1 .fro (e1 .to a1)) a1
      (e1 .fro_to a1) (e2 .fro v)

def pull_left_compare (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (a1 : A1) (b0 : B0) (v : B2 b0 (e1 .to a1))
  : eqd B0 (b ↦ B2 b (e1 .to a1)) (e0 .to (e0 .fro b0)) b0 (e0 .to_fro b0)
      (e2 .to (pull_left A0 A1 B0 B1 A2 B2 e0 e1 e2 a1 b0 v)) v
  ≔
  let x1 ≔ e1 .fro (e1 .to a1) in
  let p ≔ e1 .fro_to a1 in
  let q ≔ e0 .to_fro b0 in
  let u ≔ e2 .fro v in
  align_left A0 A1 B0 B1 A2 B2 (e0 .to) (e1 .to) (a b z ↦ e2 .to z)
    (e0 .fro b0) b0 x1 a1 p q u v
    (outer.tr (eq B1 (e1 .to x1) (e1 .to a1))
       (r ↦ Br eq B2 (e2 .to u) v q r) (e1 .to_fro (e1 .to a1))
       (outer.ap A1 B1 (e1 .to) x1 a1 p)
       (eq.inv (eq B1 (e1 .to x1) (e1 .to a1))
          (outer.ap A1 B1 (e1 .to) x1 a1 p) (e1 .to_fro (e1 .to a1))
          (e1 .to_fro_to a1)) (e2 .to_fro v))
