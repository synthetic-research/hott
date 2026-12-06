import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../foundations/inverse"
import "backward_specs"

def Selection (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (a0 : A0) (a1 : A1) (a2 : A2 a0 a1)
  : Type
  ≔ Pair (Fibre B0 A0 (e0 .fro) a0)
      (z0 ↦
       Pair (Fibre B1 A1 (e1 .fro) a1)
         (z1 ↦ (rel Fibre B2 A2 (e2 .fro) a2) z0 z1))

def selection_contr (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (a0 : A0) (a1 : A1) (a2 : A2 a0 a1)
  : Contr (Selection A0 A1 B0 B1 A2 B2 e0 e1 e2 a0 a1 a2)
  ≔
  let F0 ≔ Fibre B0 A0 (e0 .fro) a0 in
  let F1 ≔ Fibre B1 A1 (e1 .fro) a1 in
  let F2 ≔ rel Fibre B2 A2 (e2 .fro) a2 in
  let c0 ≔ eqv_fibre B0 A0 (inverse_eqv A0 B0 e0) a0 in
  let c1 ≔ eqv_fibre B1 A1 (inverse_eqv A1 B1 e1) a1 in
  let c2 ≔ rel eqv_fibre B2 A2 (rel inverse_eqv A2 B2 e2) a2 in
  sigma_contr F0 (z0 ↦ Pair F1 (z1 ↦ F2 z0 z1)) c0
    (z0 ↦
     sigma_contr F1 (z1 ↦ F2 z0 z1) c1
       (z1 ↦ contr_bridge F0 F1 F2 c0 c1 c2 z0 z1))

def selected_boundary (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (a0 : A0) (a1 : A1) (a2 : A2 a0 a1)
  : Selection A0 A1 B0 B1 A2 B2 e0 e1 e2 a0 a1 a2
  ≔ (
  (e0 .to a0, e0 .fro_to a0),
  ((e1 .to a1, e1 .fro_to a1), (e2 .to a2, e2 .fro_to a2)))

def required_boundary (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (b0 : B0) (b1 : B1) (b2 : B2 b0 b1)
  : Selection A0 A1 B0 B1 A2 B2 e0 e1 e2 (e0 .fro b0) (e1 .fro b1)
      (e2 .fro b2)
  ≔ ((b0, rfl.), ((b1, rfl.), (b2, rfl.)))

def selection_path (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1) (b0 : B0) (b1 : B1) (b2 : B2 b0 b1)
  : eq
      (Selection A0 A1 B0 B1 A2 B2 e0 e1 e2 (e0 .fro b0) (e1 .fro b1)
         (e2 .fro b2))
      (required_boundary A0 A1 B0 B1 A2 B2 e0 e1 e2 b0 b1 b2)
      (selected_boundary A0 A1 B0 B1 A2 B2 e0 e1 e2 (e0 .fro b0)
         (e1 .fro b1) (e2 .fro b2))
  ≔
  let a0 ≔ e0 .fro b0 in
  let a1 ≔ e1 .fro b1 in
  let a2 ≔ e2 .fro b2 in
  let D ≔ Selection A0 A1 B0 B1 A2 B2 e0 e1 e2 a0 a1 a2 in
  let c ≔ selection_contr A0 A1 B0 B1 A2 B2 e0 e1 e2 a0 a1 a2 in
  let u ≔ required_boundary A0 A1 B0 B1 A2 B2 e0 e1 e2 b0 b1 b2 in
  let v ≔ selected_boundary A0 A1 B0 B1 A2 B2 e0 e1 e2 a0 a1 a2 in
  eq.cat D u (c .centre) v (c .contract u)
    (eq.inv D v (c .centre) (c .contract v))
