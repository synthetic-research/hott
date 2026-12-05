import "outer_fragment"
import "local"
import "contraction"
import "bridge_iso"
import "inverse"
import "reverse_obs"

def Selection (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1) (B2 : Br Type B0 B1)
  (e0 : Eqv A0 B0) (e1 : Eqv A1 B1) (e2 : Br Eqv A2 B2 e0 e1)
  (a0 : A0) (a1 : A1) (a2 : A2 a0 a1) : Type ≔
  Pair (Fibre B0 A0 (e0 .fro) a0) (z0 ↦
    Pair (Fibre B1 A1 (e1 .fro) a1) (z1 ↦ (rel Fibre B2 A2 (e2 .fro) a2) z0 z1))

def selectionContr (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1) (B2 : Br Type B0 B1)
  (e0 : Eqv A0 B0) (e1 : Eqv A1 B1) (e2 : Br Eqv A2 B2 e0 e1)
  (a0 : A0) (a1 : A1) (a2 : A2 a0 a1)
  : Contr (Selection A0 A1 B0 B1 A2 B2 e0 e1 e2 a0 a1 a2) ≔
    let F0 ≔ Fibre B0 A0 (e0 .fro) a0 in
    let F1 ≔ Fibre B1 A1 (e1 .fro) a1 in
    let F2 ≔ rel Fibre B2 A2 (e2 .fro) a2 in
    let c0 ≔ eqvFibre B0 A0 (inverseEqv A0 B0 e0) a0 in
    let c1 ≔ eqvFibre B1 A1 (inverseEqv A1 B1 e1) a1 in
    let c2 ≔ rel eqvFibre B2 A2 (rel inverseEqv A2 B2 e2) a2 in
    sigmaContr F0 (z0 ↦ Pair F1 (z1 ↦ F2 z0 z1)) c0
      (z0 ↦ sigmaContr F1 (z1 ↦ F2 z0 z1) c1 (z1 ↦ contrBridge F0 F1 F2 c0 c1 c2 z0 z1))

def selectedBoundary (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1) (B2 : Br Type B0 B1)
  (e0 : Eqv A0 B0) (e1 : Eqv A1 B1) (e2 : Br Eqv A2 B2 e0 e1)
  (a0 : A0) (a1 : A1) (a2 : A2 a0 a1) : Selection A0 A1 B0 B1 A2 B2 e0 e1 e2 a0 a1 a2 ≔
  ((e0 .to a0,e0 .fro_to a0),((e1 .to a1,e1 .fro_to a1),(e2 .to a2,e2 .fro_to a2)))

def requiredBoundary (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1) (B2 : Br Type B0 B1)
  (e0 : Eqv A0 B0) (e1 : Eqv A1 B1) (e2 : Br Eqv A2 B2 e0 e1)
  (b0 : B0) (b1 : B1) (b2 : B2 b0 b1)
  : Selection A0 A1 B0 B1 A2 B2 e0 e1 e2 (e0 .fro b0) (e1 .fro b1) (e2 .fro b2)
  ≔ ((b0,rfl.),((b1,rfl.),(b2,rfl.)))

def selectionPath (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1) (B2 : Br Type B0 B1)
  (e0 : Eqv A0 B0) (e1 : Eqv A1 B1) (e2 : Br Eqv A2 B2 e0 e1)
  (b0 : B0) (b1 : B1) (b2 : B2 b0 b1)
  : eq (Selection A0 A1 B0 B1 A2 B2 e0 e1 e2 (e0 .fro b0) (e1 .fro b1) (e2 .fro b2))
    (requiredBoundary A0 A1 B0 B1 A2 B2 e0 e1 e2 b0 b1 b2)
    (selectedBoundary A0 A1 B0 B1 A2 B2 e0 e1 e2 (e0 .fro b0) (e1 .fro b1) (e2 .fro b2))
  ≔ let a0 ≔ e0 .fro b0 in let a1 ≔ e1 .fro b1 in let a2 ≔ e2 .fro b2 in
    let D ≔ Selection A0 A1 B0 B1 A2 B2 e0 e1 e2 a0 a1 a2 in
    let c ≔ selectionContr A0 A1 B0 B1 A2 B2 e0 e1 e2 a0 a1 a2 in
    let u ≔ requiredBoundary A0 A1 B0 B1 A2 B2 e0 e1 e2 b0 b1 b2 in
    let v ≔ selectedBoundary A0 A1 B0 B1 A2 B2 e0 e1 e2 a0 a1 a2 in
    eq.cat D u (c .centre) v (c .contract u) (eq.inv D v (c .centre) (c .contract v))
