import "../foundations/outer_fragment"
import "../foundations/contraction"
import "../foundations/fibrancy_transfer"
import "../foundations/bridge_equivalence"
import "replacement_unit_reduction"

{` The actual identity replacement on an arbitrary native fibrancy bridge. `}
def NativeReplacementBoundary : Type ≔ sig (
  A0 : Type,
  A1 : Type,
  A2 : Br Type A0 A1,
  f0 : isFibrant A0,
  f1 : isFibrant A1 )

def NativeReplacementFibre (r : NativeReplacementBoundary) : Type
  ≔ Br isFibrant (r .A2) (r .f0) (r .f1)

def native_replace (r : NativeReplacementBoundary)
  (w : NativeReplacementFibre r)
  : NativeReplacementFibre r
  ≔ identity_replace (r .A0) (r .A1) (r .A2) (r .f0) (r .f1) w

def native_replace_present_child (r : NativeReplacementBoundary)
  (w : NativeReplacementFibre r) (a : r .A0) (b : r .A1)
  : eq (isFibrant (r .A2 a b)) (native_replace r w .id a b) (w .id a b)
  ≔ rfl.

def native_replace_present_right (r : NativeReplacementBoundary)
  (w : NativeReplacementFibre r) (a : r .A0)
  : eq (Pair (r .A1) (y ↦ r .A2 a y))
      (native_replace r w .trr a, native_replace r w .liftr a)
      (w .trr a, w .liftr a)
  ≔ rfl.

def native_replace_fresh_right (r0 r1 : NativeReplacementBoundary)
  (q : Br NativeReplacementBoundary r0 r1) (w0 : NativeReplacementFibre r0)
  (w1 : NativeReplacementFibre r1) (w : Br NativeReplacementFibre q w0 w1)
  (a0 : r0 .A0) (a1 : r0 .A1) (a2 : r0 .A2 a0 a1)
  : let X0 ≔ r1 .A0 in
    let X1 ≔ r1 .A1 in
    let X2 ≔ r1 .A2 in
    let P0 : X0 → Type ≔ y ↦ q .A0 a0 y in
    let P1 : X1 → Type ≔ y ↦ q .A1 a1 y in
    let P2 : Br ((X ↦ X → Type) : Type → Type) X2 P0 P1
      ≔ y ⤇ sym (q .A2) a2 y in
    let u0 : Pair X0 P0 ≔ (q .f0 .trr a0, q .f0 .liftr a0) in
    let u1 : Pair X1 P1 ≔ (q .f1 .trr a1, q .f1 .liftr a1) in
    let v ≔ sym (rel native_replace q w) in
    let z ≔ sym w in
    eq (rel Pair X2 P2 u0 u1) (v .trr.1 a2, v .liftr.1 a2)
      (z .trr.1 a2, z .liftr.1 a2)
  ≔ rfl.

def native_replace_present_left (r : NativeReplacementBoundary)
  (w : NativeReplacementFibre r) (a : r .A1)
  : eq (Pair (r .A0) (y ↦ r .A2 y a))
      (native_replace r w .trl a, native_replace r w .liftl a)
      (w .trl a, w .liftl a)
  ≔ rfl.

def native_replace_fresh_left (r0 r1 : NativeReplacementBoundary)
  (q : Br NativeReplacementBoundary r0 r1) (w0 : NativeReplacementFibre r0)
  (w1 : NativeReplacementFibre r1) (w : Br NativeReplacementFibre q w0 w1)
  (a0 : r1 .A0) (a1 : r1 .A1) (a2 : r1 .A2 a0 a1)
  : let X0 ≔ r0 .A0 in
    let X1 ≔ r0 .A1 in
    let X2 ≔ r0 .A2 in
    let P0 : X0 → Type ≔ y ↦ q .A0 y a0 in
    let P1 : X1 → Type ≔ y ↦ q .A1 y a1 in
    let P2 : Br ((X ↦ X → Type) : Type → Type) X2 P0 P1
      ≔ y ⤇ sym (q .A2) y a2 in
    let u0 : Pair X0 P0 ≔ (q .f0 .trl a0, q .f0 .liftl a0) in
    let u1 : Pair X1 P1 ≔ (q .f1 .trl a1, q .f1 .liftl a1) in
    let v ≔ sym (rel native_replace q w) in
    let z ≔ sym w in
    eq (rel Pair X2 P2 u0 u1) (v .trl.1 a2, v .liftl.1 a2)
      (z .trl.1 a2, z .liftl.1 a2)
  ≔ rfl.

{` Fresh recursion stays on the actual child with both supplied faces. `}
def native_replace_fresh_child (r0 r1 : NativeReplacementBoundary)
  (q : Br NativeReplacementBoundary r0 r1) (w0 : NativeReplacementFibre r0)
  (w1 : NativeReplacementFibre r1) (w : Br NativeReplacementFibre q w0 w1)
  (a0 : r0 .A0) (a1 : r0 .A1) (a2 : r0 .A2 a0 a1) (b0 : r1 .A0)
  (b1 : r1 .A1) (b2 : r1 .A2 b0 b1)
  : let child : NativeReplacementBoundary ≔ (
      A0 ≔ q .A0 a0 b0,
      A1 ≔ q .A1 a1 b1,
      A2 ≔ sym (q .A2) a2 b2,
      f0 ≔ q .f0 .id a0 b0,
      f1 ≔ q .f1 .id a1 b1) in
    let z ≔ sym w .id.1 a2 b2 in
    eq (NativeReplacementFibre child)
      (sym (rel native_replace q w) .id.1 a2 b2) (native_replace child z)
  ≔ rfl.

def native_replace_reversed (r : NativeReplacementBoundary)
  (w : NativeReplacementFibre r)
  : NativeReplacementFibre r
  ≔ identity_replace_reversed (r .A0) (r .A1) (r .A2) (r .f0) (r .f1) w

def native_replace_reversed_present_child (r : NativeReplacementBoundary)
  (w : NativeReplacementFibre r) (a : r .A0) (b : r .A1)
  : eq (isFibrant (r .A2 a b)) (native_replace_reversed r w .id a b)
      (w .id a b)
  ≔ rfl.

def native_replace_reversed_present_right (r : NativeReplacementBoundary)
  (w : NativeReplacementFibre r) (a : r .A0)
  : eq (Pair (r .A1) (y ↦ r .A2 a y))
      (native_replace_reversed r w .trr a,
       native_replace_reversed r w .liftr a) (w .trr a, w .liftr a)
  ≔ rfl.

def native_replace_reversed_fresh_right (r0 r1 : NativeReplacementBoundary)
  (q : Br NativeReplacementBoundary r0 r1) (w0 : NativeReplacementFibre r0)
  (w1 : NativeReplacementFibre r1) (w : Br NativeReplacementFibre q w0 w1)
  (a0 : r0 .A0) (a1 : r0 .A1) (a2 : r0 .A2 a0 a1)
  : let X0 ≔ r1 .A0 in
    let X1 ≔ r1 .A1 in
    let X2 ≔ r1 .A2 in
    let P0 : X0 → Type ≔ y ↦ q .A0 a0 y in
    let P1 : X1 → Type ≔ y ↦ q .A1 a1 y in
    let P2 : Br ((X ↦ X → Type) : Type → Type) X2 P0 P1
      ≔ y ⤇ sym (q .A2) a2 y in
    let u0 : Pair X0 P0 ≔ (q .f0 .trr a0, q .f0 .liftr a0) in
    let u1 : Pair X1 P1 ≔ (q .f1 .trr a1, q .f1 .liftr a1) in
    let v ≔ sym (rel native_replace_reversed q w) in
    let z ≔ sym w in
    eq (rel Pair X2 P2 u0 u1) (v .trr.1 a2, v .liftr.1 a2)
      (z .trr.1 a2, z .liftr.1 a2)
  ≔ rfl.

def native_replace_reversed_present_left (r : NativeReplacementBoundary)
  (w : NativeReplacementFibre r) (a : r .A1)
  : eq (Pair (r .A0) (y ↦ r .A2 y a))
      (native_replace_reversed r w .trl a,
       native_replace_reversed r w .liftl a) (w .trl a, w .liftl a)
  ≔ rfl.

def native_replace_reversed_fresh_left (r0 r1 : NativeReplacementBoundary)
  (q : Br NativeReplacementBoundary r0 r1) (w0 : NativeReplacementFibre r0)
  (w1 : NativeReplacementFibre r1) (w : Br NativeReplacementFibre q w0 w1)
  (a0 : r1 .A0) (a1 : r1 .A1) (a2 : r1 .A2 a0 a1)
  : let X0 ≔ r0 .A0 in
    let X1 ≔ r0 .A1 in
    let X2 ≔ r0 .A2 in
    let P0 : X0 → Type ≔ y ↦ q .A0 y a0 in
    let P1 : X1 → Type ≔ y ↦ q .A1 y a1 in
    let P2 : Br ((X ↦ X → Type) : Type → Type) X2 P0 P1
      ≔ y ⤇ sym (q .A2) y a2 in
    let u0 : Pair X0 P0 ≔ (q .f0 .trl a0, q .f0 .liftl a0) in
    let u1 : Pair X1 P1 ≔ (q .f1 .trl a1, q .f1 .liftl a1) in
    let v ≔ sym (rel native_replace_reversed q w) in
    let z ≔ sym w in
    eq (rel Pair X2 P2 u0 u1) (v .trl.1 a2, v .liftl.1 a2)
      (z .trl.1 a2, z .liftl.1 a2)
  ≔ rfl.

{` Fresh recursion stays on the actual child with both supplied faces. `}
def native_replace_reversed_fresh_child (r0 r1 : NativeReplacementBoundary)
  (q : Br NativeReplacementBoundary r0 r1) (w0 : NativeReplacementFibre r0)
  (w1 : NativeReplacementFibre r1) (w : Br NativeReplacementFibre q w0 w1)
  (a0 : r0 .A0) (a1 : r0 .A1) (a2 : r0 .A2 a0 a1) (b0 : r1 .A0)
  (b1 : r1 .A1) (b2 : r1 .A2 b0 b1)
  : let child : NativeReplacementBoundary ≔ (
      A0 ≔ q .A0 a0 b0,
      A1 ≔ q .A1 a1 b1,
      A2 ≔ sym (q .A2) a2 b2,
      f0 ≔ q .f0 .id a0 b0,
      f1 ≔ q .f1 .id a1 b1) in
    let z ≔ sym w .id.1 a2 b2 in
    eq (NativeReplacementFibre child)
      (sym (rel native_replace_reversed q w) .id.1 a2 b2)
      (native_replace_reversed child z)
  ≔ rfl.

