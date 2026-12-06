import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "compatible_sections"
import "../comparison/backward_specs"

def PairCode (X : Type) (P : X → Type) (u v : Pair X P) : Type
  ≔ Pair (eq X (u .fst) (v .fst))
      (p ↦ eqd X P (u .fst) (v .fst) p (u .snd) (v .snd))

def pair_encode (X : Type) (P : X → Type) (u v : Pair X P)
  (p : eq (Pair X P) u v)
  : PairCode X P u v
  ≔ match p [ rfl. ↦ (rfl., rfl.) ]

def pair_decode_at (X : Type) (P : X → Type) (x y : X) (u : P x) (v : P y)
  (p : eq X x y) (q : eqd X P x y p u v)
  : eq (Pair X P) (x, u) (y, v)
  ≔ match p, q [ rfl., rfl. ↦ rfl. ]

def pair_decode (X : Type) (P : X → Type) (u v : Pair X P)
  (p : eq X (u .fst) (v .fst))
  (q : eqd X P (u .fst) (v .fst) p (u .snd) (v .snd))
  : eq (Pair X P) u v
  ≔ pair_decode_at X P (u .fst) (v .fst) (u .snd) (v .snd) p q

def pair_round (X : Type) (P : X → Type) (u v : Pair X P)
  (p : eq (Pair X P) u v)
  : eq (eq (Pair X P) u v)
      (pair_decode X P u v (pair_encode X P u v p .fst)
         (pair_encode X P u v p .snd)) p
  ≔ match p [ rfl. ↦ rfl. ]

def fibre_round (D X : Type) (P : X → Type) (f : D → Pair X P)
  (v : Pair X P) (z : Fibre D (Pair X P) f v)
  : eq (Fibre D (Pair X P) f v)
      (z .fst,
       pair_decode X P (f (z .fst)) v
         (pair_encode X P (f (z .fst)) v (z .snd) .fst)
         (pair_encode X P (f (z .fst)) v (z .snd) .snd)) z
  ≔ outer.ap (eq (Pair X P) (f (z .fst)) v) (Fibre D (Pair X P) f v)
      (p ↦ (z .fst, p))
      (pair_decode X P (f (z .fst)) v
         (pair_encode X P (f (z .fst)) v (z .snd) .fst)
         (pair_encode X P (f (z .fst)) v (z .snd) .snd)) (z .snd)
      (pair_round X P (f (z .fst)) v (z .snd))

{` A dependent sum of equivalences, with a specified forward map. `}
def sigma_eqv (X Y : Type) (P : X → Type) (Q : Y → Type) (e : Eqv X Y)
  (F : (x : X) → Eqv (P x) (Q (e .to x)))
  : Eqv (Pair X P) (Pair Y Q)
  ≔
  let D ≔ Pair X P in
  let E ≔ Pair Y Q in
  let f : D → E ≔ z ↦ (e .to (z .fst), F (z .fst) .to (z .snd)) in
  from_fibre D E f
    (v ↦
     let R ≔ ReverseFibre X Y P Q e F (v .fst) (v .snd) in
     let S ≔ Fibre D E f v in
     retract_contr R S
       (z ↦
        (z .fst,
         pair_decode Y Q (f (z .fst)) v (z .snd .fst) (z .snd .snd)))
       (z ↦ (z .fst, pair_encode Y Q (f (z .fst)) v (z .snd)))
       (fibre_round D Y Q f v)
       (reverse_fibre_contr X Y P Q e F (v .fst) (v .snd)))

def Inputs (A0 A1 : Type) (A2 : Br Type A0 A1) : Type
  ≔ Pair (Pair A0 (a ↦ A1)) (z ↦ A2 (z .fst) (z .snd))

def input_eqv (A0 A1 B0 B1 : Type) (A2 : Br Type A0 A1)
  (B2 : Br Type B0 B1) (e0 : Eqv A0 B0) (e1 : Eqv A1 B1)
  (e2 : Br Eqv A2 B2 e0 e1)
  : Eqv (Inputs A0 A1 A2) (Inputs B0 B1 B2)
  ≔ sigma_eqv (Pair A0 (a ↦ A1)) (Pair B0 (b ↦ B1))
      (z ↦ A2 (z .fst) (z .snd)) (z ↦ B2 (z .fst) (z .snd))
      (sigma_eqv A0 B0 (a ↦ A1) (b ↦ B1) e0 (a ↦ e1))
      (z ↦ point_eqv A0 A1 B0 B1 A2 B2 e0 e1 e2 (z .fst) (z .snd))

def bridge_spec (s0 s1 : LocalSpec) (s2 : Br LocalSpec s0 s1)
  (v0 : Actual s0) (v1 : Actual s1)
  : LocalSpec
  ≔ (
  A ≔ Inputs (s0 .A) (s1 .A) (s2 .A),
  B ≔ Inputs (s0 .B) (s1 .B) (s2 .B),
  e ≔
    input_eqv (s0 .A) (s1 .A) (s0 .B) (s1 .B) (s2 .A) (s2 .B) (s0 .e)
      (s1 .e) (s2 .e),
  O ≔ b ↦ s2 .O (b .snd) (v0 .obs (b .fst .fst)) (v1 .obs (b .fst .snd)),
  Code ≔ a z ↦
    s2 .Code (a .snd) z (v0 .wit (a .fst .fst)) (v1 .wit (a .fst .snd)),
  c ≔ a ↦
    contr_pair_bridge (s0 .O (s0 .e .to (a .fst .fst)))
      (s1 .O (s1 .e .to (a .fst .snd))) (s2 .O (s2 .e .to (a .snd)))
      (s0 .Code (a .fst .fst)) (s1 .Code (a .fst .snd)) (s2 .Code (a .snd))
      (s0 .c (a .fst .fst)) (s1 .c (a .fst .snd)) (s2 .c (a .snd))
      (v0 .obs (s0 .e .to (a .fst .fst)))
      (v1 .obs (s1 .e .to (a .fst .snd))) (v0 .wit (a .fst .fst))
      (v1 .wit (a .fst .snd)),
  selected ≔ b ↦
    local_cross s0 s1 s2 v0 v1 (b .fst .fst) (b .fst .snd) (b .snd),
  witness ≔ a ↦
    local_cross_lift s0 s1 s2 v0 v1 (a .fst .fst) (a .fst .snd) (a .snd))

def pack_actual (s0 s1 : LocalSpec) (s2 : Br LocalSpec s0 s1)
  (v0 : Actual s0) (v1 : Actual s1) (v2 : Br Actual s2 v0 v1)
  : Actual (bridge_spec s0 s1 s2 v0 v1)
  ≔ (obs ≔ b ↦ v2 .obs (b .snd), wit ≔ a ↦ v2 .wit (a .snd))

def unpack_actual (s0 s1 : LocalSpec) (s2 : Br LocalSpec s0 s1)
  (v0 : Actual s0) (v1 : Actual s1)
  (u : Actual (bridge_spec s0 s1 s2 v0 v1))
  : Br Actual s2 v0 v1
  ≔ (
  obs ≔ b ⤇ u .obs ((b.0, b.1), b.2),
  wit ≔ a ⤇ u .wit ((a.0, a.1), a.2))

def actual_bridge_eqv (s0 s1 : LocalSpec) (s2 : Br LocalSpec s0 s1)
  (v0 : Actual s0) (v1 : Actual s1)
  : Eqv (Actual (bridge_spec s0 s1 s2 v0 v1)) (Br Actual s2 v0 v1)
  ≔ (
  to ≔ unpack_actual s0 s1 s2 v0 v1,
  fro ≔ pack_actual s0 s1 s2 v0 v1,
  fro_to ≔ u ↦ rfl.,
  to_fro ≔ v ↦ rfl.,
  to_fro_to ≔ u ↦ rfl.)

{` Compose equivalences without any extensionality. `}
def compose_eqv (A B C : Type) (e : Eqv A B) (d : Eqv B C) : Eqv A C ≔
  let f : A → C ≔ a ↦ d .to (e .to a) in
  from_fibre A C f
    (c ↦
     let X ≔ Fibre B C (d .to) c in
     let P : X → Type ≔ z ↦ Fibre A B (e .to) (z .fst) in
     let Y ≔ Pair X P in
     let Z ≔ Fibre A C f c in
     retract_contr Y Z
       (z ↦
        (z .snd .fst,
         eq.cat C (f (z .snd .fst)) (d .to (z .fst .fst)) c
           (outer.ap B C (d .to) (e .to (z .snd .fst)) (z .fst .fst)
              (z .snd .snd)) (z .fst .snd)))
       (z ↦ ((e .to (z .fst), z .snd), (z .fst, rfl.)))
       (z ↦
        outer.ap (eq C (f (z .fst)) c) Z (p ↦ (z .fst, p))
          (eq.cat C (f (z .fst)) (f (z .fst)) c rfl. (z .snd)) (z .snd)
          (cat_left C (f (z .fst)) c (z .snd)))
       (sigma_contr X P (eqv_fibre B C d c) (z ↦ eqv_fibre A B e (z .fst))))

def Total (A : Type) : Type ≔ codata [
| x .centre : A
| x .id.p : (a0 : A.0) (a1 : A.1) → Total (A.2 a0 a1) ]

def selected_actual (s : LocalSpec) : Actual s ≔ (
  obs ≔ s .selected,
  wit ≔ s .witness)

{` Keep the outer equivalence in the corecursive state rather than apply
a transport to the result of the recursive call. `}
def total_actual_over (s : LocalSpec) (X : Type) (e : Eqv (Actual s) X)
  : Total X
  ≔ [
| .centre ↦ e .to (selected_actual s)
| .id.p ↦ x0 x1 ↦
    total_actual_over (bridge_spec s.0 s.1 s.2 (e.0 .fro x0) (e.1 .fro x1))
      (X.2 x0 x1)
      (compose_eqv
         (Actual (bridge_spec s.0 s.1 s.2 (e.0 .fro x0) (e.1 .fro x1)))
         (Br Actual s.2 (e.0 .fro x0) (e.1 .fro x1)) (X.2 x0 x1)
         (actual_bridge_eqv s.0 s.1 s.2 (e.0 .fro x0) (e.1 .fro x1))
         (next (Actual s.0) (Actual s.1) (rel Actual s.2) X.0 X.1 X.2 e.0
            e.1 e.2 x0 x1))]

def total_actual (s : LocalSpec) : Total (Actual s)
  ≔ total_actual_over s (Actual s) (id_eqv (Actual s))

{` The family-level form, over genuinely nondegenerate specification bridges. `}
def total_actual_bridge (s0 s1 : LocalSpec) (s2 : Br LocalSpec s0 s1)
  (v0 : Actual s0) (v1 : Actual s1)
  : Total (Br Actual s2 v0 v1)
  ≔ total_actual_over (bridge_spec s0 s1 s2 v0 v1) (Br Actual s2 v0 v1)
      (actual_bridge_eqv s0 s1 s2 v0 v1)

def total_actual_bridge_by_rel (s0 s1 : LocalSpec)
  (s2 : Br LocalSpec s0 s1) (v0 : Actual s0) (v1 : Actual s1)
  : Total (Br Actual s2 v0 v1)
  ≔ (rel total_actual s2) .id v0 v1

{` An arbitrary nondegenerate square: the four edge observations are
independent inputs, with only their prescribed corners shared. `}
def square_actual (s00 s01 s10 s11 : LocalSpec)
  (s02 : Br LocalSpec s00 s01) (s12 : Br LocalSpec s10 s11)
  (s20 : Br LocalSpec s00 s10) (s21 : Br LocalSpec s01 s11)
  (s22 : Br (Br LocalSpec) s02 s12 s20 s21) (v00 : Actual s00)
  (v01 : Actual s01) (v10 : Actual s10) (v11 : Actual s11)
  (v02 : Br Actual s02 v00 v01) (v12 : Br Actual s12 v10 v11)
  (v20 : Br Actual s20 v00 v10) (v21 : Br Actual s21 v01 v11)
  : Total (Actual⁽ᵖᵖ⁾ s22 v02 v12 v20 v21)
  ≔ (rel total_actual_bridge_by_rel s02 s12 s22 v02 v12) .id v20 v21
