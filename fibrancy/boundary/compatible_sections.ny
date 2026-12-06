import "../foundations/outer_fragment"
import "../foundations/dependent_equality"
import "../foundations/contraction"
import "../foundations/bridge_equivalence"
import "../comparison/local_boundary"

def SectionSpec : Type ≔ sig (
  A : Type,
  B : Type,
  e : Eqv A B,
  O : B → Type,
  Code : (a : A) → O (e .to a) → Type,
  c : (a : A) → Contr (Pair (O (e .to a)) (Code a)),
  selected : (b : B) → O b,
  witness : (a : A) → Code a (selected (e .to a)) )

def CompatibleSection (s : SectionSpec) : Type ≔ sig (
  obs : (b : s .B) → s .O b,
  wit : (a : s .A) → s .Code a (obs (s .e .to a)) )

def Tuple (s : SectionSpec) (a : s .A) : Type
  ≔ Pair (s .O (s .e .to a)) (s .Code a)

def compatible_section_tuple (s : SectionSpec) (v : CompatibleSection s)
  (a : s .A)
  : Tuple s a
  ≔ (v .obs (s .e .to a), v .wit a)

def selected_tuple (s : SectionSpec) (a : s .A) : Tuple s a ≔ (
  s .selected (s .e .to a),
  s .witness a)

def tuple_path (s : SectionSpec) (v : CompatibleSection s) (a : s .A)
  : eq (Tuple s a) (compatible_section_tuple s v a) (selected_tuple s a)
  ≔
  let c ≔ s .c a in
  eq.cat (Tuple s a) (compatible_section_tuple s v a) (c .centre)
    (selected_tuple s a) (c .contract (compatible_section_tuple s v a))
    (eq.inv (Tuple s a) (selected_tuple s a) (c .centre)
       (c .contract (selected_tuple s a)))

def path_at_image (s : SectionSpec) (v : CompatibleSection s) (a : s .A)
  : eq (s .O (s .e .to a)) (v .obs (s .e .to a)) (s .selected (s .e .to a))
  ≔ outer.ap (Tuple s a) (s .O (s .e .to a)) (z ↦ z .fst)
      (compatible_section_tuple s v a) (selected_tuple s a)
      (tuple_path s v a)

def path_at (s : SectionSpec) (v : CompatibleSection s) (b : s .B)
  : eq (s .O b) (v .obs b) (s .selected b)
  ≔ outer.tr (s .B) (b ↦ eq (s .O b) (v .obs b) (s .selected b))
      (s .e .to (s .e .fro b)) b (s .e .to_fro b)
      (path_at_image s v (s .e .fro b))

def path_image_law (s : SectionSpec) (v : CompatibleSection s) (a : s .A)
  : eq
      (eq (s .O (s .e .to a)) (v .obs (s .e .to a))
         (s .selected (s .e .to a))) (path_at s v (s .e .to a))
      (path_at_image s v a)
  ≔ image_coherence (s .A) (s .B) (s .e .to)
      (b ↦ eq (s .O b) (v .obs b) (s .selected b)) (path_at_image s v)
      (s .e .fro (s .e .to a)) a (s .e .fro_to a)
      (s .e .to_fro (s .e .to a)) (s .e .to_fro_to a)

def local_cross (s0 s1 : SectionSpec) (s2 : Br SectionSpec s0 s1)
  (v0 : CompatibleSection s0) (v1 : CompatibleSection s1) (b0 : s0 .B)
  (b1 : s1 .B) (b2 : s2 .B b0 b1)
  : s2 .O b2 (v0 .obs b0) (v1 .obs b1)
  ≔ bridge_back (s0 .O b0) (s1 .O b1) (s2 .O b2) (v0 .obs b0)
      (s0 .selected b0) (v1 .obs b1) (s1 .selected b1) (path_at s0 v0 b0)
      (path_at s1 v1 b1) (s2 .selected b2)

def full_cross (s0 s1 : SectionSpec) (s2 : Br SectionSpec s0 s1)
  (v0 : CompatibleSection s0) (v1 : CompatibleSection s1) (a0 : s0 .A)
  (a1 : s1 .A) (a2 : s2 .A a0 a1)
  : (rel Tuple s2 a2) (compatible_section_tuple s0 v0 a0)
      (compatible_section_tuple s1 v1 a1)
  ≔ bridge_back (Tuple s0 a0) (Tuple s1 a1) (rel Tuple s2 a2)
      (compatible_section_tuple s0 v0 a0) (selected_tuple s0 a0)
      (compatible_section_tuple s1 v1 a1) (selected_tuple s1 a1)
      (tuple_path s0 v0 a0) (tuple_path s1 v1 a1)
      (rel selected_tuple s2 a2)

def local_coherence (s0 s1 : SectionSpec) (s2 : Br SectionSpec s0 s1)
  (v0 : CompatibleSection s0) (v1 : CompatibleSection s1) (a0 : s0 .A)
  (a1 : s1 .A) (a2 : s2 .A a0 a1)
  : eq
      (s2 .O (s2 .e .to a2) (v0 .obs (s0 .e .to a0))
         (v1 .obs (s1 .e .to a1)))
      ((full_cross s0 s1 s2 v0 v1 a0 a1 a2) .fst)
      (local_cross s0 s1 s2 v0 v1 (s0 .e .to a0) (s1 .e .to a1)
         (s2 .e .to a2))
  ≔
  let F0 : Type ≔ Tuple s0 a0 in
  let F1 : Type ≔ Tuple s1 a1 in
  let F2 : Br Type F0 F1 ≔ rel Tuple s2 a2 in
  let D0 : Type ≔ s0 .O (s0 .e .to a0) in
  let D1 : Type ≔ s1 .O (s1 .e .to a1) in
  let D2 : Br Type D0 D1 ≔ s2 .O (s2 .e .to a2) in
  let u0 ≔ compatible_section_tuple s0 v0 a0 in
  let u1 ≔ compatible_section_tuple s1 v1 a1 in
  let v0' ≔ selected_tuple s0 a0 in
  let v1' ≔ selected_tuple s1 a1 in
  let v2 ≔ rel selected_tuple s2 a2 in
  let p0 ≔ tuple_path s0 v0 a0 in
  let p1 ≔ tuple_path s1 v1 a1 in
  let q0 ≔ path_at_image s0 v0 a0 in
  let q1 ≔ path_at_image s1 v1 a1 in
  let r0 ≔ path_at s0 v0 (s0 .e .to a0) in
  let r1 ≔ path_at s1 v1 (s1 .e .to a1) in
  let h0 ≔ path_image_law s0 v0 a0 in
  let h1 ≔ path_image_law s1 v1 a1 in
  eq.cat (D2 (u0 .fst) (u1 .fst))
    ((full_cross s0 s1 s2 v0 v1 a0 a1 a2) .fst)
    (bridge_back D0 D1 D2 (u0 .fst) (v0' .fst) (u1 .fst) (v1' .fst) q0 q1
       (v2 .fst))
    (local_cross s0 s1 s2 v0 v1 (s0 .e .to a0) (s1 .e .to a1)
       (s2 .e .to a2))
    (bridge_back_natural F0 F1 D0 D1 F2 D2 (z ↦ z .fst) (z ↦ z .fst)
       (z ⤇ z .fst) u0 v0' u1 v1' p0 p1 v2)
    (bridge_back_repath D0 D1 D2 (u0 .fst) (v0' .fst) (u1 .fst) (v1' .fst)
       q0 r0 q1 r1 (eq.inv (eq D0 (u0 .fst) (v0' .fst)) r0 q0 h0)
       (eq.inv (eq D1 (u1 .fst) (v1' .fst)) r1 q1 h1) (v2 .fst))

def local_cross_lift (s0 s1 : SectionSpec) (s2 : Br SectionSpec s0 s1)
  (v0 : CompatibleSection s0) (v1 : CompatibleSection s1) (a0 : s0 .A)
  (a1 : s1 .A) (a2 : s2 .A a0 a1)
  : s2 .Code a2
      (local_cross s0 s1 s2 v0 v1 (s0 .e .to a0) (s1 .e .to a1)
         (s2 .e .to a2)) (v0 .wit a0) (v1 .wit a1)
  ≔
  let X
    ≔ s2 .O (s2 .e .to a2) (v0 .obs (s0 .e .to a0))
        (v1 .obs (s1 .e .to a1)) in
  let P : X → Type ≔ z ↦ s2 .Code a2 z (v0 .wit a0) (v1 .wit a1) in
  let u ≔ full_cross s0 s1 s2 v0 v1 a0 a1 a2 in
  outer.tr X P (u .fst)
    (local_cross s0 s1 s2 v0 v1 (s0 .e .to a0) (s1 .e .to a1)
       (s2 .e .to a2)) (local_coherence s0 s1 s2 v0 v1 a0 a1 a2) (u .snd)
