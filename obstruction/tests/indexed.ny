import "branch_collision"
import "outer11"
import "tree_collision"
import "hereditary"
import "outer_fragment"

{` M-type specification and correspondence from bisim.ny, with local aliases for
the sum and product type constructors and imported isBisim. One deviation:
𝕄_spec_isBisim keeps the index field b2 .R, which upstream comments out as
unused. That only adds a hypothesis to IndexedBisimulationPrinciple and
IndexedForwardLifting, so the upstream signature implies ours and every
consequence of them below applies to it. `}
def Σ ≔ Pair

def prod (A B : Type) : Type ≔ sig ( fst : A, snd : B )

notation(2) A "×" B ≔ prod A B

def 𝕄_spec : Type ≔ sig (
  R : Type,
  A : R → Type,
  B : (r : R) → A r → Type,
  k : (r : R) (a : A r) → B r a → R )

def 𝕄 (s : 𝕄_spec) (r : s .R) : Type ≔ codata [
| x .recv : s .A r
| x .send : (b : s .B r (x .recv)) → 𝕄 s (s .k r (x .recv) b) ]

def 𝕄_spec_corr (s0 s1 : 𝕄_spec) : Type ≔ sig (
  s2 .R : s0 .R → s1 .R → Type,
  s2 .A : (r0 : s0 .R) (r1 : s1 .R) (r2 : s2 .R r0 r1) → s0 .A r0 →
          s1 .A r1
          → Type,
  s2 .B : (r0 : s0 .R) (r1 : s1 .R) (r2 : s2 .R r0 r1) (a0 : s0 .A r0)
          (a1 : s1 .A r1) (a2 : s2 .A r0 r1 r2 a0 a1) → s0 .B r0 a0 →
          s1 .B r1 a1
          → Type,
  s2 .k : (r0 : s0 .R) (r1 : s1 .R) (r2 : s2 .R r0 r1) (a0 : s0 .A r0)
          (a1 : s1 .A r1) (a2 : s2 .A r0 r1 r2 a0 a1) (b0 : s0 .B r0 a0)
          (b1 : s1 .B r1 a1) (b2 : s2 .B r0 r1 r2 a0 a1 a2 b0 b1)
          → s2 .R (s0 .k r0 a0 b0) (s1 .k r1 a1 b1) )

def corr_𝕄_spec (s0 s1 : 𝕄_spec) (s2 : 𝕄_spec_corr s0 s1) : 𝕄_spec ≔ (
  R ≔ sig (
    r0 : s0 .R,
    r1 : s1 .R,
    r2 : s2 .R r0 r1,
    x0 : 𝕄 s0 r0,
    x1 : 𝕄 s1 r1 ),
  A ≔ r ↦ s2 .A (r .r0) (r .r1) (r .r2) (r .x0 .recv) (r .x1 .recv),
  B ≔ r a2 ↦
    Σ (s0 .B (r .r0) (r .x0 .recv) × s1 .B (r .r1) (r .x1 .recv))
      (b ↦
       s2 .B (r .r0) (r .r1) (r .r2) (r .x0 .recv) (r .x1 .recv) a2 (b .0)
         (b .1)),
  k ≔ r a2 b ↦ (
    r0 ≔ s0 .k (r .r0) (r .x0 .recv) (b .0 .0),
    r1 ≔ s1 .k (r .r1) (r .x1 .recv) (b .0 .1),
    r2 ≔
      s2 .k (r .r0) (r .r1) (r .r2) (r .x0 .recv) (r .x1 .recv) a2
        (b .0 .0) (b .0 .1) (b .1),
    x0 ≔ r .x0 .send (b .0 .0),
    x1 ≔ r .x1 .send (b .0 .1)))

def 𝕄_spec_isBisim (s0 s1 : 𝕄_spec) (s2 : 𝕄_spec_corr s0 s1) : Type ≔ sig (
  b2 .R : isBisim (s0 .R) (s1 .R) (s2 .R),
  b2 .A : (r0 : s0 .R) (r1 : s1 .R) (r2 : s2 .R r0 r1)
          → isBisim (s0 .A r0) (s1 .A r1) (s2 .A r0 r1 r2),
  b2 .B : (r0 : s0 .R) (r1 : s1 .R) (r2 : s2 .R r0 r1) (a0 : s0 .A r0)
          (a1 : s1 .A r1) (a2 : s2 .A r0 r1 r2 a0 a1)
          → isBisim (s0 .B r0 a0) (s1 .B r1 a1) (s2 .B r0 r1 r2 a0 a1 a2) )

{` Type of upstream M_bisim (up to the b2 .R field above), not its unfinished body. `}
def IndexedBisimulationPrinciple : Type
  ≔ (s0 s1 : 𝕄_spec) (s2 : 𝕄_spec_corr s0 s1)
    (sb : 𝕄_spec_isBisim s0 s1 s2) (r0 : s0 .R) (r1 : s1 .R)
    (r2 : s2 .R r0 r1)
    → isBisim (𝕄 s0 r0) (𝕄 s1 r1)
        (x0 x1 ↦ 𝕄 (corr_𝕄_spec s0 s1 s2) (r0, r1, r2, x0, x1))

{` Only a forward comparison is requested; no selected transport or higher fields. `}
def IndexedForwardLifting : Type
  ≔ (s0 s1 : 𝕄_spec) (s2 : 𝕄_spec_corr s0 s1)
    (sb : 𝕄_spec_isBisim s0 s1 s2) (r0 : s0 .R) (r1 : s1 .R)
    (r2 : s2 .R r0 r1) (x : 𝕄 s0 r0)
    → Pair (𝕄 s1 r1) (y ↦ 𝕄 (corr_𝕄_spec s0 s1 s2) (r0, r1, r2, x, y))

def forward_lifting_from_bisimulation
  (claim : IndexedBisimulationPrinciple)
  : IndexedForwardLifting
  ≔ s0 s1 s2 sb r0 r1 r2 x ↦
  let beta ≔ claim s0 s1 s2 sb r0 r1 r2 in
  (beta .trr x, beta .liftr x)

def I : Type ≔ sig ()

def hereditary_i : Hereditary I ≔ hereditary_from_contr I ((), z ↦ rfl.)

def ibisim : isBisim I I (a b ↦ I)
  ≔ all_bisim I I (a b ↦ I) hereditary_i hereditary_i (a b ↦ hereditary_i)

def plain (A B : Type) : 𝕄_spec ≔ (
  R ≔ I,
  A ≔ _ ↦ A,
  B ≔ _ _ ↦ B,
  k ≔ _ _ _ ↦ ())

def plain_corr (B C : Type) (S : B → C → Type)
  : 𝕄_spec_corr (plain B B) (plain B C)
  ≔ (
  R ≔ _ _ ↦ I,
  A ≔ _ _ _ a b ↦ eq B b a,
  B ≔ _ _ _ _ _ _ b c ↦ S b c,
  k ≔ _ _ _ _ _ _ _ _ _ ↦ ())

def plain_bisim (B C : Type) (S : B → C → Type) (sb : isBisim B C S)
  : 𝕄_spec_isBisim (plain B B) (plain B C) (plain_corr B C S)
  ≔ (R ≔ ibisim, A ≔ _ _ _ ↦ diagonal_bisim B, B ≔ _ _ _ _ _ _ ↦ sb)

def constant_m (B : Type) (b : B) : 𝕄 (plain B B) () ≔ [
| .recv ↦ b
| .send ↦ c ↦ constant_m B b]

def expose_m (B : Type) (b : B) : 𝕄 (plain B B) () ≔ [
| .recv ↦ b
| .send ↦ c ↦ constant_m B c]

def forward_collision (claim : IndexedForwardLifting) (B C : Type)
  (S : B → C → Type) (sb : isBisim B C S) (b b' : B) (c : C) (r : S b c)
  (r' : S b' c)
  : eq B b b'
  ≔
  let z
    ≔ claim (plain B B) (plain B C) (plain_corr B C S)
        (plain_bisim B C S sb) () () () (expose_m B b) in
  branch_collision B C S (d ↦ z .fst .send d .recv)
    (u v q ↦ z .snd .send ((u, v), q) .recv) b b' c r r'

def indexed_collision (claim : IndexedBisimulationPrinciple) (B C : Type)
  (S : B → C → Type) (sb : isBisim B C S) (b b' : B) (c : C) (r : S b c)
  (r' : S b' c)
  : eq B b b'
  ≔ forward_collision (forward_lifting_from_bisimulation claim) B C S sb b
      b' c r r'

{` Reverse lifting with strict labels in C rather than B. `}
def right_corr_diag (B C : Type) (S : B → C → Type)
  : 𝕄_spec_corr (plain C B) (plain C C)
  ≔ (
  R ≔ _ _ ↦ I,
  A ≔ _ _ _ a b ↦ eq C b a,
  B ≔ _ _ _ _ _ _ b c ↦ S b c,
  k ≔ _ _ _ _ _ _ _ _ _ ↦ ())

def right_bisim (B C : Type) (S : B → C → Type) (sb : isBisim B C S)
  : 𝕄_spec_isBisim (plain C B) (plain C C) (right_corr_diag B C S)
  ≔ (R ≔ ibisim, A ≔ _ _ _ ↦ diagonal_bisim C, B ≔ _ _ _ _ _ _ ↦ sb)

def indexed_collision_right (claim : IndexedBisimulationPrinciple)
  (B C : Type) (S : B → C → Type) (sb : isBisim B C S) (b : B) (c c' : C)
  (r : S b c) (r' : S b c')
  : eq C c c'
  ≔
  let beta
    ≔ claim (plain C B) (plain C C) (right_corr_diag B C S)
        (right_bisim B C S sb) () () () in
  let y ≔ expose_m C c in
  let x ≔ beta .trl y in
  let w ≔ beta .liftl y in
  branch_collision C B (u v ↦ S v u) (d ↦ x .send d .recv)
    (u v q ↦ eq.inv C u (x .send v .recv) (w .send ((v, u), q) .recv)) c c'
    b r r'

def OuterInverse (B C : Type) (f : B → C) (g : C → B) : Type ≔ sig (
  gf : (b : B) → eq B (g (f b)) b,
  fg : (c : C) → eq C (f (g c)) c )

def collapse_bisim (claim : IndexedBisimulationPrinciple) (B C : Type)
  (S : B → C → Type) (sb : isBisim B C S)
  : OuterInverse B C (sb .trr) (sb .trl)
  ≔ (
  gf ≔ b ↦
    indexed_collision claim B C S sb (sb .trl (sb .trr b)) b (sb .trr b)
      (sb .liftl (sb .trr b)) (sb .liftr b),
  fg ≔ c ↦
    indexed_collision_right claim B C S sb (sb .trl c)
      (sb .trr (sb .trl c)) c (sb .liftr (sb .trl c)) (sb .liftl c))

def contr_from_hereditary (claim : IndexedBisimulationPrinciple) (A : Type)
  (ta : Hereditary A)
  : Contr A
  ≔
  let beta
    ≔ all_bisim A I (a b ↦ I) ta hereditary_i (a b ↦ hereditary_i) in
  (centre ≔ ta .centre,
   contract ≔ a ↦
     indexed_collision claim A I (a b ↦ I) beta a (ta .centre) () () ())

{` The claimed theorem would force the support to be the graph of its forward map. No witness uniqueness is asserted. `}
def support_to_graph (claim : IndexedBisimulationPrinciple) (B C : Type)
  (S : B → C → Type) (sb : isBisim B C S) (b : B) (c : C) (r : S b c)
  : eq C (sb .trr b) c
  ≔ indexed_collision_right claim B C S sb b (sb .trr b) c (sb .liftr b) r

def graph_to_support (B C : Type) (S : B → C → Type) (sb : isBisim B C S)
  (b : B) (c : C) (p : eq C (sb .trr b) c)
  : S b c
  ≔ match p [ rfl. ↦ sb .liftr b ]
