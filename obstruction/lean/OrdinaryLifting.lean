import Init

set_option autoImplicit false

/-! Independent finite-word fragment. No Mathlib, classical choice or
native higher-codata operations. Path is a type-valued inductive family;
the relation witnesses and the returned lift/factor data remain in Type. -/

namespace OrdinaryLifting

universe u v w

inductive Path {A : Type u} (a : A) : A → Type u where
  | refl : Path a a

namespace Path

def inv {A : Type u} {a b : A} (p : Path a b) : Path b a := by
  cases p
  exact .refl

def trans {A : Type u} {a b c : A}
    (p : Path a b) (q : Path b c) : Path a c := by
  cases p
  exact q

def ap {A : Type u} {D : Type v} (f : A → D)
    {a b : A} (p : Path a b) : Path (f a) (f b) := by
  cases p
  exact .refl

def cons {A : Type u} {a b : A} {xs ys : List A}
    (p : Path a b) (q : Path xs ys) : Path (a :: xs) (b :: ys) := by
  cases p
  cases q
  exact .refl

end Path

def Tree (A : Type u) (D : Type v) := List D → A

def Edge {B : Type u} {C : Type v} (R : B → C → Type w) :=
  Σ b : B, Σ c : C, R b c

def src {B : Type u} {C : Type v} {R : B → C → Type w}
    (e : Edge R) : B := e.1

def tgt {B : Type u} {C : Type v} {R : B → C → Type w}
    (e : Edge R) : C := e.2.1

def Compare {B : Type u} {C : Type v} (R : B → C → Type w)
    (x : Tree B B) (y : Tree B C) :=
  (es : List (Edge R)) → Path (x (es.map src)) (y (es.map tgt))

def Lift {B : Type u} {C : Type v} (R : B → C → Type w) :=
  (x : Tree B B) → Σ y : Tree B C, Compare R x y

def Factor {B : Type u} {C : Type v} (R : B → C → Type w) :=
  Σ s : C → B, (b : B) → (c : C) → R b c → Path (s c) b

def expose {B : Type u} (b0 : B) : Tree B B
  | [] => b0
  | b :: _ => b

def liftToFactor {B : Type u} {C : Type v} {R : B → C → Type w}
    (b0 : B) (lift : Lift R) : Factor R := by
  let y := lift (expose b0)
  refine ⟨fun c => y.1 [c], ?_⟩
  intro b c r
  exact Path.inv (y.2 [⟨b, ⟨c, r⟩⟩])

def mapPath {B : Type u} {C : Type v} {R : B → C → Type w}
    (s : C → B) (h : (b : B) → (c : C) → R b c → Path (s c) b)
    (es : List (Edge R)) :
    Path (es.map src) ((es.map tgt).map s) := by
  induction es with
  | nil => exact .refl
  | cons e es ih =>
    exact Path.cons (Path.inv (h e.1 e.2.1 e.2.2)) ih

def factorToLift {B : Type u} {C : Type v} {R : B → C → Type w}
    (f : Factor R) : Lift R := by
  intro x
  refine ⟨fun cs => x (cs.map f.1), ?_⟩
  intro es
  exact Path.ap x (mapPath f.1 f.2 es)

def liftToConditionalFactor {B : Type u} {C : Type v}
    {R : B → C → Type w} (lift : Lift R) : B → Factor R :=
  fun b => liftToFactor b lift

def conditionalFactorToLift {B : Type u} {C : Type v}
    {R : B → C → Type w} (f : B → Factor R) : Lift R :=
  fun x => factorToLift (f (x [])) x

def Unique {B : Type u} {C : Type v} (R : B → C → Type w) :=
  (b b' : B) → (c : C) → R b c → R b' c → Path b b'

def liftToUnique {B : Type u} {C : Type v} {R : B → C → Type w}
    (lift : Lift R) : Unique R := by
  intro b b' c r r'
  let f := liftToFactor b lift
  exact Path.trans (Path.inv (f.2 b c r)) (f.2 b' c r')

def uniqueToFactor {B : Type u} {C : Type v} {R : B → C → Type w}
    (s : C → B) (witness : (c : C) → R (s c) c)
    (h : Unique R) : Factor R :=
  ⟨s, fun b c r => h (s c) b c (witness c) r⟩

def uniqueToLift {B : Type u} {C : Type v} {R : B → C → Type w}
    (s : C → B) (witness : (c : C) → R (s c) c)
    (h : Unique R) : Lift R :=
  factorToLift (uniqueToFactor s witness h)

def emptyRel (_ : Empty) (_ : Unit) : Type := Unit

def emptyLift : Lift emptyRel :=
  fun x => Empty.elim (x [])

def emptyFactorImpossible (f : Factor emptyRel) : False :=
  Empty.elim (f.1 ())

/- Example 2.2: terminal ordinary indices/branches, Boolean related-index
witness and branch witness. Trees are streams because the branch type
is Unit. A related word is a finite list of Boolean branch witnesses. -/

def toggle (a u : Bool) : Bool :=
  if u then !a else a

def toggleInvolutive (a u : Bool) : Path (toggle (toggle a u) u) a := by
  cases a <;> cases u <;> exact .refl

def LabelRel (u a b : Bool) := Path (toggle a u) b

def labelForward (u a : Bool) : Σ b : Bool, LabelRel u a b :=
  ⟨toggle a u, .refl⟩

def labelBackward (u b : Bool) : Σ a : Bool, LabelRel u a b :=
  ⟨toggle b u, toggleInvolutive b u⟩

def BranchRel (_ _ : Unit) : Type := Bool

def branchForward (b : Unit) : Σ c : Unit, BranchRel b c :=
  ⟨(), false⟩

def branchBackward (c : Unit) : Σ b : Unit, BranchRel b c :=
  ⟨(), false⟩

def unitUnique (a b : Unit) : Path a b := by
  cases a
  cases b
  exact .refl

def falseTrueImpossible (p : Path false true) : False := by
  cases p

def nextIndex (_u : Bool) (r : Bool) : Bool := r

def indexAfter (u : Bool) : List Bool → Bool
  | [] => u
  | r :: rs => indexAfter (nextIndex u r) rs

def Stream := Nat → Bool

def IndexedCompare (u : Bool) (x y : Stream) :=
  (rs : List Bool) → LabelRel (indexAfter u rs) (x rs.length) (y rs.length)

def zeroStream : Stream := fun _ => false

def witnessCollision (y : Stream)
    (h : IndexedCompare false zeroStream y) : False := by
  have p : Path false (y 1) := h [false]
  have q : Path true (y 1) := h [true]
  exact falseTrueImpossible (Path.trans p (Path.inv q))

def indexedForwardImpossible
    (lift : (x : Stream) → Σ y : Stream, IndexedCompare false x y) : False :=
  witnessCollision (lift zeroStream).1 (lift zeroStream).2

#print axioms liftToFactor
#print axioms factorToLift
#print axioms liftToConditionalFactor
#print axioms conditionalFactorToLift
#print axioms liftToUnique
#print axioms uniqueToLift
#print axioms emptyLift
#print axioms emptyFactorImpossible
#print axioms toggleInvolutive
#print axioms labelForward
#print axioms labelBackward
#print axioms branchForward
#print axioms branchBackward
#print axioms unitUnique
#print axioms indexedForwardImpossible

end OrdinaryLifting
