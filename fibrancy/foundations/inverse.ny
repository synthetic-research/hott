import "outer_fragment"
import "dependent_equality"
import "bridge_equivalence"
import "contraction"

def ap_comp (A B C : Type) (f : A → B) (g : B → C) (x y : A) (p : eq A x y)
  : eq (eq C (g (f x)) (g (f y)))
      (outer.ap B C g (f x) (f y) (outer.ap A B f x y p))
      (outer.ap A C (a ↦ g (f a)) x y p)
  ≔ match p [ rfl. ↦ rfl. ]

def natural (A : Type) (h : A → A) (eta : (a : A) → eq A (h a) a) (x y : A)
  (p : eq A x y)
  : eq (eq A (h x) y)
      (eq.cat A (h x) (h y) y (outer.ap A A h x y p) (eta y))
      (eq.cat A (h x) x y (eta x) p)
  ≔ match p [ rfl. ↦ cat_left A (h x) x (eta x) ]

def cancel_right (A : Type) (x y z : A) (p q : eq A x y) (r : eq A y z)
  (h : eq (eq A x z) (eq.cat A x y z p r) (eq.cat A x y z q r))
  : eq (eq A x y) p q
  ≔ match r [ rfl. ↦ h ]

def cancel_left (A : Type) (x y z : A) (r : eq A x y) (p q : eq A y z)
  (h : eq (eq A x z) (eq.cat A x y z r p) (eq.cat A x y z r q))
  : eq (eq A y z) p q
  ≔ match r [
| rfl. ↦
    eq.cat (eq A x z) p (eq.cat A x x z rfl. p) q
      (eq.inv (eq A x z) (eq.cat A x x z rfl. p) p (cat_left A x z p))
      (eq.cat (eq A x z) (eq.cat A x x z rfl. p) (eq.cat A x x z rfl. q) q
         h (cat_left A x z q))]

def ap_inject (A B : Type) (f : A → B) (g : B → A)
  (eta : (a : A) → eq A (g (f a)) a) (x y : A) (p q : eq A x y)
  (h : eq (eq B (f x) (f y)) (outer.ap A B f x y p) (outer.ap A B f x y q))
  : eq (eq A x y) p q
  ≔
  let T ≔ eq A (g (f x)) (g (f y)) in
  let P ≔ outer.ap A A (a ↦ g (f a)) x y p in
  let Q ≔ outer.ap A A (a ↦ g (f a)) x y q in
  let pp ≔ outer.ap B A g (f x) (f y) (outer.ap A B f x y p) in
  let qq ≔ outer.ap B A g (f x) (f y) (outer.ap A B f x y q) in
  let hpq
    ≔ eq.cat T P pp Q (eq.inv T pp P (ap_comp A B A f g x y p))
        (eq.cat T pp qq Q
           (outer.ap (eq B (f x) (f y)) T (outer.ap B A g (f x) (f y))
              (outer.ap A B f x y p) (outer.ap A B f x y q) h)
           (ap_comp A B A f g x y q)) in
  let U ≔ eq A (g (f x)) y in
  let l ≔ eq.cat A (g (f x)) x y (eta x) p in
  let r ≔ eq.cat A (g (f x)) x y (eta x) q in
  let l' ≔ eq.cat A (g (f x)) (g (f y)) y P (eta y) in
  let r' ≔ eq.cat A (g (f x)) (g (f y)) y Q (eta y) in
  cancel_left A (g (f x)) x y (eta x) p q
    (eq.cat U l l' r (eq.inv U l' l (natural A (a ↦ g (f a)) eta x y p))
       (eq.cat U l' r' r
          (outer.ap T U (s ↦ eq.cat A (g (f x)) (g (f y)) y s (eta y)) P Q
             hpq) (natural A (a ↦ g (f a)) eta x y q)))

def reverse_triangle (A B : Type) (e : Eqv A B) (b : B)
  : eq (eq A (e .fro (e .to (e .fro b))) (e .fro b))
      (outer.ap B A (e .fro) (e .to (e .fro b)) b (e .to_fro b))
      (e .fro_to (e .fro b))
  ≔
  let f ≔ e .to in
  let g ≔ e .fro in
  let x ≔ f (g b) in
  let p ≔ e .to_fro b in
  let T ≔ eq B (f (g x)) x in
  let u ≔ outer.ap A B f (g x) (g b) (outer.ap B A g x b p) in
  let v ≔ outer.ap B B (z ↦ f (g z)) x b p in
  let w ≔ e .to_fro x in
  let t ≔ outer.ap A B f (g x) (g b) (e .fro_to (g b)) in
  ap_inject A B f g (e .fro_to) (g x) (g b) (outer.ap B A g x b p)
    (e .fro_to (g b))
    (eq.cat T u v t (ap_comp B A B g f x b p)
       (eq.cat T v w t
          (cancel_right B (f (g x)) x b v w p
             (natural B (z ↦ f (g z)) (e .to_fro) x b p))
          (eq.inv T t w (e .to_fro_to (g b)))))

def inverse_eqv (A B : Type) (e : Eqv A B) : Eqv B A ≔ (
  to ≔ e .fro,
  fro ≔ e .to,
  fro_to ≔ e .to_fro,
  to_fro ≔ e .fro_to,
  to_fro_to ≔ reverse_triangle A B e)
