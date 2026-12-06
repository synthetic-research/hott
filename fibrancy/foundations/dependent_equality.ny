import "outer_fragment"

section outer ≔

  def ap (A B : Type) (f : A → B) (a a' : A) (p : eq A a a')
    : eq B (f a) (f a')
    ≔ match p [ rfl. ↦ rfl. ]

  def tr (A : Type) (P : A → Type) (a a' : A) (p : eq A a a') (u : P a)
    : P a'
    ≔ match p [ rfl. ↦ u ]

end

def eqd (A : Type) (P : A → Type) (a a' : A) (p : eq A a a') (u : P a)
  (v : P a')
  : Type
  ≔ match p [ rfl. ↦ eq (P a) u v ]

{` Dependent conjugation. This compares a lift at a with the lift at a' corrected along e.
No assumption of fibrancy is used. `}
def compare_lift (A B C : Type) (f : A → B) (t : A → C) (R : B → C → Type)
  (H : (a : A) → R (f a) (t a)) (a' a : A) (p : eq A a' a)
  (e : eq B (f a') (f a))
  (coh : eq (eq B (f a') (f a)) (outer.ap A B f a' a p) e)
  : eqd C (R (f a)) (t a) (t a') (outer.ap A C t a a' (eq.inv A a' a p))
      (H a) (outer.tr B (b ↦ R b (t a')) (f a') (f a) e (H a'))
  ≔ match coh, p [ rfl., rfl. ↦ rfl. ]

