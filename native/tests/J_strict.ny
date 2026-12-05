import "J_core"

def J_strict (A : Type) (a : A) (P : (y : A) → Id A a y → Type)
  (pa : P a (refl a)) : Id (P a (refl a)) pa (J A a P pa a (refl a))
  ≔ refl pa
