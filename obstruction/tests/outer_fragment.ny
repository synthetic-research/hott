section eq ≔

  def eq (A : Type) (a : A) : A → Type ≔ data [ rfl. : eq A a a ]

  def cat (A : Type) (x y z : A) (u : eq A x y) (v : eq A y z)
    : eq A x z
    ≔ match v [ rfl. ↦ u ]

  def inv (A : Type) (x y : A) (a2 : eq A x y) : eq A y x
    ≔ match a2 [ rfl. ↦ rfl. ]

end

def eq ≔ eq.eq
