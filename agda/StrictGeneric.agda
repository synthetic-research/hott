{-# OPTIONS --cubical --safe #-}
module StrictGeneric where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
-- Intentional conversion probe. Rejection is a meaningful outcome.
strict-beta : ∀ {ℓ} {A B : Type ℓ} (e : A ≃ B) (x : A)
            → transport (ua e) x ≡ equivFun e x
strict-beta e x = refl
