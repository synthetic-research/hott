{-# OPTIONS --cubical --safe #-}
module Benchmark where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool

-- General propositional computation, not a judgmental conversion test.
generic-beta : ∀ {ℓ} {A B : Type ℓ} (e : A ≃ B) (x : A)
             → transport (ua e) x ≡ equivFun e x
generic-beta = uaβ

swap-false : transport (ua notEquiv) false ≡ true
swap-false = uaβ notEquiv false

swap-true : transport (ua notEquiv) true ≡ false
swap-true = uaβ notEquiv true
