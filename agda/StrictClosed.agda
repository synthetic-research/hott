{-# OPTIONS --cubical --safe #-}
module StrictClosed where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool
-- Separate closed conversion probe; do not infer its result from generic failure.
strict-false : transport (ua notEquiv) false ≡ true
strict-false = refl
strict-true : transport (ua notEquiv) true ≡ false
strict-true = refl
