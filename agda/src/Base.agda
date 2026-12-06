{-# OPTIONS --cubical --guardedness #-}

--------------------------------------------------------------------------------
-- Base.agda: Fibrant Universe Foundations & Premouse Signatures
-- Part of the 2LTT Fibrant Homotopy Layer (Woodin-Mouse).
--
-- Models the fibrant reasoning space where discrete premouse indices embed into
-- homotopy types and h-level coherence (isSet) bridges strict/fibrant strata.
--------------------------------------------------------------------------------

module Base where

open import Cubical.Foundations.Prelude public
open import Cubical.Data.Nat public

-- Fibrant projection of a discrete Fine-Structural Premouse
record FibrantPremouse : Type₀ where
  constructor mkPremouse
  field
    criticalKappa : ℕ
    projectumRank : ℕ

-- Every homotopy path between FibrantPremouse states preserves criticalKappa
path-preserves-kappa : {M N : FibrantPremouse}
                     → M ≡ N
                     → FibrantPremouse.criticalKappa M ≡ FibrantPremouse.criticalKappa N
path-preserves-kappa = cong FibrantPremouse.criticalKappa

-- Discrete premouse projections form an h-set (Uniqueness of Identity Paths):
-- proved constructively via cubical interval squares and isSetℕ.
isSetFibrantPremouse : isSet FibrantPremouse
isSetFibrantPremouse x y p q i j =
  mkPremouse
    (isSetℕ (FibrantPremouse.criticalKappa x) (FibrantPremouse.criticalKappa y)
            (cong FibrantPremouse.criticalKappa p) (cong FibrantPremouse.criticalKappa q) i j)
    (isSetℕ (FibrantPremouse.projectumRank x) (FibrantPremouse.projectumRank y)
            (cong FibrantPremouse.projectumRank p) (cong FibrantPremouse.projectumRank q) i j)
