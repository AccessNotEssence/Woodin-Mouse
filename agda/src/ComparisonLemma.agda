{-# OPTIONS --cubical --guardedness #-}

--------------------------------------------------------------------------------
-- ComparisonLemma.agda: Higher-Dimensional Co-Iteration Filler & Convergence
-- Part of the 2LTT Fibrant Homotopy Layer (Woodin-Mouse).
--
-- Distinguishes two strata of branch comparison in Cubical Type Theory:
-- 1. Discrete FibrantPremouse states (ℕ × ℕ): convergence of arbitrary parallel
--    paths is 100% machine-checked via `isSetFibrantPremouse` (no postulate).
-- 2. Unbounded TransfinitePremouse ∞-groupoid: higher homotopy coherence across
--    untruncated transfinite iteration trees is isolated as an explicit postulate.
--------------------------------------------------------------------------------

module ComparisonLemma where

open import Base
open import HomotopyPath

-- A 2-dimensional homotopy disk (Square) reconciling two divergent paths
-- between an initial state M₀ and a converged state M_lim.
ComparisonSquare : {A : Type₀} {M₀ M_lim : A}
                 → (branch₁ branch₂ : M₀ ≡ M_lim)
                 → Type₀
ComparisonSquare branch₁ branch₂ = branch₁ ≡ branch₂

-- Trivial self-comparison coherence: identical branches converge definitionally.
trivial-branch-coherence : {A : Type₀} {M₀ M_lim : A} (p : M₀ ≡ M_lim)
                         → ComparisonSquare p p
trivial-branch-coherence p = refl

-- Verified Discrete Premouse Coherence (Machine-Checked without Postulates):
-- Any two parallel paths over discrete premouse projections bound a unique square.
discrete-premouse-convergence :
  (M N : FibrantPremouse)
  → (branch₁ branch₂ : M ≡ N)
  → ComparisonSquare branch₁ branch₂
discrete-premouse-convergence M N branch₁ branch₂ =
  isSetFibrantPremouse M N branch₁ branch₂

--------------------------------------------------------------------------------
-- Deep Set-Theoretic Axiomatic Input (Postulated Higher-Groupoid Frontier)
--
-- Models an untruncated ∞-groupoid of transfinite premice whose higher loop
-- spaces are not discretely collapsed to ℕ, isolating transfinite mouse
-- comparison convergence toward `CausaSuiEquilibrium` as an explicit postulate.
--------------------------------------------------------------------------------
postulate
  TransfinitePremouse : Type₀
  CausaSuiEquilibrium : TransfinitePremouse

  coiteration-convergence :
    (M : TransfinitePremouse)
    → (branch₁ branch₂ : M ≡ CausaSuiEquilibrium)
    → ComparisonSquare branch₁ branch₂
