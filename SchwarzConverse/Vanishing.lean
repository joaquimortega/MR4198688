/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SchwarzConverse.Torus

/-!
# Functions of `H¹(𝕋²)` vanish only on null sets
-/

open MeasureTheory Set Filter Topology AddCircle UnitAddTorus
open scoped ENNReal NNReal Real ComplexConjugate

public section

namespace SchwarzConverse

/-- An integrable function on the circle without Fourier coefficients of negative index that
vanishes on a set of positive measure is zero almost everywhere. -/
theorem ae_eq_zero_of_fourierCoeff_neg {u : UnitAddCircle → ℂ} (hu : Integrable u haarAddCircle)
    (hneg : ∀ n < 0, AddCircle.fourierCoeff u n = 0) (h0 : ¬ ∀ᵐ t ∂haarAddCircle, u t ≠ 0) :
    u =ᵐ[haarAddCircle] 0 := by
  sorry

/-- A function of `H^p(𝕋²)`, `p ≥ 1`, that is not zero almost everywhere is different from zero
almost everywhere. -/
theorem MemHardy.ae_ne_zero {p : ℝ≥0∞} {f : UnitAddTorus (Fin 2) → ℂ} (hp : 1 ≤ p)
    (hf : MemHardy p f) (h0 : ¬ f =ᵐ[haarTorus] 0) : ∀ᵐ t ∂haarTorus, f t ≠ 0 := by
  sorry

end SchwarzConverse
