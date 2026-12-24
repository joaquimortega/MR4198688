/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SchwarzConverse.Defs

/-!
# Linear functions on the torus

Norms, Fourier coefficients and inner products of `φ(z) = c₁ z₁ + c₂ z₂`.
-/

open MeasureTheory Set Filter Topology AddCircle UnitAddTorus
open scoped ENNReal NNReal Real ComplexConjugate

public section

namespace SchwarzConverse

variable {p : ℝ≥0∞} {a b c d : ℂ}

/-- The map `(z₁, z₂) ↦ conj(z₁) z₂` from `𝕋²` to `𝕋` preserves the Haar measures. -/
theorem measurePreserving_sub : MeasurePreserving
    (fun t : UnitAddTorus (Fin 2) ↦ t 1 - t 0) haarTorus haarAddCircle := by
  sorry

/-- `c₁ z₁ + c₂ z₂` is continuous. -/
theorem continuous_linForm (a b : ℂ) : Continuous (linForm a b) := by
  sorry

/-- `c₁ z₁ + c₂ z₂` is an analytic polynomial. -/
theorem isAnalyticPoly_linForm (a b : ℂ) : IsAnalyticPoly (linForm a b) := by
  sorry

/-- `|a z₁ + b z₂| = |a + b conj(z₁) z₂|`. -/
theorem norm_linForm (a b : ℂ) (t : UnitAddTorus (Fin 2)) :
    ‖linForm a b t‖ = ‖a + b * toCircle (t 1 - t 0)‖ := by
  sorry

/-- The norm of `a z₁ + b z₂` is the norm of `a + b w` on the circle. -/
theorem eLpNorm_linForm (p : ℝ≥0∞) (a b : ℂ) : eLpNorm (linForm a b) p haarTorus =
    eLpNorm (fun s : UnitAddCircle ↦ a + b * toCircle s) p haarAddCircle := by
  sorry

/-- The norm of `a z₁ + b z₂` depends only on `|a|` and `|b|`. -/
theorem eLpNorm_linForm_norm (p : ℝ≥0∞) (a b : ℂ) :
    eLpNorm (linForm a b) p haarTorus = eLpNorm (linForm ‖a‖ ‖b‖) p haarTorus := by
  sorry

/-- The norm of `a z₁ + b z₂` is symmetric in `a` and `b`. -/
theorem eLpNorm_linForm_swap (p : ℝ≥0∞) (a b : ℂ) :
    eLpNorm (linForm a b) p haarTorus = eLpNorm (linForm b a) p haarTorus := by
  sorry

/-- The Fourier coefficients of `a z₁ + b z₂`. -/
theorem mFourierCoeff_linForm (a b : ℂ) (α : Fin 2 → ℤ) :
    mFourierCoeff (linForm a b) α =
      if α = Pi.single 0 1 then a else if α = Pi.single 1 1 then b else 0 := by
  sorry

/-- `a z₁ + b z₂` is in all the Hardy spaces. -/
theorem memHardy_linForm (p : ℝ≥0∞) (a b : ℂ) : MemHardy p (linForm a b) := by
  sorry

/-- `⟨a z₁ + b z₂, c z₁ + d z₂⟩ = a conj(c) + b conj(d)`. -/
theorem pairing_linForm (a b c d : ℂ) :
    pairing (linForm a b) (linForm c d) = a * conj c + b * conj d := by
  sorry

/-- A linear function that is not zero vanishes only on a null set. -/
theorem ae_linForm_ne_zero (h : (a, b) ≠ (0, 0)) : ∀ᵐ t ∂haarTorus, linForm a b t ≠ 0 := by
  sorry

/-- The norm of a linear function is zero only if the function is zero. -/
theorem eLpNorm_linForm_ne_zero (hp : p ≠ 0) (h : (a, b) ≠ (0, 0)) :
    eLpNorm (linForm a b) p haarTorus ≠ 0 := by
  sorry

/-- The norm of `a z₁ + b z₂` is a continuous function of `(a, b)`. -/
theorem continuous_eLpNorm_linForm (hp : 1 ≤ p) :
    Continuous fun c : ℂ × ℂ ↦ (eLpNorm (linForm c.1 c.2) p haarTorus).toReal := by
  sorry

/-- `‖a z₁ + b z₂‖₂ = (|a|² + |b|²)^{1/2}`. -/
theorem eLpNorm_linForm_two (a b : ℂ) :
    eLpNorm (linForm a b) 2 haarTorus = .ofReal √(‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  sorry

/-- `‖a z₁ + b z₂‖₄ = (|a|⁴ + 4 |a b|² + |b|⁴)^{1/4}`. -/
theorem eLpNorm_linForm_four (a b : ℂ) : eLpNorm (linForm a b) 4 haarTorus =
    .ofReal ((‖a‖ ^ 4 + 4 * ‖a * b‖ ^ 2 + ‖b‖ ^ 4) ^ (1 / 4 : ℝ)) := by
  sorry

end SchwarzConverse
