/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SchwarzConverse.Duality

/-!
# Reduction to linear functions (Section 2)

The operator `P₁` of (7), and the norm and the extremal functions of `c₁ z₁ + c₂ z₂`.
-/

open MeasureTheory Set Filter Topology AddCircle UnitAddTorus
open scoped ENNReal NNReal Real ComplexConjugate

public section

namespace SchwarzConverse

variable {p : ℝ≥0∞} {f g : UnitAddTorus (Fin 2) → ℂ} {c₁ c₂ : ℂ}

/-- The operator `P₁` is a contraction of `L^p(𝕋²)` for `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_homProj_le (hp : 1 ≤ p) (f : UnitAddTorus (Fin 2) → ℂ) :
    eLpNorm (homProj f) p haarTorus ≤ eLpNorm f p haarTorus := by
  sorry

/-- `P₁` maps `L^p(𝕋²)` into itself. -/
theorem memLp_homProj (hp : 1 ≤ p) (hf : MemLp f p haarTorus) : MemLp (homProj f) p haarTorus := by
  sorry

/-- `P₁` keeps the Fourier coefficients on the line `α₁ + α₂ = 1` and deletes the others. -/
theorem mFourierCoeff_homProj (hf : Integrable f haarTorus) (α : Fin 2 → ℤ) :
    mFourierCoeff (homProj f) α = if α 0 + α 1 = 1 then mFourierCoeff f α else 0 := by
  sorry

/-- On `H^p(𝕋²)` the values of `P₁` are linear functions. -/
theorem MemHardy.homProj_ae_eq (hp : 1 ≤ p) (hf : MemHardy p f) : homProj f =ᵐ[haarTorus]
    linForm (mFourierCoeff f (Pi.single 0 1)) (mFourierCoeff f (Pi.single 1 1)) := by
  sorry

/-- The norm of `φ = c₁ z₁ + c₂ z₂` in `(H^p)*` is its norm in the dual of the space `H₁^p` of the
linear functions, `1 ≤ p ≤ ∞`. -/
theorem dualNorm_linForm (hp : 1 ≤ p) (c₁ c₂ : ℂ) : dualNorm p (linForm c₁ c₂) =
    ⨆ (a : ℂ) (b : ℂ), ‖a * conj c₁ + b * conj c₂‖ₑ / eLpNorm (linForm a b) p haarTorus := by
  sorry

/-- For `φ = c₁ z₁ + c₂ z₂` there is a linear extremal function, also for `p = 1` and `p = ∞`. -/
theorem exists_isExtremal_linForm (hp : 1 ≤ p) (c₁ c₂ : ℂ) :
    ∃ a b : ℂ, (a, b) ≠ (0, 0) ∧ IsExtremal p (linForm c₁ c₂) (linForm a b) := by
  sorry

/-- For `1 < p < ∞` and `φ = c₁ z₁ + c₂ z₂ ≠ 0` all the extremal functions are linear. -/
theorem IsExtremal.ae_eq_linForm (hp : 1 < p) (hp' : p ≠ ∞) (hc : (c₁, c₂) ≠ (0, 0))
    (hg : IsExtremal p (linForm c₁ c₂) g) : ∃ a b : ℂ, g =ᵐ[haarTorus] linForm a b := by
  sorry

/-- For `1 < p < ∞` the solutions of (6) for `φ = c₁ z₁ + c₂ z₂ ≠ 0` are linear. -/
theorem ae_eq_linForm_of_isRieszProj {p C : ℝ} (hp : 1 < p) (hc : (c₁, c₂) ≠ (0, 0))
    (hg : MemHardy (.ofReal p) g) (hC : 0 < C)
    (h : IsRieszProj (fun t ↦ (‖g t‖ ^ (p - 2) : ℝ) * g t) (fun t ↦ C * linForm c₁ c₂ t)) :
    ∃ a b : ℂ, g =ᵐ[haarTorus] linForm a b := by
  sorry

/-- For `p = 1` this is false: `(1 + z₁)² / 2` is extremal for `φ = z₁`. -/
theorem isExtremal_one_not_linear :
    IsExtremal 1 (linForm 1 0) (fun t ↦ (1 + (toCircle (t 0) : ℂ)) ^ 2 / 2) ∧
      ¬ ∃ a b : ℂ, (fun t : UnitAddTorus (Fin 2) ↦ (1 + (toCircle (t 0) : ℂ)) ^ 2 / 2)
        =ᵐ[haarTorus] linForm a b := by
  sorry

/-- `‖z₁ + z₂‖_{(H^q)*} = 2 / ‖z₁ + z₂‖_{H^q}`, `1 ≤ q ≤ ∞`. -/
theorem dualNorm_linForm_one_one {q : ℝ≥0∞} (hq : 1 ≤ q) :
    dualNorm q (linForm 1 1) = 2 / eLpNorm (linForm 1 1) q haarTorus := by
  sorry

end SchwarzConverse
