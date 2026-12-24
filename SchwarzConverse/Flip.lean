/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SchwarzConverse.Duality

/-!
# Lemma 4, Lemma 5 and the norm of `z₁ + y z₂` in `(H⁴)*`
-/

open MeasureTheory Set Filter Topology AddCircle UnitAddTorus
open scoped ENNReal NNReal Real ComplexConjugate

public section

namespace SchwarzConverse

/-- The function `y(x) = √x (2 + x) / (1 + 2x)` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_yOf : StrictMonoOn yOf (Icc 0 1) := by
  sorry

/-- The function `y(x)` maps `[0, 1]` onto `[0, 1]`, with `y(0) = 0` and `y(1) = 1`. -/
theorem bijOn_yOf : BijOn yOf (Icc 0 1) (Icc 0 1) := by
  sorry

/-- **Lemma 5**: the number `x` exists and is unique. -/
theorem existsUnique_yOf_eq {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ∃! x : ℝ, x ∈ Icc (0 : ℝ) 1 ∧ y = yOf x := by
  sorry

/-- **Lemma 5**: if `g(z) = z₁ + √x z₂` then `P(|g|² g) = (1 + 2x) φ_y` with `y = y(x)`. -/
theorem isRieszProj_norm_sq_mul {x : ℝ} (hx : 0 ≤ x) :
    IsRieszProj (fun t ↦ (‖linForm 1 √x t‖ ^ 2 : ℝ) * linForm 1 √x t)
      (fun t ↦ (1 + 2 * x : ℝ) * linForm 1 (yOf x) t) := by
  sorry

/-- The formula (19): `‖φ_y‖_{(H⁴)*} = (1 + 4x + x²)^{3/4} / (1 + 2x)` for `y = y(x)`. -/
theorem dualNorm_four_yOf {x : ℝ} (hx : 0 ≤ x) : dualNorm 4 (linForm 1 (yOf x)) =
    .ofReal ((1 + 4 * x + x ^ 2) ^ (3 / 4 : ℝ) / (1 + 2 * x)) := by
  sorry

/-- **Lemma 4**: the bounds for `‖φ‖_{(H¹)*} / ‖φ‖_{H⁴}` by the infimum and the supremum of
`‖φ_y‖_{(H⁴)*} / ‖φ_y‖_{H¹}`, `0 ≤ y ≤ 1`. -/
theorem lemma4 {c₁ c₂ : ℂ} (hc : (c₁, c₂) ≠ (0, 0)) :
    dualNorm 1 (linForm c₁ c₂) / eLpNorm (linForm c₁ c₂) 4 haarTorus ∈
      Icc (⨅ y ∈ Icc (0 : ℝ) 1, dualNorm 4 (linForm 1 y) / eLpNorm (linForm 1 y) 1 haarTorus)
        (⨆ y ∈ Icc (0 : ℝ) 1, dualNorm 4 (linForm 1 y) / eLpNorm (linForm 1 y) 1 haarTorus) := by
  sorry

/-- **Lemma 4**: the lower bound is attained. -/
theorem lemma4_exists_eq_iInf : ∃ c₁ c₂ : ℂ, (c₁, c₂) ≠ (0, 0) ∧
    dualNorm 1 (linForm c₁ c₂) / eLpNorm (linForm c₁ c₂) 4 haarTorus =
      ⨅ y ∈ Icc (0 : ℝ) 1, dualNorm 4 (linForm 1 y) / eLpNorm (linForm 1 y) 1 haarTorus := by
  sorry

/-- **Lemma 4**: the upper bound is attained. -/
theorem lemma4_exists_eq_iSup : ∃ c₁ c₂ : ℂ, (c₁, c₂) ≠ (0, 0) ∧
    dualNorm 1 (linForm c₁ c₂) / eLpNorm (linForm c₁ c₂) 4 haarTorus =
      ⨆ y ∈ Icc (0 : ℝ) 1, dualNorm 4 (linForm 1 y) / eLpNorm (linForm 1 y) 1 haarTorus := by
  sorry

end SchwarzConverse
