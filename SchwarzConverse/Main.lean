/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SchwarzConverse.Flip
public import SchwarzConverse.FirstFraction
public import SchwarzConverse.SecondFraction

/-!
# Theorem 3
-/

open MeasureTheory Set Filter Topology AddCircle UnitAddTorus
open scoped ENNReal NNReal Real ComplexConjugate

public section

namespace SchwarzConverse

/-- The estimates (21), with the norms of `(H⁴)*`. -/
theorem dualNorm_four_div_mem_Icc {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    dualNorm 4 (linForm 1 y) / .ofReal (polyF y) ∈
      Icc (dualNorm 4 (linForm 1 0) / .ofReal (polyF 0))
        (dualNorm 4 (linForm 1 1) / .ofReal (polyF 1)) := by
  sorry

/-- **Theorem 3**, the estimates (3). -/
theorem theorem3 {c₁ c₂ : ℂ} (hc : (c₁, c₂) ≠ (0, 0)) :
    1 ≤ dualNorm 1 (linForm c₁ c₂) / eLpNorm (linForm c₁ c₂) 4 haarTorus ∧
      dualNorm 1 (linForm c₁ c₂) / eLpNorm (linForm c₁ c₂) 4 haarTorus ≤
        .ofReal (π / (2 * 6 ^ (1 / 4 : ℝ))) := by
  sorry

/-- The upper bound in (3) is attained for `φ = z₁ + z₂`. -/
theorem theorem3_upper_eq :
    dualNorm 1 (linForm 1 1) / eLpNorm (linForm 1 1) 4 haarTorus =
      .ofReal (π / (2 * 6 ^ (1 / 4 : ℝ))) := by
  sorry

/-- **Theorem 3 (a)**: the constant of the upper bound cannot be replaced by a smaller number. -/
theorem theorem3_a {K : ℝ≥0∞} (hK : K < .ofReal (π / (2 * 6 ^ (1 / 4 : ℝ)))) :
    ∃ c₁ c₂ : ℂ, (c₁, c₂) ≠ (0, 0) ∧
      K < dualNorm 1 (linForm c₁ c₂) / eLpNorm (linForm c₁ c₂) 4 haarTorus := by
  sorry

/-- The constant of (3) is `1.0036…` (the paper prints `1.0035…`). -/
theorem upperConst_mem_Ioo : π / (2 * 6 ^ (1 / 4 : ℝ)) ∈ Ioo (1.0036 : ℝ) 1.0037 := by
  sorry

end SchwarzConverse
