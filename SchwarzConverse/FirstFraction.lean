/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SchwarzConverse.Binomial

/-!
# The quotient `F(y) / ‖φ_y‖₁` (Lemma 7)
-/

open MeasureTheory Set Filter Topology AddCircle UnitAddTorus
open scoped ENNReal NNReal Real ComplexConjugate

public section

namespace SchwarzConverse

/-- **Lemma 7**: `(1 + y²/4 + y⁴/64 + y⁶/256 + c y⁸) / ‖φ_y‖₁` is increasing on `[0, 1]` if and only
if `c ≥ 5/768`. -/
theorem lemma7 (c : ℝ) :
    MonotoneOn (fun y : ℝ ↦ (1 + y ^ 2 / 4 + y ^ 4 / 64 + y ^ 6 / 256 + c * y ^ 8) /
      (eLpNorm (linForm 1 y) 1 haarTorus).toReal) (Icc 0 1) ↔ 5 / 768 ≤ c := by
  sorry

/-- In Lemma 7 the function is even strictly increasing. -/
theorem lemma7_strict {c : ℝ} (hc : 5 / 768 ≤ c) :
    StrictMonoOn (fun y : ℝ ↦ (1 + y ^ 2 / 4 + y ^ 4 / 64 + y ^ 6 / 256 + c * y ^ 8) /
      (eLpNorm (linForm 1 y) 1 haarTorus).toReal) (Icc 0 1) := by
  sorry

/-- The estimates (17), with the norms of `H¹`. -/
theorem polyF_div_mem_Icc {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    polyF y / (eLpNorm (linForm 1 y) 1 haarTorus).toReal ∈
      Icc (polyF 0 / (eLpNorm (linForm 1 0) 1 haarTorus).toReal)
        (polyF 1 / (eLpNorm (linForm 1 1) 1 haarTorus).toReal) := by
  sorry

/-- The remark after Lemma 7: `‖φ_y‖₁ ≤ F(y)`. -/
theorem eLpNorm_one_le_polyF {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    eLpNorm (linForm 1 y) 1 haarTorus ≤ .ofReal (polyF y) := by
  sorry

/-- The inequality of Kovalev and Yang: `‖φ_y‖₁ ≤ 1 + y²/4 + y⁴/64 + y⁶/128`. -/
theorem eLpNorm_one_le_kovalevYang {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    eLpNorm (linForm 1 y) 1 haarTorus ≤
      .ofReal (1 + y ^ 2 / 4 + y ^ 4 / 64 + y ^ 6 / 128) := by
  sorry

/-- The bound of Kovalev and Yang is the smaller one exactly for `y² ≥ 3/5` (or `y = 0`). -/
theorem kovalevYang_le_polyF_iff {y : ℝ} (hy : y ≠ 0) :
    1 + y ^ 2 / 4 + y ^ 4 / 64 + y ^ 6 / 128 ≤ polyF y ↔ 3 / 5 ≤ y ^ 2 := by
  sorry

/-- Lemma 7 is false for the polynomial of Kovalev and Yang. -/
theorem not_monotoneOn_kovalevYang :
    ¬ MonotoneOn (fun y : ℝ ↦ (1 + y ^ 2 / 4 + y ^ 4 / 64 + y ^ 6 / 128) /
      (eLpNorm (linForm 1 y) 1 haarTorus).toReal) (Icc 0 1) := by
  sorry

end SchwarzConverse
