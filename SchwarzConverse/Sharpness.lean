/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SchwarzConverse.Main

/-!
# Theorem 3 (b) and the exponents `q` between 1 and 2 (end of Section 3)
-/

open MeasureTheory Set Filter Topology AddCircle UnitAddTorus
open scoped ENNReal NNReal Real ComplexConjugate

public section

namespace SchwarzConverse

/-- The test function `ψ(z) = z₂ (1 - ε w) (1 - ε conj(w))^{1-2/q}` with `w = z₁ conj(z₂)`; for
`q = 1` it is `z₂ (1 - ε w)² / |1 - ε w|²`, the function of the paper. It gives
`‖-ε z₁ + (1 - (2/q - 1) ε²) z₂‖_{(H^q)*} ≤ (1 + ε²)^{1-1/q}`. -/
theorem dualNorm_testForm_le {q ε : ℝ} (hq : 1 ≤ q) (hε : ε ∈ Ico (0 : ℝ) 1) :
    dualNorm (.ofReal q) (linForm (-ε) (1 - (2 / q - 1) * ε ^ 2 : ℝ)) ≤
      .ofReal ((1 + ε ^ 2) ^ (1 - 1 / q)) := by
  sorry

/-- The necessary condition `p ≤ 4/q` (the paper prints `p ≥ 4/q`): for `1 ≤ q ≤ 2` and
`p > 4/q` the inequality `‖φ‖_{H^p} ≤ ‖φ‖_{(H^q)*}` fails for some linear `φ`. -/
theorem exists_dualNorm_lt_eLpNorm {q : ℝ} (hq : q ∈ Icc (1 : ℝ) 2) {p : ℝ≥0∞}
    (hp : .ofReal (4 / q) < p) :
    ∃ c₁ c₂ : ℂ, (c₁, c₂) ≠ (0, 0) ∧
      dualNorm (.ofReal q) (linForm c₁ c₂) < eLpNorm (linForm c₁ c₂) p haarTorus := by
  sorry

/-- **Theorem 3 (b)**: the lower bound in (3) is false for the norm of `H^p`, `4 < p ≤ ∞`. -/
theorem theorem3_b {p : ℝ≥0∞} (hp : 4 < p) : ∃ c₁ c₂ : ℂ, (c₁, c₂) ≠ (0, 0) ∧
    dualNorm 1 (linForm c₁ c₂) / eLpNorm (linForm c₁ c₂) p haarTorus < 1 := by
  sorry

/-- The inequality (25), `‖P f‖_{H^p} ≤ ‖f‖_∞`, holds for every `f ∈ P₁ L^∞(𝕋²)` if and only if
`p ≤ 4`. -/
theorem rieszProj_contractive_iff {p : ℝ≥0∞} :
    (∀ h g : UnitAddTorus (Fin 2) → ℂ, MemLp h ∞ haarTorus → IsRieszProj (homProj h) g →
      eLpNorm g p haarTorus ≤ eLpNorm (homProj h) ∞ haarTorus) ↔ p ≤ 4 := by
  sorry

/-- The largest exponent is 4 for `q = 1`. -/
theorem forall_eLpNorm_le_dualNorm_one_iff {p : ℝ≥0∞} :
    (∀ c₁ c₂ : ℂ, eLpNorm (linForm c₁ c₂) p haarTorus ≤ dualNorm 1 (linForm c₁ c₂)) ↔ p ≤ 4 := by
  sorry

/-- The largest exponent is 2 for `q = 2`. -/
theorem forall_eLpNorm_le_dualNorm_two_iff {p : ℝ≥0∞} :
    (∀ c₁ c₂ : ℂ, eLpNorm (linForm c₁ c₂) p haarTorus ≤ dualNorm 2 (linForm c₁ c₂)) ↔ p ≤ 2 := by
  sorry

/-- `‖z₁ + z₂‖_{(H^q)*} = 2 / ‖z₁ + z₂‖_{H^q}`, `1 ≤ q ≤ ∞`. -/
theorem dualNorm_linForm_one_one {q : ℝ≥0∞} (hq : 1 ≤ q) :
    dualNorm q (linForm 1 1) = 2 / eLpNorm (linForm 1 1) q haarTorus := by
  sorry

/-- The upper bound of the question is the quotient of the norms of `z₁ + z₂`, `1 ≤ q ≤ 2`. -/
theorem dualNorm_div_eLpNorm_one_one {q : ℝ} (hq : q ∈ Icc (1 : ℝ) 2) :
    dualNorm (.ofReal q) (linForm 1 1) / eLpNorm (linForm 1 1) (.ofReal (4 / q)) haarTorus =
      .ofReal (2 * midBinom q ^ (-1 / q) * midBinom (4 / q) ^ (-q / 4)) := by
  sorry

/-- The answer to the question is affirmative for `q = 1`: this is Theorem 3. -/
theorem questionAt_one : QuestionAt 1 := by
  sorry

/-- The answer to the question is affirmative for `q = 2`. -/
theorem questionAt_two : QuestionAt 2 := by
  sorry

end SchwarzConverse
