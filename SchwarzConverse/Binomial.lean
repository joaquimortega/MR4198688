/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SchwarzConverse.Torus

/-!
# The norms of `z₁ + x z₂` (Lemma 6)
-/

open MeasureTheory Set Filter Topology AddCircle UnitAddTorus
open scoped ENNReal NNReal Real ComplexConjugate

public section

namespace SchwarzConverse

variable {p x : ℝ}

/-- The formula (9): `‖z₁ + x z₂‖_p^p = ∫ (1 + 2x cos θ + x²)^{p/2} dθ / 2π`. -/
theorem eLpNorm_linForm_one_rpow (hp : 0 < p) (x : ℝ) :
    (eLpNorm (linForm 1 x) (.ofReal p) haarTorus).toReal ^ p =
      (∫ θ in (0 : ℝ)..2 * π, (1 + 2 * x * Real.cos θ + x ^ 2) ^ (p / 2)) / (2 * π) := by
  sorry

/-- The formula (10): `‖z₁ + x z₂‖_p^p = ∑ binom(p/2, j)² x^{2j}` for `0 ≤ x ≤ 1`. -/
theorem hasSum_choose_sq_mul_pow (hp : 0 < p) (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (fun j : ℕ ↦ Ring.choose (p / 2) j ^ 2 * x ^ (2 * j))
      ((eLpNorm (linForm 1 x) (.ofReal p) haarTorus).toReal ^ p) := by
  sorry

/-- **Lemma 6**, first equality: `‖z₁ + z₂‖_p^p = binom(p, p/2)`. -/
theorem eLpNorm_linForm_one_one (hp : 0 < p) :
    (eLpNorm (linForm 1 1) (.ofReal p) haarTorus).toReal ^ p = midBinom p := by
  sorry

/-- **Lemma 6**, second equality: `∑ binom(p/2, j)² = binom(p, p/2)`. -/
theorem hasSum_choose_sq (hp : 0 < p) :
    HasSum (fun j : ℕ ↦ Ring.choose (p / 2) j ^ 2) (midBinom p) := by
  sorry

/-- **Lemma 6**, third equality: `(4/p) ∑ binom(p/2, j)² j = binom(p, p/2)`. -/
theorem hasSum_choose_sq_mul (hp : 1 ≤ p) :
    HasSum (fun j : ℕ ↦ Ring.choose (p / 2) j ^ 2 * j) (p / 4 * midBinom p) := by
  sorry

/-- `binom(1, 1/2) = 4/π`. -/
theorem midBinom_one : midBinom 1 = 4 / π := by
  sorry

/-- `‖z₁ + z₂‖₁ = 4/π`. -/
theorem eLpNorm_one_linForm_one_one : eLpNorm (linForm 1 1) 1 haarTorus = .ofReal (4 / π) := by
  sorry

end SchwarzConverse
