/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SchwarzConverse.Defs

/-!
# The quotient `P / Q` (Lemma 8)
-/

open Set Polynomial

public section

namespace SchwarzConverse

/-- The polynomial `R₁ = (P(1) Q - Q(1) P) / (1 - x)²` has degree 46 and positive coefficients. -/
theorem exists_polynomial_R₁ : ∃ R : ℝ[X], R.natDegree = 46 ∧ (∀ k ≤ 46, 0 < R.coeff k) ∧
    ∀ x : ℝ, 0 ≤ x → polyP 1 * polyQ x - polyQ 1 * polyP x = (1 - x) ^ 2 * R.eval x := by
  sorry

/-- The polynomial `R₂ = P - Q` has degree 48, its coefficients are zero for `k ≤ 2`, positive for
`3 ≤ k ≤ 27` and negative for `28 ≤ k ≤ 48`, and `R₂(1) > 0`. -/
theorem exists_polynomial_R₂ : ∃ R : ℝ[X], R.natDegree = 48 ∧ (∀ k < 3, R.coeff k = 0) ∧
    (∀ k, 3 ≤ k → k < 28 → 0 < R.coeff k) ∧ (∀ k, 28 ≤ k → k ≤ 48 → R.coeff k < 0) ∧
    0 < R.eval 1 ∧ ∀ x : ℝ, 0 ≤ x → polyP x - polyQ x = R.eval x := by
  sorry

/-- **Lemma 8**: `P(0) / Q(0) ≤ P(x) / Q(x) ≤ P(1) / Q(1)` for `0 ≤ x ≤ 1`. -/
theorem lemma8 {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    polyP x / polyQ x ∈ Icc (polyP 0 / polyQ 0) (polyP 1 / polyQ 1) := by
  sorry

end SchwarzConverse
