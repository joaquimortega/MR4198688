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

/-- The estimates (21) in real numbers: `x ↦ (1 + 4x + x²)^{3/4} / (1 + 2x) / F(y(x))` lies
between its values at `0` and `1`. -/
private theorem quotient_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (1 + 4 * x + x ^ 2) ^ (3 / 4 : ℝ) / (1 + 2 * x) / polyF (yOf x) ∈
      Icc ((1 + 4 * 0 + 0 ^ 2) ^ (3 / 4 : ℝ) / (1 + 2 * 0) / polyF (yOf 0))
        ((1 + 4 * 1 + 1 ^ 2) ^ (3 / 4 : ℝ) / (1 + 2 * 1) / polyF (yOf 1)) := by
  have hF : ∀ t : ℝ, 0 < polyF t := fun t ↦ by unfold polyF; positivity
  have key : ∀ t : ℝ, 0 ≤ t →
      0 ≤ (1 + 4 * t + t ^ 2) ^ (3 / 4 : ℝ) / (1 + 2 * t) / polyF (yOf t) ∧
      ((1 + 4 * t + t ^ 2) ^ (3 / 4 : ℝ) / (1 + 2 * t) / polyF (yOf t)) ^ 4 =
        polyP t / polyQ t := by
    intro t ht
    have h0 : (0 : ℝ) ≤ 1 + 4 * t + t ^ 2 := by positivity
    have h1 : (0 : ℝ) < 1 + 2 * t := by positivity
    have h2 := hF (yOf t)
    refine ⟨div_nonneg (div_nonneg (Real.rpow_nonneg h0 _) h1.le) h2.le, ?_⟩
    have h3 : ((1 + 4 * t + t ^ 2) ^ (3 / 4 : ℝ)) ^ 4 = (1 + 4 * t + t ^ 2) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
      norm_num
    rw [div_pow, div_pow, h3, polyP, polyQ]
    field_simp
  have h0 := key 0 le_rfl
  have h1 := key 1 zero_le_one
  have h := key x hx.1
  have h8 := lemma8 hx
  refine ⟨?_, ?_⟩
  · refine (pow_le_pow_iff_left₀ h0.1 h.1 four_ne_zero).1 ?_
    rw [h0.2, h.2]
    exact h8.1
  · refine (pow_le_pow_iff_left₀ h.1 h1.1 four_ne_zero).1 ?_
    rw [h.2, h1.2]
    exact h8.2

/-- The quotient `‖φ_y‖_{(H⁴)*} / F(y)` for `y = y(x)`. -/
private theorem dualNorm_four_div_eq {x : ℝ} (hx : 0 ≤ x) :
    dualNorm 4 (linForm 1 (yOf x)) / .ofReal (polyF (yOf x)) =
      .ofReal ((1 + 4 * x + x ^ 2) ^ (3 / 4 : ℝ) / (1 + 2 * x) / polyF (yOf x)) := by
  have hF : 0 < polyF (yOf x) := by unfold polyF; positivity
  rw [dualNorm_four_yOf hx, ← ENNReal.ofReal_div_of_pos hF]

private theorem yOf_zero : yOf 0 = 0 := by simp [yOf]

private theorem yOf_one : yOf 1 = 1 := by norm_num [yOf]

/-- The estimates (21), with the norms of `(H⁴)*`. -/
theorem dualNorm_four_div_mem_Icc {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    dualNorm 4 (linForm 1 y) / .ofReal (polyF y) ∈
      Icc (dualNorm 4 (linForm 1 0) / .ofReal (polyF 0))
        (dualNorm 4 (linForm 1 1) / .ofReal (polyF 1)) := by
  obtain ⟨x, hx, rfl⟩ := bijOn_yOf.surjOn hy
  have h0 := dualNorm_four_div_eq (le_refl (0 : ℝ))
  have h1 := dualNorm_four_div_eq (zero_le_one' ℝ)
  rw [yOf_zero, Complex.ofReal_zero] at h0
  rw [yOf_one, Complex.ofReal_one] at h1
  rw [dualNorm_four_div_eq hx.1, h0, h1]
  have h := quotient_mem_Icc hx
  rw [yOf_zero, yOf_one] at h
  exact ⟨ENNReal.ofReal_le_ofReal h.1, ENNReal.ofReal_le_ofReal h.2⟩

/-- `‖z₁‖₁ = 1`. -/
private theorem eLpNorm_one_linForm_one_zero : eLpNorm (linForm 1 0) 1 haarTorus = 1 := by
  rw [eLpNorm_linForm]
  simp [eLpNorm_const _ one_ne_zero (IsProbabilityMeasure.ne_zero _)]

/-- The value `6^{3/4} / 3 / (4/π)` is the constant of (3). -/
private theorem upperConst_eq :
    (6 : ℝ) ^ (3 / 4 : ℝ) / 3 / (4 / π) = π / (2 * 6 ^ (1 / 4 : ℝ)) := by
  have h : (6 : ℝ) ^ (3 / 4 : ℝ) * 6 ^ (1 / 4 : ℝ) = 6 := by
    rw [← Real.rpow_add (by norm_num)]
    norm_num
  have : (0 : ℝ) < 6 ^ (1 / 4 : ℝ) := by positivity
  have := Real.pi_pos
  field_simp
  linear_combination 2 * h

/-- The bounds `1 ≤ ‖φ_y‖_{(H⁴)*} / ‖φ_y‖₁ ≤ π / (2 ⬝ 6^{1/4})` from (21) and (17). -/
private theorem dualNorm_four_div_eLpNorm_mem_Icc {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    dualNorm 4 (linForm 1 y) / eLpNorm (linForm 1 y) 1 haarTorus ∈
      Icc 1 (.ofReal (π / (2 * 6 ^ (1 / 4 : ℝ)))) := by
  obtain ⟨x, hx, rfl⟩ := bijOn_yOf.surjOn hy
  set N : ℝ → ℝ := fun t ↦ (eLpNorm (linForm 1 t) 1 haarTorus).toReal with hN
  have htop : ∀ t : ℝ, eLpNorm (linForm 1 t) 1 haarTorus ≠ ∞ := fun t ↦
    ((memHardy_linForm 1 1 t).memLp).eLpNorm_ne_top
  have hpos : ∀ t : ℝ, 0 < N t := fun t ↦ ENNReal.toReal_pos
    (eLpNorm_linForm_ne_zero one_ne_zero (by simp)) (htop t)
  have hF : ∀ t : ℝ, 0 < polyF t := fun t ↦ by unfold polyF; positivity
  have hN0 : N 0 = 1 := by simp [hN, eLpNorm_one_linForm_one_zero]
  have hN1 : N 1 = 4 / π := by
    have := Real.pi_pos
    simp [hN, eLpNorm_one_linForm_one_one, ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 / π)]
  have h := quotient_mem_Icc hx
  have h17 := polyF_div_mem_Icc hy
  rw [yOf_zero, yOf_one] at h
  set A := (1 + 4 * x + x ^ 2) ^ (3 / 4 : ℝ) / (1 + 2 * x) with hA
  have hA0 : 0 ≤ A := by
    have := hx.1
    positivity
  have e : dualNorm 4 (linForm 1 (yOf x)) / eLpNorm (linForm 1 (yOf x)) 1 haarTorus =
      .ofReal (A / polyF (yOf x) * (polyF (yOf x) / N (yOf x))) := by
    rw [div_mul_div_cancel₀ (hF _).ne', ENNReal.ofReal_div_of_pos (hpos _),
      dualNorm_four_yOf hx.1, hN, ENNReal.ofReal_toReal (htop _), hA]
  have hlo : (1 + 4 * 0 + 0 ^ 2 : ℝ) ^ (3 / 4 : ℝ) / (1 + 2 * 0) / polyF 0 * (polyF 0 / N 0)
      = 1 := by
    rw [hN0]
    norm_num [polyF]
  have hhi : (1 + 4 * 1 + 1 ^ 2 : ℝ) ^ (3 / 4 : ℝ) / (1 + 2 * 1) / polyF 1 * (polyF 1 / N 1) =
      π / (2 * 6 ^ (1 / 4 : ℝ)) := by
    rw [div_mul_div_cancel₀ (hF _).ne', hN1, ← upperConst_eq]
    norm_num
  rw [e, ← ENNReal.ofReal_one]
  refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal ?_⟩
  · exact hlo.symm.trans_le
      (mul_le_mul h.1 h17.1 (div_nonneg (hF _).le (hpos _).le) (div_nonneg hA0 (hF _).le))
  · exact (mul_le_mul h.2 h17.2 (div_nonneg (hF _).le (hpos _).le)
      (le_trans (div_nonneg hA0 (hF _).le) h.2)).trans_eq hhi

/-- **Theorem 3**, the estimates (3). -/
theorem theorem3 {c₁ c₂ : ℂ} (hc : (c₁, c₂) ≠ (0, 0)) :
    1 ≤ dualNorm 1 (linForm c₁ c₂) / eLpNorm (linForm c₁ c₂) 4 haarTorus ∧
      dualNorm 1 (linForm c₁ c₂) / eLpNorm (linForm c₁ c₂) 4 haarTorus ≤
        .ofReal (π / (2 * 6 ^ (1 / 4 : ℝ))) := by
  have h := lemma4 hc
  exact ⟨le_trans (le_iInf₂ fun y hy ↦ (dualNorm_four_div_eLpNorm_mem_Icc hy).1) h.1,
    h.2.trans (iSup₂_le fun y hy ↦ (dualNorm_four_div_eLpNorm_mem_Icc hy).2)⟩

/-- The upper bound in (3) is attained for `φ = z₁ + z₂`. -/
theorem theorem3_upper_eq :
    dualNorm 1 (linForm 1 1) / eLpNorm (linForm 1 1) 4 haarTorus =
      .ofReal (π / (2 * 6 ^ (1 / 4 : ℝ))) := by
  have := Real.pi_pos
  have h6 : (0 : ℝ) < 6 ^ (1 / 4 : ℝ) := by positivity
  have h4 : eLpNorm (linForm 1 1) 4 haarTorus = .ofReal (6 ^ (1 / 4 : ℝ)) := by
    rw [eLpNorm_linForm_four]
    norm_num
  rw [dualNorm_linForm_one_one le_rfl, eLpNorm_one_linForm_one_one, h4,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos (by positivity),
    ← ENNReal.ofReal_div_of_pos h6]
  congr 1
  field_simp
  ring

/-- **Theorem 3 (a)**: the constant of the upper bound cannot be replaced by a smaller number. -/
theorem theorem3_a {K : ℝ≥0∞} (hK : K < .ofReal (π / (2 * 6 ^ (1 / 4 : ℝ)))) :
    ∃ c₁ c₂ : ℂ, (c₁, c₂) ≠ (0, 0) ∧
      K < dualNorm 1 (linForm c₁ c₂) / eLpNorm (linForm c₁ c₂) 4 haarTorus :=
  ⟨1, 1, by simp, by rwa [theorem3_upper_eq]⟩

/-- The constant of (3) is `1.0036…` (the paper prints `1.0035…`). -/
theorem upperConst_mem_Ioo : π / (2 * 6 ^ (1 / 4 : ℝ)) ∈ Ioo (1.0036 : ℝ) 1.0037 := by
  have h4 : ((6 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h0 : (0 : ℝ) < 6 ^ (1 / 4 : ℝ) := by positivity
  have hlo : (1.56505 : ℝ) < 6 ^ (1 / 4 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 4 h0.le ?_
    rw [h4]
    norm_num
  have hhi : (6 : ℝ) ^ (1 / 4 : ℝ) < 1.5651 := by
    refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
    rw [h4]
    norm_num
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith

end SchwarzConverse
