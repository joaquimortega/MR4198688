/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SchwarzConverse.Torus
import TauCeti.Analysis.SpecialFunctions.Beta.Trigonometric

/-!
# The norms of `z₁ + x z₂` (Lemma 6)

The formulas (9) and (10) and the three equalities of Lemma 6.

## Implementation notes

* The series (10) and the first two equalities of Lemma 6 are stated for `p > 0`, the third one for
  `p ≥ 1` as in the paper.
* The derivative of Lemma 6 at `x = 1` is taken as a limit as `x ↑ 1`, both for the integral and
  for the series (`hasSum_of_hasSum_mul_pow`).
* NOTEBOOK: the middle term of (9) in the paper has the exponent `2 / p`; it must be `p / 2`.
-/

open MeasureTheory Set Filter Topology AddCircle UnitAddTorus
open scoped ENNReal NNReal Real ComplexConjugate

public section

namespace SchwarzConverse

variable {p x : ℝ}

/-- The `p`-th power of the `p`-norm of a continuous function on the circle. -/
private theorem toReal_eLpNorm_rpow {f : UnitAddCircle → ℂ} (hf : Continuous f) (hp : 0 < p) :
    (eLpNorm f (.ofReal p) haarAddCircle).toReal ^ p = ∫ s, ‖f s‖ ^ p ∂haarAddCircle := by
  have h := (hf.memLp_of_hasCompactSupport (p := .ofReal p) (μ := haarAddCircle)
    (HasCompactSupport.of_compactSpace f)).eLpNorm_eq_integral_rpow_norm
    (by simpa using hp) ENNReal.ofReal_ne_top
  have h0 : 0 ≤ ∫ s, ‖f s‖ ^ p ∂haarAddCircle := integral_nonneg fun s ↦ by positivity
  rw [h, ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal (by positivity),
    Real.rpow_inv_rpow h0 hp.ne']

/-- The integral `∫ |1 + x w|^p` over the circle. -/
private noncomputable def circleInt (p x : ℝ) : ℝ :=
  ∫ s : UnitAddCircle, ‖1 + (x : ℂ) * toCircle s‖ ^ p ∂haarAddCircle

/-- `‖z₁ + x z₂‖_p^p = ∫ |1 + x w|^p`. -/
private theorem eLpNorm_rpow_eq_circleInt (hp : 0 < p) (x : ℝ) :
    (eLpNorm (linForm 1 x) (.ofReal p) haarTorus).toReal ^ p = circleInt p x := by
  rw [eLpNorm_linForm]
  exact toReal_eLpNorm_rpow (by fun_prop) hp

/-- The function `|1 + x e^{iθ}|² = 1 + 2x cos θ + x²`. -/
private noncomputable def sqAbs (x θ : ℝ) : ℝ := 1 + 2 * x * Real.cos θ + x ^ 2

/-- `1 + 2x cos θ + x²` is positive for `0 ≤ x < 1`. -/
private theorem sqAbs_pos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (θ : ℝ) : 0 < sqAbs x θ := by
  have h : (1 - x) ^ 2 ≤ sqAbs x θ := by
    rw [sqAbs]
    nlinarith [mul_nonneg hx0 (by linarith [Real.neg_one_le_cos θ] : 0 ≤ Real.cos θ + 1)]
  exact (pow_pos (by linarith) 2).trans_le h

/-- `|1 + x e^{2πis}|² = 1 + 2x cos(2πs) + x²`. -/
private theorem norm_one_add_sq (x s : ℝ) :
    ‖1 + (x : ℂ) * toCircle (s : UnitAddCircle)‖ ^ 2 = sqAbs x (2 * π * s) := by
  rw [toCircle_apply_mk, Circle.coe_exp, div_one, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.exp_ofReal_mul_I_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im,
    Complex.one_im, Complex.mul_im, Complex.exp_ofReal_mul_I_im, add_zero, zero_add, sqAbs]
  linear_combination x ^ 2 * Real.sin_sq_add_cos_sq (2 * π * s)

/-- `|1 + x e^{2πis}|^p = (1 + 2x cos(2πs) + x²)^{p/2}`. -/
private theorem norm_one_add_rpow (p x s : ℝ) :
    ‖1 + (x : ℂ) * toCircle (s : UnitAddCircle)‖ ^ p = sqAbs x (2 * π * s) ^ (p / 2) := by
  rw [← norm_one_add_sq, ← Real.rpow_natCast_mul (norm_nonneg _)]
  congr 1
  push_cast
  ring

/-- The integral over the circle as an integral in `θ ∈ [0, 2π]`. -/
private theorem circleInt_eq (p x : ℝ) :
    circleInt p x = (∫ θ in (0 : ℝ)..2 * π, sqAbs x θ ^ (p / 2)) / (2 * π) := by
  have h := AddCircle.intervalIntegral_preimage 1 0
    fun s : UnitAddCircle ↦ ‖1 + (x : ℂ) * toCircle s‖ ^ p
  rw [zero_add] at h
  rw [circleInt, show (haarAddCircle : Measure UnitAddCircle) = volume by
    rw [volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul], ← h]
  simp_rw [norm_one_add_rpow]
  rw [intervalIntegral.integral_comp_mul_left (fun θ ↦ sqAbs x θ ^ (p / 2)) Real.two_pi_pos.ne',
    mul_zero, mul_one, smul_eq_mul, inv_mul_eq_div]

/-- The formula (9): `‖z₁ + x z₂‖_p^p = ∫ (1 + 2x cos θ + x²)^{p/2} dθ / 2π`. -/
theorem eLpNorm_linForm_one_rpow (hp : 0 < p) (x : ℝ) :
    (eLpNorm (linForm 1 x) (.ofReal p) haarTorus).toReal ^ p =
      (∫ θ in (0 : ℝ)..2 * π, (1 + 2 * x * Real.cos θ + x ^ 2) ^ (p / 2)) / (2 * π) := by
  rw [eLpNorm_rpow_eq_circleInt hp, circleInt_eq]
  rfl

/-- Parseval's identity for an absolutely convergent power series on the circle. -/
private theorem hasSum_norm_sq {c : ℕ → ℂ} {f : C(UnitAddCircle, ℂ)}
    (hf : HasSum (fun j : ℕ ↦ c j • AddCircle.fourier (T := 1) (j : ℤ)) f) :
    HasSum (fun j ↦ ‖c j‖ ^ 2) (∫ s, ‖f s‖ ^ 2 ∂haarAddCircle) := by
  let L := ContinuousMap.toLp (E := ℂ) 2 (haarAddCircle : Measure UnitAddCircle) ℂ
  have hon : Orthonormal ℂ fun j : ℕ ↦ AddCircle.fourierLp (T := 1) 2 (j : ℤ) :=
    AddCircle.orthonormal_fourier.comp _ Nat.cast_injective
  have hL : HasSum (fun j : ℕ ↦ c j • AddCircle.fourierLp (T := 1) 2 (j : ℤ)) (L f) := by
    refine (hf.mapL L).congr_fun fun j ↦ ?_
    rw [map_smul]
  have h : ‖L f‖ ^ 2 = ∫ s, ‖f s‖ ^ 2 ∂haarAddCircle := by
    have h2 := toReal_eLpNorm_rpow (p := 2) f.continuous two_pos
    simp only [Real.rpow_two, ENNReal.ofReal_ofNat] at h2
    rw [← h2, Lp.norm_def, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp haarAddCircle f)]
  rw [← h]
  refine (Tendsto.pow (Tendsto.norm hL) 2).congr fun s ↦ ?_
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), hon.inner_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.conj_mul]
  norm_cast

/-- The series (10) for `0 ≤ x < 1`, by the binomial series and Parseval's identity. -/
private theorem hasSum_circleInt (p : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun j : ℕ ↦ Ring.choose (p / 2) j ^ 2 * x ^ (2 * j)) (circleInt p x) := by
  set a : ℂ := ((p / 2 : ℝ) : ℂ) with ha
  have hser : ∀ w : ℂ, ‖w‖ < 1 → HasSum (fun j ↦ Ring.choose a j * w ^ j) ((1 + w) ^ a) := by
    intro w hw
    have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum (y := w)
      (by simpa [eNorm_eq_nnNorm, ← NNReal.coe_lt_coe] using hw)
    rw [zero_add] at h
    refine h.congr_fun fun j ↦ ?_
    rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  set c : ℕ → ℂ := fun j ↦ Ring.choose a j * (x : ℂ) ^ j with hc
  have hnx : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx0]
  have hcs : Summable fun j ↦ ‖c j‖ := (hser x (hnx.trans_lt hx1)).summable.norm
  have hsum : Summable fun j : ℕ ↦ c j • AddCircle.fourier (T := 1) (j : ℤ) :=
    Summable.of_norm (by simpa only [norm_smul, AddCircle.fourier_norm, mul_one] using hcs)
  have hval : ∀ s : UnitAddCircle,
      (∑' j : ℕ, c j • AddCircle.fourier (T := 1) (j : ℤ)) s = (1 + (x : ℂ) * toCircle s) ^ a := by
    intro s
    have h1 := hsum.hasSum.mapL (ContinuousMap.evalCLM ℂ s)
    have h2 := hser ((x : ℂ) * toCircle s) (by rwa [norm_mul, hnx, Circle.norm_coe, mul_one])
    refine h1.unique (h2.congr_fun fun j ↦ ?_)
    simp only [ContinuousMap.evalCLM_apply, smul_apply, AddCircle.fourier_apply,
      natCast_zsmul, toCircle_nsmul, Circle.coe_pow, smul_eq_mul, hc]
    rw [mul_pow, mul_assoc]
  have h := hasSum_norm_sq hsum.hasSum
  have hint : (∫ s, ‖(∑' j : ℕ, c j • AddCircle.fourier (T := 1) (j : ℤ)) s‖ ^ 2 ∂haarAddCircle) =
      circleInt p x := by
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    simp only [hval, ha, Complex.norm_cpow_real]
    rw [← Real.rpow_mul_natCast (norm_nonneg _)]
    congr 1
    push_cast
    ring
  rw [hint] at h
  refine h.congr_fun fun j ↦ ?_
  simp only [hc, ha, ← Complex.ofReal_choose, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

/-- If `∑ a_j x^{2j} = G x` on `(0, 1)` with `a_j ≥ 0`, and `G x → L` as `x ↑ 1`, then
`∑ a_j = L`. -/
private theorem hasSum_of_hasSum_mul_pow {a : ℕ → ℝ} {G : ℝ → ℝ} {L : ℝ} (ha : ∀ j, 0 ≤ a j)
    (hG : ∀ x ∈ Ioo (0 : ℝ) 1, HasSum (fun j ↦ a j * x ^ (2 * j)) (G x))
    (hL : Tendsto G (𝓝[<] 1) (𝓝 L)) : HasSum a L := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT one_pos
  have hsum : Summable a := by
    refine summable_of_sum_le (c := L) ha fun s ↦ ?_
    have h1 : Tendsto (fun x : ℝ ↦ ∑ j ∈ s, a j * x ^ (2 * j)) (𝓝[<] 1) (𝓝 (∑ j ∈ s, a j)) := by
      have hc : Continuous fun x : ℝ ↦ ∑ j ∈ s, a j * x ^ (2 * j) := by fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto h1 hL ?_
    filter_upwards [hmem] with x hx
    exact sum_le_hasSum s (fun j _ ↦ mul_nonneg (ha j) (pow_nonneg hx.1.le _)) (hG x hx)
  have hc : ContinuousOn (fun x : ℝ ↦ ∑' j, a j * x ^ (2 * j)) (Icc 0 1) := by
    refine continuousOn_tsum (fun j ↦ by fun_prop) hsum fun j x hx ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (ha j) (pow_nonneg hx.1 _))]
    exact mul_le_of_le_one_right (ha j) (pow_le_one₀ hx.1 hx.2)
  have h1 := (hc 1 (right_mem_Icc.2 zero_le_one)).mono_left
    (nhdsWithin_le_of_mem (Icc_mem_nhdsLT one_pos))
  have h2 : Tendsto (fun x : ℝ ↦ ∑' j, a j * x ^ (2 * j)) (𝓝[<] 1) (𝓝 L) := by
    refine hL.congr' ?_
    filter_upwards [hmem] with x hx
    exact (hG x hx).tsum_eq.symm
  have h3 := tendsto_nhds_unique h1 h2
  simp only [one_pow, mul_one] at h3
  exact h3 ▸ hsum.hasSum

/-- `∫ |1 + x w|^p` is a continuous function of `x`. -/
private theorem continuous_circleInt (hp : 0 ≤ p) : Continuous (circleInt p) := by
  have h : Continuous fun q : ℝ × UnitAddCircle ↦ ‖1 + (q.1 : ℂ) * toCircle q.2‖ ^ p :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hp
  have h2 := continuous_parametric_integral_of_continuous (μ := haarAddCircle)
    (f := fun (x : ℝ) (s : UnitAddCircle) ↦ ‖1 + (x : ℂ) * toCircle s‖ ^ p) h isCompact_univ
  simp only [Measure.restrict_univ] at h2
  exact h2

/-- The series (10) on the whole interval `[0, 1]`. -/
private theorem hasSum_circleInt_Icc (hp : 0 < p) (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (fun j : ℕ ↦ Ring.choose (p / 2) j ^ 2 * x ^ (2 * j)) (circleInt p x) := by
  rcases hx.2.lt_or_eq with h | rfl
  · exact hasSum_circleInt p hx.1 h
  have h1 : HasSum (fun j : ℕ ↦ Ring.choose (p / 2) j ^ 2) (circleInt p 1) :=
    hasSum_of_hasSum_mul_pow (fun j ↦ sq_nonneg _)
      (fun x hx ↦ hasSum_circleInt p hx.1.le hx.2)
      (((continuous_circleInt hp.le).tendsto 1).mono_left nhdsWithin_le_nhds)
  simpa using h1

/-- The formula (10): `‖z₁ + x z₂‖_p^p = ∑ binom(p/2, j)² x^{2j}` for `0 ≤ x ≤ 1`. -/
theorem hasSum_choose_sq_mul_pow (hp : 0 < p) (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (fun j : ℕ ↦ Ring.choose (p / 2) j ^ 2 * x ^ (2 * j))
      ((eLpNorm (linForm 1 x) (.ofReal p) haarTorus).toReal ^ p) := by
  rw [eLpNorm_rpow_eq_circleInt hp]
  exact hasSum_circleInt_Icc hp hx

/-- `∫₀^{π/2} cos^p = √π Γ((p+1)/2) / (2 Γ(p/2+1))`. -/
private theorem integral_cos_rpow (hp : 0 < p) : ∫ θ in (0 : ℝ)..(π / 2), Real.cos θ ^ p =
    1 / 2 * (√π * Real.Gamma ((p + 1) / 2) / Real.Gamma (p / 2 + 1)) := by
  have h := Complex.integral_sin_cpow_mul_cos_cpow (a := ((1 / 2 : ℝ) : ℂ))
    (b := (((p + 1) / 2 : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; norm_num)
    (by rw [Complex.ofReal_re]; positivity)
  have e1 : (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) - 1 = 0 := by push_cast; ring
  have e2 : (2 : ℂ) * (((p + 1) / 2 : ℝ) : ℂ) - 1 = (p : ℂ) := by push_cast; ring
  have e3 : ((1 / 2 : ℝ) : ℂ) + (((p + 1) / 2 : ℝ) : ℂ) = ((p / 2 + 1 : ℝ) : ℂ) := by
    push_cast; ring
  rw [e1, e2, e3] at h
  simp only [Complex.cpow_zero, one_mul, Complex.Gamma_ofReal, Real.Gamma_one_half_eq] at h
  have hcongr : ∫ θ in (0 : ℝ)..(π / 2), (Real.cos θ : ℂ) ^ (p : ℂ) =
      ∫ θ in (0 : ℝ)..(π / 2), ((Real.cos θ ^ p : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le (by positivity)] at hθ
    have hc : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    exact (Complex.ofReal_cpow hc p).symm
  rw [hcongr, intervalIntegral.integral_ofReal] at h
  apply Complex.ofReal_injective
  rw [h]
  push_cast
  ring

/-- `(2 + 2 cos 2u)^{p/2} = 2^p |cos u|^p`. -/
private theorem sqAbs_one_rpow (p u : ℝ) : sqAbs 1 (2 * u) ^ (p / 2) = 2 ^ p * |Real.cos u| ^ p
  := by
  have h : sqAbs 1 (2 * u) = (2 * |Real.cos u|) ^ 2 := by
    rw [sqAbs, mul_pow, sq_abs, Real.cos_two_mul]
    ring
  rw [h, ← Real.rpow_natCast_mul (by positivity), ← Real.mul_rpow zero_le_two (abs_nonneg _)]
  congr 1
  push_cast
  ring

/-- `∫ |1 + w|^p = binom(p, p/2)`. -/
private theorem circleInt_one (hp : 0 < p) : circleInt p 1 = midBinom p := by
  have hcont : Continuous fun u : ℝ ↦ |Real.cos u| ^ p :=
    Real.continuous_cos.abs.rpow_const fun _ ↦ Or.inr hp.le
  have hhalf : ∫ u in (0 : ℝ)..(π / 2), |Real.cos u| ^ p =
      ∫ u in (0 : ℝ)..(π / 2), Real.cos u ^ p := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le (by positivity)] at hθ
    rw [abs_of_nonneg
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)]
  have hsym : ∫ u in (π / 2)..π, |Real.cos u| ^ p = ∫ u in (0 : ℝ)..(π / 2), |Real.cos u| ^ p := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 2)
      (fun u ↦ |Real.cos u| ^ p) π
    simp only [Real.cos_pi_sub, abs_neg, sub_zero, sub_half] at h
    exact h.symm
  have hpi : ∫ u in (0 : ℝ)..π, |Real.cos u| ^ p =
      2 * ∫ u in (0 : ℝ)..(π / 2), Real.cos u ^ p := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 (π / 2))
      (hcont.intervalIntegrable (π / 2) π), hsym, hhalf, two_mul]
  have htwo : ∫ θ in (0 : ℝ)..2 * π, sqAbs 1 θ ^ (p / 2) =
      2 * (2 ^ p * ∫ u in (0 : ℝ)..π, |Real.cos u| ^ p) := by
    have h := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := π)
      (f := fun θ ↦ sqAbs 1 θ ^ (p / 2)) 2
    rw [mul_zero] at h
    rw [← h]
    simp only [sqAbs_one_rpow, intervalIntegral.integral_const_mul]
  have hdup := Real.Gamma_mul_Gamma_add_half ((p + 1) / 2)
  rw [show (p + 1) / 2 + 1 / 2 = p / 2 + 1 by ring, show 2 * ((p + 1) / 2) = p + 1 by ring,
    show 1 - (p + 1) = -p by ring, Real.rpow_neg zero_le_two] at hdup
  have hG : Real.Gamma (p / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h2 : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos two_pos p).ne'
  have hs : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  have key : Real.Gamma ((p + 1) / 2) =
      Real.Gamma (p + 1) * (2 ^ p)⁻¹ * √π / Real.Gamma (p / 2 + 1) := by
    rw [eq_div_iff hG, hdup]
  rw [circleInt_eq, htwo, hpi, integral_cos_rpow hp, key, midBinom]
  field_simp
  rw [hs]

/-- **Lemma 6**, first equality: `‖z₁ + z₂‖_p^p = binom(p, p/2)`. -/
theorem eLpNorm_linForm_one_one (hp : 0 < p) :
    (eLpNorm (linForm 1 1) (.ofReal p) haarTorus).toReal ^ p = midBinom p := by
  rw [← circleInt_one hp, ← eLpNorm_rpow_eq_circleInt hp, Complex.ofReal_one]

/-- **Lemma 6**, second equality: `∑ binom(p/2, j)² = binom(p, p/2)`. -/
theorem hasSum_choose_sq (hp : 0 < p) :
    HasSum (fun j : ℕ ↦ Ring.choose (p / 2) j ^ 2) (midBinom p) := by
  rw [← circleInt_one hp]
  simpa using hasSum_circleInt_Icc hp (right_mem_Icc.2 zero_le_one)

/-- The derivative in `x` of the integrand `(1 + 2x cos θ + x²)^{p/2}`. -/
private noncomputable def dInt (p x θ : ℝ) : ℝ :=
  (2 * x + 2 * Real.cos θ) * (p / 2) * sqAbs x θ ^ (p / 2 - 1)

/-- For `0 ≤ x < 1` and `p ≥ 1` the derivative of the integrand is at most `p 2^{p-1}`. -/
private theorem abs_dInt_le (hp : 1 ≤ p) (hx0 : 0 ≤ x) (hx1 : x < 1) (θ : ℝ) :
    |dInt p x θ| ≤ p * 2 ^ (p - 1) := by
  have hc2 := Real.cos_le_one θ
  have hsq : (x + Real.cos θ) ^ 2 ≤ sqAbs x θ := by
    have h : sqAbs x θ = (x + Real.cos θ) ^ 2 + Real.sin θ ^ 2 := by
      rw [sqAbs]
      linear_combination -Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg (Real.sin θ)]
  have hpos := sqAbs_pos hx0 hx1 θ
  set r := √(sqAbs x θ) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hpos
  have hr2 : r ≤ 2 := by
    refine Real.sqrt_le_iff.2 ⟨zero_le_two, ?_⟩
    rw [sqAbs]
    nlinarith [mul_le_mul_of_nonneg_left hc2 hx0]
  have habs : |x + Real.cos θ| ≤ r := Real.abs_le_sqrt hsq
  have hpow : sqAbs x θ ^ (p / 2 - 1) = r ^ (p - 2) := by
    rw [hr, Real.sqrt_eq_rpow, ← Real.rpow_mul hpos.le]
    congr 1
    ring
  have hmul : r * r ^ (p - 2) = r ^ (p - 1) := by
    nth_rw 1 [← Real.rpow_one r]
    rw [← Real.rpow_add hr0]
    congr 1
    ring
  have hrp : 0 ≤ r ^ (p - 2) := Real.rpow_nonneg hr0.le _
  calc |dInt p x θ| = p * (|x + Real.cos θ| * r ^ (p - 2)) := by
        rw [dInt, hpow, show (2 * x + 2 * Real.cos θ) * (p / 2) = p * (x + Real.cos θ) by ring,
          abs_mul, abs_mul, abs_of_nonneg hrp, abs_of_nonneg (by linarith : 0 ≤ p), mul_assoc]
    _ ≤ p * (r * r ^ (p - 2)) := by gcongr
    _ ≤ p * 2 ^ (p - 1) := by
        rw [hmul]
        gcongr

/-- Differentiation of the integral (9) under the integral sign. -/
private theorem hasDerivAt_integral_sqAbs (hp : 1 ≤ p) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y ↦ ∫ θ in (0 : ℝ)..2 * π, sqAbs y θ ^ (p / 2))
      (∫ θ in (0 : ℝ)..2 * π, dInt p x θ) x := by
  have hcont : ∀ y : ℝ, Continuous fun θ ↦ sqAbs y θ ^ (p / 2) := fun y ↦
    Continuous.rpow_const (by unfold sqAbs; fun_prop) fun _ ↦ Or.inr (by positivity)
  have hmeas : Measurable fun θ ↦ dInt p x θ := by
    unfold dInt sqAbs
    fun_prop
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun y θ ↦ sqAbs y θ ^ (p / 2)) (F' := dInt p) (bound := fun _ ↦ p * 2 ^ (p - 1))
    (Ioo_mem_nhds hx.1 hx.2) (.of_forall fun y ↦ (hcont y).aestronglyMeasurable)
    ((hcont x).intervalIntegrable _ _) hmeas.aestronglyMeasurable ?_
    intervalIntegrable_const ?_).2
  · exact .of_forall fun θ _ y hy ↦ abs_dInt_le hp hy.1.le hy.2 θ
  · refine .of_forall fun θ _ y hy ↦ ?_
    have hpos := sqAbs_pos hy.1.le hy.2 θ
    have hd : HasDerivAt (fun y ↦ sqAbs y θ) (2 * y + 2 * Real.cos θ) y := by
      have h := (((hasDerivAt_id y).const_mul 2).mul_const (Real.cos θ)).const_add 1
      refine (h.add (hasDerivAt_pow 2 y)).congr_deriv ?_
      push_cast
      ring
    exact hd.rpow_const (Or.inl hpos.ne')

/-- The limit as `x ↑ 1` of the derivative of the integral (9). -/
private theorem tendsto_integral_dInt (hp : 1 ≤ p) :
    Tendsto (fun x ↦ ∫ θ in (0 : ℝ)..2 * π, dInt p x θ) (𝓝[<] 1)
      (𝓝 (p / 2 * ∫ θ in (0 : ℝ)..2 * π, sqAbs 1 θ ^ (p / 2))) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT one_pos
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ p * 2 ^ (p - 1)) (.of_forall fun y ↦ ?_) ?_ intervalIntegrable_const ?_
  · have hmeas : Measurable fun θ ↦ dInt p y θ := by
      unfold dInt sqAbs
      fun_prop
    exact hmeas.aestronglyMeasurable
  · filter_upwards [hmem] with y hy
    exact .of_forall fun θ _ ↦ abs_dInt_le hp hy.1.le hy.2 θ
  · -- At `θ = π` the base is zero; this is a null set.
    filter_upwards [volume.ae_ne π] with θ hθ hmemθ
    rw [uIoc_of_le Real.two_pi_pos.le] at hmemθ
    have h0 : sqAbs 1 θ ≠ 0 := by
      intro h0
      have hc : Real.cos θ = -1 := by
        rw [sqAbs] at h0
        linarith
      obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.1 hc
      have h1 : (-1 : ℝ) < k := by nlinarith [hmemθ.1, Real.pi_pos]
      have h2 : (k : ℝ) < 1 := by nlinarith [hmemθ.2, Real.pi_pos]
      have h1' : -1 < k := by exact_mod_cast h1
      have h2' : k < 1 := by exact_mod_cast h2
      obtain rfl : k = 0 := by omega
      exact hθ (by simpa using hk.symm)
    have hcont : ContinuousAt (fun y ↦ dInt p y θ) 1 := by
      unfold dInt
      refine ContinuousAt.mul (by fun_prop) ?_
      refine ContinuousAt.rpow_const ?_ (Or.inl h0)
      unfold sqAbs
      fun_prop
    have hval : dInt p 1 θ = p / 2 * sqAbs 1 θ ^ (p / 2) := by
      have h : 2 * 1 + 2 * Real.cos θ = sqAbs 1 θ := by
        rw [sqAbs]
        ring
      rw [dInt, h, Real.rpow_sub_one h0]
      field_simp
    exact hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- The majorant `∑ 2j r^{2j-1}` of the differentiated power series converges for `0 < r < 1`. -/
private theorem summable_two_mul_pow {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable fun j : ℕ ↦ ((2 * j : ℕ) : ℝ) * r ^ (2 * j - 1) := by
  have h : Summable fun n : ℕ ↦ (n : ℝ) * r ^ (n - 1) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := r)
      (by rwa [Real.norm_of_nonneg hr0.le])
    refine (h1.mul_right r⁻¹).congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [pow_one, pow_sub₀ r hr0.ne' (Nat.one_le_iff_ne_zero.2 hn), pow_one, mul_assoc]
  exact h.comp_injective (i := fun j : ℕ ↦ 2 * j) (mul_right_injective₀ two_ne_zero)

/-- The series (10) differentiated term by term equals the derivative of the integral (9). -/
private theorem hasSum_choose_sq_mul_deriv (hp : 1 ≤ p) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun j : ℕ ↦ Ring.choose (p / 2) j ^ 2 * ((2 * j : ℕ) * x ^ (2 * j - 1)))
      ((∫ θ in (0 : ℝ)..2 * π, dInt p x θ) / (2 * π)) := by
  set b : ℕ → ℝ := fun j ↦ Ring.choose (p / 2) j ^ 2
  have hbsum : Summable b := (hasSum_choose_sq (by linarith)).summable
  obtain ⟨r, hxr, hr1⟩ := exists_between hx.2
  have hr0 : 0 < r := hx.1.trans hxr
  have hterm0 (j : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ ((2 * j : ℕ) : ℝ) * y ^ (2 * j - 1) :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy _)
  have hu : Summable fun j : ℕ ↦ b j * ((2 * j : ℕ) * r ^ (2 * j - 1)) :=
    ((summable_two_mul_pow hr0 hr1).mul_left (∑' j, b j)).of_nonneg_of_le
      (fun j ↦ mul_nonneg (sq_nonneg _) (hterm0 j hr0.le))
      fun j ↦ mul_le_mul_of_nonneg_right (hbsum.le_tsum j fun i _ ↦ sq_nonneg _) (hterm0 j hr0.le)
  have hmem : x ∈ Ioo 0 r := ⟨hx.1, hxr⟩
  have hbound (j : ℕ) (y : ℝ) (hy : y ∈ Ioo 0 r) :
      ‖b j * ((2 * j : ℕ) * y ^ (2 * j - 1))‖ ≤ b j * ((2 * j : ℕ) * r ^ (2 * j - 1)) := by
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hterm0 j hy.1.le))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hy.1.le hy.2.le _) (Nat.cast_nonneg _)) (sq_nonneg _)
  have hder := hasDerivAt_tsum_of_isPreconnected (g := fun j y ↦ b j * y ^ (2 * j))
    (g' := fun j y ↦ b j * ((2 * j : ℕ) * y ^ (2 * j - 1))) hu isOpen_Ioo isPreconnected_Ioo
    (fun j y _ ↦ (hasDerivAt_pow (2 * j) y).const_mul (b j)) hbound hmem
    (hasSum_circleInt p hx.1.le hx.2).summable hmem
  have heq : (fun y ↦ ∑' j, b j * y ^ (2 * j)) =ᶠ[𝓝 x]
      fun y ↦ (∫ θ in (0 : ℝ)..2 * π, sqAbs y θ ^ (p / 2)) / (2 * π) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [(hasSum_circleInt p hy.1.le hy.2).tsum_eq, circleInt_eq]
  rw [← (hder.congr_of_eventuallyEq heq.symm).unique
    ((hasDerivAt_integral_sqAbs hp hx).div_const (2 * π))]
  exact (Summable.of_norm_bounded hu fun j ↦ hbound j x hmem).hasSum

/-- **Lemma 6**, third equality: `(4/p) ∑ binom(p/2, j)² j = binom(p, p/2)`. -/
theorem hasSum_choose_sq_mul (hp : 1 ≤ p) :
    HasSum (fun j : ℕ ↦ Ring.choose (p / 2) j ^ 2 * j) (p / 4 * midBinom p) := by
  have hp0 : 0 < p := by linarith
  set b : ℕ → ℝ := fun j ↦ Ring.choose (p / 2) j ^ 2 with hb
  set D : ℝ → ℝ := fun x ↦ (∫ θ in (0 : ℝ)..2 * π, dInt p x θ) / (2 * π)
  have hval : p / 2 * midBinom p =
      (p / 2 * ∫ θ in (0 : ℝ)..2 * π, sqAbs 1 θ ^ (p / 2)) / (2 * π) := by
    rw [← circleInt_one hp0, circleInt_eq, mul_div_assoc]
  have hL : Tendsto (fun x ↦ x * D x) (𝓝[<] 1) (𝓝 (p / 2 * midBinom p)) := by
    have h1 : Tendsto (fun x : ℝ ↦ x) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    have h2 := h1.mul ((tendsto_integral_dInt hp).div_const (2 * π))
    rwa [one_mul, ← hval] at h2
  have h := hasSum_of_hasSum_mul_pow (a := fun j : ℕ ↦ b j * (2 * j : ℕ))
    (G := fun x ↦ x * D x) (fun j ↦ mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    (fun x hx ↦ ((hasSum_choose_sq_mul_deriv hp hx).mul_left x).congr_fun fun j ↦ by
      rcases eq_or_ne j 0 with rfl | hj
      · simp
      · have hpow : x ^ (2 * j) = x * x ^ (2 * j - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        rw [hpow]
        ring) hL
  have h2 := h.div_const 2
  rw [show p / 2 * midBinom p / 2 = p / 4 * midBinom p by ring] at h2
  refine h2.congr_fun fun j ↦ ?_
  simp only [hb]
  push_cast
  ring

/-- `binom(p, p/2)` is positive for `p > 0`. -/
theorem midBinom_pos (hp : 0 < p) : 0 < midBinom p :=
  div_pos (Real.Gamma_pos_of_pos (by linarith)) (pow_pos (Real.Gamma_pos_of_pos (by linarith)) 2)

/-- `‖z₁ + z₂‖_p = binom(p, p/2)^{1/p}`. -/
theorem eLpNorm_linForm_one_one_eq (hp : 0 < p) :
    eLpNorm (linForm 1 1) (.ofReal p) haarTorus = .ofReal (midBinom p ^ p⁻¹) := by
  rw [← eLpNorm_linForm_one_one hp, Real.rpow_rpow_inv ENNReal.toReal_nonneg hp.ne',
    ENNReal.ofReal_toReal (eLpNorm_linForm_ne_top _ _ _)]

/-- `binom(1, 1/2) = 4/π`. -/
theorem midBinom_one : midBinom 1 = 4 / π := by
  have h : Real.Gamma (1 / 2 + 1) = √π / 2 := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  rw [midBinom, h, one_add_one_eq_two, Real.Gamma_two, div_pow, Real.sq_sqrt Real.pi_pos.le]
  field_simp
  ring

/-- `‖z₁ + z₂‖₁ = 4/π`. -/
theorem eLpNorm_one_linForm_one_one : eLpNorm (linForm 1 1) 1 haarTorus = .ofReal (4 / π) := by
  have h := eLpNorm_linForm_one_one one_pos
  rw [Real.rpow_one, midBinom_one, ENNReal.ofReal_one] at h
  rw [← h, ENNReal.ofReal_toReal (eLpNorm_linForm_ne_top _ _ _)]

end SchwarzConverse
