/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SchwarzConverse.Main
import TauCeti.Analysis.Fourier.Torus.Uniqueness
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Theorem 3 (b) and the exponents `q` between 1 and 2 (end of Section 3)
-/

open MeasureTheory Set Filter Topology AddCircle UnitAddTorus
open scoped ENNReal NNReal Real ComplexConjugate

public section

namespace SchwarzConverse

/-! ### The test function

The function `testFun` and the lemmas about it are adapted from `ContractiveHardy` (MR3858278),
`ContractiveHardy/Riesz/Contractive.lean` (Theorem 9 of that paper); the Fourier coefficients are
computed here from Mathlib's binomial series. -/

/-- The function `(1 - ε z) / (1 - ε z̄)^ϱ` on the circle. -/
private noncomputable def testFun (ϱ ε : ℝ) (t : UnitAddCircle) : ℂ :=
  (1 - (ε : ℂ) * (toCircle t : ℂ)) * conj (1 / (1 - (ε : ℂ) * (toCircle t : ℂ)) ^ (ϱ : ℂ))

private theorem norm_mul_toCircle {ε : ℝ} (hε : ε ∈ Ico (0 : ℝ) 1) (t : UnitAddCircle) :
    ‖(ε : ℂ) * toCircle t‖ < 1 := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hε.1]
  exact hε.2

private theorem one_sub_mem_slitPlane {ε : ℝ} (hε : ε ∈ Ico (0 : ℝ) 1) (t : UnitAddCircle) :
    1 - (ε : ℂ) * toCircle t ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
  rw [Complex.sub_re, Complex.one_re, sub_pos]
  exact (Complex.re_le_norm _).trans_lt (norm_mul_toCircle hε t)

private theorem continuous_toCircle_coe' :
    Continuous fun t : UnitAddCircle ↦ (toCircle t : ℂ) :=
  continuous_subtypeVal.comp continuous_toCircle

private theorem continuous_binom (ϱ : ℝ) {ε : ℝ} (hε : ε ∈ Ico (0 : ℝ) 1) :
    Continuous fun t : UnitAddCircle ↦ 1 / (1 - (ε : ℂ) * toCircle t) ^ (ϱ : ℂ) := by
  have h : Continuous fun t : UnitAddCircle ↦ 1 - (ε : ℂ) * toCircle t :=
    continuous_const.sub (continuous_const.mul continuous_toCircle_coe')
  refine continuous_const.div (h.cpow continuous_const (one_sub_mem_slitPlane hε)) fun t ↦ ?_
  exact Complex.cpow_ne_zero_iff.2 (Or.inl (Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hε t)))

private theorem continuous_testFun (ϱ : ℝ) {ε : ℝ} (hε : ε ∈ Ico (0 : ℝ) 1) :
    Continuous (testFun ϱ ε) :=
  (continuous_const.sub (continuous_const.mul continuous_toCircle_coe')).mul
    (Complex.continuous_conj.comp (continuous_binom ϱ hε))

private theorem norm_testFun (ϱ : ℝ) {ε : ℝ} (hε : ε ∈ Ico (0 : ℝ) 1) (t : UnitAddCircle) :
    ‖testFun ϱ ε t‖ = ‖1 - (ε : ℂ) * toCircle t‖ ^ (1 - ϱ) := by
  have h0 : 0 < ‖1 - (ε : ℂ) * toCircle t‖ :=
    norm_pos_iff.2 (Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hε t))
  rw [testFun, norm_mul, RCLike.norm_conj, norm_div, norm_one, Complex.norm_cpow_real,
    Real.rpow_sub h0, Real.rpow_one, mul_one_div]

/-- The integral of a character of the circle. -/
private theorem integral_fourier_one (n : ℤ) :
    ∫ t : UnitAddCircle, AddCircle.fourier n t ∂haarAddCircle = if n = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h]
  · exact integral_eq_zero_of_add_right_eq_neg (AddCircle.fourier_add_half_inv_index h one_pos)

/-- The norm of `1 - ε z` in `L²(𝕋)`. -/
private theorem integral_norm_sq_one_sub (ε : ℝ) :
    ∫ t : UnitAddCircle, ‖1 - (ε : ℂ) * toCircle t‖ ^ 2 ∂haarAddCircle = 1 + ε ^ 2 := by
  have h : Integrable (fun t : UnitAddCircle ↦ (toCircle t : ℂ)) haarAddCircle :=
    continuous_toCircle_coe'.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hre : ∫ t : UnitAddCircle, (toCircle t : ℂ).re ∂haarAddCircle = 0 := by
    have h1 := integral_re h
    simp only [RCLike.re_to_complex] at h1
    have h0 := integral_fourier_one 1
    simp only [AddCircle.fourier_one, one_ne_zero, ite_false] at h0
    rw [h1, h0, Complex.zero_re]
  have e (t : UnitAddCircle) : ‖1 - (ε : ℂ) * toCircle t‖ ^ 2 =
      (1 + ε ^ 2) - 2 * ε * (toCircle t : ℂ).re := by
    have h1 : Complex.normSq (toCircle t : ℂ) = 1 := Circle.normSq_coe _
    rw [Complex.sq_norm, Complex.normSq_sub, map_one, Complex.normSq_mul, h1,
      Complex.normSq_ofReal, one_mul, Complex.conj_re, Complex.re_ofReal_mul]
    ring
  simp_rw [e]
  have hi : Integrable (fun t : UnitAddCircle ↦ 2 * ε * (toCircle t : ℂ).re) haarAddCircle :=
    h.re.const_mul _
  rw [integral_sub (integrable_const _) hi, integral_const_mul, hre]
  simp

/-- The norm of the test function in `L^r(𝕋)`, for `ϱ = 1 - 2 / r`. -/
private theorem eLpNorm_testFun_le {r : ℝ≥0∞} (hr : 1 ≤ r) {ε : ℝ} (hε : ε ∈ Ico (0 : ℝ) 1) :
    eLpNorm (testFun (1 - 2 * r⁻¹.toReal) ε) r haarAddCircle ≤
      ENNReal.ofReal ((1 + ε ^ 2) ^ r⁻¹.toReal) := by
  set a := r⁻¹.toReal with ha
  have hc := continuous_testFun (1 - 2 * a) hε
  have hm : MemLp (testFun (1 - 2 * a) ε) r haarAddCircle :=
    hc.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hn (t : UnitAddCircle) :
      ‖testFun (1 - 2 * a) ε t‖ = ‖1 - (ε : ℂ) * toCircle t‖ ^ (2 * a) := by
    rw [norm_testFun _ hε, sub_sub_cancel]
  rcases eq_or_ne r ∞ with rfl | hrt
  · have h0 : a = 0 := by simp [ha]
    refine (eLpNorm_le_of_ae_bound (C := 1) hc.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)).trans ?_
    · rw [hn, h0, mul_zero, Real.rpow_zero]
    · simp [h0]
  · have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
    have hs : 0 < r.toReal := ENNReal.toReal_pos hr0 hrt
    have has : a = (r.toReal)⁻¹ := by rw [ha, ENNReal.toReal_inv]
    have e (t : UnitAddCircle) : ‖testFun (1 - 2 * a) ε t‖ ^ r.toReal =
        ‖1 - (ε : ℂ) * toCircle t‖ ^ 2 := by
      rw [hn, ← Real.rpow_mul (norm_nonneg _), has, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one,
        Real.rpow_two]
    rw [hm.eLpNorm_eq_integral_rpow_norm hr0 hrt]
    simp_rw [e]
    rw [integral_norm_sq_one_sub, has]

/-- The Fourier coefficients of `1 / (1 - ε z)^ϱ`, from the binomial series. -/
private theorem fourierCoeff_binom (ϱ : ℝ) {ε : ℝ} (hε : ε ∈ Ico (0 : ℝ) 1) (m : ℤ) :
    AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ 1 / (1 - (ε : ℂ) * toCircle t) ^ (ϱ : ℂ)) m =
      if 0 ≤ m then Ring.choose ((ϱ : ℂ) + m.toNat - 1) m.toNat * (ε : ℂ) ^ m.toNat else 0 := by
  set c : ℕ → ℂ := fun n ↦ Ring.choose ((ϱ : ℂ) + n - 1) n with hc
  have hp := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (ϱ : ℂ)
  have hsum : Summable fun n ↦ ‖c n‖ * ε ^ n := by
    have h : ((ε.toNNReal : ℝ≥0) : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars ℂ c).radius := by
      refine lt_of_lt_of_le ?_ hp.r_le
      exact_mod_cast Real.toNNReal_lt_one.2 hε.2
    simpa [FormalMultilinearSeries.ofScalars_norm, Real.coe_toNNReal _ hε.1] using
      (FormalMultilinearSeries.ofScalars ℂ c).summable_norm_mul_pow h
  set F : ℕ → UnitAddCircle → ℂ :=
    fun n t ↦ c n * (ε : ℂ) ^ n * AddCircle.fourier ((n : ℤ) - m) t with hF
  have hFn (n : ℕ) (t : UnitAddCircle) : ‖F n t‖ = ‖c n‖ * ε ^ n := by
    simp [hF, Circle.norm_coe, abs_of_nonneg hε.1]
  have hFi (n : ℕ) : Integrable (F n) haarAddCircle :=
    (continuous_const.mul (AddCircle.fourier _).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h1 := hasSum_integral_of_summable_integral_norm hFi (by simpa [hFn] using hsum)
  have h2 (t : UnitAddCircle) : ∑' n, F n t =
      AddCircle.fourier (-m) t • (1 / (1 - (ε : ℂ) * toCircle t) ^ (ϱ : ℂ)) := by
    have h := hp.hasSum (y := (ε : ℂ) * toCircle t) (by
      rw [← ENNReal.ofReal_one, Metric.eball_ofReal, mem_ball_zero_iff]
      exact norm_mul_toCircle hε t)
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, zero_add, smul_eq_mul] at h
    refine HasSum.tsum_eq ?_
    rw [smul_eq_mul]
    refine (h.mul_left (AddCircle.fourier (-m) t : ℂ)).congr_fun fun n ↦ ?_
    have e : AddCircle.fourier ((n : ℤ) - m) t =
        AddCircle.fourier (-m) t * (toCircle t : ℂ) ^ n := by
      rw [sub_eq_neg_add, AddCircle.fourier_add, AddCircle.fourier_apply (n := (n : ℤ)),
        natCast_zsmul, toCircle_nsmul, Circle.coe_pow]
    simp only [hF, hc, e, mul_pow]
    ring
  simp only [h2] at h1
  rw [AddCircle.fourierCoeff, ← h1.tsum_eq]
  have h3 (n : ℕ) : ∫ t, F n t ∂haarAddCircle = if (n : ℤ) = m then c n * (ε : ℂ) ^ n else 0 := by
    simp only [hF]
    rw [integral_const_mul, integral_fourier_one]
    simp [sub_eq_zero]
  simp only [h3]
  split_ifs with hm
  · rw [tsum_eq_single m.toNat fun n hn ↦ ite_eq_right (by omega), ite_eq_left (by omega)]
  · exact (tsum_congr fun n ↦ ite_eq_right (by omega)).trans tsum_zero

/-- The first two Fourier coefficients of the test function. -/
private theorem fourierCoeff_testFun (ϱ : ℝ) {ε : ℝ} (hε : ε ∈ Ico (0 : ℝ) 1) :
    AddCircle.fourierCoeff (testFun ϱ ε) 0 = (1 - ϱ * ε ^ 2 : ℂ) ∧
      AddCircle.fourierCoeff (testFun ϱ ε) 1 = -(ε : ℂ) := by
  set u : UnitAddCircle → ℂ := fun t ↦ 1 / (1 - ε * toCircle t) ^ (ϱ : ℂ) with hu
  have hi (n : ℤ) : Integrable (fun t ↦ conj (AddCircle.fourier n t * u t)) haarAddCircle :=
    (Complex.continuous_conj.comp ((AddCircle.fourier n).continuous.mul
      (continuous_binom ϱ hε))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have key (m : ℤ) : AddCircle.fourierCoeff (testFun ϱ ε) m =
      conj (AddCircle.fourierCoeff u (-m)) - ε * conj (AddCircle.fourierCoeff u (1 - m)) := by
    simp only [AddCircle.fourierCoeff, smul_eq_mul, ← integral_conj]
    rw [← integral_const_mul, ← integral_sub (hi _) ((hi _).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    have e : AddCircle.fourier (-m) t * (toCircle t : ℂ) = AddCircle.fourier (-m + 1) t := by
      rw [AddCircle.fourier_add, AddCircle.fourier_one]
    simp only [testFun, hu, map_mul, ← AddCircle.fourier_neg, neg_neg, sub_eq_neg_add,
      neg_add_rev, ← e]
    ring
  have h0 : AddCircle.fourierCoeff u 0 = 1 := by
    rw [hu, fourierCoeff_binom ϱ hε]
    simp
  have h1 : AddCircle.fourierCoeff u 1 = ϱ * ε := by
    rw [hu, fourierCoeff_binom ϱ hε]
    simp
  have h2 : AddCircle.fourierCoeff u (-1) = 0 := by
    rw [hu, fourierCoeff_binom ϱ hε]
    simp
  constructor
  · rw [key, neg_zero, sub_zero, h0, h1]
    simp
    ring
  · rw [key, sub_self, h0, h2]
    simp

/-- The Fourier coefficients of `z₂ k(z₁ conj z₂)` on the torus. -/
private theorem mFourierCoeff_mul_comp_sub {k : UnitAddCircle → ℂ} (hk : Continuous k)
    (α : Fin 2 → ℤ) :
    mFourierCoeff (fun t : UnitAddTorus (Fin 2) ↦ (toCircle (t 1) : ℂ) * k (t 0 - t 1)) α =
      if α 0 + α 1 = 1 then AddCircle.fourierCoeff k (α 0) else 0 := by
  have hmp : MeasurePreserving
      (fun z : UnitAddCircle × UnitAddCircle ↦ MeasurableEquiv.finTwoArrow.symm (z.1 + z.2, z.2))
      (haarAddCircle.prod haarAddCircle) haarTorus :=
    (measurePreserving_finTwoArrow haarAddCircle).symm _ |>.comp
      (measurePreserving_add_prod haarAddCircle haarAddCircle)
  have hG : Continuous fun t : UnitAddTorus (Fin 2) ↦
      mFourier (-α) t • ((toCircle (t 1) : ℂ) * k (t 0 - t 1)) := by
    have h1 : Continuous fun t : UnitAddTorus (Fin 2) ↦ (toCircle (t 1) : ℂ) :=
      continuous_toCircle_coe'.comp (continuous_apply 1)
    have h2 : Continuous fun t : UnitAddTorus (Fin 2) ↦ k (t 0 - t 1) :=
      hk.comp ((continuous_apply 0).sub (continuous_apply 1))
    exact (map_continuous (mFourier (-α))).smul (h1.mul h2)
  have e (z : UnitAddCircle × UnitAddCircle) :
      mFourier (-α) (MeasurableEquiv.finTwoArrow.symm (z.1 + z.2, z.2)) •
        ((toCircle z.2 : ℂ) * k (z.1 + z.2 - z.2)) =
      (AddCircle.fourier (-α 0) z.1 • k z.1) * AddCircle.fourier (1 - α 0 - α 1) z.2 := by
    have hadd : AddCircle.fourier (-α 0) (z.1 + z.2) =
        AddCircle.fourier (-α 0) z.1 * AddCircle.fourier (-α 0) z.2 := by
      simp only [AddCircle.fourier_apply, zsmul_add, toCircle_add, Circle.coe_mul]
    have hsum : AddCircle.fourier (1 - α 0 - α 1) z.2 =
        AddCircle.fourier (-α 0) z.2 * AddCircle.fourier (-α 1) z.2 * (toCircle z.2 : ℂ) := by
      rw [← AddCircle.fourier_one (x := z.2), ← AddCircle.fourier_add, ← AddCircle.fourier_add]
      congr 2
      ring
    have hm : mFourier (-α) (MeasurableEquiv.finTwoArrow.symm (z.1 + z.2, z.2)) =
        AddCircle.fourier (-α 0) (z.1 + z.2) * AddCircle.fourier (-α 1) z.2 := by
      simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, Pi.neg_apply]
      rfl
    rw [hm, hadd, hsum, add_sub_cancel_right, smul_eq_mul, smul_eq_mul]
    ring
  have h := integral_map (μ := haarAddCircle.prod haarAddCircle) hmp.measurable.aemeasurable
    (f := fun t : UnitAddTorus (Fin 2) ↦
      mFourier (-α) t • ((toCircle (t 1) : ℂ) * k (t 0 - t 1)))
    hG.aestronglyMeasurable
  rw [hmp.map_eq] at h
  refine h.trans ?_
  change ∫ z, mFourier (-α) (MeasurableEquiv.finTwoArrow.symm (z.1 + z.2, z.2)) •
    ((toCircle z.2 : ℂ) * k (z.1 + z.2 - z.2)) ∂haarAddCircle.prod haarAddCircle = _
  simp only [e]
  rw [integral_prod_mul (fun x ↦ AddCircle.fourier (-α 0) x • k x)
      (fun y ↦ AddCircle.fourier (1 - α 0 - α 1) y), integral_fourier_one]
  have h01 : 1 - α 0 - α 1 = 0 ↔ α 0 + α 1 = 1 := by omega
  simp only [h01, AddCircle.fourierCoeff, mul_ite, mul_one, mul_zero]

/-- A multi-index of the first quadrant on the line `α₁ + α₂ = 1` is one of the two units. -/
private theorem eq_single_of_nonneg {α : Fin 2 → ℤ} (h0 : 0 ≤ α) (h1 : α 0 + α 1 = 1) :
    α = Pi.single 0 1 ∨ α = Pi.single 1 1 := by
  have a : 0 ≤ α 0 := h0 0
  have b : 0 ≤ α 1 := h0 1
  rcases (show α 0 = 1 ∧ α 1 = 0 ∨ α 0 = 0 ∧ α 1 = 1 by omega) with ⟨c, d⟩ | ⟨c, d⟩
  · exact Or.inl (funext fun i ↦ by fin_cases i <;> simp [c, d])
  · exact Or.inr (funext fun i ↦ by fin_cases i <;> simp [c, d])

/-- A linear function has no Fourier coefficients off the line `α₁ + α₂ = 1`. -/
private theorem mFourierCoeff_linForm_eq_zero (a b : ℂ) {α : Fin 2 → ℤ} (h : α 0 + α 1 ≠ 1) :
    mFourierCoeff (linForm a b) α = 0 := by
  rw [mFourierCoeff_linForm, ite_eq_right, ite_eq_right]
  · rintro rfl
    simp at h
  · rintro rfl
    simp at h

private theorem integrable_linForm (a b : ℂ) : Integrable (linForm a b) haarTorus :=
  (continuous_linForm a b).integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem eLpNorm_linForm_ne_top (p : ℝ≥0∞) (a b : ℂ) :
    eLpNorm (linForm a b) p haarTorus ≠ ∞ :=
  (memHardy_linForm p a b).memLp.eLpNorm_ne_top

/-- Integrable functions on `𝕋²` with the same Fourier coefficients agree almost everywhere. -/
private theorem ae_eq_of_coeff {f g : UnitAddTorus (Fin 2) → ℂ} (hf : Integrable f haarTorus)
    (hg : Integrable g haarTorus) (h : ∀ α, mFourierCoeff f α = mFourierCoeff g α) :
    f =ᵐ[haarTorus] g := by
  have vol : (volume : Measure (UnitAddTorus (Fin 2))) = haarTorus :=
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle
  rw [← vol] at hf hg ⊢
  exact hf.ae_eq_of_forall_mFourierCoeff_eq hg h

/-- A linear function is its own Riesz projection. -/
private theorem isRieszProj_linForm (a b : ℂ) : IsRieszProj (linForm a b) (linForm a b) where
  integrable_left := integrable_linForm a b
  integrable_right := integrable_linForm a b
  coeff_eq α := by
    split_ifs with h
    · rfl
    · exact (memHardy_linForm 2 a b).coeff_eq_zero α h

/-- The test function `ψ(z) = z₂ (1 - ε w) (1 - ε conj(w))^{1-2/q}` with `w = z₁ conj(z₂)`; for
`q = 1` it is `z₂ (1 - ε w)² / |1 - ε w|²`, the function of the paper. It gives
`‖-ε z₁ + (1 - (2/q - 1) ε²) z₂‖_{(H^q)*} ≤ (1 + ε²)^{1-1/q}`. -/
theorem dualNorm_testForm_le {q ε : ℝ} (hq : 1 ≤ q) (hε : ε ∈ Ico (0 : ℝ) 1) :
    dualNorm (.ofReal q) (linForm (-ε) (1 - (2 / q - 1) * ε ^ 2 : ℝ)) ≤
      .ofReal ((1 + ε ^ 2) ^ (1 - 1 / q)) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  set r : ℝ≥0∞ := (ENNReal.ofReal (1 - q⁻¹))⁻¹ with hr
  have hb : 0 ≤ 1 - q⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hq)
  have hr1 : 1 ≤ r := by
    rw [hr, ENNReal.one_le_inv, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (sub_le_self _ (inv_nonneg.2 hq0.le))
  have hra : r⁻¹.toReal = 1 - q⁻¹ := by rw [hr, inv_inv, ENNReal.toReal_ofReal hb]
  have hpq : (ENNReal.ofReal q).HolderConjugate r := by
    rw [ENNReal.holderConjugate_iff, hr, inv_inv, ← ENNReal.ofReal_inv_of_pos hq0,
      ← ENNReal.ofReal_add (inv_nonneg.2 hq0.le) hb, add_sub_cancel, ENNReal.ofReal_one]
  set ϱ : ℝ := 2 / q - 1 with hϱ
  have hϱr : 1 - 2 * r⁻¹.toReal = ϱ := by rw [hra, hϱ]; ring
  set ψ : UnitAddTorus (Fin 2) → ℂ :=
    fun t ↦ (toCircle (t 1) : ℂ) * testFun ϱ ε (t 0 - t 1) with hψ
  have hw : Continuous fun t : UnitAddTorus (Fin 2) ↦ t 0 - t 1 :=
    (continuous_apply 0).sub (continuous_apply 1)
  have hkw : Continuous fun t : UnitAddTorus (Fin 2) ↦ testFun ϱ ε (t 0 - t 1) :=
    (continuous_testFun ϱ hε).comp hw
  have hψc : Continuous ψ := by
    have h1 : Continuous fun t : UnitAddTorus (Fin 2) ↦ (toCircle (t 1) : ℂ) :=
      continuous_toCircle_coe'.comp (continuous_apply 1)
    exact h1.mul hkw
  have hP : IsRieszProj ψ (linForm (-ε) (1 - ϱ * ε ^ 2 : ℝ)) := by
    refine ⟨hψc.integrable_of_hasCompactSupport (.of_compactSpace _), integrable_linForm _ _,
      fun α ↦ ?_⟩
    rw [hψ, mFourierCoeff_mul_comp_sub (continuous_testFun ϱ hε)]
    split_ifs with h0 h1
    · rcases eq_single_of_nonneg h0 h1 with rfl | rfl
      · simp [mFourierCoeff_linForm, (fourierCoeff_testFun ϱ hε).2]
      · have hne : (Pi.single 1 1 : Fin 2 → ℤ) ≠ Pi.single 0 1 := by
          intro h
          simpa using congrFun h 0
        simp [mFourierCoeff_linForm, hne, (fourierCoeff_testFun ϱ hε).1]
    · exact mFourierCoeff_linForm_eq_zero _ _ h1
    · exact (memHardy_linForm 2 _ _).coeff_eq_zero α h0
  refine (dualNorm_le_eLpNorm (q := r) ENNReal.ofReal_ne_top
    (isAnalyticPoly_linForm _ _) hP).trans ?_
  have hmp : MeasurePreserving (fun t : UnitAddTorus (Fin 2) ↦ t 0 - t 1) haarTorus
      haarAddCircle := by
    have h := (Measure.measurePreserving_neg (haarAddCircle (T := 1))).comp measurePreserving_sub
    simpa [Function.comp_def] using h
  have hn : eLpNorm ψ r haarTorus = eLpNorm (testFun ϱ ε) r haarAddCircle := by
    rw [← eLpNorm_comp_measurePreserving (continuous_testFun ϱ hε).aestronglyMeasurable hmp]
    exact eLpNorm_congr_norm_ae hψc.aestronglyMeasurable hkw.aestronglyMeasurable
      (ae_of_all _ fun t ↦ by simp [hψ, Circle.norm_coe])
  rw [hn, ← hϱr, show (1 - 1 / q) = r⁻¹.toReal by rw [hra, one_div]]
  exact eLpNorm_testFun_le hr1 hε

/-- `‖-ε z₁ + A z₂‖_p = A ‖z₁ + (|ε| / A) z₂‖_p` for `A > 0`. -/
private theorem toReal_eLpNorm_testForm (p : ℝ≥0∞) (ε : ℝ) {A : ℝ} (hA : 0 < A) :
    (eLpNorm (linForm (-ε) (A : ℝ)) p haarTorus).toReal =
      A * (eLpNorm (linForm 1 (|ε| / A : ℝ)) p haarTorus).toReal := by
  have e : linForm (|ε| : ℝ) (A : ℝ) = (A : ℂ) • linForm (|ε| / A : ℝ) 1 := by
    funext t
    have : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hA.ne'
    simp only [linForm, Pi.smul_apply, smul_eq_mul, Complex.ofReal_div]
    field_simp
  rw [eLpNorm_linForm_norm, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg hA.le, e, eLpNorm_const_smul, eLpNorm_linForm_swap, ENNReal.toReal_mul,
    toReal_eNorm, Complex.norm_of_nonneg hA.le]

/-- The terms of (10) from the third one on are `O(x⁴)`. -/
private theorem remainder_mem_Icc {p x : ℝ} (hp : 0 < p) (hx : x ∈ Icc (0 : ℝ) 1) :
    (eLpNorm (linForm 1 x) (.ofReal p) haarTorus).toReal ^ p - (1 + (p / 2) ^ 2 * x ^ 2) ∈
      Icc 0 (x ^ 4 * midBinom p) := by
  set b : ℕ → ℝ := fun j ↦ Ring.choose (p / 2) j ^ 2 with hb
  have h := (hasSum_nat_add_iff' 2).2 (hasSum_choose_sq_mul_pow hp hx)
  have hS := hasSum_choose_sq hp
  have h2 : ∑ i ∈ Finset.range 2, Ring.choose (p / 2) i ^ 2 * x ^ (2 * i) =
      1 + (p / 2) ^ 2 * x ^ 2 := by
    simp [Finset.sum_range_succ]
  rw [h2] at h
  refine ⟨h.nonneg fun j ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hx.1 _), ?_⟩
  have hs := (summable_nat_add_iff 2).2 hS.summable
  have hle : ∑' j, b (j + 2) ≤ midBinom p := by
    have h3 := hS.summable.sum_add_tsum_nat_add 2
    rw [hS.tsum_eq] at h3
    have : 0 ≤ ∑ i ∈ Finset.range 2, b i := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    simp only [hb] at this ⊢
    linarith
  refine (hasSum_le (fun j ↦ ?_) h (hs.hasSum.mul_left (x ^ 4))).trans
    (mul_le_mul_of_nonneg_left hle (pow_nonneg hx.1 _))
  rw [mul_comm (x ^ 4)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.1 hx.2 (by omega)) (sq_nonneg _)

/-- The necessary condition `p ≤ 4/q` (the paper prints `p ≥ 4/q`): for `1 ≤ q ≤ 2` and
`p > 4/q` the inequality `‖φ‖_{H^p} ≤ ‖φ‖_{(H^q)*}` fails for some linear `φ`. -/
theorem exists_dualNorm_lt_eLpNorm {q : ℝ} (hq : q ∈ Icc (1 : ℝ) 2) {p : ℝ≥0∞}
    (hp : .ofReal (4 / q) < p) :
    ∃ c₁ c₂ : ℂ, (c₁, c₂) ≠ (0, 0) ∧
      dualNorm (.ofReal q) (linForm c₁ c₂) < eLpNorm (linForm c₁ c₂) p haarTorus := by
  obtain ⟨p', -, h4, h5⟩ := ENNReal.lt_iff_exists_real_btwn.1 hp
  have hq0 : 0 < q := zero_lt_one.trans_le hq.1
  have h4q : 4 / q < p' := (ENNReal.ofReal_lt_ofReal_iff'.1 h4).1
  have hp0 : 0 < p' := (div_pos four_pos hq0).trans h4q
  by_contra hcon
  push Not at hcon
  set a : ℝ := 2 / q - 1 with ha
  have ha0 : 0 ≤ a := by
    rw [ha, sub_nonneg, one_le_div hq0]
    exact hq.2
  have ha1 : a ≤ 1 := by
    have : 2 / q ≤ 2 := div_le_self zero_le_two hq.1
    linarith
  set b : ℝ := 1 - 1 / q with hb
  have hineq : ∀ u ∈ Ioo (0 : ℝ) (1 / 4),
      (1 - a * u) ^ p' * (1 + p' ^ 2 * u / 4) - (1 + u) ^ (p' * b) ≤ 0 := by
    intro u hu
    set ε := √u
    have hε2 : ε ^ 2 = u := Real.sq_sqrt hu.1.le
    have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
    have hε12 : ε ≤ 1 / 2 := by nlinarith [hu.2]
    set A := 1 - a * u with hA
    have hA34 : 3 / 4 ≤ A := by nlinarith [hu.1, hu.2]
    have hA0 : 0 < A := by linarith
    have hδ : ε / A ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hε0 hA0.le, (div_le_one hA0).2 (by linarith)⟩
    have h1 := dualNorm_testForm_le (q := q) (ε := ε) hq.1 ⟨hε0, by linarith⟩
    rw [hε2, ← ha, ← hA, ← hb] at h1
    have h2 : eLpNorm (linForm (-ε) (A : ℝ)) (.ofReal p') haarTorus ≤
        eLpNorm (linForm (-ε) (A : ℝ)) p haarTorus := eLpNorm_le_eLpNorm_of_exponent_le h5.le
    have h3 := (hcon (-ε) (A : ℝ) (by simp [hA0.ne'])).trans h1
    have h6 := ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg (by linarith [hu.1]) _)
      (h2.trans h3)
    rw [toReal_eLpNorm_testForm _ _ hA0, abs_of_nonneg hε0] at h6
    have h7 := Real.rpow_le_rpow (mul_nonneg hA0.le ENNReal.toReal_nonneg) h6 hp0.le
    rw [Real.mul_rpow hA0.le ENNReal.toReal_nonneg, ← Real.rpow_mul (by linarith [hu.1]),
      mul_comm b] at h7
    refine sub_nonpos.2 (le_trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hA0.le _)) h7)
    have h8 := (remainder_mem_Icc hp0 hδ).1
    have h9 : u ≤ (ε / A) ^ 2 := by
      rw [div_pow, hε2, le_div_iff₀ (pow_pos hA0 2)]
      have : A ^ 2 ≤ 1 := pow_le_one₀ hA0.le (by nlinarith [hu.1])
      nlinarith [hu.1]
    nlinarith [mul_le_mul_of_nonneg_left h9 (sq_nonneg (p' / 2))]
  have hlin : HasDerivAt (fun u : ℝ ↦ 1 - a * u) (-a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).const_sub 1
  have h1 := hlin.rpow_const (p := p') (Or.inl (by simp))
  have h2 := (((hasDerivAt_id (0 : ℝ)).const_mul (p' ^ 2)).div_const 4).const_add 1
  have h3 := ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (p := p' * b) (Or.inl (by simp))
  have hder : HasDerivAt (fun u : ℝ ↦ (1 - a * u) ^ p' * (1 + p' ^ 2 * u / 4) -
      (1 + u) ^ (p' * b)) (-a * p' + p' ^ 2 / 4 - p' * b) 0 := by
    refine ((h1.mul h2).sub h3).congr_deriv ?_
    simp
  have hle : -a * p' + p' ^ 2 / 4 - p' * b ≤ 0 := by
    refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hder).mono_left
      (nhdsGT_le_nhdsNE 0)) ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with u hu
    rw [slope_def_field]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by linarith [hu.1])
    simpa using hineq u hu
  have : p' * (p' - 4 / q) ≤ 0 := by
    have e : -a * p' + p' ^ 2 / 4 - p' * b = p' * (p' - 4 / q) / 4 := by
      rw [ha, hb]
      ring
    linarith
  exact this.not_gt (mul_pos hp0 (sub_pos.2 h4q))

/-- `(1 + x)^s = 1 + s x + O(x²)`. -/
private theorem one_add_rpow_isBigO (s : ℝ) :
    (fun x : ℝ ↦ (1 + x) ^ s - (1 + s * x)) =O[𝓝 0] fun x ↦ x ^ 2 := by
  have h := (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := s)).isBigO_sub_partialSum_pow 2
  simp only [zero_add, Real.norm_eq_abs, sq_abs] at h
  refine h.congr_left fun x ↦ ?_
  simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, binomialSeries, mul_comm]

/-- The expansion of the paper: `‖-ε z₁ + (1 - ε²) z₂‖_p = 1 + (p/4 - 1) ε² + O(ε⁴)`. -/
theorem eLpNorm_testForm_isBigO {p : ℝ} (hp : 1 ≤ p) : (fun ε : ℝ ↦
    (eLpNorm (linForm (-ε) (1 - ε ^ 2 : ℝ)) (.ofReal p) haarTorus).toReal -
      (1 + (p / 4 - 1) * ε ^ 2)) =O[𝓝 0] fun ε ↦ ε ^ 4 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hsq : Tendsto (fun ε : ℝ ↦ -ε ^ 2) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun ε : ℝ ↦ -ε ^ 2).tendsto' 0 0 (by simp)
  have hpow (s : ℝ) : (fun ε : ℝ ↦ (1 - ε ^ 2) ^ s - (1 - s * ε ^ 2)) =O[𝓝 0]
      fun ε ↦ ε ^ 4 := by
    refine ((one_add_rpow_isBigO s).comp_tendsto hsq).congr (fun ε ↦ ?_) (fun ε ↦ ?_)
    · simp only [Function.comp_apply, ← sub_eq_add_neg, mul_neg]
    · simp only [Function.comp_apply]
      ring
  have h42 : (fun ε : ℝ ↦ ε ^ 4) =O[𝓝 0] fun ε ↦ ε ^ 2 :=
    (Asymptotics.isLittleO_pow_pow (by norm_num : 2 < 4)).isBigO
  have hpow2 : (fun ε : ℝ ↦ (1 - ε ^ 2) ^ (p - 2) - 1) =O[𝓝 0] fun ε ↦ ε ^ 2 := by
    refine (((hpow (p - 2)).trans h42).sub
      ((Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 2) (𝓝 0)).const_mul_left (p - 2))).congr_left
      fun ε ↦ by ring
  set N : ℝ → ℝ := fun ε ↦
    (eLpNorm (linForm (-ε) (1 - ε ^ 2 : ℝ)) (.ofReal p) haarTorus).toReal with hN
  set R : ℝ → ℝ := fun ε ↦ (eLpNorm (linForm 1 (|ε| / (1 - ε ^ 2) : ℝ)) (.ofReal p)
    haarTorus).toReal ^ p - (1 + (p / 2) ^ 2 * (|ε| / (1 - ε ^ 2)) ^ 2) with hR
  have hsmall : ∀ᶠ ε : ℝ in 𝓝 0, |ε| < 1 / 2 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    simpa using hε
  have hA : ∀ ε : ℝ, |ε| < 1 / 2 → 3 / 4 ≤ 1 - ε ^ 2 := fun ε hε ↦ by
    nlinarith [sq_abs ε, abs_nonneg ε]
  have hRO : R =O[𝓝 0] fun ε ↦ ε ^ 4 := by
    refine Asymptotics.IsBigO.of_bound (4 * midBinom p) ?_
    filter_upwards [hsmall] with ε hε
    have h34 := hA ε hε
    have hA0 : 0 < 1 - ε ^ 2 := by linarith
    have hδ : |ε| / (1 - ε ^ 2) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (abs_nonneg _) hA0.le, (div_le_one hA0).2 (by linarith)⟩
    have h := remainder_mem_Icc hp0 hδ
    have hM : 0 ≤ midBinom p :=
      (hasSum_choose_sq hp0).nonneg fun _ ↦ sq_nonneg _
    have h4 : (|ε| / (1 - ε ^ 2)) ^ 4 ≤ 4 * ε ^ 4 := by
      rw [div_pow, (by decide : Even 4).pow_abs, div_le_iff₀ (pow_pos hA0 4)]
      have h5 : (3 / 4 : ℝ) ^ 4 ≤ (1 - ε ^ 2) ^ 4 := pow_le_pow_left₀ (by norm_num) h34 4
      nlinarith [mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 4 * ε ^ 4 by positivity),
        show (0 : ℝ) ≤ ε ^ 4 by positivity]
    rw [Real.norm_of_nonneg h.1, Real.norm_of_nonneg (by positivity)]
    exact h.2.trans ((mul_le_mul_of_nonneg_right h4 hM).trans_eq (by ring))
  have hbdd : (fun ε : ℝ ↦ (1 - ε ^ 2) ^ p) =O[𝓝 0] fun _ ↦ (1 : ℝ) := by
    refine Filter.Tendsto.isBigO_one ℝ (c := (1 - 0 ^ 2) ^ p) ?_
    exact ((by fun_prop : Continuous fun ε : ℝ ↦ 1 - ε ^ 2).tendsto 0).rpow_const
      (Or.inr hp0.le)
  set X : ℝ → ℝ := fun ε ↦ N ε ^ p - 1 with hX
  have hXmain : (fun ε ↦ X ε - (p ^ 2 / 4 - p) * ε ^ 2) =O[𝓝 0] fun ε ↦ ε ^ 4 := by
    have h2 : (fun ε : ℝ ↦ p ^ 2 / 4 * (ε ^ 2 * ((1 - ε ^ 2) ^ (p - 2) - 1))) =O[𝓝 0]
        fun ε ↦ ε ^ 4 :=
      (((Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 2) (𝓝 0)).mul hpow2).congr_right
        fun ε ↦ by ring).const_mul_left _
    have h3 : (fun ε : ℝ ↦ (1 - ε ^ 2) ^ p * R ε) =O[𝓝 0] fun ε ↦ ε ^ 4 :=
      (hbdd.mul hRO).congr_right fun ε ↦ one_mul _
    refine (((hpow p).add h2).add h3).congr' ?_ EventuallyEq.rfl
    filter_upwards [hsmall] with ε hε
    have hA0 : 0 < 1 - ε ^ 2 := by linarith [hA ε hε]
    have e : N ε ^ p = (1 - ε ^ 2) ^ p *
        (1 + (p / 2) ^ 2 * (|ε| / (1 - ε ^ 2)) ^ 2 + R ε) := by
      simp only [hN, hR]
      rw [toReal_eLpNorm_testForm _ _ hA0, Real.mul_rpow hA0.le ENNReal.toReal_nonneg,
        add_sub_cancel]
    simp only [hX, e, Real.rpow_sub hA0, Real.rpow_two, div_pow, sq_abs]
    field_simp
    ring
  have hX2 : X =O[𝓝 0] fun ε ↦ ε ^ 2 :=
    ((hXmain.trans h42).add ((Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 2) (𝓝 0)).const_mul_left
      (p ^ 2 / 4 - p))).congr_left fun ε ↦ by ring
  have hX0 : Tendsto X (𝓝 0) (𝓝 0) :=
    hX2.trans_tendsto ((by fun_prop : Continuous fun ε : ℝ ↦ ε ^ 2).tendsto' 0 0 (by simp))
  have hroot : (fun ε ↦ (1 + X ε) ^ p⁻¹ - (1 + p⁻¹ * X ε)) =O[𝓝 0] fun ε ↦ ε ^ 4 :=
    ((one_add_rpow_isBigO p⁻¹).comp_tendsto hX0).trans
      ((hX2.pow 2).congr_right fun ε ↦ by ring)
  refine (hroot.add (hXmain.const_mul_left p⁻¹)).congr_left fun ε ↦ ?_
  have e : (1 + X ε) ^ p⁻¹ = N ε := by
    rw [hX, add_sub_cancel, Real.rpow_rpow_inv ENNReal.toReal_nonneg hp0.ne']
  rw [e, hN]
  field_simp
  ring

/-- **Theorem 3 (b)**: the lower bound in (3) is false for the norm of `H^p`, `4 < p ≤ ∞`. -/
theorem theorem3_b {p : ℝ≥0∞} (hp : 4 < p) : ∃ c₁ c₂ : ℂ, (c₁, c₂) ≠ (0, 0) ∧
    dualNorm 1 (linForm c₁ c₂) / eLpNorm (linForm c₁ c₂) p haarTorus < 1 := by
  obtain ⟨c₁, c₂, hc, h⟩ := exists_dualNorm_lt_eLpNorm (q := 1) ⟨le_rfl, one_le_two⟩ (p := p)
    (by simpa using hp)
  rw [ENNReal.ofReal_one] at h
  refine ⟨c₁, c₂, hc, ENNReal.div_lt_of_lt_mul ?_⟩
  rwa [one_mul]

/-- The space `P₁ L^∞(𝕋²)` consists of the bounded functions with Fourier coefficients supported
on the line `α₁ + α₂ = 1`. -/
theorem exists_homProj_ae_eq_iff {f : UnitAddTorus (Fin 2) → ℂ} (hf : MemLp f ∞ haarTorus) :
    (∃ h, MemLp h ∞ haarTorus ∧ homProj h =ᵐ[haarTorus] f) ↔
      ∀ α : Fin 2 → ℤ, α 0 + α 1 ≠ 1 → mFourierCoeff f α = 0 := by
  have hfi : Integrable f haarTorus := hf.integrable le_top
  constructor
  · rintro ⟨h, hh, he⟩ α hα
    have e : mFourierCoeff f α = mFourierCoeff (homProj h) α :=
      integral_congr_ae (he.mono fun t ht ↦ by simp only [ht])
    rw [e, mFourierCoeff_homProj (hh.integrable le_top), ite_eq_right hα]
  · intro h
    refine ⟨f, hf, ae_eq_of_coeff
      ((memLp_homProj le_top hf).integrable le_top) hfi fun α ↦ ?_⟩
    rw [mFourierCoeff_homProj hfi]
    split_ifs with hα
    · rfl
    · exact (h α hα).symm

/-- `‖φ‖_{H⁴} ≤ ‖φ‖_{(H¹)*}` for every linear function `φ`. -/
private theorem eLpNorm_four_le_dualNorm (c₁ c₂ : ℂ) :
    eLpNorm (linForm c₁ c₂) 4 haarTorus ≤ dualNorm 1 (linForm c₁ c₂) := by
  by_cases hc : (c₁, c₂) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
    have : linForm 0 0 = 0 := funext fun t ↦ by simp [linForm]
    simp [this]
  · have h := (theorem3 hc).1
    rwa [ENNReal.le_div_iff_mul_le (Or.inl (eLpNorm_linForm_ne_zero four_ne_zero hc))
      (Or.inl (eLpNorm_linForm_ne_top _ _ _)), one_mul] at h

/-- The norms of a linear function increase with the exponent. -/
private theorem eLpNorm_linForm_mono {p r : ℝ≥0∞} (h : p ≤ r) (c₁ c₂ : ℂ) :
    eLpNorm (linForm c₁ c₂) p haarTorus ≤ eLpNorm (linForm c₁ c₂) r haarTorus :=
  eLpNorm_le_eLpNorm_of_exponent_le h

/-- The inequality (25), `‖P f‖_{H^p} ≤ ‖f‖_∞`, holds for every `f ∈ P₁ L^∞(𝕋²)` if and only if
`p ≤ 4`. -/
theorem rieszProj_contractive_iff {p : ℝ≥0∞} :
    (∀ h g : UnitAddTorus (Fin 2) → ℂ, MemLp h ∞ haarTorus → IsRieszProj (homProj h) g →
      eLpNorm g p haarTorus ≤ eLpNorm (homProj h) ∞ haarTorus) ↔ p ≤ 4 := by
  constructor
  · intro h
    by_contra hp
    obtain ⟨c₁, c₂, hc, hlt⟩ := theorem3_b (not_le.1 hp)
    have hlt' : dualNorm 1 (linForm c₁ c₂) < eLpNorm (linForm c₁ c₂) p haarTorus := by
      by_contra hle
      refine hlt.not_ge ?_
      have hp0 : p ≠ 0 := (zero_lt_four.trans (not_le.1 hp)).ne'
      rw [ENNReal.le_div_iff_mul_le (Or.inl (eLpNorm_linForm_ne_zero hp0 hc))
        (Or.inl (eLpNorm_linForm_ne_top _ _ _)), one_mul]
      exact not_lt.1 hle
    obtain ⟨ψ, hψ, hP, hnorm⟩ := exists_isRieszProj_eLpNorm_eq (p := 1) (q := ∞)
      ENNReal.one_ne_top (isAnalyticPoly_linForm c₁ c₂)
    have hP' : IsRieszProj (homProj ψ) (linForm c₁ c₂) := by
      refine ⟨(memLp_homProj le_top hψ).integrable le_top, integrable_linForm _ _, fun α ↦ ?_⟩
      rw [mFourierCoeff_homProj (hψ.integrable le_top), hP.coeff_eq]
      split_ifs with h0 h1
      · rfl
      · have e := hP.coeff_eq α
        rw [ite_eq_left h0, mFourierCoeff_linForm_eq_zero _ _ h1] at e
        exact e.symm
      · rfl
    refine hlt'.not_ge ((h ψ _ hψ hP').trans ?_)
    exact (eLpNorm_homProj_le le_top ψ).trans hnorm.le
  · intro hp h g hh hP
    set a := mFourierCoeff h (Pi.single 0 1)
    set b := mFourierCoeff h (Pi.single 1 1)
    have hhi : Integrable h haarTorus := hh.integrable le_top
    have hg : g =ᵐ[haarTorus] linForm a b := by
      refine ae_eq_of_coeff hP.integrable_right
        (integrable_linForm a b) fun α ↦ ?_
      rw [hP.coeff_eq, mFourierCoeff_homProj hhi]
      split_ifs with h0 h1
      · rcases eq_single_of_nonneg h0 h1 with rfl | rfl
        · simp [mFourierCoeff_linForm, a]
        · have hne : (Pi.single 1 1 : Fin 2 → ℤ) ≠ Pi.single 0 1 := by
            intro h
            simpa using congrFun h 0
          simp [mFourierCoeff_linForm, hne, b]
      · exact (mFourierCoeff_linForm_eq_zero _ _ h1).symm
      · exact ((memHardy_linForm 2 a b).coeff_eq_zero α h0).symm
    have hP' : IsRieszProj (homProj h) (linForm a b) := by
      refine ⟨hP.integrable_left, integrable_linForm a b, fun α ↦ ?_⟩
      rw [← hP.coeff_eq α]
      exact integral_congr_ae (hg.mono fun t ht ↦ by simp only [ht])
    rw [eLpNorm_congr_ae hg]
    exact (eLpNorm_linForm_mono hp a b).trans ((eLpNorm_four_le_dualNorm a b).trans
      (dualNorm_le_eLpNorm (q := ∞) ENNReal.one_ne_top (isAnalyticPoly_linForm a b) hP'))

/-- The largest exponent is 4 for `q = 1`. -/
theorem forall_eLpNorm_le_dualNorm_one_iff {p : ℝ≥0∞} :
    (∀ c₁ c₂ : ℂ, eLpNorm (linForm c₁ c₂) p haarTorus ≤ dualNorm 1 (linForm c₁ c₂)) ↔ p ≤ 4 := by
  constructor
  · intro h
    by_contra hp
    obtain ⟨c₁, c₂, -, hlt⟩ := exists_dualNorm_lt_eLpNorm (q := 1) ⟨le_rfl, one_le_two⟩ (p := p)
      (by simpa using not_le.1 hp)
    rw [ENNReal.ofReal_one] at hlt
    exact hlt.not_ge (h c₁ c₂)
  · exact fun hp c₁ c₂ ↦ (eLpNorm_linForm_mono hp c₁ c₂).trans (eLpNorm_four_le_dualNorm c₁ c₂)

/-- `‖φ‖_{(H²)*} = ‖φ‖₂` for a linear function `φ`. -/
private theorem dualNorm_two_linForm (c₁ c₂ : ℂ) :
    dualNorm 2 (linForm c₁ c₂) = eLpNorm (linForm c₁ c₂) 2 haarTorus := by
  refine le_antisymm (dualNorm_le_eLpNorm (q := 2) ENNReal.ofNat_ne_top
    (isAnalyticPoly_linForm _ _) (isRieszProj_linForm _ _)) ?_
  by_cases hc : (c₁, c₂) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
    have : linForm 0 0 = 0 := funext fun t ↦ by simp [linForm]
    simp [this]
  set S := ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 with hS
  have hn : eLpNorm (linForm c₁ c₂) 2 haarTorus = .ofReal √S := eLpNorm_linForm_two _ _
  have hpair : ‖pairing (linForm c₁ c₂) (linForm c₁ c₂)‖ₑ = .ofReal √S * .ofReal √S := by
    have e : pairing (linForm c₁ c₂) (linForm c₁ c₂) = (S : ℂ) := by
      rw [pairing_linForm, Complex.mul_conj', Complex.mul_conj', hS]
      push_cast
      ring
    have hS0 : 0 ≤ S := by positivity
    rw [e, ← ofReal_norm, Complex.norm_of_nonneg hS0,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt hS0]
  have h := eNorm_pairing_le one_le_two (memHardy_linForm 2 c₁ c₂) (linForm c₁ c₂)
  rw [hpair, hn] at h
  rw [hn]
  refine (ENNReal.mul_le_mul_iff_left ?_ ENNReal.ofReal_ne_top).1 h
  rw [← hn]
  exact eLpNorm_linForm_ne_zero two_ne_zero hc

/-- The largest exponent is 2 for `q = 2`. -/
theorem forall_eLpNorm_le_dualNorm_two_iff {p : ℝ≥0∞} :
    (∀ c₁ c₂ : ℂ, eLpNorm (linForm c₁ c₂) p haarTorus ≤ dualNorm 2 (linForm c₁ c₂)) ↔ p ≤ 2 := by
  constructor
  · intro h
    by_contra hp
    obtain ⟨c₁, c₂, -, hlt⟩ := exists_dualNorm_lt_eLpNorm (q := 2) ⟨one_le_two, le_rfl⟩ (p := p)
      (by
        rw [show (4 : ℝ) / 2 = 2 by norm_num, ENNReal.ofReal_ofNat]
        exact not_le.1 hp)
    rw [ENNReal.ofReal_ofNat] at hlt
    exact hlt.not_ge (h c₁ c₂)
  · intro hp c₁ c₂
    rw [dualNorm_two_linForm]
    exact eLpNorm_linForm_mono hp c₁ c₂

/-- `‖z₁ + z₂‖_p = binom(p, p/2)^{1/p}`. -/
private theorem eLpNorm_linForm_one_one_eq {p : ℝ} (hp : 0 < p) :
    eLpNorm (linForm 1 1) (.ofReal p) haarTorus = .ofReal (midBinom p ^ p⁻¹) := by
  rw [← eLpNorm_linForm_one_one hp, Real.rpow_rpow_inv ENNReal.toReal_nonneg hp.ne',
    ENNReal.ofReal_toReal (eLpNorm_linForm_ne_top _ _ _)]

private theorem midBinom_pos {p : ℝ} (hp : 0 < p) : 0 < midBinom p :=
  div_pos (Real.Gamma_pos_of_pos (by linarith)) (pow_pos (Real.Gamma_pos_of_pos (by linarith)) 2)

/-- The upper bound of the question is the quotient of the norms of `z₁ + z₂`, `1 ≤ q ≤ 2`. -/
theorem dualNorm_div_eLpNorm_one_one {q : ℝ} (hq : q ∈ Icc (1 : ℝ) 2) :
    dualNorm (.ofReal q) (linForm 1 1) / eLpNorm (linForm 1 1) (.ofReal (4 / q)) haarTorus =
      .ofReal (2 * midBinom q ^ (-1 / q) * midBinom (4 / q) ^ (-q / 4)) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq.1
  have h4q : 0 < 4 / q := div_pos four_pos hq0
  have h1 : (1 : ℝ≥0∞) ≤ .ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hq.1
  have ha := midBinom_pos hq0
  have hb := midBinom_pos h4q
  have ha' := Real.rpow_pos_of_pos ha q⁻¹
  have hb' := Real.rpow_pos_of_pos hb (4 / q)⁻¹
  rw [dualNorm_linForm_one_one h1, eLpNorm_linForm_one_one_eq hq0,
    eLpNorm_linForm_one_one_eq h4q, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_div_of_pos ha', ← ENNReal.ofReal_div_of_pos hb', neg_div, neg_div,
    Real.rpow_neg ha.le, Real.rpow_neg hb.le, inv_div, one_div, div_eq_mul_inv, div_eq_mul_inv]

/-- The answer to the question is affirmative for `q = 1`: this is Theorem 3. -/
theorem questionAt_one : QuestionAt 1 := by
  intro c₁ c₂ hc
  have h4 : midBinom 4 = 6 := by
    have h5 : Real.Gamma (4 + 1) = 24 := by
      rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    have h3 : Real.Gamma (4 / 2 + 1) = 2 := by
      rw [show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    rw [midBinom, h5, h3]
    norm_num
  have e : 2 * midBinom 1 ^ (-1 / 1 : ℝ) * midBinom (4 / 1) ^ (-1 / 4 : ℝ) =
      π / (2 * 6 ^ (1 / 4 : ℝ)) := by
    have := Real.pi_pos
    rw [div_one, div_one, midBinom_one, h4, Real.rpow_neg_one, neg_div,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 6)]
    field_simp
    ring
  rw [e, ENNReal.ofReal_one, show (4 : ℝ) / 1 = 4 by norm_num, ENNReal.ofReal_ofNat]
  exact theorem3 hc

/-- The answer to the question is affirmative for `q = 2`. -/
theorem questionAt_two : QuestionAt 2 := by
  intro c₁ c₂ hc
  have h2 : midBinom 2 = 2 := by
    have h3 : Real.Gamma (2 + 1) = 2 := by
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    have h1 : Real.Gamma (2 / 2 + 1) = 1 := by
      rw [show (2 : ℝ) / 2 + 1 = 2 by norm_num, Real.Gamma_two]
    rw [midBinom, h3, h1]
    norm_num
  have e : 2 * midBinom 2 ^ (-1 / 2 : ℝ) * midBinom (4 / 2) ^ (-2 / 4 : ℝ) = 1 := by
    rw [show (4 : ℝ) / 2 = 2 by norm_num, show (-2 : ℝ) / 4 = -1 / 2 by norm_num, h2, mul_assoc,
      ← Real.rpow_add two_pos, show (-1 : ℝ) / 2 + -1 / 2 = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  rw [e, ENNReal.ofReal_one, show (4 : ℝ) / 2 = 2 by norm_num, ENNReal.ofReal_ofNat,
    dualNorm_two_linForm, ENNReal.div_self (eLpNorm_linForm_ne_zero two_ne_zero hc)
    (eLpNorm_linForm_ne_top _ _ _)]
  exact ⟨le_rfl, le_rfl⟩

end SchwarzConverse
