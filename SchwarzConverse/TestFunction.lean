/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SchwarzConverse.Duality
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# The test function of the end of Section 3

`ψ(z) = z₂ (1 - ε w) (1 - ε conj(w))^{1-2/q}`, `w = z₁ conj(z₂)`, its Riesz projection, which is
linear, and the resulting upper bound for the norm of that linear function in `(H^q)*`.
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

/-- `1 - ε e^{2πit}` is in the slit plane. -/
private theorem one_sub_mem_slitPlane {ε : ℝ} (hε : ε ∈ Ico (0 : ℝ) 1) (t : UnitAddCircle) :
    1 - (ε : ℂ) * toCircle t ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
  rw [Complex.sub_re, Complex.one_re, sub_pos]
  exact (Complex.re_le_norm _).trans_lt ((norm_mul_toCircle hε.1 t).trans_lt hε.2)

/-- `1 / (1 - ε z)^ϱ` is continuous on the circle. -/
private theorem continuous_binom (ϱ : ℝ) {ε : ℝ} (hε : ε ∈ Ico (0 : ℝ) 1) :
    Continuous fun t : UnitAddCircle ↦ 1 / (1 - (ε : ℂ) * toCircle t) ^ (ϱ : ℂ) := by
  have h : Continuous fun t : UnitAddCircle ↦ 1 - (ε : ℂ) * toCircle t :=
    continuous_const.sub (continuous_const.mul continuous_coe_toCircle)
  refine continuous_const.div (h.cpow continuous_const (one_sub_mem_slitPlane hε)) fun t ↦ ?_
  exact Complex.cpow_ne_zero_iff.2 (Or.inl (Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hε t)))

/-- The test function is continuous. -/
private theorem continuous_testFun (ϱ : ℝ) {ε : ℝ} (hε : ε ∈ Ico (0 : ℝ) 1) :
    Continuous (testFun ϱ ε) :=
  (continuous_const.sub (continuous_const.mul continuous_coe_toCircle)).mul
    (Complex.continuous_conj.comp (continuous_binom ϱ hε))

/-- The modulus of the test function is `|1 - ε z|^{1-ϱ}`. -/
private theorem norm_testFun (ϱ : ℝ) {ε : ℝ} (hε : ε ∈ Ico (0 : ℝ) 1) (t : UnitAddCircle) :
    ‖testFun ϱ ε t‖ = ‖1 - (ε : ℂ) * toCircle t‖ ^ (1 - ϱ) := by
  have h0 : 0 < ‖1 - (ε : ℂ) * toCircle t‖ :=
    norm_pos_iff.2 (Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hε t))
  rw [testFun, norm_mul, RCLike.norm_conj, norm_div, norm_one, Complex.norm_cpow_real,
    Real.rpow_sub h0, Real.rpow_one, mul_one_div]

/-- The norm of `1 - ε z` in `L²(𝕋)`. -/
private theorem integral_norm_sq_one_sub (ε : ℝ) :
    ∫ t : UnitAddCircle, ‖1 - (ε : ℂ) * toCircle t‖ ^ 2 ∂haarAddCircle = 1 + ε ^ 2 := by
  have h : Integrable (fun t : UnitAddCircle ↦ (toCircle t : ℂ)) haarAddCircle :=
    continuous_coe_toCircle.integrable_of_compactSpace
  have hre : ∫ t : UnitAddCircle, (toCircle t : ℂ).re ∂haarAddCircle = 0 := by
    have h1 := integral_re h
    simp only [RCLike.re_to_complex] at h1
    have h0 : ∫ t : UnitAddCircle, (toCircle t : ℂ) ∂haarAddCircle = 0 := by
      simpa [AddCircle.fourierCoeff] using congrFun (AddCircle.fourierCoeff_fourier (T := 1) 1) 0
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
    (continuous_const.mul (AddCircle.fourier _).continuous).integrable_of_compactSpace
  have h1 := hasSum_integral_of_summable_integral_norm hFi (by simpa [hFn] using hsum)
  have h2 (t : UnitAddCircle) : ∑' n, F n t =
      AddCircle.fourier (-m) t • (1 / (1 - (ε : ℂ) * toCircle t) ^ (ϱ : ℂ)) := by
    have h := hp.hasSum (y := (ε : ℂ) * toCircle t) (by
      rw [← ENNReal.ofReal_one, Metric.eball_ofReal, mem_ball_zero_iff]
      exact (norm_mul_toCircle hε.1 t).trans_lt hε.2)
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
    have h : ∫ t : UnitAddCircle, AddCircle.fourier ((n : ℤ) - m) t ∂haarAddCircle =
        if (n : ℤ) = m then 1 else 0 := by
      simpa [AddCircle.fourierCoeff, Pi.single_apply, eq_comm (a := (0 : ℤ)), sub_eq_zero]
        using congrFun (AddCircle.fourierCoeff_fourier (T := 1) ((n : ℤ) - m)) 0
    simp only [hF]
    rw [integral_const_mul, h, mul_ite, mul_one, mul_zero]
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
      (continuous_binom ϱ hε))).integrable_of_compactSpace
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
      continuous_coe_toCircle.comp (continuous_apply 1)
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
      (fun y ↦ AddCircle.fourier (1 - α 0 - α 1) y)]
  have hchar : ∫ y : UnitAddCircle, AddCircle.fourier (1 - α 0 - α 1) y ∂haarAddCircle =
      if 1 - α 0 - α 1 = 0 then 1 else 0 := by
    simpa [AddCircle.fourierCoeff, Pi.single_apply, eq_comm (a := (0 : ℤ))]
      using congrFun (AddCircle.fourierCoeff_fourier (T := 1) (1 - α 0 - α 1)) 0
  have h01 : 1 - α 0 - α 1 = 0 ↔ α 0 + α 1 = 1 := by omega
  rw [hchar]
  simp only [h01, AddCircle.fourierCoeff, mul_ite, mul_one, mul_zero]

/-- A linear function has no Fourier coefficients off the line `α₁ + α₂ = 1`. -/
theorem mFourierCoeff_linForm_eq_zero (a b : ℂ) {α : Fin 2 → ℤ} (h : α 0 + α 1 ≠ 1) :
    mFourierCoeff (linForm a b) α = 0 := by
  rw [mFourierCoeff_linForm, ite_eq_right, ite_eq_right]
  · rintro rfl
    simp at h
  · rintro rfl
    simp at h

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
      continuous_coe_toCircle.comp (continuous_apply 1)
    exact h1.mul hkw
  have hP : IsRieszProj ψ (linForm (-ε) (1 - ϱ * ε ^ 2 : ℝ)) := by
    refine ⟨hψc.integrable_of_compactSpace, integrable_linForm _ _,
      fun α ↦ ?_⟩
    rw [hψ, mFourierCoeff_mul_comp_sub (continuous_testFun ϱ hε)]
    split_ifs with h0 h1
    · rcases eq_single_of_add_eq_one h0 h1 with rfl | rfl
      · simp [mFourierCoeff_linForm, (fourierCoeff_testFun ϱ hε).2]
      · have hne : (Pi.single 1 1 : Fin 2 → ℤ) ≠ Pi.single 0 1 := by decide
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

end SchwarzConverse
