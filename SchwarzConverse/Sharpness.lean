/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SchwarzConverse.Main
public import SchwarzConverse.TestFunction

/-!
# Theorem 3 (b) and the exponents `q` between 1 and 2 (end of Section 3)
-/

open MeasureTheory Set Filter Topology AddCircle UnitAddTorus
open scoped ENNReal NNReal Real ComplexConjugate

public section

namespace SchwarzConverse

/-- `‖-ε z₁ + A z₂‖_p = A ‖z₁ + (|ε| / A) z₂‖_p` for `A > 0`. -/
private theorem toReal_eLpNorm_testForm (p : ℝ≥0∞) (ε : ℝ) {A : ℝ} (hA : 0 < A) :
    (eLpNorm (linForm (-ε) (A : ℝ)) p haarTorus).toReal =
      A * (eLpNorm (linForm 1 (|ε| / A : ℝ)) p haarTorus).toReal := by
  have hA' : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hA.ne'
  have e : linForm (|ε| : ℝ) (A : ℝ) =
      linForm ((A : ℂ) * (|ε| / A : ℝ)) ((A : ℂ) * 1) := by
    rw [mul_one, Complex.ofReal_div, mul_div_cancel₀ _ hA']
  rw [eLpNorm_linForm_norm, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg hA.le, e, eLpNorm_linForm_mul, eLpNorm_linForm_swap, ENNReal.toReal_mul,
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

/-- If `‖φ‖_p ≤ ‖φ‖_{(H^q)*}` for every linear `φ`, then the test functions give an inequality in
`u = ε²`. -/
private theorem testForm_ineq {q p' : ℝ} (hq : q ∈ Icc (1 : ℝ) 2) (hp0 : 0 < p') {p : ℝ≥0∞}
    (h5 : .ofReal p' < p)
    (h : ∀ c₁ c₂ : ℂ, (c₁, c₂) ≠ (0, 0) →
      eLpNorm (linForm c₁ c₂) p haarTorus ≤ dualNorm (.ofReal q) (linForm c₁ c₂)) :
    ∀ u ∈ Ioo (0 : ℝ) (1 / 4), (1 - (2 / q - 1) * u) ^ p' * (1 + p' ^ 2 * u / 4) -
      (1 + u) ^ (p' * (1 - 1 / q)) ≤ 0 := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq.1
  set a : ℝ := 2 / q - 1 with ha
  have ha0 : 0 ≤ a := by
    rw [ha, sub_nonneg, one_le_div hq0]
    exact hq.2
  have ha1 : a ≤ 1 := by
    have : 2 / q ≤ 2 := div_le_self zero_le_two hq.1
    linarith
  set b : ℝ := 1 - 1 / q with hb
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
  have h3 := (h (-ε) (A : ℝ) (by simp [hA0.ne'])).trans h1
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

/-- The derivative at `0` of the inequality of `testForm_ineq`. -/
private theorem deriv_testForm_ineq {a b p : ℝ}
    (hineq : ∀ u ∈ Ioo (0 : ℝ) (1 / 4),
      (1 - a * u) ^ p * (1 + p ^ 2 * u / 4) - (1 + u) ^ (p * b) ≤ 0) :
    -a * p + p ^ 2 / 4 - p * b ≤ 0 := by
  have hlin : HasDerivAt (fun u : ℝ ↦ 1 - a * u) (-a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).const_sub 1
  have h1 := hlin.rpow_const (p := p) (Or.inl (by simp))
  have h2 := (((hasDerivAt_id (0 : ℝ)).const_mul (p ^ 2)).div_const 4).const_add 1
  have h3 := ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (p := p * b) (Or.inl (by simp))
  have hder : HasDerivAt (fun u : ℝ ↦ (1 - a * u) ^ p * (1 + p ^ 2 * u / 4) -
      (1 + u) ^ (p * b)) (-a * p + p ^ 2 / 4 - p * b) 0 := by
    refine ((h1.mul h2).sub h3).congr_deriv ?_
    simp
  refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hder).mono_left
    (nhdsGT_le_nhdsNE 0)) ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with u hu
  rw [slope_def_field]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by linarith [hu.1])
  simpa using hineq u hu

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
  have h := deriv_testForm_ineq (testForm_ineq hq hp0 h5 hcon)
  have : p' * (p' - 4 / q) ≤ 0 := by
    have e : -(2 / q - 1) * p' + p' ^ 2 / 4 - p' * (1 - 1 / q) = p' * (p' - 4 / q) / 4 := by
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

/-- `(1 - ε²)^s = 1 - s ε² + O(ε⁴)`. -/
private theorem one_sub_sq_rpow_isBigO (s : ℝ) :
    (fun ε : ℝ ↦ (1 - ε ^ 2) ^ s - (1 - s * ε ^ 2)) =O[𝓝 0] fun ε ↦ ε ^ 4 := by
  have hsq : Tendsto (fun ε : ℝ ↦ -ε ^ 2) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun ε : ℝ ↦ -ε ^ 2).tendsto' 0 0 (by simp)
  refine ((one_add_rpow_isBigO s).comp_tendsto hsq).congr (fun ε ↦ ?_) (fun ε ↦ ?_)
  · simp only [Function.comp_apply, ← sub_eq_add_neg, mul_neg]
  · simp only [Function.comp_apply]
    ring

/-- `|ε| < 1/2` for `ε` near `0`, and then `1 - ε² ≥ 3/4`. -/
private theorem eventually_abs_lt_half :
    ∀ᶠ ε : ℝ in 𝓝 0, |ε| < 1 / 2 ∧ 3 / 4 ≤ 1 - ε ^ 2 := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
  have h : |ε| < 1 / 2 := by simpa using hε
  exact ⟨h, by nlinarith [sq_abs ε, abs_nonneg ε]⟩

/-- The terms of (10) from the third one on are `O(ε⁴)` at `x = |ε| / (1 - ε²)`. -/
private theorem remainder_testForm_isBigO {p : ℝ} (hp0 : 0 < p) : (fun ε : ℝ ↦
    (eLpNorm (linForm 1 (|ε| / (1 - ε ^ 2) : ℝ)) (.ofReal p) haarTorus).toReal ^ p -
      (1 + (p / 2) ^ 2 * (|ε| / (1 - ε ^ 2)) ^ 2)) =O[𝓝 0] fun ε ↦ ε ^ 4 := by
  refine Asymptotics.IsBigO.of_bound (4 * midBinom p) ?_
  filter_upwards [eventually_abs_lt_half] with ε ⟨hε, h34⟩
  have hA0 : 0 < 1 - ε ^ 2 := by linarith
  have hδ : |ε| / (1 - ε ^ 2) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (abs_nonneg _) hA0.le, (div_le_one hA0).2 (by linarith)⟩
  have h := remainder_mem_Icc hp0 hδ
  have h4 : (|ε| / (1 - ε ^ 2)) ^ 4 ≤ 4 * ε ^ 4 := by
    rw [div_pow, (by decide : Even 4).pow_abs, div_le_iff₀ (pow_pos hA0 4)]
    have h5 : (3 / 4 : ℝ) ^ 4 ≤ (1 - ε ^ 2) ^ 4 := pow_le_pow_left₀ (by norm_num) h34 4
    nlinarith [mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 4 * ε ^ 4 by positivity),
      show (0 : ℝ) ≤ ε ^ 4 by positivity]
  rw [Real.norm_of_nonneg h.1, Real.norm_of_nonneg (by positivity)]
  exact h.2.trans ((mul_le_mul_of_nonneg_right h4 (midBinom_pos hp0).le).trans_eq (by ring))

/-- `‖-ε z₁ + (1 - ε²) z₂‖_p^p = 1 + (p²/4 - p) ε² + O(ε⁴)`. -/
private theorem rpow_eLpNorm_testForm_isBigO {p : ℝ} (hp0 : 0 < p) : (fun ε : ℝ ↦
    (eLpNorm (linForm (-ε) (1 - ε ^ 2 : ℝ)) (.ofReal p) haarTorus).toReal ^ p - 1 -
      (p ^ 2 / 4 - p) * ε ^ 2) =O[𝓝 0] fun ε ↦ ε ^ 4 := by
  have h42 : (fun ε : ℝ ↦ ε ^ 4) =O[𝓝 0] fun ε ↦ ε ^ 2 :=
    (Asymptotics.isLittleO_pow_pow (by norm_num : 2 < 4)).isBigO
  have hpow2 : (fun ε : ℝ ↦ (1 - ε ^ 2) ^ (p - 2) - 1) =O[𝓝 0] fun ε ↦ ε ^ 2 := by
    refine ((((one_sub_sq_rpow_isBigO (p - 2))).trans h42).sub
      ((Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 2) (𝓝 0)).const_mul_left (p - 2))).congr_left
      fun ε ↦ by ring
  have h2 : (fun ε : ℝ ↦ p ^ 2 / 4 * (ε ^ 2 * ((1 - ε ^ 2) ^ (p - 2) - 1))) =O[𝓝 0]
      fun ε ↦ ε ^ 4 :=
    (((Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 2) (𝓝 0)).mul hpow2).congr_right
      fun ε ↦ by ring).const_mul_left _
  have hbdd : (fun ε : ℝ ↦ (1 - ε ^ 2) ^ p) =O[𝓝 0] fun _ ↦ (1 : ℝ) := by
    refine Filter.Tendsto.isBigO_one ℝ (c := (1 - 0 ^ 2) ^ p) ?_
    exact ((by fun_prop : Continuous fun ε : ℝ ↦ 1 - ε ^ 2).tendsto 0).rpow_const
      (Or.inr hp0.le)
  have h3 := (hbdd.mul (remainder_testForm_isBigO hp0)).congr_right fun ε ↦ one_mul (ε ^ 4)
  refine (((one_sub_sq_rpow_isBigO p).add h2).add h3).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_abs_lt_half] with ε ⟨_, h34⟩
  have hA0 : 0 < 1 - ε ^ 2 := by linarith
  rw [toReal_eLpNorm_testForm _ _ hA0, Real.mul_rpow hA0.le ENNReal.toReal_nonneg]
  simp only [Real.rpow_sub hA0, Real.rpow_two, div_pow, sq_abs]
  field_simp
  ring

/-- The expansion of the paper: `‖-ε z₁ + (1 - ε²) z₂‖_p = 1 + (p/4 - 1) ε² + O(ε⁴)`. -/
theorem eLpNorm_testForm_isBigO {p : ℝ} (hp : 1 ≤ p) : (fun ε : ℝ ↦
    (eLpNorm (linForm (-ε) (1 - ε ^ 2 : ℝ)) (.ofReal p) haarTorus).toReal -
      (1 + (p / 4 - 1) * ε ^ 2)) =O[𝓝 0] fun ε ↦ ε ^ 4 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set N : ℝ → ℝ := fun ε ↦
    (eLpNorm (linForm (-ε) (1 - ε ^ 2 : ℝ)) (.ofReal p) haarTorus).toReal with hN
  set X : ℝ → ℝ := fun ε ↦ N ε ^ p - 1 with hX
  have hXmain : (fun ε ↦ X ε - (p ^ 2 / 4 - p) * ε ^ 2) =O[𝓝 0] fun ε ↦ ε ^ 4 :=
    rpow_eLpNorm_testForm_isBigO hp0
  have h42 : (fun ε : ℝ ↦ ε ^ 4) =O[𝓝 0] fun ε ↦ ε ^ 2 :=
    (Asymptotics.isLittleO_pow_pow (by norm_num : 2 < 4)).isBigO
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
    refine ⟨f, hf, ae_eq_of_mFourierCoeff_eq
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
      refine ae_eq_of_mFourierCoeff_eq hP.integrable_right
        (integrable_linForm a b) fun α ↦ ?_
      rw [hP.coeff_eq, mFourierCoeff_homProj hhi]
      split_ifs with h0 h1
      · rcases eq_single_of_add_eq_one h0 h1 with rfl | rfl
        · simp [mFourierCoeff_linForm, a]
        · have hne : (Pi.single 1 1 : Fin 2 → ℤ) ≠ Pi.single 0 1 := by decide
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
  have h0 : eLpNorm (linForm c₁ c₂) 2 haarTorus ≠ 0 := eLpNorm_linForm_ne_zero two_ne_zero hc
  rw [hn] at h0 ⊢
  refine le_of_eq_of_le ?_ (le_dualNorm (memHardy_linForm 2 c₁ c₂) _)
  rw [hpair, hn, ENNReal.mul_div_cancel_right h0 ENNReal.ofReal_ne_top]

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
