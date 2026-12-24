/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SchwarzConverse.Basic
import AnalysisToolkit.Complex.Wirtinger.Basic
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Harmonic functions in the disc and Fourier coefficients on circles

The analytic facts behind Theorem 1: a harmonic function of the disc is `h + conj k` with `h`, `k`
analytic, which gives its Fourier coefficients of index `±1` on circles; conversely, a bounded
function of mean zero on the circle has a harmonic extension that maps the disc into itself, written
as a sum of two Cauchy integrals.
-/

open MeasureTheory Set Filter Topology AddCircle UnitAddTorus
open scoped ENNReal NNReal Real ComplexConjugate

public section

namespace SchwarzConverse

open Metric AnalysisToolkit

/-! ### Means on circles -/

/-- The mean of an analytic function on a circle of radius `r < 1` is its value at `0`. -/
private lemma integral_comp_mul_toCircle {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∫ s : UnitAddCircle, g (r * toCircle s) ∂haarAddCircle = g 0 := by
  have h := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) g 0 r
  simp only [add_zero] at h
  rw [h]
  refine DiffContOnCl.circleAverage (hg.diffContOnCl_ball ?_)
  rw [abs_of_pos hr.1]
  exact closedBall_subset_ball hr.2

/-- An analytic function of the disc is continuous on the circles of radius `r < 1`. -/
private lemma continuous_analytic_circle {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Continuous fun s : UnitAddCircle ↦ g (r * toCircle s) :=
  hg.continuousOn.comp_continuous (continuous_const.mul continuous_coe_toCircle)
    (mul_toCircle_mem_ball ⟨hr.1.le, hr.2⟩)

/-- The Fourier coefficient of index `-1` of an analytic function on a circle vanishes. -/
private lemma integral_toCircle_mul_comp {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∫ s : UnitAddCircle, toCircle s * g (r * toCircle s) ∂haarAddCircle = 0 := by
  have h := integral_comp_mul_toCircle (g := fun z ↦ z * g z) (differentiableOn_id.mul hg) hr
  simp only [zero_mul, mul_assoc] at h
  rw [integral_const_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (Complex.ofReal_ne_zero.2 hr.1.ne')

/-- The Fourier coefficient of index `1` of an analytic function on a circle. -/
private lemma integral_conj_toCircle_mul_comp {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∫ s : UnitAddCircle, conj (toCircle s : ℂ) * g (r * toCircle s) ∂haarAddCircle =
      r * deriv g 0 := by
  have hd : DifferentiableOn ℂ (dslope g 0) (ball 0 1) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ one_pos)).2 hg
  have h0 : ∫ s : UnitAddCircle, conj (toCircle s : ℂ) ∂haarAddCircle = 0 := by
    have h := integral_toCircle_mul_comp (g := fun _ ↦ 1) (differentiableOn_const 1) hr
    simp only [mul_one] at h
    rw [integral_conj, h, map_zero]
  have he (s : UnitAddCircle) : conj (toCircle s : ℂ) * g (r * toCircle s) =
      conj (toCircle s : ℂ) * g 0 + r * dslope g 0 (r * toCircle s) := by
    have h := sub_smul_dslope g 0 (r * toCircle s)
    rw [sub_zero, smul_eq_mul] at h
    have h1 : conj (toCircle s : ℂ) * toCircle s = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]
    linear_combination (-conj (toCircle s : ℂ)) * h +
      (r * dslope g 0 (r * toCircle s)) * h1
  have hi1 : Integrable (fun s : UnitAddCircle ↦ conj (toCircle s : ℂ) * g 0) haarAddCircle :=
    ((Complex.continuous_conj.comp continuous_coe_toCircle).mul
      continuous_const).integrable_of_compactSpace
  have hi2 : Integrable (fun s : UnitAddCircle ↦ (r : ℂ) * dslope g 0 (r * toCircle s))
      haarAddCircle :=
    (continuous_const.mul (continuous_analytic_circle hd hr)).integrable_of_compactSpace
  simp_rw [he]
  rw [integral_add hi1 hi2, integral_mul_const, h0, zero_mul, zero_add, integral_const_mul,
    integral_comp_mul_toCircle hd hr, dslope_same]

/-- The Fourier coefficient of index `1` of `h + conj k` on a circle, `h` and `k` analytic. -/
lemma integral_conj_toCircle_mul_add_conj {h k : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    (hk : DifferentiableOn ℂ k (ball 0 1)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∫ s : UnitAddCircle, conj (toCircle s : ℂ) * (h (r * toCircle s) + conj (k (r * toCircle s)))
      ∂haarAddCircle = r * deriv h 0 := by
  have ce := continuous_coe_toCircle
  have cc : Continuous fun s : UnitAddCircle ↦ conj (toCircle s : ℂ) :=
    Complex.continuous_conj.comp ce
  have i1 : Integrable (fun s : UnitAddCircle ↦ conj (toCircle s : ℂ) * h (r * toCircle s))
      haarAddCircle := (cc.mul (continuous_analytic_circle hh hr)).integrable_of_compactSpace
  have i2 : Integrable (fun s : UnitAddCircle ↦ conj (toCircle s * k (r * toCircle s)))
      haarAddCircle := (Complex.continuous_conj.comp
    (ce.mul (continuous_analytic_circle hk hr))).integrable_of_compactSpace
  have e (s : UnitAddCircle) :
      conj (toCircle s : ℂ) * (h (r * toCircle s) + conj (k (r * toCircle s))) =
        conj (toCircle s : ℂ) * h (r * toCircle s) + conj (toCircle s * k (r * toCircle s)) := by
    rw [map_mul]; ring
  simp_rw [e]
  rw [integral_add i1 i2, integral_conj, integral_toCircle_mul_comp hk hr, map_zero, add_zero,
    integral_conj_toCircle_mul_comp hh hr]

/-- The Fourier coefficient of index `-1` of `h + conj k` on a circle, `h` and `k` analytic. -/
lemma integral_toCircle_mul_add_conj {h k : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    (hk : DifferentiableOn ℂ k (ball 0 1)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∫ s : UnitAddCircle, toCircle s * (h (r * toCircle s) + conj (k (r * toCircle s)))
      ∂haarAddCircle = r * conj (deriv k 0) := by
  have e := congrArg conj (integral_conj_toCircle_mul_add_conj hk hh hr)
  rw [← integral_conj, map_mul, Complex.conj_ofReal] at e
  rw [← e]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  simp only [map_mul, map_add, Complex.conj_conj, add_comm]

/-! ### Harmonic functions as sums -/

/-- A harmonic function of the disc is the sum of an analytic and an antianalytic function. -/
lemma exists_analytic_add_conj {f : ℂ → ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f (ball 0 1)) :
    ∃ h k : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 1) ∧ DifferentiableOn ℂ k (ball 0 1) ∧
      EqOn f (fun z ↦ h z + conj (k z)) (ball 0 1) := by
  obtain ⟨H₁, h1, e1⟩ := InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
    (f := fun z ↦ (f z).re) (z := 0) (R := 1) (hf.comp_CLM Complex.reCLM)
  obtain ⟨H₂, h2, e2⟩ := InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
    (f := fun z ↦ (f z).im) (z := 0) (R := 1) (hf.comp_CLM Complex.imCLM)
  have d1 := h1.differentiableOn
  have d2 := h2.differentiableOn
  refine ⟨fun z ↦ (H₁ z + Complex.I * H₂ z) / 2, fun z ↦ (H₁ z - Complex.I * H₂ z) / 2,
    (d1.add (d2.const_mul _)).div_const _, (d1.sub (d2.const_mul _)).div_const _,
    fun z hz ↦ ?_⟩
  have r1 : (H₁ z).re = (f z).re := e1 hz
  have r2 : (H₂ z).re = (f z).im := e2 hz
  change f z = (H₁ z + Complex.I * H₂ z) / 2 + conj ((H₁ z - Complex.I * H₂ z) / 2)
  rw [map_div₀, map_sub, map_mul, Complex.conj_I, map_ofNat]
  conv_lhs => rw [← Complex.re_add_im (f z), ← r1, ← r2, Complex.re_eq_add_conj,
    Complex.re_eq_add_conj]
  ring

/-- The Wirtinger derivatives of `h + conj k` with `h`, `k` analytic. -/
lemma dz_dbar_add_conj {f h k : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    (hk : DifferentiableOn ℂ k (ball 0 1)) (he : EqOn f (fun z ↦ h z + conj (k z)) (ball 0 1)) :
    dz f 0 = deriv h 0 ∧ dbar f 0 = conj (deriv k 0) := by
  have hn : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ one_pos
  have h1 := hh.differentiableAt hn
  have k1 := hk.differentiableAt hn
  have h2 := h1.restrictScalars ℝ
  have k2 := (k1.restrictScalars ℝ).conj_comp
  have hev : f =ᶠ[𝓝 0] fun z ↦ h z + conj (k z) := he.eventuallyEq_of_mem hn
  constructor
  · rw [dz_congr hev, dz_add h2 k2, dz_conj, dz_eq_deriv h1,
      dbar_eq_zero_of_differentiableAt k1, map_zero, add_zero]
  · rw [dbar_congr hev, dbar_add h2 k2, dbar_conj, dz_eq_deriv k1,
      dbar_eq_zero_of_differentiableAt h1, zero_add]

/-! ### The harmonic extension -/

/-- The Cauchy integral of a function on the circle. -/
private noncomputable def cauchyInt (g : UnitAddCircle → ℂ) (z : ℂ) : ℂ :=
  ∫ s : UnitAddCircle, (1 - z * conj (toCircle s : ℂ))⁻¹ * g s ∂haarAddCircle

/-- `|1 - z conj(w)| ≥ 1 - |z|` for `|w| = 1`. -/
private lemma le_norm_one_sub_mul_conj (z : ℂ) (s : UnitAddCircle) :
    1 - ‖z‖ ≤ ‖1 - z * conj (toCircle s : ℂ)‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (z * conj (toCircle s : ℂ))
  rwa [norm_one, norm_mul, RCLike.norm_conj, Circle.norm_coe, mul_one] at h

/-- The denominator of the Cauchy kernel does not vanish in the disc. -/
private lemma one_sub_mul_conj_ne_zero {z : ℂ} (hz : ‖z‖ < 1) (s : UnitAddCircle) :
    1 - z * conj (toCircle s : ℂ) ≠ 0 :=
  norm_pos_iff.1 ((sub_pos.2 hz).trans_le (le_norm_one_sub_mul_conj z s))

/-- The integrand of the Cauchy integral is integrable. -/
private lemma integrable_cauchy {g : UnitAddCircle → ℂ} (hg : Integrable g haarAddCircle)
    {z : ℂ} (hz : ‖z‖ < 1) : Integrable
      (fun s : UnitAddCircle ↦ (1 - z * conj (toCircle s : ℂ))⁻¹ * g s) haarAddCircle := by
  refine hg.bdd_mul (c := (1 - ‖z‖)⁻¹) (Continuous.aestronglyMeasurable ?_)
    (ae_of_all _ fun s ↦ ?_)
  · exact (continuous_const.sub (continuous_const.mul
      (Complex.continuous_conj.comp continuous_coe_toCircle))).inv₀
      (one_sub_mul_conj_ne_zero hz)
  · rw [norm_inv]
    exact inv_anti₀ (sub_pos.2 hz) (le_norm_one_sub_mul_conj z s)

/-- Differentiation of the Cauchy integral under the integral sign. -/
private lemma hasDerivAt_cauchyInt {g : UnitAddCircle → ℂ} (hg : Integrable g haarAddCircle)
    {z₀ : ℂ} (hz : ‖z₀‖ < 1) : HasDerivAt (cauchyInt g)
      (∫ s : UnitAddCircle, conj (toCircle s : ℂ) / (1 - z₀ * conj (toCircle s : ℂ)) ^ 2 * g s
        ∂haarAddCircle) z₀ := by
  set ρ : ℝ := (1 + ‖z₀‖) / 2 with hρ
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have hb : ∀ z ∈ ball z₀ ((1 - ‖z₀‖) / 2), ‖z‖ ≤ ρ := fun z hz' ↦ by
    have h := norm_le_norm_add_norm_sub' z z₀
    rw [mem_ball_iff_norm] at hz'
    rw [hρ]; linarith
  have cc : Continuous fun s : UnitAddCircle ↦ conj (toCircle s : ℂ) :=
    Complex.continuous_conj.comp continuous_coe_toCircle
  have hm : AEStronglyMeasurable (fun s : UnitAddCircle ↦
      conj (toCircle s : ℂ) / (1 - z₀ * conj (toCircle s : ℂ)) ^ 2) haarAddCircle :=
    (cc.div ((continuous_const.sub (continuous_const.mul cc)).pow 2) fun s ↦
      pow_ne_zero 2 (one_sub_mul_conj_ne_zero hz s)).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun s ↦ ((1 - ρ) ^ 2)⁻¹ * ‖g s‖)
    (F' := fun z s ↦ conj (toCircle s : ℂ) / (1 - z * conj (toCircle s : ℂ)) ^ 2 * g s)
    (ball_mem_nhds z₀ (half_pos (sub_pos.2 hz))) ?_ (integrable_cauchy hg hz)
    (hm.mul hg.aestronglyMeasurable) (ae_of_all _ fun s z hz' ↦ ?_) (hg.norm.const_mul _)
    (ae_of_all _ fun s z hz' ↦ ?_)).2
  · filter_upwards [ball_mem_nhds z₀ (half_pos (sub_pos.2 hz))] with z hz'
    exact (integrable_cauchy hg ((hb z hz').trans_lt hρ1)).aestronglyMeasurable
  · rw [norm_mul, norm_div, norm_pow, RCLike.norm_conj, Circle.norm_coe, one_div]
    have := sub_pos.2 hρ1
    gcongr
    exact (sub_le_sub_left (hb z hz') 1).trans (le_norm_one_sub_mul_conj z s)
  · have h1 : HasDerivAt (fun z : ℂ ↦ 1 - z * conj (toCircle s : ℂ))
        (-conj (toCircle s : ℂ)) z := by
      simpa using ((hasDerivAt_id z).mul_const (conj (toCircle s : ℂ))).const_sub 1
    have h2 := (h1.fun_inv (one_sub_mul_conj_ne_zero ((hb z hz').trans_lt hρ1) s)).mul_const (g s)
    rwa [neg_neg] at h2

/-- The Cauchy integral is analytic in the disc. -/
private lemma differentiableOn_cauchyInt {g : UnitAddCircle → ℂ}
    (hg : Integrable g haarAddCircle) : DifferentiableOn ℂ (cauchyInt g) (ball 0 1) :=
  fun _ hz ↦ (hasDerivAt_cauchyInt hg
    (mem_ball_zero_iff.1 hz)).differentiableAt.differentiableWithinAt

/-- The derivative of the Cauchy integral at `0` is the Fourier coefficient of index `1`. -/
private lemma deriv_cauchyInt_zero {g : UnitAddCircle → ℂ} (hg : Integrable g haarAddCircle) :
    deriv (cauchyInt g) 0 = ∫ s : UnitAddCircle, conj (toCircle s : ℂ) * g s ∂haarAddCircle := by
  rw [(hasDerivAt_cauchyInt hg (by simp)).deriv]
  simp

/-- The Poisson kernel of the disc is bounded below on the circle. -/
private lemma le_poissonKernel {z : ℂ} (hz : ‖z‖ < 1) (s : UnitAddCircle) :
    (1 - ‖z‖) / (1 + ‖z‖) ≤ poissonKernel 0 z (toCircle s) := by
  have hn := norm_nonneg z
  have h1 : 0 < ‖(toCircle s : ℂ) - z‖ := by
    have h := norm_sub_norm_le (toCircle s : ℂ) z
    rw [Circle.norm_coe] at h
    linarith
  have h2 : ‖(toCircle s : ℂ) - z‖ ≤ 1 + ‖z‖ :=
    (norm_sub_le _ _).trans_eq (by rw [Circle.norm_coe])
  have h3 : (1 - ‖z‖) / (1 + ‖z‖) = (1 - ‖z‖ ^ 2) / (1 + ‖z‖) ^ 2 := by
    have : (1 : ℝ) + ‖z‖ ≠ 0 := by positivity
    field_simp
    ring
  simp only [poissonKernel_def, sub_zero, Circle.norm_coe, one_pow, h3]
  gcongr
  nlinarith

/-- The harmonic extension of a bounded function of mean zero maps the disc into itself. -/
private lemma norm_cauchyInt_add_conj_lt {F : UnitAddCircle → ℂ} (hF : Integrable F haarAddCircle)
    (hF1 : ∀ s, ‖F s‖ ≤ 1) (h0 : ∫ s, F s ∂haarAddCircle = 0) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖cauchyInt F z + conj (cauchyInt (fun s ↦ conj (F s)) z)‖ < 1 := by
  have hFc : Integrable (fun s ↦ conj (F s)) haarAddCircle :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hF
  set δ : ℝ := (1 - ‖z‖) / (1 + ‖z‖)
  have hδ0 : 0 < δ := div_pos (sub_pos.2 hz) (by positivity)
  set P : UnitAddCircle → ℝ := fun s ↦ poissonKernel 0 z (toCircle s) with hP
  have hPi : Integrable P haarAddCircle :=
    (TauCeti.continuous_poissonKernel_toCircle hz).integrable_of_compactSpace
  have i1 := integrable_cauchy hF hz
  have i2 : Integrable (fun s : UnitAddCircle ↦
      conj ((1 - z * conj (toCircle s : ℂ))⁻¹ * conj (F s))) haarAddCircle :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (integrable_cauchy hFc hz)
  have hPF : cauchyInt F z + conj (cauchyInt (fun s ↦ conj (F s)) z) =
      ∫ s, ((P s - δ : ℝ) : ℂ) * F s ∂haarAddCircle := by
    have hc : ∫ s, ((1 + δ : ℝ) : ℂ) * F s ∂haarAddCircle = 0 := by
      rw [integral_const_mul, h0, mul_zero]
    rw [cauchyInt, cauchyInt, ← integral_conj, ← integral_add i1 i2, ← sub_zero (integral _ _),
      ← hc, ← integral_sub (i1.fun_add i2) (hF.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    have h := TauCeti.ofReal_poissonKernel_eq (Circle.norm_coe (toCircle s)) hz
    simp only [hP, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one, h, map_mul,
      map_inv₀, map_sub, map_one, Complex.conj_conj]
    ring
  have hle : ‖∫ s, ((P s - δ : ℝ) : ℂ) * F s ∂haarAddCircle‖ ≤
      ∫ s, (P s - δ) ∂haarAddCircle := by
    refine norm_integral_le_of_norm_le (hPi.sub (integrable_const δ)) (ae_of_all _ fun s ↦ ?_)
    have h : 0 ≤ P s - δ := sub_nonneg.2 (le_poissonKernel hz s)
    rw [norm_mul, Complex.norm_of_nonneg h]
    exact mul_le_of_le_one_right h (hF1 s)
  rw [integral_sub hPi (integrable_const δ), TauCeti.integral_poissonKernel_toCircle hz,
    integral_const, probReal_univ, one_smul] at hle
  rw [hPF]
  linarith

/-- A bounded function on the circle with mean zero gives a pair of Wirtinger derivatives: its
Fourier coefficients of index `±1`. -/
lemma isWirtingerPair_of_bounded {F : UnitAddCircle → ℂ} {α β : ℂ}
    (hF : Integrable F haarAddCircle) (hF1 : ∀ s, ‖F s‖ ≤ 1)
    (h0 : ∫ s, F s ∂haarAddCircle = 0)
    (hα : ∫ s, conj (toCircle s : ℂ) * F s ∂haarAddCircle = α)
    (hβ : ∫ s, toCircle s * F s ∂haarAddCircle = β) : IsWirtingerPair α β := by
  have hFc : Integrable (fun s ↦ conj (F s)) haarAddCircle :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hF
  set h := cauchyInt F with hh
  set k := cauchyInt fun s ↦ conj (F s) with hk
  have dh : DifferentiableOn ℂ h (ball 0 1) := differentiableOn_cauchyInt hF
  have dk : DifferentiableOn ℂ k (ball 0 1) := differentiableOn_cauchyInt hFc
  have he : EqOn (fun z ↦ h z + conj (k z)) (fun z ↦ h z + conj (k z)) (ball 0 1) :=
    fun _ _ ↦ rfl
  obtain ⟨e1, e2⟩ := dz_dbar_add_conj dh dk he
  refine ⟨fun z ↦ h z + conj (k z), ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, ?_⟩, ?_, ?_⟩
  · exact ((dh.analyticOnNhd isOpen_ball z hz).harmonicAt).add
      (dk.analyticOnNhd isOpen_ball z hz).harmonicAt_conj
  · exact mem_ball_zero_iff.2
      (norm_cauchyInt_add_conj_lt hF hF1 h0 (mem_ball_zero_iff.1 hz))
  · simp [hh, hk, cauchyInt, integral_conj, h0]
  · rw [e1, hh, deriv_cauchyInt_zero hF, hα]
  · have h1 : conj (∫ s, conj (toCircle s : ℂ) * conj (F s) ∂haarAddCircle) =
        ∫ s, toCircle s * F s ∂haarAddCircle := by
      rw [← integral_conj]
      simp only [map_mul, Complex.conj_conj]
    rw [e2, hk, deriv_cauchyInt_zero hFc, h1, hβ]

end SchwarzConverse
