/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SchwarzConverse.Main
import AnalysisToolkit.Complex.Wirtinger.Basic
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Analysis.Complex.Poisson.Basic
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Harmonic self-maps of the disc: Theorems 1 and 2

## Implementation notes

* The paper quotes Theorem 1 from the literature; the proof here is direct. Necessity writes
  `f = h + conj k` with `h`, `k` analytic and tests `f` on circles of radius `r < 1`. Sufficiency
  takes `ψ ∈ L^∞(𝕋²)` with `P ψ = α z₁ + β z₂` (duality), integrates it along lines to a bounded
  function `F` on the circle, and takes the harmonic extension of `F`.
* The extension is written as a sum of two Cauchy integrals; its derivatives are obtained by
  differentiating under the integral sign.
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

private lemma continuous_coe_toCircle :
    Continuous fun s : UnitAddCircle ↦ (toCircle s : ℂ) :=
  continuous_subtypeVal.comp continuous_toCircle

private lemma continuous_analytic_circle {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Continuous fun s : UnitAddCircle ↦ g (r * toCircle s) :=
  hg.continuousOn.comp_continuous (continuous_const.mul continuous_coe_toCircle) fun s ↦ by
    simpa [abs_of_pos hr.1] using hr.2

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

private lemma le_of_forall_radius_mul_le {x y : ℝ} (h : ∀ r ∈ Ioo (0 : ℝ) 1, r * x ≤ y) :
    x ≤ y := by
  have ht : Tendsto (fun r : ℝ ↦ r * x) (𝓝[<] 1) (𝓝 x) :=
    ((continuous_id.mul continuous_const).tendsto' 1 x (one_mul x)).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr using h r hr

/-! ### Necessity in Theorem 1 -/

/-- A harmonic function of the disc is the sum of an analytic and an antianalytic function. -/
private lemma exists_analytic_add_conj {f : ℂ → ℂ}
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
private lemma dz_dbar_add_conj {f h k : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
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

/-- The `L¹` norm of `a z₁ + b z₂` is the mean of `|a e(s) + b e(-s)|`. -/
private lemma eLpNorm_one_linForm_eq (a b : ℂ) : eLpNorm (linForm a b) 1 haarTorus =
    .ofReal (∫ s : UnitAddCircle, ‖a * toCircle s + b * conj (toCircle s : ℂ)‖
      ∂haarAddCircle) := by
  have hc : Continuous fun s : UnitAddCircle ↦ b + a * toCircle s :=
    continuous_const.add (continuous_const.mul continuous_coe_toCircle)
  have h2 : MeasurePreserving (fun s : UnitAddCircle ↦ (2 : ℤ) • s) haarAddCircle
      haarAddCircle := Measure.measurePreserving_zsmul haarAddCircle two_ne_zero
  have hi : Integrable (fun s : UnitAddCircle ↦ b + a * toCircle ((2 : ℤ) • s))
      haarAddCircle :=
    (hc.comp (continuous_zsmul 2)).integrable_of_compactSpace
  have h3 : eLpNorm (fun s : UnitAddCircle ↦ b + a * toCircle s) 1 haarAddCircle =
      eLpNorm (fun s : UnitAddCircle ↦ b + a * toCircle ((2 : ℤ) • s)) 1 haarAddCircle := by
    conv_lhs => rw [← h2.map_eq]
    exact eLpNorm_map_measure hc.aestronglyMeasurable h2.measurable.aemeasurable
  rw [eLpNorm_linForm_swap, eLpNorm_linForm, h3, hi.eLpNorm_one_eq_ofReal_integral_norm]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  have h1 : (toCircle s : ℂ) * conj (toCircle s : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  have he : b + a * toCircle ((2 : ℤ) • s) =
      toCircle s * (a * toCircle s + b * conj (toCircle s : ℂ)) := by
    rw [toCircle_zsmul, Circle.coe_zpow, zpow_two]
    linear_combination (-b) * h1
  simp only [he, norm_mul, Circle.norm_coe, one_mul]

/-- The estimate of the functional on a circle of radius `r < 1`. -/
private lemma radius_mul_norm_le {f h k : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    (hk : DifferentiableOn ℂ k (ball 0 1)) (he : EqOn f (fun z ↦ h z + conj (k z)) (ball 0 1))
    (hm : MapsTo f (ball 0 1) (ball 0 1)) (a b : ℂ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    r * ‖a * conj (deriv h 0) + b * conj (conj (deriv k 0))‖ ≤
      ∫ s : UnitAddCircle, ‖a * toCircle s + b * conj (toCircle s : ℂ)‖ ∂haarAddCircle := by
  set F : UnitAddCircle → ℂ := fun s ↦ h (r * toCircle s) + conj (k (r * toCircle s)) with hF
  have hmem (s : UnitAddCircle) : (r : ℂ) * toCircle s ∈ ball (0 : ℂ) 1 := by
    simpa [abs_of_pos hr.1] using hr.2
  have hFle (s : UnitAddCircle) : ‖F s‖ ≤ 1 := by
    have h1 := hm (hmem s)
    rw [he (hmem s), mem_ball_zero_iff] at h1
    exact h1.le
  have ce := continuous_coe_toCircle
  have cc : Continuous fun s : UnitAddCircle ↦ conj (toCircle s : ℂ) :=
    Complex.continuous_conj.comp ce
  have ch := continuous_analytic_circle hh hr
  have ck := continuous_analytic_circle hk hr
  have cF : Continuous F := ch.add (Complex.continuous_conj.comp ck)
  have hint {u : UnitAddCircle → ℂ} (hu : Continuous u) : Integrable u haarAddCircle :=
    hu.integrable_of_compactSpace
  have h1 : ∫ s, conj (toCircle s : ℂ) * F s ∂haarAddCircle = r * deriv h 0 := by
    have e (s : UnitAddCircle) : conj (toCircle s : ℂ) * F s =
        conj (toCircle s : ℂ) * h (r * toCircle s) +
          conj (toCircle s * k (r * toCircle s)) := by rw [hF, map_mul]; ring
    simp_rw [e]
    rw [integral_add (hint (u := fun s ↦ conj (toCircle s : ℂ) * h (r * toCircle s)) (cc.mul ch))
      (hint (u := fun s ↦ conj (toCircle s * k (r * toCircle s)))
        (Complex.continuous_conj.comp (ce.mul ck))), integral_conj,
      integral_toCircle_mul_comp hk hr, map_zero, add_zero, integral_conj_toCircle_mul_comp hh hr]
  have h2 : ∫ s, toCircle s * F s ∂haarAddCircle = r * conj (deriv k 0) := by
    have e (s : UnitAddCircle) : toCircle s * F s = toCircle s * h (r * toCircle s) +
        conj (conj (toCircle s : ℂ) * k (r * toCircle s)) := by
      rw [hF, map_mul, Complex.conj_conj]; ring
    simp_rw [e]
    rw [integral_add (hint (u := fun s ↦ toCircle s * h (r * toCircle s)) (ce.mul ch))
      (hint (u := fun s ↦ conj (conj (toCircle s : ℂ) * k (r * toCircle s)))
        (Complex.continuous_conj.comp (cc.mul ck))), integral_conj,
      integral_toCircle_mul_comp hh hr, zero_add, integral_conj_toCircle_mul_comp hk hr,
      map_mul, Complex.conj_ofReal]
  have key : ∫ s, (a * toCircle s + b * conj (toCircle s : ℂ)) * conj (F s) ∂haarAddCircle =
      r * (a * conj (deriv h 0) + b * conj (conj (deriv k 0))) := by
    have e (s : UnitAddCircle) : (a * toCircle s + b * conj (toCircle s : ℂ)) * conj (F s) =
        a * conj (conj (toCircle s : ℂ) * F s) + b * conj (toCircle s * F s) := by
      rw [map_mul, map_mul, Complex.conj_conj]; ring
    simp_rw [e]
    have i1 : Integrable (fun s : UnitAddCircle ↦ a * conj (conj (toCircle s : ℂ) * F s))
        haarAddCircle :=
      hint (continuous_const.mul (Complex.continuous_conj.comp (cc.mul cF)))
    have i2 : Integrable (fun s : UnitAddCircle ↦ b * conj (toCircle s * F s)) haarAddCircle :=
      hint (continuous_const.mul (Complex.continuous_conj.comp (ce.mul cF)))
    rw [integral_add i1 i2, integral_const_mul,
      integral_const_mul, integral_conj, integral_conj, h1, h2, map_mul, map_mul,
      Complex.conj_ofReal]
    ring
  have h3 := norm_integral_le_of_norm_le (μ := haarAddCircle)
    (f := fun s : UnitAddCircle ↦ (a * toCircle s + b * conj (toCircle s : ℂ)) * conj (F s))
    (g := fun s ↦ ‖a * toCircle s + b * conj (toCircle s : ℂ)‖)
    (hint ((continuous_const.mul ce).add (continuous_const.mul cc))).norm (ae_of_all _ fun s ↦ by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_of_le_one_right (norm_nonneg _) (hFle s))
  rwa [key, norm_mul, Complex.norm_of_nonneg hr.1.le] at h3

/-- The functional generated by `α z₁ + β z₂` has norm at most `1` on linear functions. -/
private lemma eNorm_le_of_isWirtingerPair {α β : ℂ} (hw : IsWirtingerPair α β) (a b : ℂ) :
    ‖a * conj α + b * conj β‖ₑ ≤ eLpNorm (linForm a b) 1 haarTorus := by
  obtain ⟨f, hf, hα, hβ⟩ := hw
  obtain ⟨h, k, hh, hk, he⟩ := exists_analytic_add_conj hf.harmonicOnNhd
  obtain ⟨e1, e2⟩ := dz_dbar_add_conj hh hk he
  rw [← hα, ← hβ, e1, e2, eLpNorm_one_linForm_eq, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_radius_mul_le fun r hr ↦ ?_)
  exact radius_mul_norm_le hh hk he hf.mapsTo a b hr

/-! ### Sufficiency in Theorem 1 -/

/-- The Cauchy integral of a function on the circle. -/
private noncomputable def cauchyInt (g : UnitAddCircle → ℂ) (z : ℂ) : ℂ :=
  ∫ s : UnitAddCircle, (1 - z * conj (toCircle s : ℂ))⁻¹ * g s ∂haarAddCircle

private lemma le_norm_one_sub_mul_conj (z : ℂ) (s : UnitAddCircle) :
    1 - ‖z‖ ≤ ‖1 - z * conj (toCircle s : ℂ)‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (z * conj (toCircle s : ℂ))
  rwa [norm_one, norm_mul, RCLike.norm_conj, Circle.norm_coe, mul_one] at h

private lemma one_sub_mul_conj_ne_zero {z : ℂ} (hz : ‖z‖ < 1) (s : UnitAddCircle) :
    1 - z * conj (toCircle s : ℂ) ≠ 0 :=
  norm_pos_iff.1 ((sub_pos.2 hz).trans_le (le_norm_one_sub_mul_conj z s))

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

private lemma differentiableOn_cauchyInt {g : UnitAddCircle → ℂ}
    (hg : Integrable g haarAddCircle) : DifferentiableOn ℂ (cauchyInt g) (ball 0 1) :=
  fun _ hz ↦ (hasDerivAt_cauchyInt hg
    (mem_ball_zero_iff.1 hz)).differentiableAt.differentiableWithinAt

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

/-- A bounded function on the circle with mean zero gives a pair of Wirtinger derivatives. -/
private lemma isWirtingerPair_of_bounded {F : UnitAddCircle → ℂ} {α β : ℂ}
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

/-- The map `(u, s) ↦ (u + s, u - s)` of `𝕋²` preserves the Haar measure. -/
private lemma measurePreserving_add_sub :
    MeasurePreserving (fun p : UnitAddCircle × UnitAddCircle ↦ ![p.1 + p.2, p.1 - p.2])
      (haarAddCircle.prod haarAddCircle) haarTorus := by
  let Φ : UnitAddCircle × UnitAddCircle →+ UnitAddTorus (Fin 2) :=
    { toFun := fun p ↦ ![p.1 + p.2, p.1 - p.2]
      map_zero' := by ext i; fin_cases i <;> simp
      map_add' := fun p q ↦ by
        ext i; fin_cases i <;> simp [add_add_add_comm, add_sub_add_comm] }
  have hc : Continuous Φ := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_fst.add continuous_snd
    · exact continuous_fst.sub continuous_snd
  have hs : Function.Surjective Φ := fun t ↦ by
    obtain ⟨v, hv⟩ : ∃ v : UnitAddCircle, (2 : ℤ) • v = t 0 - t 1 :=
      DivisibleBy.surjective_smul UnitAddCircle ℤ two_ne_zero _
    refine ⟨(t 0 - v, v), ?_⟩
    ext i
    fin_cases i
    · exact sub_add_cancel _ _
    · change t 0 - v - v = t 1
      rw [sub_sub, ← two_zsmul, hv, sub_sub_cancel]
  exact AddMonoidHom.measurePreserving (f := Φ) hc hs (by simp)

/-- The restriction to lines of a function on `𝕋²` with spectrum in `{(1, 0), (0, 1)}` on the line
`α₀ + α₁ = 1`. -/
private lemma isWirtingerPair_of_torus {ψ : UnitAddTorus (Fin 2) → ℂ} {α β : ℂ}
    (hψm : StronglyMeasurable ψ) (hψ1 : ∀ t, ‖ψ t‖ ≤ 1)
    (hα : ∫ t, conj (toCircle (t 0) : ℂ) * ψ t ∂haarTorus = α)
    (hβ : ∫ t, conj (toCircle (t 1) : ℂ) * ψ t ∂haarTorus = β) : IsWirtingerPair α β := by
  have hΦ := measurePreserving_add_sub
  set G : UnitAddCircle × UnitAddCircle → ℂ :=
    fun p ↦ conj (toCircle p.1 : ℂ) * ψ ![p.1 + p.2, p.1 - p.2] with hG
  have cc : Continuous fun s : UnitAddCircle ↦ conj (toCircle s : ℂ) :=
    Complex.continuous_conj.comp continuous_coe_toCircle
  have hGm : StronglyMeasurable G :=
    (cc.comp continuous_fst).stronglyMeasurable.mul (hψm.comp_measurable hΦ.measurable)
  have hG1 (p) : ‖G p‖ ≤ 1 := by
    simp only [hG, norm_mul, RCLike.norm_conj, Circle.norm_coe, one_mul, hψ1]
  have hGi : Integrable G (haarAddCircle.prod haarAddCircle) :=
    .of_bound hGm.aestronglyMeasurable 1 (ae_of_all _ hG1)
  set F : UnitAddCircle → ℂ := fun s ↦ ∫ u, G (u, s) ∂haarAddCircle with hF
  have hFi : Integrable F haarAddCircle := hGi.integral_prod_right
  have hF1 (s) : ‖F s‖ ≤ 1 := by
    refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun u ↦ hG1 (u, s))).trans ?_
    simp
  -- the integrals of `F` against a character are integrals on `𝕋²`
  have hswap {w : UnitAddCircle → ℂ} (hw : Continuous w) (hw1 : ∀ s, ‖w s‖ = 1) :
      ∫ s, w s * F s ∂haarAddCircle =
        ∫ p, w p.2 * G p ∂(haarAddCircle.prod haarAddCircle) := by
    have hi : Integrable (fun p : UnitAddCircle × UnitAddCircle ↦ w p.2 * G p)
        (haarAddCircle.prod haarAddCircle) :=
      hGi.bdd_mul (c := 1) (hw.comp continuous_snd).aestronglyMeasurable
        (ae_of_all _ fun p ↦ (hw1 _).le)
    rw [integral_prod_symm _ hi]
    simp only [integral_const_mul, hF]
  have hpull (i : Fin 2) {w : UnitAddCircle → ℂ}
      (hw : ∀ p : UnitAddCircle × UnitAddCircle, w p.2 * conj (toCircle p.1 : ℂ) =
        conj (toCircle (![p.1 + p.2, p.1 - p.2] i) : ℂ)) :
      ∫ p, w p.2 * G p ∂(haarAddCircle.prod haarAddCircle) =
        ∫ t, conj (toCircle (t i) : ℂ) * ψ t ∂haarTorus := by
    have hm : AEStronglyMeasurable (fun t : UnitAddTorus (Fin 2) ↦
        conj (toCircle (t i) : ℂ) * ψ t) haarTorus :=
      (cc.comp (continuous_apply i)).aestronglyMeasurable.mul hψm.aestronglyMeasurable
    rw [← hΦ.map_eq] at hm ⊢
    rw [integral_map hΦ.measurable.aemeasurable hm]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    simp only [hG, ← hw p, mul_assoc]
  refine isWirtingerPair_of_bounded hFi hF1 ?_ ?_ ?_
  · have h2 : ((1 / 2 : ℝ) : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by
      rw [← AddCircle.coe_add, add_halves, AddCircle.coe_period]
    have hh : (toCircle ((1 / 2 : ℝ) : UnitAddCircle) : ℂ) = -1 := by
      rw [toCircle_apply_mk, Circle.coe_exp,
        show 2 * π / 1 * (1 / 2) = π by ring, Complex.exp_pi_mul_I]
    set h : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)
    have hs := integral_add_right_eq_self (μ := haarAddCircle.prod haarAddCircle) G (h, h)
    have he (p : UnitAddCircle × UnitAddCircle) : G (p + (h, h)) = -G p := by
      have e1 : p.1 + h + (p.2 + h) = p.1 + p.2 := by
        rw [add_add_add_comm, h2, add_zero]
      have e2 : p.1 + h - (p.2 + h) = p.1 - p.2 := add_sub_add_right_eq_sub _ _ _
      simp only [hG, Prod.fst_add, Prod.snd_add, e1, e2, toCircle_add, Circle.coe_mul, hh]
      simp
    simp_rw [he, integral_neg] at hs
    have h1 := hswap (w := fun _ ↦ 1) continuous_const (by simp)
    simp only [one_mul] at h1
    rw [h1]
    exact CharZero.neg_eq_self_iff.1 hs
  · rw [hswap cc (by simp), hpull 0 (w := fun s ↦ conj (toCircle s : ℂ)) fun p ↦ ?_, hα]
    simp [toCircle_add, mul_comm]
  · rw [hswap continuous_coe_toCircle (by simp),
      hpull 1 (w := fun s ↦ (toCircle s : ℂ)) fun p ↦ ?_, hβ]
    simp [sub_eq_add_neg, toCircle_add, toCircle_neg, mul_comm,
      ← Circle.coe_inv_eq_conj]

/-- A function on `𝕋²` with `‖ψ‖_∞ ≤ 1` and `P ψ = α z₁ + β z₂` gives a pair of Wirtinger
derivatives. -/
private lemma isWirtingerPair_of_isRieszProj {ψ : UnitAddTorus (Fin 2) → ℂ} {α β : ℂ}
    (hψ : MemLp ψ ∞ haarTorus) (h : IsRieszProj ψ (linForm α β))
    (h1 : eLpNorm ψ ∞ haarTorus ≤ 1) : IsWirtingerPair α β := by
  classical
  set m := hψ.aestronglyMeasurable.mk ψ with hm
  have hmm : StronglyMeasurable m := hψ.aestronglyMeasurable.stronglyMeasurable_mk
  set ψ₀ : UnitAddTorus (Fin 2) → ℂ := {t | ‖m t‖ ≤ 1}.indicator m with hψ₀
  have hψ₀m : StronglyMeasurable ψ₀ :=
    hmm.indicator (measurableSet_le hmm.norm.measurable measurable_const)
  have hψ₀1 (t) : ‖ψ₀ t‖ ≤ 1 := by
    by_cases ht : ‖m t‖ ≤ 1
    · rwa [hψ₀, indicator_of_mem (show t ∈ {t | ‖m t‖ ≤ 1} from ht)]
    · rw [hψ₀, indicator_of_notMem (show t ∉ {t | ‖m t‖ ≤ 1} from ht), norm_zero]
      exact zero_le_one
  have hae : ψ₀ =ᵐ[haarTorus] ψ := by
    have hb : ∀ᵐ t ∂haarTorus, ‖ψ t‖ₑ ≤ 1 := by
      rw [eLpNorm_exponent_top hψ.aestronglyMeasurable] at h1
      exact (eNorm_ae_le_eLpNormEssSup ψ haarTorus).mono fun t ht ↦ ht.trans h1
    filter_upwards [hb, hψ.aestronglyMeasurable.ae_eq_mk] with t ht he
    have h2 : ‖m t‖ ≤ 1 := by
      rw [hm, ← he, ← toReal_eNorm]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ht)
    rw [hψ₀, indicator_of_mem (show t ∈ {t | ‖m t‖ ≤ 1} from h2), hm, ← he]
  have key (i : Fin 2) (c : ℂ)
      (hc : mFourierCoeff (linForm α β) (Pi.single i 1) = c) :
      ∫ t, conj (toCircle (t i) : ℂ) * ψ₀ t ∂haarTorus = c := by
    rw [h.coeff_eq, ite_eq_left (Pi.single_nonneg.2 zero_le_one)] at hc
    rw [← hc]
    change _ = ∫ t, mFourier (-Pi.single i 1) t • ψ t ∂haarTorus
    refine integral_congr_ae (hae.mono fun t ht ↦ ?_)
    have he : mFourier (-Pi.single i 1) t = conj (toCircle (t i) : ℂ) := by
      change ∏ j, AddCircle.fourier ((-Pi.single i 1 : Fin 2 → ℤ) j) (t j) = _
      rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
      simp [AddCircle.fourier_apply, toCircle_neg, ← Circle.coe_inv_eq_conj]
    simp only [he, ht, smul_eq_mul]
  refine isWirtingerPair_of_torus hψ₀m hψ₀1 (key 0 α ?_) (key 1 β ?_)
  · rw [mFourierCoeff_linForm, ite_eq_left rfl]
  · rw [mFourierCoeff_linForm, ite_eq_right, ite_eq_left rfl]
    exact fun h ↦ by simpa using congrFun h 0

/-- **Theorem 1** (Kovalev and Yang): `α = ∂f(0)` and `β = ∂̄f(0)` for a harmonic `f : 𝔻 → 𝔻` with
`f(0) = 0` if and only if `‖α z₁ + β z₂‖_{(H¹)*} ≤ 1`. -/
theorem isWirtingerPair_iff (α β : ℂ) :
    IsWirtingerPair α β ↔ dualNorm 1 (linForm α β) ≤ 1 := by
  constructor
  · intro h
    rw [dualNorm_linForm le_rfl]
    refine iSup₂_le fun a b ↦ ENNReal.div_le_of_le_mul ?_
    rw [one_mul]
    exact eNorm_le_of_isWirtingerPair h a b
  · intro h
    obtain ⟨ψ, hψ, hP, hn⟩ := exists_isRieszProj_eLpNorm_eq (p := 1) (q := ∞)
      ENNReal.one_ne_top (isAnalyticPoly_linForm α β)
    exact isWirtingerPair_of_isRieszProj hψ hP (hn.trans_le h)

/-- The necessary condition (1). -/
theorem IsWirtingerPair.add_norm_le {α β : ℂ} (h : IsWirtingerPair α β) :
    (‖α‖ + ‖β‖) / 2 ≤ 2 / π := by
  have hu (c : ℂ) : ∃ a : ℂ, ‖a‖ = 1 ∧ a * conj c = ‖c‖ := by
    have h := Complex.norm_mul_exp_arg_mul_I c
    generalize c.arg = θ at h
    generalize ‖c‖ = r at h ⊢
    subst h
    refine ⟨Complex.exp (θ * Complex.I), Complex.norm_exp_ofReal_mul_I _, ?_⟩
    rw [map_mul, Complex.conj_ofReal, mul_left_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    simp
  obtain ⟨a, ha, haα⟩ := hu α
  obtain ⟨b, hb, hbβ⟩ := hu β
  have h1 := eNorm_le_of_isWirtingerPair h a b
  rw [haα, hbβ, eLpNorm_linForm_norm, ha, hb, Complex.ofReal_one,
    eLpNorm_one_linForm_one_one, ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (by positivity), ← Complex.ofReal_add,
    Complex.norm_of_nonneg (by positivity)] at h1
  have h2 : (4 : ℝ) / π = 2 * (2 / π) := by ring
  linarith

/-- **Theorem 2**: the condition (2) is sufficient. -/
theorem theorem2 {α β : ℂ}
    (h : ((‖α‖ ^ 4 + 4 * ‖α * β‖ ^ 2 + ‖β‖ ^ 4) / 6) ^ (1 / 4 : ℝ) ≤ 2 / π) :
    IsWirtingerPair α β := by
  rw [isWirtingerPair_iff]
  set X : ℝ := (‖α‖ ^ 4 + 4 * ‖α * β‖ ^ 2 + ‖β‖ ^ 4) with hX
  by_cases hc : (α, β) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
    rw [dualNorm_linForm le_rfl]
    exact iSup₂_le fun a b ↦ by simp
  have h4 : eLpNorm (linForm α β) 4 haarTorus = .ofReal (X ^ (1 / 4 : ℝ)) :=
    eLpNorm_linForm_four α β
  have h0 : eLpNorm (linForm α β) 4 haarTorus ≠ 0 :=
    eLpNorm_linForm_ne_zero (by norm_num) hc
  have h3 := (theorem3 hc).2
  rw [ENNReal.div_le_iff h0 (by rw [h4]; exact ENNReal.ofReal_ne_top), h4,
    ← ENNReal.ofReal_mul (by positivity)] at h3
  refine h3.trans (ENNReal.ofReal_le_one.2 ?_)
  have hX0 : 0 ≤ X := by positivity
  rw [Real.div_rpow hX0 (by norm_num), div_le_iff₀ (by positivity)] at h
  calc π / (2 * 6 ^ (1 / 4 : ℝ)) * X ^ (1 / 4 : ℝ)
      ≤ π / (2 * 6 ^ (1 / 4 : ℝ)) * (2 / π * 6 ^ (1 / 4 : ℝ)) := by gcongr
    _ = 1 := by
      have : (6 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (by positivity : (0 : ℝ) < 6 ^ (1 / 4 : ℝ)).ne'
      field_simp

/-- The remark after Theorem 2: if `|α| = |β|`, the conditions (1) and (2) coincide. -/
theorem conditions_iff_of_norm_eq {α β : ℂ} (h : ‖α‖ = ‖β‖) :
    (‖α‖ + ‖β‖) / 2 ≤ 2 / π ↔
      ((‖α‖ ^ 4 + 4 * ‖α * β‖ ^ 2 + ‖β‖ ^ 4) / 6) ^ (1 / 4 : ℝ) ≤ 2 / π := by
  have h1 : (‖α‖ ^ 4 + 4 * ‖α * β‖ ^ 2 + ‖β‖ ^ 4) / 6 = ‖β‖ ^ 4 := by
    rw [norm_mul, h]; ring
  have h2 : (‖β‖ ^ 4) ^ (1 / 4 : ℝ) = ‖β‖ := by
    rw [one_div]
    exact Real.pow_rpow_inv_natCast (norm_nonneg β) four_ne_zero
  rw [h1, h2, h, add_self_div_two]

/-- The Cayley transform of a point of the disc has positive real part. -/
private lemma re_cayley_pos {z : ℂ} (hz : ‖z‖ < 1) :
    0 < ((Complex.I - z) / (Complex.I + z)).re := by
  have h1 : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have h2 : Complex.I + z ≠ 0 := fun h ↦ by
    rw [eq_neg_of_add_eq_zero_right h, norm_neg, Complex.norm_I] at hz
    exact lt_irrefl _ hz
  have h3 : ((Complex.I - z) / (Complex.I + z)).re =
      (1 - Complex.normSq z) / Complex.normSq (Complex.I + z) := by
    rw [Complex.div_re, ← add_div]
    congr 1
    simp [Complex.normSq_apply]
    ring
  rw [h3]
  exact div_pos (sub_pos.2 h1) (Complex.normSq_pos.2 h2)

/-- The function `c Arg((i - z) / (i + z))` is harmonic in the disc, vanishes at the origin and has
`∂f(0) = ∂̄f(0) = c`. -/
theorem harmonicOnNhd_arg (c : ℂ) :
    let f : ℂ → ℂ := fun z ↦ c * Complex.arg ((Complex.I - z) / (Complex.I + z))
    InnerProductSpace.HarmonicOnNhd f (ball 0 1) ∧ f 0 = 0 ∧ dz f 0 = c ∧ dbar f 0 = c := by
  intro f
  set w : ℂ → ℂ := fun z ↦ (Complex.I - z) / (Complex.I + z) with hw
  have hI : ∀ z ∈ ball (0 : ℂ) 1, Complex.I + z ≠ 0 := fun z hz h ↦ by
    rw [mem_ball_zero_iff, eq_neg_of_add_eq_zero_right h, norm_neg, Complex.norm_I] at hz
    exact lt_irrefl _ hz
  have hd : DifferentiableOn ℂ (fun z ↦ Complex.log (w z)) (ball 0 1) := by
    refine DifferentiableOn.clog ?_ fun z hz ↦ Or.inl (re_cayley_pos (mem_ball_zero_iff.1 hz))
    exact (differentiableOn_id.const_sub _).div (differentiableOn_id.const_add _) hI
  set g : ℂ → ℂ := fun z ↦ Complex.log (w z) with hg
  have hf : f = fun z ↦ c * ((g z).im : ℂ) := by
    funext z
    simp only [f, hg, hw, Complex.log_im]
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hw0 : w 0 = 1 := by simp [hw, Complex.I_ne_zero]
  have hgd : HasDerivAt g (2 * Complex.I) 0 := by
    have h1 : HasDerivAt w ((-1 * (Complex.I + 0) - (Complex.I - 0) * 1) /
        (Complex.I + 0) ^ 2) 0 :=
      ((hasDerivAt_id (0 : ℂ)).const_sub _).div ((hasDerivAt_id (0 : ℂ)).const_add _)
        (hI 0 h0)
    have h2 := h1.clog (by rw [hw0]; exact Complex.one_mem_slitPlane)
    rw [hw0, div_one] at h2
    have h3 : (-1 * (Complex.I + 0) - (Complex.I - 0) * 1) / (Complex.I + 0) ^ 2 =
        2 * Complex.I := by
      rw [add_zero, sub_zero, div_eq_iff (pow_ne_zero 2 Complex.I_ne_zero)]
      linear_combination (-2 * Complex.I) * Complex.I_sq
    rwa [h3] at h2
  have him : f = fun z ↦ (c / (2 * Complex.I)) * (g z + -conj (g z)) := by
    rw [hf]
    funext z
    rw [← sub_eq_add_neg, Complex.sub_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp
  have h1 := hd.differentiableAt (isOpen_ball.mem_nhds h0)
  have h2 := h1.restrictScalars ℝ
  have h3 := h2.conj_comp
  have hI2 : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [hf]
    exact (hd.analyticOnNhd isOpen_ball z hz).harmonicAt_im.comp_CLM
      (c • Complex.ofRealCLM)
  · change c * (Complex.arg (w 0) : ℂ) = 0
    rw [hw0, Complex.arg_one, Complex.ofReal_zero, mul_zero]
  · rw [him, dz_const_mul, dz_add (g := fun z ↦ -conj (g z)) h2 h3.neg, dz_neg, dz_conj,
      dz_eq_deriv h1, dbar_eq_zero_of_differentiableAt h1, hgd.deriv, map_zero, neg_zero,
      add_zero, div_mul_cancel₀ _ hI2]
  · rw [him, dbar_const_mul, dbar_add (g := fun z ↦ -conj (g z)) h2 h3.neg, dbar_neg, dbar_conj,
      dz_eq_deriv h1, dbar_eq_zero_of_differentiableAt h1, hgd.deriv, zero_add, map_mul,
      Complex.conj_I, map_ofNat]
    field_simp

/-- The function `c Arg((i - z) / (i + z))` maps the disc into itself if and only if
`|c| ≤ 2/π`. -/
theorem mapsTo_arg_iff (c : ℂ) :
    MapsTo (fun z : ℂ ↦ c * Complex.arg ((Complex.I - z) / (Complex.I + z)))
      (ball 0 1) (ball 0 1) ↔ ‖c‖ ≤ 2 / π := by
  have hπ := Real.pi_pos
  constructor
  · intro h
    have key : ∀ θ ∈ Ioo (0 : ℝ) (π / 2), θ * ‖c‖ ≤ 1 := fun θ hθ ↦ by
      have hc : 0 < Real.cos (θ / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      set t := Real.tan (θ / 2) with ht
      have ht0 : 0 ≤ t :=
        Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith [hθ.1]) (by linarith [hθ.2])
      have ht1 : t < 1 := by
        rw [← Real.tan_pi_div_four]
        exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith [hθ.1])
          (by linarith) (by linarith [hθ.2])
      have hm : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
        rwa [mem_ball_zero_iff, Complex.norm_of_nonneg ht0]
      have hw : (Complex.I - t) / (Complex.I + t) = Complex.exp (θ * Complex.I) := by
        have hne : Complex.I + (t : ℂ) ≠ 0 := fun h ↦ by
          simpa using congrArg Complex.im h
        rw [div_eq_iff hne]
        have hs : (Real.sin (θ / 2) : ℂ) = t * Real.cos (θ / 2) := by
          rw [ht, ← Complex.ofReal_mul, Real.tan_mul_cos hc.ne']
        have he : Complex.exp (θ * Complex.I) =
            (Real.cos (θ / 2) + Real.sin (θ / 2) * Complex.I) ^ 2 := by
          rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I,
            ← Complex.exp_natCast_mul]
          push_cast
          ring_nf
        have h1 : (Real.cos (θ / 2) : ℂ) ^ 2 * (1 + (t : ℂ) ^ 2) = 1 := by
          have h2 := Real.sin_sq_add_cos_sq (θ / 2)
          have h3 : (Real.sin (θ / 2) : ℂ) ^ 2 + (Real.cos (θ / 2) : ℂ) ^ 2 = 1 := by
            exact_mod_cast h2
          rw [hs] at h3
          linear_combination h3
        rw [he, hs]
        linear_combination (-(Complex.I - t)) * h1 -
          (Real.cos (θ / 2) : ℂ) ^ 2 * t ^ 2 * (Complex.I + t) * Complex.I_sq -
          2 * (Real.cos (θ / 2) : ℂ) ^ 2 * t * Complex.I_sq
      have h1 := h hm
      rw [mem_ball_zero_iff] at h1
      simp only [hw] at h1
      rw [Complex.arg_exp_mul_I, (toIocMod_eq_self _).2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩,
        norm_mul, Complex.norm_of_nonneg hθ.1.le, mul_comm] at h1
      exact h1.le
    rw [le_div_iff₀ hπ, ← div_le_one two_pos]
    refine le_of_forall_radius_mul_le fun r hr ↦ ?_
    have h1 := key (r * (π / 2))
      ⟨mul_pos hr.1 (by positivity), mul_lt_of_lt_one_left (by positivity) hr.2⟩
    calc r * (‖c‖ * π / 2) = r * (π / 2) * ‖c‖ := by ring
      _ ≤ 1 := h1
  · intro hc z hz
    have h1 : |Complex.arg ((Complex.I - z) / (Complex.I + z))| < π / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (re_cayley_pos (mem_ball_zero_iff.1 hz)))
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖c‖ * |Complex.arg ((Complex.I - z) / (Complex.I + z))|
        ≤ 2 / π * |Complex.arg ((Complex.I - z) / (Complex.I + z))| := by gcongr
      _ < 2 / π * (π / 2) := by gcongr
      _ = 1 := by field_simp

/-- The pair `(c, c)` is realized by `c Arg((i - z) / (i + z))` if `|c| ≤ 2/π`. -/
private lemma isWirtingerPair_arg (c : ℂ) (hc : ‖c‖ ≤ 2 / π) : IsWirtingerPair c c := by
  obtain ⟨h1, h2, h3, h4⟩ := harmonicOnNhd_arg c
  exact ⟨_, ⟨h1, (mapsTo_arg_iff c).2 hc, h2⟩, h3, h4⟩

/-- The constant `2/π` cannot be improved in (1). -/
theorem two_div_pi_le_of_necessary {K : ℝ}
    (h : ∀ α β : ℂ, IsWirtingerPair α β → (‖α‖ + ‖β‖) / 2 ≤ K) : 2 / π ≤ K := by
  have h1 := isWirtingerPair_arg ((2 / π : ℝ) : ℂ)
  have h2 : ‖((2 / π : ℝ) : ℂ)‖ = 2 / π := Complex.norm_of_nonneg (by positivity)
  have h3 := h _ _ (h1 h2.le)
  rwa [h2, add_self_div_two] at h3

/-- The constant `2/π` cannot be improved in (2). -/
theorem le_two_div_pi_of_sufficient {K : ℝ}
    (h : ∀ α β : ℂ, ((‖α‖ ^ 4 + 4 * ‖α * β‖ ^ 2 + ‖β‖ ^ 4) / 6) ^ (1 / 4 : ℝ) ≤ K →
      IsWirtingerPair α β) : K ≤ 2 / π := by
  rcases lt_or_ge K 0 with hK | hK
  · exact hK.le.trans (by positivity)
  have h2 : ‖(K : ℂ)‖ = K := Complex.norm_of_nonneg hK
  have h4 : ((‖(K : ℂ)‖ ^ 4 + 4 * ‖(K : ℂ) * K‖ ^ 2 + ‖(K : ℂ)‖ ^ 4) / 6) ^ (1 / 4 : ℝ) = K := by
    rw [norm_mul, h2, show (K ^ 4 + 4 * (K * K) ^ 2 + K ^ 4) / 6 = K ^ 4 by ring, one_div]
    exact Real.pow_rpow_inv_natCast hK four_ne_zero
  have h5 := (h K K h4.le).add_norm_le
  rwa [h2, add_self_div_two] at h5

end SchwarzConverse
