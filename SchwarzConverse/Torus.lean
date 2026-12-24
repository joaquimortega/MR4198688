/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SchwarzConverse.Basic

import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Linear functions on the torus

Norms, Fourier coefficients and inner products of `φ(z) = c₁ z₁ + c₂ z₂`.
-/

open MeasureTheory Set Filter Topology AddCircle UnitAddTorus
open scoped ENNReal NNReal Real ComplexConjugate

public section

namespace SchwarzConverse

variable {p : ℝ≥0∞} {a b c d : ℂ}

/-- `z^{(m, n)} = z₁^m z₂^n`. -/
private theorem mFourier_two (m n : ℤ) (t : UnitAddTorus (Fin 2)) :
    mFourier ![m, n] t = (toCircle (t 0) : ℂ) ^ m * (toCircle (t 1) : ℂ) ^ n := by
  simp [mFourier, Fin.prod_univ_two, toCircle_zsmul]

/-- `a z₁ + b z₂` as a combination of characters. -/
private theorem linForm_eq_mFourier (a b : ℂ) (t : UnitAddTorus (Fin 2)) :
    linForm a b t = a * mFourier ![1, 0] t + b * mFourier ![0, 1] t := by
  simp [linForm, mFourier_two]

/-- The first unit multi-index is `(1, 0)`. -/
private theorem pi_single_zero : (Pi.single 0 1 : Fin 2 → ℤ) = ![1, 0] := by
  ext i; fin_cases i <;> simp

/-- The second unit multi-index is `(0, 1)`. -/
private theorem pi_single_one : (Pi.single 1 1 : Fin 2 → ℤ) = ![0, 1] := by
  ext i; fin_cases i <;> simp

/-- The inner product with a trigonometric polynomial, in terms of Fourier coefficients. -/
private theorem pairing_sum_mFourier {f : UnitAddTorus (Fin 2) → ℂ} (hf : Continuous f)
    (s : Finset (Fin 2 → ℤ)) (c : (Fin 2 → ℤ) → ℂ) :
    pairing f (fun t ↦ ∑ β ∈ s, c β * mFourier β t) =
      ∑ β ∈ s, conj (c β) * mFourierCoeff f β := by
  have h (t : UnitAddTorus (Fin 2)) : f t * conj (∑ β ∈ s, c β * mFourier β t) =
      ∑ β ∈ s, conj (c β) * (mFourier (-β) t * f t) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [map_mul, mFourier_neg]
    ring
  simp only [pairing, h]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun β _ ↦ integral_const_mul _ _
  · exact fun β _ ↦ Continuous.integrable_of_compactSpace (by fun_prop)

/-- Parseval's identity for a trigonometric polynomial. -/
private theorem integral_norm_sq_sum_mFourier (s : Finset (Fin 2 → ℤ))
    (c : (Fin 2 → ℤ) → ℂ) :
    ∫ t, ‖∑ β ∈ s, c β * mFourier β t‖ ^ 2 ∂haarTorus = ∑ β ∈ s, ‖c β‖ ^ 2 := by
  have h := pairing_sum_mFourier (f := fun t ↦ ∑ β ∈ s, c β * mFourier β t) (by fun_prop) s c
  simp only [pairing, Complex.mul_conj'] at h
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  push_cast
  rw [h]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  rw [TauCeti.UnitAddTorus.mFourierCoeff_sum_mul_mFourier, ite_eq_left hβ, mul_comm,
    Complex.mul_conj']

/-- The map `(z₁, z₂) ↦ conj(z₁) z₂` from `𝕋²` to `𝕋` preserves the Haar measures. -/
theorem measurePreserving_sub : MeasurePreserving
    (fun t : UnitAddTorus (Fin 2) ↦ t 1 - t 0) haarTorus haarAddCircle := by
  exact measurePreserving_snd.comp
    ((measurePreserving_prod_sub haarAddCircle haarAddCircle).comp
      (measurePreserving_finTwoArrow haarAddCircle))

/-- `c₁ z₁ + c₂ z₂` is continuous. -/
theorem continuous_linForm (a b : ℂ) : Continuous (linForm a b) := by
  unfold linForm
  fun_prop

/-- `c₁ z₁ + c₂ z₂` is an analytic polynomial. -/
theorem isAnalyticPoly_linForm (a b : ℂ) : IsAnalyticPoly (linForm a b) := by
  have hne : (![1, 0] : Fin 2 → ℤ) ≠ ![0, 1] := fun h ↦ by simpa using congrFun h 0
  refine ⟨{![1, 0], ![0, 1]}, fun β ↦ if β = ![1, 0] then a else b, ?_, ?_⟩
  · intro β hβ
    rcases Finset.mem_insert.1 hβ with rfl | hβ
    · intro i; fin_cases i <;> simp
    · rw [Finset.mem_singleton] at hβ
      subst hβ
      intro i; fin_cases i <;> simp
  · funext t
    rw [Finset.sum_pair hne]
    simp [hne.symm, linForm_eq_mFourier]

/-- `|a z₁ + b z₂| = |a + b conj(z₁) z₂|`. -/
theorem norm_linForm (a b : ℂ) (t : UnitAddTorus (Fin 2)) :
    ‖linForm a b t‖ = ‖a + b * toCircle (t 1 - t 0)‖ := by
  have h : toCircle (t 1) = toCircle (t 0) * toCircle (t 1 - t 0) := by
    rw [← toCircle_add, add_sub_cancel]
  have h' : linForm a b t = toCircle (t 0) * (a + b * toCircle (t 1 - t 0)) := by
    rw [linForm, h, Circle.coe_mul]
    ring
  rw [h', norm_mul, Circle.norm_coe, one_mul]

/-- The norm of `a z₁ + b z₂` is the norm of `a + b w` on the circle. -/
theorem eLpNorm_linForm (p : ℝ≥0∞) (a b : ℂ) : eLpNorm (linForm a b) p haarTorus =
    eLpNorm (fun s : UnitAddCircle ↦ a + b * toCircle s) p haarAddCircle := by
  have hg : Continuous fun s : UnitAddCircle ↦ a + b * toCircle s := by fun_prop
  rw [← eLpNorm_comp_measurePreserving hg.aestronglyMeasurable measurePreserving_sub]
  exact eLpNorm_congr_norm_ae (continuous_linForm a b).aestronglyMeasurable
    (hg.comp (by fun_prop)).aestronglyMeasurable (.of_forall (norm_linForm a b))

/-- The norm of `a z₁ + b z₂` depends only on `|a|` and `|b|`. -/
theorem eLpNorm_linForm_norm (p : ℝ≥0∞) (a b : ℂ) :
    eLpNorm (linForm a b) p haarTorus = eLpNorm (linForm ‖a‖ ‖b‖) p haarTorus := by
  set u : ℂ := (Circle.exp a.arg : ℂ)
  set v : ℂ := (Circle.exp b.arg : ℂ)
  have ha : a = ‖a‖ * u := by
    simp only [u, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  have hb : b = ‖b‖ * v := by
    simp only [v, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : UnitAddCircle, toCircle s₀ = Circle.exp b.arg / Circle.exp a.arg :=
    ⟨(homeomorphCircle one_ne_zero).symm _, by
      rw [← homeomorphCircle_apply one_ne_zero, Homeomorph.apply_symm_apply]⟩
  have huv : u * toCircle s₀ = v := by
    simp only [u, v, hs₀, ← Circle.coe_mul, mul_div_cancel]
  have hg : Continuous fun s : UnitAddCircle ↦ (‖a‖ : ℂ) + ‖b‖ * toCircle s := by fun_prop
  have hg' : Continuous fun s : UnitAddCircle ↦ a + b * toCircle s := by fun_prop
  rw [eLpNorm_linForm, eLpNorm_linForm, ← eLpNorm_comp_measurePreserving
    hg.aestronglyMeasurable (measurePreserving_add_right haarAddCircle s₀)]
  refine eLpNorm_congr_norm_ae hg'.aestronglyMeasurable
    (hg.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun s ↦ ?_)
  have h : a + b * toCircle s = u * (‖a‖ + ‖b‖ * toCircle (s + s₀)) := by
    conv_lhs => rw [ha, hb, ← huv]
    rw [toCircle_add, Circle.coe_mul]
    ring
  rw [h, norm_mul, Circle.norm_coe, one_mul, Function.comp_apply]

/-- The norm of `a z₁ + b z₂` is symmetric in `a` and `b`. -/
theorem eLpNorm_linForm_swap (p : ℝ≥0∞) (a b : ℂ) :
    eLpNorm (linForm a b) p haarTorus = eLpNorm (linForm b a) p haarTorus := by
  have hg : Continuous fun s : UnitAddCircle ↦ b + a * toCircle s := by fun_prop
  have hg' : Continuous fun s : UnitAddCircle ↦ a + b * toCircle s := by fun_prop
  rw [eLpNorm_linForm, eLpNorm_linForm, ← eLpNorm_comp_measurePreserving
    hg.aestronglyMeasurable (Measure.measurePreserving_neg haarAddCircle)]
  refine eLpNorm_congr_norm_ae hg'.aestronglyMeasurable
    (hg.comp continuous_neg).aestronglyMeasurable (.of_forall fun s ↦ ?_)
  have h : a + b * toCircle s = toCircle s * (b + a * toCircle (-s)) := by
    have h1 : (toCircle s : ℂ) * toCircle (-s) = 1 := by
      rw [← Circle.coe_mul, ← toCircle_add, add_neg_cancel, toCircle_zero, Circle.coe_one]
    linear_combination -a * h1
  rw [h, norm_mul, Circle.norm_coe, one_mul, Function.comp_apply]

/-- The Fourier coefficients of `a z₁ + b z₂`. -/
theorem mFourierCoeff_linForm (a b : ℂ) (α : Fin 2 → ℤ) :
    mFourierCoeff (linForm a b) α =
      if α = Pi.single 0 1 then a else if α = Pi.single 1 1 then b else 0 := by
  have hne : (![1, 0] : Fin 2 → ℤ) ≠ ![0, 1] := fun h ↦ by simpa using congrFun h 0
  have h : linForm a b = fun t ↦ ∑ β ∈ ({![1, 0], ![0, 1]} : Finset (Fin 2 → ℤ)),
      (if β = ![1, 0] then a else b) * mFourier β t := by
    funext t
    rw [Finset.sum_pair hne, ite_eq_left rfl, ite_eq_right hne.symm, linForm_eq_mFourier]
  rw [h, TauCeti.UnitAddTorus.mFourierCoeff_sum_mul_mFourier, pi_single_zero, pi_single_one]
  by_cases h0 : α = ![1, 0]
  · simp [h0]
  by_cases h1 : α = ![0, 1]
  · simp [h1, hne.symm]
  simp [h0, h1]

/-- `a z₁ + b z₂` is in all the Hardy spaces. -/
theorem memHardy_linForm (p : ℝ≥0∞) (a b : ℂ) : MemHardy p (linForm a b) := by
  refine ⟨(continuous_linForm a b).memLp_of_hasCompactSupport (.of_compactSpace _),
    fun α hα ↦ ?_⟩
  rw [mFourierCoeff_linForm, ite_eq_right, ite_eq_right]
  · rintro rfl
    exact hα (Pi.single_nonneg.2 zero_le_one)
  · rintro rfl
    exact hα (Pi.single_nonneg.2 zero_le_one)

/-- `a z₁ + b z₂` is integrable. -/
theorem integrable_linForm (a b : ℂ) : Integrable (linForm a b) haarTorus :=
  (continuous_linForm a b).integrable_of_compactSpace

/-- The norm of a linear function is finite. -/
theorem eLpNorm_linForm_ne_top (p : ℝ≥0∞) (a b : ℂ) : eLpNorm (linForm a b) p haarTorus ≠ ∞ :=
  (memHardy_linForm p a b).memLp.eLpNorm_ne_top

/-- The norm of a linear function is homogeneous. -/
theorem eLpNorm_linForm_mul (p : ℝ≥0∞) (k a b : ℂ) :
    eLpNorm (linForm (k * a) (k * b)) p haarTorus = ‖k‖ₑ * eLpNorm (linForm a b) p haarTorus := by
  have h : linForm (k * a) (k * b) = k • linForm a b := by
    funext t
    simp only [linForm, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, eLpNorm_const_smul]

/-- The norms of a linear function increase with the exponent. -/
theorem eLpNorm_linForm_mono {r : ℝ≥0∞} (h : p ≤ r) (a b : ℂ) :
    eLpNorm (linForm a b) p haarTorus ≤ eLpNorm (linForm a b) r haarTorus :=
  eLpNorm_le_eLpNorm_of_exponent_le h

/-- A linear function is its own Riesz projection. -/
theorem isRieszProj_linForm (a b : ℂ) : IsRieszProj (linForm a b) (linForm a b) where
  integrable_left := integrable_linForm a b
  integrable_right := integrable_linForm a b
  coeff_eq α := by
    split_ifs with h
    · rfl
    · exact (memHardy_linForm 2 a b).coeff_eq_zero α h

/-- `⟨a z₁ + b z₂, c z₁ + d z₂⟩ = a conj(c) + b conj(d)`. -/
theorem pairing_linForm (a b c d : ℂ) :
    pairing (linForm a b) (linForm c d) = a * conj c + b * conj d := by
  have hne : (![1, 0] : Fin 2 → ℤ) ≠ ![0, 1] := fun h ↦ by simpa using congrFun h 0
  have h : linForm c d = fun t ↦ ∑ β ∈ ({![1, 0], ![0, 1]} : Finset (Fin 2 → ℤ)),
      (if β = ![1, 0] then c else d) * mFourier β t := by
    funext t
    rw [Finset.sum_pair hne, ite_eq_left rfl, ite_eq_right hne.symm, linForm_eq_mFourier]
  rw [h, pairing_sum_mFourier (continuous_linForm a b), Finset.sum_pair hne, ite_eq_left rfl,
    ite_eq_right hne.symm, mFourierCoeff_linForm, mFourierCoeff_linForm, pi_single_zero,
    pi_single_one, ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_left rfl, mul_comm a, mul_comm b]

/-- A linear function that is not zero vanishes only on a null set. -/
theorem ae_linForm_ne_zero (h : (a, b) ≠ (0, 0)) : ∀ᵐ t ∂haarTorus, linForm a b t ≠ 0 := by
  have hsub : {s : UnitAddCircle | a + b * toCircle s = 0}.Subsingleton := by
    intro x hx y hy
    rcases eq_or_ne b 0 with rfl | hb
    · have ha : a = 0 := by simpa using hx
      exact absurd (by rw [ha]) h
    · refine injective_toCircle one_ne_zero (Circle.coe_injective ?_)
      exact mul_left_cancel₀ hb (add_left_cancel (hx.trans hy.symm))
  have h0 : ∀ᵐ s ∂haarAddCircle (T := 1), a + b * toCircle s ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq, not_not] using hsub.measure_zero _
  filter_upwards [measurePreserving_sub.quasiMeasurePreserving.ae h0] with t ht
  rwa [← norm_ne_zero_iff, norm_linForm, norm_ne_zero_iff]

/-- The norm of a linear function is zero only if the function is zero. -/
theorem eLpNorm_linForm_ne_zero (hp : p ≠ 0) (h : (a, b) ≠ (0, 0)) :
    eLpNorm (linForm a b) p haarTorus ≠ 0 := by
  rw [Ne, eLpNorm_eq_zero_iff hp]
  intro h0
  obtain ⟨t, ht, ht'⟩ := (h0.and (ae_linForm_ne_zero h)).exists
  exact ht' ht

/-- The norm of `a z₁ + b z₂` is a continuous function of `(a, b)`. -/
theorem continuous_eLpNorm_linForm (hp : 1 ≤ p) :
    Continuous fun c : ℂ × ℂ ↦ (eLpNorm (linForm c.1 c.2) p haarTorus).toReal := by
  set N : ℂ × ℂ → ℝ := fun c ↦ (eLpNorm (linForm c.1 c.2) p haarTorus).toReal
  refine (LipschitzWith.of_le_add_mul 2 (f := N) fun x y ↦ ?_).continuous
  have hfin (c : ℂ × ℂ) : eLpNorm (linForm c.1 c.2) p haarTorus ≠ ∞ :=
    (memHardy_linForm p c.1 c.2).memLp.eLpNorm_ne_top
  have hsplit : linForm x.1 x.2 = linForm y.1 y.2 + linForm (x.1 - y.1) (x.2 - y.2) := by
    funext t
    simp only [linForm, Pi.add_apply]
    ring
  have hbd : eLpNorm (linForm (x.1 - y.1) (x.2 - y.2)) p haarTorus ≤
      .ofReal (2 * dist x y) := by
    refine (eLpNorm_le_of_ae_bound (C := 2 * dist x y)
      (continuous_linForm _ _).aestronglyMeasurable (.of_forall fun t ↦ ?_)).trans_eq (by simp)
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Circle.norm_coe, mul_one, two_mul]
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact add_le_add (le_max_left _ _) (le_max_right _ _) |>.trans_eq (two_mul _).symm
      |>.trans_eq (two_mul _)
  have h : eLpNorm (linForm x.1 x.2) p haarTorus ≤
      eLpNorm (linForm y.1 y.2) p haarTorus + .ofReal (2 * dist x y) := by
    rw [hsplit]
    exact (eLpNorm_add_le hp).trans (add_le_add le_rfl hbd)
  have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin y, ENNReal.ofReal_ne_top⟩) h
  rw [ENNReal.toReal_add (hfin y) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at h'
  simpa [N] using h'

/-- `‖a z₁ + b z₂‖₂ = (|a|² + |b|²)^{1/2}`. -/
theorem eLpNorm_linForm_two (a b : ℂ) :
    eLpNorm (linForm a b) 2 haarTorus = .ofReal √(‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hne : (![1, 0] : Fin 2 → ℤ) ≠ ![0, 1] := fun h ↦ by simpa using congrFun h 0
  have h : ∫ t, ‖linForm a b t‖ ^ 2 ∂haarTorus = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    have := integral_norm_sq_sum_mFourier {![1, 0], ![0, 1]}
      (fun β ↦ if β = ![1, 0] then a else b)
    simp only [Finset.sum_pair hne, ite_eq_left, ite_eq_right hne.symm,
      ← linForm_eq_mFourier] at this
    exact this
  rw [(memHardy_linForm 2 a b).memLp.eLpNorm_eq_integral_rpow_norm two_ne_zero
    ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
  simp only [Real.rpow_two]
  rw [h, Real.sqrt_eq_rpow, one_div]

/-- `‖a z₁ + b z₂‖₄ = (|a|⁴ + 4 |a b|² + |b|⁴)^{1/4}`. -/
theorem eLpNorm_linForm_four (a b : ℂ) : eLpNorm (linForm a b) 4 haarTorus =
    .ofReal ((‖a‖ ^ 4 + 4 * ‖a * b‖ ^ 2 + ‖b‖ ^ 4) ^ (1 / 4 : ℝ)) := by
  set c : (Fin 2 → ℤ) → ℂ := fun β ↦
    if β = ![2, 0] then a ^ 2 else if β = ![1, 1] then 2 * a * b else b ^ 2 with hc
  have h1 : (![2, 0] : Fin 2 → ℤ) ∉ ({![1, 1], ![0, 2]} : Finset (Fin 2 → ℤ)) := by decide
  have h2 : (![1, 1] : Fin 2 → ℤ) ≠ ![0, 2] := fun h ↦ by simpa using congrFun h 0
  have h3 : (![1, 1] : Fin 2 → ℤ) ≠ ![2, 0] := fun h ↦ by simpa using congrFun h 0
  have h4 : (![0, 2] : Fin 2 → ℤ) ≠ ![2, 0] := fun h ↦ by simpa using congrFun h 0
  have hsq (t : UnitAddTorus (Fin 2)) :
      ∑ β ∈ ({![2, 0], ![1, 1], ![0, 2]} : Finset (Fin 2 → ℤ)), c β * mFourier β t =
        linForm a b t ^ 2 := by
    rw [Finset.sum_insert h1, Finset.sum_pair h2]
    simp only [hc, ite_eq_left, ite_eq_right h2.symm, ite_eq_right h3, ite_eq_right h4,
      mFourier_two, linForm, zpow_ofNat]
    ring
  have h : ∫ t, ‖linForm a b t‖ ^ 4 ∂haarTorus = ‖a‖ ^ 4 + 4 * ‖a * b‖ ^ 2 + ‖b‖ ^ 4 := by
    have := integral_norm_sq_sum_mFourier {![2, 0], ![1, 1], ![0, 2]} c
    simp only [hsq, norm_pow, ← pow_mul] at this
    rw [this, Finset.sum_insert h1, Finset.sum_pair h2]
    simp only [hc, ite_eq_left, ite_eq_right h2.symm, ite_eq_right h3, ite_eq_right h4,
      norm_mul, norm_pow, RCLike.norm_ofNat]
    ring
  rw [(memHardy_linForm 4 a b).memLp.eLpNorm_eq_integral_rpow_norm four_ne_zero
    ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
  simp only [Real.rpow_ofNat]
  rw [h, one_div]

end SchwarzConverse
