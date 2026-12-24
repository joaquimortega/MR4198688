/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SchwarzConverse.Linear
import SchwarzConverse.Torus
import TauCeti.Analysis.Fourier.Torus.FourierCoeff

/-!
# Lemma 4, Lemma 5 and the norm of `z₁ + y z₂` in `(H⁴)*`
-/

open MeasureTheory Set Filter Topology AddCircle UnitAddTorus
open scoped ENNReal NNReal Real ComplexConjugate

public section

namespace SchwarzConverse

/-- The function `y(x) = √x (2 + x) / (1 + 2x)` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_yOf : StrictMonoOn yOf (Icc 0 1) := by
  intro a ha b _ hab
  have ha0 : (0 : ℝ) ≤ a := ha.1
  have hb0 : (0 : ℝ) ≤ b := ha0.trans hab.le
  have hsq (x : ℝ) (hx : 0 ≤ x) : yOf x ^ 2 = x * (2 + x) ^ 2 / (1 + 2 * x) ^ 2 := by
    rw [yOf, mul_pow, Real.sq_sqrt hx, div_pow, mul_div_assoc]
  have h : yOf a ^ 2 < yOf b ^ 2 := by
    rw [hsq a ha0, hsq b hb0, div_lt_div_iff₀ (by positivity) (by positivity), ← sub_pos]
    have e : b * (2 + b) ^ 2 * (1 + 2 * a) ^ 2 - a * (2 + a) ^ 2 * (1 + 2 * b) ^ 2
        = (b - a) * (4 + 4 * (a + b) + (a ^ 2 + a * b + b ^ 2) + 4 * a * b * (a + b)
          + 4 * a ^ 2 * b ^ 2) := by ring
    rw [e]
    exact mul_pos (sub_pos.2 hab) (by positivity)
  exact lt_of_pow_lt_pow_left₀ 2 (by unfold yOf; positivity) h

/-- The function `y(x)` maps `[0, 1]` onto `[0, 1]`, with `y(0) = 0` and `y(1) = 1`. -/
theorem bijOn_yOf : BijOn yOf (Icc 0 1) (Icc 0 1) := by
  have h0 : yOf 0 = 0 := by simp [yOf]
  have h1 : yOf 1 = 1 := by norm_num [yOf]
  have hc : ContinuousOn yOf (Icc 0 1) := by
    refine Real.continuous_sqrt.continuousOn.mul (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    intro x hx
    have := hx.1
    positivity
  refine ⟨fun x hx ↦ ?_, strictMonoOn_yOf.injOn, ?_⟩
  · have hm := strictMonoOn_yOf.monotoneOn
    exact ⟨h0 ▸ hm (left_mem_Icc.2 zero_le_one) hx hx.1,
      h1 ▸ hm hx (right_mem_Icc.2 zero_le_one) hx.2⟩
  · have := intermediate_value_Icc zero_le_one hc
    rwa [h0, h1] at this

/-- **Lemma 5**: the number `x` exists and is unique. -/
theorem existsUnique_yOf_eq {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ∃! x : ℝ, x ∈ Icc (0 : ℝ) 1 ∧ y = yOf x := by
  obtain ⟨x, hx, rfl⟩ := bijOn_yOf.surjOn hy
  exact ⟨x, ⟨hx, rfl⟩, fun x' h ↦ bijOn_yOf.injOn h.1 hx h.2.symm⟩

/-- The Fourier coefficients of a finite sum of monomials. -/
private theorem mFourierCoeff_sum_monomials {ι : Type*} [Fintype ι] (a : ι → ℂ)
    (β : ι → Fin 2 → ℤ) (α : Fin 2 → ℤ) :
    mFourierCoeff (fun t ↦ ∑ i, a i * mFourier (β i) t) α =
      ∑ i, if α = β i then a i else 0 := by
  have hint (i : ι) :
      Integrable (fun t ↦ mFourier (-α) t • (a i * mFourier (β i) t)) haarTorus :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  calc mFourierCoeff (fun t ↦ ∑ i, a i * mFourier (β i) t) α
      = ∑ i, mFourierCoeff (fun t ↦ a i * mFourier (β i) t) α := by
        simp only [mFourierCoeff, Finset.smul_sum]
        exact integral_finsetSum _ fun i _ ↦ hint i
    _ = ∑ i, if α = β i then a i else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have e : mFourierCoeff (fun t ↦ a i * mFourier (β i) t) α
            = a i * mFourierCoeff (mFourier (β i)) α := by
          simp only [mFourierCoeff, smul_eq_mul, mul_left_comm _ (a i)]
          exact integral_const_mul _ _
        rw [e, TauCeti.UnitAddTorus.mFourierCoeff_mFourier, Pi.single_apply, mul_ite, mul_one,
          mul_zero]

/-- The Fourier coefficients of a sum of four monomials. -/
private theorem mFourierCoeff_four_monomials (a₀ a₁ a₂ a₃ : ℂ) (β₀ β₁ β₂ β₃ α : Fin 2 → ℤ) :
    mFourierCoeff (fun t ↦ ∑ i : Fin 4, ![a₀, a₁, a₂, a₃] i * mFourier (![β₀, β₁, β₂, β₃] i) t) α =
      (if α = β₀ then a₀ else 0) + (if α = β₁ then a₁ else 0) + (if α = β₂ then a₂ else 0) +
        if α = β₃ then a₃ else 0 := by
  rw [mFourierCoeff_sum_monomials, Fin.sum_univ_four]
  rfl

/-- The expansion of `|g|² g` for `g = z₁ + √x z₂`. -/
private theorem norm_sq_mul_linForm_eq {x : ℝ} (hx : 0 ≤ x) (t : UnitAddTorus (Fin 2)) :
    (‖linForm 1 √x t‖ ^ 2 : ℝ) * linForm 1 √x t =
      ∑ i : Fin 4, ![(1 + 2 * x : ℂ), √x * (2 + x), √x, x] i *
        mFourier (![Pi.single 0 1, Pi.single 1 1,
          Pi.single 0 1 + Pi.single 0 1 + -Pi.single 1 1,
          -Pi.single 0 1 + Pi.single 1 1 + Pi.single 1 1] i) t := by
  have h (i : Fin 2) : mFourier (Pi.single i 1) t = (toCircle (t i) : ℂ) := by
    rw [mFourier_single, AddCircle.fourier_one]
  have hu (i : Fin 2) : (toCircle (t i) : ℂ) * conj (toCircle (t i) : ℂ) = 1 := by
    rw [Complex.mul_conj', Circle.norm_coe]; simp
  have hs : (√x : ℂ) ^ 2 = x := by exact_mod_cast Real.sq_sqrt hx
  simp only [Fin.sum_univ_four, Matrix.cons_val, mFourier_add, mFourier_neg, h]
  rw [Complex.ofReal_pow, ← Complex.mul_conj', ← hs]
  simp only [linForm, one_mul, map_add, map_mul, Complex.conj_ofReal]
  linear_combination ((toCircle (t 0) : ℂ) + 2 * √x * toCircle (t 1)) * hu 0
    + (2 * (√x : ℂ) ^ 2 * toCircle (t 0) + (√x : ℂ) ^ 3 * toCircle (t 1)) * hu 1

/-- **Lemma 5**: if `g(z) = z₁ + √x z₂` then `P(|g|² g) = (1 + 2x) φ_y` with `y = y(x)`. -/
theorem isRieszProj_norm_sq_mul {x : ℝ} (hx : 0 ≤ x) :
    IsRieszProj (fun t ↦ (‖linForm 1 √x t‖ ^ 2 : ℝ) * linForm 1 √x t)
      (fun t ↦ (1 + 2 * x : ℝ) * linForm 1 (yOf x) t) := by
  have hc := continuous_linForm 1 √x
  refine ⟨Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _),
    Continuous.integrable_of_hasCompactSupport
      (continuous_const.mul (continuous_linForm _ _)) (.of_compactSpace _), fun α ↦ ?_⟩
  have hg : (fun t ↦ (1 + 2 * x : ℝ) * linForm 1 (yOf x) t)
      = linForm (1 + 2 * x) (√x * (2 + x)) := by
    have h0 : (1 + 2 * x : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 1 + 2 * x).ne'
    funext t
    simp only [linForm, yOf]
    push_cast
    field_simp
  rw [hg, mFourierCoeff_linForm, funext (norm_sq_mul_linForm_eq hx),
    mFourierCoeff_four_monomials]
  have h01 : (Pi.single 0 1 : Fin 2 → ℤ) ≠ Pi.single 1 1 := fun h ↦ by
    simpa using congrFun h 0
  have h0 : (0 : Fin 2 → ℤ) ≤ Pi.single 0 1 := Pi.single_nonneg.2 zero_le_one
  have h1 : (0 : Fin 2 → ℤ) ≤ Pi.single 1 1 := Pi.single_nonneg.2 zero_le_one
  by_cases hα : 0 ≤ α
  · have h2 : α ≠ Pi.single 0 1 + Pi.single 0 1 + -Pi.single 1 1 := by
      rintro rfl
      simpa using hα 1
    have h3 : α ≠ -Pi.single 0 1 + Pi.single 1 1 + Pi.single 1 1 := by
      rintro rfl
      simpa using hα 0
    rw [ite_eq_left hα, ite_eq_right h2, ite_eq_right h3, add_zero, add_zero]
    split_ifs with he0 he1
    · exact absurd (he0.symm.trans he1) h01
    all_goals simp
  · have h2 : α ≠ Pi.single 0 1 := by
      rintro rfl
      exact hα h0
    have h3 : α ≠ Pi.single 1 1 := by
      rintro rfl
      exact hα h1
    rw [ite_eq_right hα, ite_eq_right h2, ite_eq_right h3]

/-- The formula (19): `‖φ_y‖_{(H⁴)*} = (1 + 4x + x²)^{3/4} / (1 + 2x)` for `y = y(x)`. -/
theorem dualNorm_four_yOf {x : ℝ} (hx : 0 ≤ x) : dualNorm 4 (linForm 1 (yOf x)) =
    .ofReal ((1 + 4 * x + x ^ 2) ^ (3 / 4 : ℝ) / (1 + 2 * x)) := by
  have hmem := memHardy_linForm (.ofReal 4) 1 √x
  have hne : ¬ linForm 1 √x =ᵐ[haarTorus] 0 := fun h ↦ by
    have h' := ae_linForm_ne_zero (a := 1) (b := (√x : ℂ)) (by simp)
    obtain ⟨t, ht, ht'⟩ := (h.and h').exists
    exact ht' ht
  have hφ0 : linForm 1 (yOf x) ≠ 0 := fun h ↦ by
    have h' := ae_linForm_ne_zero (a := 1) (b := (yOf x : ℂ)) (by simp)
    obtain ⟨t, ht⟩ := h'.exists
    exact ht (congrFun h t)
  have hext : IsExtremal (.ofReal 4) (linForm 1 (yOf x)) (linForm 1 √x) := by
    refine (isExtremal_iff (by norm_num) (isAnalyticPoly_linForm _ _) hφ0 hmem hne).2
      ⟨1 + 2 * x, by positivity, ?_⟩
    have e : (4 : ℝ) - 2 = (2 : ℕ) := by norm_num
    simp only [e, Real.rpow_natCast]
    exact isRieszProj_norm_sq_mul hx
  have h4 := hext.dualNorm_eq
  rw [ENNReal.ofReal_ofNat] at h4
  have hA : 0 < 1 + 4 * x + x ^ 2 := by positivity
  have hN : eLpNorm (linForm 1 √x) 4 haarTorus
      = .ofReal ((1 + 4 * x + x ^ 2) ^ (1 / 4 : ℝ)) := by
    rw [eLpNorm_linForm_four]
    congr 2
    have hs : √x ^ 4 = x ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hx]
    simp only [norm_one, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg x),
      Real.sq_sqrt hx, hs]
    ring
  have hP : pairing (linForm 1 √x) (linForm 1 (yOf x))
      = (((1 + 4 * x + x ^ 2) / (1 + 2 * x) : ℝ) : ℂ) := by
    rw [pairing_linForm, map_one, mul_one, Complex.conj_ofReal]
    have e : 1 + √x * yOf x = (1 + 4 * x + x ^ 2) / (1 + 2 * x) := by
      rw [yOf, ← mul_assoc, Real.mul_self_sqrt hx]
      have : (1 + 2 * x) ≠ 0 := by positivity
      field_simp
      ring
    exact_mod_cast e
  rw [h4, hN, hP, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  rw [div_right_comm]
  congr 1
  rw [show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num, Real.rpow_sub hA, Real.rpow_one]

/-- A linear function has a finite norm. -/
private theorem eLpNorm_linForm_ne_top' (p : ℝ≥0∞) (a b : ℂ) :
    eLpNorm (linForm a b) p haarTorus ≠ ∞ :=
  (memHardy_linForm p a b).memLp.eLpNorm_ne_top

/-- Rotating the coefficients does not increase the dual norm. -/
private theorem dualNorm_linForm_rotate_le {p : ℝ≥0∞} (hp : 1 ≤ p) {u v : ℂ} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (c₁ c₂ : ℂ) :
    dualNorm p (linForm (u * c₁) (v * c₂)) ≤ dualNorm p (linForm c₁ c₂) := by
  rw [dualNorm_linForm hp, dualNorm_linForm hp]
  refine iSup₂_le fun a b ↦ le_iSup₂_of_le (a * conj u) (b * conj v) (le_of_eq ?_)
  have hN : eLpNorm (linForm (a * conj u) (b * conj v)) p haarTorus
      = eLpNorm (linForm a b) p haarTorus := by
    rw [eLpNorm_linForm_norm, eLpNorm_linForm_norm p a]
    simp [hu, hv]
  rw [hN, map_mul, map_mul]
  ring_nf

/-- The dual norm of `c₁ z₁ + c₂ z₂` depends only on `|c₁|` and `|c₂|`. -/
private theorem dualNorm_linForm_norm {p : ℝ≥0∞} (hp : 1 ≤ p) (c₁ c₂ : ℂ) :
    dualNorm p (linForm c₁ c₂) = dualNorm p (linForm ‖c₁‖ ‖c₂‖) := by
  have key (c : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ c = u * ‖c‖ ∧ (‖c‖ : ℂ) = conj u * c := by
    obtain ⟨u, hu, h⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ c = u * ‖c‖ :=
      ⟨_, Complex.norm_exp_ofReal_mul_I c.arg, by
        rw [mul_comm]; exact (Complex.norm_mul_exp_arg_mul_I c).symm⟩
    refine ⟨u, hu, h, ?_⟩
    conv_rhs => rw [h]
    rw [← mul_assoc, Complex.conj_mul', hu]
    simp
  obtain ⟨u, hu, h1, h1'⟩ := key c₁
  obtain ⟨v, hv, h2, h2'⟩ := key c₂
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [h1, h2]
    exact dualNorm_linForm_rotate_le hp hu hv _ _
  · rw [h1', h2']
    exact dualNorm_linForm_rotate_le hp (by simpa using hu) (by simpa using hv) _ _

/-- The dual norm of `c₁ z₁ + c₂ z₂` is symmetric in `c₁` and `c₂`. -/
private theorem dualNorm_linForm_swap {p : ℝ≥0∞} (hp : 1 ≤ p) (c₁ c₂ : ℂ) :
    dualNorm p (linForm c₁ c₂) = dualNorm p (linForm c₂ c₁) := by
  have key (c d : ℂ) : dualNorm p (linForm c d) ≤ dualNorm p (linForm d c) := by
    rw [dualNorm_linForm hp, dualNorm_linForm hp]
    refine iSup₂_le fun a b ↦ le_iSup₂_of_le b a (le_of_eq ?_)
    rw [eLpNorm_linForm_swap, add_comm]
  exact le_antisymm (key _ _) (key _ _)

/-- The dual norm of a linear function is homogeneous. -/
private theorem dualNorm_linForm_smul {p : ℝ≥0∞} (hp : 1 ≤ p) (s c₁ c₂ : ℂ) :
    dualNorm p (linForm (s * c₁) (s * c₂)) = ‖s‖ₑ * dualNorm p (linForm c₁ c₂) := by
  simp only [dualNorm_linForm hp, ENNReal.mul_iSup]
  refine iSup_congr fun a ↦ iSup_congr fun b ↦ ?_
  rw [← mul_div_assoc]
  congr 1
  have e : a * conj (s * c₁) + b * conj (s * c₂) = conj s * (a * conj c₁ + b * conj c₂) := by
    rw [map_mul, map_mul]
    ring
  rw [e, eNorm_mul, RCLike.eNorm_conj]

/-- The norm of a linear function is homogeneous. -/
private theorem eLpNorm_linForm_smul (p : ℝ≥0∞) (s a b : ℂ) :
    eLpNorm (linForm (s * a) (s * b)) p haarTorus = ‖s‖ₑ * eLpNorm (linForm a b) p haarTorus := by
  have e : linForm (s * a) (s * b) = s • linForm a b := by
    funext t
    simp only [linForm, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, eLpNorm_const_smul]

/-- The quotient `‖φ‖_{(H⁴)*} / ‖φ‖_{H¹}` of a linear `φ ≠ 0` is that of some `φ_y`. -/
private theorem exists_ratio_eq {c₁ c₂ : ℂ} (hc : (c₁, c₂) ≠ (0, 0)) :
    ∃ y ∈ Icc (0 : ℝ) 1, dualNorm 4 (linForm c₁ c₂) / eLpNorm (linForm c₁ c₂) 1 haarTorus =
      dualNorm 4 (linForm 1 y) / eLpNorm (linForm 1 y) 1 haarTorus := by
  have h4 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have key (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a) :
      ∃ y ∈ Icc (0 : ℝ) 1, dualNorm 4 (linForm a b) / eLpNorm (linForm a b) 1 haarTorus =
        dualNorm 4 (linForm 1 y) / eLpNorm (linForm 1 y) 1 haarTorus := by
    refine ⟨b / a, ⟨by positivity, (div_le_one ha).2 hba⟩, ?_⟩
    have ea : (a : ℂ) = a * 1 := (mul_one _).symm
    have eb : (b : ℂ) = a * ((b / a : ℝ) : ℂ) := by
      exact_mod_cast (mul_div_cancel₀ b ha.ne').symm
    have h0 : ‖(a : ℂ)‖ₑ ≠ 0 := by simpa using ha.ne'
    conv_lhs => rw [ea, eb]
    rw [dualNorm_linForm_smul h4, eLpNorm_linForm_smul,
      ENNReal.mul_div_mul_left _ _ h0 eNorm_ne_top]
  rw [dualNorm_linForm_norm h4, eLpNorm_linForm_norm]
  rcases le_total ‖c₂‖ ‖c₁‖ with h | h
  · refine key _ _ ((norm_nonneg _).lt_of_ne' fun h1 ↦ hc ?_) (norm_nonneg _) h
    have h2 : ‖c₂‖ = 0 := le_antisymm (h1 ▸ h) (norm_nonneg _)
    rw [norm_eq_zero] at h1 h2
    rw [h1, h2]
  · rw [dualNorm_linForm_swap h4, eLpNorm_linForm_swap]
    refine key _ _ ((norm_nonneg _).lt_of_ne' fun h2 ↦ hc ?_) (norm_nonneg _) h
    have h1 : ‖c₁‖ = 0 := le_antisymm (h2 ▸ h) (norm_nonneg _)
    rw [norm_eq_zero] at h1 h2
    rw [h1, h2]

/-- If `h` pairs with the linear functions with norm at most one in `H^p`, then its linear part
`φ` has `‖φ‖_{(H^p)*} ≤ 1` and the same pairings with the linear functions. -/
private theorem exists_linForm_of_pairing_le {p : ℝ≥0∞} (hp : 1 ≤ p)
    {h : UnitAddTorus (Fin 2) → ℂ} (hh : Integrable h haarTorus)
    (hb : ∀ a b : ℂ, ‖pairing (linForm a b) h‖ₑ ≤ eLpNorm (linForm a b) p haarTorus) :
    ∃ c₁ c₂ : ℂ, dualNorm p (linForm c₁ c₂) ≤ 1 ∧
      ∀ a b : ℂ, pairing (linForm a b) (linForm c₁ c₂) = pairing (linForm a b) h := by
  set c : Fin 2 → ℂ := fun i ↦ mFourierCoeff h (Pi.single i 1) with hcdef
  have hcoe (i : Fin 2) : ∫ t, (toCircle (t i) : ℂ) * conj (h t) ∂haarTorus = conj (c i) := by
    simp only [hcdef, mFourierCoeff]
    rw [← integral_conj]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [mFourier_neg, mFourier_single, AddCircle.fourier_one, smul_eq_mul, map_mul,
      Complex.conj_conj]
  have hint (a : ℂ) (i : Fin 2) :
      Integrable (fun t ↦ a * ((toCircle (t i) : ℂ) * conj (h t))) haarTorus := by
    refine (Integrable.bdd_mul (c := 1) (Complex.conjLIE.toContinuousLinearEquiv
      |>.toContinuousLinearMap.integrable_comp hh) ?_ (.of_forall fun t ↦ by simp)).const_mul a
    exact (Continuous.aestronglyMeasurable (by fun_prop))
  have hP (a b : ℂ) : pairing (linForm a b) (linForm (c 0) (c 1)) = pairing (linForm a b) h := by
    rw [pairing_linForm, ← hcoe, ← hcoe, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint a 0) (hint b 1)]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [linForm]
    ring
  refine ⟨c 0, c 1, ?_, hP⟩
  rw [dualNorm_linForm hp]
  refine iSup₂_le fun a b ↦ ENNReal.div_le_of_le_mul ?_
  rw [one_mul, ← pairing_linForm, hP]
  exact hb a b

/-- A norming functional for a linear function `f` in `H¹`. -/
private theorem exists_norming_one (a b : ℂ) :
    ∃ c₁ c₂ : ℂ, dualNorm 1 (linForm c₁ c₂) ≤ 1 ∧
      ‖pairing (linForm a b) (linForm c₁ c₂)‖ₑ = eLpNorm (linForm a b) 1 haarTorus := by
  set f := linForm a b
  set h : UnitAddTorus (Fin 2) → ℂ := fun t ↦ f t / ‖f t‖ with hh
  have hfc : Continuous f := continuous_linForm a b
  have hle (t : UnitAddTorus (Fin 2)) : ‖h t‖ ≤ 1 := by
    simp only [hh, norm_div, Complex.norm_real, norm_norm]
    exact div_self_le_one _
  have hint : Integrable h haarTorus := by
    refine Integrable.of_bound ?_ 1 (.of_forall hle)
    exact (hfc.measurable.div
      (Complex.continuous_ofReal.comp hfc.norm).measurable).aestronglyMeasurable
  obtain ⟨c₁, c₂, hd, hP⟩ := exists_linForm_of_pairing_le le_rfl hint fun a' b' ↦ by
    rw [eLpNorm_one_eq_lintegral_eNorm (continuous_linForm a' b').aestronglyMeasurable]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t ↦ ?_)
    rw [eNorm_mul, RCLike.eNorm_conj]
    refine (mul_le_mul_right (?_ : ‖h t‖ₑ ≤ 1) _).trans (mul_one _).le
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (hle t)
  refine ⟨c₁, c₂, hd, ?_⟩
  have hfh : pairing f h = ((∫ t, ‖f t‖ ∂haarTorus : ℝ) : ℂ) := by
    rw [pairing, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [hh, map_div₀, Complex.conj_ofReal]
    rw [← mul_div_assoc, Complex.mul_conj', sq, mul_self_div_self]
  rw [hP, hfh, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg fun t ↦ norm_nonneg _),
    ofReal_integral_norm_eq_lintegral_eNorm,
    eLpNorm_one_eq_lintegral_eNorm hfc.aestronglyMeasurable]
  exact Continuous.integrable_of_hasCompactSupport hfc (.of_compactSpace _)

/-- Hölder's inequality for `∫ |u| |f|³`. -/
private theorem lintegral_mul_cube_le {u f : UnitAddTorus (Fin 2) → ℂ} (hu : Continuous u)
    (hf : Continuous f) : ∫⁻ t, ‖u t‖ₑ * ‖f t‖ₑ ^ 3 ∂haarTorus ≤
      eLpNorm u 4 haarTorus * eLpNorm f 4 haarTorus ^ 3 := by
  have hpq : Real.HolderConjugate 4 (4 / 3) := by
    rw [Real.holderConjugate_iff]; norm_num
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq haarTorus hpq hu.eNorm.aemeasurable
    (hf.eNorm.aemeasurable.pow_const 3)).trans_eq ?_
  have h3 (t : UnitAddTorus (Fin 2)) : (‖f t‖ₑ ^ 3) ^ (4 / 3 : ℝ) = ‖f t‖ₑ ^ (4 : ℝ) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hu.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  simp only [h3, ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast (_ ^ (1 / 4 : ℝ)), ← ENNReal.rpow_mul]
  norm_num

/-- A norming functional for a linear function `f ≠ 0` in `H⁴`. -/
private theorem exists_norming_four {a b : ℂ} (hab : (a, b) ≠ (0, 0)) :
    ∃ c₁ c₂ : ℂ, dualNorm 4 (linForm c₁ c₂) ≤ 1 ∧
      ‖pairing (linForm a b) (linForm c₁ c₂)‖ₑ = eLpNorm (linForm a b) 4 haarTorus := by
  set f := linForm a b with hf
  have hfc : Continuous f := continuous_linForm a b
  set N : ℝ := (eLpNorm f 4 haarTorus).toReal with hNdef
  have hN : eLpNorm f 4 haarTorus = .ofReal N :=
    (ENNReal.ofReal_toReal (eLpNorm_linForm_ne_top' _ _ _)).symm
  have hN0 : 0 < N := ENNReal.toReal_pos (eLpNorm_linForm_ne_zero (by norm_num) hab)
    (eLpNorm_linForm_ne_top' _ _ _)
  have hN4 : ∫ t, ‖f t‖ ^ 4 ∂haarTorus = N ^ 4 := by
    have h := (memHardy_linForm 4 a b).memLp.eLpNorm_eq_integral_rpow_norm (by norm_num)
      (by norm_num)
    have h0 : 0 ≤ ∫ t, ‖f t‖ ^ 4 ∂haarTorus := integral_nonneg fun t ↦ by positivity
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, ← hf] at h
    rw [hNdef, h, ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul h0]
    norm_num
  set h : UnitAddTorus (Fin 2) → ℂ := fun t ↦ (‖f t‖ ^ 2 / N ^ 3 : ℝ) * f t with hh
  have hint : Integrable h haarTorus :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  obtain ⟨c₁, c₂, hd, hP⟩ := exists_linForm_of_pairing_le (p := 4) (by norm_num) hint
    fun a' b' ↦ by
      have hu := continuous_linForm a' b'
      have e (t : UnitAddTorus (Fin 2)) : ‖linForm a' b' t * conj (h t)‖ₑ
          = (‖linForm a' b' t‖ₑ * ‖f t‖ₑ ^ 3) * .ofReal (N ^ 3)⁻¹ := by
        have e' : ‖h t‖ = ‖f t‖ ^ 3 * (N ^ 3)⁻¹ := by
          simp only [hh, norm_mul, Complex.norm_real]
          rw [Real.norm_of_nonneg (by positivity)]
          ring
        rw [eNorm_mul, RCLike.eNorm_conj, ← ofReal_norm (h t), e',
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
          ofReal_norm, mul_assoc]
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      simp only [e]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_left (lintegral_mul_cube_le hu hfc) _).trans_eq ?_
      rw [hN, ← ENNReal.ofReal_pow hN0.le, mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, mul_one]
  refine ⟨c₁, c₂, hd, ?_⟩
  have hfh : pairing f h = (N : ℂ) := by
    have e (t : UnitAddTorus (Fin 2)) :
        f t * conj (h t) = ((‖f t‖ ^ 4 * (N ^ 3)⁻¹ : ℝ) : ℂ) := by
      simp only [hh, map_mul, Complex.conj_ofReal]
      rw [mul_left_comm, Complex.mul_conj']
      push_cast
      ring
    simp only [pairing, e]
    rw [integral_complex_ofReal, integral_mul_const, hN4]
    congr 1
    field_simp
  rw [hP, hfh, hN, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hN0.le]

/-- `|⟨f, g⟩| ≤ ‖g‖_{(H^p)*} ‖f‖_p` and `|⟨g, f⟩| = |⟨f, g⟩|` for linear functions. -/
private theorem enorm_pairing_linForm_le {p : ℝ≥0∞} (hp : 1 ≤ p) (a b c d : ℂ) :
    ‖pairing (linForm a b) (linForm c d)‖ₑ ≤
        dualNorm p (linForm c d) * eLpNorm (linForm a b) p haarTorus ∧
      ‖pairing (linForm c d) (linForm a b)‖ₑ = ‖pairing (linForm a b) (linForm c d)‖ₑ := by
  refine ⟨eNorm_pairing_le hp (memHardy_linForm p a b) _, ?_⟩
  have e : pairing (linForm c d) (linForm a b) = conj (pairing (linForm a b) (linForm c d)) := by
    simp only [pairing_linForm, map_add, map_mul, Complex.conj_conj]
    ring
  rw [e, RCLike.eNorm_conj]

/-- The bounds of Lemma 4, with the infimum and the supremum computed for all linear
functions. -/
private theorem mem_Icc_of_bounds {m M : ℝ≥0∞}
    (hm : ∀ a b : ℂ, (a, b) ≠ (0, 0) →
      m * eLpNorm (linForm a b) 1 haarTorus ≤ dualNorm 4 (linForm a b))
    (hM : ∀ a b : ℂ, (a, b) ≠ (0, 0) →
      dualNorm 4 (linForm a b) ≤ M * eLpNorm (linForm a b) 1 haarTorus)
    {c₁ c₂ : ℂ} (hc : (c₁, c₂) ≠ (0, 0)) :
    dualNorm 1 (linForm c₁ c₂) / eLpNorm (linForm c₁ c₂) 4 haarTorus ∈ Icc m M := by
  have h4 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have hN0 := eLpNorm_linForm_ne_zero (p := 4) (by norm_num) hc
  have hNt := eLpNorm_linForm_ne_top' 4 c₁ c₂
  constructor
  · rw [ENNReal.le_div_iff_mul_le (.inl hN0) (.inl hNt)]
    obtain ⟨a, b, hd, hP⟩ := exists_norming_four hc
    have hab : (a, b) ≠ (0, 0) := fun h ↦ by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [pairing_linForm] at hP
      simp only [map_zero, mul_zero, add_zero, eNorm_zero] at hP
      exact hN0 hP.symm
    obtain ⟨h1, h2⟩ := enorm_pairing_linForm_le le_rfl a b c₁ c₂
    calc m * eLpNorm (linForm c₁ c₂) 4 haarTorus
        = m * ‖pairing (linForm a b) (linForm c₁ c₂)‖ₑ := by rw [← h2, hP]
      _ ≤ m * (dualNorm 1 (linForm c₁ c₂) * eLpNorm (linForm a b) 1 haarTorus) :=
          mul_le_mul_right h1 _
      _ = dualNorm 1 (linForm c₁ c₂) * (m * eLpNorm (linForm a b) 1 haarTorus) := by ring
      _ ≤ dualNorm 1 (linForm c₁ c₂) * 1 := mul_le_mul_right ((hm a b hab).trans hd) _
      _ = dualNorm 1 (linForm c₁ c₂) := mul_one _
  · refine ENNReal.div_le_of_le_mul ?_
    rw [dualNorm_linForm le_rfl]
    refine iSup₂_le fun a b ↦ ENNReal.div_le_of_le_mul ?_
    rw [← pairing_linForm]
    rcases eq_or_ne (a, b) (0, 0) with hab | hab
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
      simp [pairing_linForm]
    obtain ⟨h1, h2⟩ := enorm_pairing_linForm_le h4 c₁ c₂ a b
    rw [h2, mul_right_comm]
    exact h1.trans (mul_le_mul_left (hM a b hab) _)

/-- `m ‖φ‖_{H¹} ≤ ‖φ‖_{(H⁴)*}` for the infimum `m` of the quotients of the `φ_y`. -/
private theorem iInf_mul_le {a b : ℂ} (hab : (a, b) ≠ (0, 0)) :
    (⨅ y ∈ Icc (0 : ℝ) 1, dualNorm 4 (linForm 1 y) / eLpNorm (linForm 1 y) 1 haarTorus) *
      eLpNorm (linForm a b) 1 haarTorus ≤ dualNorm 4 (linForm a b) := by
  rw [← ENNReal.le_div_iff_mul_le (.inl (eLpNorm_linForm_ne_zero one_ne_zero hab))
    (.inl (eLpNorm_linForm_ne_top' _ _ _))]
  obtain ⟨y, hy, e⟩ := exists_ratio_eq hab
  exact e ▸ iInf₂_le y hy

/-- `‖φ‖_{(H⁴)*} ≤ M ‖φ‖_{H¹}` for the supremum `M` of the quotients of the `φ_y`. -/
private theorem le_iSup_mul {a b : ℂ} (hab : (a, b) ≠ (0, 0)) :
    dualNorm 4 (linForm a b) ≤
      (⨆ y ∈ Icc (0 : ℝ) 1, dualNorm 4 (linForm 1 y) / eLpNorm (linForm 1 y) 1 haarTorus) *
        eLpNorm (linForm a b) 1 haarTorus := by
  rw [← ENNReal.div_le_iff_le_mul (.inl (eLpNorm_linForm_ne_zero one_ne_zero hab))
    (.inl (eLpNorm_linForm_ne_top' _ _ _))]
  obtain ⟨y, hy, e⟩ := exists_ratio_eq hab
  exact e ▸ le_iSup₂ (f := fun (y : ℝ) (_ : y ∈ Icc (0 : ℝ) 1) ↦
    dualNorm 4 (linForm 1 y) / eLpNorm (linForm 1 y) 1 haarTorus) y hy

/-- **Lemma 4**: the bounds for `‖φ‖_{(H¹)*} / ‖φ‖_{H⁴}` by the infimum and the supremum of
`‖φ_y‖_{(H⁴)*} / ‖φ_y‖_{H¹}`, `0 ≤ y ≤ 1`. -/
theorem lemma4 {c₁ c₂ : ℂ} (hc : (c₁, c₂) ≠ (0, 0)) :
    dualNorm 1 (linForm c₁ c₂) / eLpNorm (linForm c₁ c₂) 4 haarTorus ∈
      Icc (⨅ y ∈ Icc (0 : ℝ) 1, dualNorm 4 (linForm 1 y) / eLpNorm (linForm 1 y) 1 haarTorus)
        (⨆ y ∈ Icc (0 : ℝ) 1, dualNorm 4 (linForm 1 y) / eLpNorm (linForm 1 y) 1 haarTorus) :=
  mem_Icc_of_bounds (fun _ _ ↦ iInf_mul_le) (fun _ _ ↦ le_iSup_mul) hc

/-- The quotient `‖φ_{y(x)}‖_{(H⁴)*} / ‖φ_{y(x)}‖_{H¹}` is a continuous function of `x`. -/
private theorem exists_continuousOn_ratio : ∃ G : ℝ → ℝ, ContinuousOn G (Icc 0 1) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ G x) ∧ ∀ x ∈ Icc (0 : ℝ) 1,
      dualNorm 4 (linForm 1 (yOf x)) / eLpNorm (linForm 1 (yOf x)) 1 haarTorus =
        .ofReal (G x) := by
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ → ℝ,
      N = fun x ↦ (eLpNorm (linForm 1 (yOf x)) 1 haarTorus).toReal := ⟨_, rfl⟩
  have hne (x : ℝ) : ((1 : ℂ), (yOf x : ℂ)) ≠ (0, 0) := by simp
  have hN0 (x : ℝ) : 0 < N x := by
    rw [hNdef]
    exact ENNReal.toReal_pos (eLpNorm_linForm_ne_zero one_ne_zero (hne x))
      (eLpNorm_linForm_ne_top' _ _ _)
  have hNc : ContinuousOn N (Icc 0 1) := by
    have hy : ContinuousOn yOf (Icc 0 1) := by
      refine Real.continuous_sqrt.continuousOn.mul
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_)
      have := hx.1
      positivity
    have key (g : ℝ → ℂ) (hg : ContinuousOn g (Icc 0 1)) : ContinuousOn
        (fun x ↦ (eLpNorm (linForm 1 (g x)) 1 haarTorus).toReal) (Icc 0 1) :=
      (continuous_eLpNorm_linForm (p := 1) le_rfl).comp_continuousOn
        (f := fun x ↦ ((1 : ℂ), g x)) (continuousOn_const.prodMk hg)
    rw [hNdef]
    exact key (fun x ↦ (yOf x : ℂ)) (Complex.continuous_ofReal.comp_continuousOn hy)
  refine ⟨fun x ↦ (1 + 4 * x + x ^ 2) ^ (3 / 4 : ℝ) / (1 + 2 * x) / N x, ?_, ?_, ?_⟩
  · refine ContinuousOn.div (ContinuousOn.div ?_ (by fun_prop) fun x hx ↦ ?_) hNc
      fun x _ ↦ (hN0 x).ne'
    · exact ((by fun_prop : Continuous fun x : ℝ ↦ 1 + 4 * x + x ^ 2).rpow_const
        fun _ ↦ .inr (by norm_num)).continuousOn
    · have := hx.1
      positivity
  · intro x hx
    have := hx.1
    have := hN0 x
    positivity
  · intro x hx
    rw [dualNorm_four_yOf hx.1, ENNReal.ofReal_div_of_pos (hN0 x), hNdef,
      ENNReal.ofReal_toReal (eLpNorm_linForm_ne_top' _ _ _)]

/-- **Lemma 4**: the lower bound is attained. -/
theorem lemma4_exists_eq_iInf : ∃ c₁ c₂ : ℂ, (c₁, c₂) ≠ (0, 0) ∧
    dualNorm 1 (linForm c₁ c₂) / eLpNorm (linForm c₁ c₂) 4 haarTorus =
      ⨅ y ∈ Icc (0 : ℝ) 1, dualNorm 4 (linForm 1 y) / eLpNorm (linForm 1 y) 1 haarTorus := by
  obtain ⟨G, hGc, -, hG⟩ := exists_continuousOn_ratio
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hGc
  have hy₀ := bijOn_yOf.mapsTo hx₀
  have hm : (⨅ y ∈ Icc (0 : ℝ) 1,
      dualNorm 4 (linForm 1 y) / eLpNorm (linForm 1 y) 1 haarTorus) =
      dualNorm 4 (linForm 1 (yOf x₀)) / eLpNorm (linForm 1 (yOf x₀)) 1 haarTorus := by
    refine le_antisymm (iInf₂_le _ hy₀) (le_iInf₂ fun y hy ↦ ?_)
    obtain ⟨x, hx, rfl⟩ := bijOn_yOf.surjOn hy
    rw [hG x₀ hx₀, hG x hx]
    exact ENNReal.ofReal_le_ofReal (hmin hx)
  have hne : ((1 : ℂ), (yOf x₀ : ℂ)) ≠ (0, 0) := by simp
  have hN0 := eLpNorm_linForm_ne_zero (p := 1) one_ne_zero hne
  have hNt := eLpNorm_linForm_ne_top' 1 1 (yOf x₀)
  obtain ⟨a, b, hd, hP⟩ := exists_norming_one 1 (yOf x₀)
  have hab : (a, b) ≠ (0, 0) := fun h ↦ by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [pairing_linForm] at hP
    simp only [map_zero, mul_zero, add_zero, eNorm_zero] at hP
    exact hN0 hP.symm
  refine ⟨a, b, hab, le_antisymm (ENNReal.div_le_of_le_mul (hd.trans ?_))
    (mem_Icc_of_bounds (fun _ _ ↦ iInf_mul_le) (fun _ _ ↦ le_iSup_mul) hab).1⟩
  obtain ⟨h1, h2⟩ := enorm_pairing_linForm_le (p := 4) (by norm_num) a b 1 (yOf x₀)
  rw [← ENNReal.mul_le_mul_iff_left hN0 hNt, one_mul]
  calc eLpNorm (linForm 1 (yOf x₀)) 1 haarTorus
      = ‖pairing (linForm a b) (linForm 1 (yOf x₀))‖ₑ := by rw [← h2, hP]
    _ ≤ dualNorm 4 (linForm 1 (yOf x₀)) * eLpNorm (linForm a b) 4 haarTorus := h1
    _ = _ := by
        rw [hm, mul_right_comm, ENNReal.div_mul_cancel hN0 hNt]

/-- **Lemma 4**: the upper bound is attained. -/
theorem lemma4_exists_eq_iSup : ∃ c₁ c₂ : ℂ, (c₁, c₂) ≠ (0, 0) ∧
    dualNorm 1 (linForm c₁ c₂) / eLpNorm (linForm c₁ c₂) 4 haarTorus =
      ⨆ y ∈ Icc (0 : ℝ) 1, dualNorm 4 (linForm 1 y) / eLpNorm (linForm 1 y) 1 haarTorus := by
  obtain ⟨G, hGc, -, hG⟩ := exists_continuousOn_ratio
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hGc
  have hy₀ := bijOn_yOf.mapsTo hx₀
  have hM : (⨆ y ∈ Icc (0 : ℝ) 1,
      dualNorm 4 (linForm 1 y) / eLpNorm (linForm 1 y) 1 haarTorus) =
      dualNorm 4 (linForm 1 (yOf x₀)) / eLpNorm (linForm 1 (yOf x₀)) 1 haarTorus := by
    refine le_antisymm (iSup₂_le fun y hy ↦ ?_)
      (le_iSup₂ (f := fun (y : ℝ) (_ : y ∈ Icc (0 : ℝ) 1) ↦
        dualNorm 4 (linForm 1 y) / eLpNorm (linForm 1 y) 1 haarTorus) _ hy₀)
    obtain ⟨x, hx, rfl⟩ := bijOn_yOf.surjOn hy
    rw [hG x₀ hx₀, hG x hx]
    exact ENNReal.ofReal_le_ofReal (hmax hx)
  have hne : ((1 : ℂ), (yOf x₀ : ℂ)) ≠ (0, 0) := by simp
  have hN0 := eLpNorm_linForm_ne_zero (p := 1) one_ne_zero hne
  have hNt := eLpNorm_linForm_ne_top' 1 1 (yOf x₀)
  obtain ⟨a, b, hab, hext⟩ := exists_isExtremal_linForm (p := 4) (by norm_num) 1 (yOf x₀)
  have hA0 := eLpNorm_linForm_ne_zero (p := 4) (by norm_num) hab
  have hAt := eLpNorm_linForm_ne_top' 4 a b
  refine ⟨a, b, hab, le_antisymm
    (mem_Icc_of_bounds (fun _ _ ↦ iInf_mul_le) (fun _ _ ↦ le_iSup_mul) hab).2 ?_⟩
  rw [ENNReal.le_div_iff_mul_le (.inl hA0) (.inl hAt),
    ← ENNReal.mul_le_mul_iff_left hN0 hNt]
  obtain ⟨h1, h2⟩ := enorm_pairing_linForm_le (p := 1) le_rfl 1 (yOf x₀) a b
  refine le_trans (le_of_eq ?_) h1
  rw [hM, mul_right_comm, ENNReal.div_mul_cancel hN0 hNt, ← h2, hext.dualNorm_eq,
    ENNReal.div_mul_cancel hA0 hAt]

end SchwarzConverse
