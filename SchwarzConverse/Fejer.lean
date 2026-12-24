/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SchwarzConverse.Torus

import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Fejér means on the torus

The analytic polynomials are dense in `H^p(𝕋²)`, `1 ≤ p < ∞`, so an inner product with
`f ∈ H^p(𝕋²)` only depends on the Riesz projection of the other factor.
-/

open MeasureTheory Set Filter Topology AddCircle UnitAddTorus
open scoped ENNReal NNReal Real ComplexConjugate

public section

namespace SchwarzConverse

variable {p q : ℝ≥0∞} {f ψ φ : UnitAddTorus (Fin 2) → ℂ}

/-! ### Characters -/

private theorem fejer_integrable_of_continuous {g : UnitAddTorus (Fin 2) → ℂ}
    (hg : Continuous g) : Integrable g haarTorus :=
  hg.integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem integral_mFourier_haarTorus (β : Fin 2 → ℤ) :
    ∫ t, mFourier β t ∂haarTorus = if β = 0 then 1 else 0 := by
  have h : mFourierCoeff (mFourier β) 0 = ∫ t, mFourier β t ∂haarTorus := by
    change ∫ t, mFourier (-0) t • mFourier β t ∂haarTorus = _
    simp [mFourier_zero]
  rw [← h, TauCeti.UnitAddTorus.mFourierCoeff_mFourier, Pi.single_apply]
  simp only [eq_comm]

private theorem mFourier_apply_sub (β : Fin 2 → ℤ) (t u : UnitAddTorus (Fin 2)) :
    mFourier β (t - u) = mFourier β t * mFourier (-β) u := by
  simp only [mFourier, ContinuousMap.coe_mk, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [AddCircle.fourier_apply, sub_eq_add_neg, toCircle_add]

private theorem pairing_mFourier (β : Fin 2 → ℤ) (g : UnitAddTorus (Fin 2) → ℂ) :
    pairing (mFourier β) g = conj (mFourierCoeff g β) := by
  change _ = conj (∫ t, mFourier (-β) t • g t ∂haarTorus)
  rw [← integral_conj]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp [mFourier_neg]

/-! ### Analytic polynomials -/

/-- The linear span of the characters `z^β` with `β ∈ S`, as functions. -/
private noncomputable def charSpan (S : Set (Fin 2 → ℤ)) : Submodule ℂ (UnitAddTorus (Fin 2) → ℂ) :=
  Submodule.span ℂ ((fun β ↦ ⇑(mFourier β)) '' S)

private theorem mFourier_mem_charSpan {S : Set (Fin 2 → ℤ)} {β : Fin 2 → ℤ} (h : β ∈ S) :
    ⇑(mFourier β) ∈ charSpan S :=
  Submodule.subset_span ⟨β, h, rfl⟩

private theorem continuous_of_mem_charSpan {S : Set (Fin 2 → ℤ)}
    {g : UnitAddTorus (Fin 2) → ℂ} (hg : g ∈ charSpan S) : Continuous g := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨β, -, rfl⟩ := hx
    exact (mFourier β).continuous
  | zero => exact continuous_const
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.const_smul c

private theorem isAnalyticPoly_of_mem_charSpan {g : UnitAddTorus (Fin 2) → ℂ}
    (hg : g ∈ charSpan {β | 0 ≤ β}) : IsAnalyticPoly g := by
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 hg
  refine ⟨l.support, l, fun β hβ ↦ (Finsupp.mem_supported ℂ l).1 hl hβ, ?_⟩
  funext t
  simp [Finsupp.linearCombination_apply, Finsupp.sum]

private theorem mem_charSpan_of_isAnalyticPoly {g : UnitAddTorus (Fin 2) → ℂ}
    (hg : IsAnalyticPoly g) : g ∈ charSpan {β | 0 ≤ β} := by
  obtain ⟨s, c, hs, rfl⟩ := hg
  have h : (fun t ↦ ∑ β ∈ s, c β * mFourier β t) = ∑ β ∈ s, c β • ⇑(mFourier β) := by
    funext t
    simp
  rw [h]
  exact sum_mem fun β hβ ↦ Submodule.smul_mem _ _ (mFourier_mem_charSpan (hs β hβ))

/-! ### The Fejér kernel -/

/-- The square of frequencies `[0, N]²`. -/
private def fejerBox (N : ℕ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc 0 (N : ℤ)

/-- The Fejér kernel `|∑_{β ∈ [0, N]²} z^β|² / (N + 1)²`. -/
private noncomputable def fejerKer (N : ℕ) (s : UnitAddTorus (Fin 2)) : ℝ :=
  ‖∑ β ∈ fejerBox N, mFourier β s‖ ^ 2 / (fejerBox N).card

private theorem card_fejerBox (N : ℕ) : (fejerBox N).card = (N + 1) ^ 2 := by
  simp [fejerBox]

private theorem fejerKer_nonneg (N : ℕ) (s : UnitAddTorus (Fin 2)) : 0 ≤ fejerKer N s := by
  unfold fejerKer
  positivity

private theorem continuous_fejerKer (N : ℕ) : Continuous (fejerKer N) := by
  unfold fejerKer
  fun_prop

private theorem ofReal_fejerKer (N : ℕ) (s : UnitAddTorus (Fin 2)) : (fejerKer N s : ℂ) =
    ((fejerBox N).card : ℂ)⁻¹ *
      ∑ x ∈ fejerBox N ×ˢ fejerBox N, mFourier (x.1 - x.2) s := by
  have h : ∑ x ∈ fejerBox N ×ˢ fejerBox N, mFourier (x.1 - x.2) s =
      (∑ β ∈ fejerBox N, mFourier β s) * conj (∑ β ∈ fejerBox N, mFourier β s) := by
    rw [map_sum, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sub_eq_add_neg, mFourier_add, mFourier_neg]
  rw [h, Complex.mul_conj']
  simp [fejerKer, div_eq_inv_mul]

/-- The Fourier coefficient of the Fejér kernel at `α`. -/
private noncomputable def fejerCoeff (N : ℕ) (α : Fin 2 → ℤ) : ℂ :=
  ∫ s, (fejerKer N s : ℂ) * mFourier (-α) s ∂haarTorus

private theorem fejerCoeff_eq_card (N : ℕ) (α : Fin 2 → ℤ) : fejerCoeff N α =
    ((fejerBox N).card : ℂ)⁻¹ * ((fejerBox N).filter fun k ↦ k + α ∈ fejerBox N).card := by
  have h (s : UnitAddTorus (Fin 2)) : (fejerKer N s : ℂ) * mFourier (-α) s =
      ((fejerBox N).card : ℂ)⁻¹ *
        ∑ x ∈ fejerBox N ×ˢ fejerBox N, mFourier (x.1 - x.2 + -α) s := by
    rw [ofReal_fejerKer, mul_assoc, Finset.sum_mul]
    simp only [← mFourier_add]
  simp only [fejerCoeff, h]
  rw [integral_const_mul, integral_finsetSum _ fun x _ ↦
    fejer_integrable_of_continuous (mFourier _).continuous]
  congr 1
  have h' (j k : Fin 2 → ℤ) : j - k + -α = 0 ↔ j = k + α := by
    rw [← sub_eq_add_neg, sub_sub, sub_eq_zero]
  simp only [integral_mFourier_haarTorus, h']
  rw [Finset.sum_product_right, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only
  rw [Finset.sum_ite_eq']
  split_ifs <;> simp

private theorem card_filter_fejerBox (N : ℕ) (α : Fin 2 → ℤ) (hN : ∀ i, (α i).natAbs ≤ N) :
    ((fejerBox N).filter fun k ↦ k + α ∈ fejerBox N).card =
      ∏ i, (N + 1 - (α i).natAbs) := by
  have h : ((fejerBox N).filter fun k ↦ k + α ∈ fejerBox N) =
      Fintype.piFinset fun i ↦ Finset.Icc (max 0 (-α i)) (min (N : ℤ) (N - α i)) := by
    ext k
    simp only [fejerBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Pi.add_apply,
      ← forall_and]
    exact forall_congr' fun i ↦ by omega
  rw [h, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have := hN i
  rw [Int.card_Icc]
  omega

private theorem tendsto_fejerCoeff (α : Fin 2 → ℤ) :
    Tendsto (fun N ↦ fejerCoeff N α) atTop (𝓝 1) := by
  have h1 (n : ℕ) : Tendsto (fun N : ℕ ↦ 1 - (n : ℂ) * (1 / ((N : ℂ) + 1))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).const_mul (n : ℂ))
  have h := tendsto_finsetProd Finset.univ fun i (_ : i ∈ Finset.univ) ↦ h1 (α i).natAbs
  rw [Finset.prod_const_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (max (α 0).natAbs (α 1).natAbs)] with N hN
  have hN' : ∀ i, (α i).natAbs ≤ N := Fin.forall_fin_two.2 (max_le_iff.1 hN)
  have hne : (N : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero N
  rw [fejerCoeff_eq_card, card_filter_fejerBox N α hN', card_fejerBox, Fin.prod_univ_two,
    Fin.prod_univ_two, Nat.cast_mul, Nat.cast_sub (by linarith [hN' 0]),
    Nat.cast_sub (by linarith [hN' 1])]
  push_cast
  field_simp

private theorem lintegral_eNorm_fejerKer (N : ℕ) :
    ∫⁻ s, ‖(fejerKer N s : ℂ)‖ₑ ∂haarTorus = 1 := by
  have h1 : ∫ s, fejerKer N s ∂haarTorus = 1 := by
    apply Complex.ofReal_injective
    have h := fejerCoeff_eq_card N 0
    simp only [fejerCoeff, neg_zero, mFourier_zero, one_apply, mul_one, add_zero,
      Finset.filter_mem_eq_inter, Finset.inter_self] at h
    rw [← integral_complex_ofReal, h, Complex.ofReal_one, inv_mul_cancel₀]
    rw [card_fejerBox]
    exact_mod_cast pow_ne_zero 2 N.succ_ne_zero
  have h2 (s : UnitAddTorus (Fin 2)) : ‖(fejerKer N s : ℂ)‖ₑ = .ofReal (fejerKer N s) := by
    rw [← ofReal_norm, Complex.norm_of_nonneg (fejerKer_nonneg N s)]
  simp only [h2]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((continuous_fejerKer N).integrable_of_hasCompactSupport (.of_compactSpace _))
    (.of_forall (fejerKer_nonneg N)), h1, ENNReal.ofReal_one]

/-! ### The Fejér means -/

/-- The Fejér mean `σ_N g(t) = ∫ g(t - s) K_N(s) dm₂(s)`. -/
private noncomputable def fejerMean (N : ℕ) (g : UnitAddTorus (Fin 2) → ℂ)
    (t : UnitAddTorus (Fin 2)) : ℂ :=
  ∫ s, (fejerKer N s : ℂ) * g (t - s) ∂haarTorus

private theorem measurePreserving_const_sub (t : UnitAddTorus (Fin 2)) :
    MeasurePreserving (fun s ↦ t - s) haarTorus haarTorus :=
  have : haarTorus.IsNegInvariant := Measure.pi.isNegInvariant _
  Measure.measurePreserving_sub_left haarTorus t

private theorem integrable_fejerKer_mul {g : UnitAddTorus (Fin 2) → ℂ} {h : C(_, ℂ)}
    (hg : Integrable g haarTorus) (t : UnitAddTorus (Fin 2)) :
    Integrable (fun s ↦ h s * g (t - s)) haarTorus :=
  ((measurePreserving_const_sub t).integrable_comp_of_integrable hg).bdd_mul
    h.continuous.aestronglyMeasurable (.of_forall h.norm_coe_le_norm)

private theorem fejerMean_sub {g h : UnitAddTorus (Fin 2) → ℂ} (hg : Integrable g haarTorus)
    (hh : Integrable h haarTorus) (N : ℕ) :
    fejerMean N (g - h) = fejerMean N g - fejerMean N h := by
  funext t
  have hK : Continuous fun s ↦ (fejerKer N s : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_fejerKer N)
  simp only [fejerMean, Pi.sub_apply, mul_sub]
  exact integral_sub (integrable_fejerKer_mul (h := ⟨_, hK⟩) hg t)
    (integrable_fejerKer_mul (h := ⟨_, hK⟩) hh t)

private theorem integral_mFourier_mul_comp_sub (g : UnitAddTorus (Fin 2) → ℂ)
    (β : Fin 2 → ℤ) (t : UnitAddTorus (Fin 2)) :
    ∫ s, mFourier β s * g (t - s) ∂haarTorus = mFourierCoeff g β * mFourier β t := by
  have : haarTorus.IsNegInvariant := Measure.pi.isNegInvariant _
  rw [← integral_sub_left_eq_self (fun s ↦ mFourier β s * g (t - s)) haarTorus t]
  change _ = (∫ u, mFourier (-β) u • g u ∂haarTorus) * _
  rw [← integral_mul_const]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  simp only [sub_sub_cancel, mFourier_apply_sub, smul_eq_mul]
  ring

/-- The Fejér means of a function of `H^p` are analytic polynomials. -/
private theorem isAnalyticPoly_fejerMean (hp : 1 ≤ p) (hf : MemHardy p f) (N : ℕ) :
    IsAnalyticPoly (fejerMean N f) := by
  have hint : Integrable f haarTorus := hf.memLp.integrable hp
  have h : fejerMean N f = ((fejerBox N).card : ℂ)⁻¹ • ∑ x ∈ fejerBox N ×ˢ fejerBox N,
      mFourierCoeff f (x.1 - x.2) • ⇑(mFourier (x.1 - x.2)) := by
    funext t
    simp only [fejerMean, ofReal_fejerKer, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      mul_assoc, Finset.sum_mul]
    rw [integral_const_mul, integral_finsetSum _ fun x _ ↦ integrable_fejerKer_mul hint t]
    simp only [integral_mFourier_mul_comp_sub]
  apply isAnalyticPoly_of_mem_charSpan
  rw [h]
  refine Submodule.smul_mem _ _ (sum_mem fun x _ ↦ ?_)
  by_cases h0 : 0 ≤ x.1 - x.2
  · exact Submodule.smul_mem _ _ (mFourier_mem_charSpan h0)
  · rw [hf.coeff_eq_zero _ h0, zero_smul]
    exact zero_mem _

/-- The Fejér means are contractions of `L^p`. -/
private theorem eLpNorm_fejerMean_le (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {g : UnitAddTorus (Fin 2) → ℂ} (hg : AEStronglyMeasurable g haarTorus) (N : ℕ) :
    eLpNorm (fejerMean N g) p haarTorus ≤ eLpNorm g p haarTorus := by
  have hK : Continuous fun s ↦ (fejerKer N s : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_fejerKer N)
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun t s ↦ (fejerKer N s : ℂ) * g (t - s)) (haarTorus.prod haarTorus) :=
    (hK.comp continuous_snd).aestronglyMeasurable.mul
      (hg.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant haarTorus haarTorus))
  have htr (s : UnitAddTorus (Fin 2)) :
      eLpNorm (fun t ↦ (fejerKer N s : ℂ) * g (t - s)) p haarTorus =
        ‖(fejerKer N s : ℂ)‖ₑ * eLpNorm g p haarTorus := by
    rw [← eLpNorm_comp_measurePreserving hg (measurePreserving_sub_right haarTorus s)]
    exact eLpNorm_const_smul (fejerKer N s : ℂ) (g ∘ fun t ↦ t - s) p haarTorus
  refine (TauCeti.eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top hmeas hp hp').trans_eq ?_
  simp only [htr]
  rw [lintegral_mul_const _ hK.measurable.eNorm, lintegral_eNorm_fejerKer, one_mul]

/-- The Fejér means of a trigonometric polynomial converge to it in `L^p`. -/
private theorem tendsto_eLpNorm_fejerMean_sub {T : UnitAddTorus (Fin 2) → ℂ}
    (hT : T ∈ charSpan univ) :
    Tendsto (fun N ↦ eLpNorm (fejerMean N T - T) p haarTorus) atTop (𝓝 0) := by
  obtain ⟨l, -, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 hT
  set T := Finsupp.linearCombination ℂ (fun β ↦ ⇑(mFourier (d := Fin 2) β)) l with hTdef
  have hT' (t : UnitAddTorus (Fin 2)) : T t = ∑ α ∈ l.support, l α * mFourier α t := by
    simp [hTdef, Finsupp.linearCombination_apply, Finsupp.sum]
  have hcont : Continuous T := continuous_of_mem_charSpan hT
  have hmean (N : ℕ) (t : UnitAddTorus (Fin 2)) :
      fejerMean N T t = ∑ α ∈ l.support, l α * (fejerCoeff N α * mFourier α t) := by
    have hK : Continuous fun s ↦ (fejerKer N s : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_fejerKer N)
    have h (s : UnitAddTorus (Fin 2)) : (fejerKer N s : ℂ) * T (t - s) =
        ∑ α ∈ l.support, (l α * mFourier α t) * ((fejerKer N s : ℂ) * mFourier (-α) s) := by
      rw [hT', Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [mFourier_apply_sub]
      ring
    simp only [fejerMean, h]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [integral_const_mul, fejerCoeff]
      ring
    · exact fun α _ ↦ fejer_integrable_of_continuous (by fun_prop)
  set b : ℕ → ℝ := fun N ↦ ∑ α ∈ l.support, ‖l α‖ * ‖fejerCoeff N α - 1‖
  have hb0 : Tendsto b atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ α ∈ l.support, ‖l α‖ * ‖(1 : ℂ) - 1‖ by simp]
    exact tendsto_finsetSum _ fun α _ ↦
      (((tendsto_fejerCoeff α).sub_const 1).norm).const_mul _
  have hle (N : ℕ) : eLpNorm (fejerMean N T - T) p haarTorus ≤ .ofReal (b N) := by
    have hm : Continuous (fejerMean N T) := by
      rw [funext (hmean N)]
      fun_prop
    refine (eLpNorm_le_of_ae_bound (C := b N) (hm.sub hcont).aestronglyMeasurable
      (.of_forall fun t ↦ ?_)).trans_eq (by simp)
    rw [Pi.sub_apply, hmean, hT', ← Finset.sum_sub_distrib]
    refine norm_sum_le_of_le _ fun α _ ↦ le_of_eq ?_
    have h1 : ‖mFourier α t‖ = 1 := by simp [mFourier]
    rw [← mul_sub, ← sub_one_mul, norm_mul, norm_mul, h1, mul_one]
  have := ENNReal.tendsto_ofReal hb0
  rw [ENNReal.ofReal_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this
    (fun _ ↦ zero_le) hle

/-- The trigonometric polynomials are dense in `L^p(𝕋²)`, `1 ≤ p < ∞`. -/
private theorem exists_mem_charSpan_eLpNorm_sub_lt (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hf : MemLp f p haarTorus) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ T ∈ charSpan univ, eLpNorm (f - T) p haarTorus < ε := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hspan : ∀ g ∈ Submodule.span ℂ (range (mFourierLp (d := Fin 2) p)),
      ∃ T ∈ charSpan univ, ⇑g =ᵐ[haarTorus] T := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨β, rfl⟩ := hx
      exact ⟨_, mFourier_mem_charSpan (mem_univ β), coeFn_mFourierLp p β⟩
    | zero => exact ⟨0, zero_mem _, Lp.coeFn_zero _ _ _⟩
    | add x y _ _ hx hy =>
      obtain ⟨T, hT, h⟩ := hx
      obtain ⟨U, hU, h'⟩ := hy
      exact ⟨T + U, add_mem hT hU, (Lp.coeFn_add x y).trans (h.add h')⟩
    | smul c x _ hx =>
      obtain ⟨T, hT, h⟩ := hx
      exact ⟨c • T, Submodule.smul_mem _ c hT, (Lp.coeFn_smul c x).trans (h.const_smul c)⟩
  have hmem : hf.toLp f ∈
      (Submodule.span ℂ (range (mFourierLp (d := Fin 2) p))).topologicalClosure := by
    rw [span_mFourierLp_closure_eq_top hp']
    trivial
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, EMetric.mem_closure_iff] at hmem
  obtain ⟨g, hg, hfg⟩ := hmem ε hε
  obtain ⟨T, hT, hgT⟩ := hspan g hg
  refine ⟨T, hT, ?_⟩
  rw [Lp.edist_def] at hfg
  rwa [eLpNorm_congr_ae (hf.coeFn_toLp.symm.sub hgT.symm)]

/-- The analytic polynomials are dense in `H^p(𝕋²)` for `1 ≤ p < ∞`. -/
theorem MemHardy.exists_isAnalyticPoly_eLpNorm_sub_lt (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hf : MemHardy p f) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ h, IsAnalyticPoly h ∧ eLpNorm (f - h) p haarTorus < ε := by
  have hε3 : (0 : ℝ≥0∞) < ε / 3 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
  obtain ⟨T, hT, hfT⟩ := exists_mem_charSpan_eLpNorm_sub_lt hp hp' hf.memLp hε3
  have hTc : Continuous T := continuous_of_mem_charSpan hT
  obtain ⟨N, hN⟩ := ((tendsto_eLpNorm_fejerMean_sub (p := p) hT).eventually_lt_const hε3).exists
  refine ⟨fejerMean N f, isAnalyticPoly_fejerMean hp hf N, ?_⟩
  have hfint : Integrable f haarTorus := hf.memLp.integrable hp
  have hTint : Integrable T haarTorus := fejer_integrable_of_continuous hTc
  have hdec : f - fejerMean N f =
      (f - T) - fejerMean N (f - T) - (fejerMean N T - T) := by
    rw [fejerMean_sub hfint hTint]
    abel
  have h1 : eLpNorm (fejerMean N (f - T)) p haarTorus ≤ eLpNorm (f - T) p haarTorus :=
    eLpNorm_fejerMean_le hp hp'
      (hf.memLp.aestronglyMeasurable.sub hTc.aestronglyMeasurable) N
  calc eLpNorm (f - fejerMean N f) p haarTorus
      ≤ eLpNorm (f - T) p haarTorus + eLpNorm (fejerMean N (f - T)) p haarTorus +
          eLpNorm (fejerMean N T - T) p haarTorus := by
        rw [hdec]
        exact (eLpNorm_sub_le hp).trans (add_le_add (eLpNorm_sub_le hp) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 :=
        ENNReal.add_lt_add (ENNReal.add_lt_add hfT (h1.trans_lt hfT)) hN
    _ = ε := ENNReal.add_thirds ε

private theorem eNorm_pairing_le_mul (p q : ℝ≥0∞) [p.HolderConjugate q]
    {u v : UnitAddTorus (Fin 2) → ℂ} (hu : AEStronglyMeasurable u haarTorus)
    (hv : AEStronglyMeasurable v haarTorus) :
    ‖pairing u v‖ₑ ≤ eLpNorm u p haarTorus * eLpNorm v q haarTorus := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have h := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := 1) hu hv.star
  rw [eLpNorm_one_eq_lintegral_eNorm (hu.smul hv.star), eLpNorm_star] at h
  exact h

private theorem integrable_mul_conj (p q : ℝ≥0∞) [p.HolderConjugate q]
    {u v : UnitAddTorus (Fin 2) → ℂ} (hu : MemLp u p haarTorus) (hv : MemLp v q haarTorus) :
    Integrable (fun t ↦ u t * conj (v t)) haarTorus :=
  hu.integrable_mul hv.star

private theorem pairing_sub_left (p q : ℝ≥0∞) [p.HolderConjugate q]
    {u v w : UnitAddTorus (Fin 2) → ℂ} (hu : MemLp u p haarTorus) (hv : MemLp v p haarTorus)
    (hw : MemLp w q haarTorus) : pairing (u - v) w = pairing u w - pairing v w := by
  simp only [pairing, Pi.sub_apply, sub_mul]
  exact integral_sub (integrable_mul_conj p q hu hw) (integrable_mul_conj p q hv hw)

/-- `⟨h, ψ⟩ = ⟨h, Pψ⟩` for an analytic polynomial `h`. -/
private theorem pairing_eq_of_mem_charSpan {h : UnitAddTorus (Fin 2) → ℂ}
    (hh : h ∈ charSpan {β | 0 ≤ β}) (hP : IsRieszProj ψ φ) : pairing h ψ = pairing h φ := by
  have hint {u v : UnitAddTorus (Fin 2) → ℂ} (hu : Continuous u) (hv : Integrable v haarTorus) :
      Integrable (fun t ↦ u t * conj (v t)) haarTorus := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
    exact (Complex.conjCLE.toContinuousLinearMap.integrable_comp hv).bdd_mul
      hu.aestronglyMeasurable (.of_forall fun t ↦ hC t (mem_univ t))
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨β, hβ, rfl⟩ := hx
    rw [pairing_mFourier, pairing_mFourier, hP.coeff_eq, ite_eq_left (show 0 ≤ β from hβ)]
  | zero => simp [pairing]
  | add x y hx hy ihx ihy =>
    have hxc := continuous_of_mem_charSpan hx
    have hyc := continuous_of_mem_charSpan hy
    simp only [pairing, Pi.add_apply, add_mul] at ihx ihy ⊢
    rw [integral_add (hint hxc hP.integrable_left) (hint hyc hP.integrable_left),
      integral_add (hint hxc hP.integrable_right) (hint hyc hP.integrable_right), ihx, ihy]
  | smul c x _ ih =>
    simp only [pairing, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul] at ih ⊢
    rw [ih]

/-- `⟨f, ψ⟩ = ⟨f, Pψ⟩` for `f ∈ H^p(𝕋²)` and `ψ ∈ L^q(𝕋²)` with `Pψ ∈ L^q(𝕋²)`, `1 ≤ p < ∞`. -/
theorem MemHardy.pairing_eq_of_isRieszProj [p.HolderConjugate q] (hp' : p ≠ ∞)
    (hf : MemHardy p f) (hψ : MemLp ψ q haarTorus) (hφ : MemLp φ q haarTorus)
    (h : IsRieszProj ψ φ) : pairing f ψ = pairing f φ := by
  have hp : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  set C := eLpNorm ψ q haarTorus + eLpNorm φ q haarTorus
  have hC : C ≠ ∞ := ENNReal.add_ne_top.2 ⟨hψ.eLpNorm_ne_top, hφ.eLpNorm_ne_top⟩
  have key (n : ℕ) : ‖pairing f ψ - pairing f φ‖ₑ ≤ (n : ℝ≥0∞)⁻¹ * C := by
    obtain ⟨g, hg, hfg⟩ := hf.exists_isAnalyticPoly_eLpNorm_sub_lt hp hp'
      (ε := (n : ℝ≥0∞)⁻¹) (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
    have hg' := mem_charSpan_of_isAnalyticPoly hg
    have hgL : MemLp g p haarTorus :=
      (continuous_of_mem_charSpan hg').memLp_of_hasCompactSupport (.of_compactSpace _)
    have hm := (hf.memLp.sub hgL).aestronglyMeasurable
    have heq : pairing f ψ - pairing f φ = pairing (f - g) ψ - pairing (f - g) φ := by
      rw [pairing_sub_left p q hf.memLp hgL hψ, pairing_sub_left p q hf.memLp hgL hφ,
        pairing_eq_of_mem_charSpan hg' h]
      ring
    rw [heq]
    refine eNorm_sub_le.trans ((add_le_add
      (eNorm_pairing_le_mul p q hm hψ.aestronglyMeasurable)
      (eNorm_pairing_le_mul p q hm hφ.aestronglyMeasurable)).trans ?_)
    rw [← mul_add]
    exact mul_le_mul_left hfg.le C
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * C) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hC)
  have h0 := ge_of_tendsto' hlim key
  rwa [nonpos_iff_eq_zero, eNorm_eq_zero, sub_eq_zero] at h0

/-- On `L²(𝕋²)` the Riesz projection is the orthogonal projection onto `H²(𝕋²)`: `g` is in
`H²(𝕋²)`, and `f - g` is orthogonal to `H²(𝕋²)`. -/
theorem isRieszProj_iff_orthogonal (hf : MemLp f 2 haarTorus) (hφ : MemLp φ 2 haarTorus) :
    IsRieszProj f φ ↔ MemHardy 2 φ ∧ ∀ h, MemHardy 2 h → pairing h (f - φ) = 0 := by
  have hsub {h : UnitAddTorus (Fin 2) → ℂ} (hh : MemLp h 2 haarTorus) :
      pairing h (f - φ) = pairing h f - pairing h φ := by
    simp only [pairing, Pi.sub_apply, map_sub, mul_sub]
    exact integral_sub (integrable_mul_conj 2 2 hh hf) (integrable_mul_conj 2 2 hh hφ)
  constructor
  · intro hP
    refine ⟨⟨hφ, fun α hα ↦ by rw [hP.coeff_eq, ite_eq_right hα]⟩, fun h hh ↦ ?_⟩
    rw [hsub hh.memLp,
      hh.pairing_eq_of_isRieszProj (q := 2) ENNReal.ofNat_ne_top hf hφ hP, sub_self]
  · rintro ⟨hH, horth⟩
    refine ⟨hf.integrable one_le_two, hφ.integrable one_le_two, fun α ↦ ?_⟩
    split_ifs with hα
    · have hmono : MemHardy 2 (mFourier α) := by
        refine ⟨(mFourier α).continuous.memLp_of_hasCompactSupport (.of_compactSpace _),
          fun β hβ ↦ ?_⟩
        rw [TauCeti.UnitAddTorus.mFourierCoeff_mFourier, Pi.single_eq_of_ne]
        rintro rfl
        exact hβ hα
      have h := horth _ hmono
      rw [hsub hmono.memLp, pairing_mFourier, pairing_mFourier, sub_eq_zero] at h
      exact (star_injective h).symm
    · exact hH.coeff_eq_zero α hα

end SchwarzConverse
