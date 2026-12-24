/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SchwarzConverse.Duality
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.Fourier.Torus.Uniqueness
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Reduction to linear functions (Section 2)

The operator `P₁` of (7), and the norm and the extremal functions of `c₁ z₁ + c₂ z₂`.
-/

open MeasureTheory Set Filter Topology AddCircle UnitAddTorus
open scoped ENNReal NNReal Real ComplexConjugate

public section

namespace SchwarzConverse

variable {p : ℝ≥0∞} {f g : UnitAddTorus (Fin 2) → ℂ} {c₁ c₂ : ℂ}

private lemma coeff_def (f : UnitAddTorus (Fin 2) → ℂ) (α : Fin 2 → ℤ) :
    mFourierCoeff f α = ∫ t, mFourier (-α) t * f t ∂haarTorus := rfl

/-- The map `(t, s) ↦ t + (s, s)` preserves the Haar measure. -/
private lemma measurePreserving_add_diag : MeasurePreserving
    (fun z : UnitAddTorus (Fin 2) × UnitAddCircle ↦ fun i ↦ z.1 i + z.2)
    (haarTorus.prod haarAddCircle) haarTorus := by
  have h := (MeasurePreserving.id (haarAddCircle (T := 1))).skew_product (μc := haarTorus)
    (μd := haarTorus) (g := fun (s : UnitAddCircle) (t : UnitAddTorus (Fin 2)) ↦ fun i ↦ t i + s)
    (by fun_prop)
    (.of_forall fun s ↦
      (measurePreserving_add_right haarTorus (fun _ : Fin 2 ↦ s)).map_eq)
  exact (measurePreserving_snd.comp h).comp Measure.measurePreserving_swap

private lemma aestronglyMeasurable_homProjIntegrand (hf : AEStronglyMeasurable f haarTorus) :
    AEStronglyMeasurable (fun z : UnitAddTorus (Fin 2) × UnitAddCircle ↦
      f (fun i ↦ z.1 i + z.2) * conj (toCircle z.2 : ℂ)) (haarTorus.prod haarAddCircle) := by
  refine (hf.comp_measurePreserving measurePreserving_add_diag).mul ?_
  exact Continuous.aestronglyMeasurable (by fun_prop)

private lemma aestronglyMeasurable_homProj (hf : AEStronglyMeasurable f haarTorus) :
    AEStronglyMeasurable (homProj f) haarTorus :=
  (aestronglyMeasurable_homProjIntegrand hf).integral_prod_right'

/-- The operator `P₁` is a contraction of `L^p(𝕋²)` for `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_homProj_le (hp : 1 ≤ p) (f : UnitAddTorus (Fin 2) → ℂ) :
    eLpNorm (homProj f) p haarTorus ≤ eLpNorm f p haarTorus := by
  by_cases hf : AEStronglyMeasurable f haarTorus
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]
    exact le_top
  have hn : ∀ (t : UnitAddTorus (Fin 2)) (s : UnitAddCircle),
      ‖f (fun i ↦ t i + s) * conj (toCircle s : ℂ)‖ = ‖f (fun i ↦ t i + s)‖ := fun t s ↦ by
    rw [norm_mul, RCLike.norm_conj, Circle.norm_coe, mul_one]
  rcases eq_or_ne p ∞ with rfl | htop
  · have h : ∀ᵐ t ∂haarTorus, ‖f t‖ₑ ≤ eLpNorm f ∞ haarTorus := by
      rw [eLpNorm_exponent_top hf]
      exact ae_le_eLpNormEssSup
    have h' := Measure.ae_ae_of_ae_prod
      (measurePreserving_add_diag.quasiMeasurePreserving.ae h)
    rw [eLpNorm_exponent_top (aestronglyMeasurable_homProj hf)]
    refine essSup_le_of_ae_le _ (h'.mono fun t ht ↦ ?_)
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    refine (lintegral_mono_ae (ht.mono fun s hs ↦ ?_)).trans_eq
      (by rw [lintegral_const, measure_univ, mul_one])
    rw [← ofReal_norm, hn, ofReal_norm]
    exact hs
  · refine (TauCeti.eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top
      (aestronglyMeasurable_homProjIntegrand hf) hp htop).trans_eq ?_
    have h : ∀ s : UnitAddCircle, eLpNorm (fun t : UnitAddTorus (Fin 2) ↦
        f (fun i ↦ t i + s) * conj (toCircle s : ℂ)) p haarTorus = eLpNorm f p haarTorus := by
      intro s
      have hmp := measurePreserving_add_right haarTorus (fun _ : Fin 2 ↦ s)
      have hm := hf.comp_measurePreserving hmp
      rw [← eLpNorm_comp_measurePreserving hf hmp]
      exact eLpNorm_congr_norm_ae (hm.mul_const _) hm (.of_forall fun t ↦ hn t s)
    simp only [h, lintegral_const, measure_univ, mul_one]

/-- `P₁` maps `L^p(𝕋²)` into itself. -/
theorem memLp_homProj (hp : 1 ≤ p) (hf : MemLp f p haarTorus) : MemLp (homProj f) p haarTorus := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rw [memLp_iff_eLpNorm_of_ne_zero hp0] at hf ⊢
  exact (eLpNorm_homProj_le hp f).trans_lt hf

private lemma mFourier_neg_eq_mul (α : Fin 2 → ℤ) (t : UnitAddTorus (Fin 2)) (s : UnitAddCircle) :
    mFourier (-α) t = mFourier (-α) (fun i ↦ t i + s) * AddCircle.fourier (α 0 + α 1) s := by
  change ∏ i, AddCircle.fourier ((-α) i) (t i) =
    (∏ i, AddCircle.fourier ((-α) i) (t i + s)) * AddCircle.fourier (α 0 + α 1) s
  have h : ∀ (n : ℤ) (x : UnitAddCircle),
      AddCircle.fourier n (x + s) = AddCircle.fourier n x * AddCircle.fourier n s := fun n x ↦ by
    simp only [AddCircle.fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
  have h1 : ∀ n : ℤ, AddCircle.fourier (-n) s * AddCircle.fourier n s = 1 := fun n ↦ by
    rw [← AddCircle.fourier_add, neg_add_cancel, AddCircle.fourier_zero]
  simp only [Fin.prod_univ_two, Pi.neg_apply, h, AddCircle.fourier_add]
  linear_combination (-(AddCircle.fourier (-α 0) (t 0) * AddCircle.fourier (-α 1) (t 1))) *
    (AddCircle.fourier (-α 1) s * AddCircle.fourier (α 1) s * h1 (α 0) + h1 (α 1))

/-- `P₁` keeps the Fourier coefficients on the line `α₁ + α₂ = 1` and deletes the others. -/
theorem mFourierCoeff_homProj (hf : Integrable f haarTorus) (α : Fin 2 → ℤ) :
    mFourierCoeff (homProj f) α = if α 0 + α 1 = 1 then mFourierCoeff f α else 0 := by
  have hint : Integrable (Function.uncurry fun (t : UnitAddTorus (Fin 2)) (s : UnitAddCircle) ↦
      mFourier (-α) t * (f (fun i ↦ t i + s) * conj (toCircle s : ℂ)))
      (haarTorus.prod haarAddCircle) := by
    have h1 : Integrable (fun z : UnitAddTorus (Fin 2) × UnitAddCircle ↦ f (fun i ↦ z.1 i + z.2))
        (haarTorus.prod haarAddCircle) :=
      measurePreserving_add_diag.integrable_comp_of_integrable hf
    refine (h1.mul_bdd (c := 1) (g := fun z ↦ conj (toCircle z.2 : ℂ))
      (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun z ↦ by simp)).bdd_mul (c := 1)
      (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun z ↦ ?_)
    exact (mFourier (-α)).norm_coe_le_norm z.1 |>.trans mFourier_norm.le
  have hin : ∀ s : UnitAddCircle,
      ∫ t, mFourier (-α) t * (f (fun i ↦ t i + s) * conj (toCircle s : ℂ)) ∂haarTorus =
        mFourierCoeff f α * AddCircle.fourier (α 0 + α 1 - 1) s := fun s ↦ by
    have hc : conj (toCircle s : ℂ) = AddCircle.fourier (-1) s := by
      rw [AddCircle.fourier_neg, AddCircle.fourier_one]
    have h : ∀ t : UnitAddTorus (Fin 2),
        mFourier (-α) t * (f (fun i ↦ t i + s) * conj (toCircle s : ℂ)) =
          (mFourier (-α) (fun i ↦ t i + s) * f (fun i ↦ t i + s)) *
            AddCircle.fourier (α 0 + α 1 - 1) s := fun t ↦ by
      rw [mFourier_neg_eq_mul α t s, hc, sub_eq_add_neg, AddCircle.fourier_add (m := α 0 + α 1)]
      ring
    simp only [h]
    rw [integral_mul_const, coeff_def]
    congr 1
    exact integral_add_right_eq_self (μ := haarTorus) (fun u ↦ mFourier (-α) u * f u)
      (fun _ : Fin 2 ↦ s)
  have h1 : ∀ n : ℤ, ∫ x, AddCircle.fourier n x ∂haarAddCircle =
      if n = 0 then 1 else 0 := fun n ↦ by
    split_ifs with hn
    · simp [hn]
    · exact integral_eq_zero_of_add_right_eq_neg (AddCircle.fourier_add_half_inv_index hn one_pos)
  rw [coeff_def]
  simp only [homProj, ← integral_const_mul]
  rw [integral_integral_swap hint]
  simp only [hin]
  rw [integral_const_mul, h1]
  simp only [sub_eq_zero, mul_ite, mul_one, mul_zero]

/-- A multi-index of the quadrant on the line `α₁ + α₂ = 1` is one of the two unit vectors. -/
private lemma eq_single_of_add_eq_one {α : Fin 2 → ℤ} (hα : 0 ≤ α) (h : α 0 + α 1 = 1) :
    α = Pi.single 0 1 ∨ α = Pi.single 1 1 := by
  have h0 : 0 ≤ α 0 := hα 0
  have h1 : 0 ≤ α 1 := hα 1
  rcases (by omega : α 0 = 1 ∧ α 1 = 0 ∨ α 0 = 0 ∧ α 1 = 1) with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl (funext fun i ↦ by fin_cases i <;> simpa)
  · exact Or.inr (funext fun i ↦ by fin_cases i <;> simpa)

/-- On `H^p(𝕋²)` the values of `P₁` are linear functions. -/
theorem MemHardy.homProj_ae_eq (hp : 1 ≤ p) (hf : MemHardy p f) : homProj f =ᵐ[haarTorus]
    linForm (mFourierCoeff f (Pi.single 0 1)) (mFourierCoeff f (Pi.single 1 1)) := by
  have hfi := hf.memLp.integrable hp
  have h1 : Integrable (homProj f) haarTorus :=
    (memLp_homProj le_rfl (memLp_one_iff_integrable.2 hfi)).integrable le_rfl
  have h2 : Integrable (linForm (mFourierCoeff f (Pi.single 0 1))
      (mFourierCoeff f (Pi.single 1 1))) haarTorus :=
    (memHardy_linForm 1 _ _).memLp.integrable le_rfl
  have hv : (volume : Measure (UnitAddTorus (Fin 2))) = haarTorus :=
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle
  rw [← hv] at h1 h2 ⊢
  refine Integrable.ae_eq_of_forall_mFourierCoeff_eq h1 h2 fun α ↦ ?_
  rw [mFourierCoeff_homProj hfi, mFourierCoeff_linForm]
  by_cases ha : α = Pi.single 0 1
  · simp [ha]
  by_cases hb : α = Pi.single 1 1
  · subst hb
    simp [ha]
  rw [ite_eq_right ha, ite_eq_right hb]
  split_ifs with h
  · exact hf.coeff_eq_zero α fun hα ↦ (eq_single_of_add_eq_one hα h).elim ha hb
  · rfl

/-- `⟨f, c₁ z₁ + c₂ z₂⟩` only depends on two Fourier coefficients of `f`. -/
private lemma pairing_linForm_right (hf : Integrable f haarTorus) (c₁ c₂ : ℂ) :
    pairing f (linForm c₁ c₂) = mFourierCoeff f (Pi.single 0 1) * conj c₁ +
      mFourierCoeff f (Pi.single 1 1) * conj c₂ := by
  have h : ∀ t, f t * conj (linForm c₁ c₂ t) =
      mFourier (-Pi.single 0 1) t * f t * conj c₁ +
        mFourier (-Pi.single 1 1) t * f t * conj c₂ := fun t ↦ by
    simp only [linForm, mFourier_neg, mFourier_single, AddCircle.fourier_one, map_add, map_mul]
    ring
  have hi : ∀ α : Fin 2 → ℤ, Integrable (fun t ↦ mFourier α t * f t) haarTorus := fun α ↦
    hf.bdd_mul (c := 1) (mFourier α).continuous.aestronglyMeasurable
      (.of_forall fun t ↦ (mFourier α).norm_coe_le_norm t |>.trans mFourier_norm.le)
  simp only [pairing, h]
  rw [integral_add ((hi _).mul_const _) ((hi _).mul_const _), integral_mul_const,
    integral_mul_const, ← coeff_def, ← coeff_def]

/-- The norm of `φ = c₁ z₁ + c₂ z₂` in `(H^p)*` is its norm in the dual of the space `H₁^p` of the
linear functions, `1 ≤ p ≤ ∞`. -/
theorem dualNorm_linForm (hp : 1 ≤ p) (c₁ c₂ : ℂ) : dualNorm p (linForm c₁ c₂) =
    ⨆ (a : ℂ) (b : ℂ), ‖a * conj c₁ + b * conj c₂‖ₑ / eLpNorm (linForm a b) p haarTorus := by
  refine le_antisymm (iSup₂_le fun f hf ↦ ?_) (iSup₂_le fun a b ↦ ?_)
  · refine le_iSup₂_of_le (mFourierCoeff f (Pi.single 0 1)) (mFourierCoeff f (Pi.single 1 1)) ?_
    rw [pairing_linForm_right (hf.memLp.integrable hp)]
    refine ENNReal.div_le_div_left ?_ _
    rw [← eLpNorm_congr_ae (hf.homProj_ae_eq hp)]
    exact eLpNorm_homProj_le hp f
  · rw [← pairing_linForm]
    exact le_iSup₂ (f := fun (f : UnitAddTorus (Fin 2) → ℂ) (_ : MemHardy p f) ↦
      ‖pairing f (linForm c₁ c₂)‖ₑ / eLpNorm f p haarTorus) _ (memHardy_linForm p a b)

/-- The norm of a linear function is homogeneous. -/
private lemma eLpNorm_linForm_mul (p : ℝ≥0∞) (k a b : ℂ) :
    eLpNorm (linForm (k * a) (k * b)) p haarTorus = ‖k‖ₑ * eLpNorm (linForm a b) p haarTorus := by
  have h : linForm (k * a) (k * b) = k • linForm a b := by
    funext t
    simp only [linForm, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, eLpNorm_const_smul]

/-- The quotient `|a conj(c₁) + b conj(c₂)| / ‖a z₁ + b z₂‖_p` attains its maximum. -/
private lemma exists_forall_quotient_le (hp : 1 ≤ p) (c₁ c₂ : ℂ) :
    ∃ a b : ℂ, (a, b) ≠ (0, 0) ∧ ∀ a' b' : ℂ,
      ‖a' * conj c₁ + b' * conj c₂‖ₑ / eLpNorm (linForm a' b') p haarTorus ≤
        ‖a * conj c₁ + b * conj c₂‖ₑ / eLpNorm (linForm a b) p haarTorus := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set N : ℂ × ℂ → ℝ := fun c ↦ (eLpNorm (linForm c.1 c.2) p haarTorus).toReal with hN
  set R : ℂ × ℂ → ℝ := fun c ↦ ‖c.1 * conj c₁ + c.2 * conj c₂‖ / N c with hR
  have hNpos : ∀ c : ℂ × ℂ, c ≠ (0, 0) → 0 < N c := fun c hc ↦
    ENNReal.toReal_pos (eLpNorm_linForm_ne_zero hp0 hc)
      (memHardy_linForm p _ _).memLp.eLpNorm_ne_top
  have hquot : ∀ c : ℂ × ℂ, c ≠ (0, 0) → ‖c.1 * conj c₁ + c.2 * conj c₂‖ₑ /
      eLpNorm (linForm c.1 c.2) p haarTorus = .ofReal (R c) := fun c hc ↦ by
    rw [hR, ENNReal.ofReal_div_of_pos (hNpos c hc), ofReal_norm, hN,
      ENNReal.ofReal_toReal (memHardy_linForm p _ _).memLp.eLpNorm_ne_top]
  have hsphere : ∀ c ∈ Metric.sphere (0 : ℂ × ℂ) 1, c ≠ (0, 0) := fun c hc h ↦ by
    rw [h, Prod.mk_zero_zero] at hc
    simp at hc
  have hcont : ContinuousOn R (Metric.sphere 0 1) :=
    (Continuous.continuousOn (by fun_prop)).div (continuous_eLpNorm_linForm hp).continuousOn
      fun c hc ↦ (hNpos c (hsphere c hc)).ne'
  obtain ⟨m, hm, hmax⟩ := (isCompact_sphere (0 : ℂ × ℂ) 1).exists_isMaxOn
    ⟨(1, 0), by simp [Prod.norm_def]⟩ hcont
  refine ⟨m.1, m.2, hsphere m hm, fun a' b' ↦ ?_⟩
  by_cases h0 : (a', b') = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
    simp
  set r : ℝ := ‖(a', b')‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 h0
  have hv : (r : ℂ)⁻¹ • (a', b') ∈ Metric.sphere (0 : ℂ × ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_of_nonneg hr0.le, ← hr,
      inv_mul_cancel₀ hr0.ne']
  have hRv : R ((r : ℂ)⁻¹ • (a', b')) = R (a', b') := by
    have hk : ‖(r : ℂ)⁻¹‖ ≠ 0 := by simpa using hr0.ne'
    have hn : N ((r : ℂ)⁻¹ • (a', b')) = ‖(r : ℂ)⁻¹‖ * N (a', b') := by
      simp only [hN, Prod.smul_mk, smul_eq_mul]
      rw [eLpNorm_linForm_mul, ENNReal.toReal_mul, toReal_eNorm]
    have he : (r : ℂ)⁻¹ * a' * conj c₁ + (r : ℂ)⁻¹ * b' * conj c₂ =
        (r : ℂ)⁻¹ * (a' * conj c₁ + b' * conj c₂) := by ring
    simp only [hR, hn]
    simp only [Prod.smul_mk, smul_eq_mul]
    rw [he, norm_mul, mul_div_mul_left _ _ hk]
  rw [hquot (a', b') h0, hquot m (hsphere m hm), ← hRv]
  exact ENNReal.ofReal_le_ofReal (hmax hv)

/-- For `φ = c₁ z₁ + c₂ z₂` there is a linear extremal function, also for `p = 1` and `p = ∞`. -/
theorem exists_isExtremal_linForm (hp : 1 ≤ p) (c₁ c₂ : ℂ) :
    ∃ a b : ℂ, (a, b) ≠ (0, 0) ∧ IsExtremal p (linForm c₁ c₂) (linForm a b) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  obtain ⟨a, b, h0, hmax⟩ := exists_forall_quotient_le hp c₁ c₂
  set z := a * conj c₁ + b * conj c₂ with hz
  obtain ⟨u, hu, huz⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ u * z = ‖z‖ := by
    rcases eq_or_ne z 0 with h | h
    · exact ⟨1, norm_one, by simp [h]⟩
    have h' : (‖z‖ : ℂ) ≠ 0 := by simpa using h
    refine ⟨conj z / ‖z‖, ?_, ?_⟩
    · rw [norm_div, RCLike.norm_conj, Complex.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.2 h)]
    · rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_assoc, div_self h', mul_one]
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  have h0' : (u * a, u * b) ≠ (0, 0) := fun h ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [(mul_eq_zero.1 h1).resolve_left hu0, (mul_eq_zero.1 h2).resolve_left hu0] at h0
    exact h0 rfl
  have hpair : pairing (linForm (u * a) (u * b)) (linForm c₁ c₂) = ‖z‖ := by
    rw [pairing_linForm, ← huz, hz]
    ring
  have hue : ‖u‖ₑ = 1 := by rw [← ofReal_norm, hu, ENNReal.ofReal_one]
  have hq : ‖pairing (linForm (u * a) (u * b)) (linForm c₁ c₂)‖ₑ /
      eLpNorm (linForm (u * a) (u * b)) p haarTorus =
        ‖z‖ₑ / eLpNorm (linForm a b) p haarTorus := by
    rw [hpair, eLpNorm_linForm_mul, hue, one_mul, ← ofReal_norm,
      Complex.norm_of_nonneg (norm_nonneg _), ofReal_norm]
  refine ⟨u * a, u * b, h0', memHardy_linForm p _ _, fun h ↦ ?_, ?_, ?_⟩
  · exact eLpNorm_linForm_ne_zero hp0 h0' ((eLpNorm_eq_zero_iff hp0).2 h)
  · rw [hpair, Complex.norm_of_nonneg (norm_nonneg _)]
  · rw [hq, dualNorm_linForm hp]
    exact le_antisymm (iSup₂_le hmax) (le_iSup₂ (f := fun a b : ℂ ↦
      ‖a * conj c₁ + b * conj c₂‖ₑ / eLpNorm (linForm a b) p haarTorus) a b)

private lemma linForm_ne_zero (hc : (c₁, c₂) ≠ (0, 0)) : linForm c₁ c₂ ≠ 0 := fun h ↦
  eLpNorm_linForm_ne_zero (p := 2) two_ne_zero hc (by rw [h, eLpNorm_zero])

/-- For `1 < p < ∞` and `φ = c₁ z₁ + c₂ z₂ ≠ 0` all the extremal functions are linear. -/
theorem IsExtremal.ae_eq_linForm (hp : 1 < p) (hp' : p ≠ ∞) (hc : (c₁, c₂) ≠ (0, 0))
    (hg : IsExtremal p (linForm c₁ c₂) g) : ∃ a b : ℂ, g =ᵐ[haarTorus] linForm a b := by
  have hp1 : 1 ≤ p := hp.le
  set a := mFourierCoeff g (Pi.single 0 1)
  set b := mFourierCoeff g (Pi.single 1 1)
  refine ⟨a, b, ?_⟩
  have hpair : pairing g (linForm c₁ c₂) = pairing (linForm a b) (linForm c₁ c₂) := by
    rw [pairing_linForm, pairing_linForm_right (hg.memHardy.memLp.integrable hp1)]
  have hle : eLpNorm (linForm a b) p haarTorus ≤ eLpNorm g p haarTorus := by
    rw [← eLpNorm_congr_ae (hg.memHardy.homProj_ae_eq hp1)]
    exact eLpNorm_homProj_le hp1 g
  have hd : dualNorm p (linForm c₁ c₂) ≠ 0 := fun h ↦ by
    have h1 := eNorm_pairing_le hp1 (memHardy_linForm p c₁ c₂) (linForm c₁ c₂)
    rw [h, zero_mul, nonpos_iff_eq_zero, eNorm_eq_zero, pairing_linForm, Complex.mul_conj',
      Complex.mul_conj'] at h1
    have h2 : ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 = 0 := by exact_mod_cast h1
    obtain ⟨h3, h4⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h2
    rw [sq_eq_zero_iff, norm_eq_zero] at h3 h4
    exact hc (by rw [h3, h4])
  have hx0 : ‖pairing g (linForm c₁ c₂)‖ₑ ≠ 0 := fun h ↦
    hd (by rw [hg.dualNorm_eq, h, ENNReal.zero_div])
  have hsup : ‖pairing g (linForm c₁ c₂)‖ₑ / eLpNorm (linForm a b) p haarTorus =
      dualNorm p (linForm c₁ c₂) := by
    refine le_antisymm ?_ (hg.dualNorm_eq.trans_le (ENNReal.div_le_div_left hle _))
    rw [hpair]
    exact le_iSup₂ (f := fun (f : UnitAddTorus (Fin 2) → ℂ) (_ : MemHardy p f) ↦
      ‖pairing f (linForm c₁ c₂)‖ₑ / eLpNorm f p haarTorus) _ (memHardy_linForm p a b)
  have hh : IsExtremal p (linForm c₁ c₂) (linForm a b) := by
    refine ⟨memHardy_linForm p a b, fun h ↦ hx0 ?_, hpair ▸ hg.pairing_eq_norm,
      hpair ▸ hsup.symm⟩
    have h0 : pairing (linForm a b) (linForm c₁ c₂) = 0 :=
      integral_eq_zero_of_ae (h.mono fun t ht ↦ by simp [ht])
    rw [hpair, h0, eNorm_zero]
  have hnorm : eLpNorm g p haarTorus = eLpNorm (linForm a b) p haarTorus := by
    have h := hg.dualNorm_eq.symm.trans hsup.symm
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul] at h
    exact inv_inj.1 ((ENNReal.mul_left_inj hx0 eNorm_ne_top).1 h)
  exact hg.ae_eq_of_eLpNorm_eq hp hp' (isAnalyticPoly_linForm c₁ c₂) (linForm_ne_zero hc) hh hnorm

/-- For `1 < p < ∞` the solutions of (6) for `φ = c₁ z₁ + c₂ z₂ ≠ 0` are linear. -/
theorem ae_eq_linForm_of_isRieszProj {p C : ℝ} (hp : 1 < p) (hc : (c₁, c₂) ≠ (0, 0))
    (hg : MemHardy (.ofReal p) g) (hC : 0 < C)
    (h : IsRieszProj (fun t ↦ (‖g t‖ ^ (p - 2) : ℝ) * g t) (fun t ↦ C * linForm c₁ c₂ t)) :
    ∃ a b : ℂ, g =ᵐ[haarTorus] linForm a b := by
  have hg0 : ¬ g =ᵐ[haarTorus] 0 := fun h0 ↦ by
    have hG : ∀ α : Fin 2 → ℤ,
        mFourierCoeff (fun t ↦ ((‖g t‖ ^ (p - 2) : ℝ) : ℂ) * g t) α = 0 := fun α ↦
      integral_eq_zero_of_ae (h0.mono fun t ht ↦ by simp [ht])
    have hCφ : (fun t ↦ (C : ℂ) * linForm c₁ c₂ t) = linForm (C * c₁) (C * c₂) := by
      funext t
      simp only [linForm]
      ring
    have h1 : ∀ α : Fin 2 → ℤ, mFourierCoeff (linForm (C * c₁) (C * c₂)) α = 0 := fun α ↦ by
      rw [← hCφ, h.coeff_eq, hG, ite_self]
    have ha := h1 (Pi.single 0 1)
    have hb := h1 (Pi.single 1 1)
    have hne : (Pi.single 1 1 : Fin 2 → ℤ) ≠ Pi.single 0 1 := fun e ↦ by
      simpa using congrFun e 0
    rw [mFourierCoeff_linForm, ite_eq_left rfl] at ha
    rw [mFourierCoeff_linForm, ite_eq_right hne, ite_eq_left rfl] at hb
    have hC0 : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
    exact hc (by rw [(mul_eq_zero.1 ha).resolve_left hC0, (mul_eq_zero.1 hb).resolve_left hC0])
  have hext := (isExtremal_iff hp.le (isAnalyticPoly_linForm c₁ c₂) (linForm_ne_zero hc) hg hg0).2
    ⟨C, hC, h⟩
  refine hext.ae_eq_linForm ?_ ENNReal.ofReal_ne_top hc
  rwa [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp)]

/-- The Fourier coefficients of `(1 + z₁)² / 2`. -/
private lemma mFourierCoeff_square (α : Fin 2 → ℤ) :
    mFourierCoeff (fun t : UnitAddTorus (Fin 2) ↦ (1 + (toCircle (t 0) : ℂ)) ^ 2 / 2) α =
      if α = 0 then 1 / 2 else if α = Pi.single 0 1 then 1
      else if α = Pi.single 0 2 then 1 / 2 else 0 := by
  have hne : ∀ m n : ℤ, m ≠ n → (Pi.single 0 m : Fin 2 → ℤ) ≠ Pi.single 0 n := fun m n h e ↦
    h (by simpa using congrFun e 0)
  have h01 : (0 : Fin 2 → ℤ) ≠ Pi.single 0 1 := by simpa using hne 0 1 (by norm_num)
  have h02 : (0 : Fin 2 → ℤ) ≠ Pi.single 0 2 := by simpa using hne 0 2 (by norm_num)
  have h12 := hne 1 2 (by norm_num)
  set c : (Fin 2 → ℤ) → ℂ := fun β ↦ if β = Pi.single 0 1 then 1 else 1 / 2 with hc
  have h : (fun t : UnitAddTorus (Fin 2) ↦ (1 + (toCircle (t 0) : ℂ)) ^ 2 / 2) =
      fun t ↦ ∑ β ∈ {0, Pi.single 0 1, Pi.single 0 2}, c β * mFourier β t := by
    funext t
    have h2 : mFourier (Pi.single 0 2) t = (toCircle (t 0) : ℂ) ^ 2 := by
      change ∏ i, AddCircle.fourier ((Pi.single 0 2 : Fin 2 → ℤ) i) (t i) = _
      simp [Fin.prod_univ_two, AddCircle.fourier_apply, two_zsmul, AddCircle.toCircle_add, sq]
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton, mFourier_zero, h2, mFourier_single, AddCircle.fourier_one, hc]
    simp only [ite_eq_right h01, ite_eq_right h12.symm, ite_true, one_apply]
    ring
  rw [h]
  refine (TauCeti.UnitAddTorus.mFourierCoeff_sum_mul_mFourier _ c α).trans ?_
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases h0 : α = 0
  · subst h0
    simp [hc, h01]
  by_cases h1 : α = Pi.single 0 1
  · simp [h1, hc]
  by_cases h2 : α = Pi.single 0 2
  · subst h2
    simp [h0, hc, h12.symm]
  simp [h0, h1, h2]

/-- For `p = 1` this is false: `(1 + z₁)² / 2` is extremal for `φ = z₁`. -/
theorem isExtremal_one_not_linear :
    IsExtremal 1 (linForm 1 0) (fun t ↦ (1 + (toCircle (t 0) : ℂ)) ^ 2 / 2) ∧
      ¬ ∃ a b : ℂ, (fun t : UnitAddTorus (Fin 2) ↦ (1 + (toCircle (t 0) : ℂ)) ^ 2 / 2)
        =ᵐ[haarTorus] linForm a b := by
  set g : UnitAddTorus (Fin 2) → ℂ := fun t ↦ (1 + (toCircle (t 0) : ℂ)) ^ 2 / 2 with hg
  have hgc : Continuous g := by fun_prop
  have hgL : MemLp g 1 haarTorus := hgc.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hgi : Integrable g haarTorus := hgL.integrable le_rfl
  have hH : MemHardy 1 g := by
    refine ⟨hgL, fun α hα ↦ ?_⟩
    rw [hg, mFourierCoeff_square, ite_eq_right, ite_eq_right, ite_eq_right]
    all_goals rintro rfl; exact hα (by simp)
  have h0 : mFourierCoeff g 0 = 1 / 2 := by rw [hg, mFourierCoeff_square, ite_eq_left rfl]
  have hpair : pairing g (linForm 1 0) = 1 := by
    have hne : (Pi.single 0 1 : Fin 2 → ℤ) ≠ 0 := by simp
    rw [pairing_linForm_right hgi, map_one, mul_one, map_zero, mul_zero, add_zero, hg,
      mFourierCoeff_square, ite_eq_right hne, ite_eq_left rfl]
  -- `|g| = 1 + re z₁` has mean 1
  have habs : ∀ t, ‖g t‖ = 1 + (mFourier (Pi.single 0 1) t).re := fun t ↦ by
    have hw : Complex.normSq (toCircle (t 0) : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
    rw [mFourier_single, AddCircle.fourier_one]
    simp only [hg, norm_div, norm_pow, Complex.sq_norm, Complex.normSq_add, map_one, one_mul,
      Complex.conj_re, hw, RCLike.norm_ofNat]
    ring
  have hmean : ∫ t, mFourier (Pi.single 0 1) t ∂haarTorus = 0 := by
    have h := TauCeti.UnitAddTorus.mFourierCoeff_sum_mFourier_mul {Pi.single (0 : Fin 2) (1 : ℤ)}
      (fun _ ↦ 1) 0
    have hne : (0 : Fin 2 → ℤ) ≠ Pi.single 0 1 := fun e ↦ by simpa using congrFun e 0
    rw [ite_eq_right (by simpa using hne)] at h
    change ∫ t, mFourier (-0) t * _ ∂haarTorus = 0 at h
    simpa [mFourier_zero] using h
  have hnorm : eLpNorm g 1 haarTorus = 1 := by
    have hi : Integrable (mFourier (Pi.single (0 : Fin 2) 1)) haarTorus :=
      (mFourier _).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hre : ∫ t, (mFourier (Pi.single 0 1) t).re ∂haarTorus = 0 := by
      have h : ∫ t, (mFourier (Pi.single 0 1) t).re ∂haarTorus =
          (∫ t, mFourier (Pi.single 0 1) t ∂haarTorus).re := integral_re hi
      rw [h, hmean, Complex.zero_re]
    rw [eLpNorm_one_eq_lintegral_eNorm hgc.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hgi]
    simp only [habs]
    rw [integral_add (integrable_const _) (by exact hi.re), hre]
    simp
  have hd : dualNorm 1 (linForm 1 0) = 1 := by
    refine le_antisymm (iSup₂_le fun f hf ↦ ENNReal.div_le_of_le_mul ?_) ?_
    · rw [one_mul, eLpNorm_one_eq_lintegral_eNorm hf.memLp.aestronglyMeasurable]
      refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun t ↦ ?_)
      have h1 : ‖linForm 1 0 t‖ₑ = 1 := by
        rw [← ofReal_norm]
        simp [linForm]
      rw [eNorm_mul, RCLike.eNorm_conj, h1, mul_one]
    · refine le_iSup₂_of_le g hH ?_
      rw [hpair, hnorm, eNorm_one, div_one]
  refine ⟨⟨hH, fun h ↦ ?_, by rw [hpair, norm_one, Complex.ofReal_one],
    by rw [hd, hpair, hnorm, eNorm_one, div_one]⟩, ?_⟩
  · rw [eLpNorm_congr_ae h, eLpNorm_zero] at hnorm
    exact zero_ne_one hnorm
  · rintro ⟨a, b, h⟩
    have h1 : mFourierCoeff g 0 = mFourierCoeff (linForm a b) 0 := by
      rw [coeff_def, coeff_def]
      exact integral_congr_ae (h.mono fun t ht ↦ by simp only [ht])
    have hne : ∀ i : Fin 2, (0 : Fin 2 → ℤ) ≠ Pi.single i 1 := fun i e ↦ by
      simpa using congrFun e i
    rw [h0, mFourierCoeff_linForm, ite_eq_right (hne 0), ite_eq_right (hne 1)] at h1
    norm_num at h1

/-- `‖z₁ + z₂‖_{(H^q)*} = 2 / ‖z₁ + z₂‖_{H^q}`, `1 ≤ q ≤ ∞`. -/
theorem dualNorm_linForm_one_one {q : ℝ≥0∞} (hq : 1 ≤ q) :
    dualNorm q (linForm 1 1) = 2 / eLpNorm (linForm 1 1) q haarTorus := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have h0 : eLpNorm (linForm 1 1) q haarTorus ≠ 0 := eLpNorm_linForm_ne_zero hq0 (by simp)
  have ht : eLpNorm (linForm 1 1) q haarTorus ≠ ∞ := (memHardy_linForm q 1 1).memLp.eLpNorm_ne_top
  have h2 : ‖(1 : ℂ) * conj 1 + 1 * conj 1‖ₑ = 2 := by
    rw [← ofReal_norm]
    norm_num
  rw [dualNorm_linForm hq]
  refine le_antisymm (iSup₂_le fun a b ↦ ENNReal.div_le_of_le_mul ?_) ?_
  swap
  · refine le_iSup₂_of_le 1 1 ?_
    rw [h2]
  have hsum : (a + b) • linForm 1 1 = linForm a b + linForm b a := by
    funext t
    simp only [linForm, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have h : ‖a + b‖ₑ * eLpNorm (linForm 1 1) q haarTorus ≤
      2 * eLpNorm (linForm a b) q haarTorus := by
    rw [← eLpNorm_const_smul, hsum, two_mul]
    refine (eLpNorm_add_le hq).trans_eq ?_
    rw [eLpNorm_linForm_swap q b a]
  rw [map_one, mul_one, mul_one, ← ENNReal.mul_div_right_comm,
    ENNReal.le_div_iff_mul_le (.inl h0) (.inl ht)]
  exact h

end SchwarzConverse
