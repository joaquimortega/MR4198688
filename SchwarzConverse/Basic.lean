/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SchwarzConverse.Defs

import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.Fourier.Torus.Uniqueness

/-!
# General facts on the circle and the torus

Facts on `e^{2πis}`, Fourier coefficients on `𝕋²` with respect to `haarTorus`, the inner product
`pairing` and the norm `dualNorm` that several modules use.
-/

open MeasureTheory Set AddCircle UnitAddTorus
open scoped ENNReal ComplexConjugate

public section

namespace SchwarzConverse

variable {p q : ℝ≥0∞} {f g φ ψ : UnitAddTorus (Fin 2) → ℂ}

/-! ### The circle -/

/-- The function `s ↦ e^{2πis}`, with values in `ℂ`, is continuous. -/
theorem continuous_coe_toCircle : Continuous fun s : UnitAddCircle ↦ (toCircle s : ℂ) :=
  continuous_subtypeVal.comp continuous_toCircle

/-- `|ρ e^{2πis}| = ρ` for `ρ ≥ 0`. -/
theorem norm_mul_toCircle {ρ : ℝ} (hρ : 0 ≤ ρ) (s : UnitAddCircle) :
    ‖(ρ : ℂ) * toCircle s‖ = ρ := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hρ]

/-- `ρ e^{2πis}` is in the open unit disc for `0 ≤ ρ < 1`. -/
theorem mul_toCircle_mem_ball {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) (s : UnitAddCircle) :
    (ρ : ℂ) * toCircle s ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul_toCircle hρ.1]
  exact hρ.2

/-! ### Fourier coefficients on the torus -/

/-- The Fourier coefficient `f̂(α)` as an integral over `haarTorus`. -/
theorem mFourierCoeff_eq_integral (f : UnitAddTorus (Fin 2) → ℂ) (α : Fin 2 → ℤ) :
    mFourierCoeff f α = ∫ t, mFourier (-α) t * f t ∂haarTorus := rfl

/-- Functions that agree almost everywhere have the same Fourier coefficients. -/
theorem mFourierCoeff_congr_haarTorus (h : f =ᵐ[haarTorus] g) (α : Fin 2 → ℤ) :
    mFourierCoeff f α = mFourierCoeff g α :=
  integral_congr_ae (h.mono fun t ht ↦ by simp only [ht])

/-- The product of an integrable function and a character is integrable. -/
theorem integrable_mFourier_mul (hf : Integrable f haarTorus) (α : Fin 2 → ℤ) :
    Integrable (fun t ↦ mFourier α t * f t) haarTorus :=
  hf.bdd_mul (mFourier α).continuous.aestronglyMeasurable
    (.of_forall (mFourier α).norm_coe_le_norm)

/-- The integral of the character `z^β` is `1` if `β = 0`, and `0` otherwise. -/
theorem integral_mFourier_haarTorus (β : Fin 2 → ℤ) :
    ∫ t, mFourier β t ∂haarTorus = if β = 0 then 1 else 0 := by
  have h : mFourierCoeff (mFourier β) 0 = ∫ t, mFourier β t ∂haarTorus := by
    rw [mFourierCoeff_eq_integral, neg_zero, mFourier_zero]
    simp only [one_apply, one_mul]
  rw [← h, TauCeti.UnitAddTorus.mFourierCoeff_mFourier, Pi.single_apply]
  simp only [eq_comm]

/-- Integrable functions on `𝕋²` with the same Fourier coefficients agree almost everywhere. -/
theorem ae_eq_of_mFourierCoeff_eq (hf : Integrable f haarTorus) (hg : Integrable g haarTorus)
    (h : ∀ α, mFourierCoeff f α = mFourierCoeff g α) : f =ᵐ[haarTorus] g := by
  have vol : (volume : Measure (UnitAddTorus (Fin 2))) = haarTorus :=
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle
  rw [← vol] at hf hg ⊢
  exact hf.ae_eq_of_forall_mFourierCoeff_eq hg h

/-- A multi-index of the first quadrant on the line `α₁ + α₂ = 1` is one of the two unit
vectors. -/
theorem eq_single_of_add_eq_one {α : Fin 2 → ℤ} (hα : 0 ≤ α) (h : α 0 + α 1 = 1) :
    α = Pi.single 0 1 ∨ α = Pi.single 1 1 := by
  have h0 : 0 ≤ α 0 := hα 0
  have h1 : 0 ≤ α 1 := hα 1
  rcases (by omega : α 0 = 1 ∧ α 1 = 0 ∨ α 0 = 0 ∧ α 1 = 1) with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl (funext fun i ↦ by fin_cases i <;> simpa)
  · exact Or.inr (funext fun i ↦ by fin_cases i <;> simpa)

/-- The character `z^α` with `α₁, α₂ ≥ 0` is in all the Hardy spaces. -/
theorem memHardy_mFourier (p : ℝ≥0∞) {α : Fin 2 → ℤ} (hα : 0 ≤ α) : MemHardy p (mFourier α) := by
  refine ⟨(mFourier α).continuous.memLp_of_hasCompactSupport (.of_compactSpace _), fun β hβ ↦ ?_⟩
  rw [TauCeti.UnitAddTorus.mFourierCoeff_mFourier, Pi.single_eq_of_ne]
  rintro rfl
  exact hβ hα

/-! ### The inner product and the dual norm -/

/-- `conj ⟨f, g⟩ = ⟨g, f⟩`. -/
theorem conj_pairing (f g : UnitAddTorus (Fin 2) → ℂ) : conj (pairing f g) = pairing g f := by
  rw [pairing, pairing, ← integral_conj]
  simp only [map_mul, Complex.conj_conj, mul_comm]

/-- `⟨f, z^α⟩ = f̂(α)`. -/
theorem pairing_mFourier_right (f : UnitAddTorus (Fin 2) → ℂ) (α : Fin 2 → ℤ) :
    pairing f (mFourier α) = mFourierCoeff f α := by
  rw [mFourierCoeff_eq_integral, pairing]
  simp only [mFourier_neg, mul_comm]

/-- `⟨z^α, g⟩ = conj ĝ(α)`. -/
theorem pairing_mFourier (α : Fin 2 → ℤ) (g : UnitAddTorus (Fin 2) → ℂ) :
    pairing (mFourier α) g = conj (mFourierCoeff g α) := by
  rw [← conj_pairing, pairing_mFourier_right]

/-- The inner product only depends on the class of the first factor. -/
theorem pairing_congr_left (h : f =ᵐ[haarTorus] g) (φ : UnitAddTorus (Fin 2) → ℂ) :
    pairing f φ = pairing g φ :=
  integral_congr_ae (h.mono fun t ht ↦ by simp only [ht])

/-- `f conj(g)` is integrable if `f ∈ L^p`, `g ∈ L^q` and `1/p + 1/q = 1`. -/
theorem integrable_mul_conj [p.HolderConjugate q] (hf : MemLp f p haarTorus)
    (hg : MemLp g q haarTorus) : Integrable (fun t ↦ f t * conj (g t)) haarTorus :=
  hf.integrable_mul hg.star

/-- `f conj(φ)` is integrable if `f` is integrable and `φ` is continuous. -/
theorem integrable_mul_conj_of_continuous (hf : Integrable f haarTorus) (hφ : Continuous φ) :
    Integrable (fun t ↦ f t * conj (φ t)) haarTorus := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  exact hf.mul_bdd (c := M) (Complex.continuous_conj.comp hφ).aestronglyMeasurable
    (.of_forall fun t ↦ by simpa using hM t (mem_univ t))

/-- Hölder's inequality for the inner product: `|⟨f, ψ⟩| ≤ ‖f‖_p ‖ψ‖_q`. -/
theorem eNorm_pairing_le_mul (p q : ℝ≥0∞) [p.HolderConjugate q]
    (hf : AEStronglyMeasurable f haarTorus) (hψ : AEStronglyMeasurable ψ haarTorus) :
    ‖pairing f ψ‖ₑ ≤ eLpNorm f p haarTorus * eLpNorm ψ q haarTorus := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have h := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := 1) hf hψ.star
  rw [eLpNorm_one_eq_lintegral_eNorm (hf.smul hψ.star), eLpNorm_star] at h
  exact h

/-- Every quotient `|⟨f, φ⟩| / ‖f‖_p` with `f ∈ H^p` is at most the norm of `φ` in `(H^p)*`. -/
theorem le_dualNorm (hf : MemHardy p f) (φ : UnitAddTorus (Fin 2) → ℂ) :
    ‖pairing f φ‖ₑ / eLpNorm f p haarTorus ≤ dualNorm p φ :=
  le_iSup₂ (f := fun (f : UnitAddTorus (Fin 2) → ℂ) (_ : MemHardy p f) ↦
    ‖pairing f φ‖ₑ / eLpNorm f p haarTorus) f hf

end SchwarzConverse
