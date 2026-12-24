/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Complex.Wirtinger.Defs

/-!
# Statement-level definitions

O. F. Brevig, J. Ortega-Cerdà, K. Seip, *A converse to the Schwarz lemma for planar harmonic maps*,
J. Math. Anal. Appl. **497** (2021), 124908 (MR4198688).

## Conventions

* The torus `𝕋²` is `UnitAddTorus (Fin 2) = (ℝ / ℤ)²`; the point `t` stands for
  `z = (e^{2πi t₀}, e^{2πi t₁})`, and `mFourier α t = z^α` for `α ∈ ℤ²`.
* The measure is the Haar measure of mass 1.
* Exponents of norms are in `ℝ≥0∞`. Norms take values in `ℝ≥0∞`.
* `dz` and `dbar` are the Wirtinger derivatives `∂` and `∂̄`, with the factor `1/2`.
-/

open MeasureTheory Set Metric AddCircle UnitAddTorus
open scoped ENNReal Real ComplexConjugate

@[expose] public noncomputable section

namespace SchwarzConverse

/-! ### The torus and its Hardy spaces -/

/-- The Haar measure `m₂` of `𝕋²`, of mass 1. -/
abbrev haarTorus : Measure (UnitAddTorus (Fin 2)) := Measure.pi fun _ ↦ haarAddCircle

/-- The linear function `φ(z) = c₁ z₁ + c₂ z₂` on `𝕋²`. -/
def linForm (c₁ c₂ : ℂ) (t : UnitAddTorus (Fin 2)) : ℂ :=
  c₁ * toCircle (t 0) + c₂ * toCircle (t 1)

/-- `f` belongs to the Hardy space `H^p(𝕋²)`: it is in `L^p(𝕋²)` and its Fourier coefficients
`f̂(α)` vanish unless `α₁, α₂ ≥ 0`. -/
structure MemHardy (p : ℝ≥0∞) (f : UnitAddTorus (Fin 2) → ℂ) : Prop where
  /-- `f` is in `L^p`. -/
  memLp : MemLp f p haarTorus
  /-- The spectrum of `f` is in the first quadrant. -/
  coeff_eq_zero : ∀ α : Fin 2 → ℤ, ¬ 0 ≤ α → mFourierCoeff f α = 0

/-- The inner product `⟨f, g⟩ = ∫ f conj(g) dm₂` of `L²(𝕋²)`. -/
def pairing (f g : UnitAddTorus (Fin 2) → ℂ) : ℂ := ∫ t, f t * conj (g t) ∂haarTorus

/-- The norm (5) of the functional `f ↦ ⟨f, φ⟩` on `H^p(𝕋²)`: the supremum of `|⟨f, φ⟩| / ‖f‖_p`
over `f ∈ H^p(𝕋²)` (`0 / 0 = 0`). -/
def dualNorm (p : ℝ≥0∞) (φ : UnitAddTorus (Fin 2) → ℂ) : ℝ≥0∞ :=
  ⨆ (f : UnitAddTorus (Fin 2) → ℂ) (_ : MemHardy p f), ‖pairing f φ‖ₑ / eLpNorm f p haarTorus

/-- `φ` is an analytic polynomial: a finite sum `∑ c_α z^α` with `α₁, α₂ ≥ 0`. -/
def IsAnalyticPoly (φ : UnitAddTorus (Fin 2) → ℂ) : Prop :=
  ∃ (s : Finset (Fin 2 → ℤ)) (c : (Fin 2 → ℤ) → ℂ), (∀ α ∈ s, 0 ≤ α) ∧
    φ = fun t ↦ ∑ α ∈ s, c α * mFourier α t

/-- `g = P f`, where `P` is the Riesz projection: `ĝ(α) = f̂(α)` if `α₁, α₂ ≥ 0`, and `ĝ(α) = 0`
otherwise. -/
structure IsRieszProj (f g : UnitAddTorus (Fin 2) → ℂ) : Prop where
  /-- `f` is integrable. -/
  integrable_left : Integrable f haarTorus
  /-- `g` is integrable. -/
  integrable_right : Integrable g haarTorus
  /-- The coefficients of `g`. -/
  coeff_eq : ∀ α : Fin 2 → ℤ, mFourierCoeff g α = if 0 ≤ α then mFourierCoeff f α else 0

/-- `g` is extremal in (5): `g ∈ H^p(𝕋²)`, `g ≠ 0`, `⟨g, φ⟩ ≥ 0` and
`‖φ‖_{(H^p)*} = ⟨g, φ⟩ / ‖g‖_p`. -/
structure IsExtremal (p : ℝ≥0∞) (φ g : UnitAddTorus (Fin 2) → ℂ) : Prop where
  /-- `g` is in `H^p`. -/
  memHardy : MemHardy p g
  /-- `g` is not zero. -/
  ne_zero : ¬ g =ᵐ[haarTorus] 0
  /-- `⟨g, φ⟩` is real and nonnegative. -/
  pairing_eq_norm : pairing g φ = ‖pairing g φ‖
  /-- `g` attains the supremum. -/
  dualNorm_eq : dualNorm p φ = ‖pairing g φ‖ₑ / eLpNorm g p haarTorus

/-- The operator (7): `P₁ f(z) = ∫ f(e^{iθ} z₁, e^{iθ} z₂) e^{-iθ} dθ / 2π`. -/
def homProj (f : UnitAddTorus (Fin 2) → ℂ) (t : UnitAddTorus (Fin 2)) : ℂ :=
  ∫ s : UnitAddCircle, f (fun i ↦ t i + s) * conj (toCircle s : ℂ) ∂haarAddCircle

/-! ### Explicit functions -/

/-- The number `binom(p, p/2) = Γ(p + 1) / Γ(p/2 + 1)²`. -/
def midBinom (p : ℝ) : ℝ := Real.Gamma (p + 1) / Real.Gamma (p / 2 + 1) ^ 2

/-- The change of variables `y = √x (2 + x) / (1 + 2x)` of Lemma 5. -/
def yOf (x : ℝ) : ℝ := √x * ((2 + x) / (1 + 2 * x))

/-- The polynomial `F(y) = 1 + y²/4 + y⁴/64 + y⁶/256 + (5/768) y⁸`. -/
def polyF (y : ℝ) : ℝ := 1 + y ^ 2 / 4 + y ^ 4 / 64 + y ^ 6 / 256 + 5 / 768 * y ^ 8

/-- The numerator of (20): `P(x) = (1 + 2x)²⁸ (1 + 4x + x²)³`. -/
def polyP (x : ℝ) : ℝ := (1 + 2 * x) ^ 28 * (1 + 4 * x + x ^ 2) ^ 3

/-- The denominator of (20): `Q(x) = (1 + 2x)³² F(y)⁴` with `y = √x (2 + x) / (1 + 2x)`. -/
def polyQ (x : ℝ) : ℝ := (1 + 2 * x) ^ 32 * polyF (yOf x) ^ 4

/-- The inequality of the question at the end of the paper, for the exponent `q`. -/
def QuestionAt (q : ℝ) : Prop :=
  ∀ c₁ c₂ : ℂ, (c₁, c₂) ≠ (0, 0) →
    1 ≤ dualNorm (.ofReal q) (linForm c₁ c₂) / eLpNorm (linForm c₁ c₂) (.ofReal (4 / q)) haarTorus ∧
    dualNorm (.ofReal q) (linForm c₁ c₂) / eLpNorm (linForm c₁ c₂) (.ofReal (4 / q)) haarTorus ≤
      .ofReal (2 * midBinom q ^ (-1 / q) * midBinom (4 / q) ^ (-q / 4))

/-! ### Harmonic self-maps of the disc -/

/-- `f` is a harmonic map of the unit disc into itself with `f(0) = 0`. -/
structure IsHarmonicSelfMap (f : ℂ → ℂ) : Prop where
  /-- `f` is harmonic in the disc. -/
  harmonicOnNhd : InnerProductSpace.HarmonicOnNhd f (ball 0 1)
  /-- `f` maps the open disc into itself. -/
  mapsTo : MapsTo f (ball 0 1) (ball 0 1)
  /-- `f` fixes the origin. -/
  map_zero : f 0 = 0

/-- There is a harmonic `f : 𝔻 → 𝔻` with `f(0) = 0`, `∂f(0) = α` and `∂̄f(0) = β`. -/
def IsWirtingerPair (α β : ℂ) : Prop :=
  ∃ f : ℂ → ℂ, IsHarmonicSelfMap f ∧ AnalysisToolkit.dz f 0 = α ∧ AnalysisToolkit.dbar f 0 = β

end SchwarzConverse
