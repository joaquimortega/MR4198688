/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SchwarzConverse.Torus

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

/-- The analytic polynomials are dense in `H^p(𝕋²)` for `1 ≤ p < ∞`. -/
theorem MemHardy.exists_isAnalyticPoly_eLpNorm_sub_lt (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hf : MemHardy p f) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ h, IsAnalyticPoly h ∧ eLpNorm (f - h) p haarTorus < ε := by
  sorry

/-- `⟨f, ψ⟩ = ⟨f, Pψ⟩` for `f ∈ H^p(𝕋²)` and `ψ ∈ L^q(𝕋²)` with `Pψ ∈ L^q(𝕋²)`, `1 ≤ p < ∞`. -/
theorem MemHardy.pairing_eq_of_isRieszProj [p.HolderConjugate q] (hp' : p ≠ ∞)
    (hf : MemHardy p f) (hψ : MemLp ψ q haarTorus) (hφ : MemLp φ q haarTorus)
    (h : IsRieszProj ψ φ) : pairing f ψ = pairing f φ := by
  sorry

/-- On `L²(𝕋²)` the Riesz projection is the orthogonal projection onto `H²(𝕋²)`: `g` is in
`H²(𝕋²)`, and `f - g` is orthogonal to `H²(𝕋²)`. -/
theorem isRieszProj_iff_orthogonal (hf : MemLp f 2 haarTorus) (hφ : MemLp φ 2 haarTorus) :
    IsRieszProj f φ ↔ MemHardy 2 φ ∧ ∀ h, MemHardy 2 h → pairing h (f - φ) = 0 := by
  sorry

end SchwarzConverse
