/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SchwarzConverse.Main

/-!
# Harmonic self-maps of the disc: Theorems 1 and 2
-/

open MeasureTheory Set Filter Topology AddCircle UnitAddTorus
open scoped ENNReal NNReal Real ComplexConjugate

public section

namespace SchwarzConverse

open Metric AnalysisToolkit

/-- **Theorem 1** (Kovalev and Yang): `α = ∂f(0)` and `β = ∂̄f(0)` for a harmonic `f : 𝔻 → 𝔻` with
`f(0) = 0` if and only if `‖α z₁ + β z₂‖_{(H¹)*} ≤ 1`. -/
theorem isWirtingerPair_iff (α β : ℂ) :
    IsWirtingerPair α β ↔ dualNorm 1 (linForm α β) ≤ 1 := by
  sorry

/-- The necessary condition (1). -/
theorem IsWirtingerPair.add_norm_le {α β : ℂ} (h : IsWirtingerPair α β) :
    (‖α‖ + ‖β‖) / 2 ≤ 2 / π := by
  sorry

/-- **Theorem 2**: the condition (2) is sufficient. -/
theorem theorem2 {α β : ℂ}
    (h : ((‖α‖ ^ 4 + 4 * ‖α * β‖ ^ 2 + ‖β‖ ^ 4) / 6) ^ (1 / 4 : ℝ) ≤ 2 / π) :
    IsWirtingerPair α β := by
  sorry

/-- The remark after Theorem 2: if `|α| = |β|`, the conditions (1) and (2) coincide. -/
theorem conditions_iff_of_norm_eq {α β : ℂ} (h : ‖α‖ = ‖β‖) :
    (‖α‖ + ‖β‖) / 2 ≤ 2 / π ↔
      ((‖α‖ ^ 4 + 4 * ‖α * β‖ ^ 2 + ‖β‖ ^ 4) / 6) ^ (1 / 4 : ℝ) ≤ 2 / π := by
  sorry

/-- The function `c Arg((i - z) / (i + z))` is harmonic in the disc, vanishes at the origin and has
`∂f(0) = ∂̄f(0) = c`. -/
theorem harmonicOnNhd_arg (c : ℂ) :
    let f : ℂ → ℂ := fun z ↦ c * Complex.arg ((Complex.I - z) / (Complex.I + z))
    InnerProductSpace.HarmonicOnNhd f (ball 0 1) ∧ f 0 = 0 ∧ dz f 0 = c ∧ dbar f 0 = c := by
  sorry

/-- The function `c Arg((i - z) / (i + z))` maps the disc into itself if and only if
`|c| ≤ 2/π`. -/
theorem mapsTo_arg_iff (c : ℂ) :
    MapsTo (fun z : ℂ ↦ c * Complex.arg ((Complex.I - z) / (Complex.I + z)))
      (ball 0 1) (ball 0 1) ↔ ‖c‖ ≤ 2 / π := by
  sorry

/-- The constant `2/π` cannot be improved in (1). -/
theorem two_div_pi_le_of_necessary {K : ℝ}
    (h : ∀ α β : ℂ, IsWirtingerPair α β → (‖α‖ + ‖β‖) / 2 ≤ K) : 2 / π ≤ K := by
  sorry

/-- The constant `2/π` cannot be improved in (2). -/
theorem le_two_div_pi_of_sufficient {K : ℝ}
    (h : ∀ α β : ℂ, ((‖α‖ ^ 4 + 4 * ‖α * β‖ ^ 2 + ‖β‖ ^ 4) / 6) ^ (1 / 4 : ℝ) ≤ K →
      IsWirtingerPair α β) : K ≤ 2 / π := by
  sorry

end SchwarzConverse
