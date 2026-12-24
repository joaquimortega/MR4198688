# A. The torus, Fejér means, duality (Section 2)

`X = UnitAddTorus (Fin 2)`, `m₂ = haarTorus = Measure.pi haarAddCircle` (probability, invariant under translations and `t ↦ -t`), `e(s) = toCircle s`, `z_i = e(t i)`, `z^α = mFourier α t`.
Tau Ceti has the Fourier coefficients on the torus for `volume` (`Analysis/Fourier/Torus/{FourierCoeff,Uniqueness}`, compiled); `TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle` and the scope `TauCeti.UnitAddTorus.Haar` change the measure.

## A1 `Torus.lean`
* `measurePreserving_sub`: `(t₀,t₁) ↦ t₁-t₀`. `measurePreserving_finTwoArrow` takes `Measure.pi` to the product; then `measurePreserving_sub_prod`-type lemmas for a right invariant measure and the projection, or: for fixed `t₀` the map `t₁ ↦ t₁-t₀` preserves the measure, and Fubini.
* `continuous_linForm`, `isAnalyticPoly_linForm`: `z₁ = mFourier (Pi.single 0 1)` (`mFourier_single`, `fourier_one`); `s = {single 0 1, single 1 1}`.
* `norm_linForm`: `a z₁+b z₂ = z₁(a+b conj(z₁)z₂)`, `|z₁| = 1`, `e(t₁-t₀) = e(t₁)conj e(t₀)`.
* `eLpNorm_linForm`: `eLpNorm_congr_norm_ae` with `norm_linForm`, then `eLpNorm_comp_measurePreserving`.
* `eLpNorm_linForm_norm`: `a+b e(s)`: if `a = |a|u`, `b = |b|v`, `|u| = |v| = 1`, then `|a+b e(s)| = ||a|+|b|e(s+s₀)|` with `e(s₀) = v/u`; translation invariance. `eLpNorm_linForm_swap`: `|a+b e(s)| = |a e(-s)+b|`; invariance under `s ↦ -s`.
* `mFourierCoeff_linForm`: orthonormality of the characters (`TauCeti … mFourierCoeff_sum_mFourier_smul`, or `orthonormal_mFourier`). `memHardy_linForm`: a continuous function on a compact space with finite measure is in `L^p`; the coefficients.
* `pairing_linForm`: `∫z₁conj z₂ = 0`, `∫|z_i|² = 1`.
* `ae_linForm_ne_zero`: `a+b e(s) = 0` has at most one solution `s` if `(a,b) ≠ 0`; Haar measure on the circle has no atoms; pull back by `measurePreserving_sub`. `eLpNorm_linForm_ne_zero`: `eLpNorm_eq_zero_iff`.
* `eLpNorm_linForm_two`: `∫|φ|² = ⟨φ,φ⟩`. `eLpNorm_linForm_four`: `‖φ‖₄⁴ = ‖φ²‖₂²`, `φ² = a²z₁²+2ab z₁z₂+b²z₂²`, orthogonal; or `|a+bw|² = |a|²+|b|²+2re(ā b w)`, squared, mean value.

## A2 `Fejer.lean`
The Fejér kernel `F_N(s) = |∑_{j<N}e(js)|²/N = ∑_{|k|<N}(1-|k|/N)e(ks) ≥ 0`, `∫F_N = 1`, and `K_N(t) = F_N(t₀)F_N(t₁)`; `σ_Nf(t) = ∫f(t-s)K_N(s)dm₂(s)`.
(`TauCeti.Analysis.Fourier.Fejer` has the kernel but is not compiled in the store; if it cannot be built, define it here.)
1. `σ_Nf(t) = ∑_{|α₀|,|α₁|<N}(1-|α₀|/N)(1-|α₁|/N)f̂(α)z^α`: finite sum, `∫f(t-s)e(α·s)ds = f̂(α)z^α`. So for `f ∈ H^p` it is an analytic polynomial.
2. `‖σ_Nf‖_p ≤ ‖f‖_p`, `1 ≤ p < ∞`: Minkowski (`TauCeti.eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top`) and translation invariance, `∫K_N = 1`.
3. For `f = z^α`: `σ_Nf → f` uniformly. So for the trigonometric polynomials.
4. Trigonometric polynomials are dense in `L^p`, `p < ∞` (`span_mFourierLp_closure_eq_top`). `‖σ_Nf-f‖ ≤ ‖σ_N(f-T)‖+‖σ_NT-T‖+‖T-f‖ ≤ 2‖f-T‖+‖σ_NT-T‖`.
* `MemHardy.pairing_eq_of_isRieszProj`: for `f = z^α`, `α ≥ 0`: `⟨z^α,ψ⟩ = conj ψ̂(α) = conj φ̂(α)`. For analytic polynomials by linearity. In general take `h` with `‖f-h‖_p < ε`: `|⟨f-h,ψ⟩| ≤ ε‖ψ‖_q` (Hölder).
* `isRieszProj_iff_orthogonal`. (→) `φ̂(α) = 0` off the quadrant, so `φ ∈ H²`; `⟨h,f⟩ = ⟨h,φ⟩` by the previous item with `p = q = 2`. (←) `h = z^α`, `α ≥ 0`: `f̂(α) = φ̂(α)`.

## A3 `Duality.lean`
* `hardySubmodule`: linearity of the integral; closed under a.e. equality.
* `enorm_pairing_le`: definition of the supremum; the case `‖f‖_p = 0`: `f = 0` a.e.
* `exists_strongDual_enorm_eq`: `|⟨f,φ⟩| ≤ ‖f‖_p‖φ‖_q` with `φ` bounded, so `L` is continuous (`LinearMap.mkContinuous`); `‖L‖ = sup |L f|/‖f‖` (`ContinuousLinearMap.opNorm_le_bound`, `le_opNorm`); a function `f` with `MemHardy p f` and its class `MemLp.toLp`.
* `dualNorm_le_eLpNorm`: `⟨f,φ⟩ = ⟨f,ψ⟩` (A2) and Hölder.
* `exists_isRieszProj_eLpNorm_eq` (the argument of the paper): Hahn–Banach (`exists_extension_norm_eq`) extends `L` to `L^p` with the same norm; the dual of `L^p` is `L^q` (`TauCeti … Lp.dualEquiv`, module `MeasureTheory/Function/Lp/Dual`, compiled), so the extension is `f ↦ ∫f conj ψ`, `‖ψ‖_q = ‖L‖`. With `f = z^α`, `α ≥ 0`: `ψ̂(α) = φ̂(α)`.
* `isLeast_dualNorm_one`: the two previous items, `p = 1`, `q = ∞`.
* `exists_isExtremal`, `1 < p < ∞` (the paper gives no proof). `φ = 0`: `g = 1`. Let `ψ ∈ L^q` be the function of the previous item, `K = {k ∈ L^q : k̂(α) = 0 for α ≥ 0}`, a closed subspace. For `k ∈ K`, `P(ψ-k) = φ`, so `‖ψ-k‖_q ≥ ‖φ‖_{(H^p)*} = ‖ψ‖_q`: the distance from `ψ` to `K` is `‖ψ‖_q > 0`. Hahn–Banach (`exists_dual_vector`-type lemma in the quotient, or `Submodule` separation with the distance): `Λ` in the dual of `L^q` with `‖Λ‖ = 1`, `Λ|_K = 0`, `Λ(ψ) = ‖ψ‖_q`. `q < ∞`, so `Λ(k) = ∫k conj g`, `g ∈ L^p`, `‖g‖_p = 1`. `z^α ∈ K` for `α ≱ 0`, so `ĝ(α) = 0`: `g ∈ H^p`. `⟨g,φ⟩ = ⟨g,ψ⟩ = conj Λ(ψ) = ‖ψ‖_q`.
* `isExtremal_iff` (paper, (5) ⟺ (6)). Let `G = |g|^{p-2}g`, `|G|^q = |g|^p` (`p > 1`), `|G| = 1` a.e. (`p = 1`), `∫g conj G = ‖g‖_p^p`, `‖G‖_q = ‖g‖_p^{p-1}`.
  (→) Take `ψ` from Hahn–Banach. `⟨g,ψ⟩ = ⟨g,φ⟩ = ‖ψ‖_q‖g‖_p`: equality in Hölder. Normalize `‖g‖_p = ‖ψ‖_q = 1` (`‖ψ‖_q ≠ 0` because `φ ≠ 0`). `p > 1`: `re(g conj ψ) ≤ |g||ψ| ≤ |g|^p/p+|ψ|^q/q`, both sides have integral 1, so equality a.e.; equality in Young's inequality gives `|ψ|^q = |g|^p` and `g conj ψ ≥ 0`, i.e. `ψ = G`. `p = 1`: `re(g conj ψ) ≤ |g|`, equality a.e., so `ψ = g/|g|` where `g ≠ 0`, that is a.e. Hence `G = Cψ`, `C = ‖g‖_p^{p-1}/‖ψ‖_q > 0`, and `PG = Cφ`.
  (←) For `f ∈ H^p`: `C⟨f,φ⟩ = ⟨f,G⟩` (A2), so `|⟨f,φ⟩| ≤ C⁻¹‖f‖_p‖g‖_p^{p-1}`, and `⟨g,φ⟩ = C⁻¹‖g‖_p^p ≥ 0`.
* `eLpNorm_homProj_le`: Minkowski for the average over `s`; each `t ↦ f(t+(s,s))` has the norm of `f`. `p = ∞`: `|f| ≤ ‖f‖_∞` a.e.; Fubini.
* `mFourierCoeff_homProj`: Fubini and the change of variables `t ↦ t-(s,s)`: `∫∫f(t+(s,s))e(-s)z^{-α} = f̂(α)∫e((α₀+α₁-1)s)ds`.
* `MemHardy.homProj_ae_eq`: the only `α ≥ 0` with `α₀+α₁ = 1` are `(1,0)`, `(0,1)`; uniqueness of the Fourier coefficients (`Integrable.ae_eq_of_forall_mFourierCoeff_eq`).
* `dualNorm_linForm` (paper): `⟨f,φ⟩ = f̂(1,0)conj c₁+f̂(0,1)conj c₂ = ⟨P₁f,φ⟩` and `‖P₁f‖_p ≤ ‖f‖_p`. If `P₁f = 0` the quotient is zero.
* `exists_isExtremal_linForm`: `(a,b) ↦ |a conj c₁+b conj c₂|/‖az₁+bz₂‖_p` is continuous on the compact sphere of `ℂ²` and homogeneous of degree 0; the maximum is attained; multiply by a unimodular constant. Continuity of the norm: `|‖u‖_p-‖v‖_p| ≤ ‖u-v‖_p ≤ |a-a'|+|b-b'|`.
* `IsExtremal.ae_eq_linForm`. NOT IN THE PAPER (stated there without proof, and for `p = 1` too, where it is false). `P₁g` is also extremal: same inner product with `φ`, `‖P₁g‖_p ≤ ‖g‖_p`, and it is not zero because `⟨g,φ⟩ ≠ 0`. So `‖P₁g‖_p = ‖g‖_p`. By the proof of `isExtremal_iff` (→), `|g|^{p-2}g = Cψ` and `|P₁g|^{p-2}P₁g = Cψ` with the same `ψ` and the same `C`; `w ↦ |w|^{p-2}w` is injective for `p > 1`. (State the step as a private lemma.)
* `exists_isExtremal_one_not_linear`: `g = (1+z₁)²/2`, `|g| = |1+z₁|²/2`, `‖g‖₁ = 1`, `⟨g,z₁⟩ = 1`, and `‖z₁‖_{(H¹)*} ≤ ‖z₁‖_∞ = 1`. `ĝ(0,0) = 1/2`, so `g` is not linear.
