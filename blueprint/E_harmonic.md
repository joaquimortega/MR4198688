# E. Harmonic maps: `Harmonic.lean`

`dz`, `dbar` are those of AnalysisToolkit (`Complex/Wirtinger`); `HarmonicOnNhd` is Mathlib's (real differentiable functions with zero Laplacian).

* `isWirtingerPair_iff` (Theorem 1). The paper quotes [5, Theorem 1.1]; this is a direct proof.
  (→) `f` harmonic, `|f| < 1`. In the disc `f = h+conj k` with `h`, `k` analytic: `re f = re H₁`, `im f = re H₂` (`InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq`), `h = (H₁+iH₂)/2`, `k = (H₁-iH₂)/2`. `∂f(0) = h'(0) = α`, `∂̄f(0) = conj k'(0) = β`. For `0 < r < 1`, `f_r(s) = f(r e(s))` has `f̂_r(1) = rα`, `f̂_r(-1) = rβ` (Fourier coefficients of analytic functions on a circle: `fourierCoeff_comp_mul_toCircle` in `../MR3858278/ContractiveHardy/Riesz/Basic.lean`). For `a, b ∈ ℂ`: `r(a conj α+b conj β) = ∫(a e(s)+b e(-s))conj f_r(s)ds`, so `r|a conj α+b conj β| ≤ ∫|a e(s)+b e(-s)|ds = ∫|a e(2s)+b|ds = ‖az₁+bz₂‖₁` (the map `s ↦ 2s` preserves the Haar measure). `r → 1`, and `dualNorm_linForm`.
  (←) `V = {a e(s)+b e(-s)} ⊂ L¹(𝕋)`, `Λ(a e(s)+b e(-s)) = a conj α+b conj β`, `|Λ(v)| ≤ ‖v‖₁` by (ii) and the same computation. Hahn–Banach and `(L¹)* = L^∞`: `G ∈ L^∞(𝕋)`, `‖G‖_∞ ≤ 1`, `Ĝ(1) = α`, `Ĝ(-1) = β`. Odd part `F(s) = (G(s)-G(s+1/2))/2`: `‖F‖_∞ ≤ 1`, `F̂(±1) = Ĝ(±1)`, `F̂(0) = 0`. Poisson integral `f(z) = ∫P(z,e(s))F(s)ds`, `P = re H`, `H` the Herglotz–Riesz kernel: `f = ½∫HF+½conj∫H conj F`, a sum of an analytic and an antianalytic function (`analyticOnNhd_circleAverage_herglotzRieszKernel_smul`), so harmonic; the derivatives at 0 (`hasDerivAt_circleAverage_herglotzRieszKernel_smul`) are `∫conj(e)F = α` and `∫eF = β`; `f(0) = ∫F = 0`. `|f(z)| < 1`: `P(z,·) ≥ δ = (1-|z|)/(1+|z|) > 0`, `∫P(z,·) = 1`, `∫F = 0`, so `|f(z)| = |∫(P(z,·)-δ)F| ≤ 1-δ`.
* `IsWirtingerPair.add_norm_le` (1): `⟨az₁+bz₂,αz₁+βz₂⟩` with `|a| = |b| = 1`, `a conj α = |α|`, `b conj β = |β|`; `‖az₁+bz₂‖₁ = 4/π`.
* `theorem2` (paper): `‖φ‖_{(H¹)*} ≤ (π/2)6^{-1/4}‖φ‖₄ ≤ 1` (`theorem3`, `eLpNorm_linForm_four`); `φ = 0` apart.
* `conditions_iff_of_norm_eq`: both sides are `|α| ≤ 2/π`.
* `harmonicOnNhd_arg`: `(i-z)/(i+z) = (1+iz)/(1-iz)` has positive real part for `|z| < 1`; there `Arg = im log`, `log` analytic, so harmonic. The derivative of `log((1+iz)/(1-iz))` at 0 is `2i`, so near 0 `Arg` has the differential of `im(2iz) = 2re z`: `∂ = ∂̄ = 1`.
* `mapsTo_arg_iff`: `|Arg| < π/2` in the disc, and `z = tan(θ/2)`, `θ ∈ (-π/2,π/2)`, gives `Arg = θ`. So `sup|c Arg| = |c|π/2`, not attained.
* `two_div_pi_le_of_necessary`, `le_two_div_pi_of_sufficient`: `α = β = 2/π`; `α = β = K` and (1).
