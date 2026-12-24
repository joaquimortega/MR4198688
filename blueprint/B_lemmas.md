# B. Lemmas 4, 5 and 6

## B1 `Binomial.lean` (Lemma 6)
Write `N_p(x) = ‖z₁+xz₂‖_p` and `b_j = binom(p/2,j)` (`Ring.choose (p/2) j`). The series (10) and the first two equalities are proved for `p > 0`, the third one for `p ≥ 1` as in the paper.
* `eLpNorm_linForm_one_rpow` (9): `eLpNorm_linForm`; `|1+x e(s)|² = 1+2x cos(2πs)+x²`; the integral over `UnitAddCircle` as an interval integral, `θ = 2πs`. (The middle term of (9) in the paper has the exponent `2/p`; it must be `p/2`.)
* `hasSum_choose_sq_mul_pow` (10). `0 ≤ x < 1`: `(1+xw)^{p/2} = ∑b_jx^jw^j`, uniformly on `|w| = 1` (Mathlib, `Analysis/Analytic/Binomial`: `Complex.one_add_cpow_hasFPowerSeriesOnBall_zero`), `|(1+xw)^{p/2}|² = |1+xw|^p`; Parseval (orthonormality of `fourierLp`).
  `x = 1`: `N_p(x)^p` is continuous in `x`, and a series `∑a_jx^{2j}` with `a_j ≥ 0` whose sum on `(0,1)` has a limit as `x ↑ 1` converges at `x = 1` to the limit (the partial sums are bounded by it; then `continuousOn_tsum`).
* `eLpNorm_linForm_one_one`: `∫₀^{2π}(2+2cos θ)^{p/2}dθ/2π = (2^{p+1}/π)∫₀^{π/2}cos^pθ dθ` since `2+2cos θ = 4cos²(θ/2)`; `∫₀^{π/2}cos^p = Γ((p+1)/2)Γ(1/2)/(2Γ(p/2+1))` (`Complex.integral_sin_cpow_mul_cos_cpow`, `TauCeti/Analysis/SpecialFunctions/Beta/Trigonometric`, `a = 1/2`, `b = (p+1)/2`, compiled); duplication formula (`Real.Gamma_mul_Gamma_add_half`): `Γ((p+1)/2)Γ(p/2+1) = 2^{-p}√π Γ(p+1)`.
* `hasSum_choose_sq`: `x = 1`.
* `hasSum_choose_sq_mul` (third equality). (The series: on `(0,r)`, `r < 1`, the majorant `2j b_j²r^{2j-1}`, `hasDerivAt_tsum_of_isPreconnected`; `b_j²` is bounded by `∑b_j²`.) For `0 < x < 1` differentiate (9) under the integral sign and (10) term by term:
  `∑2j b_j²x^{2j-1} = (p/2)∫(1+2x cos θ+x²)^{p/2-1}(2cos θ+2x)dθ/2π`. Here `|2cos θ+2x| ≤ 2|1+xe^{iθ}|`, so the integrand is at most `p|1+xe^{iθ}|^{p-1} ≤ p2^{p-1}`: dominated convergence as `x ↑ 1` (for `p < 2` the paper's derivative at `x = 1` needs this limit; at `θ = π` the base is zero, a null set). The limit of the right side is `(p/2)∫(2+2cos θ)^{p/2} = (p/2)binom(p,p/2)`. On the left the terms are nonnegative and increasing in `x`: the partial sums at `x = 1` are bounded by the limit, so the series converges, and by continuity its sum is the limit.
* `midBinom_one`: `Γ(2) = 1`, `Γ(3/2) = √π/2`. `eLpNorm_one_linForm_one_one`: `p = 1`.
* `midBinom_pos`; `eLpNorm_linForm_one_one_eq`: `‖z₁+z₂‖_p = binom(p,p/2)^{1/p}`.

## B2 `Flip.lean`
* `strictMonoOn_yOf`: `y² = x(2+x)²/(1+2x)²`; for `0 ≤ x < x'`: `x(2+x)²(1+2x')² < x'(2+x')²(1+2x)²`. Or the derivative: `y'/y = (2-x+2x²)/(2x(2+x)(1+2x)) > 0`. `bijOn_yOf`: continuity, `y(0) = 0`, `y(1) = 1`, intermediate values. `existsUnique_yOf_eq`: from these.
* `isRieszProj_norm_sq_mul` (paper): `|g|² = 1+x+√x(z₁conj z₂+conj z₁z₂)`, so `|g|²g = (1+x)g+x z₁+√x z₂+√x z₁²conj z₂+x conj z₁z₂²`. The last two monomials have exponents `(2,-1)`, `(-1,2)`. The coefficients at `(1,0)`: `1+2x`; at `(0,1)`: `√x(2+x) = (1+2x)y`.
* `dualNorm_four_yOf` (19): `isExtremal_iff` (←) with `p = 4`, `C = 1+2x`: `g` is extremal for `φ_y`. `⟨g,φ_y⟩ = 1+√x y = (1+4x+x²)/(1+2x)`, `‖g‖₄ = (1+4x+x²)^{1/4}`. Conversions: `ENNReal.ofReal 4 = 4`, `(4 : ℝ)-2 = 2`, `Real.rpow_two`.
* **Lemma 4.** Write `N_p`, `N_p*` for the norms of linear functions in `H^p` and `(H^p)*`, `r(φ) = N_4*(φ)/N_1(φ)`, `m`, `M` the infimum and supremum over `φ_y`.
  1. Rotations, symmetry and homogeneity (`eLpNorm_linForm_norm`, `_swap`, and the same for `N_p*` by `dualNorm_linForm`): every `φ ≠ 0` has `r(φ) = r(φ_y)` with `y = min(|c₁|,|c₂|)/max(|c₁|,|c₂|)`. So `m N_1 ≤ N_4* ≤ M N_1` for all linear functions.
  2. Upper bound: `N_1*(φ) = sup_f|⟨f,φ⟩|/N_1(f) ≤ sup_fN_4*(f)N_4(φ)/N_1(f) ≤ M N_4(φ)`.
  3. Norming functions: for a linear `f ≠ 0` and `p ∈ {1,4}` there is a linear `c ≠ 0` with `N_p*(c) ≤ 1` and `⟨f,c⟩ = N_p(f)`: the linear part of `|f|^{p-2}f/N_p(f)^{p-1}` (its Fourier coefficients at `(1,0)`, `(0,1)`), by Hölder. This replaces the reflexivity of `H₁^p` in the paper.
  4. Lower bound: let `c` be the function of step 3 for `f = φ`, `p = 4`: `N_4*(c) ≤ 1`, `⟨φ,c⟩ = N_4(φ)`. Then `m N_4(φ) = m|⟨c,φ⟩| ≤ N_1*(φ)·m N_1(c) ≤ N_1*(φ)N_4*(c) ≤ N_1*(φ)`.
  5. Attained: the set `{r(φ_y) : 0 ≤ y ≤ 1}` is compact, as the image of `[0,1]` under `x ↦ r(φ_{y(x)})`, which is continuous ((19) and `continuous_eLpNorm_linForm`), since `y` maps `[0,1]` onto `[0,1]` (`bijOn_yOf`). So `M = r(f₀)`, `m = r(f₁)` with `f₀`, `f₁` of the form `φ_y`. `M`: let `g` be extremal for `N_4*(f₀)`: `⟨g,f₀⟩ = N_4*(f₀)N_4(g) = M N_1(f₀)N_4(g)`, so `N_1*(g) ≥ M N_4(g)`. `m`: let `c` be norming for `f₁` in `N_1`: `N_1(f₁) = ⟨f₁,c⟩ ≤ N_4*(f₁)N_4(c) = m N_1(f₁)N_4(c)`, so `N_4(c) ≥ 1/m`, `N_1*(c) ≤ 1 ≤ m N_4(c)`.
