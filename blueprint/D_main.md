# D. Theorem 3 and its sharpness

## D1 `Main.lean`
* `dualNorm_four_div_mem_Icc` (21): `y = y(x)` (`bijOn_yOf`); by (19), `(‖φ_y‖_{(H⁴)*}/F(y))⁴ = P(x)/Q(x)`; `lemma8`; fourth roots. ((21) is in `ℝ≥0∞` and (17) in `ℝ`: `0 < ‖φ_y‖₁ < ∞`.) (The paper prints `‖φ₀‖_{H⁴}`, `‖φ₁‖_{H⁴}` at the ends; they are the norms of `(H⁴)*`.)
* `theorem3` (paper): Lemma 4; for `0 ≤ y ≤ 1`, `‖φ_y‖_{(H⁴)*}/‖φ_y‖₁ = (‖φ_y‖_{(H⁴)*}/F(y))(F(y)/‖φ_y‖₁)`, (21) and (17). At `y = 0`: `1/1`. At `y = 1` (`x = 1`): `(6^{3/4}/3)/(4/π) = π6^{3/4}/12 = π/(2·6^{1/4})`.
* `theorem3_upper_eq`: `dualNorm_linForm_one_one` with `q = 1`: `‖z₁+z₂‖_{(H¹)*} = 2/(4/π)`; `‖z₁+z₂‖₄ = 6^{1/4}`. (The paper computes `‖φ₁‖_{(H⁴)*}/‖φ₁‖_{H¹}` and passes to this quotient without saying why `φ₁` attains both; see `NOTEBOOK.md`.)
* `theorem3_a`: from it. `upperConst_mem_Ioo`: `6 < 1.5651⁴`, `1.56505⁴ < 6`, and bounds of `π`.

## D2 `Sharpness.lean`
* `dualNorm_testForm_le`. With `w = z₁conj z₂`, `B = 1-2/q ∈ [-1,1)`, `ψ = z₂(1-εw)(1-ε conj w)^B`. For `q = 1` this is `z₂(1-εw)²/|1-εw|²`, the function of the paper; the general form adapts it as the paper indicates (it is the function of [2, Theorem 9]; see `testFun`, `fourierCoeff_testFun` in `../MR3858278/ContractiveHardy/Riesz/Contractive.lean`). `(1-ε conj w)^B = ∑binom(B,k)(-ε)^k conj w^k`, `z₂conj w^k = z₁^{-k}z₂^{1+k}`, `z₂w conj w^k = z₁^{1-k}z₂^k`. The exponents in the quadrant: `z₂` with coefficient `1+(-ε)(-ε)B = 1+Bε²` and `z₁` with `-ε`. `1/q+1/r = 1`; `|ψ| = |1-εw|^{1+B} = |1-εw|^{2/r}`, so `‖ψ‖_r^r = ∫|1-εw|² = 1+ε²` (`q = 1`: `|ψ| = 1`, `r = ∞`). `dualNorm_le_eLpNorm`. Details: `∑|binom(B,k)|ε^k < ∞`, so the series converges uniformly and gives the coefficients; `ε = 0` apart; the cases `q = 1` (`r = ∞`) and `q > 1` apart.
* `exists_dualNorm_lt_eLpNorm`. `p' = min(p, …)` finite: it is enough for a finite `p > 4/q ≥ 2` (norms increase with `p`). `a = 2/q-1 ∈ [0,1]`, `u = ε²` small, `A = 1-au > 0`, `δ = ε/A ≤ 1`. `‖-εz₁+Az₂‖_p^p = A^p‖z₁+δz₂‖_p^p ≥ A^p(1+(p²/4)δ²) ≥ A^p(1+(p²/4)u)` ((10), two terms). If the inequality `‖φ‖_p ≤ ‖φ‖_{(H^q)*}` were true for all `ε`: `(1-au)^p(1+p²u/4) ≤ (1+u)^{p(1-1/q)}` for small `u > 0`; derivatives at 0: `-ap+p²/4 ≤ p(1-1/q)`, `p ≤ 4(1-1/q+2/q-1) = 4/q`.
* `eLpNorm_testForm_isBigO`: with `A = 1-ε²`, `δ = ε/A ≤ 1`: `N^p = A^p∑b_j²δ^{2j}`, `b_1² = p²/4`, and `0 ≤ ∑_{j≥2}b_j²δ^{2j} ≤ δ⁴∑b_j²`. So `N^p = 1+(p²/4-p)ε²+O(ε⁴)`; the power `1/p` (differentiable twice at 1).
* `theorem3_b`: `q = 1`.
* `exists_homProj_ae_eq_iff`: `mFourierCoeff_homProj` and uniqueness; `h = f`.
* `rieszProj_contractive_iff`. (←) `g` is linear a.e. (`mFourierCoeff_homProj`, uniqueness), `‖g‖_p ≤ ‖g‖₄ ≤ ‖g‖_{(H¹)*} ≤ ‖f‖_∞` (`theorem3`, `dualNorm_le_eLpNorm`). (→) `p > 4`: `φ` from `theorem3_b`, `ψ` from `exists_isRieszProj_eLpNorm_eq` with `‖ψ‖_∞ = ‖φ‖_{(H¹)*} < ‖φ‖_p`; `h = ψ`: `P(P₁ψ) = φ` and `‖P₁ψ‖_∞ ≤ ‖ψ‖_∞`.
* `forall_eLpNorm_le_dualNorm_one_iff`, `…_two_iff`: `‖φ‖_{(H²)*} = ‖φ‖₂` (`⟨φ,φ⟩` and Cauchy–Schwarz), monotonicity in `p`, `exists_dualNorm_lt_eLpNorm`.
* `dualNorm_div_eLpNorm_one_one`: Lemma 6 with `q` and `4/q`.
* `questionAt_one`: `midBinom 1 = 4/π`, `midBinom 4 = 6`. `questionAt_two`: `midBinom 2 = 2`; both quotients are 1.

## Implementation notes
* `Sharpness`: `r = (1 - 1/q)⁻¹` in `ℝ≥0∞` gives `r = ∞` at `q = 1`, and the copied test function is stated for `ε ∈ [0,1)`; so the cases `q = 1` and `ε = 0` need no separate argument.
* The Fourier coefficients of `(1 - ε z)^{-ϱ}` come from Mathlib's binomial series, integrated term by term; only those of index `-1, 0, 1` are used. The coefficients of `z₂ k(z₁ conj z₂)` come from the change of variables `(s, u) ↦ (s + u, u)`.
* The uniqueness of Fourier coefficients is that of Tau Ceti (`Integrable.ae_eq_of_forall_mFourierCoeff_eq`, stated for `volume`, rewritten to `haarTorus`).
* `questionAt_two` and `forall_eLpNorm_le_dualNorm_two_iff` use the private lemma `‖φ‖_{(H²)*} = ‖φ‖₂`.
