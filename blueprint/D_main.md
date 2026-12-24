# D. Theorem 3 and its sharpness

## D1 `Main.lean`
* `dualNorm_four_div_mem_Icc` (21): `y = y(x)` (`bijOn_yOf`); by (19), `(‖φ_y‖_{(H⁴)*}/F(y))⁴ = P(x)/Q(x)`; `lemma8`; fourth roots. (The paper prints `‖φ₀‖_{H⁴}`, `‖φ₁‖_{H⁴}` at the ends; they are the norms of `(H⁴)*`.)
* `theorem3` (paper): Lemma 4; for `0 ≤ y ≤ 1`, `‖φ_y‖_{(H⁴)*}/‖φ_y‖₁ = (‖φ_y‖_{(H⁴)*}/F(y))(F(y)/‖φ_y‖₁)`, (21) and (17). At `y = 0`: `1/1`. At `y = 1` (`x = 1`): `(6^{3/4}/3)/(4/π) = π6^{3/4}/12 = π/(2·6^{1/4})`.
* `theorem3_upper_eq`: `‖z₁+z₂‖_{(H¹)*} = 2/(4/π)`: `|a+b|·‖z₁+z₂‖₁/2 = ‖((a+b)/2)(z₁+z₂)‖₁ ≤ ½(‖az₁+bz₂‖₁+‖bz₁+az₂‖₁) = ‖az₁+bz₂‖₁`, and equality for `a = b`. `‖z₁+z₂‖₄ = 6^{1/4}`.
* `theorem3_a`: from it. `upperConst_mem_Ioo`: `6 < 1.5651⁴`, `1.565⁴ < 6`, and bounds of `π`.

## D2 `Sharpness.lean`
* `dualNorm_testForm_le`. With `w = z₁conj z₂`, `B = 1-2/q ∈ [-1,1)`, `ψ = z₂(1-εw)(1-ε conj w)^B`. For `q = 1` this is `z₂(1-εw)²/|1-εw|²`, the function of the paper; the general form adapts it as the paper indicates (it is the function of [2, Theorem 9]; see `testFun`, `fourierCoeff_testFun` in `../MR3858278/ContractiveHardy/Riesz/Contractive.lean`). `(1-ε conj w)^B = ∑binom(B,k)(-ε)^k conj w^k`, `z₂conj w^k = z₁^{-k}z₂^{1+k}`, `z₂w conj w^k = z₁^{1-k}z₂^k`. The exponents in the quadrant: `z₂` with coefficient `1+(-ε)(-ε)B = 1+Bε²` and `z₁` with `-ε`. `1/q+1/r = 1`; `|ψ| = |1-εw|^{1+B} = |1-εw|^{2/r}`, so `‖ψ‖_r^r = ∫|1-εw|² = 1+ε²` (`q = 1`: `|ψ| = 1`, `r = ∞`). `dualNorm_le_eLpNorm`.
* `exists_dualNorm_lt_eLpNorm`. `p' = min(p, …)` finite: it is enough for a finite `p > 4/q ≥ 2` (norms increase with `p`). `a = 2/q-1 ∈ [0,1]`, `u = ε²` small, `A = 1-au > 0`, `δ = ε/A ≤ 1`. `‖-εz₁+Az₂‖_p^p = A^p‖z₁+δz₂‖_p^p ≥ A^p(1+(p²/4)δ²) ≥ A^p(1+(p²/4)u)` ((10), two terms). If the inequality `‖φ‖_p ≤ ‖φ‖_{(H^q)*}` were true for all `ε`: `(1-au)^p(1+p²u/4) ≤ (1+u)^{p(1-1/q)}` for small `u > 0`; derivatives at 0: `-ap+p²/4 ≤ p(1-1/q)`, `p ≤ 4(1-1/q+2/q-1) = 4/q`.
* `theorem3_b`: `q = 1`.
* `rieszProj_contractive_iff`. (←) `g` is linear a.e. (`mFourierCoeff_homProj`, uniqueness), `‖g‖_p ≤ ‖g‖₄ ≤ ‖g‖_{(H¹)*} ≤ ‖f‖_∞` (`theorem3`, `dualNorm_le_eLpNorm`). (→) `p > 4`: `φ` from `theorem3_b`, `ψ` from `exists_isRieszProj_eLpNorm_eq` with `‖ψ‖_∞ = ‖φ‖_{(H¹)*} < ‖φ‖_p`; `h = ψ`: `P(P₁ψ) = φ` and `‖P₁ψ‖_∞ ≤ ‖ψ‖_∞`.
* `forall_eLpNorm_le_dualNorm_one_iff`, `…_two_iff`: `‖φ‖_{(H²)*} = ‖φ‖₂` (`⟨φ,φ⟩` and Cauchy–Schwarz), monotonicity in `p`, `exists_dualNorm_lt_eLpNorm`.
* `dualNorm_linForm_one_one`: the symmetrization of `theorem3_upper_eq` for all `q`. `dualNorm_div_eLpNorm_one_one`: Lemma 6 with `q` and `4/q`.
* `questionAt_one`: `midBinom 1 = 4/π`, `midBinom 4 = 6`. `questionAt_two`: `midBinom 2 = 2`; both quotients are 1.
