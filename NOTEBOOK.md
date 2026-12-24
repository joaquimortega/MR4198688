# Notebook: A converse to the Schwarz lemma for planar harmonic maps (MR4198688)

O. F. Brevig, J. Ortega-Cerdà, K. Seip, J. Math. Anal. Appl. 497 (2021), 124908.

**Source.** The journal PDF. The TeX used for `fixed/` is arXiv 2011.10967v2; it has the same text and the same formulas, including the misprints below (words compared by a script, displays by eye); only the front matter differs.

## Mistakes and gaps in the paper
1. **p. 2, (3).** `π/(2·6^{1/4}) = 1.00364…`, so "1.0035…" should be "1.0036…" (`upperConst_mem_Ioo`).
2. **p. 4, after (7).** "The optimal `g` in (5), and equivalently any solution of (6), is of the form `az₁+bz₂`" is false for `p = 1`: for `φ = z₁` the function `g = (1+z₁)²/2` is extremal too (`isExtremal_one_not_linear`). It is true for `1 < p < ∞` (`IsExtremal.ae_eq_linForm`), and for `p = 1` there is an extremal function of that form (`exists_isExtremal_linForm`). The paper uses only `p = 4`.
3. **p. 3, (5) ⟺ (6).** One needs `φ ≠ 0`. For `p = 1` the step "`|g|^{p-2}g = Cψ`" uses that `g ≠ 0` almost everywhere; this is true for `g ∈ H¹(𝕋²)`, `g ≢ 0`, and it is proved in `MemHardy.ae_ne_zero`.
4. **p. 3, (5).** That the supremum is attained is not proved. For `1 < p < ∞` it is a second application of the Hahn–Banach theorem (`exists_isExtremal`). For `p = 1` and linear `φ`, the only case that is used, it follows from the reduction to a space of dimension two.
5. **p. 5, (9).** In the middle term the exponent `2/p` should be `p/2`: `‖(1+x conj(z₁)z₂)²‖_{L^{p/2}}^{p/2}`.
6. **p. 6, proof of Lemma 6.** "Setting `x = 1`" in the derivatives needs a limit `x → 1⁻` if `p < 2`: the integrand has a negative power of a function that vanishes at `θ = π`. Since `|2cos θ+2x| ≤ 2|1+xe^{iθ}|`, it is bounded by `p·2^{p-1}`, and dominated convergence applies; on the side of the series, the terms are nonnegative.
7. **pp. 6–7, proof of Lemma 7.** `Σ₁` and `R` are defined for `0 < ξ ≤ 1` only ("on `0 ≤ y ≤ 1`" and "`0 ≤ ξ ≤ 1`" should exclude `0`).
8. **p. 8, (17).** The norms at the two ends are those of `H¹(𝕋²)`, not of `H²(𝕋²)`; as printed the right inequality is false (`F(1)/√2 < 1`).
9. **p. 8, (21).** The norms at the two ends are those of `(H⁴(𝕋²))*`, not of `H⁴(𝕋²)` (`‖φ₁‖_{H⁴} = 6^{1/4}`, `‖φ₁‖_{(H⁴)*} = 6^{3/4}/3`).
10. **p. 8, proof of Lemma 8.** The first 28 coefficients of `R₂` are not all positive: those of `1`, `x` and `x²` are zero, and those of `x³, …, x²⁷` are positive. The argument is not affected.
11. **p. 10.** "the necessary condition `p ≥ 4/q`" should be `p ≤ 4/q`.
12. **p. 3.** "so we refer to broadly to the monographs": one "to" too many.
13. **p. 1.** `Δ := ∂∂̄` is a quarter of the usual Laplacian; this does not matter for the equation `Δf = 0`.
14. **p. 3.** `P` is defined as the orthogonal projection of `L²(𝕋²)`, but it is applied to functions of `L^q(𝕋²)` that need not be in `L²(𝕋²)` (in the case that is used, `q = 4/3`). It must be read on the Fourier coefficients (`IsRieszProj`; for `L²` the two definitions agree, `isRieszProj_iff_orthogonal`).
15. **p. 4, display after (7).** If `P₁f = 0`, the last quotient is `0/0`; then `⟨f,φ⟩ = 0` and nothing is lost.
16. **p. 8, (20).** The two factors `(1+2x)⁷` should be `(1+2x)⁸`: with `8` the fourth powers are `P` and `Q`. The factors cancel, so nothing else changes.
17. **p. 9, end of the proof of (3).** What is computed is `‖φ₁‖_{(H⁴)*}/‖φ₁‖_{H¹}`, and the conclusion is about `‖φ₁‖_{(H¹)*}/‖φ₁‖_{H⁴}`. Lemma 4 says that the two suprema agree, not that the same function attains both. It does: for `x = 1` the extremal function in (19) is `φ₁` itself, so `‖φ₁‖_{(H¹)*} ≥ ⟨φ₁,φ₁⟩/‖φ₁‖_{H¹} = ‖φ₁‖_{(H⁴)*}‖φ₁‖_{H⁴}/‖φ₁‖_{H¹}`.
18. **p. 5, (10) for `x = 1`.** The binomial series is used on its circle of convergence; it needs a limit `x → 1⁻`.
19. **p. 9, (b).** The expansion is for finite `p`; the case `p = ∞` follows because the norms increase with `p`.

## Simplifications (the formal proof stays with the paper)
* `‖z₁+z₂‖_{(H^q)*} = 2/‖z₁+z₂‖_{H^q}` (quoted from [1, Lem. 5]) is a symmetrization in `z₁`, `z₂`; with `q = 1` it gives the value of the upper bound in Theorem 3 directly.
* The necessary condition `p ≤ 4/q` contains Theorem 3 (b) (`q = 1`): the same test function with an exponent `1-2/q`.

## Changes in the formalization
* Theorem 1, quoted from Kovalev and Yang, is proved: Hahn–Banach gives `ψ ∈ L^∞(𝕋²)` with `Pψ = φ`, and `f` is the Poisson integral of `F(e^{is}) = ∫ψ(e^{i(u+s)},e^{i(u-s)})e^{-iu}du/2π`.
* The upper bound in Theorem 3 is evaluated at `z₁+z₂` with `‖z₁+z₂‖_{(H¹)*} = 2/‖z₁+z₂‖_{H¹}` (see 17).
* Two inequalities from (10) replace the expansion `1+(p/4-1)ε²+O(ε⁴)` in the proof of (b); the expansion is proved too (`eLpNorm_testForm_isBigO`).
* Lemma 4: the duality of the finite-dimensional spaces `H₁^p` is made explicit with the norming functions `|f|^{p-2}f` instead of the reflexivity.
* Lemma 7: the paper proves that the function whose maximum is `5/768` is increasing on `(0,1]`; the formal proof only uses that its values on `(0,1)` are smaller than the value at `1`. The factors are compared one by one, as in the paper.
* The computer algebra in Lemma 8 (Maple and Mathematica in the paper) is replaced by a computation with integer coefficients checked by the Lean kernel.
* The inequality `‖φ_y‖₁ ≤ F̃(y)` of Kovalev and Yang, quoted in the remark of p. 8, is proved.

## The question at the end
It is not answered here. The cases `q = 1` (Theorem 3) and `q = 2` are `questionAt_one` and `questionAt_two`. A search of the literature (December 2026) did not find an answer for `1 < q < 2`; it was a short search.
