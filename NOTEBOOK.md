# Notebook: A converse to the Schwarz lemma for planar harmonic maps (MR4198688)

O. F. Brevig, J. Ortega-Cerdà, K. Seip, J. Math. Anal. Appl. 497 (2021), 124908.

**Source.** The journal PDF. The TeX used for `fixed/` is arXiv 2011.10967v2; it has the same text and the same formulas, including the misprints below (words compared by a script, displays by eye); only the front matter differs.

## Mistakes and gaps in the paper
1. **p. 2, (3).** `π/(2·6^{1/4}) = 1.00364…`, so "1.0035…" should be "1.0036…" (`upperConst_mem_Ioo`).
2. **p. 4, after (7).** "The optimal `g` in (5), and equivalently any solution of (6), is of the form `az₁+bz₂`" is false for `p = 1`: for `φ = z₁` the function `g = (1+z₁)²/2` is extremal too (`exists_isExtremal_one_not_linear`). It is true for `1 < p < ∞` (`IsExtremal.ae_eq_linForm`), and for `p = 1` there is an extremal function of that form (`exists_isExtremal_linForm`). The paper uses only `p = 4`.
3. **p. 3, (5) ⟺ (6).** One needs `φ ≠ 0`, and for `p = 1` that `g ≠ 0` almost everywhere (true for `g ∈ H¹(𝕋²)`, `g ≢ 0`, but it needs an argument).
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

## Simplifications (the formal proof stays with the paper)
* The factor `(1+2x)⁷` in (20) is only there to have polynomials.
* `‖z₁+z₂‖_{(H^q)*} = 2/‖z₁+z₂‖_{H^q}` (quoted from [1, Lem. 5]) is a symmetrization in `z₁`, `z₂`; with `q = 1` it gives the value of the upper bound in Theorem 3 directly.
* The necessary condition `p ≤ 4/q` contains Theorem 3 (b) (`q = 1`): the same test function with an exponent `1-2/q`.

## Changes in the formalization
* Theorem 1, quoted from Kovalev and Yang, is proved: Hahn–Banach in `L¹(𝕋)` for the functions `ae^{iθ}+be^{-iθ}`, the odd part, and the Poisson integral.
* Lemma 4: the duality of the finite-dimensional spaces `H₁^p` is made explicit with the norming functions `|f|^{p-2}f` instead of the reflexivity.
* Lemma 7: that `-Σ₁/Σ₁'` is increasing is used in the same way as in the paper.
* The computer algebra in Lemma 8 is replaced by a computation checked by Lean.
* The inequality `‖φ_y‖₁ ≤ F̃(y)` of Kovalev and Yang, quoted in the remark of p. 8, is proved.

## The question at the end
It is not answered here. The cases `q = 1` (Theorem 3) and `q = 2` are `questionAt_one` and `questionAt_two`. A search of the literature (December 2026) did not find an answer for `1 < q < 2`; it was a short search.
