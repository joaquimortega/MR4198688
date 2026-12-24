# Formalization of Brevig, Ortega-Cerdà and Seip, *A converse to the Schwarz lemma for planar harmonic maps* (2021)

A Lean 4 / Mathlib formalization of

> O. F. Brevig, J. Ortega-Cerdà, K. Seip, *A converse to the Schwarz lemma for planar harmonic maps*, J. Math. Anal. Appl. **497** (2021), 124908. [doi:10.1016/j.jmaa.2020.124908](https://doi.org/10.1016/j.jmaa.2020.124908). arXiv:2011.10967. MR4198688.

The formalization was directed by one of the authors.

For a harmonic map `f` of the unit disc into itself with `f(0) = 0`, the paper studies which pairs `(α, β)` are the Wirtinger derivatives `(∂f(0), ∂̄f(0))`. By a theorem of Kovalev and Yang they are the pairs for which `αz₁ + βz₂` has norm at most 1 as a functional on `H¹(𝕋²)`. The main result compares this norm with the `H⁴` norm, with sharp constants:

`1 ≤ ‖φ‖_{(H¹)*} / ‖φ‖_{H⁴} ≤ π / (2·6^{1/4}) = 1.0036…`,  `φ = c₁z₁ + c₂z₂ ≠ 0`,

and this gives an explicit sufficient condition on `(α, β)`.

## What is proved

All the numbered results of the paper with complete proofs: no `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`, and **no hypothesis taken from the literature**. The names are in the namespace `SchwarzConverse`.

| Paper | Lean | File |
|---|---|---|
| Theorem 1 (Kovalev–Yang), quoted in the paper | `isWirtingerPair_iff` | `Harmonic.lean` |
| Theorem 2; (1) and (2) for `\|α\| = \|β\|`; the map `c Arg((i-z)/(i+z))` | `theorem2`, `conditions_iff_of_norm_eq`, `harmonicOnNhd_arg`, `mapsTo_arg_iff`, `two_div_pi_le_of_necessary`, `le_two_div_pi_of_sufficient` | `Harmonic.lean` |
| Theorem 3 (a), the case of equality `z₁ + z₂`, the constant | `theorem3`, `theorem3_a`, `theorem3_upper_eq`, `upperConst_mem_Ioo` | `Main.lean` |
| (22)–(23), the test function `ψ` of the proof of (b) | `dualNorm_testForm_le` | `TestFunction.lean` |
| Theorem 3 (b): the exponent 4 is optimal; the expansion of the norm | `theorem3_b`, `eLpNorm_testForm_isBigO` | `Sharpness.lean` |
| (4)–(6), (23): duality, extremal functions and the Riesz projection | `isLeast_dualNorm_one`, `exists_isExtremal`, `isExtremal_iff` | `Duality.lean` |
| (7) and the reduction to linear functions | `eLpNorm_homProj_le`, `mFourierCoeff_homProj`, `IsExtremal.ae_eq_linForm`, `exists_isExtremal_linForm` | `Linear.lean` |
| Lemmas 4 and 5, (19) | `strictMonoOn_yOf`, `bijOn_yOf`, `existsUnique_yOf_eq`, `isRieszProj_norm_sq_mul`, `dualNorm_four_yOf`, `lemma4`, `lemma4_exists_eq_iInf`, `lemma4_exists_eq_iSup` | `Flip.lean` |
| (9), (10), Lemma 6 | `eLpNorm_linForm_one_one`, `hasSum_choose_sq_mul_pow`, `hasSum_choose_sq`, `hasSum_choose_sq_mul` | `Binomial.lean` |
| Lemma 7, (17), the remark on the function of Kovalev and Yang | `lemma7`, `lemma7_strict`, `polyF_div_mem_Icc`, `eLpNorm_one_le_polyF`, `eLpNorm_one_le_kovalevYang`, `kovalevYang_le_polyF_iff`, `not_monotoneOn_kovalevYang` | `FirstFraction.lean` |
| Lemma 8 and the polynomials `R₁`, `R₂` | `lemma8`, `exists_polynomial_R₁`, `exists_polynomial_R₂` | `SecondFraction.lean` |
| (25) and the end of Section 3: `p ≤ 4/q`, the cases `q = 1, 2` of the question | `rieszProj_contractive_iff`, `exists_dualNorm_lt_eLpNorm`, `questionAt_one`, `questionAt_two` | `Sharpness.lean` |

**One statement of the paper is false as printed**: for `p = 1` the extremal functions need not be linear (`isExtremal_one_not_linear`). There is always a linear one (`exists_isExtremal_linForm`), and this is all that the paper needs. See [`NOTEBOOK.md`](NOTEBOOK.md).

**The open question.** The paper asks if `1 ≤ ‖φ‖_{(H^q)*} / ‖φ‖_{H^{4/q}} ≤ C_q` for `1 < q < 2`. In Lean it is the definition `QuestionAt q`; it is proved for `q = 1` and `q = 2`, as in the paper, and it is not used anywhere.

Not formalized: some remarks that the paper does not use, among them the theorem of Marzo and Seip (24), the constant `5/(3+2√6)`, and the existence of extremal functions in `H¹(𝕋²)` for polynomials that are not linear. The complete list is in [`blueprint/README.md`](blueprint/README.md).

## Statements

- The definitions are in [`SchwarzConverse/Defs.lean`](SchwarzConverse/Defs.lean).
- The torus is Mathlib's `UnitAddTorus (Fin 2)` with its Haar measure of mass 1; `linForm c₁ c₂` is `c₁z₁ + c₂z₂` on it.
- `H^p(𝕋²)` is the space of functions of `L^p` whose Fourier coefficients vanish outside `ℕ²` (`MemHardy`).
- `dualNorm p φ` is the norm of `f ↦ ⟨f, φ⟩` on `H^p(𝕋²)`, a supremum in `ℝ≥0∞`.
- The Riesz projection is read on the Fourier coefficients (`IsRieszProj`), so it applies to functions that are not in `L²`.

## Repository

| Path | Content |
|---|---|
| `SchwarzConverse/` | the formalization |
| `SchwarzConverseChallenge.lean`, `SchwarzConverseSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | design and proof documents |
| `reviews/` | independent reviews of the definitions, statements and proof documents |
| `NOTEBOOK.md` | errors, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (the TeX and the red-marked version are kept locally) |

## Checks

- [comparator](https://github.com/leanprover/comparator) checks the 68 main theorems. `SchwarzConverseChallenge.lean` states them with Mathlib only. See [`comparator/README.md`](comparator/README.md) and the log `comparator/last_run.log`.
- `lake build` gives no warning in `SchwarzConverse/` (Mathlib standard linter set) and `#lint` finds nothing. See [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).
- The axioms of all the theorems of `SchwarzConverse/` are `propext`, `Classical.choice` and `Quot.sound`.
- `SchwarzConverse/` has 16 files and about 6450 lines.

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`, AnalysisToolkit `v0.3.0` (a private library of the same author; Mathlib and Tau Ceti come through it).

```sh
lake exe cache get
lake build SchwarzConverse
```
