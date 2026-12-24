# Quality pass (Tau Ceti filters)

One pass (2026-12-24) by two agents that had not written the proofs, one for the lower modules (`Torus`, `Fejer`, `Vanishing`, `Duality`, `Linear`) and one for the others, following `GUIDE_quality.md`. `Defs.lean` and the statements of the tag `scaffold-reviewed` were not changed.

## Mechanical checks on the final tree
* `scripts/lbuild SchwarzConverse`: success, no warning (Mathlib standard linter set). The challenge and solution files build too.
* `#lint in SchwarzConverse` (14 linters): 408 declarations plus 236 generated ones, no error.
* Axioms of all the theorems of `SchwarzConverse/` (553, private and generated ones included): `propext`, `Classical.choice`, `Quot.sound` only.
* `python3 scripts/check_statements.py scaffold-reviewed .`: no statement changed.
* `scripts/check_constants.sh`: the 137 constants of `SchwarzConverseChallenge.lean` (68 main theorems) are equal to those of the project.
* `scripts/check_binders.py SchwarzConverse`: nothing to review. `NatBinders`: only indices of series and of coefficients.
* No `sorry`, `axiom`, `native_decide` or `set_option` in `SchwarzConverse/`. 16 files, 6454 lines.
* `scripts/KernelProfile.lean SchwarzConverse TauCeti` (before the pass): 776 constants in 9.5 s, no proof that is expensive for the kernel.

## Q1. Library duplicates: changed
* From Mathlib: `AddCircle.fourierCoeff_fourier`, `IsCompact.sInf_mem`, `IsCompact.sSup_mem`, Hölder for the pairing.
* From Tau Ceti: `UnitAddTorus.mFourierCoeff_sum` and its neighbours for characters, uniqueness of the Fourier coefficients on the circle and on the torus, `Continuous.integrable_of_compactSpace`, the facts on the Poisson kernel.

Left:
* The product formula for `Ring.choose` (`choose_eq_prod`): not found in Mathlib.
* The Fejér kernel on the torus: the Tau Ceti module `Analysis/Fourier/Fejer` is not compiled in the store.
* The `L¹` convergence of the Poisson means: not found (Tau Ceti has boundary convergence for real data).
* The Cauchy integral in `HarmonicExtension`: Mathlib and Tau Ceti have the derivative of the Herglotz–Riesz integral for circle averages of functions on `ℂ`; our functions live on `UnitAddCircle`. It was not tried.

## Q2. Project duplicates: changed
* New module `Basic.lean`, between `Defs` and `Torus`, with the facts on Fourier coefficients, pairings and `toCircle` that several modules proved privately; five more lemmas on `linForm` in `Torus`.
* `midBinom_pos` and `eLpNorm_linForm_one_one_eq` moved to `Binomial`; `yOf_zero`, `yOf_one`, `continuousOn_yOf` public in `Flip`; `dualNorm_ne_zero` in `Duality`.
* New modules `HarmonicExtension.lean` (from `Harmonic`) and `TestFunction.lean` (from `Sharpness`).
* No name is declared twice. No unused new declaration was found by a text search.

## Q3. Hypotheses and imports: changed
Five imports that were not needed are removed. The imports were tried one by one only in `Flip`, `Harmonic`, `HarmonicExtension` and `TestFunction`. The linter finds no unused argument; it was not checked systematically whether hypotheses can be weakened.

## Q4. Proofs: changed
No declaration has more than 60 lines (before: about a dozen had more).
* `Binomial`: the differentiation term by term is a lemma. `Flip`: the two proofs that the bounds are attained share `isCompact_image_ratio`. `Harmonic`: the two Fourier coefficients are one lemma and its conjugate. `Sharpness`: the two long proofs are split.
* `Duality`: the Hahn–Banach step of `exists_isExtremal`, the two directions of `isExtremal_iff` and the case of equality in Hölder's inequality are lemmas. `Linear`: the norm of the counterexample is a lemma. `Vanishing`: the two long proofs are split.
* The proofs inside `hardySubmodule` use only Mathlib and `MemHardy`.

## Q5. Names and docstrings: changed
Every declaration has a docstring, private ones included. `enorm_pairing_linForm_le` is now `eNorm_pairing_linForm_le`. `SecondFraction` keeps private `lemma`s and public `theorem`s, as in the tag.

## Q6. Blueprint: changed
The documents A–E and the README describe the final proofs. The largest change is C1: the proof needs `G(ξ) < G(1) = 5/768` and not that `G` is increasing.
