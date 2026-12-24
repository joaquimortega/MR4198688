# Review rv1: Defs, Torus, Fejer, Duality, `blueprint/A_torus_duality.md`, `blueprint/README.md`

Compared with Sections 1 and 2 of `literature/2021JMAA.pdf` up to (7), with (23), and, for the explicit functions of `Defs`, with (12), (20) and the final question.
Checks marked [Lean] were elaborated with `scripts/lbuild --file`; everything else is by hand, by `grep`, or by a short numerical script.

## Verdicts
| Module | Verdict |
|---|---|
| `Defs.lean` | accept (minor remarks) |
| `Torus.lean` | accept |
| `Fejer.lean` | accept |
| `Duality.lean` | accept after major 1; all statements are true as written |
| `A_torus_duality.md` | accept after the minor additions 5-11; I found no false step |
| `README.md` | accept after minor 12 |

No blocker. One major.

## Major
**1. `isExtremal_iff`, hypothesis `h1 : p = 1 → ∀ᵐ t, g t ≠ 0`.** The statement is true, but `h1` follows from `hg` and `hg0`: a function of `H¹(𝕋²)` that is not zero a.e. is nonzero a.e. The paper states (5) ⟺ (6) for all `1 ≤ p < ∞` without it, and `NOTEBOOK.md` no. 3 itself says that it holds automatically. So for `p = 1` the formal theorem is weaker than the paper, with a redundant hypothesis.
*Fix*: add to `Duality.lean` (or a new file)
`theorem MemHardy.ae_ne_zero (hp : 1 ≤ p) (hf : MemHardy p f) (h0 : ¬ f =ᵐ[haarTorus] 0) : ∀ᵐ t ∂haarTorus, f t ≠ 0`, and delete `h1`. Proof:
 (i) One variable: `u ∈ L¹(𝕋)`, `û(n) = 0` for `n < 0`, `u = 0` on a set of positive measure ⇒ `u = 0` a.e. Put `F(z) = ∑_{n≥0} û(n) zⁿ`; `F(r e(t))` is the Poisson mean of `u`, so its `L¹` norm is `≤ ‖u‖₁`, and it converges to `u` in `L¹`, hence a.e. along a sequence `r_n → 1`. As `log⁺|F| ≤ |F|`, `eqOn_zero_ball_of_tendsto_circleMap_of_circleAverage_posLog_le` (`TauCeti/Analysis/Complex/Radial/Uniqueness`, compiled) gives `F = 0`, so all `û(n) = 0`. (`TauCeti.HardySpace.ae_ne_zero`, `Analysis/Fourier/Hardy/BoundaryUniqueness`, compiled, is the same proof for `H²` only: a model, not directly usable for `H¹`.)
 (ii) Two variables: for `k ∈ ℤ` let `c_k(t₁) = ∫ f(t₀,t₁) e(-k t₀) dt₀`, in `L¹(𝕋)`, with `ĉ_k(m) = f̂(k,m)`. For `k < 0`, `c_k = 0` a.e.; for `k ≥ 0`, `c_k` has no negative coefficients. If `{f = 0}` has positive measure, there is a set `B` of positive measure of `t₁` whose slice `f(·,t₁)` vanishes on a set of positive measure. For a.e. `t₁ ∈ B`, (i) gives `f(·,t₁) = 0` a.e., so `c_k(t₁) = 0` for all `k`. By (i), `c_k = 0` a.e. for every `k`; so `f̂ = 0` and `f = 0` a.e.
*If the coordinator prefers to keep `h1`*: it must appear in "Not formalized" of the README, and the docstring must say that it is automatic. `h1` is used only in (→).

## Minor: statements
**2. `eLpNorm_homProj_le`: `hf` is redundant** [Lean]. In this Mathlib `eLpNorm` is `∞` for functions that are not a.e. strongly measurable, so if `MemLp f p` fails the right side is `∞`. *Fix*: drop `hf` (keep the present form as the private core).
**3. `dualNorm_le_eLpNorm`: `hψ` is redundant** [Lean], same reason. *Fix*: drop `hψ`.
**4. Other remarks on statements.**
 * `hardySubmodule`: the docstring says "closed subspace", but closedness is neither stated nor proved; and it is a `def` in a `public section` without `@[expose]`, so its body is not visible to other modules. *Fix*: docstring "as a subspace", and add `mem_hardySubmodule : f ∈ hardySubmodule p ↔ MemHardy p f`.
 * `exists_isExtremal_one_not_linear` is not an existential statement. *Fix*: `isExtremal_one_not_linear`.
 * Mathlib renamed `enorm` to `eNorm` in lemma names (2026-11-06). *Fix*, optional: `eNorm_pairing_le`, `exists_strongDual_eNorm_eq`.
 * `enorm_pairing_le`: `p ≠ 0` is enough (it is false only for `p = 0`). Optional.
 * The paper says "any solution of (6) is of the form `az₁+bz₂`". This is `isExtremal_iff` with `IsExtremal.ae_eq_linForm`, for `1 < p`; it is nowhere stated. Optional corollary.

## Minor: written proofs and library names
**5. A3, `exists_isExtremal`: the lemma exists.** `Submodule.exists_dual_eq_infDist` (`TauCeti/Analysis/Normed/Module/Annihilator`, compiled): for a subspace `S` and `x` there is `f` with `f = 0` on `S`, `‖f‖ ≤ 1`, `f x = infDist x S`; `S` need not be closed, no quotient is needed. `‖Λ‖ ≤ 1` suffices: `‖g‖_p ≤ 1` and `⟨g,φ⟩ = ‖ψ‖_q = ‖φ‖_{(H^p)*} > 0` give `g ≠ 0` and equality. *Fix*: replace "`exists_dual_vector`-type lemma in the quotient, or …" by this name.
**6. Two instances that Lean does not find** [Lean].
 * `haarTorus.IsNegInvariant` fails with `inferInstance`, also after unfolding; the term `Measure.pi.isNegInvariant _` works. It is needed for `t ↦ s - t` in A2, step 1.
 * `NoAtoms haarAddCircle` fails. `NoAtoms` is now a statement about atoms as sets, not points; the class for points is `NullSingletonClass`. `measure_singleton x` works for `haarAddCircle`. A1, `ae_linForm_ne_zero`, should cite `measure_singleton` and `injective_toCircle`, not "no atoms".
**7. `Lp.dualEquiv`.** Full name `MeasureTheory.Lp.dualEquiv 𝕜 μ p q (hq : q ≠ ∞) : Lp 𝕜 p μ ≃ₗᵢ[𝕜] StrongDual 𝕜 (Lp 𝕜 q μ)`; it represents the dual of the **second** exponent. For the dual of `L^p` use `dualEquiv ℂ haarTorus q p hp`; the instance `q.HolderConjugate p` is found [Lean], `Fact (1 ≤ p)` and `Fact (1 ≤ q)` must be supplied. It pairs without conjugation, so `ψ = conj h`.
**8. Fejér kernel.** `TauCeti/Analysis/Fourier/Fejer` is not compiled, as the document says; its dependency `Analysis/SpecialFunctions/Trigonometric/SineRatio` is missing too, so two modules have to be built (`scripts/build_tauceti_module`), or the kernel defined here. Also usable: `MR2993031/NehariPolydisc/{Approximation,HardyIdentification}.lean` have a product kernel `∏|1+z_i|^{2N}/binom(2N,N)` on the torus with contraction and convergence of its means in `L^q`, `q < ∞`. *Fix*: cite it, to be copied with a provenance line.
**9. A3, `eLpNorm_homProj_le`, `p = ∞`.** `TauCeti.eLpNorm_integral_le_lintegral_eLpNorm` includes `p = ∞` only for `F` continuous in the first variable, so it does not apply. The Fubini argument of the document is right; say that the general lemma cannot be used.
**10. A3, `isExtremal_iff` (→).** Equality in Young: `Real.young_inequality_eq_iff_of_nonneg`, or `ENNReal.young_inequality_eq_iff` (Mathlib, `Analysis/MeanInequalities`). The exponent `q` must be built from the real `p`: the instance `HolderConjugate p (conjExponent p)` is found once `Fact (1 ≤ p)` is available [Lean]; the cases `p = 1` (`q = ∞`) and `p > 1` are separate.
**11. Small gaps.**
 * A2, `pairing_eq_of_isRieszProj`: the last step needs the bound for `φ` as well, `|⟨f-h,φ⟩| ≤ ε‖φ‖_q`; this is why `hφ` is a hypothesis.
 * A3, `exists_isRieszProj_eLpNorm_eq`: say that `φ̂(α) = 0` for `α ≱ 0` because `φ` is an analytic polynomial (second half of `IsRieszProj`).
 * A3, `MemHardy.homProj_ae_eq`: uniqueness needs `homProj f` integrable: `eLpNorm_homProj_le` with `p = 1`, and measurability from Fubini.

## README and notebook
**12. README, "Not formalized".** If `h1` stays, add it. The first line, that the TeX has the same formulas, agrees with the ones that I looked at: `1.0035`, the exponent `2/p` in (9), `H²` in (17), `p ≥ 4/q`.
**13. Errata missing in `NOTEBOOK.md` (Section 2).**
 * `P` is defined as the projection from `L²` to `H²`, but it is applied to `ψ ∈ L^q` and to `|g|^{p-2}g ∈ L^q`, which need not be in `L²` if `p > 2` (the case that is used is `p = 4`, `q = 4/3`). It must be read on Fourier coefficients, as `IsRieszProj` does.
 * In the display after (7) the last quotient is `0/0` if `P₁f = 0`; then `⟨f,φ⟩ = 0` and nothing is lost.
**14. Existing errata of this part (nos. 2, 3, 4, 12, 13) are correct.** For no. 2, numerically `‖(1+z₁)²/2‖₁ = 1`, `⟨g,z₁⟩ = 1` and `g/|g| = z₁`. No. 1: `π/(2·6^{1/4}) = 1.003649…`. No. 3 must change if major 1 is done.
**15. (5) for `p = 1` and general `φ`.** The paper asserts that the supremum is attained for `1 ≤ p < ∞`; the scaffold proves `1 < p < ∞`, and all `p` for linear `φ`. The README and no. 4 say so. The proof that I know for `p = 1` needs the boundary values of `H¹` of the bidisc (F. and M. Riesz on `𝕋²`). Acceptable as documented.

## What was checked without findings
* **`Defs`.** `mFourierCoeff f α` is by `rfl` the integral of `z^{-α} f` for `haarTorus`, and equals `∫ f conj(z^α)` [Lean]; the file-local measure of Mathlib causes no mismatch. `linForm`, `MemHardy`, `pairing`, `IsAnalyticPoly`, `IsRieszProj`, `IsExtremal` and `homProj` say what the paper says. `midBinom`, `yOf`, `polyF` (`c = 5/768`), `polyP`, `polyQ` and `QuestionAt` agree with the print.
* **Junk values.** `dualNorm`: `f = 0` gives `0/0 = 0`; for `p ≥ 1` a function in `H^p` that is not zero a.e. has a finite nonzero norm, so `x/0` with `x ≠ 0` and `x/∞` do not occur. `dualNorm p 0 = 0` [Lean]. `enorm_pairing_le` holds for arbitrary `φ`, also if `dualNorm = ∞` or the pairing is not integrable (complete proof in Lean, not kept). In `isExtremal_iff`, `0^(p-2)` is always multiplied by `g t = 0`. In `dualNorm_linForm`, `(a,b) = 0` contributes 0.
* **`p = 1`, `p = ∞`, conjugate exponents.** `[p.HolderConjugate q]` gives `1 ≤ p, q` and contains `(1,∞)` (instance found [Lean]), so `isLeast_dualNorm_one` is the case `p = 1` of the two general theorems. `p ≠ ∞` is where the paper has it. `exists_strongDual_enorm_eq`, `eLpNorm_homProj_le`, `dualNorm_linForm` and `exists_isExtremal_linForm` are true for `p = ∞`. In `isExtremal_iff`, `φ ≠ 0` is needed in (→).
* **Proofs.** `measurePreserving_sub` follows the document in three lines [Lean]; `homProj` fixes linear functions [Lean]. The arguments for `IsExtremal.ae_eq_linForm` and for the counterexample at `p = 1` are complete.
* **Names.** These exist: `measurePreserving_finTwoArrow`, `measurePreserving_sub_prod`, `mFourier_single`, `AddCircle.fourier_one`, `eLpNorm_congr_norm_ae`, `eLpNorm_comp_measurePreserving`, `eLpNorm_eq_zero_iff`, `span_mFourierLp_closure_eq_top`, `orthonormal_mFourier`, `exists_extension_norm_eq`, `LinearMap.mkContinuous`, `TauCeti.UnitAddTorus.mFourierCoeff_sum_mFourier_smul`, `MeasureTheory.Integrable.ae_eq_of_forall_mFourierCoeff_eq` (for `volume`), `TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle`, `TauCeti.eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top`.
* **Compiled Tau Ceti modules**: `Analysis/Fourier/Torus/{FourierCoeff,Uniqueness}`, `MeasureTheory/Measure/Haar/UnitAddTorus`, `MeasureTheory/Integral/MinkowskiIntegral`, `MeasureTheory/Function/Lp/Dual`, `Analysis/Normed/Module/Annihilator`, `Analysis/Complex/Radial/Uniqueness`, `Analysis/Fourier/Hardy/BoundaryUniqueness`. Not compiled: `Analysis/Fourier/Fejer`, `Analysis/SpecialFunctions/Trigonometric/SineRatio`.
* **Interfaces.** I found no duplicates between these four modules and the statements of `Flip`, `Binomial` and `Harmonic`. The import graph in the README agrees with the files.
