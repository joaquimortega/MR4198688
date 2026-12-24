# Referee report rv3: Main, Sharpness, Harmonic, documents D and E, NOTEBOOK

Read: the whole PDF (p. 8 also as an image, because the text layer loses overlines and primes) and the TeX; the modules `Main`, `Sharpness`, `Harmonic` and `Defs`; the documents D and E; the statements of the other modules as far as D and E use them.

## Verdicts
| Part | Verdict |
|---|---|
| `Main.lean` | Statements accepted. Document D1: one numerical proof fails as written (finding 1). |
| `Sharpness.lean` | Statements accepted. Document D2 correct, with small gaps (4, 5). One claim of the paper has no counterpart (3). |
| `Harmonic.lean` | Statements accepted. Document E correct; the direct proof of Theorem 1 is right, with one technical gap (6). |
| `NOTEBOOK.md` | The 13 errata are all real and the corrections are right. One misprint is missing and a remark of the notebook repeats it (2); some unclear steps are missing (8). |

No blocker. Majors: 1, 2, 3. No statement in these three modules has to change.

## Findings

### 1. `upperConst_mem_Ioo` (D1): major, the written proof fails
The statement is true (`π/(2·6^{1/4}) = 1.0036495`). The document uses `1.565⁴ < 6`, which only gives `π/(2·6^{1/4}) < π/3.13 = 1.0037037`, and that is **larger** than `1.0037`. The upper bound needs `6^{1/4} > 1.565006`.
**Fix:** replace `1.565⁴ < 6` by `1.56505⁴ < 6`. Checked in Lean: `norm_num` proves `1.56505⁴ < 6 < 1.5651⁴`; `Real.pi_lt_d4` gives `π/(2·1.56505) < 1.0037` and `Real.pi_gt_d4` gives `1.0036 < π/(2·1.5651)`.

### 2. NOTEBOOK, (20) on p. 8: major, erratum missing and notebook text wrong
The factor `(1+2x)⁷` on the left of (20) should be `(1+2x)⁸`. With `7`, the fourth power of the denominator is `(1+2x)²⁸F⁴`, not the printed `(1+2x)³²F⁴ = Q`, and that of the numerator is `(1+2x)²⁴(1+4x+x²)³`, not `P`. With `8` both agree. The quotient is right in both cases because the factor cancels, so the argument is not affected.
The notebook says that the factor `(1+2x)⁷` "is only there to have polynomials"; `(1+2x)⁷F(y(x))` is not a polynomial (`y⁸` has the denominator `(1+2x)⁸`).
**Fix:** add the erratum "p. 8, (20): the two factors `(1+2x)⁷` should be `(1+2x)⁸`; they cancel", and write `(1+2x)⁸` in the simplification. The Lean definitions `polyP`, `polyQ` are correct.

### 3. The expansion of `‖φ‖_{H^p}` on p. 9: major, a claim neither formalized nor listed
The paper states `‖-εz₁+(1-ε²)z₂‖_{H^p} = 1+(p/4-1)ε²+O(ε⁴)`. The formalization goes around it with the inequality from two terms of (10), which is a good proof, but the claim is then missing and `blueprint/README.md` does not say so. It is true: for `p = 3, 5, 9` the quotient (difference)/`ε⁴` tends to `0.234, -1.172, -11.1`.
**Fix:** either list it under "Not formalized", or add (this elaborates)
```lean
theorem eLpNorm_testForm_isBigO {p : ℝ} (hp : 1 ≤ p) : (fun ε : ℝ ↦
    (eLpNorm (linForm (-ε) (1 - ε ^ 2 : ℝ)) (.ofReal p) haarTorus).toReal -
      (1 + (p / 4 - 1) * ε ^ 2)) =O[𝓝 0] fun ε ↦ ε ^ 4
```

### 4. `rieszProj_contractive_iff` (D2): minor, missing lemma
Both directions use `homProj h ∈ L^∞`. `eLpNorm_homProj_le` bounds only the norm; the measurability of `homProj h` is stated nowhere. In (←) it can be taken from `IsRieszProj.integrable_left`, but in (→) it has to be proved, both for the hypothesis `IsRieszProj (homProj ψ) φ` and for the bound.
**Fix:** add `MemLp.homProj (hp : 1 ≤ p) (hf : MemLp f p haarTorus) : MemLp (homProj f) p haarTorus` to `Duality` (`AEStronglyMeasurable.integral_prod_right'`).

### 5. `dualNorm_testForm_le` (D2): minor, details for a literal implementer
* Say why the coefficients can be read off the series: `∑|binom(B,k)|ε^k < ∞`, so it converges uniformly.
* `testFun` and its lemmas in MR3858278 are `private`, live on `𝕋`, and assume `0 < ε < 1`. They have to be copied, with `ϱ = -B = 2/q-1`; one needs a lemma for `z₂k(z₁conj z₂)` on `𝕋²` (coefficient `k̂(α₀)` if `α₀+α₁ = 1`, otherwise 0); and `ε = 0` is a separate trivial case.
* Split `q = 1` (`r = ∞`) and `q > 1`.

### 6. `isWirtingerPair_iff` (E), direction (←): minor, two technical gaps
* The Mathlib lemmas on `circleAverage` need a function on `ℂ` with `CircleIntegrable`, and `F` lives on `UnitAddCircle`. The document does not say how to pass from one to the other. **Fix:** name the bridge, `AddCircle.integral_haarAddCircle_comp_toCircle` (`TauCeti.MeasureTheory.Integral.Circle.Haar`, compiled), and the extension `Φ(z) = F(arg z/2π)` with its circle integrability; or differentiate under the integral sign directly on `UnitAddCircle`.
* Say that `Λ` is well defined: `Λ(v) = v̂(1)conj α+v̂(-1)conj β`, restricted to `V`.
* The lower bound of the kernel is `le_re_herglotzRieszKernel` (Mathlib).
* Optional shorter way: `exists_isRieszProj_eLpNorm_eq` with `p = 1` already gives `ψ ∈ L^∞(𝕋²)`, `‖ψ‖_∞ ≤ 1`, `Pψ = φ`. Then `F(s) = ∫ψ(u+s,u-s)e(-u)du` has `|F| ≤ 1`, `F̂(1) = α`, `F̂(-1) = β`, `F̂(0) = 0`. This avoids a second Hahn–Banach argument and the odd part.

### 7. Small points in the documents: minor
* E: "`HarmonicOnNhd` (real differentiable functions with zero Laplacian)": Mathlib asks `C²` and zero Laplacian near each point.
* E, `le_two_div_pi_of_sufficient`: mention `K < 0`, where the hypothesis is empty and the conclusion trivial.
* D1, `theorem3_upper_eq` is the case `q = 1` of `dualNorm_linForm_one_one`, and the same symmetrization is written twice. Move `dualNorm_linForm_one_one` to `Main` (or `Flip`) and use it.
* D1, `theorem3_upper_eq` does not follow the paper, which goes through `‖φ₁‖_{(H⁴)*}/‖φ₁‖₁`. The reason should be written: see 8, first item.
* D1: (21) is in `ℝ≥0∞` and (17) in `ℝ` with `toReal`. Harmless, but say that `0 < ‖φ_y‖₁ < ∞` is used to convert.
* README, claims of the paper that are neither formalized nor listed, besides finding 3: `H¹(𝕋²)` is not reflexive (p. 4, a side remark); `P₁L^∞(𝕋²)` is the set of all bounded functions with spectrum on `α₁+α₂ = 1` (p. 10; `mFourierCoeff_homProj` gives one inclusion). The second is easy (uniqueness of the coefficients); this elaborates:
```lean
theorem exists_homProj_ae_eq_iff {f : UnitAddTorus (Fin 2) → ℂ} (hf : MemLp f ∞ haarTorus) :
    (∃ h, MemLp h ∞ haarTorus ∧ homProj h =ᵐ[haarTorus] f) ↔
      ∀ α : Fin 2 → ℤ, α 0 + α 1 ≠ 1 → mFourierCoeff f α = 0
```

### 8. NOTEBOOK, unclear steps of the paper that are missing: minor
* **p. 9, "Hence `‖φ₁‖_{(H¹)*}/‖φ₁‖_{H⁴} = π/(2·6^{1/4})`".** What was computed is `‖φ₁‖_{(H⁴)*}/‖φ₁‖_{H¹}`. Lemma 4 says that the two suprema agree, not that the same function attains both. The missing step: for `x = 1` the extremal function of `φ₁` in (19) is `g = z₁+z₂ = φ₁`, so `‖φ₁‖_{(H¹)*} ≥ ⟨φ₁,φ₁⟩/‖φ₁‖₁ = M‖φ₁‖₄`. Part (a) alone needs only that the supremum is attained.
* **p. 3, `Pψ = φ`.** `P` is defined there on `L²`, but `ψ ∈ L^q` with `q < 2` if `p > 2` (`q = 4/3` in the case `p = 4` that is used). `P` has to be read through the Fourier coefficients, as `IsRieszProj` does.
* **p. 5, (10) at `x = 1`.** The binomial series is used on its circle of convergence; it needs `∑|binom(p/2,j)| < ∞` or a limit. Erratum 6 mentions only the derivatives.
* **p. 9, (b).** The expansion is for finite `p`; `p = ∞` follows because the norms increase with `p`.
* **p. 4.** The quotient with `‖P₁f‖` in the denominator needs `P₁f ≠ 0` (trivial).

## Errata of the notebook, checked against the PDF
All confirmed, with the page numbers.
1 `1.0036495…`. 2 `‖g‖₁ = ⟨g,z₁⟩ = 1`. 3, 4 correct. 5 the exponent is `p/2`. 6 the bound `p·2^{p-1}` is right for `p ≥ 1`. 7 correct. 8 `F(1)/√2 = 0.902 < 1`. 9 correct; as printed the right inequality of (21) is true (`6^{1/4} > 6^{3/4}/3`) but too weak for the proof. 10 exact arithmetic: coefficients of `1, x, x²` zero, `x³,…,x²⁷` positive, `x²⁸,…,x⁴⁸` negative, `R₂(1) > 0`; also `R₁` is a polynomial of degree 46 with positive coefficients. 11 correct, see the numerics. 12, 13 correct.
Also recomputed and correct in the paper: (13), (14), `5/768`, the formula for `Σ₁''Σ₁-Σ₁'²`, (19), the expansion of `ψ`, `0.6329…`.

## What was checked
**Statements, extreme cases.**
* `rieszProj_contractive_iff`, `forall_eLpNorm_le_dualNorm_one_iff`, `…_two_iff`: `p = 0` has norm 0, and the statement is true; `0 < p < 1`: the norms increase with `p` on a probability space (`eLpNorm_le_eLpNorm_of_exponent_le` has no lower bound on `p`); `p = ∞`: covered by `exists_dualNorm_lt_eLpNorm` through a finite `p'`. `c₁ = c₂ = 0`: `0 ≤ 0`. The first one is not vacuous: `P(P₁h)` always exists, it is linear.
* `dualNorm_linForm_one_one` at `q = ∞`: `1 = 2/2`. `theorem2` at `α = β = 0`: true. `mapsTo_arg_iff`: `|Arg| < π/2` is not attained, so `|c| = 2/π` is allowed. `theorem3_a` with `K : ℝ≥0∞` is right.
* `questionAt_one`: `2·(π/4)·6^{-1/4}` is the constant of (3); `questionAt_two`: the bound is 1. Lean reads the exponents as `(-1)/q` and `(-q)/4`, as intended.
* `dz`, `dbar` have the factor `1/2` and the signs of the paper.

**Numerics** (4096 points on the circle).
* `dualNorm_testForm_le`: equality up to `10⁻¹⁵` for `q = 1, 1.2, 1.5, 2, 3, 7`, `ε ≤ 0.99`; the two coefficients agree for `q = 1, 1.3, 2, 5`.
* `exists_dualNorm_lt_eLpNorm`: the inequality fails for `p = 4/q+0.05` and `4/q+0.3`, `q = 1, 1.2, 1.5, 1.8, 2`.
* `‖z₁+z₂‖_{(H^q)*}‖z₁+z₂‖_q = 2` for the same `q`. The two inequalities of the question hold for `φ_y` on a grid for these `q`, up to quadrature error.
* Theorem 1: for five pairs `(α, β)` the smallest sup norm of a function on `𝕋` with coefficients `α, β, 0` at `1, -1, 0` (a linear program) agrees with `‖φ‖_{(H¹)*}` within the error of the discretization (0.4 %).

**Proofs.** Followed step by step: D1, D2 (the derivative at `u = 0` gives `p ≤ 4/q`), E (both directions of Theorem 1, including `|f| ≤ 1-δ`, the `Arg` function, the constants).

**Names.** The Mathlib, Tau Ceti and MR3858278 names in D and E exist. The `Wirtinger.Basic` lemmas of the toolkit give the derivatives (`dz_eq_deriv`, `dbar_conj`, `dz_conj`); `s ↦ 2s` is `Measure.measurePreserving_zsmul`.

**Not checked:** the statements quoted from the references [1], [2], [5], [6] in the originals (among them `5/(3+2√6)` as a consequence of [5, Thm. 1.2]).
