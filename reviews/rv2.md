# Review rv2: `Binomial`, `Flip`, `FirstFraction`, `SecondFraction`; `B_lemmas.md`, `C_fractions.md`

Compared with the PDF: Lemmas 4–8, (8)–(20), the remark after Lemma 7.

## Verdicts
| Module | Statements | Document |
|---|---|---|
| `Binomial` (Lemma 6) | accept | accept, minor findings 2, 3 |
| `Flip` (Lemmas 4, 5, (19)) | accept | accept, minor findings 4, 5, 6 |
| `FirstFraction` (Lemma 7, (17), remark) | accept | accept, minor finding 7 |
| `SecondFraction` (Lemma 8) | accept | accept, minor finding 8; complete Lean proof attached |

No blocker. No major. All the statements are true as written in Lean and agree with the paper (with the errata of `NOTEBOOK.md`).

## Findings
1. **`NOTEBOOK.md`, (20), minor (erratum missing, and one wrong sentence).** The factor `(1+2x)⁷` in the first fraction of (20) should be `(1+2x)⁸`. With 8: `((1+2x)⁸‖φ_y‖)⁴ = (1+2x)³²(1+4x+x²)³/(1+2x)⁴ = P` and `((1+2x)⁸F)⁴ = (1+2x)³²F⁴ = Q`. With the printed 7 the numerator and the denominator are `P/(1+2x)⁴` and `Q/(1+2x)⁴`; the quotient is the same, so nothing else changes. Also `(1+2x)⁷F(y(x))` is not a polynomial, `(1+2x)⁸F(y(x))` is.
   Fix: add the erratum "p. 8, (20): `(1+2x)⁷` should be `(1+2x)⁸`, twice; harmless", correct the first item of "Simplifications", and change it in `fixed/`. `Defs.lean` and `C2` are right.
2. **`hasSum_choose_sq_mul_pow`, `eLpNorm_linForm_one_one`, `hasSum_choose_sq`, minor.** `1 ≤ p` can be `0 < p`: the written proofs use only `|1+xw|^p ≤ 2^p` and `(p+1)/2 > 0` (checked numerically for `p = 1/4, 1/2`). `1 ≤ p` is the hypothesis of the paper; it is needed by the written proof only in `hasSum_choose_sq_mul` (`|1+xe^{iθ}|^{p-1} ≤ 2^{p-1}`). Optional change `(hp : 0 < p)` in the three.
3. **`B1`, `hasSum_choose_sq_mul`, minor.** The majorant for the term by term derivative is not written. Add: on `(0,r)`, `r < 1`, `|2j b_j²x^{2j-1}| ≤ 2j b_j² r^{2j-1}`, summable because `(b_j²)` is bounded (it is summable by `hasSum_choose_sq`); then `hasDerivAt_tsum_of_isPreconnected`. For the integral, `p2^{p-1}` is a majorant for all `x ∈ (0,1)`. Exact name of the beta integral: `Complex.integral_sin_cpow_mul_cos_cpow`; coefficients: `Complex.ofReal_choose`.
4. **`B2`, `dualNorm_four_yOf`, minor.** `isExtremal_iff` has the exponent `ENNReal.ofReal p` and the real power `‖g t‖ ^ (p - 2)`; `isRieszProj_norm_sq_mul` has `‖g t‖ ^ 2` with a natural exponent, and (19) has `4 : ℝ≥0∞`. Say: `ENNReal.ofReal 4 = 4` and `Real.rpow_natCast`/`rpow_two` after `(4 : ℝ) - 2 = 2`.
5. **`B2`, Lemma 4, step 4, minor (wording).** "with `f` norming for `φ` in `N_4`" uses a letter `c` that is not introduced. Write: "let `c` be the function of step 3 for `f = φ`, `p = 4`: `N_4*(c) ≤ 1`, `⟨φ,c⟩ = N_4(φ)`. Then `m N_4(φ) = m|⟨c,φ⟩| ≤ N_1*(φ)·m N_1(c) ≤ N_1*(φ)N_4*(c) ≤ N_1*(φ)`" (no division by `m`).
6. **`B2`, Lemma 4, step 5, minor.** The continuity of `y ↦ N_1(φ_y)` has no reference, and `Flip` does not import `Binomial`. It is the estimate `|N_1(u)-N_1(v)| ≤ N_1(u-v)` inside the proof of `exists_isExtremal_linForm` (`A3`): make it a public helper of `Torus`/`Duality`. It is simpler to use `x ↦ r(φ_{y(x)})` on `[0,1]`: continuous by (19), and `y` is onto (`bijOn_yOf`), so the inverse of `y` is not needed. `M < ∞` and `m > 0` follow from the attainment; the cancellation of `N_1(f₀)`, `N_1(f₁)` needs that they are not `0` or `∞`.
7. **`C1`, minor.** (a) Add the closed form of the coefficients, from which `b_j > 0` and the values follow; tested code below. (b) "compare two points": it works; with `N = ξ(256+64ξ+4ξ²+ξ³)`, `D = 1024+192ξ+8ξ²+ξ³`, `N(η)D(ξ)-N(ξ)D(η) = (η-ξ)S(ξ,η)`, and all 16 coefficients of `S` are positive (constant term 262144); write this in the document.
8. **`C2`, minor.** `scripts/lemma8_coeffs.py` does not exist. Add it, or remove the reference; the lists are in the code below.

## Checks
Exact arithmetic (sympy, fractions):
* `768(1+2x)⁸F(y(x))` has the coefficients `768, 13056, 96192, 401664, 1042016, 1721648, 1776428, 1060820, 298868, 17315, 908, 92, 5`. `deg P = 34`, `deg Q = 48`, `P(1) = 4941387170271576`, `768⁴Q(1) = 1709166822034125095782560000`, `P(0) = Q(0) = 1`.
* `P(1)Q-Q(1)P` is divisible by `(1-x)²` exactly; `R₁` has degree 46 and 47 positive coefficients. `R₂`: degree 48, zero for `k ≤ 2`, positive for `3 ≤ k ≤ 27`, negative for `28 ≤ k ≤ 48`; `R₂(1) = 477622382055241861791/2²⁴ > 0`. Erratum 10 is right. `P/Q` runs from 1 to `1.005794…` on `[0,1]`.
* `Σ₁(1) = 325/256`, `Σ₁'(1) = -1225/256`; the seven terms of `Σ₁''Σ₁-Σ₁'²` are right; `G(1) = 5/768`; `A` in `C1` is right, also `B = Σ₂'A/Σ₁`.
* `F̃(1) = 163/128`, `F̃'(1) = 39/128`, difference `7/(128π)`; `81/64+1/128 = 163/128`; `512/163 = 3.14110… < 3.1412`.
* `y'/y = (2-x+2x²)/(2x(2+x)(1+2x))`; the product `|g|²g` (four monomials).

Numerics:
* Lemma 6 for `p = 1, 1.5, 2, 3, 4.7`: the four quantities agree. (9) and (10) agree for `p = 1`, `x = 0, 0.3, 0.9, 1`.
* `G` is strictly increasing on a grid of `[0.05, 0.99]`; `F(y)/‖φ_y‖₁` increases; `F̃/‖φ_y‖₁` has its maximum at `y² ≈ 0.82`, so it is not monotone; both upper bounds for `‖φ_y‖₁` hold.
* (19) by direct maximization at `x = 0, 0.1, 0.5, 1, 3, 20`: agreement to at least 14 digits, so `0 ≤ x` without `x ≤ 1` is right. Fourier coefficients of `|g|²g` at `x = 0.37`: right.
* Lemma 4: infimum 1 and supremum `1.00364948…` for both quotients, equal to `π/(2·6^{1/4})`. Norming functions for `p = 1, 4`: `⟨f,c⟩ = N_p(f)`, `N_p*(c) = 1`.

Proofs: read line by line; the steps are true, and they follow the paper (the norming functions in Lemma 4 replace the reflexivity, with the reason in `NOTEBOOK.md`). Junk values: all norms are finite, the denominators are not zero (`‖φ_y‖₁ ≥ 1`, `Q > 0`, `F > 0`), the base in (9) is `≥ 0`.
Errata 5, 6, 7, 8, 10 of `NOTEBOOK.md`: correct against the PDF.
Library names: all exist in Mathlib or Tau Ceti; the two Tau Ceti modules (`Analysis/SpecialFunctions/Beta/Trigonometric`, `Analysis/InnerProductSpace/OrthogonalFamily`) are compiled.

## Lean code tested
Coefficients (`scratch/rv2/Ch2.lean`, no errors):
```lean
open Polynomial
lemma ch (a : ℝ) (n : ℕ) : Ring.choose a n = (∏ j ∈ Finset.range n, (a - j)) / n.factorial := by
  rw [Ring.choose_eq_smul, ← descPochhammer_eval_eq_prod_range, ← aeval_eq_smeval, aeval_def,
    ← eval_map, descPochhammer_map, smul_eq_mul, inv_mul_eq_div]
lemma ch4 : (Ring.choose (1/2:ℝ) 4)^2 = 25/16384 := by
  norm_num [ch, Finset.prod_range_succ, Nat.factorial]
lemma chne (n : ℕ) : Ring.choose (1/2:ℝ) n ≠ 0 := by
  rw [ch]
  refine div_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ h ↦ ?_) (by positivity)
  have h2 : (1:ℝ) = 2 * j := by linarith
  have h3 : 1 = 2 * j := by exact_mod_cast h2
  omega
```
`midBinom_one`, `kovalevYang_le_polyF_iff` and `4/π ≤ 163/128` have short proofs in `scratch/rv2/Try.lean` (its first example, the coefficient `j = 4`, fails there; it is replaced by `Ch2.lean`).

### Lemma 8: which way is cheap
**Recommended: integer coefficient lists with a verified product and `decide +kernel`.** The complete module (both `R₁`, `R₂` and `lemma8`) elaborates without errors or warnings in 9 s of wall time including the imports, with the default `maxHeartbeats`; axioms `propext, Classical.choice, Quot.sound`.
`ring` on the expanded identity for `768⁴R₂` is also cheap (4 s including Mathlib, `scratch/rv2/Ring.lean`), but the signs and the degree need the list of coefficients anyway. I did not try `ring` for `R₁`.
The file is `scratch/rv2/L8.lean`; it can be copied to `SecondFraction.lean` (put back the header and the frozen docstrings, delete the last line):
```lean
module

public import SchwarzConverse.Defs

open Set Polynomial

public section

namespace SchwarzConverse

/-! Integer coefficient lists, lowest degree first. -/

/-- Sum of two polynomials given by their coefficients. -/
private def addL : List ℤ → List ℤ → List ℤ
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: addL l m

/-- Product of two polynomials given by their coefficients. -/
private def mulL : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: l, m => addL (m.map (a * ·)) (0 :: mulL l m)

/-- Power of a polynomial given by its coefficients. -/
private def powL (l : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => mulL l (powL l n)

/-- The real polynomial with the given integer coefficients. -/
private noncomputable def toPoly : List ℤ → ℝ[X]
  | [] => 0
  | a :: l => C (a : ℝ) + X * toPoly l

private lemma toPoly_addL (l m : List ℤ) : toPoly (addL l m) = toPoly l + toPoly m := by
  induction l generalizing m with
  | nil => simp [addL, toPoly]
  | cons a l ih => cases m with
    | nil => simp [addL, toPoly]
    | cons b m => simp only [addL, toPoly, ih, Int.cast_add, C_add]; ring

private lemma toPoly_map_mul (c : ℤ) (l : List ℤ) :
    toPoly (l.map (c * ·)) = C (c : ℝ) * toPoly l := by
  induction l with
  | nil => simp [toPoly]
  | cons a l ih => simp only [List.map_cons, toPoly, ih, Int.cast_mul, C_mul]; ring

private lemma toPoly_mulL (l m : List ℤ) : toPoly (mulL l m) = toPoly l * toPoly m := by
  induction l with
  | nil => simp [mulL, toPoly]
  | cons a l ih =>
    simp only [mulL, toPoly_addL, toPoly_map_mul, toPoly, ih, Int.cast_zero, C_0]
    ring

private lemma toPoly_powL (l : List ℤ) (n : ℕ) : toPoly (powL l n) = toPoly l ^ n := by
  induction n with
  | zero => simp [powL, toPoly]
  | succ n ih => rw [powL, toPoly_mulL, ih, pow_succ']

private lemma coeff_toPoly (l : List ℤ) (k : ℕ) : (toPoly l).coeff k = (l.getD k 0 : ℤ) := by
  induction l generalizing k with
  | nil => simp [toPoly]
  | cons a l ih => cases k with
    | zero => simp [toPoly]
    | succ k => rw [toPoly, coeff_add, coeff_C_succ, zero_add, coeff_X_mul, ih, List.getD_cons_succ]

private lemma natDegree_toPoly {l : List ℤ} {n : ℕ} (h : l.length = n + 1)
    (h' : l.getD n 0 ≠ 0) : (toPoly l).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_) ?_
  · rw [coeff_toPoly, List.getD_eq_default _ _ (by omega), Int.cast_zero]
  · rw [coeff_toPoly]; exact_mod_cast h'

/-- The coefficients of `768 (1 + 2x)⁸ F(y(x))`. -/
private def coeffsq : List ℤ :=
  [768, 13056, 96192, 401664, 1042016, 1721648, 1776428, 1060820, 298868, 17315, 908, 92, 5]

/-- The coefficients of `P`. -/
private def coeffsP : List ℤ := mulL (powL [1, 2] 28) (powL [1, 4, 1] 3)

/-- The coefficients of `768⁴ R₁`. -/
private def coeffs₁ : List ℤ :=
  [9903977714297495246098176, 693278440000824667226872320, 23512043093742253714237069824,
   513030266923149595329677941248, 8081262669100217613128116252416,
   97855846323030534203953891209216, 947726224070379893870038920271872,
   7543929844798144276205733231495168, 50338712011883219903716973072547840,
   285767287253147111289517135409043456, 1395791655136753393527757567849267200,
   5916729671389844672753988183390234624, 21911391914354741645229200614307942400,
   71245192119736228274984982688194066432, 204143119441106171446292077684740169728,
   516806994238336379480109558984908457984, 1157866699450789570017545415908198313984,
   2297777829816618156088273771894992279552, 4039843153429469808972036833767301726208,
   6289987338606803515567065553130339198976, 8664257693085508370222794411104866439168,
   10541723113257068384751712645837522778112, 11302791945553298924405959861329404092416,
   10645272106207632239970210936176225028096, 8767825202704273896576644276270658029568,
   6276302380242500315565686294963777071104, 3871180456204697893031416558676950284288,
   2032793628291405215070387229499187585024, 893842119342011554305135440105769412608,
   321794739560464336401098238652609216512, 92065948357312398289692976652448887040,
   20162132153465923176377196073545593856, 3248260122779039691772025536503327744,
   379719038940813275916453435169858944, 34921795879847968681882546630850688,
   2891880005651044998621924908606976, 221886413556202871157370367554776,
   15768831719416082162109348985776, 1013690835327671973320145164424,
   59397793798854104162150979456, 3241874762403353690234194296, 160055355365366592715575408,
   6857151418281274749983736, 261299367631040073701760, 8980847647289332590600,
   233480543795331966000, 3088366981419735000]

/-- The coefficients of `768⁴ R₂`. -/
private def coeffs₂ : List ℤ :=
  [0, 0, 0, 347892350976, 18945637613568, 497775972188160, 8410109143154688, 102750832105095168,
   967804395183931392, 7315362404508893184, 45599066449753669632, 238975213544700641280,
   1067928689571872636928, 4111435291978434084864, 13737955784788458602496,
   40044710366254517452800, 102153632083151535865856, 228418513739011210084352,
   447739228390934899392512, 768372577285920075808768, 1151221070190669040009216,
   1498944774947375263940608, 1683997107877515418951680, 1613928408105917994246144,
   1294014707355084281687808, 835196631566762447920128, 393511532413226333634048,
   85005233811467484503808, -61364750729080584999936, -88710152843197352234496,
   -62660179180688072296800, -30677474413864124763840, -10959772602588728603616,
   -2828397657809476749456, -510197880702546188688, -63295450530256437744, -5941635672415540737,
   -498620311535443200, -38726461691562048, -2792909635899084, -181758095762208, -10740728827872,
   -592671875766, -29668258496, -1283755616, -49292060, -1723600, -46000, -625]

private lemma eval_coeffsP (x : ℝ) : (toPoly coeffsP).eval x = polyP x := by
  simp only [coeffsP, toPoly_mulL, toPoly_powL, toPoly, polyP, eval_mul, eval_pow, eval_add,
    eval_C, eval_X, eval_zero]
  push_cast
  ring

private lemma eval_coeffsQ {x : ℝ} (hx : 0 ≤ x) :
    (toPoly (powL coeffsq 4)).eval x = 768 ^ 4 * polyQ x := by
  have h2 : yOf x ^ 2 = x * ((2 + x) / (1 + 2 * x)) ^ 2 := by
    rw [yOf, mul_pow, Real.sq_sqrt hx]
  have hF : polyF (yOf x) = 1 + yOf x ^ 2 / 4 + (yOf x ^ 2) ^ 2 / 64 + (yOf x ^ 2) ^ 3 / 256 +
      5 / 768 * (yOf x ^ 2) ^ 4 := by rw [polyF]; ring
  have h : (toPoly coeffsq).eval x = 768 * ((1 + 2 * x) ^ 8 * polyF (yOf x)) := by
    have h0 : 1 + 2 * x ≠ 0 := by positivity
    rw [hF, h2]
    simp only [coeffsq, toPoly, eval_mul, eval_add, eval_C, eval_X, eval_zero]
    push_cast
    field_simp
    ring
  rw [toPoly_powL, eval_pow, h, polyQ]
  ring

private lemma identity₂ : addL (coeffsP.map (768 ^ 4 * ·)) ((powL coeffsq 4).map (-1 * ·)) =
    coeffs₂ := by decide +kernel

private lemma identity₁ : addL ((powL coeffsq 4).map (4941387170271576 * ·))
    (coeffsP.map (-1709166822034125095782560000 * ·)) = mulL [1, -2, 1] coeffs₁ := by
  decide +kernel

private lemma polyP_one : polyP 1 = 4941387170271576 := by norm_num [polyP]

private lemma polyQ_one : 768 ^ 4 * polyQ 1 = 1709166822034125095782560000 := by
  norm_num [polyQ, polyF, yOf]

/-- R1. -/
theorem exists_polynomial_R₁ : ∃ R : ℝ[X], R.natDegree = 46 ∧ (∀ k ≤ 46, 0 < R.coeff k) ∧
    ∀ x : ℝ, 0 ≤ x → polyP 1 * polyQ x - polyQ 1 * polyP x = (1 - x) ^ 2 * R.eval x := by
  refine ⟨C (1 / 768 ^ 4) * toPoly coeffs₁, ?_, fun k hk ↦ ?_, fun x hx ↦ ?_⟩
  · rw [natDegree_C_mul (by norm_num)]
    exact natDegree_toPoly (by decide +kernel) (by decide +kernel)
  · have h : ∀ k < 47, 0 < coeffs₁.getD k 0 := by decide +kernel
    rw [coeff_C_mul, coeff_toPoly]
    exact mul_pos (by norm_num) (Int.cast_pos.2 (h k (by omega)))
  · have h := congrArg (fun l ↦ (toPoly l).eval x) identity₁
    simp only [toPoly_addL, toPoly_map_mul, toPoly_mulL, eval_add, eval_mul, eval_C,
      eval_coeffsP, eval_coeffsQ hx] at h
    simp only [toPoly, eval_add, eval_mul, eval_C, eval_X, eval_zero] at h
    push_cast at h
    have h1 := polyQ_one
    rw [polyP_one, eval_mul, eval_C]
    linear_combination (1 / 768 ^ 4 : ℝ) * h - (1 / 768 ^ 4 : ℝ) * polyP x * h1

/-- R2. -/
theorem exists_polynomial_R₂ : ∃ R : ℝ[X], R.natDegree = 48 ∧ (∀ k < 3, R.coeff k = 0) ∧
    (∀ k, 3 ≤ k → k < 28 → 0 < R.coeff k) ∧ (∀ k, 28 ≤ k → k ≤ 48 → R.coeff k < 0) ∧
    0 < R.eval 1 ∧ ∀ x : ℝ, 0 ≤ x → polyP x - polyQ x = R.eval x := by
  have key (x : ℝ) (hx : 0 ≤ x) :
      polyP x - polyQ x = (C (1 / 768 ^ 4) * toPoly coeffs₂).eval x := by
    have h := congrArg (fun l ↦ (toPoly l).eval x) identity₂
    simp only [toPoly_addL, toPoly_map_mul, eval_add, eval_mul, eval_C,
      eval_coeffsP, eval_coeffsQ hx] at h
    push_cast at h
    rw [eval_mul, eval_C]
    linear_combination (1 / 768 ^ 4 : ℝ) * h
  refine ⟨C (1 / 768 ^ 4) * toPoly coeffs₂, ?_, fun k hk ↦ ?_, fun k hk hk' ↦ ?_,
    fun k hk hk' ↦ ?_, ?_, key⟩
  · rw [natDegree_C_mul (by norm_num)]
    exact natDegree_toPoly (by decide +kernel) (by decide +kernel)
  · have h : ∀ k < 3, coeffs₂.getD k 0 = 0 := by decide +kernel
    rw [coeff_C_mul, coeff_toPoly, h k hk, Int.cast_zero, mul_zero]
  · have h : ∀ k < 28, 3 ≤ k → 0 < coeffs₂.getD k 0 := by decide +kernel
    rw [coeff_C_mul, coeff_toPoly]
    exact mul_pos (by norm_num) (Int.cast_pos.2 (h k hk' hk))
  · have h : ∀ k < 49, 28 ≤ k → coeffs₂.getD k 0 < 0 := by decide +kernel
    rw [coeff_C_mul, coeff_toPoly]
    exact mul_neg_of_pos_of_neg (by norm_num) (Int.cast_lt_zero.2 (h k (by omega) hk))
  · rw [← key 1 zero_le_one, polyP_one]
    linarith [polyQ_one]

private lemma polyQ_pos (x : ℝ) (hx : 0 ≤ x) : 0 < polyQ x := by
  rw [polyQ, polyF]
  positivity

/-- **Lemma 8**: `P(0) / Q(0) ≤ P(x) / Q(x) ≤ P(1) / Q(1)` for `0 ≤ x ≤ 1`. -/
theorem lemma8 {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    polyP x / polyQ x ∈ Icc (polyP 0 / polyQ 0) (polyP 1 / polyQ 1) := by
  constructor
  · obtain ⟨R, hd, h0, hpos, hneg, h1, h⟩ := exists_polynomial_R₂
    have e : polyP 0 / polyQ 0 = 1 := by norm_num [polyP, polyQ, polyF, yOf]
    rw [e, one_le_div (polyQ_pos x hx.1), ← sub_nonneg, h x hx.1]
    refine (mul_nonneg (pow_nonneg hx.1 27) h1.le).trans ?_
    rw [eval_eq_sum_range, eval_eq_sum_range, Finset.mul_sum, hd]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [one_pow, mul_one, mul_comm]
    have hk' := Finset.mem_range.1 hk
    rcases lt_or_ge k 28 with hk28 | hk28
    · refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.1 hx.2 (by omega)) ?_
      rcases lt_or_ge k 3 with hk3 | hk3
      · exact (h0 k hk3).ge
      · exact (hpos k hk3 hk28).le
    · exact mul_le_mul_of_nonpos_left (pow_le_pow_of_le_one hx.1 hx.2 (by omega))
        (hneg k hk28 (by omega)).le
  · obtain ⟨R, hd, hpos, h⟩ := exists_polynomial_R₁
    rw [div_le_div_iff₀ (polyQ_pos x hx.1) (polyQ_pos 1 zero_le_one), ← sub_nonneg,
      mul_comm (polyP x), h x hx.1, eval_eq_sum_range, hd]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun k hk ↦
      mul_nonneg (hpos k (by have := Finset.mem_range.1 hk; omega)).le (pow_nonneg hx.1 k))

end SchwarzConverse

#print axioms SchwarzConverse.lemma8
```
