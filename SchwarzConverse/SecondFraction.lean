/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SchwarzConverse.Defs

/-!
# The quotient `P / Q` (Lemma 8)

The coefficients of the two polynomials of the paper are integers after multiplication by `768⁴`.
They are given as lists; the kernel checks the products of the lists.
-/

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

/-- `addL` is the sum of polynomials. -/
private lemma toPoly_addL (l m : List ℤ) : toPoly (addL l m) = toPoly l + toPoly m := by
  induction l generalizing m with
  | nil => simp [addL, toPoly]
  | cons a l ih => cases m with
    | nil => simp [addL, toPoly]
    | cons b m => simp only [addL, toPoly, ih, Int.cast_add, C_add]; ring

/-- Multiplying the list by `c` multiplies the polynomial by `c`. -/
private lemma toPoly_map_mul (c : ℤ) (l : List ℤ) :
    toPoly (l.map (c * ·)) = C (c : ℝ) * toPoly l := by
  induction l with
  | nil => simp [toPoly]
  | cons a l ih => simp only [List.map_cons, toPoly, ih, Int.cast_mul, C_mul]; ring

/-- `mulL` is the product of polynomials. -/
private lemma toPoly_mulL (l m : List ℤ) : toPoly (mulL l m) = toPoly l * toPoly m := by
  induction l with
  | nil => simp [mulL, toPoly]
  | cons a l ih =>
    simp only [mulL, toPoly_addL, toPoly_map_mul, toPoly, ih, Int.cast_zero, C_0]
    ring

/-- `powL` is the power of a polynomial. -/
private lemma toPoly_powL (l : List ℤ) (n : ℕ) : toPoly (powL l n) = toPoly l ^ n := by
  induction n with
  | zero => simp [powL, toPoly]
  | succ n ih => rw [powL, toPoly_mulL, ih, pow_succ']

/-- The coefficients of `toPoly l` are the entries of `l`. -/
private lemma coeff_toPoly (l : List ℤ) (k : ℕ) : (toPoly l).coeff k = (l.getD k 0 : ℤ) := by
  induction l generalizing k with
  | nil => simp [toPoly]
  | cons a l ih => cases k with
    | zero => simp [toPoly]
    | succ k => rw [toPoly, coeff_add, coeff_C_succ, zero_add, coeff_X_mul, ih, List.getD_cons_succ]

/-- The degree of `toPoly l` is the last index of `l` if the last entry is not zero. -/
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

/-- `coeffsP` are the coefficients of `P`. -/
private lemma eval_coeffsP (x : ℝ) : (toPoly coeffsP).eval x = polyP x := by
  simp only [coeffsP, toPoly_mulL, toPoly_powL, toPoly, polyP, eval_mul, eval_pow, eval_add,
    eval_C, eval_X, eval_zero]
  push_cast
  ring

/-- The fourth power of `coeffsq` gives `768⁴ Q`. -/
private lemma eval_coeffsQ {x : ℝ} (hx : 0 ≤ x) :
    (toPoly (powL coeffsq 4)).eval x = 768 ^ 4 * polyQ x := by
  have h2 : yOf x ^ 2 = x * ((2 + x) / (1 + 2 * x)) ^ 2 := by
    rw [yOf, mul_pow, Real.sq_sqrt hx]
  have hF : polyF (yOf x) = 1 + yOf x ^ 2 / 4 + (yOf x ^ 2) ^ 2 / 64 + (yOf x ^ 2) ^ 3 / 256 +
      5 / 768 * (yOf x ^ 2) ^ 4 := by rw [polyF]; ring
  have h : (toPoly coeffsq).eval x = 768 * ((1 + 2 * x) ^ 8 * polyF (yOf x)) := by
    rw [hF, h2]
    simp only [coeffsq, toPoly, eval_mul, eval_add, eval_C, eval_X, eval_zero]
    push_cast
    field_simp
    ring
  rw [toPoly_powL, eval_pow, h, polyQ]
  ring

/-- The coefficients of `768⁴ (P - Q)` are `coeffs₂`; checked by the kernel. -/
private lemma identity₂ : addL (coeffsP.map (768 ^ 4 * ·)) ((powL coeffsq 4).map (-1 * ·)) =
    coeffs₂ := by decide +kernel

/-- The coefficients of `768⁴ (P(1) Q - Q(1) P)` are those of `(1 - x)²` times `coeffs₁`;
checked by the kernel. -/
private lemma identity₁ : addL ((powL coeffsq 4).map (4941387170271576 * ·))
    (coeffsP.map (-1709166822034125095782560000 * ·)) = mulL [1, -2, 1] coeffs₁ := by
  decide +kernel

/-- The value `P(1)`. -/
private lemma polyP_one : polyP 1 = 4941387170271576 := by norm_num [polyP]

/-- The value `768⁴ Q(1)`. -/
private lemma polyQ_one : 768 ^ 4 * polyQ 1 = 1709166822034125095782560000 := by
  norm_num [polyQ, polyF, yOf]

/-- The polynomial `R₁ = (P(1) Q - Q(1) P) / (1 - x)²` has degree 46 and positive coefficients. -/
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

/-- The polynomial `R₂ = P - Q` has degree 48, its coefficients are zero for `k ≤ 2`, positive for
`3 ≤ k ≤ 27` and negative for `28 ≤ k ≤ 48`, and `R₂(1) > 0`. -/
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

/-- `Q(x) > 0` for `x ≥ 0`. -/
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
