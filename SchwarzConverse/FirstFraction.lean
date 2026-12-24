/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import SchwarzConverse.Binomial

/-!
# The quotient `F(y) / ‖φ_y‖₁` (Lemma 7)

With `ξ = y²` and `b_j = binom(1/2, j)²` one has `‖φ_y‖₁ = ∑ b_j ξ^j = T(ξ) + ξ⁴ S₂(ξ)`, where
`T` collects the terms `j ≤ 3`. The derivative of `(T(ξ) + c ξ⁴) / (T(ξ) + ξ⁴ S₂(ξ))` has the
sign of `c - G(ξ)`, and `G(ξ) < G(1) = 5/768` on `(0, 1)`.

## Implementation notes

* The paper writes `Σ₁ = ξ⁻⁴ T` and `Σ₂ = S₂`. Here the fractions are multiplied by powers of
  `ξ`, so that all functions are regular at `0`: `U = 4T - ξT' = -ξ⁵ Σ₁'`.
* Of the monotonicity of `G` only the comparison `G(ξ) < G(1)` is used.
* For `c < 5/768`, and for the polynomial of Kovalev and Yang, the derivative is negative near `1`
  by continuity of its numerator at `1`; the two cases share one lemma.
-/

open MeasureTheory Set Filter Topology AddCircle UnitAddTorus
open scoped ENNReal NNReal Real ComplexConjugate

public section

namespace SchwarzConverse

/-- The coefficient `b_j = binom(1/2, j)²`. -/
private noncomputable def b (j : ℕ) : ℝ := Ring.choose (1 / 2 : ℝ) j ^ 2

/-- The terms of `∑ b_j ξ^j` with `j ≤ 3`. -/
private noncomputable def T (x : ℝ) : ℝ := 1 + x / 4 + x ^ 2 / 64 + x ^ 3 / 256

/-- The derivative of `T`. -/
private noncomputable def T' (x : ℝ) : ℝ := 1 / 4 + x / 32 + 3 * x ^ 2 / 256

/-- `U = 4 T - x T'`. -/
private noncomputable def U (x : ℝ) : ℝ := 4 + 3 * x / 4 + x ^ 2 / 32 + x ^ 3 / 256

/-- The series `Σ₂`. -/
private noncomputable def S₂ (x : ℝ) : ℝ := ∑' j : ℕ, b (j + 4) * x ^ j

/-- The series `Σ₂'`. -/
private noncomputable def S₂' (x : ℝ) : ℝ := ∑' j : ℕ, (j + 1) * b (j + 5) * x ^ j

/-- The series `∑ b_j x^j`. -/
private noncomputable def S (x : ℝ) : ℝ := T x + x ^ 4 * S₂ x

/-- The derivative of `S`. -/
private noncomputable def S' (x : ℝ) : ℝ := T' x + (4 * x ^ 3 * S₂ x + x ^ 4 * S₂' x)

/-- `binom(a, n) = a (a - 1) ⋯ (a - n + 1) / n!`. -/
private theorem choose_eq_prod (a : ℝ) (n : ℕ) :
    Ring.choose a n = (∏ j ∈ Finset.range n, (a - j)) / n.factorial := by
  rw [Ring.choose_eq_smul, ← descPochhammer_eval_eq_prod_range, ← Polynomial.aeval_eq_smeval,
    Polynomial.aeval_def, ← Polynomial.eval_map, descPochhammer_map, smul_eq_mul, inv_mul_eq_div]

/-- The coefficients `b_j` are positive. -/
private theorem b_pos (n : ℕ) : 0 < b n := by
  have h : Ring.choose (1 / 2 : ℝ) n ≠ 0 := by
    rw [choose_eq_prod]
    refine div_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ h ↦ ?_) (by positivity)
    have h2 : (1 : ℝ) = 2 * j := by linarith
    have h3 : 1 = 2 * j := by exact_mod_cast h2
    omega
  exact sq_pos_of_ne_zero h

/-- `b₀ + b₁ + b₂ + b₃ = 325/256`. -/
private theorem sum_b : ∑ j ∈ Finset.range 4, b j = 325 / 256 := by
  norm_num [b, choose_eq_prod, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]

/-- `∑_{j < 4} j b_j = 75/256`. -/
private theorem sum_b_mul : ∑ j ∈ Finset.range 4, b j * j = 75 / 256 := by
  norm_num [b, choose_eq_prod, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]

/-- `∑ b_j = 4/π`. -/
private theorem hasSum_b : HasSum b (4 / π) := by
  rw [← midBinom_one]
  exact hasSum_choose_sq one_pos

/-- `∑ j b_j = 1/π`. -/
private theorem hasSum_b_mul : HasSum (fun j ↦ b j * j) (1 / π) := by
  have h : 1 / 4 * midBinom 1 = 1 / π := by rw [midBinom_one]; ring
  rw [← h]
  exact hasSum_choose_sq_mul le_rfl

/-- The series `∑ b_{j+4}` converges. -/
private theorem summable_tail : Summable fun j ↦ b (j + 4) :=
  (summable_nat_add_iff 4).2 hasSum_b.summable

/-- The series `∑ j b_{j+4}` converges. -/
private theorem summable_tail_mul : Summable fun j : ℕ ↦ b (j + 4) * j := by
  have h := (summable_nat_add_iff 4).2 hasSum_b_mul.summable
  refine h.of_nonneg_of_le (fun j ↦ mul_nonneg (b_pos _).le (Nat.cast_nonneg _)) fun j ↦ ?_
  exact mul_le_mul_of_nonneg_left (by push_cast; linarith) (b_pos _).le

/-- The series `∑ (j + 1) b_{j+5}` converges. -/
private theorem summable_deriv : Summable fun j : ℕ ↦ ((j : ℝ) + 1) * b (j + 5) := by
  refine ((summable_nat_add_iff 1).2 summable_tail_mul).congr fun j ↦ ?_
  push_cast
  ring

/-- `|a x^j| ≤ a` for `a ≥ 0` and `|x| ≤ 1`. -/
private theorem norm_term_le {a x : ℝ} (ha : 0 ≤ a) (hx : |x| ≤ 1) (j : ℕ) : ‖a * x ^ j‖ ≤ a := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ha, abs_pow]
  exact mul_le_of_le_one_right ha (pow_le_one₀ (abs_nonneg x) hx)

/-- The coefficients of `Σ₂'` are nonnegative. -/
private theorem deriv_coeff_nonneg (j : ℕ) : 0 ≤ ((j : ℝ) + 1) * b (j + 5) :=
  mul_nonneg (by positivity) (b_pos _).le

/-- The series `Σ₂` converges for `|x| ≤ 1`. -/
private theorem summable_S₂ {x : ℝ} (hx : |x| ≤ 1) : Summable fun j ↦ b (j + 4) * x ^ j :=
  summable_tail.of_norm_bounded fun j ↦ norm_term_le (b_pos _).le hx j

/-- The series `Σ₂'` converges for `|x| ≤ 1`. -/
private theorem summable_S₂' {x : ℝ} (hx : |x| ≤ 1) :
    Summable fun j : ℕ ↦ ((j : ℝ) + 1) * b (j + 5) * x ^ j :=
  summable_deriv.of_norm_bounded fun j ↦ norm_term_le (deriv_coeff_nonneg j) hx j

/-- `Σ₂` is continuous on `[-1, 1]`. -/
private theorem continuousOn_S₂ : ContinuousOn S₂ (Icc (-1) 1) :=
  continuousOn_tsum (fun _ ↦ by fun_prop) summable_tail fun j _ hx ↦
    norm_term_le (b_pos _).le (abs_le.2 hx) j

/-- `Σ₂'` is continuous on `[-1, 1]`. -/
private theorem continuousOn_S₂' : ContinuousOn S₂' (Icc (-1) 1) :=
  continuousOn_tsum (fun _ ↦ by fun_prop) summable_deriv fun j _ hx ↦
    norm_term_le (deriv_coeff_nonneg j) (abs_le.2 hx) j

/-- `Σ₂'` is the derivative of `Σ₂` in `(-1, 1)`. -/
private theorem hasDerivAt_S₂ {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : HasDerivAt S₂ (S₂' x) x := by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have hbd (n : ℕ) (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) :
      ‖b (n + 4) * (n * y ^ (n - 1))‖ ≤ b (n + 4) * n := by
    rw [← mul_assoc]
    exact norm_term_le (mul_nonneg (b_pos _).le (Nat.cast_nonneg _))
      (abs_le.2 ⟨hy.1.le, hy.2.le⟩) _
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun n y ↦ b (n + 4) * y ^ n)
    (g' := fun n y ↦ b (n + 4) * (n * y ^ (n - 1))) summable_tail_mul isOpen_Ioo
    isPreconnected_Ioo (fun n y _ ↦ (hasDerivAt_pow n y).const_mul _) hbd h0
    (summable_S₂ (by simp)) hx
  have hs : Summable fun n : ℕ ↦ b (n + 4) * (n * x ^ (n - 1)) :=
    summable_tail_mul.of_norm_bounded fun n ↦ hbd n x hx
  have e : ∑' n : ℕ, b (n + 4) * (n * x ^ (n - 1)) = S₂' x := by
    rw [hs.tsum_eq_zero_add, Nat.cast_zero, zero_mul, mul_zero, zero_add]
    refine tsum_congr fun n ↦ ?_
    rw [Nat.add_sub_cancel]
    push_cast
    ring_nf
  rw [e] at h
  exact h

/-- `Σ₂(x) ≥ 0` for `x ≥ 0`. -/
private theorem S₂_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ S₂ x :=
  tsum_nonneg fun _ ↦ mul_nonneg (b_pos _).le (pow_nonneg hx _)

/-- `Σ₂'(x) ≥ 0` for `x ≥ 0`. -/
private theorem S₂'_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ S₂' x :=
  tsum_nonneg fun j ↦ mul_nonneg (deriv_coeff_nonneg j) (pow_nonneg hx _)

/-- `Σ₂(x) < Σ₂(1)` for `0 ≤ x < 1`. -/
private theorem S₂_lt_one {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) : S₂ x < S₂ 1 := by
  have habs : |x| ≤ 1 := by rw [abs_of_nonneg hx]; exact hx1.le
  refine Summable.tsum_lt_tsum (i := 1) (fun j ↦ ?_) ?_ (summable_S₂ habs) (summable_S₂ (by simp))
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hx1.le j) (b_pos _).le
  · simpa using mul_lt_mul_of_pos_left hx1 (b_pos 5)

/-- `Σ₂'(x) ≤ Σ₂'(1)` for `0 ≤ x ≤ 1`. -/
private theorem S₂'_le_one {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : S₂' x ≤ S₂' 1 := by
  have habs : |x| ≤ 1 := by rw [abs_of_nonneg hx]; exact hx1
  refine Summable.tsum_le_tsum (fun j ↦ ?_) (summable_S₂' habs) (summable_S₂' (by simp))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hx1 j) (deriv_coeff_nonneg j)

/-- `Σ₂(1) = 4/π - 325/256`. -/
private theorem S₂_one : S₂ 1 = 4 / π - 325 / 256 := by
  have h := hasSum_b.summable.sum_add_tsum_nat_add 4
  rw [sum_b, hasSum_b.tsum_eq] at h
  simp only [S₂, one_pow, mul_one]
  linarith

/-- `Σ₂'(1) = 1225/256 - 15/π`. -/
private theorem S₂'_one : S₂' 1 = 1225 / 256 - 15 / π := by
  have h := hasSum_b_mul.summable.sum_add_tsum_nat_add 4
  rw [sum_b_mul, hasSum_b_mul.tsum_eq] at h
  have h4 : ∑' j : ℕ, b (j + 4) * ((j + 4 : ℕ) : ℝ) =
      ∑' j : ℕ, b (j + 4) * (j : ℝ) + 4 * S₂ 1 := by
    have e : 4 * S₂ 1 = ∑' j : ℕ, 4 * b (j + 4) := by
      simp only [S₂, one_pow, mul_one, tsum_mul_left]
    rw [e, ← summable_tail_mul.tsum_add (summable_tail.mul_left 4)]
    refine tsum_congr fun j ↦ ?_
    push_cast
    ring
  have h1 : ∑' j : ℕ, b (j + 4) * (j : ℝ) = S₂' 1 := by
    rw [summable_tail_mul.tsum_eq_zero_add, Nat.cast_zero, mul_zero, zero_add]
    refine tsum_congr fun j ↦ ?_
    push_cast
    ring
  rw [h4, h1, S₂_one] at h
  linear_combination h

/-- `∑ b_j x^j = S(x)` for `|x| ≤ 1`. -/
private theorem hasSum_S {x : ℝ} (hx : |x| ≤ 1) : HasSum (fun j ↦ b j * x ^ j) (S x) := by
  have h : HasSum (fun j ↦ b (j + 4) * x ^ (j + 4)) (x ^ 4 * S₂ x) := by
    refine ((summable_S₂ hx).hasSum.mul_left (x ^ 4)).congr_fun fun j ↦ ?_
    ring
  have h' := (hasSum_nat_add_iff (f := fun j ↦ b j * x ^ j) 4).1 h
  have e : x ^ 4 * S₂ x + ∑ i ∈ Finset.range 4, b i * x ^ i = S x := by
    norm_num [S, T, b, choose_eq_prod, Finset.sum_range_succ, Finset.prod_range_succ,
      Nat.factorial]
    ring
  rwa [e] at h'

/-- `‖φ_y‖₁ = S(y²)`. -/
private theorem norm_eq_S {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    (eLpNorm (linForm 1 y) 1 haarTorus).toReal = S (y ^ 2) := by
  have h := hasSum_choose_sq_mul_pow one_pos hy
  rw [ENNReal.ofReal_one, Real.rpow_one] at h
  have h2 : |y ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg y)]
    exact pow_le_one₀ hy.1 hy.2
  refine h.unique ((hasSum_S h2).congr_fun fun j ↦ ?_)
  rw [b, pow_mul]

/-- `S(x) ≥ 1` for `x ≥ 0`. -/
private theorem one_le_S {x : ℝ} (hx : 0 ≤ x) : 1 ≤ S x := by
  have h1 : 1 ≤ T x := by
    have : 0 ≤ x / 4 + x ^ 2 / 64 + x ^ 3 / 256 := by positivity
    rw [T]
    linarith
  have h2 : 0 ≤ x ^ 4 * S₂ x := mul_nonneg (pow_nonneg hx 4) (S₂_nonneg hx)
  rw [S]
  linarith

/-- `S(1) = 4/π`. -/
private theorem S_one : S 1 = 4 / π := by
  rw [S, S₂_one, T]
  ring

/-- `S'(1) = 1/π`. -/
private theorem S'_one : S' 1 = 1 / π := by
  rw [S', S₂_one, S₂'_one, T']
  ring

/-- `[0, 1] ⊆ [-1, 1]`. -/
private theorem Icc_subset : Icc (0 : ℝ) 1 ⊆ Icc (-1) 1 := Icc_subset_Icc (by norm_num) le_rfl

/-- `S` is continuous on `[0, 1]`. -/
private theorem continuousOn_S : ContinuousOn S (Icc 0 1) := by
  have h := continuousOn_S₂.mono Icc_subset
  unfold S T
  fun_prop

/-- `S'` is continuous on `[0, 1]`. -/
private theorem continuousOn_S' : ContinuousOn S' (Icc 0 1) := by
  have h := continuousOn_S₂.mono Icc_subset
  have h' := continuousOn_S₂'.mono Icc_subset
  unfold S' T'
  fun_prop

/-- `T'` is the derivative of `T`. -/
private theorem hasDerivAt_T (x : ℝ) : HasDerivAt T (T' x) x := by
  have h := ((((hasDerivAt_id x).div_const 4).const_add 1).add
    ((hasDerivAt_pow 2 x).div_const 64)).add ((hasDerivAt_pow 3 x).div_const 256)
  refine h.congr_deriv ?_
  rw [T']
  push_cast
  ring

/-- `S'` is the derivative of `S` in `(0, 1)`. -/
private theorem hasDerivAt_S {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt S (S' x) x := by
  have h := (hasDerivAt_T x).add
    ((hasDerivAt_pow 4 x).mul (hasDerivAt_S₂ ⟨by linarith [hx.1], hx.2⟩))
  refine h.congr_deriv ?_
  rw [S']
  norm_num

/-- `G(ξ) < c` for `ξ < 1` and `c ≥ 5/768`, with the denominators cleared. -/
private theorem key_lt {c x : ℝ} (hc : 5 / 768 ≤ c) (hx : 0 < x) (hx1 : x < 1) :
    S₂ x * U x + S₂' x * (x * T x) < c * (U x - x ^ 5 * S₂' x) := by
  have hU : 0 < U x := by rw [U]; positivity
  have h2 : x ^ 2 ≤ x := pow_le_of_le_one hx.le hx1.le two_ne_zero
  have h3 : x ^ 3 ≤ x := pow_le_of_le_one hx.le hx1.le three_ne_zero
  have h4 : x ^ 4 ≤ x := pow_le_of_le_one hx.le hx1.le four_ne_zero
  -- `A(ξ) = ξ T(ξ) / U(ξ) ≤ A(1)`
  have hA : x * T x / U x ≤ 13 / 49 := by
    rw [div_le_iff₀ hU, T, U]
    nlinarith
  -- `B(ξ) = ξ⁵ S₂'(ξ) / U(ξ) ≤ B(1)`
  have hU5 : 1225 / 256 * x ^ 5 ≤ U x := by
    have k (n : ℕ) (hn : n ≤ 5) : x ^ 5 ≤ x ^ n := pow_le_pow_of_le_one hx.le hx1.le hn
    have k0 := k 0 (by norm_num)
    have k1 := k 1 (by norm_num)
    rw [pow_zero] at k0
    rw [pow_one] at k1
    rw [U]
    linarith [k 2 (by norm_num), k 3 (by norm_num)]
  have hB : x ^ 5 * S₂' x / U x ≤ S₂' 1 / (1225 / 256) := by
    rw [div_le_div_iff₀ hU (by norm_num)]
    calc x ^ 5 * S₂' x * (1225 / 256) = S₂' x * (1225 / 256 * x ^ 5) := by ring
      _ ≤ S₂' 1 * U x :=
        mul_le_mul (S₂'_le_one hx.le hx1.le) hU5 (by positivity) (S₂'_nonneg zero_le_one)
  have hB1 : S₂' 1 / (1225 / 256) < 1 := by
    rw [div_lt_one (by norm_num), S₂'_one]
    have : 0 < 15 / π := div_pos (by norm_num) Real.pi_pos
    linarith
  -- the numerator of `G`
  have hP : S₂ x + S₂' x * (x * T x / U x) < S₂ 1 + S₂' 1 * (13 / 49) :=
    add_lt_add_of_lt_of_le (S₂_lt_one hx.le hx1)
      (mul_le_mul (S₂'_le_one hx.le hx1.le) hA
        (div_nonneg (mul_nonneg hx.le (by rw [T]; positivity)) hU.le) (S₂'_nonneg zero_le_one))
  have hG1 : S₂ 1 + S₂' 1 * (13 / 49) = 5 / 768 * (1 - S₂' 1 / (1225 / 256)) := by
    rw [S₂_one, S₂'_one]
    ring
  have h := hP.trans_le (hG1.le.trans (mul_le_mul hc
    (sub_le_sub_left hB 1) (by linarith) (le_trans (by norm_num) hc)))
  have h' := mul_lt_mul_of_pos_right h hU
  have e1 : (S₂ x + S₂' x * (x * T x / U x)) * U x = S₂ x * U x + S₂' x * (x * T x) := by
    field_simp
  have e2 : c * (1 - x ^ 5 * S₂' x / U x) * U x = c * (U x - x ^ 5 * S₂' x) := by
    field_simp
  rwa [e1, e2] at h'

/-- `N / S` is continuous on `[0, 1]` if `N` is continuous. -/
private theorem continuousOn_div_S {N : ℝ → ℝ} (hN : Continuous N) :
    ContinuousOn (fun x ↦ N x / S x) (Icc 0 1) :=
  hN.continuousOn.div continuousOn_S fun _ hx ↦ (zero_lt_one.trans_le (one_le_S hx.1)).ne'

/-- The derivative of `N / S` in `(0, 1)`. -/
private theorem hasDerivAt_div_S {N : ℝ → ℝ} {N' x : ℝ} (hN : HasDerivAt N N' x)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x ↦ N x / S x) ((N' * S x - N x * S' x) / S x ^ 2) x :=
  hN.div (hasDerivAt_S hx) (zero_lt_one.trans_le (one_le_S hx.1.le)).ne'

/-- If `(N / S)'` is negative at `1`, then `y ↦ N(y²) / ‖φ_y‖₁` is not increasing. -/
private theorem not_monotoneOn_of_deriv_neg {N N' : ℝ → ℝ} (hN : ∀ x, HasDerivAt N (N' x) x)
    (hN' : Continuous N') (h1 : N' 1 * S 1 - N 1 * S' 1 < 0) :
    ¬ MonotoneOn (fun y : ℝ ↦ N (y ^ 2) / (eLpNorm (linForm 1 y) 1 haarTorus).toReal)
      (Icc 0 1) := by
  intro hmono
  have hNc : Continuous N := continuous_iff_continuousAt.2 fun x ↦ (hN x).continuousAt
  have hcont : ContinuousOn (fun x ↦ N' x * S x - N x * S' x) (Icc 0 1) :=
    (hN'.continuousOn.mul continuousOn_S).sub (hNc.continuousOn.mul continuousOn_S')
  have hev : ∀ᶠ x in 𝓝[<] (1 : ℝ), N' x * S x - N x * S' x < 0 := by
    have h := (hcont 1 (right_mem_Icc.2 zero_le_one)).eventually_lt_const h1
    rw [nhdsWithin_Icc_eq_nhdsLE zero_lt_one] at h
    exact h.filter_mono (nhdsWithin_mono _ Iio_subset_Iic_self)
  obtain ⟨a, ha, hsub⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset
    (show (0 : ℝ) < 1 by norm_num)).1 hev
  have hanti : StrictAntiOn (fun x ↦ N x / S x) (Icc a 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc a 1)
      ((continuousOn_div_S hNc).mono (Icc_subset_Icc ha.1 le_rfl)) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hx0 : x ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans_lt hx.1, hx.2⟩
    rw [(hasDerivAt_div_S (hN x) hx0).deriv]
    exact div_neg_of_neg_of_pos (hsub hx)
      (pow_pos (zero_lt_one.trans_le (one_le_S hx0.1.le)) 2)
  set m := (a + 1) / 2 with hm
  have ham : a ≤ m := by linarith [ha.2]
  have hm1 : m < 1 := by linarith [ha.2]
  have hm0 : 0 ≤ m := ha.1.trans ham
  have hsm : √m ∈ Icc (0 : ℝ) 1 := ⟨Real.sqrt_nonneg m, Real.sqrt_le_one.2 hm1.le⟩
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hle := hmono hsm h1m hsm.2
  simp only [norm_eq_S hsm, norm_eq_S h1m, Real.sq_sqrt hm0, one_pow] at hle
  exact hle.not_gt (hanti ⟨ham, hm1.le⟩ (right_mem_Icc.2 ha.2.le) hm1)

/-- The numerator `T(ξ) + c ξ⁴` of the quotient of Lemma 7 in the variable `ξ = y²`. -/
private theorem hasDerivAt_num (c x : ℝ) :
    HasDerivAt (fun x ↦ T x + c * x ^ 4) (T' x + 4 * c * x ^ 3) x := by
  refine ((hasDerivAt_T x).add ((hasDerivAt_pow 4 x).const_mul c)).congr_deriv ?_
  norm_num
  ring

/-- The numerator of Lemma 7 is `T(y²) + c y⁸`. -/
private theorem num_eq (c y : ℝ) :
    1 + y ^ 2 / 4 + y ^ 4 / 64 + y ^ 6 / 256 + c * y ^ 8 = T (y ^ 2) + c * (y ^ 2) ^ 4 := by
  rw [T]
  ring

/-- In Lemma 7 the function is even strictly increasing. -/
theorem lemma7_strict {c : ℝ} (hc : 5 / 768 ≤ c) :
    StrictMonoOn (fun y : ℝ ↦ (1 + y ^ 2 / 4 + y ^ 4 / 64 + y ^ 6 / 256 + c * y ^ 8) /
      (eLpNorm (linForm 1 y) 1 haarTorus).toReal) (Icc 0 1) := by
  have hcont : Continuous fun x ↦ T x + c * x ^ 4 := by unfold T; fun_prop
  have hmono : StrictMonoOn (fun x ↦ (T x + c * x ^ 4) / S x) (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (continuousOn_div_S hcont) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_div_S (hasDerivAt_num c x) hx).deriv]
    refine div_pos ?_ (pow_pos (zero_lt_one.trans_le (one_le_S hx.1.le)) 2)
    have e : (T' x + 4 * c * x ^ 3) * S x - (T x + c * x ^ 4) * S' x = x ^ 3 *
        (c * (U x - x ^ 5 * S₂' x) - (S₂ x * U x + S₂' x * (x * T x))) := by
      simp only [S, S', T, T', U]
      ring
    rw [e]
    exact mul_pos (pow_pos hx.1 3) (sub_pos.2 (key_lt hc hx.1 hx.2))
  intro y hy z hz hyz
  have hsq {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) : w ^ 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg w, pow_le_one₀ hw.1 hw.2⟩
  simp only [num_eq, norm_eq_S hy, norm_eq_S hz]
  exact hmono (hsq hy) (hsq hz) (pow_lt_pow_left₀ hyz hy.1 two_ne_zero)

/-- **Lemma 7**: `(1 + y²/4 + y⁴/64 + y⁶/256 + c y⁸) / ‖φ_y‖₁` is increasing on `[0, 1]` if and only
if `c ≥ 5/768`. -/
theorem lemma7 (c : ℝ) :
    MonotoneOn (fun y : ℝ ↦ (1 + y ^ 2 / 4 + y ^ 4 / 64 + y ^ 6 / 256 + c * y ^ 8) /
      (eLpNorm (linForm 1 y) 1 haarTorus).toReal) (Icc 0 1) ↔ 5 / 768 ≤ c := by
  refine ⟨fun h ↦ ?_, fun hc ↦ (lemma7_strict hc).monotoneOn⟩
  by_contra hc
  rw [not_le] at hc
  refine not_monotoneOn_of_deriv_neg (hasDerivAt_num c) (by unfold T'; fun_prop) ?_
    (by simpa only [num_eq] using h)
  have e : (T' 1 + 4 * c * 1 ^ 3) * S 1 - (T 1 + c * 1 ^ 4) * S' 1 = (c - 5 / 768) * (15 / π) := by
    rw [S_one, S'_one, T, T']
    ring
  rw [e]
  exact mul_neg_of_neg_of_pos (sub_neg.2 hc) (div_pos (by norm_num) Real.pi_pos)

/-- The estimates (17), with the norms of `H¹`. -/
theorem polyF_div_mem_Icc {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    polyF y / (eLpNorm (linForm 1 y) 1 haarTorus).toReal ∈
      Icc (polyF 0 / (eLpNorm (linForm 1 0) 1 haarTorus).toReal)
        (polyF 1 / (eLpNorm (linForm 1 1) 1 haarTorus).toReal) := by
  have h := (lemma7_strict le_rfl).monotoneOn
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have ha := h h0 hy hy.1
  have hb := h hy h1 hy.2
  simp only [Complex.ofReal_zero, Complex.ofReal_one] at ha hb
  exact ⟨ha, hb⟩

/-- `‖φ_y‖₁ = S(y²)`, in `ℝ≥0∞`. -/
private theorem eLpNorm_eq_ofReal_S {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    eLpNorm (linForm 1 y) 1 haarTorus = .ofReal (S (y ^ 2)) := by
  rw [← norm_eq_S hy, ENNReal.ofReal_toReal (eLpNorm_linForm_ne_top _ _ _)]

/-- The remark after Lemma 7: `‖φ_y‖₁ ≤ F(y)`. -/
theorem eLpNorm_one_le_polyF {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    eLpNorm (linForm 1 y) 1 haarTorus ≤ .ofReal (polyF y) := by
  have h := (polyF_div_mem_Icc hy).1
  have h0 := norm_eq_S (left_mem_Icc.2 zero_le_one)
  rw [Complex.ofReal_zero] at h0
  have e : polyF 0 / S (0 ^ 2) = 1 := by norm_num [polyF, S, T]
  have hS : 0 < S (y ^ 2) := zero_lt_one.trans_le (one_le_S (sq_nonneg y))
  rw [h0, e, norm_eq_S hy, one_le_div hS] at h
  rw [eLpNorm_eq_ofReal_S hy]
  exact ENNReal.ofReal_le_ofReal h

/-- The inequality of Kovalev and Yang: `‖φ_y‖₁ ≤ 1 + y²/4 + y⁴/64 + y⁶/128`. -/
theorem eLpNorm_one_le_kovalevYang {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    eLpNorm (linForm 1 y) 1 haarTorus ≤
      .ofReal (1 + y ^ 2 / 4 + y ^ 4 / 64 + y ^ 6 / 128) := by
  rw [eLpNorm_eq_ofReal_S hy]
  refine ENNReal.ofReal_le_ofReal ?_
  have hx0 : 0 ≤ y ^ 2 := sq_nonneg y
  have hx1 : y ^ 2 ≤ 1 := pow_le_one₀ hy.1 hy.2
  have hS₂ : y ^ 2 * S₂ (y ^ 2) ≤ S₂ 1 := by
    refine (mul_le_of_le_one_left (S₂_nonneg hx0) hx1).trans ?_
    rcases hx1.lt_or_eq with h | h
    · exact (S₂_lt_one hx0 h).le
    · rw [h]
  have hπ : 4 / π ≤ 163 / 128 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_d4]
  rw [S₂_one] at hS₂
  have h : 1 / 256 + y ^ 2 * S₂ (y ^ 2) ≤ 1 / 128 := by linarith
  have h' := mul_le_mul_of_nonneg_left h (pow_nonneg hx0 3)
  rw [S, T]
  linear_combination h'

/-- The bound of Kovalev and Yang is the smaller one exactly for `y² ≥ 3/5` (or `y = 0`). -/
theorem kovalevYang_le_polyF_iff {y : ℝ} (hy : y ≠ 0) :
    1 + y ^ 2 / 4 + y ^ 4 / 64 + y ^ 6 / 128 ≤ polyF y ↔ 3 / 5 ≤ y ^ 2 := by
  have h6 : 0 < y ^ 6 := Even.pow_pos (by decide) hy
  have e : polyF y - (1 + y ^ 2 / 4 + y ^ 4 / 64 + y ^ 6 / 128) =
      y ^ 6 * ((y ^ 2 - 3 / 5) * (5 / 768)) := by
    rw [polyF]
    ring
  rw [← sub_nonneg, e, mul_nonneg_iff_of_pos_left h6,
    mul_nonneg_iff_of_pos_right (by norm_num : (0 : ℝ) < 5 / 768), sub_nonneg]

/-- Lemma 7 is false for the polynomial of Kovalev and Yang. -/
theorem not_monotoneOn_kovalevYang :
    ¬ MonotoneOn (fun y : ℝ ↦ (1 + y ^ 2 / 4 + y ^ 4 / 64 + y ^ 6 / 128) /
      (eLpNorm (linForm 1 y) 1 haarTorus).toReal) (Icc 0 1) := by
  intro h
  let N : ℝ → ℝ := fun x ↦ 1 + x / 4 + x ^ 2 / 64 + x ^ 3 / 128
  let N' : ℝ → ℝ := fun x ↦ 1 / 4 + x / 32 + 3 * x ^ 2 / 128
  have hN (x : ℝ) : HasDerivAt N (N' x) x := by
    have h := ((((hasDerivAt_id x).div_const 4).const_add 1).add
      ((hasDerivAt_pow 2 x).div_const 64)).add ((hasDerivAt_pow 3 x).div_const 128)
    refine h.congr_deriv ?_
    simp only [N']
    push_cast
    ring
  have e (y : ℝ) : 1 + y ^ 2 / 4 + y ^ 4 / 64 + y ^ 6 / 128 = N (y ^ 2) := by
    simp only [N]
    ring
  refine not_monotoneOn_of_deriv_neg hN (by fun_prop) ?_ (by simpa only [e] using h)
  have e1 : N' 1 * S 1 - N 1 * S' 1 = -(7 / (128 * π)) := by
    rw [S_one, S'_one]
    simp only [N, N']
    ring
  rw [e1, neg_lt_zero]
  have := Real.pi_pos
  positivity

end SchwarzConverse
