# C. Lemmas 7 and 8

## C1 `FirstFraction.lean` (Lemma 7)
`b_j = binom(1/2,j)²`: `1, 1/4, 1/64, 1/256, 25/16384, …`, all positive: `Ring.choose a n = (∏_{j<n}(a-j))/n!` (tested code in `reviews/rv2.md`). `S(ξ) = ∑b_jξ^j`, so `‖φ_y‖₁ = S(y²)` (`hasSum_choose_sq_mul_pow`, `p = 1`). From Lemma 6: `∑b_j = 4/π`, `∑j b_j = 1/π`.
Let `T(ξ) = 1+ξ/4+ξ²/64+ξ³/256`, `Σ₂(ξ) = ∑_{j≥4}b_jξ^{j-4}`, `S = T+ξ⁴Σ₂`, so that the quotient (12) is `R(y²)`, `R = (T+cξ⁴)/S`. (The paper writes `Σ₁ = ξ⁻⁴T`; here the fractions are multiplied by powers of `ξ`, so that all functions are regular at `0`.) Let `U = 4T-ξT'` (`= -ξ⁵Σ₁'`).
1. `Σ₂` and `Σ₂' = ∑_{j≥5}(j-4)b_jξ^{j-5}` are continuous on `[-1,1]` (dominated by the values at 1) and nonnegative on `[0,1]`; `Σ₂(ξ) < Σ₂(1)` and `Σ₂'(ξ) ≤ Σ₂'(1)` for `0 ≤ ξ < 1`; `Σ₂'` is the derivative on `(-1,1)`.
2. Values at 1: `T = 325/256`, `U = 1225/256`, `Σ₂ = 4/π-325/256`, `Σ₂' = 1225/256-15/π`; `S(1) = 4/π`, `S'(1) = 1/π`.
3. `R'S² = ξ³(c(U-ξ⁵Σ₂') - (Σ₂U+Σ₂'ξT))`.
4. For `c ≥ 5/768` and `0 < ξ < 1` this is positive, that is `G(ξ) = (Σ₂+Σ₂'A)/(1-B) < c` with `A = ξT/U`, `B = ξ⁵Σ₂'/U`. Here `A ≤ A(1) = 13/49` (an inequality of polynomials) and `B ≤ B(1) = Σ₂'(1)/(1225/256) < 1` (since `U ≥ (1225/256)ξ⁵` and by 1). So `Σ₂+Σ₂'A < Σ₂(1)+Σ₂'(1)·13/49 = (5/768)(1-B(1)) ≤ c(1-B)`. (The paper proves that `G` increases on `(0,1]`; only `G < G(1) = 5/768` is needed.)
5. So `R` is strictly increasing on `[0,1]` (`strictMonoOn_of_deriv_pos`), and (12) is its composition with `y²`.
6. Converse: if `(N/S)'` is negative at `1`, then by continuity it is negative near `1` and `N(y²)/‖φ_y‖₁` is not increasing. For `N = T+cξ⁴` one has `(N'S-NS')(1) = (c-5/768)·15/π < 0` if `c < 5/768`.
* `polyF_div_mem_Icc` (17): monotone, `c = 5/768`. (The paper prints the norms of `H²` at the ends.)
* `eLpNorm_one_le_polyF`: `1 = F(0)/‖φ₀‖₁ ≤ F(y)/‖φ_y‖₁`.
* `eLpNorm_one_le_kovalevYang`: `ξΣ₂(ξ) ≤ Σ₂(1) = 4/π-325/256`, so `∑_{j≥3}b_jξ^j = ξ³(1/256+ξΣ₂) ≤ ξ³/128`, as `4/π ≤ 163/128`, i.e. `π ≥ 3.1412`.
* `kovalevYang_le_polyF_iff`: `y⁶/128 ≤ y⁶/256+5y⁸/768 ⟺ 3 ≤ 5y²`.
* `not_monotoneOn_kovalevYang`: step 6 with `N = 1+ξ/4+ξ²/64+ξ³/128`: `N(1)S'(1)`, `N'(1)S(1)` give `(N'S-NS')(1) = -7/(128π) < 0`.

## C2 `SecondFraction.lean` (Lemma 8)
`(1+2x)⁸F(y(x)) = q(x)` for `x ≥ 0`, with `y² = x(2+x)²/(1+2x)²`:
`q = (1+2x)⁸+¼x(2+x)²(1+2x)⁶+(1/64)x²(2+x)⁴(1+2x)⁴+(1/256)x³(2+x)⁶(1+2x)²+(5/768)x⁴(2+x)⁸`, so `Q = q⁴`, degree 48. `P` has degree 34.
* `exists_polynomial_R₁`, `exists_polynomial_R₂`: the paper verifies them with Maple and Mathematica. The coefficients of `768⁴R₁`, `768⁴R₂` are integers; they are given as lists, and the identities are checked by the kernel (`decide +kernel`) with a verified product of lists.
  Correct claim for `R₂`: the coefficients of `1, x, x²` are **zero**, those of `x³, …, x²⁷` positive, those of `x²⁸, …, x⁴⁸` negative.
* `lemma8` (paper). Upper bound: `R₁ ≥ 0`. Lower bound: `R₂(x) = ∑_{k≤27}r_kx^k-∑_{k≥28}|r_k|x^k ≥ x²⁷(∑_{k≤27}r_k-∑_{k≥28}|r_k|) = x²⁷R₂(1) ≥ 0`. `Q > 0`, `P(0) = Q(0) = 1`.
