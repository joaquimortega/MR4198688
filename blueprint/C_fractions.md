# C. Lemmas 7 and 8

## C1 `FirstFraction.lean` (Lemma 7)
`b_j = binom(1/2,j)²`: `1, 1/4, 1/64, 1/256, 25/16384, …`, all positive: `Ring.choose a n = (∏_{j<n}(a-j))/n!` (tested code in `reviews/rv2.md`). `S(ξ) = ∑b_jξ^j`, so `‖φ_y‖₁ = S(y²)` (`hasSum_choose_sq_mul_pow`, `p = 1`). From Lemma 6: `∑b_j = 4/π`, `∑j b_j = 1/π`.
For `0 < ξ ≤ 1`: `Σ₁(ξ) = ξ⁻⁴+ξ⁻³/4+ξ⁻²/64+ξ⁻¹/256`, `Σ₂(ξ) = ∑_{j≥4}b_jξ^{j-4}`. The quotient (12) is `R(y²)`, `R = (Σ₁+c)/(Σ₁+Σ₂)`.
1. `Σ₂` and `Σ₂' = ∑_{j≥5}(j-4)b_jξ^{j-5}` are continuous on `[0,1]` (dominated by the values at 1), positive on `(0,1]`, increasing (strictly for `Σ₂`); `Σ₂'` is the derivative on `(0,1)`.
2. Values at 1: `Σ₁ = 325/256`, `Σ₁' = -1225/256`, `Σ₂ = 4/π-325/256`, `Σ₂' = 1225/256-15/π`.
3. `Σ₁'+Σ₂' ≤ Σ₁'(1)+Σ₂'(1) = -15/π < 0`: every term `(j-4)b_jξ^{j-5}` is at most its value at 1.
4. `R' ≥ 0 ⟺ c ≥ G := (Σ₁'Σ₂-Σ₁Σ₂')/(Σ₁'+Σ₂')` on `(0,1)`.
5. `G = (Σ₂+Σ₂'A)/(1-B)`, `A = -Σ₁/Σ₁' > 0`, `B = -Σ₂'/Σ₁' = Σ₂'A/Σ₁`. `A` is increasing: `Σ₁''Σ₁-Σ₁'² = 4ξ⁻¹⁰+2ξ⁻⁹+(11/32)ξ⁻⁸+(5/64)ξ⁻⁷+(17/2048)ξ⁻⁶+ξ⁻⁵/4096+ξ⁻⁴/65536 > 0`. Avoid derivatives: multiply by `ξ⁵`; `A(ξ) = ξ(1+ξ/4+ξ²/64+ξ³/256)/(4+3ξ/4+2ξ²/64+ξ³/256)`, and compare two points: with `N = ξ(256+64ξ+4ξ²+ξ³)`, `D = 1024+192ξ+8ξ²+ξ³`, `N(η)D(ξ)-N(ξ)D(η) = (η-ξ)S(ξ,η)` and all the coefficients of `S` are positive. So the numerator increases (strictly), `B` increases, `0 < 1-B` by 3; `G` is strictly increasing on `(0,1]`, continuous, and `G(1) = (25/256)/15 = 5/768`.
6. If `c ≥ 5/768` then `R' > 0` on `(0,1)`, and (12) is continuous on `[0,1]`: strictly increasing (`strictMonoOn_of_deriv_pos` for `y ∈ [0,1]`, derivative of `R(y²)`, or in `ξ` and composition; near `y = 0` use the form `(1+ξ/4+…+cξ⁴)/S(ξ)`, whose derivative on `(0,1)` is `R'`). If `c < 5/768`, `G > c` near 1, so `R' < 0` there: not increasing.
* `polyF_div_mem_Icc` (17): monotone, `c = 5/768`. (The paper prints the norms of `H²` at the ends.)
* `eLpNorm_one_le_polyF`: `1 = F(0)/‖φ₀‖₁ ≤ F(y)/‖φ_y‖₁`.
* `eLpNorm_one_le_kovalevYang`: `∑_{j≥3}b_jξ^j ≤ ξ³(4/π-81/64) ≤ ξ³/128`, as `4/π ≤ 163/128`, i.e. `π ≥ 3.1412`.
* `kovalevYang_le_polyF_iff`: `y⁶/128 ≤ y⁶/256+5y⁸/768 ⟺ 3 ≤ 5y²`.
* `not_monotoneOn_kovalevYang`: `F̃ = 1+ξ/4+ξ²/64+ξ³/128`. At `ξ = 1`: `F̃(1)S'(1) - F̃'(1)S(1) = (163/128)/π - (39/128)(4/π) = 7/(128π) > 0`, so the derivative of `F̃/S` is negative near 1.

## C2 `SecondFraction.lean` (Lemma 8)
`(1+2x)⁸F(y(x)) = q(x)` for `x ≥ 0`, with `y² = x(2+x)²/(1+2x)²`:
`q = (1+2x)⁸+¼x(2+x)²(1+2x)⁶+(1/64)x²(2+x)⁴(1+2x)⁴+(1/256)x³(2+x)⁶(1+2x)²+(5/768)x⁴(2+x)⁸`, so `Q = q⁴`, degree 48. `P` has degree 34.
* `exists_polynomial_R₁`, `exists_polynomial_R₂`: the paper verifies them with Maple and Mathematica. The coefficients of `768⁴R₁`, `768⁴R₂` are integers; they are given as lists, and the identities are checked by the kernel (`decide +kernel`) with a verified product of lists.
  Correct claim for `R₂`: the coefficients of `1, x, x²` are **zero**, those of `x³, …, x²⁷` positive, those of `x²⁸, …, x⁴⁸` negative.
* `lemma8` (paper). Upper bound: `R₁ ≥ 0`. Lower bound: `R₂(x) = ∑_{k≤27}r_kx^k-∑_{k≥28}|r_k|x^k ≥ x²⁷(∑_{k≤27}r_k-∑_{k≥28}|r_k|) = x²⁷R₂(1) ≥ 0`. `Q > 0`, `P(0) = Q(0) = 1`.
