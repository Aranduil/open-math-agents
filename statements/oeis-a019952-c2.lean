-- corrects: oeis-a019952
import Mathlib

/-!
# A019952: the infinite product for the tangent of 54 degrees

Source: https://oeis.org/A019952
Credit: @pankajarm

A019952 is the decimal expansion of tan(3*Pi/10), the tangent of 54 degrees. The entry has this comment of Dimitris Valianatos
(2020-02-14):

  Conjecture: Product (2/3) * (8/7) * (12/13) * (18/17) * (22/23) * (32/33) * ... * (a_n/b_n) = sqrt(25 + 10*sqrt(5))/5 =
  tan(3*Pi/10) = A019952, where a_n even, a_n + b_n = a(n), |a_n - b_n| = 1, n >= 0.

The sums a_n + b_n of the printed factors are 5, 15, 25, 35, 45, 65: the odd multiples of 5, without 55. So the factors are
the pairs of neighbours with an even numerator and the sum 10 n + 5, and the pair 28/27 between 22/23 and 32/33 was left out.

Correction. The printed product is upside down. The product of the a_n/b_n is tan(Pi/5) = 0.7265..., not tan(3*Pi/10) =
1.3763.... The product of the inverted factors, (3/2) * (7/8) * (13/12) * (17/18) * ..., is tan(3*Pi/10). This edition proves,
for the sequences a and b with a_n even, a_n + b_n = 10 n + 5 and |a_n - b_n| = 1:

* they exist, and they start with the printed factors, with 28/27 at n = 5;
* the product of the b_n/a_n converges to sqrt(25 + 10*sqrt(5))/5, and this is tan(3*Pi/10);
* the product of the a_n/b_n converges to tan(Pi/5), so it does not converge to tan(3*Pi/10);
* without the factor 28/27, as printed, the product converges to (27/28) * tan(Pi/5), which is not tan(3*Pi/10) either.

The edition oeis-a019952 reads a(n) in "a_n + b_n = a(n)" as the n-th decimal digit of tan(3*Pi/10). The printed factors do not
satisfy this (8 + 7 = 15 is not a digit), and its disproof uses only that.

Earlier work. The right value stands in the entry of the reciprocal number, A019934 (tan(Pi/5)): a formula by the same author,
Dimitris Valianatos, of 2019-09-14, says tan(36 degrees) = Product_{n>=0} r(10*n+5) = (2/3)*(8/7)*(12/13)*(18/17)*..., where
r(n) = (n-1)/(n+1) if n mod 4 = 1 and (n+1)/(n-1) otherwise. These are the a_n/b_n of this edition, with 28/27. A019952 itself
states the corrected product in its formula section: "Equals Product_{k>=1} (1 - (-1)^k/A090772(k))" (Amiram Eldar,
2024-11-23), where A090772 lists the numbers congruent to 2 or 8 mod 10. @jswiergo pointed out the misreading of a(n) and this
formula (issue 258961 of lefttosolve2/open-math-agents, 2026-12-11). Mark Vladimir Prizmic published the correction of the comment
with a written proof on 2026-12-02: the product is tan(Pi/5), the product of the inverted factors is tan(3*Pi/10), and the factor
28/27 is missing (repository markprizmic1-source/oeis-conjecture-proofs, notes/top1000/a019952_valianatos_product.md, commit
5bdebc39ef98). So neither the corrected formula nor a proof of it on paper is new here, and this edition claims only the formal
proof in Lean.
-/

open Filter Topology

namespace OMA.S_oeis_a019952_c2

/-- The factors `a n / b n` of the comment: `a n` is even, the sum is the odd multiple `10 n + 5` of 5, and `a n` and `b n`
differ by 1. -/
def Factors (a b : ℕ → ℕ) : Prop :=
  ∀ n, Even (a n) ∧ a n + b n = 10 * n + 5 ∧ Nat.dist (a n) (b n) = 1

/-- The corrected product conjecture of the comment, and the limit of the product as printed. -/
theorem main :
    (∃ a b, Factors a b) ∧
    ∀ a b, Factors a b →
      ((a 0 = 2 ∧ b 0 = 3) ∧ (a 1 = 8 ∧ b 1 = 7) ∧ (a 2 = 12 ∧ b 2 = 13) ∧ (a 3 = 18 ∧ b 3 = 17) ∧
        (a 4 = 22 ∧ b 4 = 23) ∧ (a 5 = 28 ∧ b 5 = 27) ∧ (a 6 = 32 ∧ b 6 = 33)) ∧
      Tendsto (fun N => ∏ n ∈ Finset.range N, (b n : ℝ) / a n) atTop (𝓝 (√(25 + 10 * √5) / 5)) ∧
      √(25 + 10 * √5) / 5 = Real.tan (3 * Real.pi / 10) ∧
      Tendsto (fun N => ∏ n ∈ Finset.range N, (a n : ℝ) / b n) atTop (𝓝 (Real.tan (Real.pi / 5))) ∧
      ¬ Tendsto (fun N => ∏ n ∈ Finset.range N, (a n : ℝ) / b n) atTop (𝓝 (Real.tan (3 * Real.pi / 10))) ∧
      Tendsto (fun N => ∏ n ∈ (Finset.range N).erase 5, (a n : ℝ) / b n) atTop
        (𝓝 (27 / 28 * Real.tan (Real.pi / 5))) ∧
      ¬ Tendsto (fun N => ∏ n ∈ (Finset.range N).erase 5, (a n : ℝ) / b n) atTop
        (𝓝 (Real.tan (3 * Real.pi / 10))) := by
  sorry

end OMA.S_oeis_a019952_c2
