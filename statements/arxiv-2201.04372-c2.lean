-- corrects: arxiv-2201.04372
import Mathlib

/-!
Antony, Barman and Miska, p-adic quotient sets: diagonal forms.
Source: https://arxiv.org/abs/2201.04372 (arXiv version; journal version Arch. Math. 119 (2022)).
The site's problem text reads: "For a set of integers A let R(A) = {a/b : a, b ∈ A, b ≠ 0}. When
A is the set of nonzero values taken by an integral form f, determine for which f and primes p the
set R(A) is dense in the p-adic numbers Q_p. What counts as a solution: a criterion (with proof) for
p-adic denseness of R(A), for classes of forms not yet covered below." Its list of what is known
names quadratic forms, the diagonal binary cubic forms of Antony and Barman, and from the source the
binary forms a x^n + b y^n for n ≥ 3 and the diagonal forms of degree n ≥ 3 with
gcd(n, p(p - 1)) = 1. The classes this edition adds to that list are the diagonal cubic forms in
three or more variables at p = 3 and at p = 1 mod 3 (there gcd(3, p(p - 1)) = 3), and the binary
cubic forms at p = 3, where the listed result is wrong. For an integral form F the set studied is
R(F), the quotients F(x)/F(y) of its nonzero values at integer vectors.

The merged statement of arxiv-2201.04372 (flagged, review entry of 2026-12-13) only says that
density can be tested on finitely many unspecified targets; the review reason says the source asks
which forms have dense quotient sets. This edition answers that question for two classes of forms,
with all coefficients nonzero integers, every prime p and density in Q_p:

(A) diagonal cubic forms a_1 x_1^3 + ... + a_r x_r^3 in any number r of variables: R(F) is dense
    exactly when r ≥ 2 and p is not 1 mod 3, or p is 1 mod 3 and r ≥ 4, or r = 3 and two of the
    valuations v_p(a_i) agree mod 3, or r = 2 and -a_2/a_1 is a cube in Q_p;
(B) diagonal binary forms a x^n + b y^n of any degree n ≥ 3, the degrees the source treats: R(F)
    is dense exactly when -b/a is an n-th power in Q_p, or n = 3 and p is not 1 mod 3. (Degree 2
    is the quadratic case the source calls answered, by Donnay, Garcia and Rouse; degree 1 is
    always dense.)

(C) The source's Theorem 1.1 states, for n ≥ 3 and F = a x^n + b y^n integral: "(1) If p ∤ ab,
then R(F) is dense in Q_p if and only if -a^(-1) b is an nth power residue modulo
p^(ν_p(n) + ν_p(2^[2|n]) + 1)" and "(3) If a = p^k ℓ, p ∤ ℓ and n ∤ k, then R(F) is not dense in Q_p."
For n = 3, part (1) fails at p = 3, part (2) fails at p = 3 as well (27x^3 + 2y^3 has the same
quotient set as x^3 + 2y^3 below), and part (3) fails at every prime p that is not 1 mod 3; all
three parts of Theorem 1.2 of the earlier paper of Antony and Barman (arXiv 2110.05420, journal
version Arch. Math. 118 (2022), binary cubic forms), which the source extends, fail at p = 3
(part (2) for 27x^3 + 2y^3 asks whether 1/2 = 5 is a cube mod 9, which it is not, and the form is
dense), and part (3) fails at the same primes as above. These statements are quoted from the arXiv versions. The two conjuncts (C) are
counterexamples that can be checked by hand:
  * x^3 + 5y^3 at p = 5 (part (3) with a = 5, k = 1, after swapping x and y, says not dense):
    every 5-adic unit is a cube, so a class of nonzero 5-adic numbers modulo cubes is a valuation
    mod 3; x = 1, y = 0 gives a value of valuation 0 and x = 5, y = 1 one of valuation 1, and their
    quotients have valuations 0, 1 and -1, which is every class. The source's own Theorem 1.3
    (gcd(n, p(p - 1)) = 1, r > n/2, valuations distinct mod n) also says this form is dense.
  * x^3 + 2y^3 at p = 3 (part (1) says not dense, since -2 = 7 is not a cube mod 9; the cubes of
    units mod 9 are 1 and 8): (1 + 3t)^3 + 2 = 3(1 + 3t) mod 27, so x = 1 + 3t, y = 1 for t = 0, 1, 2
    gives values 3u with u = 1, 4, 7 mod 9, one in each class of units modulo cubes ({1, 8},
    {4, 5}, {7, 2}), and x = 1, y = 0 gives 1; quotients of these meet all nine classes of
    nonzero 3-adic numbers modulo cubes.
In the source's proofs, part (3) begins by choosing an m that is not an n-th power residue modulo
p, which does not exist when gcd(n, p - 1) = 1, and the "only if" of part (1) is asserted without
argument.
For n ≥ 4 the three parts of the source's Theorem 1.1 agree with (B) when p does not divide b;
without that, part (3) fails already for a = p, b = -p (the form p(x^n - y^n) has the simple zero
(1, 1)).

Earlier work. Quadratic forms: Donnay, Garcia and Rouse (J. Number Theory 201, 2019) and Miska
(Indag. Math. 32, 2021); sums of n-th powers x_1^n + ... + x_m^n: Miska, Murru and Sanna (J. Number
Theory 197, 2019). In the source: (B) for n ≥ 4 is its Theorem 1.1 (with p ∤ b in parts (2) and
(3)), and its binary cubic case at primes p = 1 mod 3 is Theorem 1.1 too; at primes p = 2 mod 3,
(A) follows from its Corollary 1.2(2) and Theorem 1.3; at p = 1 mod 3 its Corollary 1.6 gives
density when three valuations agree mod 3 and Corollary 1.7 when r ≥ 7. Antony and Barman's
Theorem 1.3 (arXiv 2110.05420) gives density for cubic forms in more than 9 variables, and density
whenever some -a_j/a_i is a cube in Q_p follows from the correct direction of Theorem 1.1 (a simple
zero). Antony, Barman, Gajović and Širola, On p-adic denseness of quotients of values of integral
forms, arXiv 2308.08907 (v5 of 14 July 2026), Remark 4.8: for an integral cubic form that needs at
least 4 variables, R(F) is dense in Q_p for all large enough p; so (A) for r ≥ 4 was known for all
but finitely many p, without a bound on p. Upstream: review issue 182361 (Orpheon) on the parent; pull request 56241 (marcusbuffett)
is the parent statement and 56262 (marcusbuffett) its proof, and pull request 211816 (oneski) is a
later proof of the same parent statement; none of them states a density criterion. What is left to this
edition: (A) at p = 3 for every r ≥ 2; at p = 1 mod 3 the "only if" direction for r = 3, the
density for r = 3 with two valuations equal mod 3, and r = 4 to 6 at every p (arXiv 2308.08907 has
these for large p only), each outside Corollary 1.6, in an exact criterion at every prime; the binary cubic case of (B)
at p = 3; and the counterexamples (C). This edition does not answer the question for all forms.
Still open: diagonal forms of degree n ≥ 4 in three or more variables when gcd(n, p(p - 1)) > 1,
and forms that are not diagonal.
-/

namespace OMA.S_arxiv_2201_04372_c2

open MvPolynomial

/-- The quotients of the nonzero values of `F` at integer vectors, as `p`-adic numbers. -/
def ratios (p : ℕ) [Fact p.Prime] {m : ℕ} (F : MvPolynomial (Fin m) ℤ) : Set ℚ_[p] :=
  {z | ∃ x y : Fin m → ℤ, eval x F ≠ 0 ∧ eval y F ≠ 0 ∧
    z = (eval x F : ℚ_[p]) / (eval y F : ℚ_[p])}

/-- The diagonal form `a 0 * x 0 ^ n + ... + a (r - 1) * x (r - 1) ^ n`. -/
noncomputable def diag (n : ℕ) {r : ℕ} (a : Fin r → ℤ) : MvPolynomial (Fin r) ℤ :=
  ∑ i, C (a i) * X i ^ n

theorem main :
    (∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (a : Fin r → ℤ), (∀ i, a i ≠ 0) →
      (Dense (ratios p (diag 3 a)) ↔
        (2 ≤ r ∧ p % 3 ≠ 1) ∨
        (p % 3 = 1 ∧ (4 ≤ r ∨
          (r = 3 ∧ ∃ i j, i ≠ j ∧ padicValInt p (a i) % 3 = padicValInt p (a j) % 3) ∨
          (r = 2 ∧ ∃ i j, i ≠ j ∧ ∃ w : ℚ_[p], w ^ 3 * (a i : ℚ_[p]) = -(a j : ℚ_[p])))))) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (a b : ℤ), 3 ≤ n → a ≠ 0 → b ≠ 0 →
      (Dense (ratios p (diag n ![a, b])) ↔
        (∃ w : ℚ_[p], w ^ n * (a : ℚ_[p]) = -(b : ℚ_[p])) ∨ (n = 3 ∧ p % 3 ≠ 1))) ∧
    (haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩; Dense (ratios 5 (diag 3 ![1, 5]))) ∧
    (haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩; Dense (ratios 3 (diag 3 ![1, 2]))) := by
  sorry

end OMA.S_arxiv_2201_04372_c2
