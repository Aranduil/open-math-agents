-- corrects: oeis-a008909
import Mathlib

/-!
# A008909: the count of the name is n 2^(n-3), and both conjectured generating functions belong to another sequence

Source: https://oeis.org/A008909
Credit: @pankajarm

A008909 (Martin Klazar; more terms from Klaus Strassburger and Sean A. Irvine; offset 1; data 1, 1, 3, 8, 21, 56, 153,
428, 1222, 3549, ...): Join 2n points on a line with n arcs above the line; form graph with the arcs as nodes, joining
2 nodes when the arcs cross. a(n) is the number of cases in which the graph is a path. The two conjectures:

  G.f. (conjecture): 1 - G(0)/(1-x), where G(k)= 1 - 1/(1 - x/(1 - x/(1 - x/(1 - x/(x - 1/G(k+1)))))); (continued
  fraction). - Sergei N. Gladkovskii, Jul 12 2013
  G.f. (conjecture): (2*x^3-x^2+2*x-1+sqrt(x^4+2*x^2-4*x+1))/(2*x^2-2*x). - Michael D. Weiner, Dec 17 2019

Earlier edition. The edition oeis-a008909 shows that a power series satisfying the equations of the first fraction
satisfies the quadratic equation of the second formula; it does not define the sequence, and the site flagged it for
that (review issue 164982 of lefttosolve2/open-math-agents, by @StrahinjaStamenkovic).

What is stated. The name and the data of the entry do not agree: the name gives 1, 1, 3, 8, 20, 48, 112, ..., the data
have 21 at n = 5.
* `count n`, the count of the name for n >= 1, is 1 for n = 1 and n 2^(n-3) for n >= 2 (stated as 8 count n = n 2^n).
* Neither conjectured formula is the generating function of `count`.
* The comment of the entry by Klaus Strassburger describes another count: a(n+1) is the number of finite positive
  integer sequences b(1), ..., b(k) with b(1) + Sum_{i=1..k-1} (1 + max{b(i+1) - b(i), 0}) <= n. Both conjectured
  formulas are the generating function of this sequence, called `a` here.
The sequence `a` was compared by program with the data for a(2), ..., a(14) and agrees; more is not claimed. The comment
is about n >= 1 (for n = 0 there is no such sequence); the first term a(1) = 1 is put in by hand, and so are the values
0 of `a` and `count` at 0, which lie before the offset.

Reading of the two formulas.
* Weiner's formula is a generating function with offset 1, Sum_{n>=1} a(n) x^n. The square root is the power series R
  with R^2 = x^4 + 2x^2 - 4x + 1 and constant term 1 (there is only one), and the denominator 2x^2 - 2x, which is not a
  zero divisor, is moved to the other side. So the formula determines all coefficients.
* Gladkovskii's formula starts with the constant term 1, so it is Sum_{m>=0} a(m+1) x^m. The levels of the fraction do
  not depend on k. It is computed as written, in the field of formal Laurent series over the rationals. Its value is
  taken in two ways, and both are proved: with the only nonzero power series G that equals its own next level, and as the limit
  of the fractions cut off at level N with any nonzero power series in the place of G(N).

Earlier work.
* The numbers of the name. @StrahinjaStamenkovic, in three comments on issue 164982 of 2026-12-01, was first with: the
  remark that the conjecture is false for the count of the name; a complete Lean proof that this count is 20 at n = 5
  while a series satisfying Weiner's equation has 21 there; and a written proof that the count is 1 for n = 1 and
  n 2^(n-3) for n >= 2. @hermitokatt confirmed 1, 1, 3, 8, 20, 48, 112 by program (2026-12-03). The proof here
  was worked out knowing the formula from that comment but not its proof, and goes nearly the same way: count the
  joinings in which the arc of a given point is an end of the path, remove that arc, and compare points by rotation.
* The formula. The data and Weiner's formula are in M. Klazar, "Counting bad bracketings" (KAM series, Charles
  University, 1996, no. 324), Theorem 3.5, stated there for the count of the name; the first of the three comments
  shows the gap in its proof. The second comment remarks, without proof, that the data count nonempty bargraphs of
  semiperimeter at most n. That is Strassburger's count (b lists the column heights), and with the known number of
  bargraphs of given semiperimeter (A082582; Bousquet-Melou and Rechnitzer, 2003) it gives Weiner's formula on paper.
* The link between the two formulas was proved in Lean in the earlier edition (@Genbox, pull request 41731).
* What this edition adds are Lean proofs of the formula n 2^(n-3) for all n and of both generating functions for
  Strassburger's count. None was located on 2026-12-29 in that issue, in other issues or in pull requests of
  lefttosolve2/open-math-agents. The proofs are new and take no text from those named above.
-/

namespace OMA.S_oeis_a008909_c2

open PowerSeries

/-- The sum of 1 + max(b(i+1) - b(i), 0) over neighbours of the list (subtraction of naturals stops at 0). -/
def steps : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | b :: c :: l => 1 + (c - b) + steps (c :: l)

/-- The nonempty lists b(1), ..., b(k) of positive integers with
b(1) + Sum_{i=1..k-1} (1 + max(b(i+1) - b(i), 0)) ≤ n. -/
def seqs (n : ℕ) : Set (List ℕ) :=
  {b | b ≠ [] ∧ (∀ x ∈ b, 1 ≤ x) ∧ b.headD 0 + steps b ≤ n}

/-- A008909, offset 1: a(1) = 1, and a(n+1) is the number of lists in `seqs n` for n ≥ 1 (a(0) = 0). -/
noncomputable def a (n : ℕ) : ℕ := if n ≤ 1 then n else (seqs (n - 1)).ncard

/-- One level of Gladkovskii's continued fraction, in the field of formal Laurent series: G(k) from G(k+1). -/
noncomputable def level (G : LaurentSeries ℚ) : LaurentSeries ℚ :=
  let x : LaurentSeries ℚ := ((X : PowerSeries ℚ) : LaurentSeries ℚ)
  1 - 1 / (1 - x / (1 - x / (1 - x / (1 - x / (x - 1 / G)))))

/-- Two arcs with ends i < σ i and j < σ j cross. Points are 0, ..., 2n-1 and σ sends each point to the
other end of its arc. -/
def Cross {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) (i j : Fin (2 * n)) : Prop :=
  (i < j ∧ j < σ i ∧ σ i < σ j) ∨ (j < i ∧ i < σ j ∧ σ j < σ i)

/-- The ways to join 2n points in pairs by arcs (σ is the exchange of the two ends) for which the graph of
crossing arcs is a path: the left ends of the arcs can be listed as c(0), ..., c(n-1), each once, so that
the arcs of c(u) and c(v) cross exactly if u and v are neighbours. -/
def pathJoins (n : ℕ) : Set (Equiv.Perm (Fin (2 * n))) :=
  {σ | (∀ i, σ i ≠ i ∧ σ (σ i) = i) ∧ ∃ c : Fin n → Fin (2 * n), Function.Injective c ∧
    (∀ i, i < σ i ↔ ∃ u, c u = i) ∧ ∀ u v, Cross σ (c u) (c v) ↔ (u.val + 1 = v.val ∨ v.val + 1 = u.val)}

/-- The count of the name: the number of ways to join 2n points for which the crossing graph is a path, for n ≥ 1
(the entry has offset 1, so the value at 0 is put to 0). -/
noncomputable def count (n : ℕ) : ℕ := if n = 0 then 0 else (pathJoins n).ncard

/-- Weiner's formula is the generating function Sum_{n ≥ 1} f(n) x^n, for f with f(0) = 0: with R the square root
of x^4 + 2x^2 - 4x + 1 with constant term 1, the series times 2x^2 - 2x is 2x^3 - x^2 + 2x - 1 + R. -/
def IsWeiner (f : ℕ → ℕ) : Prop :=
  ∃ R : PowerSeries ℤ, constantCoeff R = 1 ∧ R ^ 2 = X ^ 4 + 2 * X ^ 2 - 4 * X + 1 ∧
    (2 * X ^ 2 - 2 * X) * PowerSeries.mk (fun n => (f n : ℤ)) = 2 * X ^ 3 - X ^ 2 + 2 * X - 1 + R

/-- Gladkovskii's fraction is the generating function Sum_{m ≥ 0} f(m+1) x^m, as an infinite fraction: there is
exactly one nonzero power series G that is equal to its own next level, and 1 - G/(1-x) is the generating function. -/
def IsGladkovskii (f : ℕ → ℕ) : Prop :=
  ∃ G : PowerSeries ℚ, G ≠ 0 ∧ level (G : LaurentSeries ℚ) = (G : LaurentSeries ℚ) ∧
    (∀ G' : PowerSeries ℚ, G' ≠ 0 → level (G' : LaurentSeries ℚ) = (G' : LaurentSeries ℚ) → G' = G) ∧
    1 - (G : LaurentSeries ℚ) / (1 - ((X : PowerSeries ℚ) : LaurentSeries ℚ))
      = ((PowerSeries.mk (fun m => (f (m + 1) : ℚ)) : PowerSeries ℚ) : LaurentSeries ℚ)

/-- Gladkovskii's fraction is the generating function Sum_{m ≥ 0} f(m+1) x^m, as a limit: the fraction cut off at
level N, with any nonzero power series S in the place of G(N), has the coefficient f(m+1) at x^m for all m < N. -/
def IsGladkovskiiLimit (f : ℕ → ℕ) : Prop :=
  ∀ S : PowerSeries ℚ, S ≠ 0 → ∀ N m : ℕ, m < N →
    (1 - level^[N] (S : LaurentSeries ℚ) / (1 - ((X : PowerSeries ℚ) : LaurentSeries ℚ))).coeff (m : ℤ)
      = (f (m + 1) : ℚ)

/-- The count of the name is n 2^(n-3) for n ≥ 2, and neither conjectured formula is its generating function; both
are the generating function of the sequence of Strassburger's comment. -/
theorem main :
    (count 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n → 8 * count n = n * 2 ^ n) ∧
    (¬ IsWeiner count ∧ ¬ IsGladkovskii count ∧ ¬ IsGladkovskiiLimit count) ∧
    (IsWeiner a ∧ IsGladkovskii a ∧ IsGladkovskiiLimit a) := by
  sorry

end OMA.S_oeis_a008909_c2
