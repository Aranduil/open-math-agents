-- corrects: mo-390977
import Mathlib

/-!
# Partitions of `n` into `k` distinct parts which are multiples of given numbers

Source: https://mathoverflow.net/questions/390977
Credit: @pankajarm

The source fixes integers `a₁, …, a_k ≥ 1` and asks in how many ways an integer `n` can be written as
`n = a₁ m₁ + ⋯ + a_k m_k` with positive integers `m₁, …, m_k` such that `a_i m_i ≠ a_j m_j` for `i ≠ j`,
and whether anything is known about this number.

The theorem below answers this for every `k ≥ 1` and all `a₁, …, a_k ≥ 1`. Let `c(n)` be the number of
such `(m₁, …, m_k)`.

* The number `c(n)` is finite, and its generating function is an explicit rational function:

  `∑_n c(n) X^n = ∑_σ sign(σ) ∏_S X^(w(S)) / (1 - X^(w(S)))`, with `w(S) = |S| · lcm(a_i : i ∈ S)`.

  Here `σ` runs over the permutations of the `k` indices and `S` runs over the cycles of `σ`, as sets of
  indices, fixed points included. For example, for `k = 2` this is
  `X^(a₁+a₂) / ((1 - X^(a₁)) (1 - X^(a₂))) - X^(2l) / (1 - X^(2l))` with `l = lcm(a₁, a₂)`.
* Let `g` be the greatest common divisor of `a₁, …, a_k`. Then `c(n) = 0` if `g` does not divide `n`, and
  along the multiples `n` of `g` the number `c(n)` is asymptotically `g n^(k-1) / ((k-1)! a₁ ⋯ a_k)`.

The former edition defined a recursive procedure that runs through all candidates for the parts and stated
that it returns the size of the set of solutions. It had no formula, no generating function and no
asymptotics.

Conventions. As in the source, a way of writing `n` is a choice of `(m₁, …, m_k)`; the numbers `a_i` are given
in a fixed order, and the `i`-th part is the multiple `a_i m_i` of `a_i`. The indices are `Fin k`. The
generating function is a formal power series over `ℚ`, where `1 - X^w` with `w ≥ 1` has constant term `1`, so
that the inverse is the true inverse. The question whether these partitions have a name in the literature is
not a mathematical statement and is not covered.

Earlier work. The asymptotic is not new: without the condition that the parts differ, the count is
the denumerant of `n` with respect to `a₁, …, a_k`, whose asymptotic `g n^(k-1) / ((k-1)! a₁ ⋯ a_k)`
along the multiples of `g` is Schur's theorem (I. Schur, 1926), and the solutions with two equal parts
`a_i m_i = a_j m_j` are of lower order. On the source page Fedor Petrov commented (26 April 2021) that,
with the parts identified up to order, the number is the coefficient of `t^k x^n` in
`∏_(m ≥ 1) (1 + τ(m) t x^m)`, `τ` the number of divisors; Steve Huntsman (23 April 2021) pointed to
MathOverflow question 90381.
Earlier work. PythonProgrammer77 (with Codex) posted a written answer to this question on 2026-12-27,
before this edition was written, so that answer came first
(github.com/PythonProgrammer77/open-math-agents/blob/890bb073656d/research/LTS-2026-12-27-Thousand/notes/mo-390977.md).
The answer gives the following. The count as the coefficient of x^n in a sum over set partitions of
the index set with Moebius weights (-1)^(|B|-1) (|B|-1)! x^(d_B) / (1 - x^(d_B)), d_B = |B| times
the lcm over the block. It has no Lean proof; this edition claims only its Lean proof.
-/

namespace OMA.S_mo_390977_c2

open PowerSeries Finset

/-- The ways to write `n = ∑ a_i m_i` with positive `m_i` and pairwise distinct parts `a_i m_i`. -/
def ways {k : ℕ} (a : Fin k → ℕ) (n : ℕ) : Set (Fin k → ℕ) :=
  {m | (∀ i, 0 < m i) ∧ ∑ i, a i * m i = n ∧ ∀ i j, i ≠ j → a i * m i ≠ a j * m j}

/-- The number of these ways. -/
noncomputable def count {k : ℕ} (a : Fin k → ℕ) (n : ℕ) : ℕ :=
  (ways a n).ncard

open Classical in
/-- The cycles of a permutation as sets of indices, fixed points included. -/
noncomputable def cycles {k : ℕ} (σ : Equiv.Perm (Fin k)) : Finset (Finset (Fin k)) :=
  univ.image fun i => univ.filter fun j => σ.SameCycle i j

/-- The exponent `|S| · lcm(a_i : i ∈ S)`. -/
def weight {k : ℕ} (a : Fin k → ℕ) (S : Finset (Fin k)) : ℕ :=
  S.card * S.lcm a

theorem main : ∀ (k : ℕ) (a : Fin k → ℕ), 1 ≤ k → (∀ i, 1 ≤ a i) →
    (∀ n, (ways a n).Finite) ∧
    (PowerSeries.mk fun n => (count a n : ℚ)) =
      ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℚ⟦X⟧) *
        ∏ S ∈ cycles σ, (X ^ weight a S * (1 - X ^ weight a S)⁻¹) ∧
    (∀ n, ¬ univ.gcd a ∣ n → count a n = 0) ∧
    Filter.Tendsto
      (fun N : ℕ => (count a (univ.gcd a * N) : ℝ) / ((univ.gcd a * N : ℕ) : ℝ) ^ (k - 1))
      Filter.atTop
      (nhds (((univ.gcd a : ℕ) : ℝ) / ((k - 1).factorial * ∏ i, (a i : ℝ)))) := by
  sorry

end OMA.S_mo_390977_c2
