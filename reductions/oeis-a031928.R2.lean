import OMAStatements.S_oeis_a031928

-- Reduction oeis-a031928.R2 of A031928: Lower prime of a difference of 10 between consecutive primes.
-- Credit: @hafidh561, @joe-salamy-2
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target is a conjunction of two conjectures of Kholdi and Firoozbakht:
-- (i) the primes followed by a gap of `10` are infinite, and (ii) the Firoozbakht-type inequality for
-- that sequence.  This reduction splits (ii) into a finite initial range and a tail, and proves that
-- (ii) ALONE already implies (i): if only finitely many primes had next prime `p + 10`, then `a n = 0`
-- for all large `n`, and the inequality at that `n` reads `0 < 0`.  Hence (i) is not independent.

namespace OMA.R_oeis_a031928_R2

open OMA.S_oeis_a031928

/-- The inequality on the finite initial range `1 ≤ n ≤ 1000`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 1000 → (a (n + 1) : ℝ) < (a n : ℝ) ^ (1 + 1 / (n : ℝ))

/-- The inequality on the tail `n > 1000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → (a (n + 1) : ℝ) < (a n : ℝ) ^ (1 + 1 / (n : ℝ))

/-- The Firoozbakht-type inequality implies that infinitely many primes are followed by a gap of `10`:
if `P` were finite, `Nat.nth P` would vanish from the cardinality of `P` on, so the inequality would
give `0 < 0`. -/
theorem infinite_of_ineq
    (h : ∀ n : ℕ, 1 ≤ n → (a (n + 1) : ℝ) < (a n : ℝ) ^ (1 + 1 / (n : ℝ))) :
    {p : ℕ | P p}.Infinite := by
  by_contra hinf
  rw [Set.not_infinite] at hinf
  have hcard : ∀ n : ℕ, hinf.toFinset.card ≤ n → Nat.nth P n = 0 :=
    fun n hn => Nat.nth_of_card_le hinf hn
  have ha : a (hinf.toFinset.card + 2) = 0 := by
    show Nat.nth P (hinf.toFinset.card + 2 - 1) = 0
    rw [show hinf.toFinset.card + 2 - 1 = hinf.toFinset.card + 1 by omega]
    exact hcard _ (by omega)
  have ha' : a (hinf.toFinset.card + 2 + 1) = 0 := by
    show Nat.nth P (hinf.toFinset.card + 2 + 1 - 1) = 0
    rw [show hinf.toFinset.card + 2 + 1 - 1 = hinf.toFinset.card + 2 by omega]
    exact hcard _ (by omega)
  have hc := h (hinf.toFinset.card + 2) (by omega)
  rw [ha, ha'] at hc
  simp only [Nat.cast_zero] at hc
  rw [Real.zero_rpow (by positivity)] at hc
  norm_num at hc

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a031928.main := by
  intro h1 h2
  have h : ∀ n : ℕ, 1 ≤ n → (a (n + 1) : ℝ) < (a n : ℝ) ^ (1 + 1 / (n : ℝ)) := by
    intro n hn
    by_cases hn' : n ≤ 1000
    · exact h1 n hn hn'
    · exact h2 n (by omega)
  exact ⟨infinite_of_ineq h, h⟩

end OMA.R_oeis_a031928_R2
