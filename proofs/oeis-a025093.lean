import OMAStatements.S_oeis_a025093
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-!
Colin Barker conjectured the recurrence and generating function for A025093.
Source: https://oeis.org/A025093
-/

namespace A025093Proof

open OMA.S_oeis_a025093 PowerSeries

private def q0 (n k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 k, L i * (2 * ((n : ℤ) - i) + 3)

private theorem q1 (n k : ℕ) :
    q0 n (k + 1) = q0 n k + L (k + 1) * (2 * ((n : ℤ) - (k + 1 : ℕ)) + 3) := by
  unfold q0
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]

private theorem q2 (n k : ℕ) :
    q0 (n + 2) k - 2 * q0 (n + 1) k + q0 n k = 0 := by
  unfold q0
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  push_cast
  ring

private def q3 (n : ℕ) : ℤ := a (n + 2) - 2 * a (n + 1) + a n

private theorem q4 (k : ℕ) : q3 (2 * k) = -(2 * (k : ℤ) + 1) * L (k + 1) := by
  unfold q3 a
  have h₀ : (2 * k + 1) / 2 = k := by omega
  have h₁ : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have h₂ : (2 * k + 2 + 1) / 2 = k + 1 := by omega
  rw [h₂, h₁, h₀]
  change q0 (2 * k + 2) (k + 1) - 2 * q0 (2 * k + 1) (k + 1) +
    q0 (2 * k) k = _
  rw [q1 (2 * k + 2) k, q1 (2 * k + 1) k]
  push_cast
  linear_combination q2 (2 * k) k

private theorem q5 (k : ℕ) : q3 (2 * k + 1) = (2 * (k : ℤ) + 5) * L (k + 2) := by
  unfold q3 a
  have h₀ : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have h₁ : (2 * k + 1 + 1 + 1) / 2 = k + 1 := by omega
  have h₂ : (2 * k + 1 + 2 + 1) / 2 = k + 2 := by omega
  rw [h₂, h₁, h₀]
  change q0 ((2 * k + 1) + 2) ((k + 1) + 1) -
    2 * q0 ((2 * k + 1) + 1) (k + 1) + q0 (2 * k + 1) (k + 1) = _
  rw [q1 ((2 * k + 1) + 2) (k + 1)]
  push_cast
  linear_combination q2 (2 * k + 1) (k + 1)

private theorem q8 (m : ℕ) :
    q3 (m + 8) - 2 * q3 (m + 6) - q3 (m + 4) +
      2 * q3 (m + 2) + q3 m = 0 := by
  -- Each parity of the second difference is a linear weight times a Lucas number.
  obtain ⟨k,rfl|rfl⟩ := Nat.even_or_odd' m
  · rw [show 2*k+8 = 2*(k+4) by omega, show 2*k+6 = 2*(k+3) by omega,
      show 2*k+4 = 2*(k+2) by omega, show 2*k+2 = 2*(k+1) by omega]
    simp [q4, L]
    ring
  · rw [show 2*k+1+8 = 2*(k+4)+1 by omega, show 2*k+1+6 = 2*(k+3)+1 by omega,
      show 2*k+1+4 = 2*(k+2)+1 by omega, show 2*k+1+2 = 2*(k+1)+1 by omega]
    simp [q5, L]
    ring

private theorem q9 (n : ℕ) (hn : 10 ≤ n) :
    a n = 2 * a (n - 1) + a (n - 2) - 4 * a (n - 3) + 3 * a (n - 4) - 2 * a (n - 5) -
      a (n - 6) + 4 * a (n - 7) - 3 * a (n - 8) + 2 * a (n - 9) - a (n - 10) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m + 10 := ⟨n-10,by omega⟩
  have h := q8 m
  unfold q3 at h
  simp only [Nat.add_assoc,Nat.reduceAdd,Nat.reduceSubDiff] at h ⊢
  linear_combination h

end A025093Proof

open A025093Proof PowerSeries OMA.S_oeis_a025093 in
theorem OMA.solution : type_of% @OMA.S_oeis_a025093.main := by
  refine ⟨fun n hn => q9 n (by omega),?_⟩
  ring_nf
  ext (_|n)
  · simp; decide
  simp only [map_add,map_sub,map_neg,← map_ofNat C,coeff_mul_C,
    coeff_X_pow_mul',coeff_succ_X_mul,coeff_X_pow,coeff_X,coeff_mk]
  by_cases hn : 9 ≤ n
  · simp (disch := omega) only [if_pos,if_neg]
    have h := q9 (n+1) (by omega)
    rw [Nat.add_sub_cancel] at h
    linear_combination h
  · interval_cases n <;> decide +kernel
