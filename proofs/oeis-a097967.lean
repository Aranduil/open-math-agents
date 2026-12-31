import OMAStatements.S_oeis_a097967
import Mathlib

-- Recurrence proof by @midnitefox. Shortened by @AlfredMelson using the range-sum identity.
open Finset OMA.S_oeis_a097967 in
theorem OMA.solution : type_of% @OMA.S_oeis_a097967.main := by
  have b (f : ℕ → ℤ) (n : ℕ) :=
    sum_range_eq_add_Ico f (show 0 < n + 1 by omega)
  simp only [Ico_add_one_right_eq_Icc] at b
  let Q (n : ℕ) := ∑ k ∈ range (n + 1), (n.descFactorial k : ℤ)
  have q (n : ℕ) : Q (n + 1) = (n + 1) * Q n + 1 := by
    unfold Q
    rw [sum_range_succ' _ (n + 1), mul_sum]
    simp only [Nat.succ_descFactorial_succ, Nat.descFactorial_zero]
    push_cast
    rfl
  have ha (n : ℕ) : a n = Q n + 2 ^ n - 2 := by
    have h1 := b (fun k => (n.descFactorial k : ℤ)) n
    have h2 := b (fun k => (n.choose k : ℤ)) n
    rw [← Nat.cast_sum, Nat.sum_range_choose] at h2
    simp at h1 h2
    unfold Q
    rw [a, sum_add_distrib]
    linarith
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [ha, q]
  ring
