import OMAStatements.S_oeis_a193658
import Mathlib

open Finset
open OMA.S_oeis_a193658

def A (s n : ℕ) := ∑ k ∈ range (n + 1), (n.choose k : ℤ) * r (n - k + s)

theorem OMA.solution : type_of% @OMA.S_oeis_a193658.main := by
  have R k : r (k + 1) = ∑ j ∈ range (k + 1), (2 * k - j) * r j := by
    rw [r, ← sum_range_reflect]
    apply sum_congr rfl
    grind
  have P s n : A s (n + 1) = A (s + 1) n + A s n := by
    rw [A, sum_choose_succ_mul fun _ j => r (j + s)]
    congr 1
    apply sum_congr rfl
    grind
  have E n : ∀ s, A (s + 3) (n + 1) = (s + 4) * A (s + 2) (n + 1) - s * A (s + 1) (n + 1) + (n + 1) * (A (s + 3) n - A (s + 2) n) := by
    induction n with intro s
    | zero => simp [P]; simp [A, R, sum_range_succ, sub_mul, ← mul_sum]; ring
    | succ n h => have := h s; have := h (s + 1); simp [P] at *; grind
  have F n : a n = A 0 n := rfl
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have := E m 0
  simp [P, F] at *
  grind
