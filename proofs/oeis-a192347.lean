import OMAStatements.S_oeis_a192347
import Mathlib

open Polynomial Finset
open OMA.S_oeis_a192347

noncomputable def w (i : ℕ) : ℤ[X] := if Even i then (X + 2) ^ (i / 2) else 0

noncomputable def A (s n : ℕ) := ∑ i ∈ range (n + 1), (n.choose i : ℤ[X]) * (X ^ (n - i) * w (i + s))

theorem OMA.solution : type_of% @OMA.S_oeis_a192347.main := by
  have P s n : A s (n + 1) = X * A s n + A (s + 1) n := by
    simp only [A, sum_choose_succ_mul fun i j => X ^ j * w (i + s), mul_sum]
    congr 1 <;> apply sum_congr rfl <;> grind [Nat.sub_add_comm]
  have W n : A 2 n = (X + 2) * A 0 n := by
    simp [A, mul_sum, w, Nat.even_add, pow_succ, mul_left_comm, mul_comm]
  have R n : p (n + 2) = 2 * X * p (n + 1) - (X ^ 2 - X - 2) * p n := by
    grind [show ∀ n, p n = A 0 n by simp [p, A, w, mul_assoc]]
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have : p (m + 4) = (2 : ℤ) • p (m + 3) + (6 : ℤ) • p (m + 2) - (2 : ℤ) • p (m + 1) - p m + (X ^ 2 - X - 1) * (p m + 3 * p (m + 2) - (2 * X - 2) * p (m + 1)) := by
    simp
    grind [R m, R (m + 1), R (m + 2)]
  simp [a, this, add_modByMonic, sub_modByMonic, smul_modByMonic, self_mul_modByMonic (show (X ^ 2 - X - 1 : ℤ[X]).Monic by monicity!), -zsmul_eq_mul]
