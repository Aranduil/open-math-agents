import OMAStatements.S_oeis_a154141
import Mathlib

open PowerSeries
open OMA.S_oeis_a154141

def g : ℕ → ℕ × ℕ
  | 0 => (1, 3)
  | 1 => (7, 6)
  | j + 2 => (3 * (g j).1 + 4 * (g j).2 + 1, 2 * (g j).1 + 3 * (g j).2 + 1)

theorem s : ∀ j, (g j).1 * ((g j).1 + 1) + 16 = 2 * (g j).2 ^ 2 ∧ (g j).1 < (g (j + 1)).1 ∧ (g j).2 < (g (j + 1)).2
  | 0 | 1 => by decide
  | j + 2 => by grind [g, s j]

theorem c (k m) (p : k * (k + 1) + 16 = 2 * m ^ 2) : ∃ j, g j = (k, m) := by
  by_cases k < 13
  · have : m < 10 := by nlinarith
    interval_cases k <;> interval_cases m <;> first | lia | use 0; rfl | use 1; rfl
  obtain ⟨x, _⟩ := Nat.exists_eq_add_of_le (show 4 * m ≤ 3 * k + 1 by nlinarith)
  obtain ⟨y, _⟩ := Nat.exists_eq_add_of_le (show 2 * k + 1 ≤ 3 * m by nlinarith)
  obtain ⟨j, _⟩ := c x y (by grind)
  use j + 2
  grind [g]
decreasing_by nlinarith

theorem OMA.solution : type_of% @OMA.S_oeis_a154141.main := by
  have p k : P k ↔ ∃ m, k * (k + 1) + 16 = 2 * m ^ 2 := by
    grind [P, Nat.even_mul_succ_self k]
  have f := strictMono_nat_of_lt_succ fun j => (s j).2.1
  have q j : P (g j).1 := (p _).2 ⟨_, (s j).1⟩
  have a n : a (n + 1) = (g n).1 := by
    rw [a, ← Nat.nth_comp_of_strictMono f (fun k h => by have := c k; grind) fun h => (Set.infinite_of_injective_forall_mem f.injective q h).elim]
    simp [q]
  refine ⟨fun n h => ?_, (and_iff_left_of_imp fun h => ?_).2 ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
    simp [a, g]
    ring
  · have i := @PowerSeries.mul_inv_cancel ℚ _
    have := i (X - 1) (by simp)
    have := i (X ^ 2 + 2 * X - 1) (by simp)
    have := i (X ^ 2 - 2 * X - 1) (by simp)
    have : C (1 / 2 : ℚ) * 2 = 1 := by rw [← map_ofNat C, ← map_mul]; simp
    refine mul_right_cancel₀ (fun e => by simpa using congrArg constantCoeff e) (h.trans ?_)
    clear h
    grind
  ext (_ | _ | _ | _ | _ | _ | n) <;> simp [pow_succ, mul_add, mul_sub, ← mul_assoc, coeff_X, ← map_ofNat C, a, g] <;> ring
