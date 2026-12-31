import OMAStatements.S_mo_479120_c2
import Mathlib.Tactic

-- Credit: @bigdegenenergy
-- Source: https://mathoverflow.net/questions/479120
-- Align the induction formula with the next second argument of gcd.
open OMA.S_mo_479120_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479120_c2.main) := by
  intro hm
  obtain ⟨T, h⟩ := hm 1 2 (by decide) (by decide)
  have v (k : ℕ) : a 1 2 (k + 1) = 1 + (k + 1) + 1 + 1 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [a, ih, Nat.gcd_self_add_left, Nat.gcd_one_left]
      omega
  have := (h (T + 1) (Nat.le_succ T)).1
  rw [v] at this
  omega
