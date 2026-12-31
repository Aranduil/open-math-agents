import OMAReductions.R_oeis_a131618_R1
import Mathlib
-- Credit: @LordMike

set_option maxHeartbeats 4000000 in
theorem T : ∀ c < 201, ∀ i < 250, 250 * c + i ≤ 106 ∨ ∃ j < 120,
    10 ^ j ≤ 3 ^ (250 * c + i) ∧ 3 ^ (250 * c + i) / 10 ^ j % 10 = 4 := by
  intro c hc
  interval_cases c <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a131618_R1.H1 := ⟨by decide +kernel, fun n h1 h2 => by
  have t := T (n / 250) (by omega) (n % 250) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod] at t
  obtain ⟨j, -, a, b⟩ := t.resolve_left (by omega)
  have l := (Nat.lt_digits_length_iff (by norm_num) _).2 a
  have := List.getElem_mem l
  rwa [← List.getD_eq_getElem _ 0 l, Nat.getD_digits _ _ (by norm_num), b] at this⟩
