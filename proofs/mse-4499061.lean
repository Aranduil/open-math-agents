import OMAStatements.S_mse_4499061
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4499061.main := by
  intro p hp h2
  obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m + 1 := by
    rcases hp.eq_two_or_odd' with h | ⟨m, hm⟩
    · exact absurd h h2
    · exact ⟨m, hm⟩
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; exact absurd hp Nat.not_prime_one
    · exact h
  have e1 : (2 * m + 1 - 1) / 2 = m := by omega
  simp only [e1]
  obtain ⟨r, hr⟩ : ∃ r, 2 ^ m = 2 * r + 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    refine ⟨2 ^ k - 1, ?_⟩
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]; omega
  have e2 : 2 ^ (2 * m + 1) = 2 * (2 ^ m * 2 ^ m) := by ring
  have e3 : 2 ^ (2 * m + 1 - 1) = 2 ^ m * 2 ^ m := by
    rw [show 2 * m + 1 - 1 = m + m by omega, pow_add]
  rw [e2, e3, hr]
  refine ⟨?_, ?_, ?_⟩
  · have hQ : (2 * r + 2) * (2 * r + 2) = 4 * (r * r) + 8 * r + 4 := by ring
    have hP : (2 * r + 2 + 1) * (2 * r + 2 - 1) = 4 * (r * r) + 8 * r + 3 := by
      rw [show 2 * r + 2 - 1 = 2 * r + 1 by omega]; ring
    rw [hQ, hP]
    generalize r * r = s
    omega
  · omega
  · rw [show 2 * r + 2 - 1 = 2 * r + 1 by omega, show 2 * r + 2 + 1 = 2 + (2 * r + 1) by omega,
      Nat.coprime_add_self_left, Nat.coprime_two_left]
    exact ⟨r, rfl⟩
