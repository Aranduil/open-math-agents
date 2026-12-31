import OMAReductions.R_mo_491563_c2_R1
import Mathlib

-- Credit: @GusEllerm

-- Credit: @bigdegenenergy

namespace OMA.P_mo_491563_c2_R1_H2

lemma sq_mod_four_ne_three (x : ℕ) : x ^ 2 % 4 ≠ 3 := by
  rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with h | h
  · obtain ⟨q, rfl⟩ : ∃ q, x = 2 * q := ⟨x / 2, by omega⟩
    have hsq : (2 * q) ^ 2 = 4 * (q * q) := by ring
    omega
  · obtain ⟨q, rfl⟩ : ∃ q, x = 2 * q + 1 := ⟨x / 2, by omega⟩
    have hsq : (2 * q + 1) ^ 2 = 4 * (q * q + q) + 1 := by ring
    omega

end OMA.P_mo_491563_c2_R1_H2

theorem OMA.solution : OMA.R_mo_491563_c2_R1.H2 := by
  intro n b e _ _ hev hmod heq
  have hk : e = e / 2 * 2 := by omega
  rw [heq, hk, pow_mul] at hmod
  exact OMA.P_mo_491563_c2_R1_H2.sq_mod_four_ne_three (b ^ (e / 2)) hmod
