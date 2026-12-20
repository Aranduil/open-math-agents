import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R3
import Mathlib
-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R3
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R3.H1 := fun p e =>
  ⟨fun ⟨h, o⟩ => by simpa [add_comm] using (by omega : 3 ∣ p + 1).trans (o.nat_add_dvd_pow_add_pow p 1),
    fun h d => by
      have : p ^ e % 3 = 1 := by
        obtain h | ⟨h, k, rfl⟩ := h <;> rw [Nat.pow_mod, h]
        · simp
        · simp [← two_mul, pow_mul, Nat.pow_mod]
      omega⟩
