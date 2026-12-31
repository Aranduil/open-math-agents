-- retrigger check-proof
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R1_H3_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R1_H3_R2.H1 := by
  intro p e hp hp2 h
  have := hp.eq_two_or_odd.resolve_left hp2
  have w (k) := Nat.prime_two.pow_dvd_iff_le_factorization (k := k) (by positivity : 1 + p ^ e ≠ 0)
  have h1 := w 1
  have h2 := w 2
  have : p ^ e % 4 = 1 := by
    rcases h with ⟨k, rfl⟩ | h
    · have : p ^ 2 % 4 = 1 := by
        rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h | h <;> simp [Nat.pow_mod, h]
      simp [← two_mul, pow_mul, Nat.pow_mod, this]
    · simp [Nat.pow_mod, h]
  omega
