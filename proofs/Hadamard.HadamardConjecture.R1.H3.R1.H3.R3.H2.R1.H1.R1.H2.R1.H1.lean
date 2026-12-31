import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic.NormNum.Prime

theorem OMA.solution : OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H1_R1_H2_R1.H1 := by
  intro k hk hodd _ _ _ _ _ hpp hmod4 hno _ _ _ _ hnp
  exfalso
  rw [isPrimePow_nat_iff] at hpp
  obtain ⟨p, m, hp, hm, rfl⟩ := hpp
  have hm2 : 2 ≤ m := by
    by_contra h
    have hm1 : m = 1 := by omega
    subst hm1
    exact hnp (by simpa using hp)
  have hp3 : 3 ≤ p := by
    have h2 : 2 ≤ p := hp.two_le
    by_contra h
    have hp2 : p = 2 := by omega
    subst hp2
    have h4 : 4 ∣ 2 ^ m := by
      have : 2 ^ 2 ∣ 2 ^ m := Nat.pow_dvd_pow 2 hm2
      simpa using this
    omega
  have hp17 : p ≤ 17 := by
    have : p ^ 2 ≤ 300 := le_trans (Nat.pow_le_pow_right hp.pos hm2) hk
    nlinarith
  have hm5 : m ≤ 5 := by
    by_contra h
    have h6 : 3 ^ 6 ≤ p ^ m := le_trans (Nat.pow_le_pow_right (by omega) (by omega : 6 ≤ m))
      (Nat.pow_le_pow_left hp3 m)
    omega
  have hp_mem : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 := by
    have h1 : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨
        p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 := by omega
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · exfalso; have := hp.eq_one_or_self_of_dvd 2 (by omega); omega
    · omega
    · exfalso; have := hp.eq_one_or_self_of_dvd 2 (by omega); omega
    · omega
    · exfalso; have := hp.eq_one_or_self_of_dvd 2 (by omega); omega
    · exfalso; have := hp.eq_one_or_self_of_dvd 3 (by omega); omega
    · exfalso; have := hp.eq_one_or_self_of_dvd 2 (by omega); omega
    · omega
    · exfalso; have := hp.eq_one_or_self_of_dvd 2 (by omega); omega
    · omega
    · exfalso; have := hp.eq_one_or_self_of_dvd 2 (by omega); omega
    · exfalso; have := hp.eq_one_or_self_of_dvd 3 (by omega); omega
    · exfalso; have := hp.eq_one_or_self_of_dvd 2 (by omega); omega
    · omega
  have hm_mem : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  have hcases : p ^ m = 9 ∨ p ^ m = 25 ∨ p ^ m = 49 ∨ p ^ m = 81 ∨
      p ^ m = 121 ∨ p ^ m = 125 ∨ p ^ m = 169 ∨ p ^ m = 289 := by
    rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hm_mem with rfl | rfl | rfl | rfl <;>
    (try norm_num at hk) <;> (try norm_num at hmod4) <;> decide
  rcases hcases with h | h | h | h | h | h | h | h
  · exact hno ⟨0, 7, Nat.Prime.isPrimePow (by norm_num), by norm_num, by omega⟩
  · exact hno ⟨0, 23, Nat.Prime.isPrimePow (by norm_num), by norm_num, by omega⟩
  · exact hno ⟨0, 47, Nat.Prime.isPrimePow (by norm_num), by norm_num, by omega⟩
  · exact hno ⟨0, 79, Nat.Prime.isPrimePow (by norm_num), by norm_num, by omega⟩
  · exact hno ⟨1, 59, Nat.Prime.isPrimePow (by norm_num), by norm_num, by omega⟩
  · exact hno ⟨1, 61, Nat.Prime.isPrimePow (by norm_num), by norm_num, by omega⟩
  · exact hno ⟨0, 167, Nat.Prime.isPrimePow (by norm_num), by norm_num, by omega⟩
  · exact hno ⟨2, 71, Nat.Prime.isPrimePow (by norm_num), by norm_num, by omega⟩
