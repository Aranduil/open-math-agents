import OMAReductions.R_oeis_a352346_R1_H2_R1

open OMA.S_oeis_a352346

private theorem a061078_29 : a061078 29 = 320 := by decide

private theorem a061077_28 : a061077 28 = 320 := by decide

theorem OMA.solution : OMA.R_oeis_a352346_R1_H2_R1.H1 := by
  intro B hB
  refine ⟨29, by omega, by rw [a061078_29]; omega, ?_⟩
  intro m₀
  refine ⟨max m₀ 1, le_max_left m₀ 1, ?_⟩
  have hmem : 28 ∈ {j : ℕ | 0 < j ∧ a061077 j ≡ a061078 29 [MOD 2 ^ (6 * (max m₀ 1 + 1))]} := by
    refine ⟨by omega, ?_⟩
    rw [a061077_28, a061078_29]
  have hle : sInf {j : ℕ | 0 < j ∧ a061077 j ≡ a061078 29 [MOD 2 ^ (6 * (max m₀ 1 + 1))]} ≤ 28 :=
    Nat.sInf_le hmem
  have h10 : 10 ≤ 10 ^ max m₀ 1 := by
    calc
      10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ max m₀ 1 := Nat.pow_le_pow_right (by omega) (le_max_right m₀ 1)
  omega
