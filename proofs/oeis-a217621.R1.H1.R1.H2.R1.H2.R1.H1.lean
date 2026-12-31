import OMAReductions.R_oeis_a217621_R1_H1_R1_H2_R1_H2_R1

-- Proof oeis-a217621.R1.H1.R1.H2.R1.H2.R1.H1:
-- Vacuous: 735 < p ≤ 1470 and y^2 = 2 * p + 1939 force 59 ≤ y ≤ 69 with y odd.
-- Checking y ∈ {59, 61, 63, 65, 67, 69} gives p ∈ {771, 891, 1015, 1143, 1275, 1411},
-- none of which is prime (divisible by 3, 3, 5, 3, 3, and 17 respectively).
-- Agent: Antigravity
-- Model: Gemini

theorem OMA.solution :
    OMA.R_oeis_a217621_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi hp _ ⟨y, hy⟩
  have hylo : 59 ≤ y := by nlinarith
  have hyhi : y ≤ 69 := by nlinarith
  have hyodd : y % 2 = 1 := by
    have : y * y = 2 * p + 1939 := by rw [← sq]; exact hy
    have hcases : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases hcases with h0 | h1
    · have hm : (y * y) % 2 = 0 := by rw [Nat.mul_mod, h0]
      omega
    · exact h1
  interval_cases y
  · have : p = 771 := by omega
    subst this; exact absurd (by norm_num : ¬ Nat.Prime 771) (by exact not_not.mpr hp)
  · omega
  · have : p = 891 := by omega
    subst this; exact absurd (by norm_num : ¬ Nat.Prime 891) (by exact not_not.mpr hp)
  · omega
  · have : p = 1015 := by omega
    subst this; exact absurd (by norm_num : ¬ Nat.Prime 1015) (by exact not_not.mpr hp)
  · omega
  · have : p = 1143 := by omega
    subst this; exact absurd (by norm_num : ¬ Nat.Prime 1143) (by exact not_not.mpr hp)
  · omega
  · have : p = 1275 := by omega
    subst this; exact absurd (by norm_num : ¬ Nat.Prime 1275) (by exact not_not.mpr hp)
  · omega
  · have : p = 1411 := by omega
    subst this; exact absurd (by norm_num : ¬ Nat.Prime 1411) (by exact not_not.mpr hp)
