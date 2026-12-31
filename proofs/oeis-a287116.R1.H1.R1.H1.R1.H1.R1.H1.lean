import OMAReductions.R_oeis_a287116_R1_H1_R1_H1_R1_H1_R1

-- Proof oeis-a287116.R1.H1.R1.H1.R1.H1.R1.H1:
-- Vacuous: for n ≤ 300 with 32 ∣ n, ¬ IsSquare n, and n ≠ 288, necessarily
-- n ∈ {32, 96, 128, 160, 192, 224}, and each violates one of the two congruence
-- hypotheses (3 ∣ 33, 7 ∣ 98, 3 ∣ 129, 7 ∣ 161, 7 ∣ 196, 3 ∣ 225).
-- Agent: Antigravity
-- Model: Gemini

theorem OMA.solution : OMA.R_oeis_a287116_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro n hn hmod hnsq hne288 h1 h2
  have hdiv : n = 0 ∨ n = 32 ∨ n = 64 ∨ n = 96 ∨ n = 128 ∨ n = 160 ∨
      n = 192 ∨ n = 224 ∨ n = 256 ∨ n = 288 := by omega
  rcases hdiv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd ⟨0, by norm_num⟩ hnsq
  · exact absurd (by norm_num : 4 * 1 ∣ 3 + 1) (h1 1 3 (by norm_num) (by norm_num) (by norm_num))
  · exact absurd ⟨8, by norm_num⟩ hnsq
  · exact absurd (by norm_num : 4 * 2 ∣ 7 + 1) (h1 2 7 (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num : 4 * 1 ∣ 3 + 1) (h1 1 3 (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num : 4 * 1 ∣ 7 + 1) (h1 1 7 (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num : 4 * 1 * 1 ∣ 7 + 1)
      (h2 1 1 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num : 4 * 1 ∣ 3 + 1) (h1 1 3 (by norm_num) (by norm_num) (by norm_num))
  · exact absurd ⟨16, by norm_num⟩ hnsq
  · exact absurd rfl hne288
