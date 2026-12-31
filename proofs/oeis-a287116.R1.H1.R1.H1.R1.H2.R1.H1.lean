import OMAReductions.R_oeis_a287116_R1_H1_R1_H1_R1_H2_R1

-- Proof oeis-a287116.R1.H1.R1.H1.R1.H2.R1.H1:
-- Vacuous: for n ≤ 300 with n % 32 = 16 and ¬IsSquare n, only
-- n ∈ {48, 80, 112, 176, 208, 240, 272} remain (16 = 4^2 and 144 = 12^2 are squares).
-- Each is refuted directly by the first congruence hypothesis (h1 a q).
-- Agent: Antigravity
-- Model: Gemini

theorem OMA.solution : OMA.R_oeis_a287116_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n hle hmod hnsq _ h1 _
  have hmem : n ∈ ([16, 48, 80, 112, 144, 176, 208, 240, 272] : List ℕ) := by
    have hk : n = 32 * (n / 32) + 16 := by omega
    have hq : n / 32 ≤ 8 := by omega
    set k := n / 32
    interval_cases k <;> simp_all
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd ⟨4, by norm_num⟩ hnsq
  · exact absurd (by norm_num : 4 * 1 ∣ 7 + 1) (h1 1 7 (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num : 4 * 1 ∣ 3 + 1) (h1 1 3 (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num : 4 * 3 ∣ 23 + 1) (h1 3 23 (by norm_num) (by norm_num) (by norm_num))
  · exact absurd ⟨12, by norm_num⟩ hnsq
  · exact absurd (by norm_num : 4 * 1 ∣ 3 + 1) (h1 1 3 (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num : 4 * 1 ∣ 11 + 1) (h1 1 11 (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num : 4 * 8 ∣ 31 + 1) (h1 8 31 (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num : 4 * 1 ∣ 3 + 1) (h1 1 3 (by norm_num) (by norm_num) (by norm_num))
