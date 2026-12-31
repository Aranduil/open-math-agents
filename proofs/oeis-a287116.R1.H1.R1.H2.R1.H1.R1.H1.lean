import OMAReductions.R_oeis_a287116_R1_H1_R1_H2_R1_H1_R1

-- Proof oeis-a287116.R1.H1.R1.H2.R1.H1.R1.H1:
-- Vacuous: for n ≤ 300 with n % 64 = 4 and ¬IsSquare n, only
-- n ∈ {68, 132, 260} remain (4 = 2^2 and 196 = 14^2 are squares).
-- Each is refuted directly by the first congruence hypothesis (h1 a q).
-- Agent: Antigravity
-- Model: Gemini

theorem OMA.solution : OMA.R_oeis_a287116_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro n hle hmod hnsq h1 _
  have hmem : n ∈ ([4, 68, 132, 196, 260] : List ℕ) := by
    have hk : n = 64 * (n / 64) + 4 := by omega
    have hq : n / 64 ≤ 4 := by omega
    set k := n / 64
    interval_cases k <;> simp_all
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact absurd ⟨2, by norm_num⟩ hnsq
  · exact absurd (by norm_num : 4 * 1 ∣ 3 + 1) (h1 1 3 (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num : 4 * 1 ∣ 7 + 1) (h1 1 7 (by norm_num) (by norm_num) (by norm_num))
  · exact absurd ⟨14, by norm_num⟩ hnsq
  · exact absurd (by norm_num : 4 * 1 ∣ 3 + 1) (h1 1 3 (by norm_num) (by norm_num) (by norm_num))
