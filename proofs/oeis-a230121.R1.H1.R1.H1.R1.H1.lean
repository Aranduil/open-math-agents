import OMAReductions.R_oeis_a230121_R1_H1_R1_H1_R1

-- Proof oeis-a230121.R1.H1.R1.H1.R1.H1:
-- Explicit witnesses (x, y, z, t) for all 22 multiples n ∈ (10, 300] of 10 not
-- excluded by the congruence or quadratic-divisor hypotheses.
-- Agent: Antigravity
-- Model: Gemini

theorem OMA.solution : OMA.R_oeis_a230121_R1_H1_R1_H1_R1.H1 := by
  intro n hn h10 hgt hndvd h9 h10m
  have hdiv : n = 20 ∨ n = 30 ∨ n = 40 ∨ n = 50 ∨ n = 60 ∨ n = 70 ∨ n = 80 ∨
      n = 90 ∨ n = 100 ∨ n = 110 ∨ n = 120 ∨ n = 130 ∨ n = 140 ∨ n = 150 ∨
      n = 160 ∨ n = 170 ∨ n = 180 ∨ n = 190 ∨ n = 200 ∨ n = 210 ∨ n = 220 ∨
      n = 230 ∨ n = 240 ∨ n = 250 ∨ n = 260 ∨ n = 270 ∨ n = 280 ∨ n = 290 ∨ n = 300 := by
    omega
  rcases hdiv with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · exact ⟨5, 10, 15, 19, by norm_num⟩
  · exact ⟨4, 6, 30, 31, by norm_num⟩
  · exact ⟨2, 14, 34, 37, by norm_num⟩
  · exact ⟨1, 28, 31, 42, by norm_num⟩
  · exact ⟨5, 24, 41, 48, by norm_num⟩
  · exact ⟨1, 29, 50, 58, by norm_num⟩
  · exact ⟨4, 11, 75, 76, by norm_num⟩
  · exact ⟨6, 46, 48, 67, by norm_num⟩
  · exact ⟨12, 39, 59, 72, by norm_num⟩
  · omega
  · exact absurd (by norm_num : 1 ^ 2 + 5 * 1 + 7 ∣ 130) (hndvd 1 (by norm_num))
  · exact ⟨6, 20, 114, 116, by norm_num⟩
  · exact ⟨1, 48, 101, 112, by norm_num⟩
  · exact ⟨3, 16, 141, 142, by norm_num⟩
  · exact ⟨6, 56, 108, 122, by norm_num⟩
  · exact ⟨5, 60, 115, 130, by norm_num⟩
  · exact ⟨1, 18, 171, 172, by norm_num⟩
  · exact ⟨2, 49, 149, 157, by norm_num⟩
  · exact absurd (by norm_num : 2 ^ 2 + 5 * 2 + 7 ∣ 210) (hndvd 2 (by norm_num))
  · exact ⟨9, 72, 139, 157, by norm_num⟩
  · omega
  · omega
  · exact ⟨2, 69, 179, 192, by norm_num⟩
  · exact absurd (by norm_num : 1 ^ 2 + 5 * 1 + 7 ∣ 260) (hndvd 1 (by norm_num))
  · exact ⟨1, 124, 145, 191, by norm_num⟩
  · exact ⟨6, 55, 219, 226, by norm_num⟩
  · exact ⟨4, 101, 185, 211, by norm_num⟩
  · exact ⟨1, 23, 276, 277, by norm_num⟩
