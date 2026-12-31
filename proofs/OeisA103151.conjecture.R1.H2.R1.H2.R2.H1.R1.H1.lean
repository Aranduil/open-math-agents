import OMAReductions.R_OeisA103151_conjecture_R1_H2_R1_H2_R2_H1_R1

-- Step OeisA103151.conjecture.R1.H2.R1.H2.R2.H1.R1.H1: for every even k ≤ 300 with 12k+5 composite there are u + v = k with u < 32 or v < 32
-- and 6u+5, 12v+1 both prime (computer search), so the hypothesis fails.

theorem OMA.solution : OMA.R_OeisA103151_conjecture_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro k h1 h2 h3 h4
  interval_cases k
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 0 6 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 1 9 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 2 16 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 0 20 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 0 28 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 1 29 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 0 34 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 0 36 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 2 38 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 6 38 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 0 48 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 0 50 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 1 51 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 1 59 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 1 61 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 1 69 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 1 71 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 1 73 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 3 73 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 2 78 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 4 78 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 0 86 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 1 89 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 0 94 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 0 96 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 0 100 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 0 104 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 0 110 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 2 110 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 1 115 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 3 115 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 1 119 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 1 121 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 2 124 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 4 124 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 1 129 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 3 129 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 0 138 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 1 139 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 0 146 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 0 148 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 0 150 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 2 150 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 4 150 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 4 156 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 0 168 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 1 169 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 0 174 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 0 176 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 0 180 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 2 180 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 3 185 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 0 190 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 1 199 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 3 199 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 1 203 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 2 206 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 0 210 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 1 213 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 0 216 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 2 218 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 4 218 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 0 226 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 1 229 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 1 233 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 2 238 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 1 243 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 2 246 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 0 250 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 2 250 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 0 254 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 1 255 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 3 255 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 0 260 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 2 260 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 0 264 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 1 265 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 1 269 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 1 271 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 3 271 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 0 276 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 2 276 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 0 280 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 0 286 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 1 289 (by norm_num) (by norm_num))
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 3 289 (by norm_num) (by norm_num))
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd (by norm_num) h3
  · omega
  · exact absurd ⟨by norm_num, by norm_num⟩ (h4 6 294 (by norm_num) (by norm_num))
