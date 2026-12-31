import OMAReductions.R_oeis_a037225_R2_H1_R1

-- Step oeis-a037225.R2.H1.R1.H1: prime 2n+1 contradict the divisor hypothesis; for composite 2n+1 <= 601 the kernel checks that phi(2n+1) does not divide 2n.

theorem OMA.solution : OMA.R_oeis_a037225_R2_H1_R1.H1 := by
  intro n hn h
  interval_cases n
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 1 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 2 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 3 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 5 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 6 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 8 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 9 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 11 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 14 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 15 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 18 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 20 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 21 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 23 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 26 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 29 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 30 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 33 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 35 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 36 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 39 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 41 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 44 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 48 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 50 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 51 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 53 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 54 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 56 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 63 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 65 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 68 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 69 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 74 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 75 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 78 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 81 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 83 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 86 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 89 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 90 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 95 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 96 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 98 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 99 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 105 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 111 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 113 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 114 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 116 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 119 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 120 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 125 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 128 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 131 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 134 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 135 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 138 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 140 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 141 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 146 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 153 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 155 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 156 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 158 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 165 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 168 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 173 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 174 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 176 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 179 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 183 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 186 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 189 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 191 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 194 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 198 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 200 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 204 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 209 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 210 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 215 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 216 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 219 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 221 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 224 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 228 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 230 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 231 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 233 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 239 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 243 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 245 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 249 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 251 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 254 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 260 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 261 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 270 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 273 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 278 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 281 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 284 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 285 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 288 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 293 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 296 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · decide +kernel
  · decide +kernel
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 299 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
  · obtain ⟨d, hd, h1, h2⟩ := h
    have := (show Nat.Prime (2 * 300 + 1) by norm_num).eq_one_or_self_of_dvd d hd
    omega
