import OMAReductions.R_Mathoverflow17560_mathoverflow_17560_R2_H2_R1_H2_R1_H2_R1

-- Credit: @sashaMSU
-- Compare a common real exponent with rational cuts p/q by integer
-- exponentiation. The single gap of width two contains 729 = 3^6.
private def cuts17560 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(606, 659, 113, 2199, 377),
    (623, 41, 7, 662, 113),
    (640, 100, 17, 653, 111),
    (658, 697, 118, 254, 43),
    (675, 255, 43, 172, 29),
    (693, 518, 87, 131, 22),
    (711, 263, 44, 269, 45),
    (728, 6, 1, 6, 1),
    (747, 271, 45, 259, 43),
    (765, 411, 68, 272, 45),
    (783, 279, 46, 734, 121),
    (802, 140, 23, 347, 57),
    (821, 507, 83, 281, 46),
    (840, 190, 31, 331, 54),
    (859, 535, 87, 123, 20),
    (878, 327, 53, 290, 47),
    (898, 1337, 216, 130, 21),
    (917, 267, 43, 385, 62),
    (937, 218, 35, 299, 48),
    (957, 681, 109, 756, 121),
    (977, 94, 15, 539, 86),
    (997, 1257, 200, 44, 7),
    (1017, 353, 56, 498, 79),
    (1038, 550, 87, 373, 59),
    (1058, 336, 53, 970, 153),
    (1079, 89, 14, 782, 123),
    (1100, 51, 8, 2735, 429),
    (1121, 326, 51, 505, 79),
    (1143, 2051, 320, 391, 61),
    (1164, 392, 61, 437, 68),
    (1185, 335, 52, 960, 149)]

private theorem brackets17560 (m : ℕ) (lo : 56 < m) (hi : m < 88) :
    ∃ k p q r s : ℕ, k^q < 3^p ∧ 2^p ≤ m^q ∧
      3^r < (if k = 728 then 730 else k+1)^s ∧ m^s ≤ 2^r := by
  have check : ((List.range' 57 31).all fun i =>
      let (k,p,q,r,s) := cuts17560[i-57]?.getD (0,0,0,0,0)
      decide (k^q < 3^p ∧ 2^p ≤ i^q ∧
        3^r < (if k = 728 then 730 else k+1)^s ∧ i^s ≤ 2^r)) = true := by decide +kernel
  have H := List.all_eq_true.mp check m
    (List.mem_range'.mpr ⟨m-57,by omega,by omega⟩)
  generalize cuts17560[m-57]?.getD (0,0,0,0,0) = t at H
  obtain ⟨k,p,q,r,s⟩ := t
  exact ⟨k,p,q,r,s,of_decide_eq_true H⟩

theorem OMA.solution : OMA.R_Mathoverflow17560_mathoverflow_17560_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi nd m hm
  let x := Real.log n / Real.log 3
  have hn : (3:ℝ)^x = n := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    unfold x
    rw [mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<3)).ne',
      Real.exp_log (by exact_mod_cast (show 0 < n by omega))]
  have lower (k p q : ℕ) (h : k^q < 3^p) (g : 2^p ≤ m^q) : k < n := by
    have H : (2:ℝ)^(p:ℝ) ≤ 2^(x*q) := by
      rw [Real.rpow_natCast, Real.rpow_mul_natCast (by norm_num), show (2:ℝ)^x = m from hm]
      exact_mod_cast g
    have G := (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<3)).mpr
      ((Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)).mp H)
    rw [Real.rpow_natCast, Real.rpow_mul_natCast (by norm_num), hn] at G
    by_contra! hnk
    exact h.not_ge ((show 3^p ≤ n^q by exact_mod_cast G).trans (Nat.pow_le_pow_left hnk q))
  have upper (k p q : ℕ) (h : 3^p < k^q) (g : m^q ≤ 2^p) : n < k := by
    have H : (2:ℝ)^(x*q) ≤ 2^(p:ℝ) := by
      rw [Real.rpow_natCast, Real.rpow_mul_natCast (by norm_num), show (2:ℝ)^x = m from hm]
      exact_mod_cast g
    have G := (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<3)).mpr
      ((Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)).mp H)
    rw [Real.rpow_natCast, Real.rpow_mul_natCast (by norm_num), hn] at G
    by_contra! hkn
    exact h.not_ge ((Nat.pow_le_pow_left hkn q).trans (show n^q ≤ 3^p by exact_mod_cast G))
  have ml : 56 < m := by
    by_contra! h
    exact (upper 590 784 135 (by decide +kernel)
      ((Nat.pow_le_pow_left h 135).trans (by decide +kernel))).not_ge (by omega)
  have mu : m < 88 := by
    by_contra! h
    exact (lower 1207 394 61 (by decide +kernel)
      (le_trans (by decide +kernel : 2^394 ≤ (88:ℕ)^61) (Nat.pow_le_pow_left h 61))).not_ge
      (by omega)
  obtain ⟨k,p,q,r,s,A,B,C,D⟩ := brackets17560 m ml mu
  have L := lower k p q A B
  have U := upper _ r s C D
  split at U <;> omega
