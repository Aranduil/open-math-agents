import OMAReductions.R_BealConjecture_beal_conjecture_R3_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1

-- Credit: @s618392 (step BealConjecture.beal_conjecture.R3.H4.R1.H3.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1 has the same statement; proof copied from merged proofs/BealConjecture.beal_conjecture.R3.H3.R2.H3.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1.lean, credit lines of its authors kept below)

theorem oma_no_sq (p : ℕ) (hp : 0 < p) (s c : ℤ) (h : s ^ 2 = c)
    (hc : ∀ r : ℕ, r < p → ((r : ℤ) * r - c) % (p : ℤ) ≠ 0) : False := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have h1 : 0 ≤ s % (p : ℤ) := Int.emod_nonneg s (ne_of_gt hpz)
  have h2 : s % (p : ℤ) < p := Int.emod_lt_of_pos s hpz
  have hr : (((s % (p : ℤ)).toNat : ℕ) : ℤ) = s % (p : ℤ) := Int.toNat_of_nonneg h1
  have hlt : (s % (p : ℤ)).toNat < p := by
    have : (((s % (p : ℤ)).toNat : ℕ) : ℤ) < (p : ℤ) := by rw [hr]; exact h2
    exact_mod_cast this
  refine hc _ hlt ?_
  rw [hr]
  have hm : (s % (p : ℤ) * (s % (p : ℤ)) - c) % (p : ℤ) = (s * s - c) % (p : ℤ) :=
    ((Int.mod_modEq s (p : ℤ)).mul (Int.mod_modEq s (p : ℤ))).sub_right c
  rw [hm, show s * s - c = 0 by rw [← h]; ring]
  exact Int.zero_emod _

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro a b t hlo hhi u x y ha0 hb7 ht hab h3b hq6 haxy hxy0 hux hcxy h3u h5u h5y h11y hx2 hy30 hy8 hm1 hm2 hm3 hu25 hb25 hb11 hb11a hb11b h2187 h625 hbx hyb hne
  have hs : (2 * (b : ℤ) - 854296875 * x ^ 10) ^ 2 =
      4 * y ^ 5 + (854296875 ^ 2 - 4 * 145964630126953125) * x ^ 20 := by
    linear_combination (-4) * hyb
  have hloZ : (300 : ℤ) < (a : ℤ) := by exact_mod_cast hlo
  have hhiZ : (a : ℤ) ≤ 600 := by exact_mod_cast hhi
  have hP1 : 60 < x * y := by nlinarith
  have hP2 : x * y ≤ 120 := by nlinarith
  clear hyb hbx h2187 h625 hb11a hb11b hb11 hb25 hu25 hm1 hm2 hm3 hy8 haxy hq6
  have hbd : (-120 ≤ x ∧ x ≤ 120) ∧ (-120 ≤ y ∧ y ≤ 120) := by
    rcases lt_or_gt_of_ne (show x ≠ 0 by rintro rfl; simp at hP1) with hxn | hxp
    · have hyn : y < 0 := by nlinarith
      have hyl : -120 ≤ y := by
        nlinarith [mul_nonneg (show (0:ℤ) ≤ -x - 1 by omega) (show (0:ℤ) ≤ -y by omega)]
      have hxl : -120 ≤ x := by
        nlinarith [mul_nonneg (show (0:ℤ) ≤ -y - 1 by omega) (show (0:ℤ) ≤ -x by omega)]
      exact ⟨⟨hxl, by omega⟩, ⟨hyl, by omega⟩⟩
    · have hyp : 0 < y := by nlinarith
      have hyu : y ≤ 120 := by
        nlinarith [mul_nonneg (show (0:ℤ) ≤ x - 1 by omega) (show (0:ℤ) ≤ y by omega)]
      have hxu : x ≤ 120 := by
        nlinarith [mul_nonneg (show (0:ℤ) ≤ y - 1 by omega) (show (0:ℤ) ≤ x by omega)]
      exact ⟨⟨by omega, hxu⟩, ⟨by omega, hyu⟩⟩
  obtain ⟨⟨hxl, hxu⟩, hyl, hyu⟩ := hbd
  interval_cases y <;> try omega
  all_goals (interval_cases x <;> try omega)
  all_goals first
    | exact oma_no_sq 7 (by norm_num) _ _ hs (by decide +kernel)
    | exact oma_no_sq 11 (by norm_num) _ _ hs (by decide +kernel)
    | exact oma_no_sq 13 (by norm_num) _ _ hs (by decide +kernel)
    | exact oma_no_sq 17 (by norm_num) _ _ hs (by decide +kernel)
    | exact oma_no_sq 19 (by norm_num) _ _ hs (by decide +kernel)
    | exact oma_no_sq 23 (by norm_num) _ _ hs (by decide +kernel)
    | exact oma_no_sq 29 (by norm_num) _ _ hs (by decide +kernel)
    | exact oma_no_sq 31 (by norm_num) _ _ hs (by decide +kernel)
    | exact oma_no_sq 37 (by norm_num) _ _ hs (by decide +kernel)
    | exact oma_no_sq 41 (by norm_num) _ _ hs (by decide +kernel)
    | exact oma_no_sq 43 (by norm_num) _ _ hs (by decide +kernel)
    | exact oma_no_sq 47 (by norm_num) _ _ hs (by decide +kernel)
    | exact oma_no_sq 53 (by norm_num) _ _ hs (by decide +kernel)
    | exact oma_no_sq 59 (by norm_num) _ _ hs (by decide +kernel)
    | exact oma_no_sq 61 (by norm_num) _ _ hs (by decide +kernel)
    | exact oma_no_sq 67 (by norm_num) _ _ hs (by decide +kernel)
    | exact oma_no_sq 71 (by norm_num) _ _ hs (by decide +kernel)
    | exact oma_no_sq 73 (by norm_num) _ _ hs (by decide +kernel)
    | exact oma_no_sq 79 (by norm_num) _ _ hs (by decide +kernel)
    | exact oma_no_sq 83 (by norm_num) _ _ hs (by decide +kernel)
    | exact oma_no_sq 89 (by norm_num) _ _ hs (by decide +kernel)
    | exact oma_no_sq 97 (by norm_num) _ _ hs (by decide +kernel)
    | exact oma_no_sq 101 (by norm_num) _ _ hs (by decide +kernel)
    | exact oma_no_sq 103 (by norm_num) _ _ hs (by decide +kernel)
    | exact oma_no_sq 107 (by norm_num) _ _ hs (by decide +kernel)
    | exact oma_no_sq 109 (by norm_num) _ _ hs (by decide +kernel)
    | exact oma_no_sq 113 (by norm_num) _ _ hs (by decide +kernel)
    | exact oma_no_sq 127 (by norm_num) _ _ hs (by decide +kernel)
    | exact oma_no_sq 131 (by norm_num) _ _ hs (by decide +kernel)
    | exact oma_no_sq 137 (by norm_num) _ _ hs (by decide +kernel)
    | exact oma_no_sq 139 (by norm_num) _ _ hs (by decide +kernel)
    | exact oma_no_sq 149 (by norm_num) _ _ hs (by decide +kernel)
