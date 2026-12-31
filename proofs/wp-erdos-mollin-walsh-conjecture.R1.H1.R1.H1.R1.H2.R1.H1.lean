import OMAReductions.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R1_H1_R1_H2_R1

private lemma dvd_y_pow {d : ℤ} (a : Pell.Solution₁ d) : ∀ n : ℕ, a.y ∣ (a ^ n).y
  | 0 => by simp [Pell.Solution₁.y_one]
  | n + 1 => by
    rw [pow_succ, Pell.Solution₁.y_mul]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left (dvd_y_pow a n) _)

private lemma dvd_y_zpow {d : ℤ} (a : Pell.Solution₁ d) : ∀ n : ℤ, a.y ∣ (a ^ n).y
  | (n : ℕ) => by
    rw [zpow_natCast]
    exact dvd_y_pow a n
  | Int.negSucc n => by
    rw [zpow_negSucc, Pell.Solution₁.y_inv]
    exact dvd_neg.mpr (dvd_y_pow a (n + 1))

private lemma not_dvd_of_sol {d : ℕ} {a : Pell.Solution₁ (d : ℤ)} (hf : Pell.IsFundamental a)
    (x y : ℤ) (hxy : x ^ 2 - (d : ℤ) * y ^ 2 = 1) (hnd : ¬ (d : ℤ) ∣ y)
    (hdy : (d : ℤ) ∣ a.y) : False := by
  obtain ⟨n, hn | hn⟩ := hf.eq_zpow_or_neg_zpow (Pell.Solution₁.mk x y hxy)
  · have : (d : ℤ) ∣ (Pell.Solution₁.mk x y hxy).y := by
      rw [hn]
      exact hdy.trans (dvd_y_zpow a n)
    exact hnd this
  · have : (d : ℤ) ∣ (Pell.Solution₁.mk x y hxy).y := by
      rw [hn, Pell.Solution₁.y_neg]
      exact dvd_neg.mpr (hdy.trans (dvd_y_zpow a n))
    exact hnd this

private lemma not_sq_dvd {d k : ℕ} (hsf : Squarefree d) (hk : 1 < k) (hd : k * k ∣ d) : False := by
  have hu : IsUnit k := hsf k hd
  rw [Nat.isUnit_iff] at hu
  omega

private lemma mem_valid_ds : ∀ k ∈ List.range 38,
    let d := 8 * (k + 37) + 7
    (d ∈ ([303, 311, 319, 327, 335, 359, 367, 383, 391, 399, 407, 415, 431, 439, 447,
           455, 463, 471, 479, 487, 503, 511, 519, 527, 535, 543, 551, 559, 583, 591,
           599] : List ℕ)) ∨
    3 * 3 ∣ d ∨ 5 * 5 ∣ d ∨ 7 * 7 ∣ d := by
  decide

theorem OMA.solution : OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro d hlo hle hsf hmod a hf hdy
  exfalso
  have hd_eq : d = 8 * ((d / 8 - 37) + 37) + 7 := by omega
  have hcases := mem_valid_ds (d / 8 - 37) (List.mem_range.mpr (by omega))
  dsimp only at hcases
  rw [← hd_eq] at hcases
  rcases hcases with hmem | h3 | h5 | h7
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_dvd_of_sol hf 2524 145 (by norm_num) (by norm_num) hdy
    · exact not_dvd_of_sol hf 16883880 957397 (by norm_num) (by norm_num) hdy
    · exact not_dvd_of_sol hf 12901780 722361 (by norm_num) (by norm_num) hdy
    · exact not_dvd_of_sol hf 217 12 (by norm_num) (by norm_num) hdy
    · exact not_dvd_of_sol hf 604 33 (by norm_num) (by norm_num) hdy
    · exact not_dvd_of_sol hf 360 19 (by norm_num) (by norm_num) hdy
    · exact not_dvd_of_sol hf 19019995568 992835687 (by norm_num) (by norm_num) hdy
    · exact not_dvd_of_sol hf 18768 959 (by norm_num) (by norm_num) hdy
    · exact not_dvd_of_sol hf 7338680 371133 (by norm_num) (by norm_num) hdy
    · exact not_dvd_of_sol hf 20 1 (by norm_num) (by norm_num) hdy
    · exact not_dvd_of_sol hf 2663 132 (by norm_num) (by norm_num) hdy
    · exact not_dvd_of_sol hf 18412804 903849 (by norm_num) (by norm_num) hdy
    · exact not_dvd_of_sol hf 151560720 7300423 (by norm_num) (by norm_num) hdy
    · exact not_dvd_of_sol hf 440 21 (by norm_num) (by norm_num) hdy
    · exact not_dvd_of_sol hf 148 7 (by norm_num) (by norm_num) hdy
    · exact not_dvd_of_sol hf 64 3 (by norm_num) (by norm_num) hdy
    · exact not_dvd_of_sol hf 247512720456368 11502891625161 (by norm_num) (by norm_num) hdy
    · exact not_dvd_of_sol hf 7838695 361188 (by norm_num) (by norm_num) hdy
    · exact not_dvd_of_sol hf 2989440 136591 (by norm_num) (by norm_num) hdy
    · exact not_dvd_of_sol hf 51906073840568 2352088722477 (by norm_num) (by norm_num) hdy
    · exact not_dvd_of_sol hf 24648 1099 (by norm_num) (by norm_num) hdy
    · exact not_dvd_of_sol hf 4188548960 185290497 (by norm_num) (by norm_num) hdy
    · exact not_dvd_of_sol hf 14851876 651925 (by norm_num) (by norm_num) hdy
    · exact not_dvd_of_sol hf 528 23 (by norm_num) (by norm_num) hdy
    · exact not_dvd_of_sol hf 1618804 69987 (by norm_num) (by norm_num) hdy
    · exact not_dvd_of_sol hf 669337 28724 (by norm_num) (by norm_num) hdy
    · exact not_dvd_of_sol hf 8380 357 (by norm_num) (by norm_num) hdy
    · exact not_dvd_of_sol hf 506568295 21425556 (by norm_num) (by norm_num) hdy
    · exact not_dvd_of_sol hf 8429543 349116 (by norm_num) (by norm_num) hdy
    · exact not_dvd_of_sol hf 165676 6815 (by norm_num) (by norm_num) hdy
    · exact not_dvd_of_sol hf 24686379794520 1008658133851 (by norm_num) (by norm_num) hdy
  · exact not_sq_dvd hsf (by omega) h3
  · exact not_sq_dvd hsf (by omega) h5
  · exact not_sq_dvd hsf (by omega) h7
