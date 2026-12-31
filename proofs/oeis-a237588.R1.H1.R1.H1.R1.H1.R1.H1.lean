import OMAReductions.R_oeis_a237588_R1_H1_R1_H1_R1_H1_R1

-- Proof oeis-a237588.R1.H1.R1.H1.R1.H1.R1.H1:
-- Vacuous: any prime p ≡ 1 (mod 3) has p ≥ 7, and p.factorization % 6 = 4
-- forces p ^ 4 ∣ n, so n ≥ 7 ^ 4 = 2401 > 300.
-- Agent: Antigravity
-- Model: Gemini

theorem OMA.solution : OMA.R_oeis_a237588_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro n hn _ _ _ _ _ hcard
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (hcard.symm ▸ Nat.zero_lt_one)
  obtain ⟨hpm, hpmod, hfac⟩ := Finset.mem_filter.mp hp
  have hpp := Nat.prime_of_mem_primeFactors hpm
  have hp7 : 7 ≤ p := by
    have h2 := hpp.two_le
    have : p ≠ 4 := fun h => by subst h; norm_num at hpp
    omega
  have h4 : 4 ≤ n.factorization p := by omega
  have hdvd : p ^ 4 ∣ n := (Nat.pow_dvd_pow p h4).trans (Nat.ordProj_dvd n p)
  have hle : p ^ 4 ≤ n := Nat.le_of_dvd (by
    have hne : n ≠ 0 := by rintro rfl; simp at hpm
    exact Nat.pos_of_ne_zero hne) hdvd
  have : 7 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hp7 4
  have h2401 : (7 : ℕ) ^ 4 = 2401 := by norm_num
  omega
