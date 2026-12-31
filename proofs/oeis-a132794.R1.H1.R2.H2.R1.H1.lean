import OMAReductions.R_oeis_a132794_R1_H1_R2_H2_R1

theorem OMA.solution : OMA.R_oeis_a132794_R1_H1_R2_H2_R1.H1 := by
  unfold OMA.R_oeis_a132794_R1_H1_R2_H2_R1.H1
  intro n h1 h2 h3 _ _
  have hn : n ≠ 0 := by rintro rfl; simp at h2
  have hge : ∀ p ∈ n.primeFactors, 3 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    rcases hpp.eq_two_or_odd' with h | h
    · subst h; exact absurd (even_iff_two_dvd.mpr hpd) (Nat.not_even_iff_odd.mpr h2)
    · have := hpp.two_le; rcases h with ⟨k, hk⟩; omega
  have hpow : 3 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := Finset.pow_card_le_prod _ _ _ hge
  have hle : ∏ p ∈ n.primeFactors, p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)
  have : 3 ^ 6 ≤ 3 ^ n.primeFactors.card := Nat.pow_le_pow_right (by norm_num) h3
  omega
