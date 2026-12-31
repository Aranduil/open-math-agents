import OMAReductions.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1
  intro m k h1 h2 h3 _ _ h4 _
  have hn : m ≠ 0 := by rintro rfl; simp at h3
  have hge : ∀ p ∈ m.primeFactors, 2 ≤ p := fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hpow : 2 ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p := Finset.pow_card_le_prod _ _ _ hge
  have hle : ∏ p ∈ m.primeFactors, p ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd m)
  have : 2 ^ 54 ≤ 2 ^ m.primeFactors.card := Nat.pow_le_pow_right (by norm_num) h4
  omega
