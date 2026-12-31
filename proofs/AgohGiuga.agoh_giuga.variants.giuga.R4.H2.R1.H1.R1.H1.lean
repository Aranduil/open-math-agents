import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R4_H2_R1_H1_R1

private lemma odd_card_primeFactors_lt_four :
    ∀ n < 301, n % 2 = 1 → n.primeFactors.card < 4 := by decide +kernel

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R4_H2_R1_H1_R1.H1 := by
  intro n hle _ _ hodd hcard _ _ _
  have h1 := odd_card_primeFactors_lt_four n (by omega) (Nat.odd_iff.mp hodd)
  omega
