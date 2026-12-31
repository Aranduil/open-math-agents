import OMAReductions.R_oeis_a386424_R1_H1_R1_H1_R1_H2_R1

-- Step oeis-a386424.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a386424.R1.H1.R1.H1.R1.H2.R1
-- Credit: @huurou

theorem OMA.solution : OMA.R_oeis_a386424_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro w hlo hhi _ _ _ _ hcard _
  exfalso
  have h1 : 2 ^ 33 ≤ 2 ^ w.primeFactors.card :=
    Nat.pow_le_pow_right (by omega) hcard
  have h2 : 2 ^ w.primeFactors.card ≤ w.primeFactors.prod (fun p => p) :=
    Finset.pow_card_le_prod w.primeFactors (fun p => p) 2 fun p hp =>
      (Nat.prime_of_mem_primeFactors hp).two_le
  have h3 : w.primeFactors.prod (fun p => p) ≤ w :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd w)
  omega
