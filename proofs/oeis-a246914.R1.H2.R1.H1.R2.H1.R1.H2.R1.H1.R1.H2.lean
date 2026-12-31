import OMAReductions.R_oeis_a246914_R1_H2_R1_H1_R2_H1_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a246914_R1_H2_R1_H1_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro p k _ hp _ _ _ _ hcard
  set s := (2 * p + 1).primeFactors.erase 3
  have hs : 4 ≤ s.card := by
    have := Finset.pred_card_le_card_erase (s := (2 * p + 1).primeFactors) (a := 3)
    dsimp [s]
    omega
  have h5 : ∀ q ∈ s, 5 ≤ q := by
    intro q hq
    have hne3 : q ≠ 3 := (Finset.mem_erase.mp hq).1
    have hmem : q ∈ (2 * p + 1).primeFactors := (Finset.mem_erase.mp hq).2
    have hpr : q.Prime := Nat.prime_of_mem_primeFactors hmem
    have hdvd : q ∣ 2 * p + 1 := Nat.dvd_of_mem_primeFactors hmem
    have h2 : 2 ≤ q := hpr.two_le
    by_contra hlt
    have h4 : q = 2 ∨ q = 4 := by omega
    rcases h4 with rfl | rfl
    · omega
    · exact absurd hpr (by decide)
  have hprod : 5 ^ 4 ≤ 2 * p + 1 := calc
    5 ^ 4 ≤ 5 ^ s.card := Nat.pow_le_pow_right (by omega) hs
    _ = ∏ _q ∈ s, 5 := (Finset.prod_const 5).symm
    _ ≤ ∏ q ∈ s, q := Finset.prod_le_prod' h5
    _ ≤ 2 * p + 1 := Nat.le_of_dvd (by omega)
        (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id (Finset.erase_subset 3 _))
          (Nat.prod_primeFactors_dvd (2 * p + 1)))
  have hbig : 601 < 5 ^ 4 := by decide
  omega
