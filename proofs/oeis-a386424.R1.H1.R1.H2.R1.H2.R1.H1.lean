import OMAReductions.R_oeis_a386424_R1_H1_R1_H2_R1_H2_R1

-- Step oeis-a386424.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a386424.R1.H1.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ w : ℕ, 300 < w → w ≤ 600 → Odd w → 1 < w → ¬ Squarefree w → (w^2).Coprime 5 →     179 ≤ w.primeFactors.card →     (∑ q ∈ w.primeFactors.filter (fun q => q ≡ 1 [MOD 5]),       (2*w.factorization q+1).factorization 5) = 1 →     sigma 1 (w^2) ≠ w^2*5

theorem OMA.solution : OMA.R_oeis_a386424_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro w hlo hhi _ _ _ _ hcard _
  exfalso
  have h1 : 1024 ≤ 2 ^ w.primeFactors.card :=
    Nat.le_trans (by decide : 1024 ≤ 2 ^ 10)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have h2 : 2 ^ w.primeFactors.card ≤ w.primeFactors.prod (fun p => p) :=
    Finset.pow_card_le_prod w.primeFactors (fun p => p) 2 fun p hp =>
      (Nat.prime_of_mem_primeFactors hp).two_le
  have h3 : w.primeFactors.prod (fun p => p) ≤ w :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd w)
  omega
