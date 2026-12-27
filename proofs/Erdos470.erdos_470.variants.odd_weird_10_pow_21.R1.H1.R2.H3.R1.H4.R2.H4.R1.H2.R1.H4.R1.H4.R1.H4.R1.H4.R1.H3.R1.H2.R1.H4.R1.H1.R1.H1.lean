import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H4.R1.H1.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H4.R1.H1.R1
-- Credit: @Genbox
-- Source: https://arxiv.org/abs/2207.12906 (Fang, parent bound)
-- H1 := ∀ n < 10 ^ 21, n ≤ 300 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →     3 ∣ n → n.primeFactors.card = 9 → ¬ 5 ∣ n → 7 ∣ n → n.factorization 3 = 6 → n.Pseudoperfect

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro n _ hn ho _ _ _ hc
  have hmod := Nat.odd_iff.mp ho
  have hpos : 0 < n := by omega
  have big : 3 ^ n.primeFactors.card ≤ n := by
    calc
      3 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, (3 : ℕ) := by simp
      _ ≤ ∏ p ∈ n.primeFactors, p := by
        apply Finset.prod_le_prod'
        intro p hp
        have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
        have hd := (Nat.mem_primeFactors.mp hp).2.1
        by_cases he : p = 2
        · subst p
          omega
        omega
      _ ≤ n := Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd n)
  rw [hc] at big
  norm_num at big
  omega

