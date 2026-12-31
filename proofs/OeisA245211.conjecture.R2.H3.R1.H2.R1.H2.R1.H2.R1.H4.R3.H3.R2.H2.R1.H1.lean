import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1

-- Proof OeisA245211.conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R3.H3.R2.H2.R1.H1:
-- Vacuous: n ≤ 300 contradicts 199 < n.primeFactors.card (since every prime factor
-- is at least 2, so n ≥ 2^200 > 300).
-- Agent: Antigravity
-- Model: Gemini

theorem OMA.solution :
    OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1.H1 := by
  intro n hle _ h99 _ _ _ _ _ _ _ _ _ _ _ _ hcard
  have hn0 : n ≠ 0 := by intro h0; subst h0; simp at h99
  have hge : 2 ^ n.primeFactors.card ≤ n := by
    calc 2 ^ n.primeFactors.card
        = ∏ _p ∈ n.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p := Finset.prod_le_prod' fun p hp => by
          have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
          have hpos : 1 ≤ n.factorization p :=
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ((Nat.support_factorization n).symm ▸ hp))
          exact hp2.trans (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) hpos)
      _ = n := Nat.prod_factorization_pow_eq_self hn0
  have hbig : 2 ^ 199 ≤ 2 ^ n.primeFactors.card := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h300 : 300 < 2 ^ 199 := by norm_num
  omega
