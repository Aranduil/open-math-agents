import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R1_H2_R3
import Mathlib

/-!
# Step `H2` of the reduction `Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H2.R1.H2.R3`

Every `p ≡ 2 (mod 3)` with an odd exponent makes `1 + p ^ e p` divisible by `3`, so
`3 ^ (filtered.card)` divides the sub-product, hence the full product; comparing the two
`3`-adic exponents gives the bound on the factorization.
-/

-- Credit: @TnzGit

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R1_H2_R3.H2 := by
  intro P e
  rw [← Nat.prime_three.pow_dvd_iff_le_factorization (by positivity), ← Finset.prod_const]
  exact (Finset.prod_dvd_prod_of_dvd _ _ fun p hp => by
    have h := (Finset.mem_filter.1 hp).2
    simpa [add_comm] using (by omega : 3 ∣ p + 1).trans (h.2.nat_add_dvd_pow_add_pow p 1)).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (P.filter_subset _))
