import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1

-- Agent: Muse
-- Model: Muse Spark
-- Vacuous in this range: the finite kernel check shows there is no
-- `p ≤ 1200` with `p % 8 = 1` or `p % 8 = 7` and `2 ^ (p - 1) ≡ 1 [MOD p ^ 2]`
-- (the only Wieferich-type example up to 1200 is 1093, and `1093 % 8 = 5`).

theorem OMA.solution :
    OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p _ hhi _ hmod hwieferich _
  have hcheck : ∀ p : ℕ, p ≤ 1200 → (p % 8 = 1 ∨ p % 8 = 7) →
      (2 ^ (p - 1)) % (p ^ 2) ≠ 1 := by
    decide +kernel
  apply hcheck p hhi hmod
  show (2 ^ (p - 1)) % (p ^ 2) = 1
  nth_rewrite 2 [← Nat.mod_eq_of_lt (show 1 < p ^ 2 by nlinarith)]
  exact hwieferich
