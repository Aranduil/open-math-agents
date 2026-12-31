import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H4_R2_H2_R1_H2_R1

/-!
For `300 < n ≤ 600` and `n + 12 = p ^ a * q` with `7 ≤ p < q`, `p ≡ q ≡ 3 (mod 4)`,
and `3 ≤ a`, we have `q ≥ 11`, so `p ^ a * q ≥ 7 ^ 3 * 11 = 3773 > 612 ≥ n + 12`.
-/

theorem OMA.solution :
    OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H4_R2_H2_R1_H2_R1.H1 := by
  intro n p q a _ hn _ _ _ _ _ _ _ _ _ _ _ hp7 hpq hp4 hq4 ha hn_eq
  have hq11 : 11 ≤ q := by omega
  have hpa : 7 ^ 3 ≤ p ^ a :=
    le_trans (Nat.pow_le_pow_left hp7 3) (Nat.pow_le_pow_right (by omega) ha)
  have hprod : 7 ^ 3 * 11 ≤ p ^ a * q := Nat.mul_le_mul hpa hq11
  omega
