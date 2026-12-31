import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H3_R1_H1_R1_H2_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A056777
-- In the branch with the larger factor cubed the first possible
-- product is 3 * 7^3, already beyond the upper endpoint.

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro n p q b _ hn _ _ _ _ _ _ _ _ _ _ hpq hp hq hb he
  have pp : 3 ≤ p := by omega
  have qq : 7 ≤ q := by omega
  have hpow : 7^3 ≤ q^b :=
    (Nat.pow_le_pow_left qq 3).trans (Nat.pow_le_pow_right (by omega) hb)
  have bound : 1029 ≤ p * q^b := Nat.mul_le_mul pp hpow
  omega
