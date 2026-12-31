import OMAReductions.R_OeisA262403_conjecture_3_R1_H2_R1_H2_R1

-- Step OeisA262403.conjecture_3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA262403.conjecture_3.R1.H2.R1.H2.R1
-- Credit: @Cameron-Lyons
theorem OMA.solution : OMA.R_OeisA262403_conjecture_3_R1_H2_R1_H2_R1.H1 := by
  intro m n _ h _ _ d e
  have a := Nat.mul_le_mul h (show m+1 ≤ 601 by omega)
  have b := Nat.mul_le_mul (show 10001 ≤ n by omega) (show 10002 ≤ n+1 by omega)
  exact False.elim (((Nat.monotone_primeCounting' (show m*(m+1)/2+1 ≤ 180307 by omega)).trans_lt
    (Nat.count_strict_mono (by norm_num : Nat.Prime 180307) (show 180307 < n*(n+1)/2+1 by omega))).ne e)
