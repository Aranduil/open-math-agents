import OMAReductions.R_oeis_a330162_c2_R1

/-!
# Bounds in A330162 when `d % 8 = 7` (`R1.H1`)

When `d % 8 = 7`, `-(d : ℤ) % 8 = 1`, so `p = 2` splits in `(-d / p)`.
Thus `b d <= 2`, giving `4 * b d ^ 2 <= 16 < 5460 < d` and `4 * b d ^ 3 <= 32 < 5460 < d`.
-/

open OMA.S_oeis_a330162_c2

theorem OMA.solution : OMA.R_oeis_a330162_c2_R1.H1 := by
  intro d hd _ h8
  have hs2 : Splits (-(d : ℤ)) 2 := by
    unfold Splits
    simp only [↓reduceIte]
    omega
  have hmem : 2 ∈ {p : ℕ | p.Prime ∧ Splits (-(d : ℤ)) p} := ⟨Nat.prime_two, hs2⟩
  have hble : b d ≤ 2 := Nat.sInf_le hmem
  have h2 : b d ^ 2 ≤ 4 := by nlinarith
  have h3 : b d ^ 3 ≤ 8 := by
    calc b d ^ 3 ≤ 2 ^ 3 := Nat.pow_le_pow_left hble 3
      _ = 8 := by norm_num
  omega
