import OMAReductions.R_oeis_a330162_c2_R1

/-!
# Bounds in A330162 when a prime `p <= 11` splits (`R1.H2`)

If a prime `p <= 11` satisfies `Splits (-(d : ℤ)) p`, then `b d <= p <= 11`.
Since `4 * 11 ^ 2 = 484 < 5460 < d` and `4 * 11 ^ 3 = 5324 < 5460 < d`, both bounds follow.
-/

open OMA.S_oeis_a330162_c2

theorem OMA.solution : OMA.R_oeis_a330162_c2_R1.H2 := by
  intro d hd _ _ ⟨p, hp, hple, hs⟩
  have hmem : p ∈ {q : ℕ | q.Prime ∧ Splits (-(d : ℤ)) q} := ⟨hp, hs⟩
  have hble : b d ≤ p := Nat.sInf_le hmem
  have hble11 : b d ≤ 11 := le_trans hble hple
  have h2 : b d ^ 2 ≤ 121 := by nlinarith
  have h3 : b d ^ 3 ≤ 1331 := by
    calc b d ^ 3 ≤ 11 ^ 3 := Nat.pow_le_pow_left hble11 3
      _ = 1331 := by norm_num
  omega
