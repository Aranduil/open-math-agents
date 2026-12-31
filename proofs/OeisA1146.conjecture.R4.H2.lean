import OMAReductions.R_OeisA1146_conjecture_R4

theorem OMA.solution : OMA.R_OeisA1146_conjecture_R4.H2 := by
  intro k ho hdvd hk
  exfalso
  have hodd : Odd (k ^ 4) := ho.pow
  obtain ⟨t, ht⟩ := hodd
  have h2k4 : 2 ∣ k ^ 4 - 1 := ⟨t, by omega⟩
  obtain ⟨a, ha⟩ := dvd_trans h2k4 hdvd
  obtain ⟨b, hb⟩ := dvd_pow_self 2 (show k ≠ 0 by omega)
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  omega
