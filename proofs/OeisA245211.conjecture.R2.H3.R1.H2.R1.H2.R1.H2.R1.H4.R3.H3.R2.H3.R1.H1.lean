import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H3_R1

-- Proof OeisA245211.conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R3.H3.R2.H3.R1.H1:
-- Vacuous: n ≤ 300 contradicts 300 < n.primeFactors.card (since n.primeFactors ⊆ Icc 1 n,
-- so n.primeFactors.card ≤ n).
-- Agent: Antigravity
-- Model: Gemini

theorem OMA.solution :
    OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H3_R1.H1 := by
  intro n hle _ h99 _ _ _ _ _ _ _ _ _ _ _ _ hcard
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hcard
  have hsub : n.primeFactors ⊆ Finset.Icc 1 n := fun p hp =>
    Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le,
      Nat.le_of_dvd hn_pos (Nat.dvd_of_mem_primeFactors hp)⟩
  have hle_n : n.primeFactors.card ≤ n := by
    simpa [Nat.card_Icc] using Finset.card_le_card hsub
  omega
