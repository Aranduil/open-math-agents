import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H4_R1_H2_R1_H2_R1

-- Credit: @vavo

-- Finite check in the style of @ErwinTxp's preceding R1 interval.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem small : ∀ i : Fin 300,
    let n := 2*i.val+1
    3 ≤ n.primeFactors.card → 4 ≤ n.primeFactorsList.length →
    ¬ (5 ≤ n.primeFactorsList.length ∨ 5 ≤ (n+12).primeFactorsList.length) := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro n p q a _ hi odd _ hc hl h
  obtain ⟨i, rfl⟩ := odd
  exact (small ⟨i, by omega⟩ hc hl h).elim
