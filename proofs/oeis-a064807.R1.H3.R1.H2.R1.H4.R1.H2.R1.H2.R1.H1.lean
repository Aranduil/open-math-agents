import OMAReductions.R_oeis_a064807_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1

-- Credit: @deetilya

-- The even numbers congruent to 7 modulo 9 form a progression of step 18.
set_option maxRecDepth 4096 in
private theorem factor_bound : ∀ i : Fin 33, (610 + 18 * i.val).primeFactors.card ≤ 3 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a064807_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro n k hlo hhi hmod _ heven _ _ _ hcard _ _ _
  let i : Fin 33 := ⟨(n - 610) / 18, by omega⟩
  have hn : n = 610 + 18 * i.val := by
    dsimp [i]
    omega
  rw [hn] at hcard
  exact (by decide : ¬ 6 ≤ (3 : ℕ)) (hcard.trans (factor_bound i))
