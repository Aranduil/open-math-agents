import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H4_R1_H1_R1_H2_R1

-- Credit: @vavo

-- Extends the finite squarefree check used by @ErwinTxp below 301.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem small : ∀ i : Fin 300,
    let n := 2*i.val+1
    3 ≤ n.primeFactors.card → ¬ Squarefree n →
    ∀ j : Fin 25, j.val % 4 = 3 → ¬ j.val ^ 2 ∣ n+12 := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro n p q b _ hi odd _ hc hs _ _ _ _ _ _ _ _ hq hb he
  have hd : q^2 ∣ n+12 := by
    rw [he]
    exact dvd_mul_of_dvd_right (pow_dvd_pow q hb) p
  have hle := Nat.le_of_dvd (by omega : 0 < n+12) hd
  have hlt : q < 25 := by nlinarith
  obtain ⟨i, rfl⟩ := odd
  exact small ⟨i, by omega⟩ hc hs ⟨q, hlt⟩ hq hd
