import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R2_H2_R1_H2_R1_H2_R1

-- Credit: @vavo

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
private theorem small : ∀ i : Fin 300,
    3 ≤ (2 * i.val + 601).primeFactors.card →
    (2 * i.val + 601 + 12).totient ≠ (2 * i.val + 601).totient + 12 := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n r s j d lo hi odd _ _ _ _ _ _ _ _ _ _ _ ht _ card
  have hc : 3 ≤ n.primeFactors.card := card.trans (Finset.card_filter_le _ _)
  let i : Fin 300 := ⟨(n - 601) / 2, by omega⟩
  have he : 2 * i.val + 601 = n := by
    have := Nat.odd_iff.mp odd
    dsimp [i]
    omega
  have f := small i
  rw [he] at f
  exact (f hc ht).elim
