import OMAReductions.R_oeis_a056777_R1_H2_R1_H3_R1_H2_R1

-- Credit: @deetilya
-- Adapted from @ErwinTxp's squarefree filter in oeis-a056777.R1.H2.R1.H3.R1.H1.

-- Only five odd starting values in this interval fail both squarefree tests.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem odd_pairs (n : ℕ) (hlo : 301 < n) (hhi : n ≤ 602) (ho : Odd n)
    (h : ¬ Squarefree n) (h' : ¬ Squarefree (n + 12)) :
    n = 351 ∨ n = 363 ∨ n = 375 ∨ n = 495 ∨ n = 513 := by
  have table : ∀ i : Fin 150, ¬ Squarefree (303 + 2 * i.val) →
      ¬ Squarefree (303 + 2 * i.val + 12) →
      i.val = 24 ∨ i.val = 30 ∨ i.val = 36 ∨ i.val = 96 ∨ i.val = 105 := by
    decide +kernel
  obtain ⟨k, hk⟩ := ho
  let i : Fin 150 := ⟨k - 151, by omega⟩
  have hn : n = 303 + 2 * i.val := by
    dsimp [i]
    omega
  rw [hn] at h h'
  have hi := table i h h'
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_oeis_a056777_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro n hlo hhi ho h h' _ _ _ _ _ hphi _
  rcases odd_pairs n hlo hhi ho h h' with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel : (351 + 12 : ℕ).totient ≠ (351 : ℕ).totient + 12) hphi
  · exact (by decide +kernel : (363 + 12 : ℕ).totient ≠ (363 : ℕ).totient + 12) hphi
  · exact (by decide +kernel : (375 + 12 : ℕ).totient ≠ (375 : ℕ).totient + 12) hphi
  · exact (by decide +kernel : (495 + 12 : ℕ).totient ≠ (495 : ℕ).totient + 12) hphi
  · exact (by decide +kernel : (513 + 12 : ℕ).totient ≠ (513 : ℕ).totient + 12) hphi
