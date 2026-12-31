import OMAReductions.R_oeis_a000215_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1

-- Credit: @huurou
-- Credit: @Heart-galaxy (statement)
-- Source: https://oeis.org/A000215
-- Credit: @charlesbreeze (the preceding interval)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a099e803edeec76dd17c4143144d4b841a5cc300/proofs/oeis-a000215.R2.H4.R1.H3.R1.H3.R1.H2.R1.H1.lean

theorem OMA.solution : OMA.R_oeis_a000215_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro x hlo hhi h16 _ _ _ _ _ _ _
  have checked : ∀ i : Fin 38,
      ¬ ((624 + 16 * i.val) ^ 4 - 1 ∣ 2 ^ (624 + 16 * i.val) - 1) := by
    decide +kernel
  obtain ⟨k, hk⟩ := h16
  let i : Fin 38 := ⟨k - 39, by omega⟩
  have hx : x = 624 + 16 * i.val := by
    dsimp [i]
    omega
  rw [hx]
  exact checked i
