import OMAReductions.R_OeisA1146_conjecture_R2_H1_R1_H1_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Source: Adapts @vavo's Fin check in proofs/OeisA1146.conjecture.R2.H1.R1.H1.R1.H2.R1.H1.lean
-- Source: Uses the multiples-only observation from proofs/OeisA1146.conjecture.R2.H1.R1.H1.R1.H1.lean

/-
For 600 < k ≤ 1200 the assumption 12 ∣ k leaves exactly 50 cases.
In each case the divisibility already fails, independently of q.
-/
private theorem excludeMultiples : ∀ i : Fin 50,
    ¬ ((12 * (51 + i.val)) ^ 4 - 1 ∣ 2 ^ (12 * (51 + i.val)) - 1) := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA1146_conjecture_R2_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k _ lo hi _ h12 hd
  obtain ⟨m, rfl⟩ := h12
  let i : Fin 50 := ⟨m - 51, by omega⟩
  have hm : 51 + i.val = m := by
    change 51 + (m - 51) = m
    omega
  have hn := excludeMultiples i
  rw [hm] at hn
  exact (hn hd).elim
