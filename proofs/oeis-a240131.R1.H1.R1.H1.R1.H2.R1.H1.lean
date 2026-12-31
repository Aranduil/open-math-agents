import OMAReductions.R_oeis_a240131_R1_H1_R1_H1_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/- The four primes in this residue class after 541 only need three
positive offsets. As in the reduction through 541, take exponent one. -/
private def offset (p : ℕ) : ℕ :=
  if p = 557 then 8 else if p = 569 then 6 else 2

private theorem candidates : ∀ i : Fin 59,
    let p := 542 + i.val
    p.Prime → p % 4 = 1 → p = 557 ∨ p = 569 ∨ p = 577 ∨ p = 593 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a240131_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro p _ hi hp lo h4
  let i : Fin 59 := ⟨p - 542, by omega⟩
  have e : 542 + i.val = p := by dsimp [i]; omega
  have h := candidates i
  dsimp only at h
  rw [e] at h
  refine ⟨p, offset p, 0, ?_, ?_, Or.inl rfl, by simp⟩
  · unfold offset
    split_ifs <;> decide
  · rcases h hp h4 with rfl | rfl | rfl | rfl <;> norm_num [offset]
