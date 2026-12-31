import OMAReductions.R_oeis_a235712_R1_H2_R1_H1_R1

private lemma valid_q : ∀ q ∈ List.range 301,
    q.Prime → 7 ≤ q → q % 5 = 4 → ¬ (q - 6).Prime → q = 139 ∨ q = 149 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a235712_R1_H2_R1_H1_R1.H1 := by
  intro q hle hq h7 h5 _ h33 _ hp6
  rcases valid_q q (List.mem_range.mpr (by omega)) hq h7 h5 hp6 with rfl | rfl
  · exfalso
    have hne : (33 : ZMod 139) ≠ 0 := by decide
    have hnot1 : (33 : ZMod 139) ^ (139 / 2) ≠ 1 := by decide
    have : Fact (Nat.Prime 139) := ⟨by decide⟩
    exact hnot1 ((ZMod.euler_criterion 139 hne).mp h33)
  · refine ⟨11, by decide, by decide, Or.inr ⟨by decide, ?_⟩⟩
    have hne : ((2 : ZMod 149) ^ 11 + 1) ≠ 0 := by decide
    have hsq : ((2 : ZMod 149) ^ 11 + 1) = 74 * 74 := by decide
    have : Fact (Nat.Prime 149) := ⟨by decide⟩
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    simp only [legendreSym, Int.cast_add, Int.cast_pow, Int.cast_ofNat, Int.cast_one]
    exact (quadraticChar_one_iff_isSquare hne).mpr ⟨74, hsq⟩
