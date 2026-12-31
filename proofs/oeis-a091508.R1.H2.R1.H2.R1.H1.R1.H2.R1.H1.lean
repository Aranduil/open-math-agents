import OMAReductions.R_oeis_a091508_R1_H2_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a091508
private def hit3 : List ℕ := [21, 21, 9, 21, 9, 24, 8, 18, 15, 12, 44, 23, 14, 18, 110, 14, 24, 7, 15, 110, 9, 135, 8, 18, 110, 14, 21, 16, 9, 12, 11, 9, 14, 14, 7, 10, 23, 8, 12, 16, 14, 20, 18, 44, 24, 15, 21, 15, 24, 21, 11, 110, 9, 15, 110, 24, 14, 11, 23, 16, 18, 14, 16, 21, 14, 24, 16, 9, 21, 44, 110, 9, 23, 24, 15]
private theorem check3 : ∀ i : Fin 75, b (453+6*i.val)
    (hit3.getD i.val 0) = 1 := by
  decide +kernel

private def hit5 : List ℕ := [8, 15, 9, 15, 16, 110, 15, 14, 14, 11, 110, 44, 9, 9, 24, 24, 14, 135, 9, 15, 10, 14, 110, 24, 135, 14, 9, 14, 24, 110, 110, 15, 7, 16, 23, 21, 8, 9, 14, 36, 9, 12, 24, 10, 18, 135, 24, 21, 12, 14, 10, 21, 110, 23, 14, 21, 21, 14, 18, 14, 24, 24, 14, 36, 23, 15, 21, 44, 16, 21, 14, 14, 15, 14]
private theorem check5 : ∀ i : Fin 74, b (455+6*i.val)
    (hit5.getD i.val 0) = 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a091508_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro m lo hi hm
  rcases hm with h | h
  · let i : Fin 75 := ⟨(m-453)/6, by omega⟩
    have e : 453+6*i.val = m := by dsimp [i]; omega
    exact ⟨_, e ▸ check3 i⟩
  · let i : Fin 74 := ⟨(m-455)/6, by omega⟩
    have e : 455+6*i.val = m := by dsimp [i]; omega
    exact ⟨_, e ▸ check5 i⟩
