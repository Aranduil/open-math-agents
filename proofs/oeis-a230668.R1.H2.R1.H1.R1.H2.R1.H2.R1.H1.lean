import OMAReductions.R_oeis_a230668_R1_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a230668

theorem OMA.solution : OMA.R_oeis_a230668_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hmax hr _ hall
  have h : ∀ j : Fin 32, ¬ ∀ i : Fin 5, Good (20 * j.val + 645 + 2 * i.val) := by
    unfold Good
    decide +kernel
  obtain ⟨j, rfl⟩ : ∃ j, m = 20 * j + 645 := ⟨(m - 645) / 20, by omega⟩
  exact h ⟨j, by omega⟩ (fun i => hall i.val i.isLt)
