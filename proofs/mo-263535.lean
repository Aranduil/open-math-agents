import OMAStatements.S_mo_263535

open OMA.S_mo_263535

theorem OMA.solution : type_of% @OMA.S_mo_263535.main := by
  intro n G _ hdeg
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp [hdeg] at hsum
  exact ⟨G.edgeFinset.card - n, by omega⟩
