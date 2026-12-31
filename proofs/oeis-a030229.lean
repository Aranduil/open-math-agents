import OMAStatements.S_oeis_a030229

open OMA.S_oeis_a030229 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a030229.main) := fun h => by
  have h := h 1 1 (by simp [A030229]) le_rfl
  norm_num [show M 1 = 1 by decide] at h
