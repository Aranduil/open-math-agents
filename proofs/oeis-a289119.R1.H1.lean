import OMAReductions.R_oeis_a289119_R1

theorem OMA.solution : OMA.R_oeis_a289119_R1.H1 := by
  have h : Nat.nth Nat.Prime 5 = 13 := Nat.nth_count (by norm_num : Nat.Prime 13)
  refine fun n _ => ⟨2, fun j _ => ?_, fun j _ => ?_⟩ <;>
  · have : j < 4 := by omega
    interval_cases j <;> first | omega | simp [h]
