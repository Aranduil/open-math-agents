import OMAStatements.S_oeis_a271217

/-! Split at the recurrence threshold. For the remaining indices, expand the shifted terms and normalize the resulting identity.
Based on the earlier proof in the Left to Solve repository. -/
open OMA.S_oeis_a271217 in

theorem OMA.solution : type_of% @OMA.S_oeis_a271217.main := by
  rintro (_|_|_|_|k) _
  repeat omega
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k <;> rcases i with _ | j <;> first
  | (norm_num [a]; done)
  | (simp [a, mul_add, add_assoc, show ∀ c, (2*j+c)%2 = c%2 by omega]; ring)
