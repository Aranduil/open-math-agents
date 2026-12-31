import OMAStatements.S_oeis_a081672

/-! Split at the recurrence threshold. For the remaining indices, expand the shifted terms and normalize the resulting identity.
Based on the earlier proof in the Left to Solve repository. -/
open OMA.S_oeis_a081672 in

theorem OMA.solution : type_of% @OMA.S_oeis_a081672.main := by
  rintro (_|_|_|_|k) _
  repeat omega
  qify
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k <;>
  simp (disch := omega) [a, mul_add, add_assoc, pow_succ, show ∀ c, (2*i+c)/2 = i+c/2 by omega,
    show ∀ c, (2*i+c)%2 = c%2 by omega, Nat.cast_choose ℚ,
    show ∀ m c, m ≤ c → 2*i+c-(i+m) = i+(c-m) by omega, show ∀ c, 2*i+c-i = i+c by omega,
    Nat.factorial_succ] <;>
  field_simp <;> ring
