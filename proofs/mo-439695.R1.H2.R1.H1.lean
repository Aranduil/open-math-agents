import OMAReductions.R_mo_439695_R1_H2_R1

-- Step mo-439695.R1.H2.R1.H1: hypothesis H1 of reduction mo-439695.R1.H2.R1
-- Credit: @Cameron-Lyons
theorem OMA.solution : OMA.R_mo_439695_R1_H2_R1.H1 := by
  rintro G _ _ p q _ _ h _ _ _ _ _ _ u v _ ⟨i,a⟩ ⟨j,b⟩ _ d _ _ _ _ _ ⟨x,e,_⟩
  have := orderOf_le_card_univ (x := x)
  have := u.two_le
  have := v.two_le
  have := Nat.mul_le_mul_left p (show 3 ≤ q by omega)
  obtain rfl : p = 3 := by omega
  omega
