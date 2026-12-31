import OMAReductions.R_mo_439695_R1_H1_R1

-- Step mo-439695.R1.H1.R1.H1: hypothesis H1 of reduction mo-439695.R1.H1.R1
-- Credit: @Cameron-Lyons
theorem OMA.solution : OMA.R_mo_439695_R1_H1_R1.H1 := by
  rintro G _ _ p q r h _ _ hp hq _ ⟨i,hi⟩ ⟨j,hj⟩ _ ne _ _ _ _ _ ⟨a,e,_⟩ _ _
  have t : orderOf a ≤ 10 := orderOf_le_card_univ.trans h
  rw [e] at t
  have := hp.two_le
  have := hq.two_le
  have := Nat.mul_le_mul_left p (show 3 ≤ q by omega)
  obtain rfl : p = 3 := by omega
  omega
