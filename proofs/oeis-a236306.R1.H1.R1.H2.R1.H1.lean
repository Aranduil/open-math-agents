import OMAReductions.R_oeis_a236306_R1_H1_R1_H2_R1

-- Step oeis-a236306.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a236306.R1.H1.R1.H2.R1
-- Credit: @Cameron-Lyons
-- Credit: @op200
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a236306_R1_H1_R1_H2_R1.H1 := by
  intro q r _ v a b c _ d e
  have h : ∀ n ≤ 600, n % 8 = 7 ∧ (n%5=1 ∨ n%5=4) ∧
      Nat.Prime n ∧ Nat.Prime (n/2) → n=359 ∨ n=479 := by decide +kernel
  rw [show r=q/2 by omega] at b
  refine ⟨83,?_⟩
  rcases h q v ⟨d,e,a,b⟩ with rfl|rfl <;> simp only [IsSquare,not_exists] <;> decide +kernel
