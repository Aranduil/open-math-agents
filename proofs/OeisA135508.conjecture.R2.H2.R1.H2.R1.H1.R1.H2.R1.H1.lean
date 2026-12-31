import OMAReductions.R_OeisA135508_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R1

/-! Verify the multipliers in the first interval using the residue class of q. -/

-- Step OeisA135508.conjecture.R2.H2.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction OeisA135508.conjecture.R2.H2.R1.H2.R1.H1.R1.H2.R1
-- Credit: @Cameron-Lyons
set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_OeisA135508_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro q r a b c _ _ d _ e _ _ _ h
  have v : ∃ s : ℕ, Nat.Prime s ∧ 7 ≤ s ∧ s ≤ q*25 ∧ q ∣ s+2 ∧ ¬ Nat.Coprime 60 (s-2) := by
    obtain ⟨l,hl⟩ := c.odd_of_ne_two (by omega)
    obtain ⟨j,hj,rfl⟩ : ∃ j < 50, q = 6*j+301 := ⟨(q-301)/6, by omega, by omega⟩
    refine ⟨(6*j+301)*(
        if 6*j+301 ∈ [373] then 3 else
        if 6*j+301 ∈ [337, 397, 409, 487, 499] then 7 else
        if 6*j+301 ∈ [307, 457, 547, 577] then 13 else
        if 6*j+301 ∈ [331, 367] then 19 else
        if 6*j+301 ∈ [379, 439, 541] then 25 else 1)-2, ?_⟩
    interval_cases j <;> norm_num at c <;> norm_num
  obtain ⟨s,p,w,x,t,z⟩ := v
  exact z (h s p w (x.trans (Nat.mul_le_mul_left q (by omega))) (.inl t)).1
