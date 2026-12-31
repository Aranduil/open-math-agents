import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Use the strict size constraint and integer cut counts to exclude four odd orders. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n e A B C x y z
  dsimp only
  intro hn hCB hBA hC hB hA hsum hSize hTotal hBudget hx hy hz
  by_contra! h
  have hOrders : n = 13 ∨ n = 15 ∨ n = 17 ∨ n = 19 := by omega
  rcases hOrders with rfl | rfl | rfl | rfl
  · have hSizes : (A = 5 ∧ B = 4 ∧ C = 4) ∨ (A = 5 ∧ B = 5 ∧ C = 3) := by omega
    rcases hSizes with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num at hSize
  · have hA' : A = 5 := by omega
    have hB' : B = 5 := by omega
    have hC' : C = 5 := by omega
    subst A
    subst B
    subst C
    norm_num at hBudget hx hy hz
    omega
  · have hA' : A = 6 := by omega
    have hB' : B = 6 := by omega
    have hC' : C = 5 := by omega
    subst A
    subst B
    subst C
    norm_num at hSize
  · have hSizes : (A = 7 ∧ B = 6 ∧ C = 6) ∨ (A = 7 ∧ B = 7 ∧ C = 5) := by omega
    rcases hSizes with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num at hSize
