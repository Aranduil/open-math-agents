import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1

-- Step g-gasca-maeztu-7.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1.H1.R1.H3.R1.H4.R1.H2: hypothesis H2 of reduction g-gasca-maeztu-7.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1.H1.R1.H3.R1.H4.R1
-- Credit: @doncan-orozco
-- H2 := ∀ (n : ℕ) (A B : Fin n → ℕ) (P Q : Equiv.Perm (Fin n)),     let X := fun i => (A i:ℚ)     let Y := fun i => (B i:ℚ)     (∀ i, X i+Y (P i)=X (Q i)+Y (Q i)) →     ∃ z : ℤ, (∑ i, X i^2*Y (P i))-(∑ i, X i^2*Y i)=2*z

open Finset

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro n A B P Q X Y h
  have e1 : ∑ i, (X i + Y (P i))^2 = ∑ i, (X i + Y i)^2 := by
    calc ∑ i, (X i + Y (P i))^2 = ∑ i, (X (Q i) + Y (Q i))^2 := by
          refine Finset.sum_congr rfl (fun i _ => ?_); rw [h i]
      _ = ∑ i, (X i + Y i)^2 := Equiv.sum_comp Q (fun i => (X i + Y i)^2)
  have e2 : ∑ i, Y (P i)^2 = ∑ i, Y i^2 := Equiv.sum_comp P (fun i => Y i ^ 2)
  have sq : ∑ i, (X i * Y (P i) - X i * Y i) = 0 := by
    have t : ∑ i, ((X i + Y (P i))^2 - (X i + Y i)^2 - (Y (P i)^2 - Y i^2)) =
        2 * ∑ i, (X i * Y (P i) - X i * Y i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, e1, e2] at t
    linarith
  refine ⟨∑ i, ((A i).choose 2 : ℤ) * ((B (P i) : ℤ) - B i), ?_⟩
  push_cast
  simp only [Nat.cast_choose_two]
  have key : ∀ i, X i^2 * Y (P i) - X i^2 * Y i =
      2 * ((A i : ℚ) * ((A i : ℚ) - 1) / 2 * ((B (P i) : ℚ) - B i)) +
        (X i * Y (P i) - X i * Y i) := by
    intro i; simp only [X, Y]; ring
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun i _ => key i),
    Finset.sum_add_distrib, sq, ← Finset.mul_sum]
  ring
