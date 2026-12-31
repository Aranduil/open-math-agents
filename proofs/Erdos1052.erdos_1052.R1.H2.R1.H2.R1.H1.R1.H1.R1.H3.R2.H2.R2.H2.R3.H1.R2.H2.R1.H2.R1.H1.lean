import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R3_H1_R2_H2_R1_H2_R1

/-!
The hypotheses are contradictory. Since r ∈ S and every factor of the product is at least 1,
the product is at least the factor at r, (r + 1) / (r - 2 - |S|), which exceeds 2101 / 2097
whenever r ≤ 600 (it would need 4r ≥ 6299 + 2101 |S|).
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R3_H1_R2_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R3_H1_R2_H2_R1_H2_R1.H1
  intro r _ h2 _
  refine ⟨0, ?_⟩
  intro n _ _ S _ hz hprod _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr
  exfalso
  have hpos : ∀ z ∈ S, (0:ℚ) < (z:ℚ) - 2 - (S.card:ℚ) := by
    intro z hzS
    have h := (hz z hzS).2
    have h' : ((S.card:ℕ):ℚ) + 3 ≤ (z:ℚ) := by exact_mod_cast h
    linarith
  have hone : ∀ z ∈ S, (1:ℚ) ≤ ((z:ℚ) + 1) / ((z:ℚ) - 2 - (S.card:ℚ)) := by
    intro z hzS
    have hp := hpos z hzS
    rw [le_div_iff₀ hp]
    have : (0:ℚ) ≤ S.card := by positivity
    linarith
  have hrest : (1:ℚ) ≤ ∏ z ∈ S.erase r, ((z:ℚ) + 1) / ((z:ℚ) - 2 - (S.card:ℚ)) := by
    have h := Finset.prod_le_prod (s := S.erase r) (f := fun _ : ℕ => (1:ℚ))
      (g := fun z : ℕ => ((z:ℚ) + 1) / ((z:ℚ) - 2 - (S.card:ℚ)))
      (fun _ _ => zero_le_one) (fun z hz' => hone z (Finset.mem_of_mem_erase hz'))
    simpa using h
  have hsplit := Finset.mul_prod_erase S (fun z : ℕ => ((z:ℚ) + 1) / ((z:ℚ) - 2 - (S.card:ℚ))) hr
  rw [← hsplit] at hprod
  have hfr := hone r hr
  have hm := mul_le_mul_of_nonneg_left hrest (zero_le_one.trans hfr)
  rw [mul_one] at hm
  have hfr' : ((r:ℚ) + 1) / ((r:ℚ) - 2 - (S.card:ℚ)) ≤ 2101 / 2097 := le_trans hm hprod
  rw [div_le_div_iff₀ (hpos r hr) (by norm_num)] at hfr'
  have : (0:ℚ) ≤ S.card := by positivity
  have : (r:ℚ) ≤ 600 := by exact_mod_cast h2
  linarith
