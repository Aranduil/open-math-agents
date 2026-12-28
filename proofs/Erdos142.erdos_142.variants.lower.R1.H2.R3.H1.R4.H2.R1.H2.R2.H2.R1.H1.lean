import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H2_R2_H2_R1

-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H2_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H2_R2_H2_R1.H1
  intro K M T hT hM
  have key : ∀ t, ((T.filter (fun x => x ≤ t ∧ t < x + M)).card) ^ 2 =
      ∑ x ∈ T, ∑ y ∈ T, (if x ≤ t ∧ t < x + M then 1 else 0) * (if y ≤ t ∧ t < y + M then 1 else 0) := by
    intro t
    rw [Finset.card_filter, sq, Finset.sum_mul_sum]
  simp_rw [key]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  have hx' := Finset.mem_Icc.mp (hT hx)
  have hy' := Finset.mem_Icc.mp (hT hy)
  simp_rw [ite_zero_mul_ite_zero, mul_one]
  rw [← Finset.card_filter]
  have : (Finset.Icc 1 (K + M)).filter (fun t => (x ≤ t ∧ t < x + M) ∧ (y ≤ t ∧ t < y + M)) =
      Finset.Ico (max x y) (min x y + M) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [this, Nat.card_Ico]
