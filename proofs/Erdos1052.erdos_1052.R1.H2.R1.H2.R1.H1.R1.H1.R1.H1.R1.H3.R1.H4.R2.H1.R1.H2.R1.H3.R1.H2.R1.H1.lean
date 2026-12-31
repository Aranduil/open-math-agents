import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2_H1_R1_H2_R1_H3_R1_H2_R1

open scoped BigOperators

private lemma empty_filter_contradiction {B : ℕ} {S : Finset ℕ}
    (hB : B ≤ 600) (hS : ∀ z ∈ S, 2626 ≤ z)
    (hprod : 5001 / 5000 < ∏ p ∈ S.filter (fun p => p ≤ B), (1 + 5 / (p : ℚ))) :
    False := by
  have hfilt : S.filter (fun p => p ≤ B) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp hpB
    exact absurd (le_trans (hS p hp) (le_trans hpB hB)) (by norm_num)
  rw [hfilt, Finset.prod_empty] at hprod
  exact absurd hprod (by norm_num)

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2_H1_R1_H2_R1_H3_R1_H2_R1.H1 :=
  fun _ _ _ hB =>
    ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hprod _ _ =>
      False.elim (empty_filter_contradiction hB hS hprod)⟩
