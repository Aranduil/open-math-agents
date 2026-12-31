import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2_H1_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H4.R2.H1.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H4.R2.H1.R1.H2.R1.H1.R1.H2.R1
-- Credit: @huurou

open scoped BigOperators

private lemma aux_empty (B : ℕ) (S : Finset ℕ) (hB : B ≤ 600) (hSge : ∀ z ∈ S, 2626 ≤ z) :
    S.filter (fun p => p ≤ B) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro p hp hle
  have h1 : 2626 ≤ p := hSge p hp
  have h2 : p ≤ B := hle
  omega

private lemma aux_contradiction (B : ℕ) (S : Finset ℕ) (hB : B ≤ 600) (hSge : ∀ z ∈ S, 2626 ≤ z)
    (hprod : 5001 / 5000 < ∏ p ∈ S.filter (fun p => p ≤ B), (1 + 5 / (p : ℚ))) : False := by
  rw [aux_empty B S hB hSge, Finset.prod_empty] at hprod
  exact absurd hprod (by norm_num)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2_H1_R1_H2_R1_H1_R1_H2_R1.H1 :=
  fun B _ _ hB =>
    ⟨0, fun _ _ _ S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hSge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hprod _ _ =>
      (aux_contradiction B S hB hSge hprod).elim⟩
