import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Extend a small subset to the quota and use monotonicity of the missing-edge count. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V G A C q T
  dsimp only
  intro edges hA hC U hUC
  let r := q - A.card
  let w (x : V) := (A.filter (G.Adj x)).card
  let b (x : V) := (A.filter fun y => ¬ G.Adj x y).card
  change r ≤ C.card at hC
  change T * max r U.card + r * (∑ x ∈ U, b x) ≤ A.card * r * max r U.card
  have large (W : Finset V) (hWC : W ⊆ C) (hW : r ≤ W.card) :
      T * W.card + r * (∑ x ∈ W, b x) ≤ A.card * r * W.card := by
    have hq : q ≤ A.card + W.card := by dsimp [r] at hW; omega
    have hedge := edges W hWC hA hq
    change T * W.card ≤ r * (∑ x ∈ W, w x) at hedge
    have hrow (x : V) : w x + b x = A.card := Finset.card_filter_add_card_filter_not ..
    calc
      _ ≤ r * (∑ x ∈ W, w x) + r * (∑ x ∈ W, b x) := Nat.add_le_add_right hedge _
      _ = r * (∑ x ∈ W, (w x + b x)) := by rw [Finset.sum_add_distrib, Nat.mul_add]
      _ = r * (W.card * A.card) := by simp [hrow]
      _ = _ := by ac_rfl
  by_cases hU : r ≤ U.card
  · rw [max_eq_right hU]
    exact large U hUC hU
  · have hUr : U.card ≤ r := by omega
    obtain ⟨W, hUW, hWC, hWr⟩ := Finset.exists_subsuperset_card_eq hUC hUr hC
    have h := large W hWC hWr.ge
    rw [hWr] at h
    rw [max_eq_left hUr]
    have hsum : (∑ x ∈ U, b x) ≤ ∑ x ∈ W, b x :=
      Finset.sum_le_sum_of_subset_of_nonneg hUW (fun _ _ _ => Nat.zero_le _)
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left r hsum) _).trans h
