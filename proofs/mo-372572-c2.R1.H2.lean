import OMAReductions.R_mo_372572_c2_R1

open OMA.S_mo_372572_c2

theorem OMA.solution : OMA.R_mo_372572_c2_R1.H2 := by
  intro n
  unfold f1 f2
  let S := (Finset.range n).filter fun i => p (i + 1) ≤ n
  have h1 : ((Finset.range n).filter fun i => p (i + 1) ≤ n ∧ p i % 3 ≠ p (i + 1) % 3) =
      S.filter (fun i => ¬ (p i % 3 = p (i + 1) % 3)) := by
    ext i; simp only [S, Finset.mem_filter, Finset.mem_range]; tauto
  have h2 : ((Finset.range n).filter fun i => p (i + 1) ≤ n ∧ p i % 3 = p (i + 1) % 3) =
      S.filter (fun i => p i % 3 = p (i + 1) % 3) := by
    ext i; simp only [S, Finset.mem_filter, Finset.mem_range]; tauto
  rw [h1, h2, add_comm]
  exact Finset.card_filter_add_card_filter_not (s := S) (p := fun i => p i % 3 = p (i + 1) % 3)
