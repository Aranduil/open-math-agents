import OMAReductions.R_OeisA231577_conjecture_R1_H2_R1_H3_R1

open OeisA231577

private theorem pos_of (n x : ℕ) (hx : x ∈ Finset.Ico 1 n)
    (hp : (2 ^ x + (n - x) * ((n - x) + 1) / 2).Prime) : 0 < a n := by
  unfold a
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨x, hx, by simp [hp]⟩

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA231577_conjecture_R1_H2_R1_H3_R1.H1 := by
  intro n _ hn
  subst hn
  exact pos_of 100001 27 (Finset.mem_Ico.mpr ⟨by norm_num, by norm_num⟩) (by norm_num)
