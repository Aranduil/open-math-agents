import OMAReductions.R_mo_487945_R1_H3_R1
import Mathlib

-- Step mo-487945.R1.H3.R1.H2
-- Credit: @para1lel

theorem OMA.solution : OMA.R_mo_487945_R1_H3_R1.H2 := by
  intro R _ _ _ π hπ _ _ k e he w hw N _ _ _ hN
  have anti := H3Bridges.typeSeq_antitone π hπ N
  refine (H3Aut.card_aut_of_typeSeq_mu (R := R) π hπ _ (fun s => (_ : ℕ → ℕ) (s - 1))
    (fun s => anti (Nat.sub_le s 1))
    (fun s hs => (hN (s - 1)).trans (dif_neg (Nat.le_sub_one_of_lt hs).not_gt)) N
    fun _ => rfl).trans ?_
  simp only [H3Aut.sum_Icc_one_eq_sum_range_add_one, H3Aut.prod_Icc_one_eq_prod_range_add_one,
    ← Fin.sum_univ_eq_sum_range, ← Fin.prod_univ_eq_prod_range, Nat.add_sub_cancel,
    H3Field.card_quot_span_eq_residueField π hπ]
  refine congr_arg₂ (· * ·) ?_ (Finset.prod_congr rfl fun x _ => ?_)
  · simp only [hN, Fin.is_lt, dif_pos]
    rfl
  · rw [Nat.add_sub_cancel, Nat.add_sub_cancel, hN x, hN (x + 1), dif_pos x.isLt]
    rfl
