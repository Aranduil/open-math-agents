import OMAReductions.R_oeis_a140454_R2_H2_R1_H1_R1_H3_R1

/-!
# Splitting `[509083648, 590872576)` into 4 range upper bounds

Counts over disjoint `Finset.Ico` intervals are additive, giving 85837 + 85960 + 85127 + 84964 = 341888.
-/

namespace OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H3_R1_H2_R1

private theorem card_split (lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    ((Finset.Ico lo hi).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card =
      ((Finset.Ico lo mid).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card +
        ((Finset.Ico mid hi).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card := by
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive lo mid hi)

def H1 : Prop := ((Finset.Ico 509083648 529530880).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 85837
def H2 : Prop := ((Finset.Ico 529530880 549978112).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 85960
def H3 : Prop := ((Finset.Ico 549978112 570425344).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 85127
def H4 : Prop := ((Finset.Ico 570425344 590872576).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 84964

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H3_R1.H2
  rw [card_split 509083648 529530880 590872576 (by norm_num) (by norm_num),
      card_split 529530880 549978112 590872576 (by norm_num) (by norm_num),
      card_split 549978112 570425344 590872576 (by norm_num) (by norm_num)]
  unfold H1 at h1; unfold H2 at h2; unfold H3 at h3; unfold H4 at h4
  omega

end OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H3_R1_H2_R1
