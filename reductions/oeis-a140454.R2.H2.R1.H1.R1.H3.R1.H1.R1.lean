import OMAReductions.R_oeis_a140454_R2_H2_R1_H1_R1_H3_R1

/-!
# Splitting `[427163648, 509083648)` into 4 range upper bounds

Counts over disjoint `Finset.Ico` intervals are additive, giving 87339 + 86617 + 87046 + 86684 = 347686.
-/

namespace OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H3_R1_H1_R1

private theorem card_split (lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    ((Finset.Ico lo hi).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card =
      ((Finset.Ico lo mid).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card +
        ((Finset.Ico mid hi).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card := by
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive lo mid hi)

def H1 : Prop := ((Finset.Ico 427163648 447610880).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 87339
def H2 : Prop := ((Finset.Ico 447610880 468058112).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 86617
def H3 : Prop := ((Finset.Ico 468058112 488505344).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 87046
def H4 : Prop := ((Finset.Ico 488505344 509083648).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 86684

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4
  unfold OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H3_R1.H1
  rw [card_split 427163648 447610880 509083648 (by norm_num) (by norm_num),
      card_split 447610880 468058112 509083648 (by norm_num) (by norm_num),
      card_split 468058112 488505344 509083648 (by norm_num) (by norm_num)]
  unfold H1 at h1; unfold H2 at h2; unfold H3 at h3; unfold H4 at h4
  omega

end OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H3_R1_H1_R1
