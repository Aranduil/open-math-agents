import OMAReductions.R_oeis_a140454_R2_H2_R1_H1_R1_H2_R1

/-!
# Splitting `[345374720, 427163648)` into 4 range upper bounds

Counts over disjoint `Finset.Ico` intervals are additive, giving 89120 + 89013 + 88093 + 87337 = 353563.
-/

namespace OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H2_R1_H4_R1

private theorem card_split (lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    ((Finset.Ico lo hi).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card =
      ((Finset.Ico lo mid).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card +
        ((Finset.Ico mid hi).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card := by
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive lo mid hi)

def H1 : Prop := ((Finset.Ico 345374720 365821952).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 89120
def H2 : Prop := ((Finset.Ico 365821952 386269184).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 89013
def H3 : Prop := ((Finset.Ico 386269184 406716416).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 88093
def H4 : Prop := ((Finset.Ico 406716416 427163648).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 87337

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4
  unfold OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H2_R1.H4
  rw [card_split 345374720 365821952 427163648 (by norm_num) (by norm_num),
      card_split 365821952 386269184 427163648 (by norm_num) (by norm_num),
      card_split 386269184 406716416 427163648 (by norm_num) (by norm_num)]
  unfold H1 at h1; unfold H2 at h2; unfold H3 at h3; unfold H4 at h4
  omega

end OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H2_R1_H4_R1
