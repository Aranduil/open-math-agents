import OMAReductions.R_oeis_a140454_R2_H2_R1_H1_R1_H3_R1

/-!
# Splitting `[672661504, 754450432)` into 4 range upper bounds

Counts over disjoint `Finset.Ico` intervals are additive, giving 83176 + 83654 + 83634 + 82569 = 333033.
-/

namespace OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H3_R1_H4_R1

private theorem card_split (lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    ((Finset.Ico lo hi).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card =
      ((Finset.Ico lo mid).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card +
        ((Finset.Ico mid hi).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card := by
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive lo mid hi)

def H1 : Prop := ((Finset.Ico 672661504 693108736).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 83176
def H2 : Prop := ((Finset.Ico 693108736 713555968).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 83654
def H3 : Prop := ((Finset.Ico 713555968 734003200).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 83634
def H4 : Prop := ((Finset.Ico 734003200 754450432).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 82569

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4
  unfold OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H3_R1.H4
  rw [card_split 672661504 693108736 754450432 (by norm_num) (by norm_num),
      card_split 693108736 713555968 754450432 (by norm_num) (by norm_num),
      card_split 713555968 734003200 754450432 (by norm_num) (by norm_num)]
  unfold H1 at h1; unfold H2 at h2; unfold H3 at h3; unfold H4 at h4
  omega

end OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H3_R1_H4_R1
