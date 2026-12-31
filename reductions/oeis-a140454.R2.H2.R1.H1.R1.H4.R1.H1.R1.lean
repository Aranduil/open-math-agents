import OMAReductions.R_oeis_a140454_R2_H2_R1_H1_R1_H4_R1

/-!
# Splitting `[754450432, 836239360)` into 4 range upper bounds

Counts over disjoint `Finset.Ico` intervals are additive, giving 82112 + 82365 + 82408 + 82291 = 329176.
-/

namespace OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H4_R1_H1_R1

private theorem card_split (lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    ((Finset.Ico lo hi).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card =
      ((Finset.Ico lo mid).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card +
        ((Finset.Ico mid hi).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card := by
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive lo mid hi)

def H1 : Prop := ((Finset.Ico 754450432 774897664).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 82112
def H2 : Prop := ((Finset.Ico 774897664 795344896).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 82365
def H3 : Prop := ((Finset.Ico 795344896 815792128).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 82408
def H4 : Prop := ((Finset.Ico 815792128 836239360).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 82291

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4
  unfold OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H4_R1.H1
  rw [card_split 754450432 774897664 836239360 (by norm_num) (by norm_num),
      card_split 774897664 795344896 836239360 (by norm_num) (by norm_num),
      card_split 795344896 815792128 836239360 (by norm_num) (by norm_num)]
  unfold H1 at h1; unfold H2 at h2; unfold H3 at h3; unfold H4 at h4
  omega

end OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H4_R1_H1_R1
