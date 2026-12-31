import OMAReductions.R_oeis_a140454_R2_H2_R1_H1_R1_H3_R1

/-!
# Splitting `[590872576, 672661504)` into 4 range upper bounds

Counts over disjoint `Finset.Ico` intervals are additive, giving 84815 + 84026 + 84251 + 83852 = 336944.
-/

namespace OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H3_R1_H3_R1

private theorem card_split (lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    ((Finset.Ico lo hi).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card =
      ((Finset.Ico lo mid).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card +
        ((Finset.Ico mid hi).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card := by
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive lo mid hi)

def H1 : Prop := ((Finset.Ico 590872576 611319808).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 84815
def H2 : Prop := ((Finset.Ico 611319808 631767040).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 84026
def H3 : Prop := ((Finset.Ico 631767040 652214272).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 84251
def H4 : Prop := ((Finset.Ico 652214272 672661504).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 83852

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4
  unfold OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H3_R1.H3
  rw [card_split 590872576 611319808 672661504 (by norm_num) (by norm_num),
      card_split 611319808 631767040 672661504 (by norm_num) (by norm_num),
      card_split 631767040 652214272 672661504 (by norm_num) (by norm_num)]
  unfold H1 at h1; unfold H2 at h2; unfold H3 at h3; unfold H4 at h4
  omega

end OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H3_R1_H3_R1
