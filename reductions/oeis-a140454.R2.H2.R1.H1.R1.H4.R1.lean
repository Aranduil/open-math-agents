import OMAReductions.R_oeis_a140454_R2_H2_R1_H1_R1

/-!
# Splitting `[754450432, 1000000000)` into 3 range upper bounds

Counts over disjoint `Finset.Ico` intervals are additive, giving `329176 + 326294 + 323561 = 979031`.
-/

namespace OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H4_R1

private theorem card_split (lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    ((Finset.Ico lo hi).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card =
      ((Finset.Ico lo mid).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card +
        ((Finset.Ico mid hi).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card := by
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive lo mid hi)

def H1 : Prop := ((Finset.Ico 754450432 836239360).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 329176
def H2 : Prop := ((Finset.Ico 836239360 918159360).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 326294
def H3 : Prop := ((Finset.Ico 918159360 1000000000).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 323561

theorem main : H1 → H2 → H3 → OMA.R_oeis_a140454_R2_H2_R1_H1_R1.H4 := by
  intro h1 h2 h3
  unfold OMA.R_oeis_a140454_R2_H2_R1_H1_R1.H4
  rw [card_split 754450432 836239360 1000000000 (by norm_num) (by norm_num),
      card_split 836239360 918159360 1000000000 (by norm_num) (by norm_num)]
  unfold H1 at h1; unfold H2 at h2; unfold H3 at h3
  omega

end OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H4_R1
