import OMAReductions.R_oeis_a140454_R2_H2_R1_H1_R1_H4_R1

/-!
# Splitting `[836239360, 918159360)` into 4 range upper bounds

Counts over disjoint `Finset.Ico` intervals are additive, giving 81954 + 81158 + 81339 + 81843 = 326294.
-/

namespace OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H4_R1_H2_R1

private theorem card_split (lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    ((Finset.Ico lo hi).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card =
      ((Finset.Ico lo mid).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card +
        ((Finset.Ico mid hi).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card := by
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive lo mid hi)

def H1 : Prop := ((Finset.Ico 836239360 856686592).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 81954
def H2 : Prop := ((Finset.Ico 856686592 877133824).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 81158
def H3 : Prop := ((Finset.Ico 877133824 897581056).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 81339
def H4 : Prop := ((Finset.Ico 897581056 918159360).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 81843

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H4_R1.H2
  rw [card_split 836239360 856686592 918159360 (by norm_num) (by norm_num),
      card_split 856686592 877133824 918159360 (by norm_num) (by norm_num),
      card_split 877133824 897581056 918159360 (by norm_num) (by norm_num)]
  unfold H1 at h1; unfold H2 at h2; unfold H3 at h3; unfold H4 at h4
  omega

end OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H4_R1_H2_R1
