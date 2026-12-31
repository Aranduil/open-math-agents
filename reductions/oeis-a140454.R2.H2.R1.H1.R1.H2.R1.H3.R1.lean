import OMAReductions.R_oeis_a140454_R2_H2_R1_H1_R1_H2_R1

/-!
# Splitting `[263585792, 345374720)` into 4 range upper bounds

Counts over disjoint `Finset.Ico` intervals are additive, giving 91403 + 91291 + 89658 + 90108 = 362460.
-/

namespace OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H2_R1_H3_R1

private theorem card_split (lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    ((Finset.Ico lo hi).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card =
      ((Finset.Ico lo mid).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card +
        ((Finset.Ico mid hi).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card := by
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive lo mid hi)

def H1 : Prop := ((Finset.Ico 263585792 284033024).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 91403
def H2 : Prop := ((Finset.Ico 284033024 304480256).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 91291
def H3 : Prop := ((Finset.Ico 304480256 324927488).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 89658
def H4 : Prop := ((Finset.Ico 324927488 345374720).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 90108

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  unfold OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H2_R1.H3
  rw [card_split 263585792 284033024 345374720 (by norm_num) (by norm_num),
      card_split 284033024 304480256 345374720 (by norm_num) (by norm_num),
      card_split 304480256 324927488 345374720 (by norm_num) (by norm_num)]
  unfold H1 at h1; unfold H2 at h2; unfold H3 at h3; unfold H4 at h4
  omega

end OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H2_R1_H3_R1
