import OMAReductions.R_oeis_a140454_R1_H4_R1

/-!
# Splitting `[700107264, 1000000000)` into 4 range counts

Counts over disjoint `Finset.Ico` intervals are additive, giving
`303216 + 303978 + 296037 + 296904 = 1200135`.
The interior boundaries are aligned to multiples of `2 ^ 20`.
-/

namespace OMA.R_oeis_a140454_R1_H4_R1_H4_R2

open OMA.S_oeis_a140454

private theorem card_split (lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    ((Finset.Ico lo hi).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card =
      ((Finset.Ico lo mid).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card +
        ((Finset.Ico mid hi).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card := by
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive lo mid hi)

/-- Count on `[700107264, 774897664)`. -/
def H1 : Prop := ((Finset.Ico 700107264 774897664).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 303216

/-- Count on `[774897664, 850395136)`. -/
def H2 : Prop := ((Finset.Ico 774897664 850395136).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 303978

/-- Count on `[850395136, 924844032)`. -/
def H3 : Prop := ((Finset.Ico 850395136 924844032).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 296037

/-- Count on `[924844032, 1000000000)`. -/
def H4 : Prop := ((Finset.Ico 924844032 1000000000).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 296904

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a140454_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4
  unfold OMA.R_oeis_a140454_R1_H4_R1.H4
  rw [card_split 700107264 774897664 1000000000 (by norm_num) (by norm_num),
      card_split 774897664 850395136 1000000000 (by norm_num) (by norm_num),
      card_split 850395136 924844032 1000000000 (by norm_num) (by norm_num)]
  unfold H1 at h1; unfold H2 at h2; unfold H3 at h3; unfold H4 at h4
  omega

end OMA.R_oeis_a140454_R1_H4_R1_H4_R2
