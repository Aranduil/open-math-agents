import OMAReductions.R_oeis_a140454_R2_H2_R1_H1_R1

/-!
# Splitting `[0, 100000000)` (`k = 1..8`) into 4 upper bounds

`OMA.R_oeis_a140454_R2_H2_R1_H1_R1.H1` asserts `a k ≤ target` for `1 ≤ k ≤ 8`. By additivity of
`Finset.card` over disjoint `Finset.Ico` intervals, we split this into:

- `H1`: upper bounds for `k = 1..7` (covering `[0, 10000000)`, `a 7 ≤ 74914`),
- `H2`: upper bound on `[10000000, 39884417)` (`≤ 175924`),
- `H3`: upper bound on `[39884417, 69768833)` (`≤ 158718`),
- `H4`: upper bound on `[69768833, 100000000)` (`≤ 153977`).

Summing gives `74914 + 175924 + 158718 + 153977 = 563533`, establishing `a 8 ≤ 563533`.
-/

namespace OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a140454

private theorem card_split (lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    ((Finset.Ico lo hi).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card =
      ((Finset.Ico lo mid).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card +
        ((Finset.Ico mid hi).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card := by
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive lo mid hi)

/-- Upper bounds for `k = 1..7` (all candidates in `[0, 10000000)`). -/
def H1 : Prop :=
  a 1 ≤ 4 ∧ a 2 ≤ 13 ∧ a 3 ≤ 52 ∧ a 4 ≤ 259 ∧
  a 5 ≤ 1595 ∧ a 6 ≤ 10548 ∧ a 7 ≤ 74914

/-- Upper bound on `[10000000, 39884417)`. -/
def H2 : Prop :=
  ((Finset.Ico 10000000 39884417).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 175924

/-- Upper bound on `[39884417, 69768833)`. -/
def H3 : Prop :=
  ((Finset.Ico 39884417 69768833).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 158718

/-- Upper bound on `[69768833, 100000000)`. -/
def H4 : Prop :=
  ((Finset.Ico 69768833 100000000).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 153977

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a140454_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩ := h1
  refine ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ?_⟩
  unfold a
  rw [Finset.range_eq_Ico, show (10 : ℕ) ^ 8 = 100000000 by norm_num,
    card_split 0 10000000 100000000 (by norm_num) (by norm_num),
    card_split 10000000 39884417 100000000 (by norm_num) (by norm_num),
    card_split 39884417 69768833 100000000 (by norm_num) (by norm_num)]
  unfold a at ha7
  rw [Finset.range_eq_Ico, show (10 : ℕ) ^ 7 = 10000000 by norm_num] at ha7
  unfold H2 at h2; unfold H3 at h3; unfold H4 at h4
  omega

end OMA.R_oeis_a140454_R2_H2_R1_H1_R1_H1_R1
