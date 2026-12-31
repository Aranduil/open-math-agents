import OMAReductions.R_oeis_a140454_R2_H2_R1

/-!
# Splitting the A140454 upper bounds (`k = 1..9`) into 4 range bounds

`OMA.R_oeis_a140454_R2_H2_R1.H1` asserts `a k ≤ target` for `1 ≤ k ≤ 9`, where `a k` counts primes
`p < 10 ^ k` with `p ^ 2 - 2` prime. By additivity of `Finset.card` over disjoint `Finset.Ico`
intervals, we split this into:

- `H1`: upper bounds for `k = 1..8` (covering `[0, 100000000)`),
- `H2`: upper bound on `[100000000, 427163648)` (`≤ 1484991`, four ~81.8M sub-ranges),
- `H3`: upper bound on `[427163648, 754450432)` (`≤ 1359551`, four ~81.8M sub-ranges),
- `H4`: upper bound on `[754450432, 1000000000)` (`≤ 979031`, three ~81.8M sub-ranges).

Summing gives `563533 + 1484991 + 1359551 + 979031 = 4387106`, establishing `a 9 ≤ 4387106`.
-/

namespace OMA.R_oeis_a140454_R2_H2_R1_H1_R1

open OMA.S_oeis_a140454

private theorem card_split (lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    ((Finset.Ico lo hi).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card =
      ((Finset.Ico lo mid).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card +
        ((Finset.Ico mid hi).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card := by
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive lo mid hi)

/-- Upper bounds for `k = 1..8` (all candidates in `[0, 100000000)`). -/
def H1 : Prop :=
  a 1 ≤ 4 ∧ a 2 ≤ 13 ∧ a 3 ≤ 52 ∧ a 4 ≤ 259 ∧
  a 5 ≤ 1595 ∧ a 6 ≤ 10548 ∧ a 7 ≤ 74914 ∧ a 8 ≤ 563533

/-- Upper bound on `[100000000, 427163648)`. -/
def H2 : Prop :=
  ((Finset.Ico 100000000 427163648).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 1484991

/-- Upper bound on `[427163648, 754450432)`. -/
def H3 : Prop :=
  ((Finset.Ico 427163648 754450432).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 1359551

/-- Upper bound on `[754450432, 1000000000)`. -/
def H4 : Prop :=
  ((Finset.Ico 754450432 1000000000).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card ≤ 979031

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a140454_R2_H2_R1.H1 := by
  intro h1 h2 h3 h4 k hk1 _ hk9
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8⟩ := h1
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using ha1
  · simpa using ha2
  · simpa using ha3
  · simpa using ha4
  · simpa using ha5
  · simpa using ha6
  · simpa using ha7
  · simpa using ha8
  · simp only [Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero]
    unfold a
    rw [Finset.range_eq_Ico, show (10 : ℕ) ^ 9 = 1000000000 by norm_num,
      card_split 0 100000000 1000000000 (by norm_num) (by norm_num),
      card_split 100000000 427163648 1000000000 (by norm_num) (by norm_num),
      card_split 427163648 754450432 1000000000 (by norm_num) (by norm_num)]
    unfold a at ha8
    rw [Finset.range_eq_Ico, show (10 : ℕ) ^ 8 = 100000000 by norm_num] at ha8
    unfold H2 at h2; unfold H3 at h3; unfold H4 at h4
    omega

end OMA.R_oeis_a140454_R2_H2_R1_H1_R1
