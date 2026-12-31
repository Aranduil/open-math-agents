import OMAStatements.S_arxiv_2008_00573_c2

-- Reduction arxiv-2008.00573-c2.R2 of On the degree sequences of dual graphs on surfaces
-- Splits out the families realized directly by an online flag-map construction (single vertex or
-- single face at any non-positive Euler characteristic, the three infinite regular toroidal pairs
-- (6^n, 3^(2n)), (3^(2m), 6^m), and (4^n, 4^n), and the high-maximum-degree families and their
-- duals at any non-positive Euler characteristic) from the remaining balanced interior cases.

open scoped BigOperators

namespace OMA.R_arxiv_2008_00573_c2_R2

open OMA.S_arxiv_2008_00573_c2

def H1 : Prop :=
  ∀ (e n m : ℕ), 0 < n → 0 < m →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
      (∀ i, 0 < d i) → (∀ j, 0 < t j) →
      (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m ≤ e →
      (n = 1 ∨ m = 1 ∨
        (3 ≤ n ∧ m = 2 * n ∧ (∀ i, d i = 6) ∧ (∀ j, t j = 3)) ∨
        (3 ≤ m ∧ n = 2 * m ∧ (∀ i, d i = 3) ∧ (∀ j, t j = 6)) ∨
        (3 ≤ n ∧ m = n ∧ (∀ i, d i = 4) ∧ (∀ j, t j = 4)) ∨
        (3 ≤ n ∧ 3 ≤ m ∧ (∀ i, 3 ≤ d i) ∧ (∀ j, 3 ≤ t j) ∧
          (∃ i, m + 2 * (e - n - m) + 4 ≤ d i) ∧ (∃ j, n + 1 ≤ t j)) ∨
        (3 ≤ n ∧ 3 ≤ m ∧ (∀ i, 3 ≤ d i) ∧ (∀ j, 3 ≤ t j) ∧
          (∃ j, n + 2 * (e - n - m) + 4 ≤ t j) ∧ (∃ i, m + 1 ≤ d i))) →
      ∃ M : FlagMap e, HasDegrees M d t

def H2 : Prop :=
  ∀ (e n m : ℕ), 2 ≤ n → 2 ≤ m →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
      (∀ i, 0 < d i) → (∀ j, 0 < t j) →
      (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m ≤ e →
      ¬ (3 ≤ n ∧ m = 2 * n ∧ (∀ i, d i = 6) ∧ (∀ j, t j = 3)) →
      ¬ (3 ≤ m ∧ n = 2 * m ∧ (∀ i, d i = 3) ∧ (∀ j, t j = 6)) →
      ¬ (3 ≤ n ∧ m = n ∧ (∀ i, d i = 4) ∧ (∀ j, t j = 4)) →
      ¬ (3 ≤ n ∧ 3 ≤ m ∧ (∀ i, 3 ≤ d i) ∧ (∀ j, 3 ≤ t j) ∧
          (∃ i, m + 2 * (e - n - m) + 4 ≤ d i) ∧ (∃ j, n + 1 ≤ t j)) →
      ¬ (3 ≤ n ∧ 3 ≤ m ∧ (∀ i, 3 ≤ d i) ∧ (∀ j, 3 ≤ t j) ∧
          (∃ j, n + 2 * (e - n - m) + 4 ≤ t j) ∧ (∃ i, m + 1 ≤ d i)) →
      ∃ M : FlagMap e, HasDegrees M d t

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2008_00573_c2.main := by
  intro h1 h2 e n m hn hm d t hd ht hsd hst hnm
  by_cases hn1 : n = 1
  · exact h1 e n m hn hm d t hd ht hsd hst hnm (Or.inl hn1)
  by_cases hm1 : m = 1
  · exact h1 e n m hn hm d t hd ht hsd hst hnm (Or.inr (Or.inl hm1))
  by_cases c1 : 3 ≤ n ∧ m = 2 * n ∧ (∀ i, d i = 6) ∧ (∀ j, t j = 3)
  · exact h1 e n m hn hm d t hd ht hsd hst hnm (Or.inr (Or.inr (Or.inl c1)))
  by_cases c2 : 3 ≤ m ∧ n = 2 * m ∧ (∀ i, d i = 3) ∧ (∀ j, t j = 6)
  · exact h1 e n m hn hm d t hd ht hsd hst hnm (Or.inr (Or.inr (Or.inr (Or.inl c2))))
  by_cases c3 : 3 ≤ n ∧ m = n ∧ (∀ i, d i = 4) ∧ (∀ j, t j = 4)
  · exact h1 e n m hn hm d t hd ht hsd hst hnm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c3)))))
  by_cases c4 : 3 ≤ n ∧ 3 ≤ m ∧ (∀ i, 3 ≤ d i) ∧ (∀ j, 3 ≤ t j) ∧
      (∃ i, m + 2 * (e - n - m) + 4 ≤ d i) ∧ (∃ j, n + 1 ≤ t j)
  · exact h1 e n m hn hm d t hd ht hsd hst hnm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c4))))))
  by_cases c5 : 3 ≤ n ∧ 3 ≤ m ∧ (∀ i, 3 ≤ d i) ∧ (∀ j, 3 ≤ t j) ∧
      (∃ j, n + 2 * (e - n - m) + 4 ≤ t j) ∧ (∃ i, m + 1 ≤ d i)
  · exact h1 e n m hn hm d t hd ht hsd hst hnm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr c5))))))
  exact h2 e n m (by omega) (by omega) d t hd ht hsd hst hnm c1 c2 c3 c4 c5

end OMA.R_arxiv_2008_00573_c2_R2
