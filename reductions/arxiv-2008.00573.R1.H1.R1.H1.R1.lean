import OMAReductions.R_arxiv_2008_00573_R1_H1_R1

/-!
Bisect H1 at e = 150.
-/

namespace OMA.R_arxiv_2008_00573_R1_H1_R1_H1_R1

open OMA.S_arxiv_2008_00573

def H1 : Prop :=
  ∀ e n m : ℕ, e ≤ 150 → 0 < n → 0 < m →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
      (∀ i, 0 < d i) → (∀ j, 0 < t j) →
      (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m ≤ e →
        ∃ M : FlagMap e, HasDegrees M d t

def H2 : Prop :=
  ∀ e n m : ℕ, 150 < e → e ≤ 300 → 0 < n → 0 < m →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
      (∀ i, 0 < d i) → (∀ j, 0 < t j) →
      (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m ≤ e →
        ∃ M : FlagMap e, HasDegrees M d t

theorem main : H1 → H2 → OMA.R_arxiv_2008_00573_R1_H1_R1.H1 := by
  intro h1 h2 e n m hhi
  by_cases h : e ≤ 150
  · exact h1 e n m h
  · exact h2 e n m (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2008_00573_R1_H1_R1_H1_R1
