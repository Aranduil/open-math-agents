import OMAReductions.R_arxiv_2307_09736_R3_H2_R1_H2_R1

/-!
Bisect H1 band (64, 364] at m = 214.
-/

namespace OMA.R_arxiv_2307_09736_R3_H2_R1_H2_R1_H1_R1

open Finset Matrix

def H1 : Prop :=
  ∀ m : ℕ, 64 < m → m ≤ 214 → ¬ IsPrimePow (4*m-3) →
    (¬ ∃ l : List ℕ, l.prod = 4*m ∧ ∀ r ∈ l,
      r = 2 ∨ (∃ j : ℕ, 0 < j ∧ j ≤ 64 ∧ r = 4*j) ∨
      ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ r = (if q % 4 = 3 then q+1 else 2*(q+1))) →
    ∃ H : Matrix (Fin (4*m-2)) (Fin (4*m-2)) ℤ, H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ 3

def H2 : Prop :=
  ∀ m : ℕ, 214 < m → m ≤ 364 → ¬ IsPrimePow (4*m-3) →
    (¬ ∃ l : List ℕ, l.prod = 4*m ∧ ∀ r ∈ l,
      r = 2 ∨ (∃ j : ℕ, 0 < j ∧ j ≤ 64 ∧ r = 4*j) ∨
      ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ r = (if q % 4 = 3 then q+1 else 2*(q+1))) →
    ∃ H : Matrix (Fin (4*m-2)) (Fin (4*m-2)) ℤ, H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ 3

theorem main : H1 → H2 → OMA.R_arxiv_2307_09736_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 214
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2307_09736_R3_H2_R1_H2_R1_H1_R1
