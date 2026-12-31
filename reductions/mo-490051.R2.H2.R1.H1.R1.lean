import OMAReductions.R_mo_490051_R2_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_mo_490051_R2_H2_R1_H1_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (F : Finset (Finset (Fin n))), 0 < n →
    (∀ i : Fin n, ∃ A ∈ F, i ∈ A) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ k : Fin n, ({k} : Finset (Fin n)) ∉ F) →
    ∃ k : Fin n,
      (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
        ∑ A ∈ F.filter (fun A => k ∈ A), A.card

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ (F : Finset (Finset (Fin n))), 0 < n →
    (∀ i : Fin n, ∃ A ∈ F, i ∈ A) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ k : Fin n, ({k} : Finset (Fin n)) ∉ F) →
    ∃ k : Fin n,
      (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
        ∑ A ∈ F.filter (fun A => k ∈ A), A.card

theorem main : H1 → H2 → OMA.R_mo_490051_R2_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_490051_R2_H2_R1_H1_R1
