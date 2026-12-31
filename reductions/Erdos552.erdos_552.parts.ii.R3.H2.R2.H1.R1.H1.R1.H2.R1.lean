import OMAReductions.R_Erdos552_erdos_552_parts_ii_R3_H2_R2_H1_R1_H1_R1

/-!
Refine H2 at c = 300.
-/

namespace OMA.R_Erdos552_erdos_552_parts_ii_R3_H2_R2_H1_R1_H1_R1_H2_R1

open SimpleGraph Finset

def H1 : Prop :=
  ∀ c : ℕ, 150 < c → c ≤ 300 → c ≤ 300 → ∃ D : ℕ, ∀ q : ℕ, D ≤ q →
    ∀ A : Fin (q^2) → Finset (Fin (q^2)),
      (∀ i, i ∉ A i) → (∀ i j, i ∈ A j ↔ j ∈ A i) →
      (∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1) →
      (∀ i, q ≤ (A i).card + c ∧ (A i).card ≤ q + c + 1) →
      ∃ r : ℕ, 2 ≤ r ∧ q ≤ r + D ∧ r ≤ q + D ∧
        ∃ L : Fin (r^2+r+1) → Finset (Fin (r^2+r+1)),
          (∀ i, (L i).card = r + 1) ∧ (∀ i j, i ≠ j → (L i ∩ L j).card = 1)

def H2 : Prop :=
  ∀ c : ℕ, 300 < c → c ≤ 300 → ∃ D : ℕ, ∀ q : ℕ, D ≤ q →
    ∀ A : Fin (q^2) → Finset (Fin (q^2)),
      (∀ i, i ∉ A i) → (∀ i j, i ∈ A j ↔ j ∈ A i) →
      (∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1) →
      (∀ i, q ≤ (A i).card + c ∧ (A i).card ≤ q + c + 1) →
      ∃ r : ℕ, 2 ≤ r ∧ q ≤ r + D ∧ r ≤ q + D ∧
        ∃ L : Fin (r^2+r+1) → Finset (Fin (r^2+r+1)),
          (∀ i, (L i).card = r + 1) ∧ (∀ i j, i ≠ j → (L i ∩ L j).card = 1)

theorem main : H1 → H2 → OMA.R_Erdos552_erdos_552_parts_ii_R3_H2_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 c hlo
  by_cases h : c ≤ 300
  · exact h1 c hlo h
  · exact h2 c (Nat.lt_of_not_ge h)

end OMA.R_Erdos552_erdos_552_parts_ii_R3_H2_R2_H1_R1_H1_R1_H2_R1
