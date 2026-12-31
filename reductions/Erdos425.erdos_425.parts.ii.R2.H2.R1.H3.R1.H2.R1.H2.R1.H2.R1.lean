import OMAReductions.R_Erdos425_erdos_425_parts_ii_R2_H2_R1_H3_R1_H2_R1_H2_R1

/-!
Refine H2 at r = 1216.
-/

namespace OMA.R_Erdos425_erdos_425_parts_ii_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

open Finset Erdos425 Erdos425.H2Transfer

def H1 : Prop :=
  ∀ r : ℕ, 608 < r → r ≤ 1216 → ∀ i : Fin 6, ∃ C : ℝ, 0 < C ∧
    ∀ X : ℝ, 0 ≤ X → ∀ B : Finset ℕ, RProductsDistinct r B →
      (∀ m ∈ B, 0 < m ∧ (m : ℝ) ≤ X ∧ m.primeFactorsList.length = i.val + 1 ∧
        ∀ q : ℕ, q.Prime → q ∣ m → (q : ℝ) ≤ X ^ (H2Transfer.alpha r)) →
      (B.card : ℝ) ≤ C * X ^ (H2Transfer.alpha r)

def H2 : Prop :=
  ∀ r : ℕ, 1216 < r → ∀ i : Fin 6, ∃ C : ℝ, 0 < C ∧
    ∀ X : ℝ, 0 ≤ X → ∀ B : Finset ℕ, RProductsDistinct r B →
      (∀ m ∈ B, 0 < m ∧ (m : ℝ) ≤ X ∧ m.primeFactorsList.length = i.val + 1 ∧
        ∀ q : ℕ, q.Prime → q ∣ m → (q : ℝ) ≤ X ^ (H2Transfer.alpha r)) →
      (B.card : ℝ) ≤ C * X ^ (H2Transfer.alpha r)

theorem main : H1 → H2 → OMA.R_Erdos425_erdos_425_parts_ii_R2_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 1216
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_Erdos425_erdos_425_parts_ii_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
