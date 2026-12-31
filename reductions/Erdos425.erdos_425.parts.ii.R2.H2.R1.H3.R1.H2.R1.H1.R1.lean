import OMAReductions.R_Erdos425_erdos_425_parts_ii_R2_H2_R1_H3_R1_H2_R1

/-!
Bisect H1 band [4, 304] at r = 154.
-/

namespace OMA.R_Erdos425_erdos_425_parts_ii_R2_H2_R1_H3_R1_H2_R1_H1_R1

open Finset Erdos425 Erdos425.H2Transfer

def H1 : Prop :=
  ∀ r : ℕ, 4 ≤ r → r ≤ 154 → ∀ i : Fin 6, ∃ C : ℝ, 0 < C ∧
    ∀ X : ℝ, 0 ≤ X → ∀ B : Finset ℕ, RProductsDistinct r B →
      (∀ m ∈ B, 0 < m ∧ (m : ℝ) ≤ X ∧ m.primeFactorsList.length = i.val + 1 ∧
        ∀ q : ℕ, q.Prime → q ∣ m → (q : ℝ) ≤ X ^ (H2Transfer.alpha r)) →
      (B.card : ℝ) ≤ C * X ^ (H2Transfer.alpha r)

def H2 : Prop :=
  ∀ r : ℕ, 154 < r → r ≤ 304 → ∀ i : Fin 6, ∃ C : ℝ, 0 < C ∧
    ∀ X : ℝ, 0 ≤ X → ∀ B : Finset ℕ, RProductsDistinct r B →
      (∀ m ∈ B, 0 < m ∧ (m : ℝ) ≤ X ∧ m.primeFactorsList.length = i.val + 1 ∧
        ∀ q : ℕ, q.Prime → q ∣ m → (q : ℝ) ≤ X ^ (H2Transfer.alpha r)) →
      (B.card : ℝ) ≤ C * X ^ (H2Transfer.alpha r)

theorem main : H1 → H2 → OMA.R_Erdos425_erdos_425_parts_ii_R2_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 r hlo hhi
  by_cases h : r ≤ 154
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos425_erdos_425_parts_ii_R2_H2_R1_H3_R1_H2_R1_H1_R1
