import OMAReductions.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R2_H1_R1_H2_R1_H1_R1

/-!
Refine H2 at n = 300.
-/

namespace OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R2_H1_R1_H2_R1_H1_R1_H2_R1

open NumberField OeisA38552 Polynomial

def H1 : Prop :=
  ∀ n r : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → Even n → IsA038552 n r → r % 4 = 1 →
    ∃ k : ℕ, r < k ∧ Odd k ∧ IsFundamentalDiscr (-(k : ℤ)) ∧
      classNumberOfDiscriminant (-(k : ℤ)) = n

def H2 : Prop :=
  ∀ n r : ℕ, 300 < n → n ≤ 300 → Even n → IsA038552 n r → r % 4 = 1 →
    ∃ k : ℕ, r < k ∧ Odd k ∧ IsFundamentalDiscr (-(k : ℤ)) ∧
      classNumberOfDiscriminant (-(k : ℤ)) = n

theorem main : H1 → H2 → OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n r hlo
  by_cases h : n ≤ 300
  · exact h1 n r hlo h
  · exact h2 n r (Nat.lt_of_not_ge h)

end OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R2_H1_R1_H2_R1_H1_R1_H2_R1
