import OMAReductions.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R2_H1_R1_H1_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R2_H1_R1_H1_R1_H1_R1_H1_R1

open NumberField OeisA38552 Polynomial

def H1 : Prop :=
  ∀ n r : ℕ, n ≤ 75 → Even n → IsA038552 n r → r % 4 = 2 →
    ∃ k : ℕ, r < k ∧ Odd k ∧ IsFundamentalDiscr (-(k : ℤ)) ∧
      classNumberOfDiscriminant (-(k : ℤ)) = n

def H2 : Prop :=
  ∀ n r : ℕ, 75 < n → n ≤ 150 → Even n → IsA038552 n r → r % 4 = 2 →
    ∃ k : ℕ, r < k ∧ Odd k ∧ IsFundamentalDiscr (-(k : ℤ)) ∧
      classNumberOfDiscriminant (-(k : ℤ)) = n

theorem main : H1 → H2 → OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n r hhi
  by_cases h : n ≤ 75
  · exact h1 n r h
  · exact h2 n r (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R2_H1_R1_H1_R1_H1_R1_H1_R1
