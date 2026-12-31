import OMAReductions.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R1_H1_R1_H1_R1

/-!
Bisect H1 at n = 50.
-/

namespace OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R1_H1_R1_H1_R1_H1_R1

open NumberField OeisA38552

def H1 : Prop :=
  ∀ n e : ℕ, n ≤ 50 → n ≤ 30256 → Even n → Even e → IsFundamentalDiscr (-(e : ℤ)) →
    classNumberOfDiscriminant (-(e : ℤ)) = n →
    (∃ a : ℕ, Odd a ∧ IsFundamentalDiscr (-(a : ℤ)) ∧
      classNumberOfDiscriminant (-(a : ℤ)) = n) →
    ∃ d : ℕ, e < d ∧ Odd d ∧ IsFundamentalDiscr (-(d : ℤ)) ∧
      classNumberOfDiscriminant (-(d : ℤ)) = n

def H2 : Prop :=
  ∀ n e : ℕ, 50 < n → n ≤ 100 → n ≤ 30256 → Even n → Even e → IsFundamentalDiscr (-(e : ℤ)) →
    classNumberOfDiscriminant (-(e : ℤ)) = n →
    (∃ a : ℕ, Odd a ∧ IsFundamentalDiscr (-(a : ℤ)) ∧
      classNumberOfDiscriminant (-(a : ℤ)) = n) →
    ∃ d : ℕ, e < d ∧ Odd d ∧ IsFundamentalDiscr (-(d : ℤ)) ∧
      classNumberOfDiscriminant (-(d : ℤ)) = n

theorem main : H1 → H2 → OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n e hhi
  by_cases h : n ≤ 50
  · exact h1 n e h
  · exact h2 n e (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R1_H1_R1_H1_R1_H1_R1
