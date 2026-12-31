import OMAReductions.R_OeisA233864_conjecture_1_R2_H1_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 4000000000000001200.
-/

namespace OMA.R_OeisA233864_conjecture_1_R2_H1_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 2000000000000000600 < n → n ≤ 4000000000000001200 → (2 * n - 1).Prime →
    2 ≤ ((Finset.Icc 2 (2 * n - 1)).filter fun p =>
      p.Prime ∧ (2 * (2 * n - 1) - p).Prime).card

def H2 : Prop :=
  ∀ n : ℕ, 4000000000000001200 < n → (2 * n - 1).Prime →
    2 ≤ ((Finset.Icc 2 (2 * n - 1)).filter fun p =>
      p.Prime ∧ (2 * (2 * n - 1) - p).Prime).card

theorem main : H1 → H2 → OMA.R_OeisA233864_conjecture_1_R2_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 4000000000000001200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA233864_conjecture_1_R2_H1_R1_H3_R1_H2_R1_H2_R1
