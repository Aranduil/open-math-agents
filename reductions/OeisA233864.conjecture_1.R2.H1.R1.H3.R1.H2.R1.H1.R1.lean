import OMAReductions.R_OeisA233864_conjecture_1_R2_H1_R1_H3_R1_H2_R1

/-!
Bisect H1 band (1000000000000000300, 2000000000000000600] at n = 1500000000000000450.
-/

namespace OMA.R_OeisA233864_conjecture_1_R2_H1_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 1000000000000000300 < n → n ≤ 1500000000000000450 → (2 * n - 1).Prime →
    2 ≤ ((Finset.Icc 2 (2 * n - 1)).filter fun p =>
      p.Prime ∧ (2 * (2 * n - 1) - p).Prime).card

def H2 : Prop :=
  ∀ n : ℕ, 1500000000000000450 < n → n ≤ 2000000000000000600 → (2 * n - 1).Prime →
    2 ≤ ((Finset.Icc 2 (2 * n - 1)).filter fun p =>
      p.Prime ∧ (2 * (2 * n - 1) - p).Prime).card

theorem main : H1 → H2 → OMA.R_OeisA233864_conjecture_1_R2_H1_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 1500000000000000450
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA233864_conjecture_1_R2_H1_R1_H3_R1_H2_R1_H1_R1
