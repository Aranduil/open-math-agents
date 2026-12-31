import OMAReductions.R_OeisA243512_conjecture_R1_H2_R1_H1_R1

/-!
Refine H2 at n = 300.
-/

namespace OMA.R_OeisA243512_conjecture_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → (∀ p : ℕ, p.Prime → n ≠ p + 1) → (∀ p : ℕ, p.Prime → 5 ≤ p → n ≠ (p + 3) / 2) →
    OeisA243512.a n ≠ 0

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 300 → (∀ p : ℕ, p.Prime → n ≠ p + 1) → (∀ p : ℕ, p.Prime → 5 ≤ p → n ≠ (p + 3) / 2) →
    OeisA243512.a n ≠ 0

theorem main : H1 → H2 → OMA.R_OeisA243512_conjecture_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 300
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA243512_conjecture_R1_H2_R1_H1_R1_H2_R1
