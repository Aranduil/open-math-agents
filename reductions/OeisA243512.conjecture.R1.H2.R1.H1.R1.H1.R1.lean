import OMAReductions.R_OeisA243512_conjecture_R1_H2_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_OeisA243512_conjecture_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 75 → (∀ p : ℕ, p.Prime → n ≠ p + 1) → (∀ p : ℕ, p.Prime → 5 ≤ p → n ≠ (p + 3) / 2) →
    OeisA243512.a n ≠ 0

def H2 : Prop :=
  ∀ n : ℕ, 75 < n → n ≤ 150 → (∀ p : ℕ, p.Prime → n ≠ p + 1) → (∀ p : ℕ, p.Prime → 5 ≤ p → n ≠ (p + 3) / 2) →
    OeisA243512.a n ≠ 0

theorem main : H1 → H2 → OMA.R_OeisA243512_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 75
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA243512_conjecture_R1_H2_R1_H1_R1_H1_R1
