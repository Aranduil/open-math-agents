import OMAReductions.R_OeisA80101_conjecture_R3_H1_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_OeisA80101_conjecture_R3_H1_R1_H1_R1

open OeisA80101

def H1 : Prop :=
  ∀ p q r i j k d : ℕ, p ≤ 150 → p.Prime → q.Prime → r.Prime →
    p ≠ 2 → q ≠ 2 → r ≠ 2 → p ≠ q → p ≠ r → q ≠ r →
    2 ≤ i → 2 ≤ j → 2 ≤ k → 2^d < p^i → p^i < q^j → q^j < r^k →
    r^k < 2^(d+1) → ∃ t : ℕ, t.Prime ∧ p^i < t ∧ t < r^k

def H2 : Prop :=
  ∀ p q r i j k d : ℕ, 150 < p → p ≤ 300 → p.Prime → q.Prime → r.Prime →
    p ≠ 2 → q ≠ 2 → r ≠ 2 → p ≠ q → p ≠ r → q ≠ r →
    2 ≤ i → 2 ≤ j → 2 ≤ k → 2^d < p^i → p^i < q^j → q^j < r^k →
    r^k < 2^(d+1) → ∃ t : ℕ, t.Prime ∧ p^i < t ∧ t < r^k

theorem main : H1 → H2 → OMA.R_OeisA80101_conjecture_R3_H1_R1.H1 := by
  intro h1 h2 p q r i j k d hhi
  by_cases h : p ≤ 150
  · exact h1 p q r i j k d h
  · exact h2 p q r i j k d (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA80101_conjecture_R3_H1_R1_H1_R1
