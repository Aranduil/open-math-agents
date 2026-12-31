import OMAReductions.R_OeisA80101_conjecture_R3_H2_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_OeisA80101_conjecture_R3_H2_R1_H2_R1_H2_R1

open OeisA80101

def H1 : Prop :=
  ∀ p q i j d : ℕ, 600 < p → p ≤ 1200 → p.Prime → q.Prime → p ≠ 2 → q ≠ 2 → p ≠ q →
    2 ≤ i → 2 ≤ j → 2 ≤ d → p^i < q^j →
    max (q^j) (2^d) < 2 * min (p^i) (2^d) →
    ∃ t : ℕ, t.Prime ∧ min (p^i) (2^d) < t ∧ t < max (q^j) (2^d)

def H2 : Prop :=
  ∀ p q i j d : ℕ, 1200 < p → p.Prime → q.Prime → p ≠ 2 → q ≠ 2 → p ≠ q →
    2 ≤ i → 2 ≤ j → 2 ≤ d → p^i < q^j →
    max (q^j) (2^d) < 2 * min (p^i) (2^d) →
    ∃ t : ℕ, t.Prime ∧ min (p^i) (2^d) < t ∧ t < max (q^j) (2^d)

theorem main : H1 → H2 → OMA.R_OeisA80101_conjecture_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 p q i j d hlo
  by_cases h : p ≤ 1200
  · exact h1 p q i j d hlo h
  · exact h2 p q i j d (Nat.lt_of_not_ge h)

end OMA.R_OeisA80101_conjecture_R3_H2_R1_H2_R1_H2_R1
