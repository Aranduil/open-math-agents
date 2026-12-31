import OMAReductions.R_oeis_a367750_R1_H3_R2_H2_R1_H2_R1

/-!
Refine H2 at k = 1200.
-/

namespace OMA.R_oeis_a367750_R1_H3_R2_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a367750

def H1 : Prop :=
  ∀ k p : ℕ, 600 < k → k ≤ 1200 → p.Prime →
    (∀ r : ℕ, r.Prime → (r ∈ terms k ↔ r < p)) →
    ¬ (a (k+1)).Prime → ¬ (a (k+2)).Prime →
    (∀ r : ℕ, r.Prime → r < p → r ∣ a (k+1) * a (k+2)) →
    ¬ p ∣ a (k+1) → ¬ p ∣ a (k+2)

def H2 : Prop :=
  ∀ k p : ℕ, 1200 < k → p.Prime →
    (∀ r : ℕ, r.Prime → (r ∈ terms k ↔ r < p)) →
    ¬ (a (k+1)).Prime → ¬ (a (k+2)).Prime →
    (∀ r : ℕ, r.Prime → r < p → r ∣ a (k+1) * a (k+2)) →
    ¬ p ∣ a (k+1) → ¬ p ∣ a (k+2)

theorem main : H1 → H2 → OMA.R_oeis_a367750_R1_H3_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 k p hlo
  by_cases h : k ≤ 1200
  · exact h1 k p hlo h
  · exact h2 k p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a367750_R1_H3_R2_H2_R1_H2_R1_H2_R1
