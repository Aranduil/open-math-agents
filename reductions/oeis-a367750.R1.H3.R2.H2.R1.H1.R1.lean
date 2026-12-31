import OMAReductions.R_oeis_a367750_R1_H3_R2_H2_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_oeis_a367750_R1_H3_R2_H2_R1_H1_R1

open OMA.S_oeis_a367750

def H1 : Prop :=
  ∀ k p : ℕ, k ≤ 150 → p.Prime →
    (∀ r : ℕ, r.Prime → (r ∈ terms k ↔ r < p)) →
    ¬ (a (k+1)).Prime → ¬ (a (k+2)).Prime →
    (∀ r : ℕ, r.Prime → r < p → r ∣ a (k+1) * a (k+2)) →
    ¬ p ∣ a (k+1) → ¬ p ∣ a (k+2)

def H2 : Prop :=
  ∀ k p : ℕ, 150 < k → k ≤ 300 → p.Prime →
    (∀ r : ℕ, r.Prime → (r ∈ terms k ↔ r < p)) →
    ¬ (a (k+1)).Prime → ¬ (a (k+2)).Prime →
    (∀ r : ℕ, r.Prime → r < p → r ∣ a (k+1) * a (k+2)) →
    ¬ p ∣ a (k+1) → ¬ p ∣ a (k+2)

theorem main : H1 → H2 → OMA.R_oeis_a367750_R1_H3_R2_H2_R1.H1 := by
  intro h1 h2 k p hhi
  by_cases h : k ≤ 150
  · exact h1 k p h
  · exact h2 k p (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a367750_R1_H3_R2_H2_R1_H1_R1
