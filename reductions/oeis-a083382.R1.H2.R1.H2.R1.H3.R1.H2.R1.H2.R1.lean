import OMAReductions.R_oeis_a083382_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p q : ℕ, 600 < p → p ≤ 1200 → p.Prime → q.Prime →
    (∀ t : ℕ, p < t → t < q → ¬ t.Prime) →
    ∀ r : ℕ, 2 ≤ r → p + max 61 (r + 3) < q →
      q ≤ (r + 1) * max (max 61 (r + 3)) ((p + (r - 1)) / r)

def H2 : Prop :=
  ∀ p q : ℕ, 1200 < p → p.Prime → q.Prime →
    (∀ t : ℕ, p < t → t < q → ¬ t.Prime) →
    ∀ r : ℕ, 2 ≤ r → p + max 61 (r + 3) < q →
      q ≤ (r + 1) * max (max 61 (r + 3)) ((p + (r - 1)) / r)

theorem main : H1 → H2 → OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 p q hlo
  by_cases h : p ≤ 1200
  · exact h1 p q hlo h
  · exact h2 p q (Nat.lt_of_not_ge h)

end OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
