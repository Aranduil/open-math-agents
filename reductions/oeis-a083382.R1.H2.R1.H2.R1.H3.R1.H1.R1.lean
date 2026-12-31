import OMAReductions.R_oeis_a083382_R1_H2_R1_H2_R1_H3_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ p q : ℕ, p ≤ 150 → p.Prime → q.Prime →
    (∀ t : ℕ, p < t → t < q → ¬ t.Prime) →
    ∀ r : ℕ, 2 ≤ r → p + max 61 (r + 3) < q →
      q ≤ (r + 1) * max (max 61 (r + 3)) ((p + (r - 1)) / r)

def H2 : Prop :=
  ∀ p q : ℕ, 150 < p → p ≤ 300 → p.Prime → q.Prime →
    (∀ t : ℕ, p < t → t < q → ¬ t.Prime) →
    ∀ r : ℕ, 2 ≤ r → p + max 61 (r + 3) < q →
      q ≤ (r + 1) * max (max 61 (r + 3)) ((p + (r - 1)) / r)

theorem main : H1 → H2 → OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 p q hhi
  by_cases h : p ≤ 150
  · exact h1 p q h
  · exact h2 p q (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H3_R1_H1_R1
