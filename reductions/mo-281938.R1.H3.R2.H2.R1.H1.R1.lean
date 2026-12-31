import OMAReductions.R_mo_281938_R1_H3_R2_H2_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_mo_281938_R1_H3_R2_H2_R1_H1_R1

open Real Set

def H1 : Prop :=
  ∀ p q a b : ℕ, p ≤ 150 → p.Prime → q.Prime → 2 < p → p < q → 0 < b → b < a →
    q^b < p^a → p^(2*a+1) < q^(2*b+1) → (19 < q ∨ 16 < a) →
    ∃ u v : ℕ, 0 < v ∧
      ((p^u * a^v < (a+1)^v ∧ (b+1)^v < q^u * b^v) ∨
       ((a+1)^v < p^u * a^v ∧ q^u * b^v < (b+1)^v))

def H2 : Prop :=
  ∀ p q a b : ℕ, 150 < p → p ≤ 300 → p.Prime → q.Prime → 2 < p → p < q → 0 < b → b < a →
    q^b < p^a → p^(2*a+1) < q^(2*b+1) → (19 < q ∨ 16 < a) →
    ∃ u v : ℕ, 0 < v ∧
      ((p^u * a^v < (a+1)^v ∧ (b+1)^v < q^u * b^v) ∨
       ((a+1)^v < p^u * a^v ∧ q^u * b^v < (b+1)^v))

theorem main : H1 → H2 → OMA.R_mo_281938_R1_H3_R2_H2_R1.H1 := by
  intro h1 h2 p q a b hhi
  by_cases h : p ≤ 150
  · exact h1 p q a b h
  · exact h2 p q a b (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_281938_R1_H3_R2_H2_R1_H1_R1
