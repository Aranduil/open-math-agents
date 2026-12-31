import OMAReductions.R_OeisA1157_conjecture_R2_H1_R1_H1_R1_H1_R1

/-!
Bisect H1 at r = 150.
-/

namespace OMA.R_OeisA1157_conjecture_R2_H1_R1_H1_R1_H1_R1_H1_R1

open Finset ArithmeticFunction
open scoped sigma

def H1 : Prop :=
  ∀ r p q α β m n : ℕ, r ≤ 150 → r.Prime → p.Prime → q.Prime → p ≠ q →
    0 < α → 0 < β → 3 ≤ m → 3 ≤ n → p^(r*α) < q^(r*β) →
    (∑ j ∈ range m, (p^(r*α))^j) ≠ ∑ j ∈ range n, (q^(r*β))^j

def H2 : Prop :=
  ∀ r p q α β m n : ℕ, 150 < r → r ≤ 300 → r.Prime → p.Prime → q.Prime → p ≠ q →
    0 < α → 0 < β → 3 ≤ m → 3 ≤ n → p^(r*α) < q^(r*β) →
    (∑ j ∈ range m, (p^(r*α))^j) ≠ ∑ j ∈ range n, (q^(r*β))^j

theorem main : H1 → H2 → OMA.R_OeisA1157_conjecture_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 r p q α β m n hhi
  by_cases h : r ≤ 150
  · exact h1 r p q α β m n h
  · exact h2 r p q α β m n (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA1157_conjecture_R2_H1_R1_H1_R1_H1_R1_H1_R1
