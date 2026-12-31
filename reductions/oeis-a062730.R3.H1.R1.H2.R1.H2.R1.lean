import OMAReductions.R_oeis_a062730_R3_H1_R1_H2_R1

/-!
Refine H2 at r = 600.
-/

namespace OMA.R_oeis_a062730_R3_H1_R1_H2_R1_H2_R1

open Finset OMA.R_oeis_a062730_R3

def H1 : Prop :=
  ∀ r i j k : ℕ, 300 < r → r ≤ 600 → 24 ≤ r → i < j → j < k → 2*k ≤ r →
    11 ≤ k-j → ¬ 3 ∣ k-j → j-i = k-j → (k-j)*(r-j-k) < k →
    (r-2*k+2)^2 ≤ r+2 → r+2 ≤ (r-2*i-2)^2 →
    k-j < 2*Nat.primeCounting (r-i-j-1) →
    (k-j)*k.choose (k-j) ∣ (r-i-j-1).lcmUpto * (k-i-1).choose (j-i) →
    (∀ p : ℕ, r-j < p → p ≤ r-i → ¬ p.Prime) →
    2*r.choose j = r.choose i + r.choose k →
    IsSquare (r+2) ∨ IsSquare (r+4)

def H2 : Prop :=
  ∀ r i j k : ℕ, 600 < r → 24 ≤ r → i < j → j < k → 2*k ≤ r →
    11 ≤ k-j → ¬ 3 ∣ k-j → j-i = k-j → (k-j)*(r-j-k) < k →
    (r-2*k+2)^2 ≤ r+2 → r+2 ≤ (r-2*i-2)^2 →
    k-j < 2*Nat.primeCounting (r-i-j-1) →
    (k-j)*k.choose (k-j) ∣ (r-i-j-1).lcmUpto * (k-i-1).choose (j-i) →
    (∀ p : ℕ, r-j < p → p ≤ r-i → ¬ p.Prime) →
    2*r.choose j = r.choose i + r.choose k →
    IsSquare (r+2) ∨ IsSquare (r+4)

theorem main : H1 → H2 → OMA.R_oeis_a062730_R3_H1_R1_H2_R1.H2 := by
  intro h1 h2 r i j k hlo
  by_cases h : r ≤ 600
  · exact h1 r i j k hlo h
  · exact h2 r i j k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a062730_R3_H1_R1_H2_R1_H2_R1
