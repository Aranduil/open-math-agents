import OMAReductions.R_oeis_a062730_R3_H3_R1_H2_R1

/-!
Refine H2 at r = 1200.
-/

namespace OMA.R_oeis_a062730_R3_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a062730 Finset
open Nat

def H1 : Prop :=
  ∀ r i j k : ℕ, 600 < r → r ≤ 1200 → 24 ≤ r → i < j → j < k → 2*k ≤ r →
    3 ≤ j-i → k-j < j-i → (k-j)*(r-j-k) < k →
    r+2 ≤ (r-2*i-2)^2 →
    (r-i)^(j-i) ≤ j^(j-i) * k.choose (k-j) →
    (j-i)*(r-i).choose (j-i) ∣ (r-2*i-1).lcmUpto * (k-i-1).choose (k-j) →
    (∀ u : ℕ, 2^(8*(u+8)) ≤ k → u*(j-i) < 2*(r-2*j) ∧ u*(k-j) < r-2*j) →
    (∀ p : ℕ, r-j < p → p ≤ r-i → ¬ p.Prime) →
    2*r.choose j = r.choose i + r.choose k →
    IsSquare (r+2) ∨ IsSquare (r+4)

def H2 : Prop :=
  ∀ r i j k : ℕ, 1200 < r → 24 ≤ r → i < j → j < k → 2*k ≤ r →
    3 ≤ j-i → k-j < j-i → (k-j)*(r-j-k) < k →
    r+2 ≤ (r-2*i-2)^2 →
    (r-i)^(j-i) ≤ j^(j-i) * k.choose (k-j) →
    (j-i)*(r-i).choose (j-i) ∣ (r-2*i-1).lcmUpto * (k-i-1).choose (k-j) →
    (∀ u : ℕ, 2^(8*(u+8)) ≤ k → u*(j-i) < 2*(r-2*j) ∧ u*(k-j) < r-2*j) →
    (∀ p : ℕ, r-j < p → p ≤ r-i → ¬ p.Prime) →
    2*r.choose j = r.choose i + r.choose k →
    IsSquare (r+2) ∨ IsSquare (r+4)

theorem main : H1 → H2 → OMA.R_oeis_a062730_R3_H3_R1_H2_R1.H2 := by
  intro h1 h2 r i j k hlo
  by_cases h : r ≤ 1200
  · exact h1 r i j k hlo h
  · exact h2 r i j k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a062730_R3_H3_R1_H2_R1_H2_R1
