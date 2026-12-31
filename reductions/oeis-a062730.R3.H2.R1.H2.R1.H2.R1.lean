import OMAReductions.R_oeis_a062730_R3_H2_R1_H2_R1

/-!
Refine H2 at r = 1200.
-/

namespace OMA.R_oeis_a062730_R3_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a062730 Finset
open Nat

def H1 : Prop :=
  ∀ r i j k : ℕ, 600 < r → r ≤ 1200 → 24 ≤ r → i < j → j < k → 2*k ≤ r →
    j-i < k-j → k-j < 2*(j-i) → (k-j)*(r-j-k) < k →
    (r-2*k+2)^2 ≤ r+2 →
    (k-j-(j-i))*(r-i-j) < (k-j)*(k-i) →
    k*(k-j-(j-i))^2 < 2*((j-i)*(k-j)*(k-i))^2 →
    (6 ≤ k-j → ∀ p : ℕ, j < p → p ≤ k → ¬ p.Prime) →
    (∀ q : ℕ, (q+1)*(j-i) ≤ q*(k-j) → r < 3*2^(8*q+8)) →
    (k-j)*k.choose (k-j) ∣ (r-i-j-1).lcmUpto * (k-i-1).choose (j-i) →
    (∀ p : ℕ, r-j < p → p ≤ r-i → ¬ p.Prime) →
    2*r.choose j = r.choose i + r.choose k →
    IsSquare (r+2) ∨ IsSquare (r+4)

def H2 : Prop :=
  ∀ r i j k : ℕ, 1200 < r → 24 ≤ r → i < j → j < k → 2*k ≤ r →
    j-i < k-j → k-j < 2*(j-i) → (k-j)*(r-j-k) < k →
    (r-2*k+2)^2 ≤ r+2 →
    (k-j-(j-i))*(r-i-j) < (k-j)*(k-i) →
    k*(k-j-(j-i))^2 < 2*((j-i)*(k-j)*(k-i))^2 →
    (6 ≤ k-j → ∀ p : ℕ, j < p → p ≤ k → ¬ p.Prime) →
    (∀ q : ℕ, (q+1)*(j-i) ≤ q*(k-j) → r < 3*2^(8*q+8)) →
    (k-j)*k.choose (k-j) ∣ (r-i-j-1).lcmUpto * (k-i-1).choose (j-i) →
    (∀ p : ℕ, r-j < p → p ≤ r-i → ¬ p.Prime) →
    2*r.choose j = r.choose i + r.choose k →
    IsSquare (r+2) ∨ IsSquare (r+4)

theorem main : H1 → H2 → OMA.R_oeis_a062730_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 r i j k hlo
  by_cases h : r ≤ 1200
  · exact h1 r i j k hlo h
  · exact h2 r i j k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a062730_R3_H2_R1_H2_R1_H2_R1
