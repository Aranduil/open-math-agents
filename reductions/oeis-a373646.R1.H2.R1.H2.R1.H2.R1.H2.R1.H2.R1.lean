import OMAReductions.R_oeis_a373646_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a373646_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a373646 OMA.R_oeis_a373646_R1_H2_R1

def H1 : Prop :=
  ∀ n e x q p u : ℕ, 600 < n → n ≤ 1200 → 8541224 < n → 6 ≤ 2^e → x < 2^e → q.Prime →
    2*2^e < q → q+23 ≤ 24*2^e → n = x*(8*x-7) + 2^e*q →
    n ≤ (x+2^e)*(8*(x+2^e)-7) → (¬9 ∣ 32*n+49) →
    p.Prime → 5 ≤ p → n < 8*p^4 → 32*n+49 = p^2*u →
    225 < u → ∀ j b y : ℕ, b < 2^j*p → 16*b ≡ 7 [MOD p] →
    0 < y → y%2=1 → y < 24*2^j → n = b*(8*b-7) + 2^j*p^2*y →
    n ≤ (b+2^j*p)*(8*(b+2^j*p)-7) → 2*2^j < p →
    (2*(2^j*y) < p ∨ ∃ r : ℕ, r.Prime ∧ r ∣ y ∧ 2*2^j < r) →
    ∃ k < x+2^e, k ≠ x ∧ k*(8*k-7) < n ∧
      ∀ d : ℕ, d ∣ n-k*(8*k-7) → 1 < d →
        d.minFac ≤ (∑ i ∈ ((n-k*(8*k-7))/d).divisors, i) + 1

def H2 : Prop :=
  ∀ n e x q p u : ℕ, 1200 < n → 8541224 < n → 6 ≤ 2^e → x < 2^e → q.Prime →
    2*2^e < q → q+23 ≤ 24*2^e → n = x*(8*x-7) + 2^e*q →
    n ≤ (x+2^e)*(8*(x+2^e)-7) → (¬9 ∣ 32*n+49) →
    p.Prime → 5 ≤ p → n < 8*p^4 → 32*n+49 = p^2*u →
    225 < u → ∀ j b y : ℕ, b < 2^j*p → 16*b ≡ 7 [MOD p] →
    0 < y → y%2=1 → y < 24*2^j → n = b*(8*b-7) + 2^j*p^2*y →
    n ≤ (b+2^j*p)*(8*(b+2^j*p)-7) → 2*2^j < p →
    (2*(2^j*y) < p ∨ ∃ r : ℕ, r.Prime ∧ r ∣ y ∧ 2*2^j < r) →
    ∃ k < x+2^e, k ≠ x ∧ k*(8*k-7) < n ∧
      ∀ d : ℕ, d ∣ n-k*(8*k-7) → 1 < d →
        d.minFac ≤ (∑ i ∈ ((n-k*(8*k-7))/d).divisors, i) + 1

theorem main : H1 → H2 → OMA.R_oeis_a373646_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n e x q p u hlo
  by_cases h : n ≤ 1200
  · exact h1 n e x q p u hlo h
  · exact h2 n e x q p u (Nat.lt_of_not_ge h)

end OMA.R_oeis_a373646_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
