import OMAReductions.R_OeisA261307_conjecture_R2_H2_R1_H2_R1

/-!
Bisect H1 at m = 150.
-/

namespace OMA.R_OeisA261307_conjecture_R2_H2_R1_H2_R1_H1_R1

open OeisA261307 OMA.R_OeisA261307_conjecture_R2

def H1 : Prop :=
  ∀ m q S k : ℕ, m ≤ 150 → 113 ≤ m → a m = 0 → q = 7*m+6 → q.Prime →
    S = Nat.sqrt (8*q+7) →
    ∀ u b d : ℕ → ℕ, u 0 = q → b 0 = 8*q+7 →
    (∀ j < k, 1 < d j ∧ u (j+1) + d j ≤ u j ∧
      b (j+1) + 7*(d j-1) = b j ∧ d j = Nat.gcd (u (j+1) + d j) (b j) ∧
      ∀ z, u (j+1) + d j < z → z ≤ u j → Nat.gcd z (b j) = 1) →
    q + 7 + 7*u k ≤ b k → 3*b k ≤ 16*q → (u k)^2 < b k →
    (∀ z, 0 < z → z ≤ u k → Nat.gcd z (b k) = 1) →
    q + 16*S + 14 ≤ u k + (16*S + 14)*2^k →
    (∃ j < k, S < d j ∧ ∃ t h : ℕ, 0 < t ∧ 8*t < h ∧ h ≤ S ∧ h % 2 = 1 ∧
      u (j+1) + d j = d j*t ∧ b j = d j*h ∧ u j < u (j+1) + d j + h) →
    (b k).Prime

def H2 : Prop :=
  ∀ m q S k : ℕ, 150 < m → m ≤ 300 → 113 ≤ m → a m = 0 → q = 7*m+6 → q.Prime →
    S = Nat.sqrt (8*q+7) →
    ∀ u b d : ℕ → ℕ, u 0 = q → b 0 = 8*q+7 →
    (∀ j < k, 1 < d j ∧ u (j+1) + d j ≤ u j ∧
      b (j+1) + 7*(d j-1) = b j ∧ d j = Nat.gcd (u (j+1) + d j) (b j) ∧
      ∀ z, u (j+1) + d j < z → z ≤ u j → Nat.gcd z (b j) = 1) →
    q + 7 + 7*u k ≤ b k → 3*b k ≤ 16*q → (u k)^2 < b k →
    (∀ z, 0 < z → z ≤ u k → Nat.gcd z (b k) = 1) →
    q + 16*S + 14 ≤ u k + (16*S + 14)*2^k →
    (∃ j < k, S < d j ∧ ∃ t h : ℕ, 0 < t ∧ 8*t < h ∧ h ≤ S ∧ h % 2 = 1 ∧
      u (j+1) + d j = d j*t ∧ b j = d j*h ∧ u j < u (j+1) + d j + h) →
    (b k).Prime

theorem main : H1 → H2 → OMA.R_OeisA261307_conjecture_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 m q S k hhi
  by_cases h : m ≤ 150
  · exact h1 m q S k h
  · exact h2 m q S k (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA261307_conjecture_R2_H2_R1_H2_R1_H1_R1
