import OMAReductions.R_oeis_a248007_R1_H3_R1_H2_R1

/-!
Refine H2 at d = 1200.
-/

namespace OMA.R_oeis_a248007_R1_H3_R1_H2_R1_H2_R1

open UniqueFactorizationMonoid

def H1 : Prop :=
  ∀ d p : ℕ, 600 < d → d ≤ 1200 → 290 < d → Squarefree d → p.Prime → p ∣ d →
    (∃ k : ℕ, 0 < k ∧ k < p ∧ k ∣ p * (p - 1) ∧ ∀ c : ℕ, c ∣ p * (p - 1) → k < c → 2 * k < c) →
    (∀ m : ℕ, 0 < m → m ≤ d → ¬ m + d ∣ m.totient * d.totient) →
    ∃ e m : ℕ, 0 < m ∧ m ≤ d * p ^ e ∧ m + d * p ^ e ∣ m.totient * (d * p ^ e).totient

def H2 : Prop :=
  ∀ d p : ℕ, 1200 < d → 290 < d → Squarefree d → p.Prime → p ∣ d →
    (∃ k : ℕ, 0 < k ∧ k < p ∧ k ∣ p * (p - 1) ∧ ∀ c : ℕ, c ∣ p * (p - 1) → k < c → 2 * k < c) →
    (∀ m : ℕ, 0 < m → m ≤ d → ¬ m + d ∣ m.totient * d.totient) →
    ∃ e m : ℕ, 0 < m ∧ m ≤ d * p ^ e ∧ m + d * p ^ e ∣ m.totient * (d * p ^ e).totient

theorem main : H1 → H2 → OMA.R_oeis_a248007_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 d p hlo
  by_cases h : d ≤ 1200
  · exact h1 d p hlo h
  · exact h2 d p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a248007_R1_H3_R1_H2_R1_H2_R1
