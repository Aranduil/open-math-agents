import OMAReductions.R_oeis_a064114_R2_H2_R1_H2_R1

/-!
Refine H2 at m = 1200.
-/

namespace OMA.R_oeis_a064114_R2_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a064114

def H1 : Prop :=
  ∀ m p a q D e : ℕ, 600 < m → m ≤ 1200 → 0 < m → p.Prime → 0 < a → q = p ^ a → ¬ p ∣ m →
    ¬ 10 ∣ q * m → 0 < D → usigma m + D = 2 * m →
    usigma m = q * D + e → q ≤ e →
    ∃ s ⊆ unitaryDivisors m, ∃ t ⊆ unitaryDivisors m,
      (∑ d ∈ s, d) + q * (∑ d ∈ t, d) = e

def H2 : Prop :=
  ∀ m p a q D e : ℕ, 1200 < m → 0 < m → p.Prime → 0 < a → q = p ^ a → ¬ p ∣ m →
    ¬ 10 ∣ q * m → 0 < D → usigma m + D = 2 * m →
    usigma m = q * D + e → q ≤ e →
    ∃ s ⊆ unitaryDivisors m, ∃ t ⊆ unitaryDivisors m,
      (∑ d ∈ s, d) + q * (∑ d ∈ t, d) = e

theorem main : H1 → H2 → OMA.R_oeis_a064114_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 m p a q D e hlo
  by_cases h : m ≤ 1200
  · exact h1 m p a q D e hlo h
  · exact h2 m p a q D e (Nat.lt_of_not_ge h)

end OMA.R_oeis_a064114_R2_H2_R1_H2_R1_H2_R1
