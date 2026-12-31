import OMAReductions.R_Erdos418_erdos_418_variants_odd_noncototient_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 1200.
-/

namespace OMA.R_Erdos418_erdos_418_variants_odd_noncototient_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k p : ℕ, 600 < k → k ≤ 1200 → Odd k → 100 ≤ k → p.Prime → k + 1 = 2 * p →
    (∀ q a : ℕ, q.Prime → k ≠ q ^ a) →
    (∀ q r a b : ℕ, q.Prime → r.Prime → q ≠ r → k ≠ q ^ a * r ^ b * (q + r - 1)) →
    (∀ q r s a b c : ℕ, q.Prime → r.Prime → s.Prime → q ≠ r → q ≠ s → r ≠ s →
      k ≠ q ^ a * r ^ b * s ^ c * (q * r + r * s + s * q + 1 - (q + r + s))) →
    ∃ n : ℕ, n - n.totient = k

def H2 : Prop :=
  ∀ k p : ℕ, 1200 < k → Odd k → 100 ≤ k → p.Prime → k + 1 = 2 * p →
    (∀ q a : ℕ, q.Prime → k ≠ q ^ a) →
    (∀ q r a b : ℕ, q.Prime → r.Prime → q ≠ r → k ≠ q ^ a * r ^ b * (q + r - 1)) →
    (∀ q r s a b c : ℕ, q.Prime → r.Prime → s.Prime → q ≠ r → q ≠ s → r ≠ s →
      k ≠ q ^ a * r ^ b * s ^ c * (q * r + r * s + s * q + 1 - (q + r + s))) →
    ∃ n : ℕ, n - n.totient = k

theorem main : H1 → H2 → OMA.R_Erdos418_erdos_418_variants_odd_noncototient_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k p hlo
  by_cases h : k ≤ 1200
  · exact h1 k p hlo h
  · exact h2 k p (Nat.lt_of_not_ge h)

end OMA.R_Erdos418_erdos_418_variants_odd_noncototient_R1_H1_R1_H2_R1_H2_R1
