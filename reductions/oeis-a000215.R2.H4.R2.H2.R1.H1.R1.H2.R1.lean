import OMAReductions.R_oeis_a000215_R2_H4_R2_H2_R1_H1_R1

/-!
Refine H2 at s = 300.
-/

namespace OMA.R_oeis_a000215_R2_H4_R2_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ s p : ℕ, 150 < s → s ≤ 300 → s ≤ 300 → 33 ≤ s → p.Prime → p ≠ 2 → s < p →
    (∀ q : ℕ, q.Prime → q ∣ 4*s*p → q ≤ p) →
    4*s*p - 1 ∣ 2^(4*s) - 1 →
    ¬ (4*s*p + 1) * ((4*s*p)^2 + 1) ∣ 2^(4*s*p) - 1

def H2 : Prop :=
  ∀ s p : ℕ, 300 < s → s ≤ 300 → 33 ≤ s → p.Prime → p ≠ 2 → s < p →
    (∀ q : ℕ, q.Prime → q ∣ 4*s*p → q ≤ p) →
    4*s*p - 1 ∣ 2^(4*s) - 1 →
    ¬ (4*s*p + 1) * ((4*s*p)^2 + 1) ∣ 2^(4*s*p) - 1

theorem main : H1 → H2 → OMA.R_oeis_a000215_R2_H4_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 s p hlo
  by_cases h : s ≤ 300
  · exact h1 s p hlo h
  · exact h2 s p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a000215_R2_H4_R2_H2_R1_H1_R1_H2_R1
