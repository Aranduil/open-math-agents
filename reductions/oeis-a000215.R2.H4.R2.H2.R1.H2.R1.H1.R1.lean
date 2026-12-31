import OMAReductions.R_oeis_a000215_R2_H4_R2_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at s = 450.
-/

namespace OMA.R_oeis_a000215_R2_H4_R2_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ s p : ℕ, 300 < s → s ≤ 450 → 33 ≤ s → p.Prime → p ≠ 2 → s < p →
    (∀ q : ℕ, q.Prime → q ∣ 4*s*p → q ≤ p) →
    4*s*p - 1 ∣ 2^(4*s) - 1 →
    ¬ (4*s*p + 1) * ((4*s*p)^2 + 1) ∣ 2^(4*s*p) - 1

def H2 : Prop :=
  ∀ s p : ℕ, 450 < s → s ≤ 600 → 33 ≤ s → p.Prime → p ≠ 2 → s < p →
    (∀ q : ℕ, q.Prime → q ∣ 4*s*p → q ≤ p) →
    4*s*p - 1 ∣ 2^(4*s) - 1 →
    ¬ (4*s*p + 1) * ((4*s*p)^2 + 1) ∣ 2^(4*s*p) - 1

theorem main : H1 → H2 → OMA.R_oeis_a000215_R2_H4_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 s p hlo hhi
  by_cases h : s ≤ 450
  · exact h1 s p hlo h
  · exact h2 s p (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a000215_R2_H4_R2_H2_R1_H2_R1_H1_R1
