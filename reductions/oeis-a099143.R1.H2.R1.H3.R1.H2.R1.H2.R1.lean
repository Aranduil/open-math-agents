import OMAReductions.R_oeis_a099143_R1_H2_R1_H3_R1_H2_R1

/-!
Refine H2 at k = 602.
-/

namespace OMA.R_oeis_a099143_R1_H2_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a099143 (kempner)

def H1 : Prop :=
  ∀ k : ℕ, 301 < k → k ≤ 602 → Odd k → ¬ k.Prime → ¬ (k + 6).Prime →
    ¬ Squarefree k → ¬ Squarefree (k + 6) → 3 ∣ k →
    kempner k = kempner (k + 6) →
    ¬ (kempner k).Prime →
    (∀ p e : ℕ, p.Prime → 2 ≤ e → kempner k ≠ p ^ e) →
    False

def H2 : Prop :=
  ∀ k : ℕ, 602 < k → Odd k → ¬ k.Prime → ¬ (k + 6).Prime →
    ¬ Squarefree k → ¬ Squarefree (k + 6) → 3 ∣ k →
    kempner k = kempner (k + 6) →
    ¬ (kempner k).Prime →
    (∀ p e : ℕ, p.Prime → 2 ≤ e → kempner k ≠ p ^ e) →
    False

theorem main : H1 → H2 → OMA.R_oeis_a099143_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 602
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a099143_R1_H2_R1_H3_R1_H2_R1_H2_R1
