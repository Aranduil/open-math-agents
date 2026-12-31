import OMAReductions.R_Erdos935_erdos_935_parts_iii_R1_H2_R2_H3_R1_H2_R1

/-!
Bisect H1 band (300, 600] at L = 450.
-/

namespace OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R2_H3_R1_H2_R1_H1_R1

open Filter
open scoped Classical

def H1 : Prop :=
  ∀ L : ℕ, 300 < L → L ≤ 450 → ∃ C : ℕ, ∀ d u v : ℕ, 1 < d → Squarefree d →
    0 < v → u^2 = 1 + d*v^2 →
    (∀ a w : ℕ, 0 < w → a^2 = 1 + d*w^2 → u ≤ a) →
    (IsSquare u ∨ IsSquare (2*u^2-1)) →
    (∀ p : ℕ, p.Prime → p ∣ d → L < p → p ∣ v) → d ≤ C

def H2 : Prop :=
  ∀ L : ℕ, 450 < L → L ≤ 600 → ∃ C : ℕ, ∀ d u v : ℕ, 1 < d → Squarefree d →
    0 < v → u^2 = 1 + d*v^2 →
    (∀ a w : ℕ, 0 < w → a^2 = 1 + d*w^2 → u ≤ a) →
    (IsSquare u ∨ IsSquare (2*u^2-1)) →
    (∀ p : ℕ, p.Prime → p ∣ d → L < p → p ∣ v) → d ≤ C

theorem main : H1 → H2 → OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R2_H3_R1_H2_R1.H1 := by
  intro h1 h2 L hlo hhi
  by_cases h : L ≤ 450
  · exact h1 L hlo h
  · exact h2 L (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R2_H3_R1_H2_R1_H1_R1
