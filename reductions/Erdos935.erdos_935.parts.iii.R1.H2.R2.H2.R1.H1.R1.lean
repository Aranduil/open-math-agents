import OMAReductions.R_Erdos935_erdos_935_parts_iii_R1_H2_R2_H2_R1

/-!
Bisect H1 at b = 150.
-/

namespace OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R2_H2_R1_H1_R1

open Filter
open scoped Classical

def H1 : Prop :=
  ∀ b d t z y : ℕ, b ≤ 150 → 1 < b → Squarefree b → 1 < d → Squarefree d →
    0 < z → 0 < y → t = b*z^2 → t^2 = 1 + d*y^2 →
    ∀ a w : ℕ, 0 < w → a^2 = 1 + d*w^2 → b ∣ a → t ≤ a

def H2 : Prop :=
  ∀ b d t z y : ℕ, 150 < b → b ≤ 300 → 1 < b → Squarefree b → 1 < d → Squarefree d →
    0 < z → 0 < y → t = b*z^2 → t^2 = 1 + d*y^2 →
    ∀ a w : ℕ, 0 < w → a^2 = 1 + d*w^2 → b ∣ a → t ≤ a

theorem main : H1 → H2 → OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 b d t z y hhi
  by_cases h : b ≤ 150
  · exact h1 b d t z y h
  · exact h2 b d t z y (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R2_H2_R1_H1_R1
