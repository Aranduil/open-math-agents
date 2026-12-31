import OMAReductions.R_Erdos1160_erdos_1160_R2_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1

/-!
Bisect H1 at a = 75.
-/

namespace OMA.R_Erdos1160_erdos_1160_R2_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ a p m : ℕ, a ≤ 75 → 2 ≤ a → a < 189 → p.Prime → Odd p → 2 ^ a ≤ p ^ 3 → p ^ 2 < 2 ^ a →
    3 ≤ m → 2 ^ (m - 1) < 2 ^ a * p → 2 ^ a * p < 2 ^ m →
    Erdos1160.g (2 ^ a * p) ≤ Erdos1160.g (2 ^ m)

def H2 : Prop :=
  ∀ a p m : ℕ, 75 < a → a ≤ 150 → 2 ≤ a → a < 189 → p.Prime → Odd p → 2 ^ a ≤ p ^ 3 → p ^ 2 < 2 ^ a →
    3 ≤ m → 2 ^ (m - 1) < 2 ^ a * p → 2 ^ a * p < 2 ^ m →
    Erdos1160.g (2 ^ a * p) ≤ Erdos1160.g (2 ^ m)

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_R2_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 a p m hhi
  by_cases h : a ≤ 75
  · exact h1 a p m h
  · exact h2 a p m (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1160_erdos_1160_R2_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
