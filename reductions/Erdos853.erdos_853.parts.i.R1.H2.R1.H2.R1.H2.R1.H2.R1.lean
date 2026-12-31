import OMAReductions.R_Erdos853_erdos_853_parts_i_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 1416.
-/

namespace OMA.R_Erdos853_erdos_853_parts_i_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 708 < k → k ≤ 1416 → ∃ p : ℕ, p.Prime ∧ (p + 2 * k).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * k → ¬ m.Prime

def H2 : Prop :=
  ∀ k : ℕ, 1416 < k → ∃ p : ℕ, p.Prime ∧ (p + 2 * k).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * k → ¬ m.Prime

theorem main : H1 → H2 → OMA.R_Erdos853_erdos_853_parts_i_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1416
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos853_erdos_853_parts_i_R1_H2_R1_H2_R1_H2_R1_H2_R1
