import OMAReductions.R_Erdos373_erdos_373_variants_suranyi_R1_H1_R1_H2_R1

/-!
Refine H2 at a = 1200.
-/

namespace OMA.R_Erdos373_erdos_373_variants_suranyi_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ a b : ℕ, 600 < a → a ≤ 1200 → 32 < b → b ≤ a → (2 * a + 3) ^ 2 ≠ 4 * b.factorial + 1

def H2 : Prop :=
  ∀ a b : ℕ, 1200 < a → 32 < b → b ≤ a → (2 * a + 3) ^ 2 ≠ 4 * b.factorial + 1

theorem main : H1 → H2 → OMA.R_Erdos373_erdos_373_variants_suranyi_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 a b hlo
  by_cases h : a ≤ 1200
  · exact h1 a b hlo h
  · exact h2 a b (Nat.lt_of_not_ge h)

end OMA.R_Erdos373_erdos_373_variants_suranyi_R1_H1_R1_H2_R1_H2_R1
