import OMAReductions.R_mo_327108_R1_H1_R1_H2_R1_H1_R1

/-!
Refine H2 at M = 300.
-/

namespace OMA.R_mo_327108_R1_H1_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ M : ℕ, 150 < M → M ≤ 300 → M ≤ 300 → IsPrimePow M → ¬ M.Prime →
    ∀ r : ℕ, r < M → ∃ n : ℕ, Fintype.card (Nat.Partition n) % M = r

def H2 : Prop :=
  ∀ M : ℕ, 300 < M → M ≤ 300 → IsPrimePow M → ¬ M.Prime →
    ∀ r : ℕ, r < M → ∃ n : ℕ, Fintype.card (Nat.Partition n) % M = r

theorem main : H1 → H2 → OMA.R_mo_327108_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 M hlo
  by_cases h : M ≤ 300
  · exact h1 M hlo h
  · exact h2 M (Nat.lt_of_not_ge h)

end OMA.R_mo_327108_R1_H1_R1_H2_R1_H1_R1_H2_R1
