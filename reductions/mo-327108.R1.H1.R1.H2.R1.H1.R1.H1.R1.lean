import OMAReductions.R_mo_327108_R1_H1_R1_H2_R1_H1_R1

/-!
Bisect H1 at M = 75.
-/

namespace OMA.R_mo_327108_R1_H1_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ M : ℕ, M ≤ 75 → IsPrimePow M → ¬ M.Prime →
    ∀ r : ℕ, r < M → ∃ n : ℕ, Fintype.card (Nat.Partition n) % M = r

def H2 : Prop :=
  ∀ M : ℕ, 75 < M → M ≤ 150 → IsPrimePow M → ¬ M.Prime →
    ∀ r : ℕ, r < M → ∃ n : ℕ, Fintype.card (Nat.Partition n) % M = r

theorem main : H1 → H2 → OMA.R_mo_327108_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 M hhi
  by_cases h : M ≤ 75
  · exact h1 M h
  · exact h2 M (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_327108_R1_H1_R1_H2_R1_H1_R1_H1_R1
