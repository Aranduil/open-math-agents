import OMAReductions.R_mo_226124_R1_H2_R1_H1_R1

/-!
Refine H2 at k = 300.
-/

namespace OMA.R_mo_226124_R1_H2_R1_H1_R1_H2_R1

open OMA.S_mo_226124

def H1 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → k ≤ 300 → IsLeast {t : ℕ | ∀ m : ℕ, t < m →
    Wins (chomp (chomp Set.univ (2, 2, t)) (0, 0, m))} k →
    ∀ n : ℕ, k < n → ∀ j : Fin 3, 0 < j →
      Wins (chomp (chomp Set.univ (2, 2, k)) (0, j, n))

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 300 → IsLeast {t : ℕ | ∀ m : ℕ, t < m →
    Wins (chomp (chomp Set.univ (2, 2, t)) (0, 0, m))} k →
    ∀ n : ℕ, k < n → ∀ j : Fin 3, 0 < j →
      Wins (chomp (chomp Set.univ (2, 2, k)) (0, j, n))

theorem main : H1 → H2 → OMA.R_mo_226124_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 300
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_mo_226124_R1_H2_R1_H1_R1_H2_R1
