import OMAReductions.R_mo_226124_R1_H3_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_mo_226124_R1_H3_R1_H1_R1_H1_R1

open OMA.S_mo_226124

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 75 → IsLeast {t : ℕ | ∀ m : ℕ, t < m →
    Wins (chomp (chomp Set.univ (2, 2, t)) (0, 0, m))} k →
    ∀ n : ℕ, k < n → ∀ j : Fin 3, 1 ≤ j →
      Wins (chomp (chomp Set.univ (2, 2, k)) (1, j, n))

def H2 : Prop :=
  ∀ k : ℕ, 75 < k → k ≤ 150 → IsLeast {t : ℕ | ∀ m : ℕ, t < m →
    Wins (chomp (chomp Set.univ (2, 2, t)) (0, 0, m))} k →
    ∀ n : ℕ, k < n → ∀ j : Fin 3, 1 ≤ j →
      Wins (chomp (chomp Set.univ (2, 2, k)) (1, j, n))

theorem main : H1 → H2 → OMA.R_mo_226124_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 75
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_226124_R1_H3_R1_H1_R1_H1_R1
