import OMAReductions.R_oeis_a326410_R1_H1_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_oeis_a326410_R1_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a326410

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 75 → ∃ v : Fin 8 → ℕ,
    Function.Injective v ∧
    (∀ i, 1 ≤ v i) ∧
    (∀ i, v i < 4 * n + 10) ∧
    ∀ m : ℕ, adj m n ↔ ∃ i, v i = m

def H2 : Prop :=
  ∀ n : ℕ, 75 < n → n ≤ 150 → ∃ v : Fin 8 → ℕ,
    Function.Injective v ∧
    (∀ i, 1 ≤ v i) ∧
    (∀ i, v i < 4 * n + 10) ∧
    ∀ m : ℕ, adj m n ↔ ∃ i, v i = m

theorem main : H1 → H2 → OMA.R_oeis_a326410_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 75
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a326410_R1_H1_R1_H1_R1_H1_R1
