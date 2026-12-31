import OMAReductions.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_uniform_R2_H2_R1

/-!
Bisect H1 at m = 150.
-/

namespace OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_uniform_R2_H2_R1_H1_R1

open MilnorK

def H1 : Prop :=
  ∀ m n : ℕ, m ≤ 150 → 2 ≤ m → 2 ≤ n → ∃ k : ℕ, ∀ p : ℕ, p.Prime →
    k ∈ symbolLengthBounds (MvRatFunc (Fin m) ℂ) p n

def H2 : Prop :=
  ∀ m n : ℕ, 150 < m → m ≤ 300 → 2 ≤ m → 2 ≤ n → ∃ k : ℕ, ∀ p : ℕ, p.Prime →
    k ∈ symbolLengthBounds (MvRatFunc (Fin m) ℂ) p n

theorem main : H1 → H2 → OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_uniform_R2_H2_R1.H1 := by
  intro h1 h2 m n hhi
  by_cases h : m ≤ 150
  · exact h1 m n h
  · exact h2 m n (Nat.lt_of_not_ge h) hhi

end OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_uniform_R2_H2_R1_H1_R1
