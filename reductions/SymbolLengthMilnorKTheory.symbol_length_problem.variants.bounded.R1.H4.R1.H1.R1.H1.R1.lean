import OMAReductions.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_bounded_R1_H4_R1_H1_R1

/-!
Bisect H1 at m = 75.
-/

namespace OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_bounded_R1_H4_R1_H1_R1_H1_R1

open MilnorK
open scoped BigOperators

def H1 : Prop :=
  ∀ m n p : ℕ, m ≤ 75 → 2 ≤ n → n + 1 ≤ m → p.Prime → p ≠ 2 →
    ∃ C : ℕ, ∀ z ∈ grade (MvRatFunc (Fin m) ℂ) p (n + 1),
      ∃ (a : Fin C → (MvRatFunc (Fin m) ℂ)ˣ)
        (b : Fin C → MilnorK (MvRatFunc (Fin m) ℂ) p),
        (∀ i, b i ∈ grade (MvRatFunc (Fin m) ℂ) p n) ∧
          z = ∑ i, of p (a i) * b i

def H2 : Prop :=
  ∀ m n p : ℕ, 75 < m → m ≤ 150 → 2 ≤ n → n + 1 ≤ m → p.Prime → p ≠ 2 →
    ∃ C : ℕ, ∀ z ∈ grade (MvRatFunc (Fin m) ℂ) p (n + 1),
      ∃ (a : Fin C → (MvRatFunc (Fin m) ℂ)ˣ)
        (b : Fin C → MilnorK (MvRatFunc (Fin m) ℂ) p),
        (∀ i, b i ∈ grade (MvRatFunc (Fin m) ℂ) p n) ∧
          z = ∑ i, of p (a i) * b i

theorem main : H1 → H2 → OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_bounded_R1_H4_R1_H1_R1.H1 := by
  intro h1 h2 m n p hhi
  by_cases h : m ≤ 75
  · exact h1 m n p h
  · exact h2 m n p (Nat.lt_of_not_ge h) hhi

end OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_bounded_R1_H4_R1_H1_R1_H1_R1
