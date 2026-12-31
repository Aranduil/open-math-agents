import OMAReductions.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_isLeast_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at p = 450.
-/

namespace OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_isLeast_R1_H2_R1_H2_R1_H2_R1_H1_R1

open MilnorK

def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 450 → p.Prime → 7 ≤ p →
    ∀ a b c d : (MvRatFunc (Fin 2) ℂ)ˣ,
      (∀ i j : ℕ, (¬ p ∣ i ∨ ¬ p ∣ j) → ∀ u, a ^ i * b ^ j ≠ u ^ p) →
      (∀ i j : ℕ, (¬ p ∣ i ∨ ¬ p ∣ j) → ∀ u, c ^ i * d ^ j ≠ u ^ p) →
      (∀ i j k l : ℕ, (¬ p ∣ i ∨ ¬ p ∣ j) → (¬ p ∣ k ∨ ¬ p ∣ l) →
        ∀ u, c ^ k * d ^ l ≠ a ^ i * b ^ j * u ^ p) →
      ∃ e f : (MvRatFunc (Fin 2) ℂ)ˣ, symbol p ![a, b] + symbol p ![c, d] = symbol p ![e, f]

def H2 : Prop :=
  ∀ p : ℕ, 450 < p → p ≤ 600 → p.Prime → 7 ≤ p →
    ∀ a b c d : (MvRatFunc (Fin 2) ℂ)ˣ,
      (∀ i j : ℕ, (¬ p ∣ i ∨ ¬ p ∣ j) → ∀ u, a ^ i * b ^ j ≠ u ^ p) →
      (∀ i j : ℕ, (¬ p ∣ i ∨ ¬ p ∣ j) → ∀ u, c ^ i * d ^ j ≠ u ^ p) →
      (∀ i j k l : ℕ, (¬ p ∣ i ∨ ¬ p ∣ j) → (¬ p ∣ k ∨ ¬ p ∣ l) →
        ∀ u, c ^ k * d ^ l ≠ a ^ i * b ^ j * u ^ p) →
      ∃ e f : (MvRatFunc (Fin 2) ℂ)ˣ, symbol p ![a, b] + symbol p ![c, d] = symbol p ![e, f]

theorem main : H1 → H2 → OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_isLeast_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p hlo hhi
  by_cases h : p ≤ 450
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_isLeast_R1_H2_R1_H2_R1_H2_R1_H1_R1
