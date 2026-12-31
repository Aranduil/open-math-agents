import OMAReductions.R_Erdos400_erdos_400_parts_ii_R1_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 band (0, 300] at k = 150.
-/

namespace OMA.R_Erdos400_erdos_400_parts_ii_R1_H2_R1_H1_R1_H2_R1_H1_R1

open Finset Filter
open Nat
open scoped Topology Classical

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 150 → ∀ δ : ℝ, 0 < δ → ∃ L : ℕ,
    ∀ᶠ x : ℕ in atTop, ∃ E : Finset ℕ, (#E : ℝ) ≤ δ*x ∧
      ∀ n ∈ Icc 2 x, n ∉ E → ∀ a : Fin (k+1) → ℕ, (∀ i, a i ≤ n) →
      (∀ p ≤ L, Nat.Prime p →
        (∏ i, (a i)!).factorization p ≤ (n !).factorization p) →
      ∃ b : Fin (k+1) → ℕ, (∏ i, (b i)!) ∣ n ! ∧
        (((∑ i, a i) - (∑ i, b i) : ℕ) : ℝ) ≤ δ * Real.log n

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → ∀ δ : ℝ, 0 < δ → ∃ L : ℕ,
    ∀ᶠ x : ℕ in atTop, ∃ E : Finset ℕ, (#E : ℝ) ≤ δ*x ∧
      ∀ n ∈ Icc 2 x, n ∉ E → ∀ a : Fin (k+1) → ℕ, (∀ i, a i ≤ n) →
      (∀ p ≤ L, Nat.Prime p →
        (∏ i, (a i)!).factorization p ≤ (n !).factorization p) →
      ∃ b : Fin (k+1) → ℕ, (∏ i, (b i)!) ∣ n ! ∧
        (((∑ i, a i) - (∑ i, b i) : ℕ) : ℝ) ≤ δ * Real.log n

theorem main : H1 → H2 → OMA.R_Erdos400_erdos_400_parts_ii_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 150
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos400_erdos_400_parts_ii_R1_H2_R1_H1_R1_H2_R1_H1_R1
