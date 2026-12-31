import OMAReductions.R_Erdos390_erdos_390_R1_H2_R1_H2_R1_H3_R1_H1_R1

/-!
Bisect H1 at d = 75.
-/

namespace OMA.R_Erdos390_erdos_390_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1

open Filter

def H1 : Prop :=
  ∀ d r : ℕ, d ≤ 75 → 1 ≤ d → (∃ᶠ n : ℕ in atTop, (
    ∃ b ∈ ({b | ∃ k : ℕ, ∃ a : ℕ → ℕ, StrictMono a ∧ n < a 0 ∧ a (k - 1) = b ∧
        ∏ i < k, a i = Nat.factorial n}), (d : ℝ) * (((b : ℝ) - 2 * n) * Real.log n) ≤ (r : ℝ) * n)) →
    ∀ᶠ n : ℕ in atTop, (
    ∃ b ∈ ({b | ∃ k : ℕ, ∃ a : ℕ → ℕ, StrictMono a ∧ n < a 0 ∧ a (k - 1) = b ∧
        ∏ i < k, a i = Nat.factorial n}), (d : ℝ) * (((b : ℝ) - 2 * n) * Real.log n) ≤ ((r + 1 : ℕ) : ℝ) * n)

def H2 : Prop :=
  ∀ d r : ℕ, 75 < d → d ≤ 150 → 1 ≤ d → (∃ᶠ n : ℕ in atTop, (
    ∃ b ∈ ({b | ∃ k : ℕ, ∃ a : ℕ → ℕ, StrictMono a ∧ n < a 0 ∧ a (k - 1) = b ∧
        ∏ i < k, a i = Nat.factorial n}), (d : ℝ) * (((b : ℝ) - 2 * n) * Real.log n) ≤ (r : ℝ) * n)) →
    ∀ᶠ n : ℕ in atTop, (
    ∃ b ∈ ({b | ∃ k : ℕ, ∃ a : ℕ → ℕ, StrictMono a ∧ n < a 0 ∧ a (k - 1) = b ∧
        ∏ i < k, a i = Nat.factorial n}), (d : ℝ) * (((b : ℝ) - 2 * n) * Real.log n) ≤ ((r + 1 : ℕ) : ℝ) * n)

theorem main : H1 → H2 → OMA.R_Erdos390_erdos_390_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 d r hhi
  by_cases h : d ≤ 75
  · exact h1 d r h
  · exact h2 d r (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos390_erdos_390_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
