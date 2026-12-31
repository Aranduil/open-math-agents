import OMAReductions.R_mo_25661_R1_H1_R1

/-!
Bisect H1 at m = 150.
-/

namespace OMA.R_mo_25661_R1_H1_R1_H1_R1

open OMA.S_mo_25661

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 150 → 4 ≤ m → ∀ (k : ℝ), 1 < k →
    (∑ a ∈ Finset.range (m - 1), Real.rpow ((a : ℝ) + 1) k) = Real.rpow (m : ℝ) k →
    ∀ r : ℚ, (0 : ℚ) < r → r < 1 → k / (m : ℝ) ≠ (r : ℝ)

def H2 : Prop :=
  ∀ m : ℕ, 150 < m → m ≤ 300 → 4 ≤ m → ∀ (k : ℝ), 1 < k →
    (∑ a ∈ Finset.range (m - 1), Real.rpow ((a : ℝ) + 1) k) = Real.rpow (m : ℝ) k →
    ∀ r : ℚ, (0 : ℚ) < r → r < 1 → k / (m : ℝ) ≠ (r : ℝ)

theorem main : H1 → H2 → OMA.R_mo_25661_R1_H1_R1.H1 := by
  intro h1 h2 m hhi
  by_cases h : m ≤ 150
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_25661_R1_H1_R1_H1_R1
