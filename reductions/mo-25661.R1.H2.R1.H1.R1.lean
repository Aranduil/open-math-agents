import OMAReductions.R_mo_25661_R1_H2_R1

/-!
Bisect H1 at t = 150.
-/

namespace OMA.R_mo_25661_R1_H2_R1_H1_R1

open OMA.S_mo_25661

def H1 : Prop :=
  ∀ t m : ℕ, t ≤ 150 → 2 ≤ t → 2 * t < m → ∀ (k : ℝ), 1 < k →
    (∑ a ∈ Finset.range (m - 1), Real.rpow ((a : ℝ) + 1) k) = (t : ℝ) * Real.rpow (m : ℝ) k →
    ∀ r : ℚ, (0 : ℚ) < r → (r : ℝ) < 1 / (t : ℝ) → k / (m : ℝ) ≠ (r : ℝ)

def H2 : Prop :=
  ∀ t m : ℕ, 150 < t → t ≤ 300 → 2 ≤ t → 2 * t < m → ∀ (k : ℝ), 1 < k →
    (∑ a ∈ Finset.range (m - 1), Real.rpow ((a : ℝ) + 1) k) = (t : ℝ) * Real.rpow (m : ℝ) k →
    ∀ r : ℚ, (0 : ℚ) < r → (r : ℝ) < 1 / (t : ℝ) → k / (m : ℝ) ≠ (r : ℝ)

theorem main : H1 → H2 → OMA.R_mo_25661_R1_H2_R1.H1 := by
  intro h1 h2 t m hhi
  by_cases h : t ≤ 150
  · exact h1 t m h
  · exact h2 t m (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_25661_R1_H2_R1_H1_R1
