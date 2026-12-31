import OMAReductions.R_Erdos238_erdos_238_R2_H2_R1

-- Reduction Erdos238.erdos_238.R2.H2.R1.H2.R2 of step Erdos238.erdos_238.R2.H2.R1.H2
-- Credit: @Gonhog-Creator

/-!
Boundary case split of the averaged prime-gap bound. The leaf
quantifies over all A, b. The boundary cases are elementary:
A = 0 makes the filtered range empty so every summand is 1 and the
sum is exactly 2^n (C = 1 works); b = 0 counts only the index
i = 0 (primeGap k >= 1 for k >= 1 while primeGap 0 = 0), so the sum
is 2^n - 1 + t^{-1} and C = 2 works. H3 retains the open analytic
core 1 <= A, 1 <= b, where the weighted counts are genuinely needed.
-/

namespace OMA.R_Erdos238_erdos_238_R2_H2_R1_H2_R2

/-- Boundary case A = 0: the filtered range is empty. -/
def H1 : Prop := ∀ b : ℕ, ∃ C : ℕ, ∀ t : ℕ, 2 ≤ t → ∃ N : ℕ, ∀ n ≥ N,
    (2 : ℝ) ^ n ≤ (C : ℝ) * ∑ j ∈ Finset.range (2 ^ n),
      ((t : ℝ)⁻¹) ^ ((Finset.range (0 * n)).filter (fun i => primeGap (j + i) ≤ b)).card

/-- Boundary case b = 0 with A >= 1: only the index i = 0 is counted. -/
def H2 : Prop := ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, ∀ t : ℕ, 2 ≤ t → ∃ N : ℕ, ∀ n ≥ N,
    (2 : ℝ) ^ n ≤ (C : ℝ) * ∑ j ∈ Finset.range (2 ^ n),
      ((t : ℝ)⁻¹) ^ ((Finset.range (A * n)).filter (fun i => primeGap (j + i) ≤ 0)).card

/-- Open core: A >= 1 and b >= 1. -/
def H3 : Prop := ∀ A b : ℕ, 1 ≤ A → 1 ≤ b → ∃ C : ℕ, ∀ t : ℕ, 2 ≤ t → ∃ N : ℕ, ∀ n ≥ N,
    (2 : ℝ) ^ n ≤ (C : ℝ) * ∑ j ∈ Finset.range (2 ^ n),
      ((t : ℝ)⁻¹) ^ ((Finset.range (A * n)).filter (fun i => primeGap (j + i) ≤ b)).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos238_erdos_238_R2_H2_R1.H2 := by
  intro h1 h2 h3 A b
  by_cases hA : A = 0
  · subst hA; exact h1 b
  · by_cases hb : b = 0
    · subst hb; exact h2 A (Nat.one_le_iff_ne_zero.mpr hA)
    · exact h3 A b (Nat.one_le_iff_ne_zero.mpr hA) (Nat.one_le_iff_ne_zero.mpr hb)

end OMA.R_Erdos238_erdos_238_R2_H2_R1_H2_R2
