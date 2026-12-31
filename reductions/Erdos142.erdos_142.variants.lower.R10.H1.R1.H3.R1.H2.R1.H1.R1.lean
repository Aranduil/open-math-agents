import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R1_H3_R1_H2_R1

/-!
Bisect H1 band [2, 302] at m = 152.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R1_H3_R1_H2_R1_H1_R1

open Filter

def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → m ≤ 152 → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop,
    (Erdos142.r (2 * m) N : ℝ) ≤
      (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)

def H2 : Prop :=
  ∀ m : ℕ, 152 < m → m ≤ 302 → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop,
    (Erdos142.r (2 * m) N : ℝ) ≤
      (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 152
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R1_H3_R1_H2_R1_H1_R1
