import OMAReductions.R_Erdos1083_erdos_1083_R1_H2_R2_H2_R1

/-!
Bisect H1 band [4, 304] at d = 154.
-/

namespace OMA.R_Erdos1083_erdos_1083_R1_H2_R2_H2_R1_H1_R1

open Filter
open scoped EuclideanGeometry

def H1 : Prop :=
  ∀ d : ℕ, 4 ≤ d → d ≤ 154 → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ s : Finset (ℝ^(d + 1)), s.card = n →
      (¬ ∃ (t : Finset (ℝ^d)) (f : (ℝ^d) → (ℝ^(d + 1))),
        t.card = n / 2 ∧ Isometry f ∧ ∀ x ∈ t, f x ∈ s) →
      (n : ℝ) ^ ((2 : ℝ) / ((d : ℝ) + 1) - ε) ≤ (distinctDistances s : ℝ)

def H2 : Prop :=
  ∀ d : ℕ, 154 < d → d ≤ 304 → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ s : Finset (ℝ^(d + 1)), s.card = n →
      (¬ ∃ (t : Finset (ℝ^d)) (f : (ℝ^d) → (ℝ^(d + 1))),
        t.card = n / 2 ∧ Isometry f ∧ ∀ x ∈ t, f x ∈ s) →
      (n : ℝ) ^ ((2 : ℝ) / ((d : ℝ) + 1) - ε) ≤ (distinctDistances s : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos1083_erdos_1083_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 d hlo hhi
  by_cases h : d ≤ 154
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1083_erdos_1083_R1_H2_R2_H2_R1_H1_R1
