import OMAReductions.R_wp_hadwiger_conjecture_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (304, 608] at n = 456.
-/

namespace OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1

open OMA.S_wp_hadwiger_conjecture

def H1 : Prop :=
  ∀ n : ℕ, 304 < n → n ≤ 456 → ∀ K : Set (Fin n → ℝ), IsCompact K → Convex ℝ K →
    (interior K).Nonempty →
    ¬ IsParallelepiped K →
    ¬ ((∃ p : Fin (n + 1) → (Fin n → ℝ), K = convexHull ℝ (Set.range p)) ∨
      (∃ f : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ),
        K = f '' {x : Fin n → ℝ | ∑ i : Fin n, (x i) ^ 2 ≤ 1})) →
    (∀ P : Finset (Fin n → ℝ), K ≠ convexHull ℝ (P : Set (Fin n → ℝ))) →
    CoveredBy K (2 ^ n - 1)

def H2 : Prop :=
  ∀ n : ℕ, 456 < n → n ≤ 608 → ∀ K : Set (Fin n → ℝ), IsCompact K → Convex ℝ K →
    (interior K).Nonempty →
    ¬ IsParallelepiped K →
    ¬ ((∃ p : Fin (n + 1) → (Fin n → ℝ), K = convexHull ℝ (Set.range p)) ∨
      (∃ f : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ),
        K = f '' {x : Fin n → ℝ | ∑ i : Fin n, (x i) ^ 2 ≤ 1})) →
    (∀ P : Finset (Fin n → ℝ), K ≠ convexHull ℝ (P : Set (Fin n → ℝ))) →
    CoveredBy K (2 ^ n - 1)

theorem main : H1 → H2 → OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 456
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
