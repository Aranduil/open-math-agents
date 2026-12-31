import OMAReductions.R_Erdos967_erdos_967_variants_finite_R2_H1_R1_H1_R1

/-!
Bisect H1 at p = 75.
-/

namespace OMA.R_Erdos967_erdos_967_variants_finite_R2_H1_R1_H1_R1_H1_R1

open MvPolynomial

def H1 : Prop :=
  ∀ p q : ℕ, p ≤ 75 → p.Prime → q.Prime → p ≠ q → ∀ t : ℝ, t ≠ 0 →
    ¬ (IsAlgebraic ℚ ((p : ℂ) ^ ((t : ℂ) * Complex.I)) ∧
      IsAlgebraic ℚ ((q : ℂ) ^ ((t : ℂ) * Complex.I)))

def H2 : Prop :=
  ∀ p q : ℕ, 75 < p → p ≤ 150 → p.Prime → q.Prime → p ≠ q → ∀ t : ℝ, t ≠ 0 →
    ¬ (IsAlgebraic ℚ ((p : ℂ) ^ ((t : ℂ) * Complex.I)) ∧
      IsAlgebraic ℚ ((q : ℂ) ^ ((t : ℂ) * Complex.I)))

theorem main : H1 → H2 → OMA.R_Erdos967_erdos_967_variants_finite_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 p q hhi
  by_cases h : p ≤ 75
  · exact h1 p q h
  · exact h2 p q (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos967_erdos_967_variants_finite_R2_H1_R1_H1_R1_H1_R1
