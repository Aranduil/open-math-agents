import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H2_R1_H2_R3_H2_R1

/-!
Bisect H1 at q = 150.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H2_R1_H2_R3_H2_R1_H1_R1

open Filter Topology Set Metric Complex

def H1 : Prop :=
  ∀ q : ℕ, q ≤ 150 → ∀ [NeZero q] (χ : DirichletCharacter ℂ q), (q = 1 ∨ χ.IsPrimitive) →
    ∀ b : ℝ, 1/2 < b → b < 1 → ∀ N : ℕ, ∃ R : ℕ, N ≤ R ∧
      ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
        ‖(∑' n : ℕ, (ArithmeticFunction.moebius (n+1) : ℂ) * χ ((n+1 : ℕ) : ZMod q) *
          (Real.log (n+1 : ℝ) : ℂ) ^ (4*k) / (n+1 : ℂ) ^ R) /
            ((4*k).factorial : ℂ)‖ * ((R : ℝ) - b) ^ (4*k) ≤ C

def H2 : Prop :=
  ∀ q : ℕ, 150 < q → q ≤ 300 → ∀ [NeZero q] (χ : DirichletCharacter ℂ q), (q = 1 ∨ χ.IsPrimitive) →
    ∀ b : ℝ, 1/2 < b → b < 1 → ∀ N : ℕ, ∃ R : ℕ, N ≤ R ∧
      ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
        ‖(∑' n : ℕ, (ArithmeticFunction.moebius (n+1) : ℂ) * χ ((n+1 : ℕ) : ZMod q) *
          (Real.log (n+1 : ℝ) : ℂ) ^ (4*k) / (n+1 : ℂ) ^ R) /
            ((4*k).factorial : ℂ)‖ * ((R : ℝ) - b) ^ (4*k) ≤ C

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H2_R1_H2_R3_H2_R1.H1 := by
  intro h1 h2 q hhi
  by_cases h : q ≤ 150
  · exact h1 q h
  · exact h2 q (Nat.lt_of_not_ge h) hhi

end OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H2_R1_H2_R3_H2_R1_H1_R1
