import OMAReductions.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R2_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R2_H2_R1_H1_R1

open LamLitt (IsCoeffIntegralAdjointInvNat IsSolutionOfAlgebraicODE omegaIntegral omegaSuperlinear)

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (f : PowerSeries ℚ) (g : MvRatFunc (Fin (n + 1)) ℚ),
    IsSolutionOfAlgebraicODE n f g →
    ∀ ω : Nat.Primes → ℤ, omegaSuperlinear ω →
      omegaIntegral ω (fun j => PowerSeries.coeff j f) →
      ∃ (d : ℕ) (y : Fin d → PowerSeries ℚ) (P : Fin d → MvPolynomial (Fin d) ℚ)
        (i : Fin d) (η : Nat.Primes → ℤ),
        y i = f ∧
        (∀ j : Fin d, PowerSeries.derivative ℚ (y j) = MvPolynomial.aeval y (P j)) ∧
        omegaSuperlinear η ∧
        ∀ j : Fin d, omegaIntegral η (fun k => PowerSeries.coeff k (y j))

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ (f : PowerSeries ℚ) (g : MvRatFunc (Fin (n + 1)) ℚ),
    IsSolutionOfAlgebraicODE n f g →
    ∀ ω : Nat.Primes → ℤ, omegaSuperlinear ω →
      omegaIntegral ω (fun j => PowerSeries.coeff j f) →
      ∃ (d : ℕ) (y : Fin d → PowerSeries ℚ) (P : Fin d → MvPolynomial (Fin d) ℚ)
        (i : Fin d) (η : Nat.Primes → ℤ),
        y i = f ∧
        (∀ j : Fin d, PowerSeries.derivative ℚ (y j) = MvPolynomial.aeval y (P j)) ∧
        omegaSuperlinear η ∧
        ∀ j : Fin d, omegaIntegral η (fun k => PowerSeries.coeff k (y j))

theorem main : H1 → H2 → OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R2_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R2_H2_R1_H1_R1
