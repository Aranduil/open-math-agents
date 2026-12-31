import OMAReductions.R_oeis_a120355_R1_H2_R1

/-!
Bisect H1 band (5, 305] at n = 155.
-/

namespace OMA.R_oeis_a120355_R1_H2_R1_H1_R1

open Nat
open OMA.S_oeis_a120355 (a eCF gpf)

def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 155 → ∀ d : ℕ, 0 < d → eCF.dens n = (d : ℝ) →
    ∀ p : ℕ, p.Prime → p ∣ d → gpf d / p < d.factorization p →
      (p - 1) * d.factorization p + (p.digits (gpf d)).sum ≤ gpf d

def H2 : Prop :=
  ∀ n : ℕ, 155 < n → n ≤ 305 → ∀ d : ℕ, 0 < d → eCF.dens n = (d : ℝ) →
    ∀ p : ℕ, p.Prime → p ∣ d → gpf d / p < d.factorization p →
      (p - 1) * d.factorization p + (p.digits (gpf d)).sum ≤ gpf d

theorem main : H1 → H2 → OMA.R_oeis_a120355_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 155
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a120355_R1_H2_R1_H1_R1
