import OMAReductions.R_oeis_a369833_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1220.
-/

namespace OMA.R_oeis_a369833_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a369833
open PowerSeries

def H1 : Prop :=
  ∀ n : ℕ, 610 < n → n ≤ 1220 → ∀ σ τ : Equiv.Perm (Fin n),
    σ ≠ τ → (∀ h : 0 < n, σ ⟨0, h⟩ = τ ⟨0, h⟩) →
    (OMA.S_oeis_a369833.toeplitz σ).permanent ≠ (OMA.S_oeis_a369833.toeplitz τ).permanent

def H2 : Prop :=
  ∀ n : ℕ, 1220 < n → ∀ σ τ : Equiv.Perm (Fin n),
    σ ≠ τ → (∀ h : 0 < n, σ ⟨0, h⟩ = τ ⟨0, h⟩) →
    (OMA.S_oeis_a369833.toeplitz σ).permanent ≠ (OMA.S_oeis_a369833.toeplitz τ).permanent

theorem main : H1 → H2 → OMA.R_oeis_a369833_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1220
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a369833_R1_H2_R1_H2_R1_H2_R1
