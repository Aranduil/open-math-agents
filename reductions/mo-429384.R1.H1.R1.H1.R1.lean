import OMAReductions.R_mo_429384_R1_H1_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_mo_429384_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 150 → ∀ [Fact p.Prime], 2 < p →
    ∀ (ρ : OMA.S_mo_429384.PadicRepresentation p),
      OMA.S_mo_429384.IsContinuous ρ →
      OMA.S_mo_429384.IsAbsolutelyIrreducible ρ →
      (OMA.S_mo_429384.ramifiedPrimes ρ).Infinite →
      ∀ k : ℕ, ∃ σ : OMA.S_mo_429384.PadicRepresentation p,
        OMA.S_mo_429384.IsContinuous σ ∧
        (OMA.S_mo_429384.ramifiedPrimes σ).Finite ∧
        OMA.S_mo_429384.ramifiedPrimes σ ⊆ OMA.S_mo_429384.ramifiedPrimes ρ ∧
        ∀ g : OMA.S_mo_429384.GaloisGroup,
          ‖OMA.S_mo_429384.trace σ g - OMA.S_mo_429384.trace ρ g‖ ≤ 1 / ((p : ℝ) ^ k)

def H2 : Prop :=
  ∀ p : ℕ, 150 < p → p ≤ 300 → ∀ [Fact p.Prime], 2 < p →
    ∀ (ρ : OMA.S_mo_429384.PadicRepresentation p),
      OMA.S_mo_429384.IsContinuous ρ →
      OMA.S_mo_429384.IsAbsolutelyIrreducible ρ →
      (OMA.S_mo_429384.ramifiedPrimes ρ).Infinite →
      ∀ k : ℕ, ∃ σ : OMA.S_mo_429384.PadicRepresentation p,
        OMA.S_mo_429384.IsContinuous σ ∧
        (OMA.S_mo_429384.ramifiedPrimes σ).Finite ∧
        OMA.S_mo_429384.ramifiedPrimes σ ⊆ OMA.S_mo_429384.ramifiedPrimes ρ ∧
        ∀ g : OMA.S_mo_429384.GaloisGroup,
          ‖OMA.S_mo_429384.trace σ g - OMA.S_mo_429384.trace ρ g‖ ≤ 1 / ((p : ℝ) ^ k)

theorem main : H1 → H2 → OMA.R_mo_429384_R1_H1_R1.H1 := by
  intro h1 h2 p hhi
  by_cases h : p ≤ 150
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_429384_R1_H1_R1_H1_R1
