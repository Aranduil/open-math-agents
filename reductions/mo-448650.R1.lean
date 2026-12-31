import OMAStatements.S_mo_448650

/-!
# Reduction mo-448650.R1: Two-sided dominance split for invariant weights

Splits uniqueness of a right-invariant normal semifinite faithful weight `θ` extending `ψ`
into two independent halves:
- `H1`: Finite-column Bessel comparison giving `θ ≤ ψ̃` on `M_+` and `θ = ψ̃` on `M_{ψ̃}^+`.
- `H2`: Converse dominance `ψ̃ ≤ θ` on `M_θ^+` (domain inclusion `M_θ^+ ⊆ M_{ψ̃}^+`).
-/

namespace OMA.R_mo_448650_R1

open OMA.S_mo_448650

def H1 : Prop :=
  ∀ (Q : AlgebraicQuantumGroup) (gns : GNSData Q) (multU : MultUnitaryData Q gns)
    (θ : RightInvNSFWeight Q gns multU) (x : gns.H →L[ℂ] gns.H),
    inVNA gns x → IsPositiveOp x →
      θ.val x ≤ plancherelWeight gns x ∧
        (plancherelWeight gns x ≠ ⊤ → θ.val x = plancherelWeight gns x)

def H2 : Prop :=
  ∀ (Q : AlgebraicQuantumGroup) (gns : GNSData Q) (multU : MultUnitaryData Q gns)
    (θ : RightInvNSFWeight Q gns multU) (x : gns.H →L[ℂ] gns.H),
    inVNA gns x → IsPositiveOp x →
      θ.val x ≠ ⊤ → plancherelWeight gns x ≤ θ.val x

theorem main : H1 → H2 → type_of% @OMA.S_mo_448650.main := by
  intro h1 h2 Q gns multU θ x hxM hxP
  obtain ⟨hle, heq⟩ := h1 Q gns multU θ x hxM hxP
  by_cases htop : plancherelWeight gns x = ⊤
  · by_cases hθ : θ.val x = ⊤
    · exact hθ.trans htop.symm
    · have hge := h2 Q gns multU θ x hxM hxP hθ
      exact le_antisymm hle hge
  · exact heq htop

end OMA.R_mo_448650_R1
