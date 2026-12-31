import OMAStatements.S_mo_402945

-- Reduction mo-402945.R1 of Is the order of 2-torsion of Shafarevich-Tate group of $E/\mathbb{Q}$ always a square?
-- Credit: @adavidzh

namespace OMA.R_mo_402945_R1
open OMA.S_mo_402945
open WeierstrassCurve.Affine
open scoped Classical

/-- First half. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], Nonempty (WeierstrassCurve ℚ) → ∃ (t : ℕ)
    (b : Fin (2 * t) → Galois → GeometricPoints E ℚ),
    (∀ j, inShaTwo E (b j)) ∧ ∀ c, inShaTwo E c →
      ∃! S : Finset (Fin (2 * t)), isCoboundary E (fun g ↦ c g - ∑ j ∈ S, b j g)

/-- Second half. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬ Nonempty (WeierstrassCurve ℚ) → ∃ (t : ℕ)
    (b : Fin (2 * t) → Galois → GeometricPoints E ℚ),
    (∀ j, inShaTwo E (b j)) ∧ ∀ c, inShaTwo E c →
      ∃! S : Finset (Fin (2 * t)), isCoboundary E (fun g ↦ c g - ∑ j ∈ S, b j g)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_402945.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro E _inst1
  by_cases hc : Nonempty (WeierstrassCurve ℚ)
  · exact @h1 E _inst1 hc
  · exact @h2 E _inst1 hc

end OMA.R_mo_402945_R1
