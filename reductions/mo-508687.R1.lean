import OMAStatements.S_mo_508687

-- Reduction mo-508687.R1 of Lurie’s construction of $\mathrm{Tor}$-spectral sequence
-- Credit: @adavidzh

namespace OMA.R_mo_508687_R1
open OMA.S_mo_508687
open CategoryTheory Simplicial Opposite
open scoped Join
open Classical in

/-- First half. -/
def H1 : Prop :=
  ∀ (X : SSet.{1}) (p : X ⟶ N FinPt), Nonempty (SSet.{1}) → IsSymmetricMonoidal p →
    IsStable (Underlying p) → HasSmallCoproducts (Underlying p) →
    IsLocallySmall (Underlying p) → TensorPreservesColimits p →
    ∀ (one : (Underlying p) _⦋0⦌), IsUnitObj p one → IsCompactObj one →
    ∀ R : Shifts one, Generates R →
    ∀ P : N AugOp ⟶ Underlying p,
      IsFreeOn (Set.range R.obj) (Nmap WithTerminal.incl ≫ P) →
      IsHypercover (Set.range R.obj) P →
      (∃ _ : Preadditive (Ho (Underlying p)), IsResolution R P ∧ IsDegreewiseFree R P) ∧
      IsColimCone P .star ∧
      ∀ K : N (WithTerminal AugOp) ⟶ Underlying p,
        IsColimCone (Nmap WithTerminal.incl ≫ K) .star →
        Nmap (WithTerminal.map WithTerminal.incl) ≫ K = P →
        IsIso (arr K (WithTerminal.homFrom WithTerminal.star)) ∧
        ∀ (M : (Underlying p) _⦋0⦌) (T : N (WithTerminal AugOp) ⟶ Underlying p),
          IsTensor p (SSet.const M) K T → ∀ q : ℤ,
          Function.Bijective fun a : Pi R q (vtx T (.of .star)) =>
            a ≫ arr T (WithTerminal.homFrom WithTerminal.star)

/-- Second half. -/
def H2 : Prop :=
  ∀ (X : SSet.{1}) (p : X ⟶ N FinPt), ¬ Nonempty (SSet.{1}) → IsSymmetricMonoidal p →
    IsStable (Underlying p) → HasSmallCoproducts (Underlying p) →
    IsLocallySmall (Underlying p) → TensorPreservesColimits p →
    ∀ (one : (Underlying p) _⦋0⦌), IsUnitObj p one → IsCompactObj one →
    ∀ R : Shifts one, Generates R →
    ∀ P : N AugOp ⟶ Underlying p,
      IsFreeOn (Set.range R.obj) (Nmap WithTerminal.incl ≫ P) →
      IsHypercover (Set.range R.obj) P →
      (∃ _ : Preadditive (Ho (Underlying p)), IsResolution R P ∧ IsDegreewiseFree R P) ∧
      IsColimCone P .star ∧
      ∀ K : N (WithTerminal AugOp) ⟶ Underlying p,
        IsColimCone (Nmap WithTerminal.incl ≫ K) .star →
        Nmap (WithTerminal.map WithTerminal.incl) ≫ K = P →
        IsIso (arr K (WithTerminal.homFrom WithTerminal.star)) ∧
        ∀ (M : (Underlying p) _⦋0⦌) (T : N (WithTerminal AugOp) ⟶ Underlying p),
          IsTensor p (SSet.const M) K T → ∀ q : ℤ,
          Function.Bijective fun a : Pi R q (vtx T (.of .star)) =>
            a ≫ arr T (WithTerminal.homFrom WithTerminal.star)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_508687.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro X p
  by_cases hc : Nonempty (SSet.{1})
  · exact @h1 X p hc
  · exact @h2 X p hc

end OMA.R_mo_508687_R1
