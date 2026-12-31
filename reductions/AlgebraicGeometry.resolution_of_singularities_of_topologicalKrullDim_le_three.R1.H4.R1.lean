import OMAReductions.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R1

/-
Split resolution of singularities for integral separated finite-type threefolds (dim X = 3)
over a perfect field k by the characteristic of k:
- H1: characteristic zero (Hironaka 1964);
- H2: prime characteristic p (Cossart-Piltant 2008/2009/2019).
-/

namespace OMA.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R1_H4_R1

open AlgebraicGeometry

/-- Threefold resolution in characteristic zero over any perfect field. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] [CharZero k] {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX] [QuasiCompact sX]
    [IsSeparated sX], topologicalKrullDim X = 3 → Scheme.HasResolution sX

/-- Threefold resolution in prime characteristic p over any perfect field. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX] [QuasiCompact sX]
    [IsSeparated sX], topologicalKrullDim X = 3 → Scheme.HasResolution sX

theorem main : H1 → H2 →
    OMA.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R1.H4 := by
  intro h1 h2 k _ _ X sX _ _ _ _ hX
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hprime | hzero
  · have : Fact p.Prime := ⟨hprime⟩
    exact h2 k p sX hX
  · subst hzero
    have : CharZero k := by
      refine ⟨fun a b hab => ?_⟩
      wlog hle : a ≤ b generalizing a b
      · exact (this b a hab.symm (le_of_not_ge hle)).symm
      have hd : ((b - a : ℕ) : k) = 0 := by
        rw [Nat.cast_sub hle, hab, sub_self]
      have h0 : 0 ∣ b - a := (CharP.cast_eq_zero_iff k 0 (b - a)).mp hd
      exact (Nat.sub_eq_zero_iff_le.mp (zero_dvd_iff.mp h0)).antisymm' hle
    exact h1 k sX hX

end OMA.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R1_H4_R1
