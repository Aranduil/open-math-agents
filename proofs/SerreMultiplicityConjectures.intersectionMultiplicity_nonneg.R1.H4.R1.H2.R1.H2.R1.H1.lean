import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R1_H2_R1_H2_R1
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-
Proof of `SerreMultiplicityConjectures.intersectionMultiplicity_nonneg.R1.H4.R1.H2.R1.H2.R1.H1`.
If `S` is a finite commutative local ring and `P`, `Q` are prime ideals of `S`, then
`S ⧸ P` and `S ⧸ Q` are finite integral domains, hence fields, so both `P` and `Q` are
maximal ideals of `S`. By uniqueness of the maximal ideal in a local ring,
`P = IsLocalRing.maximalIdeal S = Q`, contradicting `¬ P ≤ Q`.
Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.SerreFiniteNonnegH1

open IsLocalRing

private lemma isField_of_finite_domain (R : Type) [CommRing R] [IsDomain R] [Finite R] :
    IsField R where
  exists_pair_ne := exists_pair_ne R
  mul_comm := mul_comm
  mul_inv_cancel {a} ha := by
    have hinj : Function.Injective (fun x : R => a * x) := mul_right_injective₀ ha
    obtain ⟨b, hb⟩ := Finite.injective_iff_surjective.mp hinj 1
    exact ⟨b, hb⟩

private lemma isMaximal_of_finite_prime {S : Type} [CommRing S] [Finite S]
    (P : Ideal S) [P.IsPrime] : P.IsMaximal := by
  have : Finite (S ⧸ P) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have : IsDomain (S ⧸ P) := Ideal.Quotient.isDomain P
  exact Ideal.Quotient.maximal_ideal_iff_isField_quotient P |>.mpr
    (isField_of_finite_domain (S ⧸ P))

end OMA.SerreFiniteNonnegH1

theorem OMA.solution :
    OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro S _ _ _ P Q _ _ hfin _ _ hnotle _ _ _ _ _
  have : Finite S := hfin
  have hPm : P.IsMaximal := OMA.SerreFiniteNonnegH1.isMaximal_of_finite_prime P
  have hQm : Q.IsMaximal := OMA.SerreFiniteNonnegH1.isMaximal_of_finite_prime Q
  have hPeq : P = IsLocalRing.maximalIdeal S := IsLocalRing.eq_maximalIdeal hPm
  have hQeq : Q = IsLocalRing.maximalIdeal S := IsLocalRing.eq_maximalIdeal hQm
  exact False.elim (hnotle (by rw [hPeq, hQeq]))
