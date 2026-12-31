import OMAReductions.R_EisenbudGreenHarris_eisenbud_green_harris_R1

/-! Adjacent-degree realization and gluing for lex-plus-powers ideals. Credit: @para1lel. -/

open MvPolynomial

namespace OMA.R_EisenbudGreenHarris_eisenbud_green_harris_R1_H3_R1

def H1 : Prop :=
  ∀ (n p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    letI : GradedAlgebra (homogeneousSubmodule (Fin n) K) := MvPolynomial.gradedAlgebra
    ∀ {c : ℕ} (hc : c ≤ n), 3 ≤ c → ∀ (d : Fin c → ℕ), Monotone d → (∀ i, 2 ≤ d i) →
      (∃ i : Fin c, 2 ≤ (i : ℕ) ∧ d i < ∑ j ∈ Finset.Iio i, (d j - 1)) →
      ∀ (I : Ideal (MvPolynomial (Fin n) K)), I.IsHomogeneous (homogeneousSubmodule (Fin n) K) →
      ∀ (f : Fin c → MvPolynomial (Fin n) K), (∀ i, (f i).IsHomogeneous (d i)) →
        (∀ i, f i ∈ I) → RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) K) (List.ofFn f) →
        ∀ e, ∃ L : Ideal (MvPolynomial (Fin n) K), IsLexIdeal L ∧
          hilbertFunction (L + purePowersIdeal hc d) e = hilbertFunction I e ∧
          hilbertFunction (L + purePowersIdeal hc d) (e+1) = hilbertFunction I (e+1)

def H2 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] (c : ℕ) (hc : c ≤ n) (d : Fin c → ℕ) (h : ℕ → ℕ),
    (∀ e, ∃ L : Ideal (MvPolynomial (Fin n) K), IsLexIdeal L ∧
      hilbertFunction (L + purePowersIdeal hc d) e = h e ∧
      hilbertFunction (L + purePowersIdeal hc d) (e+1) = h (e+1)) →
    ∃ L : Ideal (MvPolynomial (Fin n) K), IsLexIdeal L ∧ ∀ e, hilbertFunction (L + purePowersIdeal hc d) e = h e

theorem main : H1 → H2 → OMA.R_EisenbudGreenHarris_eisenbud_green_harris_R1.H3 := by
  intro pairs glue n p hp K hK hpK c hc hc3 d hm hd hs I hI f hf hmem hreg
  obtain ⟨L,hL,hfL⟩ := glue n K c hc d (hilbertFunction I)
    (pairs n p K hc hc3 d hm hd hs I hI f hf hmem hreg)
  exact ⟨L,hL,fun e => (hfL e).symm⟩

end OMA.R_EisenbudGreenHarris_eisenbud_green_harris_R1_H3_R1
