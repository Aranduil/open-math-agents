import OMAReductions.R_EisenbudGreenHarris_eisenbud_green_harris_R1_H2_R1_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_EisenbudGreenHarris_eisenbud_green_harris_R1_H2_R1_H1_R1_H1_R1

open MvPolynomial

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (K : Type) [Field K] [CharZero K],
    letI : GradedAlgebra (homogeneousSubmodule (Fin n) K) := MvPolynomial.gradedAlgebra
    ∀ {c : ℕ} (hc : c ≤ n), 3 ≤ c → c ≤ 5 →
      ∀ (d : Fin c → ℕ), Monotone d → (∀ i, 2 ≤ d i) →
        (∃ i : Fin c, 2 ≤ (i : ℕ) ∧ d i < ∑ j ∈ Finset.Iio i, (d j - 1)) →
        ∀ (I : Ideal (MvPolynomial (Fin n) K)),
          I ≠ ⊤ → I ≠ ⊥ → I.IsHomogeneous (homogeneousSubmodule (Fin n) K) →
          ∀ (f : Fin c → MvPolynomial (Fin n) K),
            (∀ i, (f i).IsHomogeneous (d i)) → (∀ i, f i ∈ I) →
            RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) K) (List.ofFn f) →
            ∃ L : Ideal (MvPolynomial (Fin n) K), IsLexIdeal L ∧
              ∀ e, hilbertFunction I e = hilbertFunction (L + purePowersIdeal hc d) e

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ (K : Type) [Field K] [CharZero K],
    letI : GradedAlgebra (homogeneousSubmodule (Fin n) K) := MvPolynomial.gradedAlgebra
    ∀ {c : ℕ} (hc : c ≤ n), 3 ≤ c → c ≤ 5 →
      ∀ (d : Fin c → ℕ), Monotone d → (∀ i, 2 ≤ d i) →
        (∃ i : Fin c, 2 ≤ (i : ℕ) ∧ d i < ∑ j ∈ Finset.Iio i, (d j - 1)) →
        ∀ (I : Ideal (MvPolynomial (Fin n) K)),
          I ≠ ⊤ → I ≠ ⊥ → I.IsHomogeneous (homogeneousSubmodule (Fin n) K) →
          ∀ (f : Fin c → MvPolynomial (Fin n) K),
            (∀ i, (f i).IsHomogeneous (d i)) → (∀ i, f i ∈ I) →
            RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) K) (List.ofFn f) →
            ∃ L : Ideal (MvPolynomial (Fin n) K), IsLexIdeal L ∧
              ∀ e, hilbertFunction I e = hilbertFunction (L + purePowersIdeal hc d) e

theorem main : H1 → H2 → OMA.R_EisenbudGreenHarris_eisenbud_green_harris_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_EisenbudGreenHarris_eisenbud_green_harris_R1_H2_R1_H1_R1_H1_R1
