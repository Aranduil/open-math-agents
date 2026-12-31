import OMAReductions.R_oeis_a205989_R2
import Mathlib

-- Justin Dehorty, Number Rosette, Wilson A205989.
-- The weighted prime inequality and the analytical implication are based
-- on the proof of Alpöge, Anonymous and Claude as formalized by Sernau,
-- github.com/lsernau/abc-lean, 6b1a33c1, Apache-2.0.

/-!
# A one-sided prime inequality for the zero-location step

The first part asks for a containing Galois field and a real upper
estimate, with constants permitted to depend on the field. The second
takes that inequality at a single field and treats all its subfields.
No zero assumption appears in the real estimate.
-/
open NumberField IsDedekindDomain
namespace OMA.R_oeis_a205989_R2_H4_R1

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ (L : Type) (_ : Field L) (_ : NumberField L),
      IsGalois ℚ L ∧ Nonempty (K →+* L) ∧
      (∃ q : ℝ, 1 < q ∧ ∃ Q : ℕ, (2*q)^2 ≤ (Q:ℝ) ∧
       ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : Gal(L/ℚ), ∀ u : ℝ, 0 < u →
         let primeWeight : ℕ → ℝ := fun n =>
           ∑ᶠ P ∈ {P : HeightOneSpectrum (𝓞 L) |
             (∃ j : ℕ, 0 < j ∧ ringChar (𝓞 L ⧸ P.asIdeal) ^ j = n) ∧
             (∀ x : 𝓞 L, τ • x - x^n ∈ P.asIdeal)}, Real.log (Ideal.absNorm P.asIdeal)
         let φ : ℝ → ℝ := fun t => 2 * max (min 1 (q * t⁻¹) - max (1 / 2) t⁻¹) 0
         let W : ℝ → ℝ := fun y => ∫ μ in Set.Ioi (0:ℝ), φ (y*μ) * φ μ
         let a : ℕ → ℝ := (Q+1).smoothNumbersᶜ.indicator primeWeight
         ((∑' m : ℕ, a m * W (m / Real.exp u)) -
           (∫ y in Set.Ioi (0:ℝ), W y) * (Real.exp u + 1)) / Real.exp (u/2) ≤ C*u)

def H2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
    (∃ q : ℝ, 1 < q ∧ ∃ Q : ℕ, (2*q)^2 ≤ (Q:ℝ) ∧
       ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : Gal(L/ℚ), ∀ u : ℝ, 0 < u →
         let primeWeight : ℕ → ℝ := fun n =>
           ∑ᶠ P ∈ {P : HeightOneSpectrum (𝓞 L) |
             (∃ j : ℕ, 0 < j ∧ ringChar (𝓞 L ⧸ P.asIdeal) ^ j = n) ∧
             (∀ x : 𝓞 L, τ • x - x^n ∈ P.asIdeal)}, Real.log (Ideal.absNorm P.asIdeal)
         let φ : ℝ → ℝ := fun t => 2 * max (min 1 (q * t⁻¹) - max (1 / 2) t⁻¹) 0
         let W : ℝ → ℝ := fun y => ∫ μ in Set.Ioi (0:ℝ), φ (y*μ) * φ μ
         let a : ℕ → ℝ := (Q+1).smoothNumbersᶜ.indicator primeWeight
         ((∑' m : ℕ, a m * W (m / Real.exp u)) -
           (∫ y in Set.Ioi (0:ℝ), W y) * (Real.exp u + 1)) / Real.exp (u/2) ≤ C*u) →
    ∀ (K : Type) [Field K] [NumberField K], (K →+* L) →
      ∀ Z : ℂ → ℂ,
        (DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s) →
        ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1/2

theorem main : H1 → H2 → OMA.R_oeis_a205989_R2.H4 := by
  intro estimate analytic r _
  let K := (Polynomial.X ^ r - Polynomial.C ((10:ℤ):ℚ)).SplittingField
  let _ := NumberField.of_module_finite ℚ K
  obtain ⟨L, _, _, gal, ⟨i⟩, ok⟩ := estimate K
  exact analytic L ok K i

end OMA.R_oeis_a205989_R2_H4_R1
