import OMAReductions.R_arxiv_2301_12823_R1_H1_R2
import Mathlib

/-!
# The one-prime distribution from symmetric-power character means

Credit to @mjkang-estrella (Codex, gpt-6.3-astra).
The test functions are the traces of the irreducible representations
of SU(2), written as cosine sums without a singularity at 0 or π.
The criterion and measure computation follow constantterm/gln,
GaussianModel/Foundations/SlidingFunctions/EllipticCurves/SatoTateMeasures.lean
at 9924a353b78b2920c20fdf585ae0e302d6206451 (Apache-2.0).

H1 contains the arithmetic input at the exact good-prime cutoffs.
H2 constructs the target probability measure and computes the moments.
H3 is a general convergence criterion for finite averages.
This is a marginal result and makes no assertion of independence
between consecutive primes.
-/
open Real Filter MeasureTheory OMA.S_arxiv_2301_12823
open scoped Topology Classical

namespace OMA.R_arxiv_2301_12823_R1_H1_R2_H1_R1

def H1 : Prop :=
  ∀ A B : ℤ, discriminant A B ≠ 0 →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ ¬ (p : ℤ) ∣ discriminant A B ∧
      ¬ (q : ℤ) ∣ discriminant A B ∧ frobeniusTrace A B p ≠ 0 ∧
      frobeniusTrace A B q ≠ 0 ∧
      ¬ IsSquare ((frobeniusTrace A B p ^ 2 - 4 * p) *
        (frobeniusTrace A B q ^ 2 - 4 * q))) →
    ∀ m : ℕ, Tendsto (fun N : ℕ =>
      let P := (Nat.primesBelow N).filter fun p : ℕ => ¬ (p : ℤ) ∣ discriminant A B
      (∑ p ∈ P, ∑ j ∈ Finset.range (m + 1), cos (((m : ℝ) - 2 * j) *
        arccos ((frobeniusTrace A B p : ℝ) / (2 * Real.sqrt p)))) / (P.card : ℝ))
      atTop (𝓝 (if m = 0 then (1 : ℝ) else 0))

def H2 : Prop :=
  ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) π) ∧
    (∀ m : ℕ, (∫ t, ∑ j ∈ Finset.range (m + 1), cos (((m : ℝ) - 2 * j) * t) ∂μ) =
      if m = 0 then (1 : ℝ) else 0) ∧
    ∀ f : ℝ → ℝ, (∫ t, f t ∂μ) =
      ∫ t in (0 : ℝ)..1, f (π * t) * (2 * sin (π * t) ^ 2)

def H3 : Prop :=
  ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → (∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) π) →
  ∀ (T : ℕ → Finset ℕ) (θ : ℕ → ℝ), (∀ i, θ i ∈ Set.Icc (0 : ℝ) π) →
  (∀ m : ℕ, Tendsto (fun x =>
    (∑ i ∈ T x, ∑ j ∈ Finset.range (m+1), cos (((m : ℝ) - 2*j) * θ i)) / (T x).card)
    atTop (𝓝 (∫ t, ∑ j ∈ Finset.range (m+1), cos (((m : ℝ) - 2*j) * t) ∂μ))) →
  ∀ f : ℝ → ℝ, Continuous f →
    Tendsto (fun x => (∑ i ∈ T x, f (θ i)) / (T x).card) atTop (𝓝 (∫ t, f t ∂μ))

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2301_12823_R1_H1_R2.H1 := by
  intro arithmetic target approx A B hd two f hf
  obtain ⟨μ,prob,supp,values,integral⟩ := target
  let T := fun N => (Nat.primesBelow N).filter fun p : ℕ => ¬ (p : ℤ) ∣ discriminant A B
  let θ := fun p : ℕ => arccos ((frobeniusTrace A B p : ℝ) / (2 * Real.sqrt p))
  rw [← integral f]
  refine approx μ prob supp T θ (fun _ => ⟨arccos_nonneg _,arccos_le_pi _⟩) ?_ f hf
  intro m
  rw [values]
  exact arithmetic A B hd two m

end OMA.R_arxiv_2301_12823_R1_H1_R2_H1_R1
