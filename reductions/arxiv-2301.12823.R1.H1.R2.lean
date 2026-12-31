import OMAReductions.R_arxiv_2301_12823_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- A different route to the one-prime marginal in Mok and Zheng.
-- Use the two Frobenius fields criterion in constantterm/gln,
-- GaussianModel/Foundations/Statement/EllipticCurves.lean, lines 44-80
-- at 9924a353b78b2920c20fdf585ae0e302d6206451.
-- The arithmetic input H2 only asks for two finite witnesses.
-- The distribution theorem H1 has no reference to a list of singular moduli.
-- This does not assume independence of successive Frobenius angles.

namespace OMA.R_arxiv_2301_12823_R1_H1_R2
open OMA.S_arxiv_2301_12823 Filter
open scoped Topology

/-- Specialize the generic Sato-Tate law to the good primes of an integral
short equation with two different Frobenius fields. Angles are in radians. -/
def H1 : Prop :=
  ∀ A B : ℤ, discriminant A B ≠ 0 →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ ¬ (p : ℤ) ∣ discriminant A B ∧
      ¬ (q : ℤ) ∣ discriminant A B ∧ frobeniusTrace A B p ≠ 0 ∧
      frobeniusTrace A B q ≠ 0 ∧
      ¬ IsSquare ((frobeniusTrace A B p ^ 2 - 4 * p) *
        (frobeniusTrace A B q ^ 2 - 4 * q))) →
    ∀ f : ℝ → ℝ, Continuous f →
      Tendsto (fun N : ℕ =>
        let P := (Nat.primesBelow N).filter fun p : ℕ => ¬ (p : ℤ) ∣ discriminant A B
        (∑ p ∈ P, f (Real.arccos ((frobeniusTrace A B p : ℝ) / (2 * Real.sqrt p)))) /
          (P.card : ℝ)) atTop
        (𝓝 (∫ t in (0 : ℝ)..1, f (Real.pi * t) * (2 * Real.sin (Real.pi * t) ^ 2)))

/-- Two nonzero Frobenius traces with different discriminant square classes.
This is the arithmetic interface between the CM list and the generic law. -/
def H2 : Prop :=
  ∀ A B : ℤ, discriminant A B ≠ 0 → jInvariant A B ∉ cmJInvariants →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ ¬ (p : ℤ) ∣ discriminant A B ∧
      ¬ (q : ℤ) ∣ discriminant A B ∧ frobeniusTrace A B p ≠ 0 ∧
      frobeniusTrace A B q ≠ 0 ∧
      ¬ IsSquare ((frobeniusTrace A B p ^ 2 - 4 * p) *
        (frobeniusTrace A B q ^ 2 - 4 * q))

/-- Replace good-prime cutoffs by the first K primes. The sequence indexed
by k may differ arbitrarily at the excluded primes. -/
def H3 : Prop :=
  ∀ d : ℤ, d ≠ 0 → ∀ x y : ℕ → ℝ,
    (∀ k, ¬ (Nat.nth Nat.Prime k : ℤ) ∣ d → y k = x (Nat.nth Nat.Prime k)) →
    (∀ f : ℝ → ℝ, Continuous f →
      Tendsto (fun N : ℕ =>
        let P := (Nat.primesBelow N).filter fun p : ℕ => ¬ (p : ℤ) ∣ d
        (∑ p ∈ P, f (x p)) / (P.card : ℝ)) atTop
        (𝓝 (∫ t in (0 : ℝ)..1, f (Real.pi * t) * (2 * Real.sin (Real.pi * t) ^ 2)))) →
    ∀ m : ℕ, 1 ≤ m →
      Tendsto (fun K : ℕ =>
        (∑ k ∈ Finset.range K, (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval
          (Real.cos (y k))) / (K : ℝ)) atTop (𝓝 0)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2301_12823_R1.H1 := by
  intro hlaw hw hindex A B hd hj
  refine hindex (discriminant A B) hd
    (fun p => Real.arccos ((frobeniusTrace A B p : ℝ) / (2 * Real.sqrt p)))
    (fun k => Real.pi * angle A B k) ?_ (hlaw A B hd (hw A B hd hj))
  intro k hk
  simp only [angle, if_neg hk, mul_div_cancel₀ _ Real.pi_ne_zero]

end OMA.R_arxiv_2301_12823_R1_H1_R2
