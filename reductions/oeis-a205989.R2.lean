import OMAStatements.S_oeis_a205989
import Mathlib

-- Credit: Justin Dehorty (@jdehorty), Number Rosette.
-- Wilson's conjecture, formalized by Sudharsan Rajendiran.
-- Prior work by @ddanila and @AgenticEdge-CA on the decimal step.
-- See the separate source notices for the analytic results.

/-!
# Wilson A205989 via prime orbits and prime-weight estimates

H1 separates decimal coverage and the exact finite certificates.
H2 counts prime labels by the first prime divisor of the orbit index.
H3 gives the two endpoint estimates from zero location in the indicated fields.
H4 is only the critical-line assertion for the splitting fields actually used.

The explicit 500 boundary makes this a statement at every length. There is
no need for a uniform but unspecified onset of an asymptotic estimate.
-/

namespace OMA.R_oeis_a205989_R2
open OMA.S_oeis_a205989
open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n ≤ 500 ∨ ∃ q : ℕ, (q.Prime ∧ orderOf (10 : ZMod q) = q-1) ∧
      10^n < q ∧ q + Nat.sqrt q ≤ 2*10^n) →
    ∀ p : ℕ, IsLeast (Cands n) p → IsLeast {k : ℕ | 0 < k ∧ AllBlocks n k} p

def H2 : Prop :=
  (∀ n : ℕ, 500 ≤ n →
    let L : ℝ := n * Real.log 10
    let err := 4000000 * Real.exp (L/2) * L^4
    let cut := fun r t : ℕ =>
      ∑ p ∈ (Finset.range t).filter (fun p : ℕ =>
        p.Prime ∧ ¬((p : ℤ) ∣ 10) ∧ r ∣ p-1 ∧ ((10:ℤ) : ZMod p)^((p-1)/r) = 1),
        Real.log (p:ℝ)
    Real.exp L - err ≤ cut 1 (2*10^n) - cut 1 (10^n) ∧
    ∀ r ∈ Nat.primesLE ⌊Real.exp (0.462*L)⌋₊,
      cut r (2*10^n) - cut r (10^n) ≤ Real.exp L * (1 / ((r:ℝ)*(r-1:ℝ))) + err) →
  ∀ n : ℕ, 500 ≤ n → ∃ q : ℕ, (q.Prime ∧ orderOf (10 : ZMod q) = q-1) ∧
      10^n < q ∧ q + Nat.sqrt q ≤ 2*10^n

def H3 : Prop :=
  (∀ r : ℕ, r = 1 ∨ r.Prime →
    let K := (Polynomial.X ^ r - Polynomial.C ((10:ℤ):ℚ)).SplittingField
    letI := NumberField.of_module_finite ℚ K
    ∀ Z : ℂ → ℂ,
      (DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s) →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1/2) →
  (∀ n : ℕ, 500 ≤ n →
    let L : ℝ := n * Real.log 10
    let err := 4000000 * Real.exp (L/2) * L^4
    let cut := fun r t : ℕ =>
      ∑ p ∈ (Finset.range t).filter (fun p : ℕ =>
        p.Prime ∧ ¬((p : ℤ) ∣ 10) ∧ r ∣ p-1 ∧ ((10:ℤ) : ZMod p)^((p-1)/r) = 1),
        Real.log (p:ℝ)
    Real.exp L - err ≤ cut 1 (2*10^n) - cut 1 (10^n) ∧
    ∀ r ∈ Nat.primesLE ⌊Real.exp (0.462*L)⌋₊,
      cut r (2*10^n) - cut r (10^n) ≤ Real.exp L * (1 / ((r:ℝ)*(r-1:ℝ))) + err)

def H4 : Prop :=
  (∀ r : ℕ, r = 1 ∨ r.Prime →
    let K := (Polynomial.X ^ r - Polynomial.C ((10:ℤ):ℚ)).SplittingField
    letI := NumberField.of_module_finite ℚ K
    ∀ Z : ℂ → ℂ,
      (DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s) →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1/2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a205989.main := by
  intro geom sieve counts zeros n hn
  apply geom n hn
  rcases le_or_gt n 500 with small | large
  · exact Or.inl small
  · exact Or.inr (sieve (counts zeros) n large.le)

end OMA.R_oeis_a205989_R2
