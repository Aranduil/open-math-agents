-- corrects: mo-466230
import Mathlib

/-!
An additive basis conjecture for simultaneous prime-producing inputs.
Source: https://mathoverflow.net/questions/466230
Formalization: AI-generated

We state the general conjecture, with k and N depending on the polynomial
family. In addition to Bateman-Horn admissibility we read absence of an
obvious congruence obstruction on the inputs as absence of a common divisor
greater than one of all the successful inputs. Exceptional small inputs count.
For example, n = 1 works for X² + 1. Sums allow repetitions.
-/

namespace OMA.S_mo_466230_c2

def good (S : Finset (Polynomial ℤ)) (n : ℕ) : Prop :=
  0 < n ∧ ∀ f ∈ S, ∃ p : ℕ, p.Prime ∧ f.eval (n : ℤ) = (p : ℤ)

theorem main : ∀ S : Finset (Polynomial ℤ),
    (∀ f ∈ S, 0 < f.natDegree ∧ Irreducible f ∧ 0 < f.leadingCoeff) →
    (∀ p : ℕ, p.Prime → ∃ a : ℤ, ∀ f ∈ S, ¬ (p : ℤ) ∣ f.eval a) →
    (∀ d : ℕ, 1 < d → ∃ n : ℕ, good S n ∧ ¬ d ∣ n) →
    ∃ k N : ℕ, ∀ m : ℕ, N < m → ∃ parts : List ℕ,
      parts.length ≤ k ∧ parts.sum = m ∧ ∀ n ∈ parts, good S n := by
  sorry

end OMA.S_mo_466230_c2
