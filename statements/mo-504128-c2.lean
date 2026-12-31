-- corrects: mo-504128
import Mathlib

/-!
Restricted prime factors and short Jacobi averages.
Source: https://mathoverflow.net/questions/504128
Credit: @fengerzh
Formalization: AI-generated

Use the introductory N asymptotic to √q as the cutoff, interpreting
the later printed n ≤ q in light of the Burgess remark. The classes
are fixed before q varies over odd squarefree positive integers.
-/

namespace OMA.S_mo_504128_c2

open scoped BigOperators Topology
open Filter

/-- The positive integers up to the written cutoff whose prime divisors have
residues in the allowed set. The integer 1 is included. -/
def greenIntegers (m : ℕ) (residues : Finset ℕ) (cutoff : ℕ) : Finset ℕ :=
  (Finset.Icc 1 cutoff).filter fun n =>
    ∀ p ∈ n.primeFactors, p % m ∈ residues

noncomputable def meanJacobi (m : ℕ) (residues : Finset ℕ) (N : ℕ → ℕ) (q : ℕ) : ℝ :=
  let green := greenIntegers m residues (N q)
  (∑ n ∈ green, (jacobiSym (n : ℤ) q : ℝ)) / (green.card : ℝ)

theorem main :
    ∀ m : ℕ, 0 < m → ∀ R : Finset ℕ, R.Nonempty →
      (∀ r ∈ R, r < m ∧ Nat.Coprime r m) →
      let F := atTop ⊓ principal {q : ℕ | Odd q ∧ Squarefree q}
      ∀ N : ℕ → ℕ, Tendsto (fun q => (N q : ℝ) / Real.sqrt (q : ℝ)) F (𝓝 1) →
        Tendsto (meanJacobi m R N) F (𝓝 0) := by
  sorry

end OMA.S_mo_504128_c2
