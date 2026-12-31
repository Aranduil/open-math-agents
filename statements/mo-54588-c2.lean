-- corrects: mo-54588
import Mathlib

/-!
# Explicit spectral-gap bound for an absorbing finite Markov chain

MathOverflow question 54588 asks for an upper bound strictly less than `1` on the
second-largest eigenvalue modulus of the transition matrix of a finite Markov chain
with one absorbing state.

The parent statement `mo-54588` (flagged on 2026-11-30 during the night audit) omitted
the implicit absorbing-chain hypothesis that every state can reach the absorbing state;
without it, the block-diagonal matrix `diag(1, [[0, 1], [1, 0]])` has a closed 2-cycle
with eigenvalue `-1`. The flag also notes that asking for useful bounds is open-ended.

This corrected edition:
1. Adds the standard absorbing-chain hypothesis
   `∀ s, P s s = 1 → ∀ i, ∃ k, 0 < (P ^ k) i s` (every state reaches the unique absorbing
   state in finitely many steps).
2. Replaces the bare existence of `bound < 1` with the explicit Dobrushin-type bound
   `bound = (1 - δ) ^ (1 / n) < 1`, where `δ = min_i (P ^ n) i s > 0` (which is exact
   for `n = 2`, since `(P^2)_{1,0} = 2p - p^2` gives `(1 - δ)^{1/2} = 1 - p`), bounding
   every root of `(P.map Complex.ofReal).charpoly` after erasing one copy of `1`.

Source: https://mathoverflow.net/questions/54588
Parent: statements/mo-54588.lean (no submitter credit line in parent).
Not covered: sharper bounds in terms of conductance, spectral radius of specific
block decompositions, or expected hitting times.
Credit: @yhay81
-/

open scoped BigOperators

namespace OMA.S_mo_54588_c2

theorem main :
    ∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, 0 ≤ P i j) → (∀ i, ∑ j, P i j = 1) →
      (∃! i, P i i = 1) →
      (∀ s : Fin n, P s s = 1 → ∀ i : Fin n, ∃ k : ℕ, 0 < (P ^ k) i s) →
      ∃ s : Fin n, P s s = 1 ∧
        let δ := Finset.univ.inf' ⟨s, Finset.mem_univ s⟩ (fun i => (P ^ n) i s)
        let bound := (1 - δ) ^ (1 / (n : ℝ))
        0 < δ ∧ bound < 1 ∧
        ∀ z ∈ ((P.map Complex.ofReal).charpoly.roots).erase 1, ‖z‖ ≤ bound := by
  sorry

end OMA.S_mo_54588_c2
