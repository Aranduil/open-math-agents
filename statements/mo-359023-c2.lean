-- corrects: mo-359023
import Mathlib

/-!
# Maximal entrywise 1-norm of a unitary matrix for all n ≥ 1

Source: https://mathoverflow.net/questions/359023
Formalization: original parent statement by @Genbox (claude-sonnet-5-5).

The question asks how to find a unitary matrix `U ∈ U(n)` maximizing the entrywise 1-norm
`‖U A‖₁ = ∑_{i,j} |(U A)_{ij}|` for an invertible `A ∈ ℂ^{n×n}` (with comments also asking for
bounds), and recalls that for `A = I` the maximizers are scaled complex Hadamard matrices such
as the scaled discrete Fourier matrix.

The parent statement formalized only the special case `A = I, n = 2` (maximum `2 √2`).
This corrected edition states:
1. For every `n ≥ 1`, over all `U ∈ Matrix.unitaryGroup (Fin n) ℂ`, the greatest entrywise
   1-norm `∑ i, ∑ j, ‖U i j‖` equals `n * √n` (attained by the scaled DFT matrix).
2. For every `n ≥ 1`, every `A : Matrix (Fin n) (Fin n) ℂ`, and every
   `U ∈ Matrix.unitaryGroup (Fin n) ℂ`,
   `∑ i, ∑ j, ‖(U * A) i j‖ ≤ n * √(∑ i, ∑ j, ‖A i j‖ ^ 2)` (Frobenius-norm upper bound).
3. The parent `n = 2` case (`IsGreatest ... (2 * √2)`).

Not covered: an algorithm finding exact maximizers (or sharp bounds in terms of singular values)
for arbitrary invertible matrices `A`.
-/

namespace OMA.S_mo_359023_c2

theorem main :
    (∀ n : ℕ, 1 ≤ n →
      IsGreatest
        {x : ℝ | ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ, x = ∑ i, ∑ j, ‖U i j‖}
        ((n : ℝ) * Real.sqrt n)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℂ,
      ∀ U ∈ Matrix.unitaryGroup (Fin n) ℂ,
        ∑ i, ∑ j, ‖(U * A) i j‖ ≤ (n : ℝ) * Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2)) ∧
    IsGreatest
      {x : ℝ | ∃ U ∈ Matrix.unitaryGroup (Fin 2) ℂ, x = ∑ i, ∑ j, ‖U i j‖}
      (2 * Real.sqrt 2) := by
  sorry

end OMA.S_mo_359023_c2
