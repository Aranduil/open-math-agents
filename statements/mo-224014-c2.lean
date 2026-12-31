-- corrects: mo-224014
import Mathlib

/-!
# Denominator formula for the Hadamard product of partition generating functions

Source: https://mathoverflow.net/questions/224014
Credit: @yhay81

For `F_n(t) = 1 / ∏_{i=1}^n (1 - t^i)`, the question asks for the Hadamard product
`F_{n₁}(t) ⋆ F_{n₂}(t)` as a rational function `P(t) / Q(t)` via the Cauchy-product residue
method. An answer on MathOverflow #224014 (score 2) derives the explicit denominator
`Q(t) = ∏_{i=1}^{n₁} ∏_{j=1}^{n₂} (1 - t^{lcm(i, j)})^{gcd(i, j)}` and notes that `P(t)`
does not appear to have a simple closed form.

What changed: the original edition `mo-224014` stated only that coefficients are products of
partition counts and described the poles of the integrand before taking residues, omitting the
rationality and denominator formula `Q(t)` for the Hadamard product itself. This corrected edition
retains those clauses unchanged from `mo-224014` and adds that `F_n ⋆ F_m` equals `P / Q` as a
formal power series for a polynomial `P : Polynomial ℂ`, with `P.natDegree < (Q n m).natDegree`
whenever `0 < n` and `0 < m`.

Not covered: a closed form for the numerator polynomial `P(t)` (which the answer notes may have
no simple closed form) or evaluation of the individual residues.
-/

namespace OMA.S_mo_224014_c2

noncomputable def F (n : ℕ) : PowerSeries ℂ :=
  ∏ i ∈ Finset.range n, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℂ)⁻¹

def partitions : ℕ → ℕ → ℕ
  | 0, d => if d = 0 then 1 else 0
  | n + 1, d => partitions n d + if n + 1 ≤ d then partitions (n + 1) (d - (n + 1)) else 0
termination_by n d => n + d

noncomputable def hadamard (a b : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun d => PowerSeries.coeff d a * PowerSeries.coeff d b

def D (m : ℕ) := ∑ j ∈ Finset.range m, (j + 1)
noncomputable def den (n : ℕ) (x : ℂ) := ∏ i ∈ Finset.range n, (1 - x ^ (i + 1))
noncomputable def cleared (n m : ℕ) (r z : ℂ) :=
  den n (r * z) * ∏ j ∈ Finset.range m, (z ^ (j + 1) - r ^ (j + 1))

noncomputable def Q (n m : ℕ) : Polynomial ℂ :=
  ∏ i ∈ Finset.range n, ∏ j ∈ Finset.range m,
    (1 - Polynomial.X ^ Nat.lcm (i + 1) (j + 1)) ^ Nat.gcd (i + 1) (j + 1)

theorem main : ∀ n m : ℕ,
    (∀ d : ℕ, PowerSeries.coeff d (hadamard (F n) (F m)) =
      (partitions n d : ℂ) * (partitions m d : ℂ)) ∧
    (∃ P : Polynomial ℂ,
      hadamard (F n) (F m) * (Q n m : PowerSeries ℂ) = (P : PowerSeries ℂ) ∧
      (0 < n → 0 < m → P.natDegree < (Q n m).natDegree)) ∧
    (0 < m → ∀ r : ℝ, 0 < r → r < 1 →
      (∀ z : ℂ, z ≠ 0 →
        1 / (z * den n (r * z) * den m (r / z)) =
          z ^ (D m - 1) / cleared n m r z) ∧
      (cleared n m r 0 ≠ 0) ∧
      (∀ z : ℂ, cleared n m r z = 0 ↔
        (∃ j < m, ∃ ζ : ℂ, ζ ^ (j + 1) = 1 ∧ z = r * ζ ∧ ‖z‖ = r) ∨
        (∃ i < n, ∃ ζ : ℂ, ζ ^ (i + 1) = 1 ∧ z = ζ / r ∧ ‖z‖ = 1 / r))) := by
  sorry

end OMA.S_mo_224014_c2
