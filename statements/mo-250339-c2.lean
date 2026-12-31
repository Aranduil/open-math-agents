-- corrects: mo-250339
import Mathlib

/-!
# Convergence, tight tail bounds, and natural boundary of `∑_{i ≥ 0} a^i z^{2^i}`

Source: https://mathoverflow.net/questions/250339
Question body and comments on lacunary series and the unit-circle natural boundary.
Extends and corrects the parent statement `mo-250339` (AI-generated with Claude Code,
model claude-sonnet-5-5, submitted by `@Genbox`).
Formalization: Credit: @yhay81.

For real `a, b > 1`, the question defines `s_i = a^i (1/b)^{2^i}`, asks whether
`∑_{i=0}^∞ s_i` has a closed form and why, and asks for a tight upper bound. The comments
note that `∑_{n=0}^∞ z^{2^n}` is a lacunary series whose natural boundary is the unit circle.

This corrected edition states:
1. Exact summability criterion for `a > 1` and `b > 0`:
   `Summable (fun i : ℕ => a ^ i * (1 / b) ^ (2 ^ i)) ↔ 1 < b`
   (in particular preserving the parent statement `∀ a b, 1 < a → 1 < b → Summable ...`).
2. Sharp explicit geometric tail bounds: for any `a, b > 1` and any `N : ℕ` with
   `a < b ^ (2 ^ N)`, setting `s i = a ^ i * (1 / b) ^ (2 ^ i)` and `r = a / b ^ (2 ^ N)`,
   one has `0 < r < 1` and
   `∑ i ∈ Finset.range N, s i + s N ≤ ∑' i, s i ≤ ∑ i ∈ Finset.range N, s i + s N / (1 - r)`.
   (For `1 < a < b`, taking `N = 0` gives `1 / b ≤ ∑' i, s i ≤ 1 / (b - a)`.)
   Moreover, such an `N` exists and the tail error `∑' i, s i - ∑ i ∈ Finset.range N, s i`
   can be made smaller than any `ε > 0`.
3. Complex lacunary series `lacunary a z = ∑' n : ℕ, (a : ℂ) ^ n * z ^ (2 ^ n)` for `a ≥ 1`:
   it is summable on the open unit disk `‖z‖ < 1`, satisfies the functional equation
   `lacunary a z = z + a * lacunary a (z ^ 2)` on `‖z‖ < 1`, diverges in norm to `+∞` along
   every radial approach `r * ζ` (`r → 1⁻`) to any dyadic root of unity `ζ` (`ζ ^ (2 ^ k) = 1`),
   and consequently admits no continuous extension from `{z : ℂ | ‖z‖ < 1}` to any point of a
   nontrivial open arc of the unit circle `{Complex.exp (Complex.I * θ) | θ ∈ (θ₀ - δ, θ₀ + δ)}`.
   In particular, `lacunary a` cannot be analytically continued across any open arc of the
   unit circle (the unit circle is its natural boundary).

Not covered: a formalization of elementary/Liouvillian closed-form non-existence in the sense
of differential Galois theory or Mahler transcendence.
-/

namespace OMA.S_mo_250339_c2

open Filter Topology

/-- Complex lacunary series `∑_{n ≥ 0} a^n z^{2^n}` generalizing `s_i = a^i (1/b)^{2^i}`. -/
noncomputable def lacunary (a : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (a : ℂ) ^ n * z ^ (2 ^ n)

theorem main :
    (∀ a b : ℝ, 1 < a → 0 < b →
      (Summable (fun i : ℕ => a ^ i * (1 / b) ^ (2 ^ i)) ↔ 1 < b)) ∧
    (∀ a b : ℝ, 1 < a → 1 < b →
      let s : ℕ → ℝ := fun i => a ^ i * (1 / b) ^ (2 ^ i)
      (∀ N : ℕ, a < b ^ (2 ^ N) →
        let r : ℝ := a / b ^ (2 ^ N)
        0 < r ∧ r < 1 ∧
        (∑ i ∈ Finset.range N, s i) + s N ≤ ∑' i, s i ∧
        ∑' i, s i ≤ (∑ i ∈ Finset.range N, s i) + s N / (1 - r)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, a < b ^ (2 ^ N) ∧
        (∑' i, s i) - ∑ i ∈ Finset.range N, s i < ε)) ∧
    (∀ a b : ℝ, 1 < a → a < b →
      1 / b ≤ (∑' i : ℕ, a ^ i * (1 / b) ^ (2 ^ i)) ∧
      (∑' i : ℕ, a ^ i * (1 / b) ^ (2 ^ i)) ≤ 1 / (b - a)) ∧
    (∀ a : ℝ, 1 ≤ a →
      (∀ z : ℂ, ‖z‖ < 1 →
        Summable (fun n : ℕ => (a : ℂ) ^ n * z ^ (2 ^ n)) ∧
        lacunary a z = z + (a : ℂ) * lacunary a (z ^ 2)) ∧
      (∀ ζ : ℂ, (∃ k : ℕ, ζ ^ (2 ^ k) = 1) →
        Tendsto (fun r : ℝ => ‖lacunary a ((r : ℂ) * ζ)‖) (𝓝[<] 1) atTop) ∧
      (∀ (θ₀ δ : ℝ), 0 < δ →
        ¬ ∃ F : ℂ → ℂ,
          (∀ z : ℂ, ‖z‖ < 1 → F z = lacunary a z) ∧
          (∀ θ : ℝ, |θ - θ₀| < δ → ContinuousAt F (Complex.exp (Complex.I * (θ : ℂ)))))) := by
  sorry

end OMA.S_mo_250339_c2
