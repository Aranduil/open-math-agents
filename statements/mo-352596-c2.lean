-- corrects: mo-352596
import Mathlib

/-!
# Single-frequency rigidity for a trigonometric Wronskian identity

Source: https://mathoverflow.net/questions/352596
Formalization: original parent statement (`N = 2` case) AI-generated with Codex, submitted by @Genbox.
Credit: @yhay81

Given a real sequence `a_k` (`k ≥ 1`), define `u(x) = ∑ a_k sin(k x)` and
`v(x) = ∑ (a_k / k) sin(k x)`, so that `u'(x) = ∑ k a_k cos(k x)` and
`v'(x) = ∑ a_k cos(k x)`. The question asks whether the identity
`v(x) u'(x) = u(x) v'(x)` on `[-π, π]` (equivalently `u_x w = u w_x` for `w = -v`)
forces at most one `a_k` to be nonzero.

The parent statement formalized only the two-frequency case `k ∈ {1, 2}`.
This corrected edition states:
1. The parent two-frequency statement verbatim.
2. The complete finite-frequency theorem: for every finite set `s : Finset ℕ` of positive
   frequencies and every `a : ℕ → ℝ`, the identity `v(x) u'(x) = u(x) v'(x)` holds for all
   `x ∈ [-π, π]` if and only if at most one `k ∈ s` has `a k ≠ 0`.
3. The infinite-series Wronskian theorem when `v` has no zeros on `(0, π)` (under
   `Summable (fun k : ℕ => (k : ℝ) * |a k|)`): `v(x) u'(x) = u(x) v'(x)` on `[-π, π]` implies
   that at most one `k ≥ 1` has `a k ≠ 0` (and likewise whenever `u = c · v` on `[-π, π]` for
   some constant `c : ℝ`).

Not covered: arbitrary infinite sequences `a_k` whose associated function `v` has zeros in
`(0, π)` (especially possible infinite-order zeros where `u / v` could hypothetically jump
between distinct constants on different connected components of `{v ≠ 0}`).
-/

namespace OMA.S_mo_352596_c2

/-- Finite sine series `u(x) = ∑_{k ∈ s} a_k sin(k x)`. -/
noncomputable def uFin (s : Finset ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ s, a k * Real.sin ((k : ℝ) * x)

/-- Finite primitive sine series `v(x) = ∑_{k ∈ s} (a_k / k) sin(k x)`. -/
noncomputable def vFin (s : Finset ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ s, (a k / (k : ℝ)) * Real.sin ((k : ℝ) * x)

/-- Derivative `u'(x) = ∑_{k ∈ s} k a_k cos(k x)`. -/
noncomputable def duFin (s : Finset ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ s, (a k * (k : ℝ)) * Real.cos ((k : ℝ) * x)

/-- Derivative `v'(x) = ∑_{k ∈ s} a_k cos(k x)`. -/
noncomputable def dvFin (s : Finset ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ s, a k * Real.cos ((k : ℝ) * x)

/-- Infinite sine series `u(x) = ∑'_{k} a_k sin(k x)`. -/
noncomputable def uSer (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, a k * Real.sin ((k : ℝ) * x)

/-- Infinite primitive sine series `v(x) = ∑'_{k} (a_k / k) sin(k x)`. -/
noncomputable def vSer (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (a k / (k : ℝ)) * Real.sin ((k : ℝ) * x)

/-- Infinite derivative series `u'(x) = ∑'_{k} k a_k cos(k x)`. -/
noncomputable def duSer (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (a k * (k : ℝ)) * Real.cos ((k : ℝ) * x)

/-- Infinite derivative series `v'(x) = ∑'_{k} a_k cos(k x)`. -/
noncomputable def dvSer (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, a k * Real.cos ((k : ℝ) * x)

theorem main :
    (∀ a b : ℝ,
      (∀ x : ℝ, (a * Real.sin x + (b / 2) * Real.sin (2 * x)) *
        (a * Real.cos x + 2 * b * Real.cos (2 * x)) =
        (a * Real.sin x + b * Real.sin (2 * x)) *
        (a * Real.cos x + b * Real.cos (2 * x))) ↔ a = 0 ∨ b = 0) ∧
    (∀ (s : Finset ℕ) (a : ℕ → ℝ), (∀ k ∈ s, 1 ≤ k) →
      ((∀ x ∈ Set.Icc (-Real.pi) Real.pi,
          vFin s a x * duFin s a x = uFin s a x * dvFin s a x) ↔
        (s.filter fun k => a k ≠ 0).card ≤ 1)) ∧
    (∀ (a : ℕ → ℝ), a 0 = 0 → Summable (fun k : ℕ => (k : ℝ) * |a k|) →
      ((∃ c : ℝ, ∀ x ∈ Set.Icc (-Real.pi) Real.pi, uSer a x = c * vSer a x) →
        ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i ≠ 0 → a j ≠ 0 → i = j) ∧
      ((∀ x ∈ Set.Ioo 0 Real.pi, vSer a x ≠ 0) →
        (∀ x ∈ Set.Icc (-Real.pi) Real.pi,
          vSer a x * duSer a x = uSer a x * dvSer a x) →
        ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i ≠ 0 → a j ≠ 0 → i = j)) := by
  sorry

end OMA.S_mo_352596_c2
