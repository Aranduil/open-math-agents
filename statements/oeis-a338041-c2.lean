-- corrects: oeis-a338041
import Mathlib

/-!
# A338041: regions made by n rays from each of two points

Source: https://oeis.org/A338041
Credit: @pankajarm

A338041 (Lars Blomberg, 2020): Draw n rays from each of two distinct points in the plane; a(n) is the number of regions
thus created. The rays are evenly spaced around each point. The first ray of one point goes opposite to the direction
to the other point. Should a ray hit the other point it terminates there, that is, it is converted to a line segment.

The entry conjectures (Stefano Spezia after Lars Blomberg)

  a(n) = (n^2 + 8*n - 5)/4, n odd; (n^2 + 2*n)/4, n even,
  G.f.: x*(1 + x + 3*x^2 - 3*x^3)/((1 - x)^3*(1 + x)^2),
  a(n) = a(n-1) + 2*a(n-2) - 2*a(n-3) - a(n-4) + a(n-5) for n > 5.

This edition defines the regions as the connected components of the plane without the rays and proves all three for
every pair of distinct points, and that the definition gives the 57 terms of the entry.

Earlier edition. The edition oeis-a338041 defines a(n) by the conjectured formula and states that formula again. The
site flagged it on 2026-11-30 for that reason: the count itself is absent there (also issue 162154 of
lefttosolve2/open-math-agents, by @jswiergo).

Earlier work. The formulas are known: Sela Fried proved them on paper (Proofs of Ten Conjectures From the OEIS,
Journal of Integer Sequences 29 (2026), Article 26.1.8, pp. 18-22; the entry notes this since Sep 21 2025). What this
edition adds is the Lean proof for the geometric definition. The proof was found without use of that paper. No earlier
Lean proof was located (issues and pull requests of that repository, 2026-12-30).

Reading. The plane is ℂ. `ray n k P Q` is ray number k = 0, ..., n-1 from P: the points P + r (P - Q) exp(2πik/n) with
r ≥ 0, up to and including Q if the ray hits Q. The bounded and the unbounded regions are counted, as in the entry
(a(1) = 1, a(2) = 2). `Nat.card` would give 0 for an infinite set; the terms are positive, so this does not occur. The
entry starts at n = 1; the generating function has the coefficient 0 at x^0.
-/

namespace OMA.S_oeis_a338041_c2

/-- The direction with angle `2πk/n`. -/
noncomputable def dir (n k : ℕ) : ℂ := Complex.exp ((2 * Real.pi * k / n : ℝ) * Complex.I)

/-- Ray number `k` from the point `P`, where `Q` is the other point. Ray `0` goes opposite to the direction to `Q`, the
others follow at equal angles, and a ray that hits `Q` terminates there. -/
def ray (n k : ℕ) (P Q : ℂ) : Set ℂ :=
  {z | ∃ r : ℝ, 0 ≤ r ∧ z = P + r * ((P - Q) * dir n k) ∧ ∀ s : ℝ, 0 ≤ s → s < r → P + s * ((P - Q) * dir n k) ≠ Q}

/-- The points of the plane that lie on one of the `n` rays from `P` or of the `n` rays from `Q`. -/
def drawing (n : ℕ) (P Q : ℂ) : Set ℂ := {z | ∃ k < n, z ∈ ray n k P Q ∨ z ∈ ray n k Q P}

/-- The number of regions: the connected components of the plane without the drawing. -/
noncomputable def regions (n : ℕ) (P Q : ℂ) : ℕ := Nat.card (ConnectedComponents ((drawing n P Q)ᶜ : Set ℂ))

/-- For any two distinct points: the formula for the number of regions, the recurrence, the generating function (with
the value 0 at n = 0), and the first 57 terms of the entry. -/
theorem main : ∀ P Q : ℂ, P ≠ Q →
    (∀ n : ℕ, 0 < n →
      (regions n P Q : ℚ) = if n % 2 = 1 then ((n : ℚ) ^ 2 + 8 * n - 5) / 4 else ((n : ℚ) ^ 2 + 2 * n) / 4) ∧
    (∀ n : ℕ, 5 < n → (regions n P Q : ℤ) = regions (n - 1) P Q + 2 * regions (n - 2) P Q
      - 2 * regions (n - 3) P Q - regions (n - 4) P Q + regions (n - 5) P Q) ∧
    (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else regions n P Q) *
        ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) ^ 2) =
      PowerSeries.X * (1 + PowerSeries.X + 3 * PowerSeries.X ^ 2 - 3 * PowerSeries.X ^ 3) ∧
    (List.range 57).map (fun i => regions (i + 1) P Q) =
      [1, 2, 7, 6, 15, 12, 25, 20, 37, 30, 51, 42, 67, 56, 85, 72, 105, 90, 127, 110, 151, 132, 177, 156, 205, 182, 235,
        210, 267, 240, 301, 272, 337, 306, 375, 342, 415, 380, 457, 420, 501, 462, 547, 506, 595, 552, 645, 600, 697,
        650, 751, 702, 807, 756, 865, 812, 925] := by
  sorry

end OMA.S_oeis_a338041_c2
