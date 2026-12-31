import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Fin

/-!
# Four-point circles on thirteen points

The exact value asked for in OEIS A337747, proposed by Dmitry Kamenetsky.
https://oeis.org/A337747
https://lefttosolve.com/p/maximum-four-point-circles-in-the-plane

The value 55 is witnessed by the ellipse construction of Lin et al.,
https://arxiv.org/abs/1607.06597, Section 4.1. The upper bound is over
all sets of thirteen distinct points, including degenerate configurations.
-/

namespace OMA.S_maximum_four_point_circles_in_the_plane

/-- A family of m distinct Euclidean circles on the same thirteen distinct
points. A circle is specified by its center and positive squared radius.
The filter counts incidences with its circumference. -/
def Attainable (m : ℕ) : Prop :=
  ∃ (p : Fin 13 → ℝ × ℝ) (o : Fin m → ℝ × ℝ) (r2 : Fin m → ℝ),
    Function.Injective p ∧
    Function.Injective (fun j => (o j, r2 j)) ∧
    ∀ j, 0 < r2 j ∧
      (Finset.univ.filter (fun i : Fin 13 =>
        ((p i).1 - (o j).1)^2 + ((p i).2 - (o j).2)^2 = r2 j)).card = 4

/-- There is a configuration with 55 such circles and no configuration
allows a larger family. -/
theorem main : IsGreatest {m : ℕ | Attainable m} 55 := by
  sorry

end OMA.S_maximum_four_point_circles_in_the_plane
