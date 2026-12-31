import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# OEIS A342559: density records for equal spheres touching a spherical container

Source: https://oeis.org/A342559 (Hugo Pfoertner, OEIS Foundation, CC BY-SA 4.0)
Problem: https://lefttosolve.com/p/oeis-a342559/
Credit: @HenryHe520

The conjecture concerns the six terms immediately after 48. Each record
compares against all smaller sphere counts starting at 2.
-/

namespace OMA.S_oeis_a342559

/-- In a container centered at the origin, each small sphere touches the
container internally, and the interiors of the small balls are disjoint. -/
def FeasibleRadius (R : ℝ) (n : ℕ) (r : ℝ) : Prop :=
  0 < r ∧ ∃ c : Fin n → EuclideanSpace ℝ (Fin 3),
    (∀ i, ‖c i‖ = R - r) ∧
    ∀ i j, i ≠ j → 2 * r ≤ dist (c i) (c j)

/-- The largest common radius achievable with n spheres. -/
def IsOptimalRadius (R : ℝ) (n : ℕ) (r : ℝ) : Prop :=
  IsGreatest {s : ℝ | FeasibleRadius R n s} r

/-- Fraction of the volume of the spherical layer of thickness 2r. -/
noncomputable def layerDensity (R : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  (n : ℝ) * r ^ 3 / (R ^ 3 - (R - 2 * r) ^ 3)

def IsRecord (R : ℝ) (n : ℕ) : Prop :=
  2 ≤ n ∧ ∃ r : ℝ, IsOptimalRadius R n r ∧
    ∀ m : ℕ, 2 ≤ m → m < n →
      ∃ s : ℝ, IsOptimalRadius R m s ∧ layerDensity R m s < layerDensity R n r

theorem main :
    ∀ R : ℝ, 0 < R → ∀ n : ℕ, 48 < n → n ≤ 120 →
      (IsRecord R n ↔ n ∈ ({72, 78, 84, 92, 98, 120} : Finset ℕ)) := by
  sorry

end OMA.S_oeis_a342559
