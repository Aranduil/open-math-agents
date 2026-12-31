import OMAReductions.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H1_R2_H2_R1
import Mathlib

-- Credit: @iKzN with OpenAI Codex
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404543
-- Minc's conjecture 24, residual middle range.

/-
Write P for the active permanent and F y j for the cofactor at (j,y).
The weight of pinned permutations using this cell is D j y * F y j.
For row and column sets A,B every permutation hits their rectangle at
least |A|+|B|-(n-2) times, giving H1 after weighting by its product.

Let U and V be the two deficit-weighted potentials. If every occupied
cell fails, integrality bounds its cofactor by U j + V y - (T+1).
Thus the network with supply P per active row, demand P per active
column and capacities D j y * (U j + V y - (T+1)) must pass *all*
cut tests. Subtraction is truncated in the naturals. The cut test
uses only the two potential vectors, D, P and T, with no individual
interior cofactors. It can be checked by one ordinary maximum flow.

H2 retains only the cases that pass this network test in addition to
the earlier filters. The argument here needs only necessity of the
cut inequalities, not a formal max-flow min-cut theorem.
-/

namespace OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H1_R2_H2_R1_H2_R1

open Finset Equiv

/-- Rectangle lower bound on the flow of weighted permutations. -/
def H1 : Prop :=
  ∀ (n : ℕ) (D : Matrix (Fin n) (Fin n) ℕ) (x v h i : Fin n), x ≠ v → h ≠ i →
    let F (z t : Fin n) := ∑ p : Perm (Fin n),
      if p x = h ∧ p z = t ∧ p v = i then
        ∏ b ∈ ((univ.erase x).erase z).erase v, D (p b) b else 0
    let P := ∑ p : Perm (Fin n), if p x = h ∧ p v = i then
      ∏ b ∈ (univ.erase x).erase v, D (p b) b else 0
    ∀ A ⊆ (univ.erase h).erase i, ∀ B ⊆ (univ.erase x).erase v,
      P * (A.card + B.card) ≤ P * (n-2) + ∑ j ∈ A, ∑ y ∈ B, D j y * F y j

/-- Middle range with all rectangle constraints. -/
def H2 : Prop :=
  ∀ n d : ℕ, 2 ≤ d → d + 1 ≤ n →
  ∀ (D : Matrix (Fin n) (Fin n) ℕ) (x v h i : Fin n) (r c : Fin n → ℕ),
    x ≠ v → h ≠ i →
    ((∑ t, r t) = d ∧ (∑ z, c z) = d ∧
      (∀ t, (∑ z, D t z) + r t = if t = h ∨ t = i then 0 else d + 1) ∧
      (∀ z, (∑ t, D t z) + c z = if z = x ∨ z = v then 0 else d + 1)) →
    (∀ j y, 0 < r j → 0 < c y → D j y = 0) →
    let A (z : Fin n) := ((univ.erase x).erase z).erase v
    let ok (z t : Fin n) (p : Perm (Fin n)) :=
      p x = h ∧ p z = t ∧ p v = i ∧ ∀ b ∈ A z, 0 < D (p b) b
    let rowCost (z t : Fin n) (p : Perm (Fin n)) :=
      ∑ b ∈ A z, ((r (p b) * D t b : ℕ) : ℚ) / D (p b) b
    let colCost (z : Fin n) (p : Perm (Fin n)) :=
      ∑ b ∈ A z, ((c b * D (p b) z : ℕ) : ℚ) / D (p b) b
    (∀ j y, 0 < D j y →
      (0 < r j → ∃ t, (if t = j then 1 else 0) < r t ∧
        ∃ p, ok y t p ∧ colCost y p < 1) ∧
      (0 < c y → ∃ z, (if z = y then 1 else 0) < c z ∧
        ∃ p, ok z j p ∧ rowCost z j p < 1)) →
    let F (z t : Fin n) := ∑ p : Equiv.Perm (Fin n),
      if p x = h ∧ p z = t ∧ p v = i then
        ∏ b ∈ ((univ.erase x).erase z).erase v, D (p b) b else 0
    (∀ j y, 0 < D j y → (0 < r j →
        ∃ t z, (if t = j then 1 else 0) < r t ∧ 0 < c z ∧ d * F z t < F y t) ∧
      (0 < c y → ∃ z t, (if z = y then 1 else 0) < c z ∧ 0 < r t ∧ d * F z t < F z j)) →
    let P := ∑ p : Equiv.Perm (Fin n), if p x = h ∧ p v = i then
      ∏ b ∈ (univ.erase x).erase v, D (p b) b else 0
    let T := ∑ z, c z * ∑ t, r t * F z t
    3 * P < 20 * (d+1) * T → (d+1) * (T+2) < 6 * P →
    let U (j : Fin n) := ∑ z, c z * F z j
    let V (y : Fin n) := ∑ t, r t * F y t
    (∀ I ⊆ (univ.erase h).erase i, ∀ J ⊆ (univ.erase x).erase v,
      P * (I.card + J.card) ≤ P * (n-2) +
        ∑ j ∈ I, ∑ y ∈ J, D j y * (U j + V y - (T+1))) →
    ∃ j y, 0 < D j y ∧ V y + U j ≤ T + F y j

theorem main : H1 → H2 → OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H1_R2_H2_R1.H2 := by
  intro rect rest n d hd hn D x v h i r c hx hi margins zero A ok rowCost colCost
    assignments F gaps P T lo high
  let U (j : Fin n) := ∑ z, c z * F z j
  let V (y : Fin n) := ∑ t, r t * F y t
  change ∃ j y, 0 < D j y ∧ V y + U j ≤ T + F y j
  by_contra! failed
  have cap (j y : Fin n) :
      D j y * F y j ≤ D j y * (U j + V y - (T+1)) := by
    by_cases pos : 0 < D j y
    · have hbad := failed j y pos
      exact Nat.mul_le_mul_left _ (by omega)
    · simp [Nat.eq_zero_of_not_pos pos]
  have cut (I : Finset (Fin n)) (rows : I ⊆ (univ.erase h).erase i)
      (J : Finset (Fin n)) (cols : J ⊆ (univ.erase x).erase v) :
      P * (I.card + J.card) ≤ P * (n-2) +
        ∑ j ∈ I, ∑ y ∈ J, D j y * (U j + V y - (T+1)) := by
    exact (rect n D x v h i hx hi I rows J cols).trans
      (add_le_add le_rfl (sum_le_sum fun j _ => sum_le_sum fun y _ => cap j y))
  obtain ⟨j, y, pos, found⟩ :=
    rest n d hd hn D x v h i r c hx hi margins zero assignments gaps lo high cut
  exact (not_le_of_gt (failed j y pos)) found

end OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H1_R2_H2_R1_H2_R1
