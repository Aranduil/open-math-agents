import OMAStatements.S_arxiv_1907_06163

/-!
# Exact Diophantine Parameterization Reduction for `arxiv-1907.06163`

Eliminates the quadratic-linear equation `x(x - y) + a(y - z) + b x = 0` by restricting to
solutions with `|a| ∣ x` (`x = |a| u`), where `z` is given explicitly as an integer polynomial
in `(u, y)`:
- for `a > 0`: `x = a u`, `z = y + u (a u + b - y)` (`H1`),
- for `a < 0`: `x = (-a) u`, `z = y + u (y + a u - b)` (`H2`).

In `main`, we prove that both parameterizations satisfy `polynomial a b x y z = 0` identically.
-/

open OMA.S_arxiv_1907_06163

namespace OMA.R_arxiv_1907_06163_R1

/-- Positive-`a` parameterized partition regularity along `(x, y, z) = (a u, y, y + u(a u + b - y))`. -/
def H1 : Prop :=
  ∀ a b : ℤ, 0 < a → b ≠ 0 →
    ∀ r : ℕ, 0 < r → ∀ color : ℕ → Fin r, ∀ B : ℕ,
      ∃ u y : ℕ, 0 < u ∧ 0 < y ∧ B < max (a.natAbs * u) y ∧
        0 < (y : ℤ) + (u : ℤ) * (a * (u : ℤ) + b - (y : ℤ)) ∧
        color (a.natAbs * u) = color y ∧
        color y = color ((y : ℤ) + (u : ℤ) * (a * (u : ℤ) + b - (y : ℤ))).toNat

/-- Negative-`a` parameterized partition regularity along `(x, y, z) = (-a u, y, y + u(y + a u - b))`. -/
def H2 : Prop :=
  ∀ a b : ℤ, a < 0 → b ≠ 0 →
    ∀ r : ℕ, 0 < r → ∀ color : ℕ → Fin r, ∀ B : ℕ,
      ∃ u y : ℕ, 0 < u ∧ 0 < y ∧ B < max (a.natAbs * u) y ∧
        0 < (y : ℤ) + (u : ℤ) * ((y : ℤ) + a * (u : ℤ) - b) ∧
        color (a.natAbs * u) = color y ∧
        color y = color ((y : ℤ) + (u : ℤ) * ((y : ℤ) + a * (u : ℤ) - b)).toNat

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1907_06163.main := by
  intro h1 h2 a b ha hb r hr color B
  rcases lt_or_gt_of_ne ha with haneg | hapos
  · obtain ⟨u, y, hu, hy, hB, hzpos, hc1, hc2⟩ := h2 a b haneg hb r hr color B
    set x : ℕ := a.natAbs * u
    set zint : ℤ := (y : ℤ) + (u : ℤ) * ((y : ℤ) + a * (u : ℤ) - b)
    set z : ℕ := zint.toNat
    have ha_abs : (a.natAbs : ℤ) = -a := by
      rw [Int.natCast_natAbs, abs_of_neg haneg]
    have hx_pos : 0 < x := Nat.mul_pos (Int.natAbs_pos.mpr ha) hu
    have hz_pos : 0 < z := by dsimp only [z]; omega
    have hz_cast : (z : ℤ) = zint := Int.toNat_of_nonneg hzpos.le
    have hB' : B < max x (max y z) := lt_of_lt_of_le hB (max_le_max_left x (le_max_left y z))
    refine ⟨x, y, z, hx_pos, hy, hz_pos, hB', hc1, hc2, ?_⟩
    unfold polynomial
    have hx_cast : (x : ℤ) = -a * (u : ℤ) := by
      dsimp only [x]
      rw [Nat.cast_mul, ha_abs]
    rw [hx_cast, hz_cast]
    dsimp only [zint]
    ring
  · obtain ⟨u, y, hu, hy, hB, hzpos, hc1, hc2⟩ := h1 a b hapos hb r hr color B
    set x : ℕ := a.natAbs * u
    set zint : ℤ := (y : ℤ) + (u : ℤ) * (a * (u : ℤ) + b - (y : ℤ))
    set z : ℕ := zint.toNat
    have ha_abs : (a.natAbs : ℤ) = a := by
      rw [Int.natCast_natAbs, abs_of_pos hapos]
    have hx_pos : 0 < x := Nat.mul_pos (Int.natAbs_pos.mpr ha) hu
    have hz_pos : 0 < z := by dsimp only [z]; omega
    have hz_cast : (z : ℤ) = zint := Int.toNat_of_nonneg hzpos.le
    have hB' : B < max x (max y z) := lt_of_lt_of_le hB (max_le_max_left x (le_max_left y z))
    refine ⟨x, y, z, hx_pos, hy, hz_pos, hB', hc1, hc2, ?_⟩
    unfold polynomial
    have hx_cast : (x : ℤ) = a * (u : ℤ) := by
      dsimp only [x]
      rw [Nat.cast_mul, ha_abs]
    rw [hx_cast, hz_cast]
    dsimp only [zint]
    ring

end OMA.R_arxiv_1907_06163_R1
