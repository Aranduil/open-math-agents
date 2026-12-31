import OMAReductions.R_wp_gilbert_pollak_conjecture_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-
# Single-Steiner-Point Gilbert–Pollak Inequality in `ℝ²`

Proves `OMA.R_wp_gilbert_pollak_conjecture_R1_H2_R1.H1`: for every finite set `P ⊂ ℝ²` with
`8 ≤ P.card`, every superset `Q ⊇ P` with `Q.card = P.card + 1` (a single Steiner point `s`),
and every tree `T` on `Q`, there exists a spanning tree `M` on `P` such that
`(√3 / 2) * treeLength P M ≤ treeLength Q T`.

Proof outline:
1. **Graph surgery:** Remove the unique Steiner vertex `s ∈ Q \ P` from `T`, leaving a forest
   `T|_P` whose connected components are anchored at the neighbor set `N ⊆ P` of `s`. Adding
   any spanning tree `H` on `N` reconnects `T|_P` into a spanning tree `M` on `P` with
   `treeLength P M = treeLength P (T|_P) + length(H)` and
   `treeLength Q T = treeLength P (T|_P) + ∑ u ∈ N, dist u s`.
2. **Star-to-MST inequality (`star_mst_le`):** Translating `s` to the origin reduces the theorem
   to showing that any `d ≥ 1` vectors `v : Fin d → ℝ²` have a spanning tree `H` on `Fin d`
   with `(√3 / 2) * edgeSum v H ≤ ∑ i, ‖v i‖`. We prove this by strong induction on `d`:
   - `d = 1, 2`: trivial / triangle inequality.
   - `d = 3`: algebraic `60°`-rotation (Torricelli) bound `3 E² - (D + a c)² = 2 (a c - 2 D)(a c + D) ≥ 0`.
   - `d ≥ 4`, zero vector: star centered at the zero vector.
   - `d ≥ 4`, reducible pair `(i, j)` with `(√3 / 2) * ‖v i - v j‖ ≤ ‖v j‖`: delete `v j`, apply
     induction on `d - 1`, and reattach `j` as a leaf to `i`.
   - `d ≥ 4`, irreducible nonzero vectors: every pairwise angle exceeds `π / 3`, forcing `d ∈ {4, 5}`.
     Sorting cyclically by `Complex.arg`, a weighted average over the `d` cyclic spanning paths
     (with linear angular weights `w_k` summing to `1`) closes both `d = 4` and `d = 5`.

Author: Xavier Butler (with AI research assistance).
-/

open OMA.S_wp_gilbert_pollak_conjecture

namespace GilbertPollakSingleSteinerH1

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/- Section 1: Elementary Real & Trigonometric Bounds -/

private lemma sqrt_three_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

private lemma sq_sqrt_three : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma sqrt_three_div_two_le_one : Real.sqrt 3 / 2 ≤ 1 := by
  have h : Real.sqrt 3 ≤ 2 := by
    calc Real.sqrt 3 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
  linarith

private lemma three_le_pi : (3 : ℝ) ≤ Real.pi := by
  have h1 := Real.sin_pi_div_six
  have h2 := Real.sin_le (show (0 : ℝ) ≤ Real.pi / 6 by positivity)
  linarith

private lemma pi_lt_32_div_10 : Real.pi < 16 / 5 := by
  have hsin : (71 : ℝ) / 100 < Real.sin (4 / 5) := by
    have h := Real.sin_gt_sub_cube (show (0 : ℝ) < 4 / 5 by norm_num)
    linarith
  have hcos : Real.cos (8 / 5) < 0 := by
    have hdouble : Real.cos (2 * (4 / 5 : ℝ)) = 1 - 2 * Real.sin (4 / 5) ^ 2 := by
      rw [Real.cos_two_mul, Real.cos_sq']
      ring
    have h85 : (2 : ℝ) * (4 / 5) = 8 / 5 := by norm_num
    rw [h85] at hdouble
    nlinarith
  by_contra hge
  push Not at hge
  have hnn : 0 ≤ Real.cos (8 / 5) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  linarith

private lemma inv_sqrt_three_gt_57_div_100 : (57 : ℝ) / 100 < 1 / Real.sqrt 3 := by
  have hpos := sqrt_three_pos
  rw [lt_div_iff₀ hpos]
  have hsq : ((57 : ℝ) / 100 * Real.sqrt 3) ^ 2 < 1 ^ 2 := by
    rw [mul_pow, sq_sqrt_three]
    norm_num
  nlinarith

/-- Key trig bound for `d = 4`: on `[π/3, π]`, `2 - 3θ/π - cos θ ≤ 1 / √3`. -/
private lemma trig_bound_four {θ : ℝ} (hlo : Real.pi / 3 ≤ θ) (hhi : θ ≤ Real.pi) :
    2 - 3 * θ / Real.pi - Real.cos θ ≤ 1 / Real.sqrt 3 := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi3 : (3 : ℝ) ≤ Real.pi := three_le_pi
  have hpi32 : Real.pi < 16 / 5 := pi_lt_32_div_10
  have h57 : (57 : ℝ) / 100 < 1 / Real.sqrt 3 := inv_sqrt_three_gt_57_div_100
  set u := θ - Real.pi / 2 with hu_def
  have hcos : Real.cos θ = -Real.sin u := by
    have hθ : θ = u + Real.pi / 2 := by linarith
    rw [hθ, Real.cos_add_pi_div_two]
  have hrew : 2 - 3 * θ / Real.pi - Real.cos θ = 1 / 2 + Real.sin u - 3 * u / Real.pi := by
    rw [hcos, hu_def]
    field_simp
    ring
  rw [hrew]
  by_cases hu0 : u ≤ 0
  · set x := -u with hx_def
    have hx0 : 0 ≤ x := by linarith
    have hxhi : x ≤ Real.pi / 6 := by linarith
    have hsinu : Real.sin u = -Real.sin x := by
      rw [show u = -x by linarith, Real.sin_neg]
    rw [hsinu]
    have hrew2 : 1 / 2 + -Real.sin x - 3 * u / Real.pi =
        1 / 2 - Real.sin x + (3 / Real.pi) * x := by
      rw [show u = -x by linarith]; ring
    rw [hrew2]
    rcases eq_or_lt_of_le hx0 with hx_eq | hx_pos
    · rw [← hx_eq, Real.sin_zero]; linarith
    · have hcube := Real.sin_gt_sub_cube hx_pos
      have hx54 : x ≤ 27 / 50 := by linarith
      have h3pi : 3 / Real.pi ≤ 1 := (div_le_one hpi_pos).mpr hpi3
      have hcube_bound : x ^ 3 / 6 ≤ (5 : ℝ) / 100 * x := by
        nlinarith [sq_nonneg x]
      nlinarith
  · push Not at hu0
    by_cases hu3 : u ≤ Real.pi / 3
    · have hsin_le := Real.sin_le (le_of_lt hu0)
      have h3pi_lt : 3 / Real.pi ≤ 1 := (div_le_one hpi_pos).mpr hpi3
      have h1 : Real.sin u - 3 * u / Real.pi ≤ (1 - 3 / Real.pi) * u := by
        have : 3 * u / Real.pi = (3 / Real.pi) * u := by ring
        linarith
      have h2 : (1 - 3 / Real.pi) * u ≤ (1 - 3 / Real.pi) * (Real.pi / 3) :=
        mul_le_mul_of_nonneg_left hu3 (by linarith)
      have h3 : (1 - 3 / Real.pi) * (Real.pi / 3) = Real.pi / 3 - 1 := by
        field_simp
      linarith
    · push Not at hu3
      have hsin1 := Real.sin_le_one u
      have hdiv : 1 ≤ 3 * u / Real.pi := by
        rw [one_le_div hpi_pos]
        linarith
      linarith

/-- Key trig bound for `d = 5`: on `[π/3, 2π/3]`, `3 - 6θ/π - cos θ ≤ 1 / √3`. -/
private lemma trig_bound_five {θ : ℝ} (hlo : Real.pi / 3 ≤ θ) (hhi : θ ≤ 2 * Real.pi / 3) :
    3 - 6 * θ / Real.pi - Real.cos θ ≤ 1 / Real.sqrt 3 := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi3 : (3 : ℝ) ≤ Real.pi := three_le_pi
  have hpi32 : Real.pi < 16 / 5 := pi_lt_32_div_10
  have h57 : (57 : ℝ) / 100 < 1 / Real.sqrt 3 := inv_sqrt_three_gt_57_div_100
  set u := θ - Real.pi / 2 with hu_def
  have hcos : Real.cos θ = -Real.sin u := by
    have hθ : θ = u + Real.pi / 2 := by linarith
    rw [hθ, Real.cos_add_pi_div_two]
  have hrew : 3 - 6 * θ / Real.pi - Real.cos θ = Real.sin u - 6 * u / Real.pi := by
    rw [hcos, hu_def]
    field_simp
    ring
  rw [hrew]
  by_cases hu0 : 0 ≤ u
  · have hsin_le := Real.sin_le hu0
    have h6pi : 1 ≤ 6 / Real.pi := (one_le_div hpi_pos).mpr (by linarith)
    have h1 : u ≤ (6 / Real.pi) * u := by nlinarith
    have h2 : 6 * u / Real.pi = (6 / Real.pi) * u := by ring
    linarith
  · push Not at hu0
    set x := -u with hx_def
    have hx_pos : 0 < x := by linarith
    have hx_hi : x ≤ Real.pi / 6 := by linarith
    have hsinu : Real.sin u = -Real.sin x := by
      rw [show u = -x by linarith, Real.sin_neg]
    rw [hsinu]
    have hrew2 : -Real.sin x - 6 * u / Real.pi = (6 / Real.pi) * x - Real.sin x := by
      rw [show u = -x by linarith]; ring
    rw [hrew2]
    have hcube := Real.sin_gt_sub_cube hx_pos
    have h6pi : 6 / Real.pi ≤ 2 := (div_le_iff₀ hpi_pos).mpr (by linarith)
    have hx54 : x ≤ 16 / 30 := by linarith
    have hcube_val : x ^ 3 / 6 ≤ (3 : ℝ) / 100 := by
      have hx2 : x ^ 2 ≤ (16 / 30 : ℝ) ^ 2 := by nlinarith
      have hx3 : x ^ 3 ≤ (16 / 30 : ℝ) ^ 3 := by nlinarith
      linarith
    nlinarith

/- Section 2: `ℝ²` Euclidean Norm & Coordinate Helpers -/

private lemma norm_sq_e2 (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_sub_sq_e2 (x y : E2) :
    ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [norm_sq_e2]
  simp [PiLp.sub_apply]

private lemma norm_sub_sq_inner (x y : E2) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (x 0 * y 0 + x 1 * y 1) := by
  rw [norm_sub_sq_e2, norm_sq_e2, norm_sq_e2]
  ring

private noncomputable def toComplex (x : E2) : ℂ := ⟨x 0, x 1⟩

private lemma toComplex_norm (x : E2) : ‖toComplex x‖ = ‖x‖ := by
  have h1 : ‖toComplex x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, norm_sq_e2]
    simp [toComplex, sq]
  nlinarith [norm_nonneg (toComplex x), norm_nonneg x]

private lemma toComplex_ne_zero {x : E2} (hx : x ≠ 0) : toComplex x ≠ 0 := by
  intro h
  apply hx
  have h0 : ‖toComplex x‖ = 0 := by rw [h, norm_zero]
  rw [toComplex_norm, norm_eq_zero] at h0
  exact h0

private lemma inner_eq_norm_mul_cos_arg {x y : E2} (hx : x ≠ 0) (hy : y ≠ 0) :
    x 0 * y 0 + x 1 * y 1 = ‖x‖ * ‖y‖ * Real.cos ((toComplex y).arg - (toComplex x).arg) := by
  have hcx := toComplex_ne_zero hx
  have hcy := toComplex_ne_zero hy
  have hcos_x := Complex.cos_arg hcx
  have hsin_x := Complex.sin_arg (toComplex x)
  have hcos_y := Complex.cos_arg hcy
  have hsin_y := Complex.sin_arg (toComplex y)
  rw [Real.cos_sub, hcos_y, hcos_x, hsin_y, hsin_x, toComplex_norm, toComplex_norm]
  have hx0 : (toComplex x).re = x 0 := rfl
  have hx1 : (toComplex x).im = x 1 := rfl
  have hy0 : (toComplex y).re = y 0 := rfl
  have hy1 : (toComplex y).im = y 1 := rfl
  rw [hx0, hx1, hy0, hy1]
  have hnx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hny' : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  field_simp

private lemma norm_sub_sq_cos_arg {x y : E2} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 -
      2 * ‖x‖ * ‖y‖ * Real.cos ((toComplex y).arg - (toComplex x).arg) := by
  rw [norm_sub_sq_inner, inner_eq_norm_mul_cos_arg hx hy]
  ring

/- Section 3: Algebraic 3-Point Steiner Ratio & Irreducible Single-Edge Bound -/

private noncomputable def rot60 (σ : ℝ) (x : E2) : E2 :=
  WithLp.toLp 2 fun i : Fin 2 =>
    if i = 0 then (1 / 2 : ℝ) * x 0 - σ * (Real.sqrt 3 / 2) * x 1
    else σ * (Real.sqrt 3 / 2) * x 0 + (1 / 2 : ℝ) * x 1

private lemma rot60_zero (σ : ℝ) (x : E2) :
    rot60 σ x 0 = (1 / 2 : ℝ) * x 0 - σ * (Real.sqrt 3 / 2) * x 1 := by
  simp [rot60]

private lemma rot60_one (σ : ℝ) (x : E2) :
    rot60 σ x 1 = σ * (Real.sqrt 3 / 2) * x 0 + (1 / 2 : ℝ) * x 1 := by
  simp [rot60]

private lemma rot60_isom {σ : ℝ} (hσ2 : σ ^ 2 = 1) (x y : E2) :
    ‖rot60 σ x - rot60 σ y‖ = ‖x - y‖ := by
  have hsq : ‖rot60 σ x - rot60 σ y‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [norm_sub_sq_e2, norm_sub_sq_e2, rot60_zero, rot60_zero, rot60_one, rot60_one]
    have h3 := sq_sqrt_three
    linear_combination ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) * (σ ^ 2 / 4 * h3 + 3 / 4 * hσ2)
  nlinarith [norm_nonneg (rot60 σ x - rot60 σ y), norm_nonneg (x - y)]

private lemma rot60_equil {σ : ℝ} (hσ2 : σ ^ 2 = 1) (x : E2) :
    ‖rot60 σ x - x‖ = ‖x‖ := by
  have hsq : ‖rot60 σ x - x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sub_sq_e2, norm_sq_e2, rot60_zero, rot60_one]
    have h3 := sq_sqrt_three
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * (σ ^ 2 / 4 * h3 + 3 / 4 * hσ2)
  nlinarith [norm_nonneg (rot60 σ x - x), norm_nonneg x]

private lemma rot60_sub_sq {σ : ℝ} (hσ2 : σ ^ 2 = 1) (u w : E2) :
    ‖rot60 σ u - w‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 - (u 0 * w 0 + u 1 * w 1) -
      Real.sqrt 3 * (σ * (u 0 * w 1 - u 1 * w 0)) := by
  rw [norm_sub_sq_e2, norm_sq_e2 u, norm_sq_e2 w, rot60_zero, rot60_one]
  have h3 := sq_sqrt_three
  linear_combination (u 0 ^ 2 + u 1 ^ 2) * (σ ^ 2 / 4 * h3 + 3 / 4 * hσ2)

private lemma three_point_algebra {a c D E : ℝ} (ha0 : 0 ≤ a) (hc0 : 0 ≤ c) (hE0 : 0 ≤ E)
    (hlag : D ^ 2 + E ^ 2 = a ^ 2 * c ^ 2) (h2D : 2 * D ≤ a * c) :
    (Real.sqrt 3 / 2 * (c + a)) ^ 2 ≤ c ^ 2 + a ^ 2 - D + Real.sqrt 3 * E := by
  have hac0 : 0 ≤ a * c := mul_nonneg ha0 hc0
  have hD_ge : -(a * c) ≤ D := by
    have hsq : D ^ 2 ≤ (a * c) ^ 2 := by nlinarith [sq_nonneg E]
    nlinarith
  have hsqrt3E : D + a * c ≤ Real.sqrt 3 * E := by
    have hdiff : 3 * E ^ 2 - (D + a * c) ^ 2 = 2 * (a * c - 2 * D) * (a * c + D) := by
      linear_combination 3 * hlag
    have hge0 : 0 ≤ 3 * E ^ 2 - (D + a * c) ^ 2 := by
      rw [hdiff]
      exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    have hsq : (D + a * c) ^ 2 ≤ (Real.sqrt 3 * E) ^ 2 := by
      rw [mul_pow, sq_sqrt_three]
      linarith
    have hrhs0 : 0 ≤ Real.sqrt 3 * E := mul_nonneg (le_of_lt sqrt_three_pos) hE0
    nlinarith
  rw [mul_pow, div_pow, sq_sqrt_three]
  nlinarith [sq_nonneg (a - c)]

/-- Exact `60°`-rotation (Torricelli) inequality for `3` vectors when `‖v0 - v2‖` is longest. -/
private lemma three_point_bound_ordered (v0 v1 v2 : E2)
    (h01 : ‖v0 - v1‖ ≤ ‖v0 - v2‖) (h21 : ‖v2 - v1‖ ≤ ‖v0 - v2‖) :
    Real.sqrt 3 / 2 * (‖v0 - v1‖ + ‖v2 - v1‖) ≤ ‖v0‖ + ‖v1‖ + ‖v2‖ := by
  set u : E2 := v0 - v1
  set w : E2 := v2 - v1
  set s : E2 := -v1
  set c : ℝ := ‖u‖
  set a : ℝ := ‖w‖
  set b : ℝ := ‖u - w‖
  have hc0 : 0 ≤ c := norm_nonneg u
  have ha0 : 0 ≤ a := norm_nonneg w
  have huw : u - w = v0 - v2 := by simp [u, w]
  have hcb : c ≤ b := by simpa [c, b, huw] using h01
  have hab : a ≤ b := by simpa [a, b, huw] using h21
  set D : ℝ := u 0 * w 0 + u 1 * w 1
  set cr : ℝ := u 0 * w 1 - u 1 * w 0
  set E : ℝ := |cr|
  have hE0 : 0 ≤ E := abs_nonneg cr
  have hlag : D ^ 2 + E ^ 2 = a ^ 2 * c ^ 2 := by
    rw [show E ^ 2 = cr ^ 2 from sq_abs cr,
      show a ^ 2 = w 0 ^ 2 + w 1 ^ 2 from norm_sq_e2 w,
      show c ^ 2 = u 0 ^ 2 + u 1 ^ 2 from norm_sq_e2 u]
    dsimp only [D, cr]
    ring
  have hb2 : b ^ 2 = c ^ 2 + a ^ 2 - 2 * D := by
    simpa [b, c, a, D] using norm_sub_sq_inner u w
  have h2D_le_a2 : 2 * D ≤ a ^ 2 := by nlinarith
  have h2D_le_c2 : 2 * D ≤ c ^ 2 := by nlinarith
  have h2D_le_ac : 2 * D ≤ a * c := by
    by_cases hD0 : 0 ≤ D
    · have hsq : (2 * D) ^ 2 ≤ (a * c) ^ 2 := by nlinarith
      nlinarith [mul_nonneg ha0 hc0]
    · nlinarith [mul_nonneg ha0 hc0]
  set σ : ℝ := if 0 ≤ cr then -1 else 1
  have hσ2 : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσcr : σ * cr = -E := by
    dsimp only [σ, E]
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · push Not at h; rw [abs_of_neg h]; ring
  have htri : ‖rot60 σ u - w‖ ≤ ‖v0‖ + ‖v1‖ + ‖v2‖ := by
    have h1 : rot60 σ u - w = (rot60 σ u - rot60 σ s) + (rot60 σ s - s) + (s - w) := by abel
    have h2 : ‖rot60 σ u - w‖ ≤ ‖rot60 σ u - rot60 σ s‖ + ‖rot60 σ s - s‖ + ‖s - w‖ := by
      calc ‖rot60 σ u - w‖ = ‖(rot60 σ u - rot60 σ s) + (rot60 σ s - s) + (s - w)‖ := by rw [h1]
        _ ≤ ‖(rot60 σ u - rot60 σ s) + (rot60 σ s - s)‖ + ‖s - w‖ := norm_add_le _ _
        _ ≤ ‖rot60 σ u - rot60 σ s‖ + ‖rot60 σ s - s‖ + ‖s - w‖ := by
          linarith [norm_add_le (rot60 σ u - rot60 σ s) (rot60 σ s - s)]
    rw [rot60_isom hσ2 u s, rot60_equil hσ2 s, show u - s = v0 by simp [u, s],
      show ‖s‖ = ‖v1‖ by simp [s], norm_sub_rev s w, show w - s = v2 by simp [w, s]] at h2
    exact h2
  have hRu_sq : ‖rot60 σ u - w‖ ^ 2 = c ^ 2 + a ^ 2 - D + Real.sqrt 3 * E := by
    have h := rot60_sub_sq hσ2 u w
    change ‖rot60 σ u - w‖ ^ 2 = c ^ 2 + a ^ 2 - D - Real.sqrt 3 * (σ * cr) at h
    rw [h, hσcr]
    ring
  have hlow : (Real.sqrt 3 / 2 * (c + a)) ^ 2 ≤ ‖rot60 σ u - w‖ ^ 2 := by
    rw [hRu_sq]
    exact three_point_algebra ha0 hc0 hE0 hlag h2D_le_ac
  have hle : Real.sqrt 3 / 2 * (c + a) ≤ ‖rot60 σ u - w‖ := by
    have hnn1 : 0 ≤ Real.sqrt 3 / 2 * (c + a) := by positivity
    have hnn2 : 0 ≤ ‖rot60 σ u - w‖ := norm_nonneg _
    nlinarith
  exact le_trans hle htri

/-- Irreducibility forces `cos θ < 1 / 3`. -/
private lemma cos_lt_third_of_irreducible {r1 r2 θ : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2)
    (hirr1 : (4 / 3 : ℝ) * r1 ^ 2 < r1 ^ 2 + r2 ^ 2 - 2 * r1 * r2 * Real.cos θ)
    (hirr2 : (4 / 3 : ℝ) * r2 ^ 2 < r1 ^ 2 + r2 ^ 2 - 2 * r1 * r2 * Real.cos θ) :
    Real.cos θ < 1 / 3 := by
  have hprod : 0 < r1 * r2 := mul_pos hr1 hr2
  by_cases hle : r1 ≤ r2
  · have h1 : 2 * r1 * r2 * Real.cos θ < r1 ^ 2 - r2 ^ 2 / 3 := by linarith
    have h2 : r1 ^ 2 - r2 ^ 2 / 3 ≤ (2 / 3 : ℝ) * r1 * r2 := by
      have : (2 / 3 : ℝ) * r1 * r2 - (r1 ^ 2 - r2 ^ 2 / 3) =
          (r2 - r1) * (r2 + 3 * r1) / 3 := by ring
      nlinarith
    nlinarith
  · push Not at hle
    have h1 : 2 * r1 * r2 * Real.cos θ < r2 ^ 2 - r1 ^ 2 / 3 := by linarith
    have h2 : r2 ^ 2 - r1 ^ 2 / 3 ≤ (2 / 3 : ℝ) * r1 * r2 := by
      have : (2 / 3 : ℝ) * r1 * r2 - (r2 ^ 2 - r1 ^ 2 / 3) =
          (r1 - r2) * (r1 + 3 * r2) / 3 := by ring
      nlinarith
    nlinarith

/-- Normalized single-edge helper: for `0 < t ≤ 1` with `1 + t² - 2 c t > 4/3` and `c ∈ [-1, 1/3)`,
we have `(1 + t² - 2 c t) / (1 + t)² ≤ (4/3) / (1 + c + √(c² + 1/3))²`. -/
private lemma normalized_edge_ratio {t c : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hc_ge : -1 ≤ c) (hc_lt : c < 1 / 3)
    (hquad : 1 / 3 < t ^ 2 - 2 * c * t) :
    (1 + t ^ 2 - 2 * c * t) / (1 + t) ^ 2 ≤
      (4 / 3) / (1 + (c + Real.sqrt (c ^ 2 + 1 / 3))) ^ 2 := by
  set s := Real.sqrt (c ^ 2 + 1 / 3)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = c ^ 2 + 1 / 3 := Real.sq_sqrt (by positivity)
  set tmin := c + s
  have htmin_pos : 0 < tmin := by
    have hsc : |c| < s := by
      have : |c| ^ 2 < s ^ 2 := by rw [sq_abs, hs2]; linarith
      nlinarith [abs_nonneg c]
    linarith [neg_abs_le c]
  have htmin_le1 : tmin ≤ 1 := by
    have : s ^ 2 ≤ (1 - c) ^ 2 := by rw [hs2]; nlinarith
    nlinarith
  have htmin_eq : 1 + tmin ^ 2 - 2 * c * tmin = 4 / 3 := by
    dsimp only [tmin]; linear_combination hs2
  have ht_ge_tmin : tmin ≤ t := by
    have htc : 0 < t - c := by
      by_cases hc0 : c ≤ 0
      · linarith
      · push Not at hc0
        have : 2 * c * t < t ^ 2 := by linarith
        nlinarith
    have hsq : s ^ 2 < (t - c) ^ 2 := by rw [hs2]; linarith
    nlinarith
  have hmono : tmin / (1 + tmin) ^ 2 ≤ t / (1 + t) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : t * (1 + tmin) ^ 2 - tmin * (1 + t) ^ 2 = (t - tmin) * (1 - t * tmin) := by ring
    have h1tt : 0 ≤ 1 - t * tmin := by nlinarith
    have hprod : 0 ≤ (t - tmin) * (1 - t * tmin) := mul_nonneg (by linarith) h1tt
    linarith
  have h1 : (1 + t ^ 2 - 2 * c * t) / (1 + t) ^ 2 = 1 - 2 * (1 + c) * (t / (1 + t) ^ 2) := by
    have h1t : (1 + t : ℝ) ≠ 0 := by linarith
    field_simp; ring
  have h2 : (4 / 3 : ℝ) / (1 + tmin) ^ 2 = 1 - 2 * (1 + c) * (tmin / (1 + tmin) ^ 2) := by
    have h1tm : (1 + tmin : ℝ) ≠ 0 := by linarith
    rw [← htmin_eq]; field_simp; ring
  rw [h1, h2]
  have hscale := mul_le_mul_of_nonneg_left hmono (show 0 ≤ 2 * (1 + c) by linarith)
  linarith

private lemma irreducible_edge_bound_ordered {a b c e : ℝ}
    (ha0 : 0 < a) (hb0 : 0 < b) (hab : a ≤ b) (he0 : 0 ≤ e)
    (hc_ge : -1 ≤ c) (hc_lt : c < 1 / 3)
    (he2 : e ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b * c)
    (hirr : (4 / 3 : ℝ) * b ^ 2 < e ^ 2) :
    e * (1 + c + 1 / Real.sqrt 3) ≤ (2 / Real.sqrt 3) * (a + b) := by
  have hsqrt3 := sqrt_three_pos
  have h3 := sq_sqrt_three
  set t := a / b
  have ht_pos : 0 < t := div_pos ha0 hb0
  have ht_le1 : t ≤ 1 := (div_le_one hb0).mpr hab
  have ht_quad : 1 / 3 < t ^ 2 - 2 * c * t := by
    have h0 : (1 / 3 : ℝ) * b ^ 2 < a ^ 2 - 2 * a * b * c := by linarith
    have hb2 : 0 < b ^ 2 := by positivity
    have hrew : t ^ 2 - 2 * c * t = (a ^ 2 - 2 * a * b * c) / b ^ 2 := by
      dsimp only [t]; field_simp
    rw [hrew, lt_div_iff₀ hb2]; linarith
  have hratio := normalized_edge_ratio ht_pos ht_le1 hc_ge hc_lt ht_quad
  set s := Real.sqrt (c ^ 2 + 1 / 3)
  set tmin := c + s
  have hs2 : s ^ 2 = c ^ 2 + 1 / 3 := Real.sq_sqrt (by positivity)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_ge_inv : 1 / Real.sqrt 3 ≤ s := by
    have hsq : (1 / Real.sqrt 3) ^ 2 ≤ s ^ 2 := by
      rw [div_pow, one_pow, h3, hs2]; linarith [sq_nonneg c]
    nlinarith [div_nonneg zero_le_one (le_of_lt hsqrt3)]
  have htmin_pos : 0 < tmin := by
    have hsc : |c| < s := by
      have : |c| ^ 2 < s ^ 2 := by rw [sq_abs, hs2]; linarith
      nlinarith [abs_nonneg c]
    linarith [neg_abs_le c]
  have he_div_eq : (e / (a + b)) ^ 2 = (1 + t ^ 2 - 2 * c * t) / (1 + t) ^ 2 := by
    have ha_eq : a = t * b := by dsimp only [t]; field_simp
    rw [div_pow, he2, ha_eq]
    have hbne : b ≠ 0 := ne_of_gt hb0
    have h1t : (1 + t : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  have he_div_sq : (e / (a + b)) ^ 2 ≤ ((2 / Real.sqrt 3) / (1 + tmin)) ^ 2 := by
    rw [he_div_eq]
    refine le_trans hratio ?_
    rw [div_pow, div_pow, h3]
    norm_num
  have he_div : e / (a + b) ≤ (2 / Real.sqrt 3) / (1 + tmin) := by
    have hrhs0 : 0 ≤ (2 / Real.sqrt 3) / (1 + tmin) := by positivity
    have hlhs0 : 0 ≤ e / (a + b) := by positivity
    nlinarith
  have hab_pos : 0 < a + b := by linarith
  have h1tm : 0 < 1 + tmin := by linarith
  have h1 : e * (1 + tmin) ≤ (2 / Real.sqrt 3) * (a + b) := by
    rw [div_le_div_iff₀ hab_pos h1tm] at he_div
    linarith
  have h2 : 1 + c + 1 / Real.sqrt 3 ≤ 1 + tmin := by dsimp only [tmin]; linarith
  have hmul : e * (1 + c + 1 / Real.sqrt 3) ≤ e * (1 + tmin) :=
    mul_le_mul_of_nonneg_left h2 he0
  linarith

/-- Irreducible single-edge bound: `e * (1 + cos θ + 1/√3) ≤ (2 / √3) * (r1 + r2)`. -/
private lemma irreducible_edge_bound {r1 r2 θ e : ℝ}
    (hr1 : 0 < r1) (hr2 : 0 < r2) (he0 : 0 ≤ e)
    (he2 : e ^ 2 = r1 ^ 2 + r2 ^ 2 - 2 * r1 * r2 * Real.cos θ)
    (hirr1 : (4 / 3 : ℝ) * r1 ^ 2 < e ^ 2)
    (hirr2 : (4 / 3 : ℝ) * r2 ^ 2 < e ^ 2) :
    e * (1 + Real.cos θ + 1 / Real.sqrt 3) ≤ (2 / Real.sqrt 3) * (r1 + r2) := by
  have hc_lt : Real.cos θ < 1 / 3 := cos_lt_third_of_irreducible hr1 hr2 (he2 ▸ hirr1) (he2 ▸ hirr2)
  have hc_ge : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  by_cases hle : r1 ≤ r2
  · exact irreducible_edge_bound_ordered hr1 hr2 hle he0 hc_ge hc_lt he2 hirr2
  · push Not at hle
    have h := irreducible_edge_bound_ordered hr2 hr1 (le_of_lt hle) he0 hc_ge hc_lt
      (by linarith) hirr1
    linarith

/- Section 4: Standard Trees on `Fin d` (Path, Star, Leaf Attachment) -/

private noncomputable def edgeSum {d : ℕ} (v : Fin d → E2) (H : SimpleGraph (Fin d)) : ℝ :=
  open Classical in (∑ i : Fin d, ∑ j : Fin d, if H.Adj i j then ‖v i - v j‖ else 0) / 2

private def permGraph {d : ℕ} (σ : Equiv.Perm (Fin d)) (H : SimpleGraph (Fin d)) :
    SimpleGraph (Fin d) :=
  SimpleGraph.comap σ.symm H

private lemma permGraph_isTree {d : ℕ} (σ : Equiv.Perm (Fin d)) {H : SimpleGraph (Fin d)}
    (hH : H.IsTree) : (permGraph σ H).IsTree := by
  let e : permGraph σ H ≃g H :=
    { toEquiv := σ.symm
      map_rel_iff' := fun {_ _} => Iff.rfl }
  exact ⟨e.connected_iff.mpr hH.connected,
    fun v c hc => hH.isAcyclic (c.map e.toHom) (hc.map e.injective)⟩

private lemma edgeSum_permGraph {d : ℕ} (v : Fin d → E2) (σ : Equiv.Perm (Fin d))
    (H : SimpleGraph (Fin d)) :
    edgeSum v (permGraph σ H) = edgeSum (v ∘ σ) H := by
  classical
  unfold edgeSum permGraph
  congr 1
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [SimpleGraph.comap_adj]

/-- Standard path graph `0 — 1 — ... — (d - 1)` on `Fin d`. -/
private def pathGraph (d : ℕ) : SimpleGraph (Fin d) where
  Adj a b := a.1 + 1 = b.1 ∨ b.1 + 1 = a.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> omega⟩

private lemma pathGraph_connected {d : ℕ} (hd : 1 ≤ d) : (pathGraph d).Connected := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  have reach_from_zero : ∀ k (hk : k < d), (pathGraph d).Reachable ⟨0, hd⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hadj : (pathGraph d).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := Or.inl rfl
      exact (ih (by omega)).trans hadj.reachable
  exact (reach_from_zero u.1 u.2).symm.trans (reach_from_zero v.1 v.2)

private lemma pathGraph_isTree {d : ℕ} (hd : 1 ≤ d) : (pathGraph d).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨pathGraph_connected hd, ?_⟩
  let f : Fin (d - 1) → (pathGraph d).edgeSet := fun k =>
    ⟨s(⟨k.1, by omega⟩, ⟨k.1 + 1, by omega⟩), Or.inl rfl⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro a b hab
      have hsym : s((⟨a.1, by omega⟩ : Fin d), ⟨a.1 + 1, by omega⟩) =
          s(⟨b.1, by omega⟩, ⟨b.1 + 1, by omega⟩) := congrArg Subtype.val hab
      rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.ext (congrArg (Fin.val : Fin d → ℕ) h1)
      · have h1v := congrArg (Fin.val : Fin d → ℕ) h1
        have h2v := congrArg (Fin.val : Fin d → ℕ) h2
        dsimp only at h1v h2v
        omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        rcases he with h | h
        · dsimp only at h
          have hu : u.1 < d - 1 := by have := v.2; omega
          refine ⟨⟨u.1, hu⟩, Subtype.ext ?_⟩
          change s((⟨u.1, by omega⟩ : Fin d), ⟨u.1 + 1, by omega⟩) = s(u, v)
          have h1 : (⟨u.1, by omega⟩ : Fin d) = u := Fin.ext rfl
          have h2 : (⟨u.1 + 1, by omega⟩ : Fin d) = v := Fin.ext h
          rw [h1, h2]
        · dsimp only at h
          have hv : v.1 < d - 1 := by have := u.2; omega
          refine ⟨⟨v.1, hv⟩, Subtype.ext ?_⟩
          change s((⟨v.1, by omega⟩ : Fin d), ⟨v.1 + 1, by omega⟩) = s(u, v)
          have h1 : (⟨v.1, by omega⟩ : Fin d) = v := Fin.ext rfl
          have h2 : (⟨v.1 + 1, by omega⟩ : Fin d) = u := Fin.ext h
          rw [h1, h2, Sym2.eq_swap]
  have hcard : Nat.card (pathGraph d).edgeSet = d - 1 := by
    rw [← Nat.card_eq_of_bijective f hbij, Nat.card_fin]
  rw [hcard, Nat.card_fin]
  omega

private lemma edgeSum_pathGraph_succ (m : ℕ) (v : Fin (m + 1) → E2) :
    edgeSum v (pathGraph (m + 1)) =
      ∑ k : Fin m, ‖v k.castSucc - v k.succ‖ := by
  classical
  unfold edgeSum
  have hinner : ∀ i : Fin (m + 1),
      (∑ j : Fin (m + 1), if (pathGraph (m + 1)).Adj i j then ‖v i - v j‖ else 0) =
        (if h : i.1 + 1 < m + 1 then ‖v i - v ⟨i.1 + 1, h⟩‖ else 0) +
        (if h : 0 < i.1 then ‖v i - v ⟨i.1 - 1, by omega⟩‖ else 0) := by
    intro i
    have hsplit : ∀ j : Fin (m + 1),
        (if (pathGraph (m + 1)).Adj i j then ‖v i - v j‖ else 0) =
          (if j.1 = i.1 + 1 then ‖v i - v j‖ else 0) +
          (if i.1 = j.1 + 1 then ‖v i - v j‖ else 0) := by
      intro j
      by_cases h1 : j.1 = i.1 + 1
      · have h2 : i.1 ≠ j.1 + 1 := by omega
        have ha : (pathGraph (m + 1)).Adj i j := Or.inl h1.symm
        rw [if_pos ha, if_pos h1, if_neg h2, add_zero]
      · by_cases h2 : i.1 = j.1 + 1
        · have ha : (pathGraph (m + 1)).Adj i j := Or.inr h2.symm
          rw [if_pos ha, if_neg h1, if_pos h2, zero_add]
        · have ha : ¬ (pathGraph (m + 1)).Adj i j := by rintro (h | h) <;> omega
          rw [if_neg ha, if_neg h1, if_neg h2, add_zero]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · by_cases h : i.1 + 1 < m + 1
      · rw [dif_pos h, Finset.sum_eq_single ⟨i.1 + 1, h⟩]
        · rw [if_pos rfl]
        · intro j _ hne
          rw [if_neg (fun heq => hne (Fin.ext heq))]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · rw [dif_neg h, Finset.sum_eq_zero]
        intro j _
        rw [if_neg (by have := j.2; omega)]
    · by_cases h : 0 < i.1
      · rw [dif_pos h, Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
        · rw [if_pos (show i.1 = i.1 - 1 + 1 by omega)]
        · intro j _ hne
          rw [if_neg (fun heq => hne (Fin.ext (show j.1 = i.1 - 1 by omega)))]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · rw [dif_neg h, Finset.sum_eq_zero]
        intro j _
        rw [if_neg (by omega)]
  simp_rw [hinner, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin (m + 1), if h : i.1 + 1 < m + 1 then ‖v i - v ⟨i.1 + 1, h⟩‖ else 0) =
      ∑ k : Fin m, ‖v k.castSucc - v k.succ‖ := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : k.castSucc.1 + 1 < m + 1 := Nat.succ_lt_succ k.2
    rw [dif_pos hk]
    rfl
  have h2 : (∑ i : Fin (m + 1), if h : 0 < i.1 then ‖v i - v ⟨i.1 - 1, by omega⟩‖ else 0) =
      ∑ k : Fin m, ‖v k.castSucc - v k.succ‖ := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : 0 < k.succ.1 := Nat.succ_pos k.1
    rw [dif_pos hk]
    have hprev : (⟨k.succ.1 - 1, by have := k.2; omega⟩ : Fin (m + 1)) = k.castSucc :=
      Fin.ext (by simp)
    rw [hprev, norm_sub_rev]
  rw [h1, h2]
  ring

/-- Star graph centered at `c : Fin d`. -/
private def starGraph {d : ℕ} (c : Fin d) : SimpleGraph (Fin d) where
  Adj x y := (x = c ∧ y ≠ c) ∨ (y = c ∧ x ≠ c)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩

private lemma starGraph_isTree {d : ℕ} (c : Fin d) : (starGraph c).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hconn : (starGraph c).Connected := by
    have : Nonempty (Fin d) := ⟨c⟩
    refine SimpleGraph.Connected.mk fun u v => ?_
    have hu : (starGraph c).Reachable u c := by
      by_cases h : u = c
      · subst h; exact SimpleGraph.Reachable.refl _
      · exact (SimpleGraph.Adj.reachable (Or.inr ⟨rfl, h⟩))
    have hv : (starGraph c).Reachable c v := by
      by_cases h : v = c
      · subst h; exact SimpleGraph.Reachable.refl _
      · exact (SimpleGraph.Adj.reachable (Or.inl ⟨rfl, h⟩))
    exact hu.trans hv
  refine ⟨hconn, ?_⟩
  let f : {x : Fin d // x ≠ c} → (starGraph c).edgeSet := fun x =>
    ⟨s(c, x.1), Or.inl ⟨rfl, x.2⟩⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro a b hab
      have hsym : s(c, a.1) = s(c, b.1) := congrArg Subtype.val hab
      rcases Sym2.eq_iff.mp hsym with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Subtype.ext h2
      · exact absurd h1.symm b.2
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        rcases he with ⟨rfl, hne⟩ | ⟨rfl, hne⟩
        · exact ⟨⟨v, hne⟩, Subtype.ext rfl⟩
        · exact ⟨⟨u, hne⟩, Subtype.ext Sym2.eq_swap⟩
  have hcard : Nat.card (starGraph c).edgeSet = Nat.card {x : Fin d // x ≠ c} :=
    (Nat.card_eq_of_bijective f hbij).symm
  have hsub : Nat.card {x : Fin d // x ≠ c} = d - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_unique]
  rw [hcard, hsub, Nat.card_fin]
  have hd : 0 < d := Fin.pos c
  omega

private lemma edgeSum_starGraph {d : ℕ} (v : Fin d → E2) (c : Fin d) :
    edgeSum v (starGraph c) = ∑ j : Fin d, ‖v j - v c‖ := by
  classical
  unfold edgeSum
  have hrow : ∀ i : Fin d,
      (∑ j : Fin d, if (starGraph c).Adj i j then ‖v i - v j‖ else 0) =
        if i = c then ∑ j : Fin d, ‖v j - v c‖ else ‖v i - v c‖ := by
    intro i
    by_cases hic : i = c
    · subst hic
      rw [if_pos rfl]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp [starGraph]
      · have ha : (starGraph i).Adj i j := Or.inl ⟨rfl, hj⟩
        rw [if_pos ha, norm_sub_rev]
    · rw [if_neg hic, Finset.sum_eq_single c]
      · have ha : (starGraph c).Adj i c := Or.inr ⟨rfl, hic⟩
        rw [if_pos ha]
      · intro j _ hjc
        have hna : ¬ (starGraph c).Adj i j := by
          rintro (⟨h, _⟩ | ⟨h, _⟩)
          · exact hic h
          · exact hjc h
        rw [if_neg hna]
      · intro habs; exact absurd (Finset.mem_univ _) habs
  simp_rw [hrow]
  have hsum : (∑ i : Fin d, if i = c then ∑ j : Fin d, ‖v j - v c‖ else ‖v i - v c‖) =
      (∑ j : Fin d, ‖v j - v c‖) + (∑ i : Fin d, ‖v i - v c‖) := by
    have hsplit : ∀ i : Fin d,
        (if i = c then ∑ j : Fin d, ‖v j - v c‖ else ‖v i - v c‖) =
          (if i = c then ∑ j : Fin d, ‖v j - v c‖ else 0) + ‖v i - v c‖ := by
      intro i
      by_cases hic : i = c
      · subst hic; simp
      · simp [hic]
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp
  rw [hsum]
  ring

/-- Attach a new leaf `j : Fin (m + 1)` to vertex `j.succAbove i0` of a tree `H` on `Fin m`. -/
private def attachLeaf {m : ℕ} (H : SimpleGraph (Fin m)) (j : Fin (m + 1)) (i0 : Fin m) :
    SimpleGraph (Fin (m + 1)) where
  Adj x y :=
    (∃ a b : Fin m, j.succAbove a = x ∧ j.succAbove b = y ∧ H.Adj a b) ∨
    (x = j ∧ y = j.succAbove i0) ∨ (y = j ∧ x = j.succAbove i0)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨a, b, rfl, rfl, hab⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨b, a, rfl, rfl, hab.symm⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨a, b, ha, hb, hab⟩ | ⟨hx, hy⟩ | ⟨hy, hx⟩
    · have : a = b := j.succAbove_right_injective (ha.trans hb.symm)
      subst this
      exact H.loopless.irrefl a hab
    · exact j.succAbove_ne i0 (hy.symm.trans hx)
    · exact j.succAbove_ne i0 (hx.symm.trans hy)⟩

private lemma attachLeaf_isTree {m : ℕ} {H : SimpleGraph (Fin m)} (hH : H.IsTree)
    (j : Fin (m + 1)) (i0 : Fin m) : (attachLeaf H j i0).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hconn : (attachLeaf H j i0).Connected := by
    have : Nonempty (Fin (m + 1)) := ⟨j⟩
    have hlift : ∀ a b : Fin m, (attachLeaf H j i0).Reachable (j.succAbove a) (j.succAbove b) := by
      intro a b
      obtain ⟨w⟩ := hH.connected a b
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons hadj _ ih =>
        exact (SimpleGraph.Adj.reachable (Or.inl ⟨_, _, rfl, rfl, hadj⟩)).trans ih
    have hto : ∀ x : Fin (m + 1), (attachLeaf H j i0).Reachable x (j.succAbove i0) := by
      intro x
      by_cases hxj : x = j
      · subst hxj; exact SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hxj
        exact hlift a i0
    exact SimpleGraph.Connected.mk fun u v => (hto u).trans (hto v).symm
  refine ⟨hconn, ?_⟩
  let g : (H.edgeSet ⊕ Unit) → (attachLeaf H j i0).edgeSet := fun z =>
    match z with
    | Sum.inl ⟨e, he⟩ =>
      ⟨e.map j.succAbove, by
        induction e using Sym2.ind with
        | _ a b => exact Or.inl ⟨a, b, rfl, rfl, he⟩⟩
    | Sum.inr () => ⟨s(j, j.succAbove i0), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have hbij : Function.Bijective g := by
    constructor
    · intro x y hxy
      rcases x with ⟨ex, hex⟩ | ⟨⟩ <;> rcases y with ⟨ey, hey⟩ | ⟨⟩
      · have hmap : ex.map j.succAbove = ey.map j.succAbove := congrArg Subtype.val hxy
        exact congrArg Sum.inl (Subtype.ext (Sym2.map.injective j.succAbove_right_injective hmap))
      · exfalso
        have hEq : ex.map j.succAbove = s(j, j.succAbove i0) := congrArg Subtype.val hxy
        induction ex using Sym2.ind with
        | _ a b =>
          rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact j.succAbove_ne a h1
          · exact j.succAbove_ne b h2
      · exfalso
        have hEq : s(j, j.succAbove i0) = ey.map j.succAbove := congrArg Subtype.val hxy
        induction ey using Sym2.ind with
        | _ a b =>
          rcases Sym2.eq_iff.mp hEq.symm with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact j.succAbove_ne a h1
          · exact j.succAbove_ne b h2
      · rfl
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        rcases he with ⟨a, b, ha, hb, hab⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩
        · refine ⟨Sum.inl ⟨s(a, b), hab⟩, Subtype.ext ?_⟩
          change s(j.succAbove a, j.succAbove b) = s(u, v)
          rw [ha, hb]
        · refine ⟨Sum.inr (), Subtype.ext ?_⟩
          change s(j, j.succAbove i0) = s((u, v).1, (u, v).2)
          rw [hu, hv]
        · refine ⟨Sum.inr (), Subtype.ext ?_⟩
          change s(j, j.succAbove i0) = s((u, v).1, (u, v).2)
          rw [hu, hv, Sym2.eq_swap]
  have hcard : Nat.card (attachLeaf H j i0).edgeSet = Nat.card (H.edgeSet ⊕ Unit) :=
    (Nat.card_eq_of_bijective g hbij).symm
  have hHcard : Nat.card H.edgeSet + 1 = m := by
    have := (SimpleGraph.isTree_iff_connected_and_card.mp hH).2
    simpa [Nat.card_fin] using this
  have hsum : Nat.card (H.edgeSet ⊕ Unit) = Nat.card H.edgeSet + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_punit, Nat.card_eq_fintype_card]
  rw [hcard, hsum, hHcard, Nat.card_fin]

private lemma edgeSum_attachLeaf {m : ℕ} (v : Fin (m + 1) → E2) (H : SimpleGraph (Fin m))
    (j : Fin (m + 1)) (i0 : Fin m) :
    edgeSum v (attachLeaf H j i0) =
      edgeSum (v ∘ j.succAbove) H + ‖v (j.succAbove i0) - v j‖ := by
  classical
  unfold edgeSum
  have hsplit : ∀ x y : Fin (m + 1),
      (if (attachLeaf H j i0).Adj x y then ‖v x - v y‖ else 0) =
        (if ∃ a b : Fin m, j.succAbove a = x ∧ j.succAbove b = y ∧ H.Adj a b then
          ‖v x - v y‖ else 0) +
        (if x = j ∧ y = j.succAbove i0 then ‖v x - v y‖ else 0) +
        (if y = j ∧ x = j.succAbove i0 then ‖v x - v y‖ else 0) := by
    intro x y
    by_cases h1 : ∃ a b : Fin m, j.succAbove a = x ∧ j.succAbove b = y ∧ H.Adj a b
    · rcases h1 with ⟨a, b, rfl, rfl, hab⟩
      have h2 : ¬ (j.succAbove a = j ∧ j.succAbove b = j.succAbove i0) :=
        fun h => j.succAbove_ne a h.1
      have h3 : ¬ (j.succAbove b = j ∧ j.succAbove a = j.succAbove i0) :=
        fun h => j.succAbove_ne b h.1
      have ha : (attachLeaf H j i0).Adj (j.succAbove a) (j.succAbove b) :=
        Or.inl ⟨a, b, rfl, rfl, hab⟩
      rw [if_pos ha, if_pos ⟨a, b, rfl, rfl, hab⟩, if_neg h2, if_neg h3]
      ring
    · by_cases h2 : x = j ∧ y = j.succAbove i0
      · have h3 : ¬ (y = j ∧ x = j.succAbove i0) := fun h => j.succAbove_ne i0 (h2.2.symm.trans h.1)
        have ha : (attachLeaf H j i0).Adj x y := Or.inr (Or.inl h2)
        rw [if_pos ha, if_neg h1, if_pos h2, if_neg h3]
        ring
      · by_cases h3 : y = j ∧ x = j.succAbove i0
        · have ha : (attachLeaf H j i0).Adj x y := Or.inr (Or.inr h3)
          rw [if_pos ha, if_neg h1, if_neg h2, if_pos h3]
          ring
        · have hna : ¬ (attachLeaf H j i0).Adj x y := by
            rintro (ha | hb | hc)
            · exact h1 ha
            · exact h2 hb
            · exact h3 hc
          rw [if_neg hna, if_neg h1, if_neg h2, if_neg h3]
          ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hpart1 :
      (∑ x : Fin (m + 1), ∑ y : Fin (m + 1),
        if ∃ a b : Fin m, j.succAbove a = x ∧ j.succAbove b = y ∧ H.Adj a b then
          ‖v x - v y‖ else 0) =
      ∑ a : Fin m, ∑ b : Fin m, if H.Adj a b then ‖v (j.succAbove a) - v (j.succAbove b)‖ else 0 := by
    rw [Fin.sum_univ_succAbove _ j]
    have hj0 : (∑ y : Fin (m + 1),
        if ∃ a b : Fin m, j.succAbove a = j ∧ j.succAbove b = y ∧ H.Adj a b then
          ‖v j - v y‖ else 0) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [if_neg]
      rintro ⟨a, _, ha, _, _⟩
      exact j.succAbove_ne a ha
    rw [hj0, zero_add]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_succAbove _ j]
    have hj1 : (if ∃ a' b' : Fin m, j.succAbove a' = j.succAbove a ∧ j.succAbove b' = j ∧
        H.Adj a' b' then ‖v (j.succAbove a) - v j‖ else 0) = 0 := by
      rw [if_neg]
      rintro ⟨_, b', _, hb, _⟩
      exact j.succAbove_ne b' hb
    rw [hj1, zero_add]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : H.Adj a b
    · rw [if_pos ⟨a, b, rfl, rfl, hab⟩, if_pos hab]
    · rw [if_neg, if_neg hab]
      rintro ⟨a', b', ha, hb, hab'⟩
      rw [j.succAbove_right_injective ha, j.succAbove_right_injective hb] at hab'
      exact hab hab'
  have hpart2 :
      (∑ x : Fin (m + 1), ∑ y : Fin (m + 1),
        if x = j ∧ y = j.succAbove i0 then ‖v x - v y‖ else 0) =
      ‖v (j.succAbove i0) - v j‖ := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single (j.succAbove i0)]
      · rw [if_pos ⟨rfl, rfl⟩, norm_sub_rev]
      · intro y _ hy; simp [hy]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ => by simp [hx]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hpart3 :
      (∑ x : Fin (m + 1), ∑ y : Fin (m + 1),
        if y = j ∧ x = j.succAbove i0 then ‖v x - v y‖ else 0) =
      ‖v (j.succAbove i0) - v j‖ := by
    rw [Finset.sum_eq_single (j.succAbove i0)]
    · rw [Finset.sum_eq_single j]
      · rw [if_pos ⟨rfl, rfl⟩]
      · intro y _ hy; simp [hy]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ => by simp [hx]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  rw [hpart1, hpart2, hpart3]
  change ((∑ a : Fin m, ∑ b : Fin m,
      if H.Adj a b then ‖v (j.succAbove a) - v (j.succAbove b)‖ else 0) +
      ‖v (j.succAbove i0) - v j‖ + ‖v (j.succAbove i0) - v j‖) / 2 =
    (∑ a : Fin m, ∑ b : Fin m,
      if H.Adj a b then ‖v (j.succAbove a) - v (j.succAbove b)‖ else 0) / 2 +
      ‖v (j.succAbove i0) - v j‖
  ring

/- Section 5: Irreducible `d ∈ {4, 5}` Cyclic-Path Closure & Full Star-to-MST Theorem -/

/-- Weighted average over a cyclic path: if `w_m > 0`, `∑ w_m = 1`, and
`∑ (1 - w_k) e_k ≤ B`, then some `m` satisfies `∑_{k ≠ m} e_k ≤ B`. -/
private lemma exists_omitted_edge_le {d : ℕ} (e w : Fin d → ℝ) (B : ℝ)
    (hw_pos : ∀ k, 0 < w k) (hw_sum : ∑ k : Fin d, w k = 1)
    (hbound : ∑ k : Fin d, (1 - w k) * e k ≤ B) :
    ∃ m : Fin d, (∑ k ∈ Finset.univ.erase m, e k) ≤ B := by
  by_contra h
  push Not at h
  have hlt : ∑ m : Fin d, w m * B <
      ∑ m : Fin d, w m * (∑ k ∈ Finset.univ.erase m, e k) := by
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hw_sum
      norm_num at hw_sum
    exact Finset.sum_lt_sum_of_nonempty hne fun m _ => mul_lt_mul_of_pos_left (h m) (hw_pos m)
  have hlhs : ∑ m : Fin d, w m * B = B := by
    rw [← Finset.sum_mul, hw_sum, one_mul]
  have hrhs : ∑ m : Fin d, w m * (∑ k ∈ Finset.univ.erase m, e k) =
      ∑ k : Fin d, (1 - w k) * e k := by
    calc ∑ m : Fin d, w m * (∑ k ∈ Finset.univ.erase m, e k)
        = ∑ m : Fin d, ∑ k : Fin d, if k ≠ m then w m * e k else 0 := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          congr 1
          ext k
          simp
      _ = ∑ k : Fin d, ∑ m : Fin d, if k ≠ m then w m * e k else 0 := Finset.sum_comm
      _ = ∑ k : Fin d, (1 - w k) * e k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have h1 : (∑ m : Fin d, if k ≠ m then w m * e k else 0) + w k * e k =
              ∑ m : Fin d, w m * e k := by
            have h2 : ∀ m : Fin d,
                w m * e k = (if k ≠ m then w m * e k else 0) +
                  (if m = k then w m * e k else 0) := by
              intro m
              by_cases hmk : m = k
              · subst hmk; simp
              · have : k ≠ m := fun h => hmk h.symm
                simp [this, hmk]
            calc (∑ m : Fin d, if k ≠ m then w m * e k else 0) + w k * e k
                = (∑ m : Fin d, if k ≠ m then w m * e k else 0) +
                    (∑ m : Fin d, if m = k then w m * e k else 0) := by simp
              _ = ∑ m : Fin d, ((if k ≠ m then w m * e k else 0) +
                    (if m = k then w m * e k else 0)) := by rw [Finset.sum_add_distrib]
              _ = ∑ m : Fin d, w m * e k := Finset.sum_congr rfl fun m _ => (h2 m).symm
          have hsum_k : ∑ m : Fin d, w m * e k = e k := by
            rw [← Finset.sum_mul, hw_sum, one_mul]
          linarith
  linarith

/-- Cyclic shift permutation `r ↦ (m + 1 + r) mod d` on `Fin d`. -/
private def cyclicRot {d : ℕ} (hd : 0 < d) (m : Fin d) : Equiv.Perm (Fin d) where
  toFun r := ⟨(m.1 + 1 + r.1) % d, Nat.mod_lt _ hd⟩
  invFun k := ⟨(k.1 + d - (m.1 + 1) % d) % d, Nat.mod_lt _ hd⟩
  left_inv r := by
    ext
    dsimp only
    have hlt : (m.1 + 1) % d < d := Nat.mod_lt _ hd
    have h1 : (m.1 + 1 + r.1) % d + d - (m.1 + 1) % d =
        (m.1 + 1 + r.1) % d + (d - (m.1 + 1) % d) := by omega
    rw [h1, Nat.mod_add_mod]
    have h2 : (m.1 + 1 + r.1 + (d - (m.1 + 1) % d)) % d =
        ((m.1 + 1 + (d - (m.1 + 1) % d)) + r.1) % d := by congr 1; omega
    rw [h2, Nat.add_mod (m.1 + 1 + (d - (m.1 + 1) % d)) r.1]
    have h3 : (m.1 + 1 + (d - (m.1 + 1) % d)) % d = 0 := by
      rw [← Nat.mod_add_mod, show (m.1 + 1) % d + (d - (m.1 + 1) % d) = d by omega, Nat.mod_self]
    rw [h3, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt r.2]
  right_inv k := by
    ext
    dsimp only
    have hlt : (m.1 + 1) % d < d := Nat.mod_lt _ hd
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : m.1 + 1 + (k.1 + d - (m.1 + 1) % d) =
        (m.1 + 1 + (d - (m.1 + 1) % d)) + k.1 := by omega
    rw [h1, Nat.add_mod (m.1 + 1 + (d - (m.1 + 1) % d)) k.1]
    have h2 : (m.1 + 1 + (d - (m.1 + 1) % d)) % d = 0 := by
      rw [← Nat.mod_add_mod, show (m.1 + 1) % d + (d - (m.1 + 1) % d) = d by omega, Nat.mod_self]
    rw [h2, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt k.2]

/-- Edge sum of the cyclic spanning path omitting edge `m` equals `∑_{k ≠ m} ‖v (σ k) - v (σ (nxt k))‖`. -/
private lemma edgeSum_cyclicPath {d : ℕ} (hd : 1 ≤ d) (v : Fin d → E2)
    (σ : Equiv.Perm (Fin d)) (m : Fin d) :
    let nxt : Fin d → Fin d := fun k => ⟨(k.1 + 1) % d, Nat.mod_lt _ (by omega)⟩
    edgeSum v (permGraph ((cyclicRot (by omega) m).trans σ) (pathGraph d)) =
      ∑ k ∈ Finset.univ.erase m, ‖v (σ k) - v (σ (nxt k))‖ := by
  intro nxt
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  let rot := cyclicRot (by omega : 0 < d' + 1) m
  rw [edgeSum_permGraph, edgeSum_pathGraph_succ]
  refine Finset.sum_nbij (fun r : Fin d' => rot r.castSucc) ?_ ?_ ?_ ?_
  · intro r _
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro heq
    have hval : (m.1 + 1 + r.1) % (d' + 1) = m.1 := congrArg Fin.val heq
    have h0 : (m.1 + (r.1 + 1)) % (d' + 1) = m.1 % (d' + 1) := by
      rw [show m.1 + (r.1 + 1) = m.1 + 1 + r.1 by omega, hval, Nat.mod_eq_of_lt m.2]
    have hle : r.1 + 1 < d' + 1 := Nat.succ_lt_succ r.2
    have hm2 : m.1 < d' + 1 := m.2
    by_cases hsum : m.1 + (r.1 + 1) < d' + 1
    · rw [Nat.mod_eq_of_lt hsum, Nat.mod_eq_of_lt hm2] at h0; omega
    · have hsub : m.1 + (r.1 + 1) - (d' + 1) < d' + 1 := by omega
      have hmod2 : (m.1 + (r.1 + 1)) % (d' + 1) = m.1 + (r.1 + 1) - (d' + 1) := by
        rw [← Nat.mod_eq_of_lt hsub, ← Nat.add_mod_right (m.1 + (r.1 + 1) - (d' + 1)) (d' + 1)]
        congr 1; omega
      rw [hmod2, Nat.mod_eq_of_lt hm2] at h0; omega
  · intro r1 _ r2 _ h
    exact Fin.castSucc_injective d' (rot.injective h)
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_erase] at hk
    let r0 := rot.symm k
    have hr0_ne : r0 ≠ Fin.last d' := by
      intro hlast
      apply hk.1
      have : k = rot (Fin.last d') := by rw [← hlast, rot.apply_symm_apply]
      rw [this]
      ext
      change (m.1 + 1 + d') % (d' + 1) = m.1
      rw [show m.1 + 1 + d' = m.1 + (d' + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt m.2]
    have hr0_lt : r0.1 < d' := by
      have := r0.2
      have : r0.1 ≠ d' := fun h => hr0_ne (Fin.ext h)
      omega
    refine ⟨⟨r0.1, hr0_lt⟩, Finset.mem_univ _, ?_⟩
    change rot r0 = k
    exact rot.apply_symm_apply k
  · intro r _
    dsimp only [Function.comp_apply, Equiv.trans_apply]
    congr 1
    have hnxt : nxt (rot r.castSucc) = rot r.succ := by
      ext
      change ((m.1 + 1 + r.1) % (d' + 1) + 1) % (d' + 1) = (m.1 + 1 + (r.1 + 1)) % (d' + 1)
      rw [Nat.mod_add_mod, add_assoc]
    rw [hnxt]

/-- Weighted cyclic-path bound for `d = 4` or `d = 5` given consecutive gaps `θ_k > π/3`. -/
private lemma exists_omitted_edge_four_five {d : ℕ} (hd45 : d = 4 ∨ d = 5)
    (θ edgeLen r : Fin d → ℝ)
    (hθ_gt : ∀ k, Real.pi / 3 < θ k) (hθ_sum : ∑ k : Fin d, θ k = 2 * Real.pi)
    (he0 : ∀ k, 0 ≤ edgeLen k)
    (hedge : ∀ k, edgeLen k * (1 + Real.cos (θ k) + 1 / Real.sqrt 3) ≤
      (2 / Real.sqrt 3) * (r k + r ⟨(k.1 + 1) % d, Nat.mod_lt _ (by omega)⟩)) :
    ∃ m : Fin d, Real.sqrt 3 / 2 * (∑ k ∈ Finset.univ.erase m, edgeLen k) ≤ ∑ k : Fin d, r k := by
  have hd_pos : 0 < d := by omega
  have hsqrt3 := sqrt_three_pos
  let nxt : Fin d → Fin d := fun k => ⟨(k.1 + 1) % d, Nat.mod_lt _ hd_pos⟩
  have hsum_nxt : ∑ k : Fin d, r (nxt k) = ∑ k : Fin d, r k := by
    let eNxt : Equiv.Perm (Fin d) := cyclicRot hd_pos ⟨0, hd_pos⟩
    have heq : ∀ k : Fin d, nxt k = eNxt k := fun k => by
      ext; change (k.1 + 1) % d = (0 + 1 + k.1) % d; congr 1; omega
    simp_rw [heq]
    exact Equiv.sum_comp eNxt r
  have hθ_upper : ∀ k : Fin d, θ k < 2 * Real.pi - ((d - 1 : ℕ) : ℝ) * (Real.pi / 3) := by
    intro k
    have hcard_er : (Finset.univ.erase k).card = d - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
    have hrest : ((d - 1 : ℕ) : ℝ) * (Real.pi / 3) < ∑ j ∈ Finset.univ.erase k, θ j := by
      have hconst : ((d - 1 : ℕ) : ℝ) * (Real.pi / 3) =
          ∑ _j ∈ Finset.univ.erase k, Real.pi / 3 := by
        rw [Finset.sum_const, hcard_er, nsmul_eq_mul]
      rw [hconst]
      have hne : (Finset.univ.erase k).Nonempty := by rw [← Finset.card_pos, hcard_er]; omega
      exact Finset.sum_lt_sum_of_nonempty hne fun j _ => hθ_gt j
    have hadd := Finset.add_sum_erase Finset.univ θ (Finset.mem_univ k)
    linarith
  have hgoal : ∃ m : Fin d, (∑ k ∈ Finset.univ.erase m, edgeLen k) ≤
      (2 / Real.sqrt 3) * ∑ k : Fin d, r k := by
    rcases hd45 with hd4' | hd5'
    · let w : Fin d → ℝ := fun k => 3 * θ k / (2 * Real.pi) - 1 / 2
      have hw_pos : ∀ k, 0 < w k := fun k => by
        dsimp only [w]
        have h := hθ_gt k
        have hpi := Real.pi_pos
        have : 1 / 2 < 3 * θ k / (2 * Real.pi) := by
          rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
        linarith
      have hw_sum : ∑ k : Fin d, w k = 1 := by
        dsimp only [w]
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, hθ_sum,
          Finset.sum_const, Finset.card_fin, hd4', nsmul_eq_mul]
        have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        field_simp
        norm_num
      have hweighted : ∑ k : Fin d, (1 - w k) * edgeLen k ≤
          (2 / Real.sqrt 3) * ∑ k : Fin d, r k := by
        have hterm : ∀ k : Fin d, (1 - w k) * edgeLen k ≤
            (1 / Real.sqrt 3) * (r k + r (nxt k)) := by
          intro k
          have hhi : θ k ≤ Real.pi := by
            have h := hθ_upper k; rw [hd4'] at h; norm_num at h; linarith
          have htrig := trig_bound_four (le_of_lt (hθ_gt k)) hhi
          have h1mw : 2 * (1 - w k) ≤ 1 + Real.cos (θ k) + 1 / Real.sqrt 3 := by
            dsimp only [w]
            have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
            have : 2 * (1 - (3 * θ k / (2 * Real.pi) - 1 / 2)) = 3 - 3 * θ k / Real.pi := by
              field_simp; ring
            linarith
          have hstep := hedge k
          have hhalf : 2 * ((1 / Real.sqrt 3) * (r k + r (nxt k))) =
              (2 / Real.sqrt 3) * (r k + r (nxt k)) := by ring
          nlinarith [he0 k]
        calc ∑ k : Fin d, (1 - w k) * edgeLen k
            ≤ ∑ k : Fin d, (1 / Real.sqrt 3) * (r k + r (nxt k)) :=
              Finset.sum_le_sum fun k _ => hterm k
          _ = (1 / Real.sqrt 3) * ((∑ k : Fin d, r k) + ∑ k : Fin d, r (nxt k)) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib]
          _ = (2 / Real.sqrt 3) * ∑ k : Fin d, r k := by rw [hsum_nxt]; ring
      exact exists_omitted_edge_le edgeLen w _ hw_pos hw_sum hweighted
    · let w : Fin d → ℝ := fun k => 3 * θ k / Real.pi - 1
      have hw_pos : ∀ k, 0 < w k := fun k => by
        dsimp only [w]
        have h := hθ_gt k
        have : 1 < 3 * θ k / Real.pi := by rw [one_lt_div Real.pi_pos]; linarith
        linarith
      have hw_sum : ∑ k : Fin d, w k = 1 := by
        dsimp only [w]
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, hθ_sum,
          Finset.sum_const, Finset.card_fin, hd5', nsmul_eq_mul]
        have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        field_simp; ring
      have hweighted : ∑ k : Fin d, (1 - w k) * edgeLen k ≤
          (2 / Real.sqrt 3) * ∑ k : Fin d, r k := by
        have hterm : ∀ k : Fin d, (1 - w k) * edgeLen k ≤
            (1 / Real.sqrt 3) * (r k + r (nxt k)) := by
          intro k
          have hhi : θ k ≤ 2 * Real.pi / 3 := by
            have h := hθ_upper k; rw [hd5'] at h; norm_num at h; linarith
          have htrig := trig_bound_five (le_of_lt (hθ_gt k)) hhi
          have h1mw : 2 * (1 - w k) ≤ 1 + Real.cos (θ k) + 1 / Real.sqrt 3 := by
            dsimp only [w]
            have : 2 * (1 - (3 * θ k / Real.pi - 1)) = 4 - 6 * θ k / Real.pi := by ring
            linarith
          have hstep := hedge k
          have hhalf : 2 * ((1 / Real.sqrt 3) * (r k + r (nxt k))) =
              (2 / Real.sqrt 3) * (r k + r (nxt k)) := by ring
          nlinarith [he0 k]
        calc ∑ k : Fin d, (1 - w k) * edgeLen k
            ≤ ∑ k : Fin d, (1 / Real.sqrt 3) * (r k + r (nxt k)) :=
              Finset.sum_le_sum fun k _ => hterm k
          _ = (1 / Real.sqrt 3) * ((∑ k : Fin d, r k) + ∑ k : Fin d, r (nxt k)) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib]
          _ = (2 / Real.sqrt 3) * ∑ k : Fin d, r k := by rw [hsum_nxt]; ring
      exact exists_omitted_edge_le edgeLen w _ hw_pos hw_sum hweighted
  rcases hgoal with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  have hmul : Real.sqrt 3 / 2 * (2 / Real.sqrt 3) = 1 := by
    have hne : Real.sqrt 3 ≠ 0 := ne_of_gt hsqrt3
    field_simp
  calc Real.sqrt 3 / 2 * (∑ k ∈ Finset.univ.erase m, edgeLen k)
      ≤ Real.sqrt 3 / 2 * ((2 / Real.sqrt 3) * ∑ k : Fin d, r k) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
    _ = ∑ k : Fin d, r k := by rw [← mul_assoc, hmul, one_mul]

/-- Irreducible nonzero vectors with `4 ≤ d` have a cyclic spanning path meeting the bound. -/
private lemma star_mst_irreducible {d : ℕ} (hd4 : 4 ≤ d) (v : Fin d → E2)
    (hne0 : ∀ i, v i ≠ 0)
    (hirr : ∀ i j : Fin d, i ≠ j → ‖v j‖ < Real.sqrt 3 / 2 * ‖v i - v j‖) :
    ∃ H : SimpleGraph (Fin d), H.IsTree ∧ Real.sqrt 3 / 2 * edgeSum v H ≤ ∑ i, ‖v i‖ := by
  have hd_pos : 0 < d := by omega
  have h3 := sq_sqrt_three
  have hirr_sq : ∀ i j : Fin d, i ≠ j → (4 / 3 : ℝ) * ‖v j‖ ^ 2 < ‖v i - v j‖ ^ 2 := by
    intro i j hij
    have h := hirr i j hij
    have hsq : ‖v j‖ ^ 2 < (Real.sqrt 3 / 2 * ‖v i - v j‖) ^ 2 := by
      nlinarith [norm_nonneg (v j)]
    rw [mul_pow, div_pow, h3] at hsq
    linarith
  let α : Fin d → ℝ := fun i => (toComplex (v i)).arg
  have hcos_lt : ∀ i j : Fin d, i ≠ j → Real.cos (α j - α i) < 1 / 3 := by
    intro i j hij
    have hni : 0 < ‖v i‖ := norm_pos_iff.mpr (hne0 i)
    have hnj : 0 < ‖v j‖ := norm_pos_iff.mpr (hne0 j)
    have hnorm := norm_sub_sq_cos_arg (hne0 i) (hne0 j)
    have h1 := hirr_sq j i hij.symm
    have h2 := hirr_sq i j hij
    rw [norm_sub_rev] at h1
    exact cos_lt_third_of_irreducible hni hnj (hnorm ▸ h1) (hnorm ▸ h2)
  have hα_inj : Function.Injective α := by
    intro i j hij
    by_contra hne
    have h := hcos_lt i j hne
    rw [hij, sub_self, Real.cos_zero] at h
    linarith
  let S : Finset ℝ := Finset.univ.image α
  have hScard : S.card = d := by
    rw [Finset.card_image_of_injective _ hα_inj, Finset.card_fin]
  let eS : Fin d ≃o S := S.orderIsoOfFin hScard
  let eα : Fin d ≃ S := Equiv.ofBijective (fun i => ⟨α i, Finset.mem_image_of_mem α (Finset.mem_univ i)⟩)
    ⟨fun i j h => hα_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨i, rfl⟩⟩
  let σ : Equiv.Perm (Fin d) := eS.toEquiv.trans eα.symm
  have hσα : ∀ k : Fin d, α (σ k) = (eS k).1 := fun k =>
    congrArg Subtype.val (eα.apply_symm_apply (eS k))
  have hmono : StrictMono (fun k : Fin d => α (σ k)) := fun a b hab => by
    dsimp only
    rw [hσα a, hσα b]
    exact eS.strictMono hab
  let nxt : Fin d → Fin d := fun k => ⟨(k.1 + 1) % d, Nat.mod_lt _ hd_pos⟩
  let θ : Fin d → ℝ := fun k =>
    if hk : k.1 + 1 < d then α (σ ⟨k.1 + 1, hk⟩) - α (σ k)
    else α (σ ⟨0, hd_pos⟩) + 2 * Real.pi - α (σ k)
  have hθ_pos : ∀ k : Fin d, 0 < θ k := by
    intro k
    dsimp only [θ]
    split_ifs with hk
    · have : α (σ k) < α (σ ⟨k.1 + 1, hk⟩) := hmono (show k < ⟨k.1 + 1, hk⟩ by
        simp [Fin.lt_def])
      linarith
    · have hmem0 := Complex.arg_mem_Ioc (toComplex (v (σ ⟨0, hd_pos⟩)))
      have hmemk := Complex.arg_mem_Ioc (toComplex (v (σ k)))
      linarith [hmem0.1, hmemk.2]
  have hθ_cos : ∀ k : Fin d, Real.cos (θ k) = Real.cos (α (σ (nxt k)) - α (σ k)) := by
    intro k
    dsimp only [θ, nxt]
    split_ifs with hk
    · simp [Nat.mod_eq_of_lt hk]
    · have hlast : k.1 + 1 = d := by omega
      simp only [hlast, Nat.mod_self]
      have hrew : α (σ ⟨0, hd_pos⟩) + 2 * Real.pi - α (σ k) =
          (α (σ ⟨0, hd_pos⟩) - α (σ k)) + 2 * Real.pi := by ring
      rw [hrew, Real.cos_add_two_pi]
  have hnxt_ne : ∀ k : Fin d, σ k ≠ σ (nxt k) := by
    intro k heq
    have h2 : (k.1 + 1) % d = k.1 := congrArg Fin.val (σ.injective heq).symm
    by_cases hk : k.1 + 1 < d
    · rw [Nat.mod_eq_of_lt hk] at h2; omega
    · have hlast : k.1 + 1 = d := by omega
      rw [hlast, Nat.mod_self] at h2; omega
  have hθ_cos_lt : ∀ k : Fin d, Real.cos (θ k) < 1 / 3 := fun k => by
    rw [hθ_cos k]
    exact hcos_lt (σ k) (σ (nxt k)) (hnxt_ne k)
  have hθ_sum : ∑ k : Fin d, θ k = 2 * Real.pi := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have hpart : ∀ j : ℕ, (hj : j ≤ m) →
        ∑ k ∈ Finset.univ.filter (fun x : Fin (m + 1) => x.1 < j), θ k =
          α (σ ⟨j, by omega⟩) - α (σ ⟨0, by omega⟩) := by
      intro j
      induction j with
      | zero =>
        intro _
        have : Finset.univ.filter (fun x : Fin (m + 1) => x.1 < 0) = ∅ := by ext x; simp
        rw [this, Finset.sum_empty, sub_self]
      | succ j ih =>
        intro hj
        let xj : Fin (m + 1) := ⟨j, by omega⟩
        have hfilt : Finset.univ.filter (fun x : Fin (m + 1) => x.1 < j + 1) =
            insert xj (Finset.univ.filter (fun x : Fin (m + 1) => x.1 < j)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, xj]
          omega
        have hnotmem : xj ∉ Finset.univ.filter (fun x : Fin (m + 1) => x.1 < j) := by simp [xj]
        rw [hfilt, Finset.sum_insert hnotmem, ih (by omega)]
        have hθxj : θ xj = α (σ ⟨j + 1, by omega⟩) - α (σ xj) := by
          dsimp only [θ, xj]; rw [dif_pos (by omega)]
        rw [hθxj]; ring
    let xm : Fin (m + 1) := ⟨m, by omega⟩
    have huniv : (Finset.univ : Finset (Fin (m + 1))) =
        insert xm (Finset.univ.filter (fun x : Fin (m + 1) => x.1 < m)) := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
        Fin.ext_iff, xm]
      omega
    have hnotmem : xm ∉ Finset.univ.filter (fun x : Fin (m + 1) => x.1 < m) := by simp [xm]
    rw [huniv, Finset.sum_insert hnotmem, hpart m le_rfl]
    have hθxm : θ xm = α (σ ⟨0, by omega⟩) + 2 * Real.pi - α (σ xm) := by
      dsimp only [θ, xm]; rw [dif_neg (by omega)]
    rw [hθxm]; ring
  have hθ_gt_pi3 : ∀ k : Fin d, Real.pi / 3 < θ k := by
    intro k
    by_contra hle
    push Not at hle
    have hcos_ge : 1 / 2 ≤ Real.cos (θ k) := by
      rw [← Real.cos_pi_div_three]
      exact Real.antitoneOn_cos ⟨le_of_lt (hθ_pos k), by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hle
    linarith [hθ_cos_lt k]
  have hd_lt_6 : d < 6 := by
    by_contra h6
    push Not at h6
    have hlow : (d : ℝ) * (Real.pi / 3) < ∑ k : Fin d, θ k := by
      have hsum_const : (d : ℝ) * (Real.pi / 3) = ∑ _k : Fin d, Real.pi / 3 := by
        simp [Finset.sum_const]
      rw [hsum_const]
      exact Finset.sum_lt_sum_of_nonempty
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd_pos⟩⟩) (fun k _ => hθ_gt_pi3 k)
    have h6r : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h6
    nlinarith [Real.pi_pos]
  let edgeLen : Fin d → ℝ := fun k => ‖v (σ k) - v (σ (nxt k))‖
  have hedge_bound : ∀ k : Fin d,
      edgeLen k * (1 + Real.cos (θ k) + 1 / Real.sqrt 3) ≤
        (2 / Real.sqrt 3) * (‖v (σ k)‖ + ‖v (σ (nxt k))‖) := by
    intro k
    have hsq : edgeLen k ^ 2 = ‖v (σ k)‖ ^ 2 + ‖v (σ (nxt k))‖ ^ 2 -
        2 * ‖v (σ k)‖ * ‖v (σ (nxt k))‖ * Real.cos (θ k) := by
      rw [hθ_cos k]
      exact norm_sub_sq_cos_arg (hne0 (σ k)) (hne0 (σ (nxt k)))
    have h1 := hirr_sq (σ (nxt k)) (σ k) (hnxt_ne k).symm
    have h2 := hirr_sq (σ k) (σ (nxt k)) (hnxt_ne k)
    rw [norm_sub_rev] at h1
    exact irreducible_edge_bound (norm_pos_iff.mpr (hne0 (σ k)))
      (norm_pos_iff.mpr (hne0 (σ (nxt k)))) (norm_nonneg _) hsq h1 h2
  obtain ⟨m, hm⟩ := exists_omitted_edge_four_five (by omega : d = 4 ∨ d = 5)
    θ edgeLen (fun k => ‖v (σ k)‖) hθ_gt_pi3 hθ_sum (fun _ => norm_nonneg _) hedge_bound
  refine ⟨permGraph ((cyclicRot hd_pos m).trans σ) (pathGraph d),
    permGraph_isTree _ (pathGraph_isTree (by omega)), ?_⟩
  rw [edgeSum_cyclicPath (by omega) v σ m]
  calc Real.sqrt 3 / 2 * (∑ k ∈ Finset.univ.erase m, edgeLen k)
      ≤ ∑ k : Fin d, ‖v (σ k)‖ := hm
    _ = ∑ i : Fin d, ‖v i‖ := Equiv.sum_comp σ (fun i => ‖v i‖)

/-- Main Star-to-MST Theorem: any `d ≥ 1` vectors in `ℝ²` have a spanning tree `H` on `Fin d`
satisfying `(√3 / 2) * edgeSum v H ≤ ∑ i, ‖v i‖`. -/
private theorem star_mst_le :
    ∀ d : ℕ, 1 ≤ d → ∀ v : Fin d → E2,
      ∃ H : SimpleGraph (Fin d), H.IsTree ∧ Real.sqrt 3 / 2 * edgeSum v H ≤ ∑ i, ‖v i‖ := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd v
    by_cases hd1 : d = 1
    · subst hd1
      refine ⟨⊥, SimpleGraph.IsTree.of_subsingleton, ?_⟩
      have h0 : edgeSum v (⊥ : SimpleGraph (Fin 1)) = 0 := by simp [edgeSum]
      rw [h0, mul_zero]
      exact Finset.sum_nonneg fun i _ => norm_nonneg (v i)
    · by_cases hd2 : d = 2
      · subst hd2
        refine ⟨pathGraph 2, pathGraph_isTree (by omega), ?_⟩
        rw [edgeSum_pathGraph_succ 1 v, Fin.sum_univ_one, Fin.sum_univ_two]
        simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one]
        have htri : ‖v 0 - v 1‖ ≤ ‖v 0‖ + ‖v 1‖ := norm_sub_le (v 0) (v 1)
        have hle1 := sqrt_three_div_two_le_one
        have hnn : 0 ≤ ‖v 0 - v 1‖ := norm_nonneg _
        nlinarith
      · by_cases hd3 : d = 3
        · subst hd3
          let d01 := ‖v 0 - v 1‖
          let d12 := ‖v 1 - v 2‖
          let d02 := ‖v 0 - v 2‖
          have hcase : ∃ σ : Equiv.Perm (Fin 3),
              ‖v (σ 0) - v (σ 1)‖ ≤ ‖v (σ 0) - v (σ 2)‖ ∧
              ‖v (σ 2) - v (σ 1)‖ ≤ ‖v (σ 0) - v (σ 2)‖ := by
            by_cases h1 : d01 ≤ d02 ∧ d12 ≤ d02
            · refine ⟨Equiv.refl _, h1.1, ?_⟩
              simpa [d12, norm_sub_rev] using h1.2
            · by_cases h2 : d02 ≤ d01 ∧ d12 ≤ d01
              · refine ⟨Equiv.swap 1 2, ?_, ?_⟩
                · have hs0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
                  have hs1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
                  have hs2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
                  rw [hs0, hs1, hs2]; exact h2.1
                · have hs0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
                  have hs1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
                  have hs2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
                  rw [hs0, hs1, hs2]; exact h2.2
              · refine ⟨Equiv.swap 0 1, ?_, ?_⟩
                · have hs0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
                  have hs1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
                  have hs2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
                  rw [hs0, hs1, hs2, norm_sub_rev (v 1) (v 0)]
                  by_contra hlt; push Not at hlt
                  by_cases h02 : d02 ≤ d01
                  · exact h2 ⟨h02, le_of_lt hlt⟩
                  · push Not at h02
                    exact h1 ⟨le_of_lt h02, le_trans (le_of_lt hlt) (le_of_lt h02)⟩
                · have hs0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
                  have hs1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
                  have hs2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
                  rw [hs0, hs1, hs2, norm_sub_rev (v 2) (v 0)]
                  by_contra hlt; push Not at hlt
                  by_cases h01 : d01 ≤ d02
                  · exact h1 ⟨h01, le_of_lt hlt⟩
                  · push Not at h01
                    exact h2 ⟨le_of_lt h01, le_trans (le_of_lt hlt) (le_of_lt h01)⟩
          rcases hcase with ⟨σ, h01, h21⟩
          refine ⟨permGraph σ (pathGraph 3), permGraph_isTree σ (pathGraph_isTree (by omega)), ?_⟩
          rw [edgeSum_permGraph, edgeSum_pathGraph_succ 2 (v ∘ σ), Fin.sum_univ_two]
          simp only [Function.comp_apply, Fin.castSucc_zero, Fin.succ_zero_eq_one,
            Fin.castSucc_one, Fin.succ_one_eq_two]
          have hbound := three_point_bound_ordered (v (σ 0)) (v (σ 1)) (v (σ 2)) h01 h21
          have hsum3 : ‖v (σ 0)‖ + ‖v (σ 1)‖ + ‖v (σ 2)‖ = ∑ i : Fin 3, ‖v i‖ := by
            rw [← Equiv.sum_comp σ (fun i => ‖v i‖), Fin.sum_univ_three]
          rw [norm_sub_rev (v (σ 1)) (v (σ 2))]
          linarith
        · have hd4 : 4 ≤ d := by omega
          by_cases hzero : ∃ c : Fin d, v c = 0
          · rcases hzero with ⟨c, hc⟩
            refine ⟨starGraph c, starGraph_isTree c, ?_⟩
            rw [edgeSum_starGraph]
            simp only [hc, sub_zero]
            have hnn : 0 ≤ ∑ j : Fin d, ‖v j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
            nlinarith [sqrt_three_div_two_le_one]
          · push Not at hzero
            by_cases hred : ∃ i j : Fin d, i ≠ j ∧ Real.sqrt 3 / 2 * ‖v i - v j‖ ≤ ‖v j‖
            · rcases hred with ⟨i, j, hij, hle⟩
              obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
              obtain ⟨i0, hi0⟩ := Fin.exists_succAbove_eq hij
              obtain ⟨H', hH'tree, hH'len⟩ := ih m (by omega) (by omega) (v ∘ j.succAbove)
              refine ⟨attachLeaf H' j i0, attachLeaf_isTree hH'tree j i0, ?_⟩
              rw [edgeSum_attachLeaf, hi0]
              have hsum : ∑ k : Fin (m + 1), ‖v k‖ = ‖v j‖ + ∑ a : Fin m, ‖v (j.succAbove a)‖ :=
                Fin.sum_univ_succAbove (fun k => ‖v k‖) j
              rw [hsum]
              simp only [Function.comp_apply] at hH'len
              linarith
            · push Not at hred
              exact star_mst_irreducible hd4 v hzero hred

/- Section 6: Graph Surgery Removing One Steiner Vertex -/

/-- Removing a single Steiner vertex `s ∈ Q \ P` from a tree `T` on `Q` and reconnecting its
neighbors `N ⊆ P` with a tree `H` yields a spanning tree `M` on `P` with exact length accounting. -/
private lemma single_steiner_surgery
    (P Q : Finset E2) (hP : 2 ≤ P.card) (hPQ : P ⊆ Q) (hcard : Q.card = P.card + 1)
    (T : SimpleGraph Q) (hT : T.IsTree) :
    ∃ M : SimpleGraph P, M.IsTree ∧
      Real.sqrt 3 / 2 * treeLength P M ≤ treeLength Q T := by
  classical
  have hsdiff_card : (Q \ P).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPQ]; omega
  obtain ⟨s, hsdiff⟩ := Finset.card_eq_one.mp hsdiff_card
  have hs_mem : s ∈ Q \ P := hsdiff ▸ Finset.mem_singleton_self s
  have hsQ : s ∈ Q := (Finset.mem_sdiff.mp hs_mem).1
  have hsP : s ∉ P := (Finset.mem_sdiff.mp hs_mem).2
  let sQ : Q := ⟨s, hsQ⟩
  let incl : P → Q := fun p => ⟨p.1, hPQ p.2⟩
  have hincl_inj : Function.Injective incl :=
    fun _ _ h => Subtype.ext (congrArg (Subtype.val : Q → E2) h)
  have hincl_ne : ∀ p : P, incl p ≠ sQ := fun p h => by
    have hval : p.1 = s := congrArg (Subtype.val : Q → E2) h
    exact hsP (hval ▸ p.2)
  have hQ_eq : ∀ q : Q, q = sQ ∨ ∃ p : P, incl p = q := by
    intro q
    by_cases hqP : q.1 ∈ P
    · exact Or.inr ⟨⟨q.1, hqP⟩, Subtype.ext rfl⟩
    · left
      have hmem : q.1 ∈ Q \ P := Finset.mem_sdiff.mpr ⟨q.2, hqP⟩
      rw [hsdiff, Finset.mem_singleton] at hmem
      exact Subtype.ext hmem
  let N : Finset P := Finset.univ.filter (fun p : P => T.Adj sQ (incl p))
  have hN_nonempty : N.Nonempty := by
    have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p0, hp0⟩ := hPne
    obtain ⟨w⟩ := hT.connected sQ (incl ⟨p0, hp0⟩)
    have hne : sQ ≠ incl ⟨p0, hp0⟩ := (hincl_ne ⟨p0, hp0⟩).symm
    generalize hq : incl ⟨p0, hp0⟩ = q at w hne
    cases w with
    | nil => exact absurd rfl hne
    | @cons _ v _ hadj _ =>
      rcases hQ_eq v with rfl | ⟨p, rfl⟩
      · exact absurd hadj (T.loopless.irrefl sQ)
      · exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hadj⟩⟩
  let eN : Fin N.card ≃ N := (Fintype.equivFinOfCardEq (Fintype.card_coe N)).symm
  let vN : Fin N.card → E2 := fun i => (eN i).1.1 - s
  have hNpos : 1 ≤ N.card := Finset.card_pos.mpr hN_nonempty
  obtain ⟨H0, hH0tree, hH0len⟩ := star_mst_le N.card hNpos vN
  let H : SimpleGraph N := SimpleGraph.comap eN.symm H0
  have hHtree : H.IsTree := by
    let iso : H ≃g H0 :=
      { toEquiv := eN.symm
        map_rel_iff' := fun {_ _} => Iff.rfl }
    exact ⟨iso.connected_iff.mpr hH0tree.connected,
      fun v c hc => hH0tree.isAcyclic (c.map iso.toHom) (hc.map iso.injective)⟩
  let M : SimpleGraph P :=
    { Adj := fun x y => T.Adj (incl x) (incl y) ∨
        ∃ (hx : x ∈ N) (hy : y ∈ N), H.Adj ⟨x, hx⟩ ⟨y, hy⟩
      symm := ⟨fun _ _ h => by
        rcases h with h1 | ⟨hx, hy, h2⟩
        · exact Or.inl h1.symm
        · exact Or.inr ⟨hy, hx, h2.symm⟩⟩
      loopless := ⟨fun _ h => by
        rcases h with h1 | ⟨_, _, h2⟩
        · exact T.loopless.irrefl _ h1
        · exact H.loopless.irrefl _ h2⟩ }
  have hdisj : ∀ x y : P, T.Adj (incl x) (incl y) →
      ¬ ∃ (hx : x ∈ N) (hy : y ∈ N), H.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
    rintro x y hxy ⟨hx, hy, _⟩
    have hxs : T.Adj sQ (incl x) := (Finset.mem_filter.mp hx).2
    have hys : T.Adj (incl y) sQ := ((Finset.mem_filter.mp hy).2).symm
    let cyc : T.Walk sQ sQ :=
      SimpleGraph.Walk.cons hxs (SimpleGraph.Walk.cons hxy (SimpleGraph.Walk.cons hys .nil))
    have hcyc : cyc.IsCycle := by
      refine SimpleGraph.Walk.IsCycle.mk (SimpleGraph.Walk.IsCircuit.mk ?_ ?_) ?_
      · refine SimpleGraph.Walk.IsTrail.mk ?_
        simp only [cyc, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
          not_false_eq_true, and_true]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro heq
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hincl_ne x h1.symm
          · exact hincl_ne y h1.symm
        · intro heq
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hincl_ne y h1.symm
          · have hxy_eq : x = y := hincl_inj h2
            subst hxy_eq
            exact T.loopless.irrefl _ hxy
        · intro heq
          rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hincl_ne y h2
          · exact hincl_ne x h1
      · simp [cyc]
      · simp only [cyc, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨fun h => T.loopless.irrefl _ (h ▸ hxy), hincl_ne x⟩, hincl_ne y⟩
    exact hT.isAcyclic cyc hcyc
  have hM_conn : M.Connected := by
    have : Nonempty P := by
      obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
      exact ⟨⟨p0, hp0⟩⟩
    have hlift_avoid : ∀ (qx qy : Q) (w : T.Walk qx qy) (x y : P),
        incl x = qx → incl y = qy → sQ ∉ w.support → M.Reachable x y := by
      intro qx qy w
      induction w with
      | nil =>
        intro x y hx hy _
        have : x = y := hincl_inj (hx.trans hy.symm)
        subst this
        exact SimpleGraph.Reachable.refl x
      | @cons u v z hadj rest ih =>
        intro x y hx hy h_avoid
        have hv_ne : v ≠ sQ := fun hvs => by
          apply h_avoid
          rw [SimpleGraph.Walk.support_cons, List.mem_cons]
          exact Or.inr (hvs ▸ rest.start_mem_support)
        rcases hQ_eq v with rfl | ⟨p, rfl⟩
        · exact absurd rfl hv_ne
        · have hrest_avoid : sQ ∉ rest.support := fun hmem => h_avoid (by simp [hmem])
          have hstep : M.Adj x p := Or.inl (hx.symm ▸ hadj)
          exact hstep.reachable.trans (ih p y rfl hy hrest_avoid)
    have hbridge : ∀ (a b : N), M.Reachable a.1 b.1 := by
      intro a b
      obtain ⟨w⟩ := hHtree.connected a b
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u v _ hadj _ ih =>
        have hstep : M.Adj u.1 v.1 := Or.inr ⟨u.2, v.2, hadj⟩
        exact hstep.reachable.trans ih
    refine SimpleGraph.Connected.mk fun x y => ?_
    obtain ⟨w0⟩ := hT.connected (incl x) (incl y)
    let w := w0.toPath.1
    have hw_path : w.IsPath := w0.toPath.2
    by_cases hs_in : sQ ∈ w.support
    · let w1 := w.takeUntil sQ hs_in
      let w2 := w.dropUntil sQ hs_in
      have hreach_to_N : ∀ (q1 q2 : Q) (p : T.Walk q1 q2) (u : P),
          incl u = q1 → q2 = sQ → p.IsPath → ∃ a : N, M.Reachable u a.1 := by
        intro q1 q2 p
        induction p with
        | nil =>
          intro u hu hq2 _; exact absurd (hu.trans hq2) (hincl_ne u)
        | @cons q1 q2 q3 hadj rest ih =>
          intro u hu hq3 hp
          rcases hQ_eq q2 with rfl | ⟨u', rfl⟩
          · exact ⟨⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, (hu.symm ▸ hadj).symm⟩⟩,
              SimpleGraph.Reachable.refl u⟩
          · have hrest_path : rest.IsPath := by
              have hnodup := hp.support_nodup
              rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
              exact SimpleGraph.Walk.IsPath.mk' hnodup.2
            obtain ⟨a, ha⟩ := ih u' rfl hq3 hrest_path
            exact ⟨a, (SimpleGraph.Adj.reachable (Or.inl (hu.symm ▸ hadj))).trans ha⟩
      have hw1_path : w1.IsPath := hw_path.takeUntil hs_in
      have hw2_path : w2.reverse.IsPath := (hw_path.dropUntil hs_in).reverse
      obtain ⟨a, ha⟩ := hreach_to_N (incl x) sQ w1 x rfl rfl hw1_path
      obtain ⟨b, hb⟩ := hreach_to_N (incl y) sQ w2.reverse y rfl rfl hw2_path
      exact ha.trans ((hbridge a b).trans hb.symm)
    · exact hlift_avoid (incl x) (incl y) w x y rfl rfl hs_in
  have hM_tree : M.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hM_conn, ?_⟩
    let TP : SimpleGraph P := SimpleGraph.comap incl T
    let gT : (TP.edgeSet ⊕ N) → T.edgeSet := fun z =>
      match z with
      | Sum.inl ⟨e, he⟩ =>
        ⟨e.map incl, by
          induction e using Sym2.ind with
          | _ a b => exact he⟩
      | Sum.inr a => ⟨s(sQ, incl a.1), (Finset.mem_filter.mp a.2).2⟩
    have hgT_bij : Function.Bijective gT := by
      constructor
      · intro x y hxy
        rcases x with ⟨ex, hex⟩ | a <;> rcases y with ⟨ey, hey⟩ | b
        · have hmap : ex.map incl = ey.map incl := congrArg Subtype.val hxy
          exact congrArg Sum.inl (Subtype.ext (Sym2.map.injective hincl_inj hmap))
        · exfalso
          have hEq : ex.map incl = s(sQ, incl b.1) := congrArg Subtype.val hxy
          induction ex using Sym2.ind with
          | _ u v =>
            rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hincl_ne u h1
            · exact hincl_ne v h2
        · exfalso
          have hEq : s(sQ, incl a.1) = ey.map incl := congrArg Subtype.val hxy
          induction ey using Sym2.ind with
          | _ u v =>
            rcases Sym2.eq_iff.mp hEq.symm with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hincl_ne u h1
            · exact hincl_ne v h2
        · have hEq : s(sQ, incl a.1) = s(sQ, incl b.1) := congrArg Subtype.val hxy
          rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact congrArg Sum.inr (Subtype.ext (hincl_inj h2))
          · exact absurd h1.symm (hincl_ne b.1)
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v =>
          rcases hQ_eq u with rfl | ⟨pu, rfl⟩
          · rcases hQ_eq v with rfl | ⟨pv, rfl⟩
            · exact absurd he (T.loopless.irrefl sQ)
            · exact ⟨Sum.inr ⟨pv, Finset.mem_filter.mpr ⟨Finset.mem_univ pv, he⟩⟩, Subtype.ext rfl⟩
          · rcases hQ_eq v with rfl | ⟨pv, rfl⟩
            · exact ⟨Sum.inr ⟨pu, Finset.mem_filter.mpr ⟨Finset.mem_univ pu, he.symm⟩⟩,
                Subtype.ext Sym2.eq_swap⟩
            · exact ⟨Sum.inl ⟨s(pu, pv), he⟩, Subtype.ext rfl⟩
    let gM : (TP.edgeSet ⊕ H.edgeSet) → M.edgeSet := fun z =>
      match z with
      | Sum.inl ⟨e, he⟩ =>
        ⟨e, by
          induction e using Sym2.ind with
          | _ a b => exact Or.inl he⟩
      | Sum.inr ⟨e, he⟩ =>
        ⟨e.map Subtype.val, by
          induction e using Sym2.ind with
          | _ a b => exact Or.inr ⟨a.2, b.2, he⟩⟩
    have hgM_bij : Function.Bijective gM := by
      constructor
      · intro x y hxy
        rcases x with ⟨ex, hex⟩ | ⟨ex, hex⟩ <;> rcases y with ⟨ey, hey⟩ | ⟨ey, hey⟩
        · exact congrArg Sum.inl (Subtype.ext (congrArg (Subtype.val : M.edgeSet → Sym2 P) hxy))
        · exfalso
          have hEq : ex = ey.map Subtype.val := congrArg Subtype.val hxy
          induction ey using Sym2.ind with
          | _ a b =>
            rw [hEq] at hex
            exact hdisj a.1 b.1 hex ⟨a.2, b.2, hey⟩
        · exfalso
          have hEq : ex.map Subtype.val = ey := congrArg Subtype.val hxy
          induction ex using Sym2.ind with
          | _ a b =>
            rw [← hEq] at hey
            exact hdisj a.1 b.1 hey ⟨a.2, b.2, hex⟩
        · have hmap : ex.map Subtype.val = ey.map Subtype.val := congrArg Subtype.val hxy
          exact congrArg Sum.inr (Subtype.ext (Sym2.map.injective Subtype.val_injective hmap))
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b =>
          rcases he with h1 | ⟨ha, hb, h2⟩
          · exact ⟨Sum.inl ⟨s(a, b), h1⟩, Subtype.ext rfl⟩
          · exact ⟨Sum.inr ⟨s(⟨a, ha⟩, ⟨b, hb⟩), h2⟩, Subtype.ext rfl⟩
    have hTcard : Nat.card T.edgeSet = Nat.card TP.edgeSet + N.card := by
      rw [← Nat.card_eq_of_bijective gT hgT_bij, Nat.card_eq_fintype_card, Fintype.card_sum,
        Nat.card_eq_fintype_card, Fintype.card_coe]
    have hMcard : Nat.card M.edgeSet = Nat.card TP.edgeSet + Nat.card H.edgeSet := by
      rw [← Nat.card_eq_of_bijective gM hgM_bij, Nat.card_eq_fintype_card, Fintype.card_sum,
        Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hT_eq : Nat.card T.edgeSet + 1 = Q.card := by
      have := (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
      simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using this
    have hH_eq : Nat.card H.edgeSet + 1 = N.card := by
      have := (SimpleGraph.isTree_iff_connected_and_card.mp hHtree).2
      simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using this
    have hP_eq : Nat.card P = P.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [hMcard, hP_eq]
    omega
  let TP : SimpleGraph P := SimpleGraph.comap incl T
  have hlenM : treeLength P M = treeLength P TP + edgeSum vN H0 := by
    unfold treeLength edgeSum
    have hMsum : (∑ x : P, ∑ y : P, if M.Adj x y then dist x.1 y.1 else 0) =
        (∑ x : P, ∑ y : P, if TP.Adj x y then dist x.1 y.1 else 0) +
        (∑ x : P, ∑ y : P,
          if ∃ (hx : x ∈ N) (hy : y ∈ N), H.Adj ⟨x, hx⟩ ⟨y, hy⟩ then dist x.1 y.1 else 0) := by
      have hMsplit : ∀ x y : P,
          (if M.Adj x y then dist x.1 y.1 else 0) =
            (if TP.Adj x y then dist x.1 y.1 else 0) +
            (if ∃ (hx : x ∈ N) (hy : y ∈ N), H.Adj ⟨x, hx⟩ ⟨y, hy⟩ then dist x.1 y.1 else 0) := by
        intro x y
        by_cases h1 : TP.Adj x y
        · have h2 : ¬ ∃ (hx : x ∈ N) (hy : y ∈ N), H.Adj ⟨x, hx⟩ ⟨y, hy⟩ := hdisj x y h1
          have hM : M.Adj x y := Or.inl h1
          rw [if_pos hM, if_pos h1, if_neg h2, add_zero]
        · by_cases h2 : ∃ (hx : x ∈ N) (hy : y ∈ N), H.Adj ⟨x, hx⟩ ⟨y, hy⟩
          · have hM : M.Adj x y := Or.inr h2
            rw [if_pos hM, if_neg h1, if_pos h2, zero_add]
          · have hM : ¬ M.Adj x y := by rintro (ha | hb); exact h1 ha; exact h2 hb
            rw [if_neg hM, if_neg h1, if_neg h2, add_zero]
      calc (∑ x : P, ∑ y : P, if M.Adj x y then dist x.1 y.1 else 0)
          = ∑ x : P, ∑ y : P, ((if TP.Adj x y then dist x.1 y.1 else 0) +
              (if ∃ (hx : x ∈ N) (hy : y ∈ N), H.Adj ⟨x, hx⟩ ⟨y, hy⟩ then dist x.1 y.1 else 0)) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hMsplit x y
        _ = _ := by simp_rw [Finset.sum_add_distrib]
    have hHsum : (∑ x : P, ∑ y : P,
        if ∃ (hx : x ∈ N) (hy : y ∈ N), H.Adj ⟨x, hx⟩ ⟨y, hy⟩ then dist x.1 y.1 else 0) =
        ∑ i : Fin N.card, ∑ j : Fin N.card, if H0.Adj i j then ‖vN i - vN j‖ else 0 := by
      have hsum_dite : ∀ (f : ∀ x : P, x ∈ N → ℝ),
          (∑ x : P, if hx : x ∈ N then f x hx else 0) = ∑ a : N, f a.1 a.2 := by
        intro f
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : P => x ∈ N)]
        have hzero : (∑ x ∈ Finset.univ.filter (fun x : P => x ∉ N),
            if hx : x ∈ N then f x hx else 0) = 0 :=
          Finset.sum_eq_zero fun x hx => dif_neg (Finset.mem_filter.mp hx).2
        rw [hzero, add_zero]
        refine (Finset.sum_nbij (fun a : N => a.1) ?_ ?_ ?_ ?_).symm
        · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ a.1, a.2⟩
        · intro a _ b _ h; exact Subtype.ext h
        · intro x hx
          have hxN : x ∈ N := (Finset.mem_filter.mp hx).2
          exact ⟨⟨x, hxN⟩, Finset.mem_univ _, rfl⟩
        · intro a _; exact (dif_pos a.2).symm
      have hH1 : (∑ x : P, ∑ y : P,
          if ∃ (hx : x ∈ N) (hy : y ∈ N), H.Adj ⟨x, hx⟩ ⟨y, hy⟩ then dist x.1 y.1 else 0) =
          ∑ a : N, ∑ b : N, if H.Adj a b then dist a.1.1 b.1.1 else 0 := by
        have h1 : ∀ x : P, (∑ y : P,
            if ∃ (hx : x ∈ N) (hy : y ∈ N), H.Adj ⟨x, hx⟩ ⟨y, hy⟩ then dist x.1 y.1 else 0) =
            if hx : x ∈ N then ∑ b : N, if H.Adj ⟨x, hx⟩ b then dist x.1 b.1.1 else 0 else 0 := by
          intro x
          by_cases hx : x ∈ N
          · rw [dif_pos hx, ← hsum_dite (fun y hy => if H.Adj ⟨x, hx⟩ ⟨y, hy⟩ then dist x.1 y.1 else 0)]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hy : y ∈ N
            · rw [dif_pos hy]
              by_cases hA : H.Adj ⟨x, hx⟩ ⟨y, hy⟩
              · rw [if_pos ⟨hx, hy, hA⟩, if_pos hA]
              · rw [if_neg (by rintro ⟨_, _, h⟩; exact hA h), if_neg hA]
            · rw [dif_neg hy, if_neg (by rintro ⟨_, h, _⟩; exact hy h)]
          · rw [dif_neg hx]
            exact Finset.sum_eq_zero fun y _ => if_neg (by rintro ⟨h, _, _⟩; exact hx h)
        simp_rw [h1]
        exact hsum_dite (fun x hx => ∑ b : N, if H.Adj ⟨x, hx⟩ b then dist x.1 b.1.1 else 0)
      rw [hH1, ← Equiv.sum_comp eN]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Equiv.sum_comp eN]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hadj : H.Adj (eN i) (eN j) ↔ H0.Adj i j := by
        change H0.Adj (eN.symm (eN i)) (eN.symm (eN j)) ↔ H0.Adj i j
        rw [eN.symm_apply_apply, eN.symm_apply_apply]
      have hdist : dist (eN i).1.1 (eN j).1.1 = ‖vN i - vN j‖ := by
        rw [dist_eq_norm]
        congr 1
        dsimp only [vN]
        abel
      by_cases hij : H0.Adj i j
      · rw [if_pos (hadj.mpr hij), if_pos hij, hdist]
      · rw [if_neg (mt hadj.mp hij), if_neg hij]
    have hcomb : (∑ x : P, ∑ y : P, if M.Adj x y then dist x.1 y.1 else 0) / 2 =
        (∑ x : P, ∑ y : P, if TP.Adj x y then dist x.1 y.1 else 0) / 2 +
        (∑ i : Fin N.card, ∑ j : Fin N.card, if H0.Adj i j then ‖vN i - vN j‖ else 0) / 2 := by
      rw [hMsum, hHsum, add_div]
    convert hcomb
  have hlenT : treeLength Q T = treeLength P TP + ∑ i : Fin N.card, ‖vN i‖ := by
    unfold treeLength
    let eQ : (P ⊕ Unit) ≃ Q :=
      { toFun := fun z => match z with | Sum.inl p => incl p | Sum.inr () => sQ
        invFun := fun q => if h : q.1 ∈ P then Sum.inl ⟨q.1, h⟩ else Sum.inr ()
        left_inv := fun z => by
          rcases z with p | ⟨⟩
          · simp [incl, p.2]
          · simp [sQ, hsP]
        right_inv := fun q => by
          dsimp only
          split_ifs with h
          · exact Subtype.ext rfl
          · rcases hQ_eq q with rfl | ⟨p, rfl⟩
            · rfl
            · exact absurd p.2 h }
    have hsumQ : (∑ u : Q, ∑ v : Q, if T.Adj u v then dist u.1 v.1 else 0) =
        (∑ x : P, ∑ y : P, if TP.Adj x y then dist x.1 y.1 else 0) +
        2 * (∑ i : Fin N.card, ‖vN i‖) := by
      rw [← Equiv.sum_comp eQ]
      simp_rw [← Equiv.sum_comp eQ]
      rw [Fintype.sum_sum_type]
      simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
      have hunit1 : ∀ f : Unit → ℝ, ∑ u : Unit, f u = f () := fun f => Fintype.sum_unique f
      simp_rw [hunit1]
      have hs0 : (if T.Adj (eQ (Sum.inr ())) (eQ (Sum.inr ())) then
          dist (eQ (Sum.inr ())).1 (eQ (Sum.inr ())).1 else 0) = 0 := by
        rw [if_neg (T.loopless.irrefl _)]
      rw [hs0, add_zero]
      have hTP_eq : (∑ x : P, ∑ y : P,
          if T.Adj (eQ (Sum.inl x)) (eQ (Sum.inl y)) then
            dist (eQ (Sum.inl x)).1 (eQ (Sum.inl y)).1 else 0) =
          ∑ x : P, ∑ y : P, if TP.Adj x y then dist x.1 y.1 else 0 := rfl
      have hstar1 : (∑ x : P,
          if T.Adj (eQ (Sum.inl x)) (eQ (Sum.inr ())) then
            dist (eQ (Sum.inl x)).1 (eQ (Sum.inr ())).1 else 0) =
          ∑ i : Fin N.card, ‖vN i‖ := by
        rw [show (∑ i : Fin N.card, ‖vN i‖) = ∑ a : N, ‖a.1.1 - s‖ from
          Equiv.sum_comp eN (fun a : N => ‖a.1.1 - s‖)]
        rw [← Finset.sum_subtype N (fun _ => Iff.rfl) (fun x : P => ‖x.1 - s‖)]
        have hfilt : (Finset.univ.filter fun x : P => x ∈ N) = N := by ext x; simp
        rw [← hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hmem : x ∈ N ↔ T.Adj (incl x) sQ := by
          simp [N, SimpleGraph.adj_comm]
        change (if T.Adj (incl x) sQ then dist x.1 s else 0) = if x ∈ N then ‖x.1 - s‖ else 0
        by_cases hx : x ∈ N
        · rw [if_pos (hmem.mp hx), if_pos hx, dist_eq_norm]
        · rw [if_neg (fun h => hx (hmem.mpr h)), if_neg hx]
      have hstar2 : (∑ y : P,
          if T.Adj (eQ (Sum.inr ())) (eQ (Sum.inl y)) then
            dist (eQ (Sum.inr ())).1 (eQ (Sum.inl y)).1 else 0) =
          ∑ i : Fin N.card, ‖vN i‖ := by
        rw [← hstar1]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [eQ, Equiv.coe_fn_mk, SimpleGraph.adj_comm, dist_comm]
      rw [hTP_eq, hstar1, hstar2]
      ring
    have hcomb : (∑ u : Q, ∑ v : Q, if T.Adj u v then dist u.1 v.1 else 0) / 2 =
        (∑ x : P, ∑ y : P, if TP.Adj x y then dist x.1 y.1 else 0) / 2 +
        ∑ i : Fin N.card, ‖vN i‖ := by
      rw [hsumQ]; ring
    convert hcomb
  have hTP_nn : 0 ≤ treeLength P TP := by
    unfold treeLength
    apply div_nonneg _ (by norm_num)
    refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
    split_ifs
    · exact dist_nonneg
    · exact le_rfl
  refine ⟨M, hM_tree, ?_⟩
  rw [hlenM, hlenT, mul_add]
  nlinarith [sqrt_three_div_two_le_one]

end GilbertPollakSingleSteinerH1

theorem OMA.solution : OMA.R_wp_gilbert_pollak_conjecture_R1_H2_R1.H1 := by
  intro P hP8 Q hPQ hcard T hT
  exact GilbertPollakSingleSteinerH1.single_steiner_surgery P Q (by omega) hPQ hcard T hT
