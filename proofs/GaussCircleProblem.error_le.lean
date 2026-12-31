import FormalConjectures.Wikipedia.GaussCircleProblem
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/- Based on @Vigants (#193109), @philipsaint (#639) and prior contributors.
Gauss unit-square argument. Let F x = (floor (x0 + 1/2), floor (x1 + 1/2)) send a point of the plane to its
nearest lattice point; every x is within distance 1 of it. The fibres of F are unit squares (volume 1 via the
volume-preserving map to Fin 2 -> R and Int.floor_eq_iff), so the volume of the preimage under F of the lattice
point set S equals S.encard (tsum_measure_preimage_singleton, ENNReal.tsum_set_one). That preimage lies between
the closed balls of radius r - 1 and r + 1, whose volumes are pi (r -+ 1)^2; this forces S finite and gives
|N r - pi r^2| <= 2 pi r + pi <= 2 sqrt 2 pi r for r >= 2.
A single reverse triangle inequality controls both inclusions.
-/

open Filter Real MeasureTheory Metric Set
open scoped EuclideanGeometry

open ENNReal in
theorem OMA.solution : type_of% @GaussCircleProblem.error_le := by
  filter_upwards [eventually_ge_atTop 2] with r hr
  let v (p : ℤ × ℤ) : ℝ² := !₂[↑p.1, ↑p.2]
  let F (x : ℝ²) : ℤ × ℤ := (⌊x 0 + 1 / 2⌋, ⌊x 1 + 1 / 2⌋)
  let S := {p | v p ∈ closedBall (0 : ℝ²) r}
  have hd (x : ℝ²) := abs_sub_le_iff.mp ((abs_dist_sub_le x (v (F x)) 0).trans
    (c := 1) (by
      simp [EuclideanSpace.dist_eq, v, F, Real.dist_eq, -one_div, ← round_eq]
      nlinarith [abs_le.mp (abs_sub_round (x 0)), abs_le.mp (abs_sub_round (x 1))]))
  have hv (p : ℤ × ℤ) : volume (F ⁻¹' {p}) = 1 := by
    let I (a : ℤ) := (· + 1 / 2) ⁻¹' Ico (a : ℝ) (a + 1)
    convert (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage_equiv
      (univ.pi ![I p.1, I p.2]) using 2
    · ext
      simp [F, I, Prod.ext_iff, Fin.forall_fin_two, Int.floor_eq_iff, lt_sub_iff_add_lt, MeasurableEquiv.coe_toLp_symm]
    · simp [I, volume_pi_pi]
  have hU : volume (F ⁻¹' S) ≤ volume (closedBall (0 : ℝ²) (r + 1)) :=
    measure_mono fun x (hx : dist (v (F x)) 0 ≤ r) =>
      mem_closedBall.2 (by linarith [hd x])
  have hL : volume (closedBall (0 : ℝ²) (r - 1)) ≤ volume (F ⁻¹' S) :=
    measure_mono fun x hx => show dist (v (F x)) 0 ≤ r by
      linarith [hd x, mem_closedBall.1 hx]
  rw [← tsum_measure_preimage_singleton S.to_countable fun p _ => (by fun_prop : Measurable F) (measurableSet_singleton p)] at hU hL
  simp only [hv, ENNReal.tsum_set_one, EuclideanSpace.volume_closedBall_fin_two] at hU hL
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ENat.toENNReal_ne_top.1 (ne_top_of_le_ne_top (by finiteness) hU))
  rw [← hn, ENat.toENNReal_coe, ← ofReal_pow (by linarith), ← ofReal_mul (by positivity),
    ← ofReal_natCast, ofReal_le_ofReal_iff (by positivity)] at hU hL
  have hk : 2 * r + 1 ≤ 2 * √2 * r := by
    nlinarith [show (1.4 : ℝ) ≤ √2 from le_sqrt_of_sq_le (by norm_num)]
  change |(S.ncard : ℝ) - π * r ^ 2| ≤ _
  rw [Set.ncard_def, ← hn, ENat.toNat_natCast, abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hk pi_pos.le]
