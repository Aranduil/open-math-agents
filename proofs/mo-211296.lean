import OMAStatements.S_mo_211296
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

open OMA.S_mo_211296

namespace OMA.P_mo_211296

lemma half_angle (x : ℝ) : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  have h := Real.cos_two_mul_eq_one_sub (x := x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  linarith

lemma distance_formula (t s : ℝ) :
    dist3 (F t s) (G t s) =
      Real.sqrt ((Real.sin t * (1 - Real.cos s)) ^ 2 +
        (Real.sin s * (1 - Real.cos t)) ^ 2) := by
  unfold dist3 normSq3 F G
  congr 1
  dsimp
  ring

lemma component_bound (t s : ℝ) :
    |Real.sin t * (1 - Real.cos s)| ≤ |t| * (|s| ^ 2 / 2) := by
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one s))]
  apply mul_le_mul Real.abs_sin_le_abs
  · rw [sq_abs, half_angle]
    nlinarith [Real.sin_sq_le_sq (x := s / 2)]
  · exact sub_nonneg.mpr (Real.cos_le_one s)
  · exact abs_nonneg t

lemma cubic_bound (t s : ℝ) :
    dist3 (F t s) (G t s) ≤ (1 / 2 : ℝ) * |s * t| * (|s| + |t|) := by
  rw [distance_formula]
  let a := Real.sin t * (1 - Real.cos s)
  let b := Real.sin s * (1 - Real.cos t)
  calc
    Real.sqrt (a ^ 2 + b ^ 2) ≤ |a| + |b| := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [add_sq, sq_abs, sq_abs]
      nlinarith [mul_nonneg (abs_nonneg a) (abs_nonneg b)]
    _ ≤ |t| * (|s| ^ 2 / 2) + |s| * (|t| ^ 2 / 2) :=
      add_le_add (component_bound t s) (component_bound s t)
    _ = _ := by rw [abs_mul]; ring

lemma diagonal_limit :
    Filter.Tendsto (fun x : ℝ => dist3 (F x x) (G x x) / x ^ 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / Real.sqrt 2)) := by
  let q : ℝ → ℝ := fun x => Real.sinc x * Real.sinc (x / 2) ^ 2 / 2
  have hc : Continuous (fun x => Real.sqrt (q x ^ 2 + q x ^ 2)) := by
    dsimp [q]
    fun_prop
  have hv : Real.sqrt (q 0 ^ 2 + q 0 ^ 2) = 1 / Real.sqrt 2 := by
    simp only [q, zero_div, Real.sinc_zero]
    rw [show (1 * 1 ^ 2 / 2 : ℝ) ^ 2 + (1 * 1 ^ 2 / 2) ^ 2 = 1 / 2 by norm_num,
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
  have ht := (hc.tendsto (0 : ℝ)).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  rw [hv] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have hq : q x = Real.sin x * (1 - Real.cos x) / x ^ 3 := by
    dsimp [q]
    rw [Real.sinc_of_ne_zero hx.ne', Real.sinc_of_ne_zero (by positivity : x / 2 ≠ 0),
      half_angle]
    field_simp [hx.ne'] <;> ring
  rw [hq, distance_formula]
  set a := Real.sin x * (1 - Real.cos x)
  rw [div_pow, ← add_div, Real.sqrt_div (by positivity),
    Real.sqrt_sq (by positivity : 0 ≤ x ^ 3)]

end OMA.P_mo_211296

open OMA.P_mo_211296

theorem OMA.solution : type_of% @OMA.S_mo_211296.main := by
  refine ⟨?_, ?_, ?_, distance_formula, cubic_bound, diagonal_limit⟩
  · intro t s
    constructor
    · change (Real.sin t * Real.cos s) ^ 2 + Real.sin s ^ 2 +
          (Real.cos t * Real.cos s) ^ 2 = 1
      calc
        _ = (Real.sin t ^ 2 + Real.cos t ^ 2) * Real.cos s ^ 2 + Real.sin s ^ 2 := by ring
        _ = 1 := by rw [Real.sin_sq_add_cos_sq, one_mul, add_comm, Real.sin_sq_add_cos_sq]
    · change Real.sin t ^ 2 + (Real.sin s * Real.cos t) ^ 2 +
          (Real.cos t * Real.cos s) ^ 2 = 1
      calc
        _ = Real.sin t ^ 2 + Real.cos t ^ 2 * (Real.sin s ^ 2 + Real.cos s ^ 2) := by ring
        _ = 1 := by rw [Real.sin_sq_add_cos_sq, mul_one, Real.sin_sq_add_cos_sq]
  · intro t
    simp [F, G]
  · intro s
    simp [F, G]
