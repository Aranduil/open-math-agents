import OMAStatements.S_mo_298252
import Mathlib

open OMA.S_mo_298252

private lemma abs_walk_le (f : Site → ℝ) (k : ℕ) (x : Site) :
    |walk f k x| ≤ walk (fun y => |f y|) k x := by
  induction k generalizing x with
  | zero =>
    cases x
    rfl
  | succ k ih =>
    obtain ⟨a, b⟩ := x
    simp only [walk, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith [
      abs_add_le (walk f k (a + 1, b)) (walk f k (a - 1, b)),
      abs_add_le (walk f k (a + 1, b) + walk f k (a - 1, b)) (walk f k (a, b + 1)),
      abs_add_le (walk f k (a + 1, b) + walk f k (a - 1, b) + walk f k (a, b + 1))
        (walk f k (a, b - 1)),
      ih (a + 1, b), ih (a - 1, b), ih (a, b + 1), ih (a, b - 1)]

private lemma walk_le_const (g : Site → ℝ) {C : ℝ} (hC : ∀ y, g y ≤ C)
    (k : ℕ) (x : Site) : walk g k x ≤ C := by
  induction k generalizing x with
  | zero =>
    cases x
    exact hC _
  | succ k ih =>
    obtain ⟨a, b⟩ := x
    rw [walk]
    linarith [ih (a + 1, b), ih (a - 1, b), ih (a, b + 1), ih (a, b - 1)]

private lemma analytic_mean_of_summable (f : Site → ℝ) (x : Site) (R : NNReal) (z : ℂ)
    (hz : ‖z‖ < (R : ℝ))
    (hR : Summable (fun k : ℕ => walk (fun y => |f y|) k x / k.factorial * (R : ℝ) ^ k)) :
    AnalyticAt ℂ (mean f x) z := by
  let c (k : ℕ) : ℂ := ((walk f k x / k.factorial : ℝ) : ℂ)
  let p := FormalMultilinearSeries.ofScalars ℂ c
  -- The walk applied to absolute values majorizes the power series at radius R.
  have hr : (R : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_summable (r := R)
      (hR.of_nonneg_of_le (fun k => by positivity) fun k => ?_)
    change ‖FormalMultilinearSeries.ofScalars ℂ c k‖ * (R : ℝ) ^ k ≤ _
    rw [FormalMultilinearSeries.ofScalars_norm]
    simp only [c, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k.factorial)]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (abs_walk_le f k x) (Nat.cast_nonneg _))
      (pow_nonneg R.coe_nonneg _)
  have hp : AnalyticAt ℂ p.sum z := by
    apply p.analyticOnNhd z
    rw [Metric.mem_eball, edist_zero_right]
    exact (ENNReal.coe_lt_coe.mpr (show ‖z‖₊ < R from hz)).trans_le hr
  have hexp : AnalyticAt ℂ (fun w : ℂ => Complex.exp (-w)) z := by
    fun_prop
  change AnalyticAt ℂ (FormalMultilinearSeries.ofScalarsSum c) z at hp
  rw [FormalMultilinearSeries.ofScalarsSum_eq_tsum] at hp
  have hmean : AnalyticAt ℂ
      ((fun w : ℂ => Complex.exp (-w)) * (fun w : ℂ => ∑' k, c k * w ^ k)) z :=
    hexp.mul (by simpa only [smul_eq_mul] using hp)
  exact hmean

theorem OMA.solution : type_of% @OMA.S_mo_298252.main := by
  refine ⟨analytic_mean_of_summable, ?_⟩
  intro f h x z
  obtain ⟨C, hC⟩ := h
  let R : NNReal := ‖z‖₊ + 1
  apply analytic_mean_of_summable f x R z
  · change ‖z‖ < ‖z‖ + 1
    linarith
  -- A uniform bound on the initial data gives an exponential majorant at every radius.
  refine ((Real.summable_pow_div_factorial (R : ℝ)).mul_left C).of_nonneg_of_le
    (fun k => ?_) (fun k => ?_)
  · exact mul_nonneg (div_nonneg ((abs_nonneg _).trans (abs_walk_le f k x))
      (Nat.cast_nonneg _)) (pow_nonneg R.coe_nonneg _)
  · calc
      _ ≤ C / (k.factorial : ℝ) * (R : ℝ) ^ k := by
        gcongr
        exact walk_le_const _ hC k x
      _ = C * ((R : ℝ) ^ k / (k.factorial : ℝ)) := by ring
