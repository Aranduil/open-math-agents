import OMAStatements.S_mo_133561_c2
import Mathlib

/-! Proof of mo-133561-c2. With `e i` the difference of the two entries of part `i`, the form on
unit vectors perpendicular to `1` is `4m + 5 Σ e² - 2 (Σ e)²`, and `Σ e² ≤ 2`. -/

namespace OMA.P_mo_133561_c2
open OMA.S_mo_133561_c2 Finset

lemma row {m : ℕ} (x : V m → ℝ) (i : Fin m) (s : Bool) :
    ∑ v, weights m (i, s) v * x v = 5 * x (i, !s) + 4 * ∑ j, x (j, s) - 4 * x (i, s) := by
  have : ∀ v, weights m (i, s) v * x v = (if i = v.1 then (if s = v.2 then -4 else 5) * x v else 0)
      + (if s = v.2 then 4 * x v else 0) := by
    intro v; unfold weights; split_ifs <;> ring
  cases s <;> simp [this, Fintype.sum_prod_type_right, sum_add_distrib, mul_sum] <;> ring

/-- The decomposition of the Laplacian form on unit vectors. -/
lemma decomp {m : ℕ} (x : V m → ℝ) (hx : unit x) :
    quad (weights m) x = 4 * m + 5 * ∑ i, (x (i, false) - x (i, true)) ^ 2
        - 2 * (∑ i, (x (i, false) - x (i, true))) ^ 2 ∧
      ∑ i, (x (i, false) + x (i, true)) ^ 2 + ∑ i, (x (i, false) - x (i, true)) ^ 2 = 2 := by
  obtain ⟨h1, h2⟩ := hx
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib] at h1 h2
  have q : quad (weights m) x = ∑ u, x u * ∑ v, weights m u v * (x u - x v) := by
    refine sum_congr rfl fun u _ => ?_
    simp [lap, sub_mul, mul_sub, sum_sub_distrib, ite_mul, mul_sum, sum_mul, mul_assoc]
  have e (i) : ∑ s, x (i, s) * ∑ v, weights m (i, s) v * (x (i, s) - x v) =
      4 * m * (x (i, true) ^ 2 + x (i, false) ^ 2) + 5 * (x (i, false) - x (i, true)) ^ 2
      - 4 * (x (i, false) * ∑ j, x (j, false)) - 4 * (x (i, true) * ∑ j, x (j, true)) := by
    simp [row, sum_sub_distrib]; ring
  constructor
  · rw [q, Fintype.sum_prod_type, sum_congr rfl fun i _ => e i]
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
    linear_combination 4 * m * h2 - 2 * (∑ i, x (i, false) + ∑ i, x (i, true)) * h1
  · rw [← sum_add_distrib, ← mul_one (2 : ℝ), ← h2, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun _ _ => by ring

lemma err_eq {m : ℕ} (x : V m → ℝ) : err x = (∑ i, (x (i, false) - x (i, true)) ^ 2) / 2 := by
  simp only [err, Fintype.sum_prod_type, Fintype.sum_bool, sum_div]
  exact sum_congr rfl fun i _ => by ring

/-- Sum of nonnegative squares vanishing. -/
lemma sq_sum_zero {m : ℕ} (f : Fin m → ℝ) (h : ∑ i, f i ^ 2 = 0) (i : Fin m) : f i = 0 :=
  sq_eq_zero_iff.1 ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h i (mem_univ _))

lemma globalMin {m : ℕ} (hm : 3 ≤ m) : MinWith (weights m) 10 1 := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have h0 : (0 : ℝ) < 2 * m - 5 := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, m * r ^ 2 = 1 / 2 :=
    ⟨√(1 / (2 * m)), by rw [Real.sq_sqrt (by positivity)]; field_simp⟩
  have hz : unit (fun u : V m => if u.2 then -r else r) := by
    constructor <;> simp [Fintype.sum_prod_type]
    linarith
  have hq : quad (weights m) (fun u => if u.2 then -r else r) = 10 := by
    rw [(decomp _ hz).1]; simp; linear_combination (20 - 8 * (m : ℝ)) * hr
  have var (f : Fin m → ℝ) : m * ∑ i, (f i - (∑ j, f j) / m) ^ 2 =
      m * ∑ i, f i ^ 2 - (∑ i, f i) ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  have key (y : V m → ℝ) (hy : unit y) : quad (weights m) y = 10
      + (2 * m - 5) * ∑ i, (y (i, false) + y (i, true)) ^ 2
      + 2 * (m * ∑ i, (y (i, false) - y (i, true) - (∑ j, (y (j, false) - y (j, true))) / m) ^ 2) := by
    obtain ⟨e, s⟩ := decomp y hy
    linear_combination e + (5 - 2 * (m : ℝ)) * s - 2 * var fun i => y (i, false) - y (i, true)
  refine ⟨_, ⟨hz, fun y hy => ?_⟩, hq, by simp [err_eq]; linarith, fun y ⟨hy, hmin⟩ => ?_⟩
  · rw [hq, key y hy]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (mul_nonneg h0.le (by positivity)))
      (by positivity)
  · have hle := hmin _ hz
    rw [hq, key y hy] at hle
    set T := ∑ i, (y (i, false) + y (i, true)) ^ 2
    set W := ∑ i, (y (i, false) - y (i, true) - (∑ j, (y (j, false) - y (j, true))) / m) ^ 2
    have : 0 ≤ T := by positivity
    have : 0 ≤ (m : ℝ) * W := by positivity
    have hT0 : T = 0 := by nlinarith
    have hW0 : W = 0 := (mul_eq_zero.1 (show (m : ℝ) * W = 0 by nlinarith)).resolve_left hm'
    have ht (i) : y (i, true) = -y (i, false) := by linarith [sq_sum_zero _ hT0 i]
    obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ i, y (i, false) = c :=
      ⟨(∑ j, (y (j, false) - y (j, true))) / m / 2, fun i => by
        linarith [ht i, sq_sum_zero _ hW0 i]⟩
    have s := (decomp y hy).2
    simp [ht, hc] at s
    have : c ^ 2 = r ^ 2 := mul_left_cancel₀ hm' (by linarith)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h | h <;> [left; right] <;>
      funext ⟨i, s⟩ <;> cases s <;> simp [ht, hc, h]

lemma localMin : MinWith (weights 2) 8 0 := by
  have hz : unit (fun u : V 2 => if u.1 = 0 then (1 : ℝ) / 2 else -1 / 2) := by
    constructor <;> simp [Fintype.sum_prod_type] <;> norm_num
  have hq : quad (weights 2) (fun u => if u.1 = 0 then 1 / 2 else -1 / 2) = 8 := by
    rw [(decomp _ hz).1]; simp; norm_num
  have key (y : V 2 → ℝ) (hy : unit y) :
      8 + ∑ i, (y (i, false) - y (i, true)) ^ 2 ≤ quad (weights 2) y := by
    rw [(decomp y hy).1]; simp [Fin.sum_univ_two]
    nlinarith [sq_nonneg (y (0, false) - y (0, true) - (y (1, false) - y (1, true)))]
  refine ⟨_, ⟨hz, fun y hy => ?_⟩, hq, by simp [err_eq], fun y ⟨hy, hmin⟩ => ?_⟩
  · rw [hq]; exact (le_add_of_nonneg_right (by positivity)).trans (key y hy)
  · have hle := (key y hy).trans (hmin _ hz)
    rw [hq] at hle
    have e (i) : y (i, true) = y (i, false) := by
      linarith [sq_sum_zero (fun i => y (i, false) - y (i, true))
        (le_antisymm (by linarith) (by positivity)) i]
    obtain ⟨h1, h2⟩ := hy
    simp [Fintype.sum_prod_type, e] at h1 h2
    have f : y (1, false) = -y (0, false) := by linarith
    rw [f] at h2
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show y (0, false) ^ 2 = (1 / 2) ^ 2 by linarith)
      with h | h <;> [left; right] <;>
      funext ⟨i, s⟩ <;> fin_cases i <;> cases s <;> simp [e, f, h] <;> norm_num

end OMA.P_mo_133561_c2

theorem OMA.solution : type_of% @OMA.S_mo_133561_c2.main :=
  open OMA.P_mo_133561_c2 OMA.S_mo_133561_c2 in
  fun m hm => ⟨fun u v => ⟨by unfold weights; split_ifs <;> norm_num, by simp only [weights, eq_comm]⟩,
    fun i j h => (show pairW i j = weights 2 by
      funext ⟨a, s⟩ ⟨b, t⟩
      fin_cases a <;> fin_cases b <;> simp [pairW, weights, h, h.symm]) ▸ localMin,
    globalMin hm, fun x hx => by
      have : 0 ≤ ∑ i, (x (i, false) + x (i, true)) ^ 2 := by positivity
      rw [err_eq]; linarith [(decomp x hx).2]⟩
