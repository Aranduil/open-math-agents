import OMAReductions.R_mo_468790_R3
import Mathlib

namespace OMA.R_mo_468790_R3_H1_R1

open Filter

/-- 三个线性形式 q、q log₂ 3 − p、q log₂ 5 − r 的小乘积点落在有限个有理平面上。
将不等式平方后，只需用到指数 1/2 这一种情形。 -/
def H1 : Prop :=
  ∃ S : Finset (Fin 3 → ℚ), (∀ t ∈ S, t ≠ 0) ∧
    ∀ q p r : ℤ, q ≠ 0 →
      max |(q : ℝ)| (max |(p : ℝ)| |(r : ℝ)|) *
        (|(q : ℝ)| * |q * Real.logb 2 3 - p| * |q * Real.logb 2 5 - r|) ^ 2 ≤ 1 →
      ∃ t ∈ S, t 0 * q + t 1 * p + t 2 * r = 0

/-- 有理平面不能包含极限方向。 -/
def H2 : Prop := LinearIndependent ℚ ![(1 : ℝ), Real.logb 2 3, Real.logb 2 5]

lemma direction (hi : H2) (t : Fin 3 → ℚ) (ht : t ≠ 0) :
    (t 0 : ℝ) + t 1 * Real.logb 2 3 + t 2 * Real.logb 2 5 ≠ 0 := by
  intro h
  unfold H2 at hi
  rw [Fintype.linearIndependent_iff] at hi
  apply ht
  funext i
  refine hi t ?_ i
  simpa [Fin.sum_univ_three, Rat.smul_def] using h

lemma avoid (hi : H2) (C : ℝ) (t : Fin 3 → ℚ) (ht : t ≠ 0) :
    ∀ᶠ Q : ℝ in atTop, ∀ q p r : ℤ, q ≠ 0 →
      |q * Real.logb 2 3 - p| ≤ C / Q → |q * Real.logb 2 5 - r| ≤ C / Q →
      t 0 * q + t 1 * p + t 2 * r ≠ 0 := by
  let d : ℝ := (t 0 : ℝ) + t 1 * Real.logb 2 3 + t 2 * Real.logb 2 5
  have hd : 0 < |d| := abs_pos.mpr (direction hi t ht)
  let K : ℝ := (|(t 1 : ℝ)| + |(t 2 : ℝ)|) * C
  filter_upwards [eventually_gt_atTop (K / |d|), eventually_gt_atTop 0] with Q hQ hpos
  intro q p r hq hp hr hplane
  have h1 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast (show (1 : ℤ) ≤ |q| by have := abs_pos.mpr hq; omega)
  have he : (t 0 : ℝ) * q + t 1 * p + t 2 * r = 0 := by exact_mod_cast hplane
  have heq : d * q = (t 1 : ℝ) * (q * Real.logb 2 3 - p) +
      (t 2 : ℝ) * (q * Real.logb 2 5 - r) := by
    dsimp [d]
    linear_combination he
  have hbound : |d| ≤ K / Q := by
    calc
      |d| ≤ |d * q| := by rw [abs_mul]; exact le_mul_of_one_le_right hd.le h1
      _ ≤ _ := by
        rw [heq]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        exact (add_le_add (mul_le_mul_of_nonneg_left hp (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hr (abs_nonneg _))).trans_eq (by unfold K; ring)
  exact (not_lt.mpr hbound) ((div_lt_iff₀ hpos).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hd).mp hQ))

lemma height (x : ℝ) (hx : 0 < x) (hx' : x < 3) {C Q : ℝ} (hQ : 1 ≤ Q)
    (hc : C ≤ Q) {q p : ℤ} (hq : |(q : ℝ)| ≤ Q) (he : |q * x - p| ≤ C / Q) :
    |(p : ℝ)| ≤ 4 * Q := by
  have h1 : C / Q ≤ 1 := (div_le_one (by linarith : 0 < Q)).mpr hc
  have hp : |(p : ℝ)| ≤ |q * x| + |q * x - p| := by
    rw [abs_sub_comm]
    linarith [abs_sub_abs_le_abs_sub (p : ℝ) (q * x)]
  rw [abs_mul, abs_of_pos hx] at hp
  linarith [mul_le_mul hq hx'.le hx.le (by linarith : 0 ≤ Q)]

theorem main : H1 → H2 → OMA.R_mo_468790_R3.H1 := by
  rintro ⟨S, hs, hprod⟩ hi C hC
  have hall : ∀ᶠ Q : ℝ in atTop, ∀ t ∈ S, ∀ q p r : ℤ, q ≠ 0 →
      |q * Real.logb 2 3 - p| ≤ C / Q → |q * Real.logb 2 5 - r| ≤ C / Q →
      t 0 * q + t 1 * p + t 2 * r ≠ 0 :=
    (eventually_all_finset S).mpr (fun t ht => avoid hi C t (hs t ht))
  filter_upwards [hall, eventually_ge_atTop 1, eventually_ge_atTop C,
    eventually_ge_atTop (4 * C ^ 4)] with Q ha hQ hc h4
  intro q p r hq hsize
  by_contra! h
  obtain ⟨hp, hr⟩ := max_lt_iff.mp h
  have pos : 0 < Q := by linarith
  have ht : max |(q : ℝ)| (max |(p : ℝ)| |(r : ℝ)|) ≤ 4 * Q := by
    refine max_le (by linarith) ?_
    exact max_le (height _ OMA.R_mo_468790_R3.al_pos
      (by linarith [OMA.R_mo_468790_R3.al_lt]) hQ hc hsize hp.le)
      (height _ OMA.R_mo_468790_R3.be_pos OMA.R_mo_468790_R3.be_lt hQ hc hsize hr.le)
  have hb : max |(q : ℝ)| (max |(p : ℝ)| |(r : ℝ)|) *
      (|(q : ℝ)| * |q * Real.logb 2 3 - p| * |q * Real.logb 2 5 - r|) ^ 2 ≤ 1 := by
    calc
      _ ≤ 4 * Q * (Q * (C / Q) * (C / Q)) ^ 2 := by
        exact mul_le_mul ht (pow_le_pow_left₀ (by positivity)
          (mul_le_mul (mul_le_mul hsize hp.le (abs_nonneg _) pos.le) hr.le
            (abs_nonneg _) (by positivity)) 2) (by positivity) (by positivity)
      _ = 4 * C ^ 4 / Q := by field_simp
      _ ≤ 1 := (div_le_one pos).mpr h4
  obtain ⟨t, ht', hplane⟩ := hprod q p r hq hb
  exact ha t ht' q p r hq hp.le hr.le hplane

end OMA.R_mo_468790_R3_H1_R1
