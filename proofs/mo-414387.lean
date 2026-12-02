import OMAStatements.S_mo_414387

-- Credit: @Aranduil
-- The two-block construction was proposed in desk note #598819 for this problem.

noncomputable section

namespace FourierCounter

open OMA.S_mo_414387 Filter Finset
open scoped Topology BigOperators

private def smallHeight (N : ℕ) : ℝ := Real.exp (-(N : ℝ)) / (N + 1)

private def height (N j : ℕ) : ℝ :=
  if j < N / 2 then smallHeight N else 1 + 2 * (N : ℝ)

private def visible (t j : ℕ) : ℝ :=
  2 * (j + 1 : ℝ) * (Real.pi / (2 * (t : ℝ) + 1))

private def angle (N j : ℕ) : ℝ :=
  if j < N / 2 then visible (N / 2) j else (j + 1 : ℝ) * (2 * Real.pi)

private lemma dirichlet (t : ℕ) (x : ℝ) :
    Real.sin x * (1 + 2 * ∑ j ∈ range t, Real.cos (2 * (j + 1 : ℝ) * x)) =
      Real.sin ((2 * (t : ℝ) + 1) * x) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have h : Real.sin ((2 * ((t : ℝ) + 1) + 1) * x) -
        Real.sin ((2 * (t : ℝ) + 1) * x) =
        2 * Real.sin x * Real.cos (2 * ((t : ℝ) + 1) * x) := by
      rw [show (2 * ((t : ℝ) + 1) + 1) * x = 2 * ((t : ℝ) + 1) * x + x by ring,
        show (2 * (t : ℝ) + 1) * x = 2 * ((t : ℝ) + 1) * x - x by ring,
        Real.sin_add, Real.sin_sub]
      ring
    linear_combination ih - h

private lemma visibleSum {t m : ℕ} (hm : 0 < m) (hlt : m < 2 * t + 1) :
    ∑ j ∈ range t, Real.cos (visible t j * m) = -(1 / 2 : ℝ) := by
  let x := (Real.pi / (2 * (t : ℝ) + 1)) * m
  have den : 0 < 2 * (t : ℝ) + 1 := by positivity
  have hx : 0 < x := by dsimp [x]; positivity
  have hx' : x < Real.pi := by
    dsimp [x]
    rw [div_mul_eq_mul_div, div_lt_iff₀ den]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hlt) Real.pi_pos
  have h := dirichlet t x
  have he : (2 * (t : ℝ) + 1) * x = m * Real.pi := by
    dsimp [x]
    field_simp
  rw [he, Real.sin_nat_mul_pi] at h
  have hsum := (mul_eq_zero.mp h).resolve_left (Real.sin_pos_of_pos_of_lt_pi hx hx').ne'
  have eq : (∑ j ∈ range t, Real.cos (visible t j * m)) =
      ∑ j ∈ range t, Real.cos (2 * (j + 1 : ℝ) * x) := by
    apply sum_congr rfl
    intro j hj
    unfold visible x
    ring_nf
  linarith

private lemma hiddenCos (j m : ℕ) :
    Real.cos (((j + 1 : ℝ) * (2 * Real.pi)) * m) = 1 := by
  rw [show ((j + 1 : ℝ) * (2 * Real.pi)) * m = (((j+1)*m : ℕ) : ℝ) * (2 * Real.pi) by
    push_cast; ring]
  exact Real.cos_nat_mul_two_pi _

private lemma splitSum {N t : ℕ} (ht : t ≤ N) (f : ℕ → ℝ) (b : ℝ) :
    (∑ j ∈ range N, if j < t then f j else b) =
      (∑ j ∈ range t, f j) + ((N-t : ℕ) : ℝ) * b := by
  calc
    _ = ∑ j ∈ range (t + (N-t)), (if j < t then f j else b) := by rw [Nat.add_sub_of_le ht]
    _ = _ := by
      rw [sum_range_add]
      congr 1
      · exact sum_congr rfl fun j hj => if_pos (mem_range.mp hj)
      · simp

private lemma weightedSum {N m : ℕ} (hm : 0 < m) (hlt : m < 2 * (N / 2) + 1)
    (v w : ℝ) :
    (∑ j ∈ range N, (if j < N/2 then v else w) * Real.cos (angle N j * m)) =
      v * (-(1/2 : ℝ)) + ((N-N/2 : ℕ) : ℝ) * w := by
  calc
    _ = ∑ j ∈ range N, (if j < N/2 then v * Real.cos (visible (N/2) j * m) else w) := by
      apply sum_congr rfl
      intro j hj
      by_cases h : j < N/2 <;> simp [h, angle, hiddenCos]
    _ = _ := by
      rw [splitSum (Nat.div_le_self _ _), ← mul_sum, visibleSum hm hlt]

private lemma heightsAnglesPositive (N j : ℕ) :
    0 < height N j ∧ 0 < angle N j := by
  by_cases hj : j < N/2
  · simp only [height, angle, hj, if_pos]
    unfold visible smallHeight
    constructor <;> positivity
  · simp only [height, angle, hj, if_false]
    constructor <;> positivity

private lemma damped {N m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N/2) :
    |1 + 2 * ∑ j ∈ range N, Real.exp (-(height N j * m)) *
      Real.cos (angle N j * m)| ≤ 2 * Real.exp (-(m : ℝ)) := by
  let v := Real.exp (-(smallHeight N * (m : ℝ)))
  let w := Real.exp (-((1 + 2 * (N : ℝ)) * m))
  let k := ((N-N/2 : ℕ) : ℝ)
  have cut : m < 2 * (N/2) + 1 := by omega
  have eq : (∑ j ∈ range N, Real.exp (-(height N j * m)) * Real.cos (angle N j * m)) =
      v * (-(1/2 : ℝ)) + k * w := by
    rw [← weightedSum hm cut v w]
    apply sum_congr rfl
    intro j hj
    by_cases h : j < N/2 <;> simp [h, height, v, w]
  have small : 0 < smallHeight N := by unfold smallHeight; positivity
  have ht : 0 ≤ 1 - v := by
    dsimp [v]
    rw [sub_nonneg, Real.exp_le_one_iff]
    linarith [mul_nonneg small.le (by positivity : 0 ≤ (m : ℝ))]
  have mN : (m : ℝ) ≤ N := by exact_mod_cast (hmN.trans (Nat.div_le_self _ _))
  have smallBound : 1 - v ≤ Real.exp (-(m : ℝ)) := by
    calc
      1 - v ≤ smallHeight N * m := by
        dsimp [v]
        linarith [Real.add_one_le_exp (-(smallHeight N * (m : ℝ)))]
      _ ≤ Real.exp (-(N : ℝ)) := by
        unfold smallHeight
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hNk : k ≤ N := by dsimp [k]; exact_mod_cast Nat.sub_le N (N / 2)
  have kpos : 0 ≤ k := by dsimp [k]; positivity
  have wpos : 0 < w := Real.exp_pos _
  have invis : 2 * k * w ≤ Real.exp (-(m : ℝ)) := by
    calc
      2 * k * w ≤ Real.exp (2 * N) * w := by
        apply mul_le_mul_of_nonneg_right _ wpos.le
        linarith [Real.add_one_le_exp (2 * (N : ℝ))]
      _ = Real.exp (2 * N - (1 + 2 * N) * m) := by
        rw [← Real.exp_add]; rfl
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        nlinarith [mul_nonneg (by positivity : 0 ≤ (N : ℝ)) (sub_nonneg.mpr h1)]
  rw [eq, abs_of_nonneg (by nlinarith [mul_nonneg kpos wpos.le])]
  linarith

private lemma averageCos {N : ℕ} (hN : 2 ≤ N) :
    angularAverage N (angle N) Real.cos =
      (2 * ((N-N/2 : ℕ) : ℝ))/(2*N+1) := by
  have cut : 1 < 2 * (N/2) + 1 := by omega
  have h := weightedSum (m := 1) (N := N) (by decide) cut 1 1
  simp at h
  unfold angularAverage
  simp only [Real.cos_zero, Real.cos_neg, ← two_mul, ← mul_sum]
  rw [h]
  ring

end FourierCounter

open OMA.S_mo_414387 FourierCounter Filter Finset
open scoped Topology BigOperators

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414387.main) := by
  intro h
  let M := fun N : ℕ => N / 2 + 1
  have hM : ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ᶠ N : ℕ in atTop,
      l * N ≤ M N ∧ (M N : ℝ) ≤ u * N := by
    refine ⟨1/2, 2, by norm_num, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have low : (N : ℝ) ≤ 2 * (M N) := by
      exact_mod_cast (show N ≤ 2 * M N by dsimp [M]; omega)
    have high : (M N : ℝ) ≤ 2 * N := by
      exact_mod_cast (show M N ≤ 2 * N by dsimp [M]; omega)
    exact ⟨by linarith, high⟩
  have fourier : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → m < M N →
      |1 + 2 * ∑ j ∈ range N, Real.exp (-(height N j * m)) * Real.cos (angle N j * m)| ≤
        C * Real.exp (-(m : ℝ)) := by
    refine ⟨2, by norm_num, Eventually.of_forall ?_⟩
    intro N m hm hlt
    exact damped hm (by dsimp [M] at hlt; omega)
  have ht := h height angle M (fun N j _ => heightsAnglesPositive N j) hM fourier
    Real.cos Real.continuous_cos Real.cos_periodic
  have zi : (∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t) = 0 := by
    simp [integral_cos]
  rw [zi, zero_div] at ht
  have lower : (1/3 : ℝ) ≤ 0 := by
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds ht
    intro N
    by_cases hN : 2 ≤ N
    · rw [averageCos hN, le_div_iff₀ (by positivity)]
      have hcut : (N : ℝ) ≤ 2 * ((N-N/2 : ℕ) : ℝ) := by
        exact_mod_cast (show N ≤ 2 * (N - N / 2) by omega)
      have hp : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    · interval_cases N <;> norm_num [angularAverage, angle, visible, sum_range_succ, Real.cos_two_pi]
  norm_num at lower

