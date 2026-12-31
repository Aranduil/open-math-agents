import OMAStatements.S_oeis_a192205
open _root_ renaming tendsto_const_nhds → constT
open OMA.S_oeis_a192205
open Finset Nat Real Polynomial Filter Complex

open Complex renaming normSq → nsq, normSq_apply → nsA, normSq_eq_norm_sq → nsN, normSq_mul → nsM
open Filter renaming eventually_ge_atTop → eventGe

/-!
Proof of coefficient growth limit for OEIS A192205:
Let M = 16 * sqrt 3 / 9, so M^2 = 256 / 27.
1. Lower bound: at z0 = (-1 + 2 * sqrt 2 * i) / 3, ||z0|| = 1 and ||P.eval z0|| = M,
   so M^n = ||(P^n).eval z0|| <= a n.
2. Unit-circle bound: for ||z|| = 1, P.eval z = (1 - z)^2 * (1 + z) gives
   ||P.eval z||^2 = 8 * (1 - z.re)^2 * (1 + z.re) <= 256 / 27 = M^2.
3. Parseval on the circle bounds the sum of squares of the coefficients by M^(2n),
   so Cauchy-Schwarz yields a n <= sqrt(3*n + 1) * M^n.
4. Squeeze theorem gives (a n)^(1/n) -> M.
-/



noncomputable def M : ℝ := 16 * √3 / 9

lemma M_pos : 0 < M := by
  unfold M; positivity

lemma M_sq : M ^ 2 = 256 / 27 := by
  dsimp [M]
  rw [div_pow, mul_pow, sq_sqrt (by norm_num)]
  norm_num

lemma P_natDegree : P.natDegree ≤ 3 := by
  unfold P
  compute_degree!

lemma P_pow_eval_sum (n : ℕ) (z : ℂ) :
    (P ^ n).eval z =
      ∑ i ∈ range (3 * n + 1), (P ^ n).coeff i * z ^ i := by
  have hdeg : (P ^ n).natDegree < 3 * n + 1 :=
    lt_of_le_of_lt (le_trans natDegree_pow_le (mul_le_mul_left n P_natDegree))
      (by omega)
  exact eval_eq_sum_range' hdeg z

lemma P_eval_factored (z : ℂ) :
    P.eval z = (1 - z) ^ 2 * (1 + z) := by
  simp [P]
  ring

lemma a_lower (n : ℕ) : M ^ n ≤ a n := by
  let z0 : ℂ := ⟨-1 / 3, 2 * √2 / 3⟩
  have hz0_sq : nsq z0 = 1 := by
    rw [nsA]
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    dsimp [z0]
    linear_combination 4 / 9 * h2
  have hz0_norm : ‖z0‖ = 1 := by
    have hsq : ‖z0‖ ^ 2 = 1 := by rw [← nsN, hz0_sq]
    nlinarith [norm_nonneg z0]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1m : nsq (1 - z0) = 8 / 3 := by
    rw [nsA]
    dsimp [z0]
    linear_combination 4 / 9 * h2
  have h1p : nsq (1 + z0) = 4 / 3 := by
    rw [nsA]
    dsimp [z0]
    linear_combination 4 / 9 * h2
  have hPz0_sq : ‖P.eval z0‖ ^ 2 = M ^ 2 := by
    rw [← nsN, P_eval_factored, nsM, sq, nsM,
      h1m, h1p, M_sq]
    norm_num
  have hPz0 : ‖P.eval z0‖ = M := by
    nlinarith [norm_nonneg (P.eval z0), M_pos]
  calc M ^ n
      = ‖P.eval z0‖ ^ n := by rw [hPz0]
    _ = ‖(P ^ n).eval z0‖ := by rw [eval_pow, norm_pow]
    _ = ‖∑ i ∈ range (3 * n + 1), (P ^ n).coeff i * z0 ^ i‖ := by
        rw [P_pow_eval_sum]
    _ ≤ ∑ i ∈ range (3 * n + 1), ‖(P ^ n).coeff i * z0 ^ i‖ :=
        norm_sum_le _ _
    _ = a n := by
        simp only [a, norm_mul, norm_pow, hz0_norm, one_pow, mul_one]

lemma P_eval_unit_circle {z : ℂ} (hz : ‖z‖ = 1) :
    ‖P.eval z‖ ≤ M := by
  have hz_sq : z.re * z.re + z.im * z.im = 1 := by
    have hns : nsq z = 1 := by rw [nsN, hz]; norm_num
    rw [nsA] at hns
    exact hns
  have h1m : nsq (1 - z) = 2 - 2 * z.re := by
    rw [nsA]
    simp only [sub_re, one_re, sub_im, one_im]
    linarith
  have h1p : nsq (1 + z) = 2 + 2 * z.re := by
    rw [nsA]
    simp only [add_re, one_re, add_im, one_im]
    linarith
  have hle1 : z.re ≤ 1 := by nlinarith [sq_nonneg z.im]
  have hsq_le : ‖P.eval z‖ ^ 2 ≤ M ^ 2 := by
    rw [← nsN, P_eval_factored, nsM, sq, nsM,
      h1m, h1p, M_sq]
    nlinarith [sq_nonneg (3 * (1 - z.re) - 4)]
  nlinarith [norm_nonneg (P.eval z), M_pos]

lemma a_upper (n : ℕ) :
    a n ≤ √(3 * n + 1 : ℝ) * M ^ n := by
  let K : ℕ := 3 * n + 1
  have hK_pos : 0 < K := succ_pos _
  have hKR_pos : (0 : ℝ) < (K : ℝ) := cast_pos.mpr hK_pos
  let c := λ i : ℕ => (P ^ n).coeff i
  have hdeg : (P ^ n).natDegree < K :=
    lt_of_le_of_lt (le_trans natDegree_pow_le (mul_le_mul_left n P_natDegree)) (by dsimp [K]; omega)
  have hsum_sq : (∑ i ∈ range K, ‖c i‖ ^ 2) ≤ (M ^ n) ^ 2 := by
    have h : (P^n).support ⊆ range K := λ i hi ↦
      mem_range.mpr ((le_natDegree_of_mem_supp i hi).trans_lt hdeg)
    rw [← Finset.sum_subset h (by
      intro i _ hi
      simp only [mem_support_iff, not_ne_iff] at hi
      simp [c, hi]), (P^n).sum_sq_norm_coeff_eq_circleAverage]
    refine circleAverage_mono_on_of_le_circle
      (((P^n).continuous.norm.pow 2).continuousOn.circleIntegrable') ?_
    intro z hz
    have h : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hz
    rw [eval_pow, norm_pow]
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) (P_eval_unit_circle h) n) 2
  have hcs :
      (a n) ^ 2 ≤ (K : ℝ) * ∑ i ∈ range K, ‖c i‖ ^ 2 := by
    have hcs0 := sum_mul_sq_le_sq_mul_sq (range K)
      (λ _ ↦ (1 : ℝ)) (λ i ↦ ‖c i‖)
    simpa [a, c, K] using hcs0
  have ha_sq : (a n) ^ 2 ≤ (K : ℝ) * (M ^ n) ^ 2 :=
    le_trans hcs (mul_le_mul_of_nonneg_left hsum_sq hKR_pos.le)
  have ha_sqrt := le_sqrt_of_sq_le ha_sq
  rw [sqrt_mul hKR_pos.le, sqrt_sq (pow_nonneg M_pos.le n)] at ha_sqrt
  simpa [K] using ha_sqrt



theorem OMA.solution : type_of% @OMA.S_oeis_a192205.main := by
  have hlog_div :
      Tendsto (λ x : ℝ => Real.log x / x) atTop (nhds 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h3n1_top : Tendsto (λ n : ℕ => 3 * (n : ℝ) + 1) atTop atTop :=
    (Tendsto.const_mul_atTop (by norm_num : (0:ℝ)<3) tendsto_natCast_atTop_atTop).atTop_add constT
  have hlog_comp :
      Tendsto (λ n : ℕ => Real.log (3 * (n : ℝ) + 1) / (3 * (n : ℝ) + 1))
        atTop (nhds 0) :=
    hlog_div.comp h3n1_top
  have hrat :
      Tendsto (λ n : ℕ => (3 * (n : ℝ) + 1) / (2 * (n : ℝ)))
        atTop (nhds (3 / 2 : ℝ)) := by
    have hinv : Tendsto (λ n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      constT.div_atTop tendsto_natCast_atTop_atTop
    have hlin :
        Tendsto (λ n : ℕ => (3 : ℝ) / 2 + (1 : ℝ) / 2 * ((1 : ℝ) / (n : ℝ)))
          atTop (nhds (3 / 2 : ℝ)) := by
      simpa using constT.add (constT.mul hinv)
    refine hlin.congr' ?_
    filter_upwards [eventGe 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]
  have hexp_arg :
      Tendsto
        (λ n : ℕ => Real.log (3 * (n : ℝ) + 1) * (1 / (2 * (n : ℝ))))
        atTop (nhds 0) := by
    have hprod := hrat.mul hlog_comp
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventGe 1] with n hn
    field_simp
  have hroot_lim :
      Tendsto (λ n : ℕ => (3 * (n : ℝ) + 1 : ℝ) ^ (1 / (2 * (n : ℝ))))
        atTop (nhds 1) := by
    have hexp := continuous_exp.continuousAt.tendsto.comp hexp_arg
    rw [Function.comp_def, Real.exp_zero] at hexp
    refine hexp.congr' (Eventually.of_forall λ n ↦ ?_)
    dsimp only
    rw [rpow_def_of_pos (by positivity)]
  have hhi : Tendsto
      (λ n : ℕ => (3 * (n : ℝ) + 1 : ℝ) ^ (1 / (2 * (n : ℝ))) * M)
      atTop (nhds M) := by
    simpa using hroot_lim.mul constT
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' constT hhi ?_ ?_
  · filter_upwards [eventGe 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := cast_pos.mpr hn
    have hpow := rpow_le_rpow (pow_nonneg M_pos.le n) (a_lower n)
      (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    rwa [← rpow_natCast M,
      ← rpow_mul M_pos.le,
      mul_one_div_cancel hn_pos.ne', rpow_one] at hpow
  · filter_upwards [eventGe 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := cast_pos.mpr hn
    have ha_nonneg : 0 ≤ a n :=
      sum_nonneg (λ _ _ ↦ norm_nonneg _)
    have hpow := rpow_le_rpow ha_nonneg (a_upper n) (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    have h3n1_nonneg : (0 : ℝ) ≤ 3 * (n : ℝ) + 1 := by positivity
    rw [mul_rpow (sqrt_nonneg _) (pow_nonneg M_pos.le n),
      sqrt_eq_rpow, ← rpow_mul h3n1_nonneg,
      ← rpow_natCast M,
      ← rpow_mul M_pos.le,
      mul_one_div_cancel hn_pos.ne', rpow_one] at hpow
    rwa [one_div_mul_one_div] at hpow
