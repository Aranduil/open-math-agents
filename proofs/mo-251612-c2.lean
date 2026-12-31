import OMAStatements.S_mo_251612_c2
import Mathlib

open Filter Topology Metric

namespace OMA.P_mo_251612_c2

/-- The linear part. -/
noncomputable def A (x : ℂ × ℂ) : ℂ × ℂ := (x.2, x.1 / 4)

/-- The automorphism. -/
noncomputable def F (x : ℂ × ℂ) : ℂ × ℂ := (x.2, x.2 ^ 2 + x.1 / 4)

/-- The iteration. -/
noncomputable def p : ℕ → ℂ × ℂ → ℂ
  | 0, x => x.1
  | k + 1, x => 4 * p k ((1 / 4 : ℂ) • x) - 4 * (p k (A x)) ^ 2

/-- The adapted size. -/
noncomputable def N (x : ℂ × ℂ) : ℝ := max ‖x.1‖ (2 * ‖x.2‖)

lemma N_nonneg (x : ℂ × ℂ) : 0 ≤ N x := le_max_of_le_left (norm_nonneg _)
lemma fst_le (x : ℂ × ℂ) : ‖x.1‖ ≤ N x := le_max_left _ _
lemma snd_le (x : ℂ × ℂ) : 2 * ‖x.2‖ ≤ N x := le_max_right _ _

lemma N_A (x : ℂ × ℂ) : N (A x) = N x / 2 := by
  simp only [N, A, norm_div]
  have : ‖(4 : ℂ)‖ = 4 := by simp
  rw [this]
  rcases le_total ‖x.1‖ (2 * ‖x.2‖) with h | h
  · rw [max_eq_left (by linarith), max_eq_right h]; ring
  · rw [max_eq_right (by linarith), max_eq_left h]; ring

lemma N_quarter (x : ℂ × ℂ) : N ((1 / 4 : ℂ) • x) = N x / 4 := by
  simp only [N, Prod.smul_fst, Prod.smul_snd, norm_smul]
  have : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by simp
  rw [this]
  rcases le_total ‖x.1‖ (2 * ‖x.2‖) with h | h
  · rw [max_eq_right (by linarith), max_eq_right h]; ring
  · rw [max_eq_left (by linarith), max_eq_left h]; ring

lemma e_rec (k : ℕ) (x : ℂ × ℂ) :
    p (k + 2) x - p (k + 1) x =
      4 * (p (k + 1) ((1 / 4 : ℂ) • x) - p k ((1 / 4 : ℂ) • x)) -
        4 * (p (k + 1) (A x) - p k (A x)) * (p (k + 1) (A x) + p k (A x)) := by
  simp only [p]; ring

lemma e_zero (x : ℂ × ℂ) : p 1 x - p 0 x = -4 * x.2 ^ 2 := by
  simp only [p, A, Prod.smul_fst]; ring

lemma e_zero_le (x : ℂ × ℂ) : ‖p 1 x - p 0 x‖ ≤ N x ^ 2 := by
  rw [e_zero, norm_mul, norm_pow]
  have h := snd_le x
  have : ‖(-4 : ℂ)‖ = 4 := by simp
  rw [this]; nlinarith [norm_nonneg x.2]

/-- Small ball estimate. -/
lemma small (k : ℕ) : ∀ x : ℂ × ℂ, N x ≤ 1 / 8 →
    ‖p k x - x.1‖ ≤ 2 * (1 - (1 / 2) ^ k) * N x ^ 2 ∧
      ‖p (k + 1) x - p k x‖ ≤ (1 / 2) ^ k * N x ^ 2 := by
  induction k with
  | zero => intro x _; exact ⟨by simp [p], by simpa using e_zero_le x⟩
  | succ k ih =>
    have h2 : ∀ x : ℂ × ℂ, N x ≤ 1 / 8 →
        ‖p (k + 1) x - x.1‖ ≤ 2 * (1 - (1 / 2) ^ (k + 1)) * N x ^ 2 := by
      intro x hx
      obtain ⟨a, b⟩ := ih x hx
      calc ‖p (k + 1) x - x.1‖ ≤ ‖p (k + 1) x - p k x‖ + ‖p k x - x.1‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (1 / 2) ^ k * N x ^ 2 + 2 * (1 - (1 / 2) ^ k) * N x ^ 2 := add_le_add b a
        _ = 2 * (1 - (1 / 2) ^ (k + 1)) * N x ^ 2 := by ring
    intro x hx
    refine ⟨h2 x hx, ?_⟩
    have hN := N_nonneg x
    have hA : N (A x) ≤ 1 / 8 := by rw [N_A]; linarith
    have hq : N ((1 / 4 : ℂ) • x) ≤ 1 / 8 := by rw [N_quarter]; linarith
    have hpow : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
    have hpow1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hpow2 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have bnd : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → ‖p (k + 1) (A x) - (A x).1‖ ≤ 2 * c * N (A x) ^ 2 →
        ‖p (k + 1) (A x)‖ ≤ N x := by
      intro c hc0 hc1 h
      have h1 := fst_le (A x)
      rw [N_A] at h h1
      have : ‖p (k + 1) (A x)‖ ≤ ‖(A x).1‖ + ‖p (k + 1) (A x) - (A x).1‖ := by
        have := norm_add_le (A x).1 (p (k + 1) (A x) - (A x).1); simpa using this
      nlinarith
    have hp1 : (0 : ℝ) ≤ (1 / 2) ^ (k + 1) := by positivity
    have b1 : ‖p (k + 1) (A x)‖ ≤ N x :=
      bnd _ (by linarith) (by linarith) (h2 (A x) hA)
    have b0 : ‖p k (A x)‖ ≤ N x := by
      have h := (ih (A x) hA).1
      have h1 := fst_le (A x)
      rw [N_A] at h h1
      have : ‖p k (A x)‖ ≤ ‖(A x).1‖ + ‖p k (A x) - (A x).1‖ := by
        have := norm_add_le (A x).1 (p k (A x) - (A x).1); simpa using this
      nlinarith
    have eq := (ih ((1 / 4 : ℂ) • x) hq).2
    have ea := (ih (A x) hA).2
    rw [N_quarter] at eq
    rw [N_A] at ea
    rw [e_rec]
    have hs : ‖p (k + 1) (A x) + p k (A x)‖ ≤ 2 * N x := by
      have := norm_add_le (p (k + 1) (A x)) (p k (A x)); linarith
    have h4 : ‖(4 : ℂ)‖ = 4 := by simp
    calc ‖4 * (p (k + 1) ((1 / 4 : ℂ) • x) - p k ((1 / 4 : ℂ) • x)) -
          4 * (p (k + 1) (A x) - p k (A x)) * (p (k + 1) (A x) + p k (A x))‖
        ≤ ‖4 * (p (k + 1) ((1 / 4 : ℂ) • x) - p k ((1 / 4 : ℂ) • x))‖ +
          ‖4 * (p (k + 1) (A x) - p k (A x)) * (p (k + 1) (A x) + p k (A x))‖ := norm_sub_le _ _
      _ = 4 * ‖p (k + 1) ((1 / 4 : ℂ) • x) - p k ((1 / 4 : ℂ) • x)‖ +
          4 * ‖p (k + 1) (A x) - p k (A x)‖ * ‖p (k + 1) (A x) + p k (A x)‖ := by
          rw [norm_mul, norm_mul, norm_mul, h4]
      _ ≤ 4 * ((1 / 2) ^ k * (N x / 4) ^ 2) + 4 * ((1 / 2) ^ k * (N x / 2) ^ 2) * (2 * N x) := by
          gcongr
      _ ≤ (1 / 2) ^ (k + 1) * N x ^ 2 := by
          have e : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2) ^ k / 2 := by ring
          have t0 : 0 ≤ (1 / 2 : ℝ) ^ k * N x ^ 2 := by positivity
          rw [e]; nlinarith [mul_le_mul_of_nonneg_left hx t0]

lemma p_succ_le (k : ℕ) (x : ℂ × ℂ) :
    ‖p (k + 1) x‖ ≤ 4 * ‖p k ((1 / 4 : ℂ) • x)‖ + 4 * ‖p k (A x)‖ ^ 2 := by
  simp only [p]
  have h4 : ‖(4 : ℂ)‖ = 4 := by simp
  calc ‖4 * p k ((1 / 4 : ℂ) • x) - 4 * p k (A x) ^ 2‖
      ≤ ‖4 * p k ((1 / 4 : ℂ) • x)‖ + ‖4 * p k (A x) ^ 2‖ := norm_sub_le _ _
    _ = _ := by rw [norm_mul, norm_mul, norm_pow, h4]

/-- Geometric bounds on every ball. -/
lemma grow (j : ℕ) : ∃ K M : ℝ, 0 ≤ K ∧ 0 ≤ M ∧ ∀ k : ℕ, ∀ x : ℂ × ℂ, N x ≤ 2 ^ j / 8 →
    ‖p (k + 1) x - p k x‖ ≤ K * (1 / 2) ^ k ∧ ‖p k x‖ ≤ M := by
  induction j with
  | zero =>
    refine ⟨1, 1, by norm_num, by norm_num, fun k x hx => ?_⟩
    simp only [pow_zero] at hx
    obtain ⟨a, b⟩ := small k x hx
    have hN := N_nonneg x
    have hp : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
    have hp1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    refine ⟨?_, ?_⟩
    · calc ‖p (k + 1) x - p k x‖ ≤ (1 / 2) ^ k * N x ^ 2 := b
        _ ≤ 1 * (1 / 2) ^ k := by
          have : N x ^ 2 ≤ 1 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left this hp]
    · have h1 := fst_le x
      have : ‖p k x‖ ≤ ‖x.1‖ + ‖p k x - x.1‖ := by
        have := norm_add_le x.1 (p k x - x.1); simpa using this
      nlinarith
  | succ j ih =>
    obtain ⟨K, M, hK, hM, h⟩ := ih
    set R : ℝ := 2 ^ (j + 1) / 8 with hR
    have hR0 : 0 ≤ R := by positivity
    have hRR : 2 ^ j / 8 = R / 2 := by rw [hR, pow_succ]; ring
    refine ⟨max (R ^ 2) (2 * K * (4 + 8 * M)), max R (4 * M + 4 * M ^ 2), le_max_of_le_left (by positivity),
      le_max_of_le_left hR0, fun k x hx => ?_⟩
    have hN := N_nonneg x
    have hA : N (A x) ≤ 2 ^ j / 8 := by rw [N_A, hRR]; linarith
    have hq : N ((1 / 4 : ℂ) • x) ≤ 2 ^ j / 8 := by rw [N_quarter, hRR]; linarith
    refine ⟨?_, ?_⟩
    · cases k with
      | zero =>
        have := e_zero_le x
        simp only [pow_zero, mul_one]
        refine le_trans this (le_trans ?_ (le_max_left _ _))
        nlinarith
      | succ k =>
        rw [e_rec]
        obtain ⟨e1, m1⟩ := h k ((1 / 4 : ℂ) • x) hq
        obtain ⟨e2, m2⟩ := h k (A x) hA
        obtain ⟨_, m3⟩ := h (k + 1) (A x) hA
        have h4 : ‖(4 : ℂ)‖ = 4 := by simp
        have hs : ‖p (k + 1) (A x) + p k (A x)‖ ≤ 2 * M := by
          have := norm_add_le (p (k + 1) (A x)) (p k (A x)); linarith
        have hp : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
        calc _ ≤ ‖4 * (p (k + 1) ((1 / 4 : ℂ) • x) - p k ((1 / 4 : ℂ) • x))‖ +
              ‖4 * (p (k + 1) (A x) - p k (A x)) * (p (k + 1) (A x) + p k (A x))‖ := norm_sub_le _ _
          _ = 4 * ‖p (k + 1) ((1 / 4 : ℂ) • x) - p k ((1 / 4 : ℂ) • x)‖ +
              4 * ‖p (k + 1) (A x) - p k (A x)‖ * ‖p (k + 1) (A x) + p k (A x)‖ := by
              rw [norm_mul, norm_mul, norm_mul, h4]
          _ ≤ 4 * (K * (1 / 2) ^ k) + 4 * (K * (1 / 2) ^ k) * (2 * M) := by gcongr
          _ = (2 * K * (4 + 8 * M)) * (1 / 2) ^ (k + 1) := by ring
          _ ≤ _ := by gcongr; exact le_max_right _ _
    · cases k with
      | zero => exact le_trans (fst_le x) (le_trans hx (le_max_left _ _))
      | succ k =>
        refine le_trans (p_succ_le k x) (le_trans ?_ (le_max_right _ _))
        have m1 := (h k ((1 / 4 : ℂ) • x) hq).2
        have m2 := (h k (A x) hA).2
        gcongr

lemma exists_ball (x : ℂ × ℂ) : ∃ j : ℕ, N x ≤ 2 ^ j / 8 := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (8 * N x) (by norm_num : (1 : ℝ) < 2)
  exact ⟨j, by linarith⟩

/-- The limit of the iteration. -/
noncomputable def P (x : ℂ × ℂ) : ℂ := limUnder atTop (fun k => p k x)

lemma tendsto_P (x : ℂ × ℂ) : Tendsto (fun k => p k x) atTop (𝓝 (P x)) := by
  obtain ⟨j, hj⟩ := exists_ball x
  obtain ⟨K, M, -, -, h⟩ := grow j
  have hc : CauchySeq (fun k => p k x) :=
    cauchySeq_of_le_geometric (1 / 2) K (by norm_num) (fun k => by
      rw [dist_comm, dist_eq_norm]; exact (h k x hj).1)
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  exact tendsto_nhds_limUnder ⟨a, ha⟩

lemma P_close (j : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ k : ℕ, ∀ x : ℂ × ℂ, N x ≤ 2 ^ j / 8 →
    ‖p k x - P x‖ ≤ K * (1 / 2) ^ k := by
  obtain ⟨K, M, hK, -, h⟩ := grow j
  refine ⟨2 * K, by positivity, fun k x hx => ?_⟩
  have := dist_le_of_le_geometric_of_tendsto (1 / 2) K (by norm_num) (fun k => by
      rw [dist_comm, dist_eq_norm]; exact (h k x hx).1) (tendsto_P x) k
  rw [dist_eq_norm] at this
  calc _ ≤ K * (1 / 2) ^ k / (1 - 1 / 2) := this
    _ = 2 * K * (1 / 2) ^ k := by ring

lemma P_rec (x : ℂ × ℂ) : P x = 4 * P ((1 / 4 : ℂ) • x) - 4 * P (A x) ^ 2 := by
  have h1 : Tendsto (fun k => p (k + 1) x) atTop (𝓝 (P x)) :=
    (tendsto_P x).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun k => p (k + 1) x) atTop
      (𝓝 (4 * P ((1 / 4 : ℂ) • x) - 4 * P (A x) ^ 2)) := by
    simp only [p]
    exact ((tendsto_P _).const_mul 4).sub (((tendsto_P _).pow 2).const_mul 4)
  exact tendsto_nhds_unique h1 h2

lemma P_small (x : ℂ × ℂ) (hx : N x ≤ 1 / 8) : ‖P x - x.1‖ ≤ 2 * N x ^ 2 := by
  have h : ∀ k, ‖p k x - x.1‖ ≤ 2 * N x ^ 2 := fun k => by
    have := (small k x hx).1
    have hp : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
    nlinarith [sq_nonneg (N x)]
  have ht : Tendsto (fun k => p k x - x.1) atTop (𝓝 (P x - x.1)) := (tendsto_P x).sub_const _
  exact le_of_tendsto' ht.norm h

lemma N_le_two_norm (y : ℂ × ℂ) : N y ≤ 2 * ‖y‖ := by
  have h1 : ‖y.1‖ ≤ ‖y‖ := norm_fst_le y
  have h2 : ‖y.2‖ ≤ ‖y‖ := norm_snd_le y
  exact max_le (by linarith [norm_nonneg y]) (by linarith)

lemma N_add (x y : ℂ × ℂ) : N (x + y) ≤ N x + N y := by
  simp only [N, Prod.fst_add, Prod.snd_add]
  apply max_le
  · exact le_trans (norm_add_le _ _) (add_le_add (le_max_left _ _) (le_max_left _ _))
  · have := norm_add_le x.2 y.2
    nlinarith [le_max_right ‖x.1‖ (2 * ‖x.2‖), le_max_right ‖y.1‖ (2 * ‖y.2‖)]

lemma continuous_N : Continuous N :=
  (continuous_norm.comp continuous_fst).max (continuous_const.mul (continuous_norm.comp continuous_snd))

lemma nball_mem_nhds (j : ℕ) (x : ℂ × ℂ) (hx : N x ≤ 2 ^ j / 8) :
    {y | N y ≤ 2 ^ (j + 1) / 8} ∈ 𝓝 x := by
  have hlt : N x < 2 ^ (j + 1) / 8 := by
    have : (0 : ℝ) < 2 ^ j := by positivity
    rw [pow_succ]; linarith
  exact Filter.mem_of_superset ((isOpen_lt continuous_N continuous_const).mem_nhds hlt)
    (fun y (hy : N y < _) => le_of_lt hy)

/-- Locally uniform limits from geometric bounds on every ball. -/
lemma geom_limit {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] (q : ℕ → ℂ × ℂ → E)
    (hq : ∀ j : ℕ, ∃ K : ℝ, ∀ k : ℕ, ∀ x : ℂ × ℂ, N x ≤ 2 ^ j / 8 → ‖q (k + 1) x - q k x‖ ≤ K * (1 / 2) ^ k) :
    (∀ x, Tendsto (fun k => q k x) atTop (𝓝 (limUnder atTop (fun k => q k x)))) ∧
      TendstoLocallyUniformlyOn q (fun x => limUnder atTop (fun k => q k x)) atTop Set.univ := by
  have pt : ∀ j : ℕ, ∃ K : ℝ, ∀ x : ℂ × ℂ, N x ≤ 2 ^ j / 8 →
      Tendsto (fun k => q k x) atTop (𝓝 (limUnder atTop (fun k => q k x))) ∧
      ∀ k, ‖q k x - limUnder atTop (fun k => q k x)‖ ≤ 2 * K * (1 / 2) ^ k := by
    intro j
    obtain ⟨K, h⟩ := hq j
    refine ⟨K, fun x hx => ?_⟩
    have hu : ∀ k, dist (q k x) (q (k + 1) x) ≤ K * (1 / 2) ^ k := fun k => by
      rw [dist_comm, dist_eq_norm]; exact h k x hx
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2) K (by norm_num) hu)
    have ht := tendsto_nhds_limUnder ⟨a, ha⟩
    refine ⟨ht, fun k => ?_⟩
    have := dist_le_of_le_geometric_of_tendsto (1 / 2) K (by norm_num) hu ht k
    rw [dist_eq_norm] at this
    calc _ ≤ K * (1 / 2) ^ k / (1 - 1 / 2) := this
      _ = 2 * K * (1 / 2) ^ k := by ring
  refine ⟨fun x => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := exists_ball x
    obtain ⟨K, h⟩ := pt j
    exact (h x hj).1
  · rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x _
    obtain ⟨j, hj⟩ := exists_ball x
    obtain ⟨K, h⟩ := pt (j + 1)
    refine ⟨{y | N y ≤ 2 ^ (j + 1) / 8}, by rw [nhdsWithin_univ]; exact nball_mem_nhds j x hj, ?_⟩
    have hlim : Tendsto (fun k : ℕ => 2 * K * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (2 * K)
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with k hk y hy
    rw [dist_comm, dist_eq_norm]
    exact lt_of_le_of_lt ((h y hy).2 k) hk

lemma differentiable_A : Differentiable ℂ A := by
  unfold A; fun_prop

lemma differentiable_p (k : ℕ) : Differentiable ℂ (p k) := by
  induction k with
  | zero => exact differentiable_fst
  | succ k ih =>
    have e : p (k + 1) = fun x => 4 * p k ((1 / 4 : ℂ) • x) - 4 * (p k (A x)) ^ 2 := rfl
    rw [e]
    exact ((ih.comp (differentiable_id.const_smul (1 / 4 : ℂ))).const_mul 4).sub
      (((ih.comp differentiable_A).pow 2).const_mul 4)

lemma cauchy_est {e : ℂ × ℂ → ℂ} (he : Differentiable ℂ e) (x : ℂ × ℂ) {C r : ℝ} (hr : 0 < r)
    (hC : ∀ y, ‖y - x‖ ≤ r → ‖e y‖ ≤ C) : ‖fderiv ℂ e x‖ ≤ C / r := by
  have C0 : 0 ≤ C := le_trans (norm_nonneg _) (hC x (by simp [hr.le]))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  set g : ℂ → ℂ := fun t => e (x + t • v)
  have hl : ∀ t : ℂ, HasDerivAt (fun t : ℂ => x + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hg : HasDerivAt g (fderiv ℂ e x v) 0 := by
    have := (he (x + (0 : ℂ) • v)).hasFDerivAt.comp_hasDerivAt (0 : ℂ) (hl 0)
    simp only [zero_smul, add_zero] at this
    exact this
  have hgd : Differentiable ℂ g := fun t => ((he _).hasFDerivAt.comp_hasDerivAt t (hl t)).differentiableAt
  have hest := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := r / ‖v‖) (C := C)
    (div_pos hr hv0) hgd.diffContOnCl (fun z hz => by
      apply hC
      rw [mem_sphere_zero_iff_norm] at hz
      simp [norm_smul, hz, div_mul_cancel₀ r hv0.ne'])
  rw [hg.deriv] at hest
  calc ‖fderiv ℂ e x v‖ ≤ C / (r / ‖v‖) := hest
    _ = C / r * ‖v‖ := by field_simp

lemma deriv_geom (j : ℕ) : ∃ K : ℝ, ∀ k : ℕ, ∀ x : ℂ × ℂ, N x ≤ 2 ^ j / 8 →
    ‖fderiv ℂ (p (k + 1)) x - fderiv ℂ (p k) x‖ ≤ K * (1 / 2) ^ k := by
  obtain ⟨K, M, -, -, h⟩ := grow (j + 5)
  refine ⟨K, fun k x hx => ?_⟩
  rw [← fderiv_sub (differentiable_p _ x) (differentiable_p _ x)]
  rw [← div_one (K * (1 / 2) ^ k)]
  apply cauchy_est ((differentiable_p _).sub (differentiable_p _)) x one_pos
  intro y hy
  have : N y ≤ 2 ^ (j + 5) / 8 := by
    have h1 := N_add x (y - x)
    have h2 := N_le_two_norm (y - x)
    simp only [add_sub_cancel] at h1
    have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have e : (2 : ℝ) ^ (j + 5) = 32 * 2 ^ j := by ring
    rw [e]; linarith
  exact (h k y this).1

/-- The derivative of the limit. -/
noncomputable def DP (x : ℂ × ℂ) : ℂ × ℂ →L[ℂ] ℂ := limUnder atTop (fun k => fderiv ℂ (p k) x)

lemma hasFDerivAt_P (x : ℂ × ℂ) : HasFDerivAt P (DP x) x := by
  obtain ⟨-, hu⟩ := geom_limit (fun k => fderiv ℂ (p k)) deriv_geom
  exact hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ hu
    (fun n y _ => (differentiable_p n y).hasFDerivAt) (fun y _ => tendsto_P y) (Set.mem_univ x)

lemma differentiable_P : Differentiable ℂ P := fun x => (hasFDerivAt_P x).differentiableAt

/-- The injective entire map of `ℂ²` whose image misses a point. -/
noncomputable def Psi (x : ℂ × ℂ) : ℂ × ℂ := (P x, P (A x))

lemma differentiable_Psi : Differentiable ℂ Psi :=
  differentiable_P.prodMk (differentiable_P.comp differentiable_A)

lemma AA (x : ℂ × ℂ) : A (A x) = (1 / 4 : ℂ) • x := by
  ext <;> simp [A] <;> ring

lemma F_Psi (x : ℂ × ℂ) : F (Psi x) = Psi (A x) := by
  simp only [F, Psi, AA]
  have := P_rec x
  ext
  · rfl
  · simp only; linear_combination (1 / 4 : ℂ) * this

lemma Psi_iter (m : ℕ) (x : ℂ × ℂ) : Psi (A^[m] x) = F^[m] (Psi x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, F_Psi]

lemma N_iter (m : ℕ) (x : ℂ × ℂ) : N (A^[m] x) = N x / 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', N_A, ih, pow_succ]; ring

lemma norm_le_N (y : ℂ × ℂ) : ‖y‖ ≤ N y := by
  have h1 := fst_le y
  have h2 := snd_le y
  rw [Prod.norm_def]
  exact max_le h1 (by linarith [norm_nonneg y.2])

lemma A_injective : Function.Injective A := by
  intro x y h
  simp only [A, Prod.mk.injEq] at h
  ext
  · have := h.2; field_simp at this; exact this
  · exact h.1

lemma exists_small (x : ℂ × ℂ) (c : ℝ) (hc : 0 < c) : ∃ m : ℕ, N x / 2 ^ m ≤ c := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (N x / c) (by norm_num : (1 : ℝ) < 2)
  refine ⟨m, ?_⟩
  have : (0 : ℝ) < 2 ^ m := by positivity
  rw [div_le_iff₀ this]
  rw [div_lt_iff₀ hc] at hm
  linarith

/-- The first component minus the first coordinate is small near zero. -/
lemma g_small (y : ℂ × ℂ) (hy : ‖y‖ ≤ 1 / 128) : ‖P y - y.1‖ ≤ 1 / 2048 := by
  have h1 : N y ≤ 1 / 64 := by have := N_le_two_norm y; linarith
  have := P_small y (by linarith)
  have h0 := N_nonneg y
  nlinarith

lemma lip1 {f : ℂ × ℂ → ℂ} (hf : Differentiable ℂ f)
    (hb : ∀ y : ℂ × ℂ, ‖y‖ ≤ 1 / 128 → ‖f y‖ ≤ 1 / 2048) (x y : ℂ × ℂ)
    (hx : x ∈ closedBall (0 : ℂ × ℂ) (1 / 256)) (hy : y ∈ closedBall (0 : ℂ × ℂ) (1 / 256)) :
    ‖f y - f x‖ ≤ 1 / 8 * ‖y - x‖ := by
  refine Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hf z) (fun z hz => ?_)
    (convex_closedBall _ _) hx hy
  have : (1 : ℝ) / 8 = (1 / 2048) / (1 / 256) := by norm_num
  rw [this]
  refine cauchy_est hf z (by norm_num) (fun w hw => hb w ?_)
  rw [mem_closedBall, dist_zero_right] at hz
  have := norm_sub_norm_le w z
  linarith

lemma Psi_injOn : Set.InjOn Psi (closedBall (0 : ℂ × ℂ) (1 / 256)) := by
  intro x hx y hy hxy
  simp only [Psi, Prod.mk.injEq] at hxy
  have d1 : Differentiable ℂ (fun z : ℂ × ℂ => P z - z.1) := differentiable_P.sub differentiable_fst
  have d2 : Differentiable ℂ (fun z : ℂ × ℂ => P (A z) - z.2) :=
    (differentiable_P.comp differentiable_A).sub differentiable_snd
  have l1 := lip1 d1 (fun z hz => g_small z hz) x y hx hy
  have l2 := lip1 d2 (fun z hz => by
    have : ‖A z‖ ≤ 1 / 128 := by
      have h := norm_le_N (A z); rw [N_A] at h
      have := N_le_two_norm z; linarith
    have := g_small (A z) this
    simpa [A] using this) x y hx hy
  rw [hxy.1] at l1
  rw [hxy.2] at l2
  have e1 : P y - y.1 - (P y - x.1) = -(y - x).1 := by simp
  have e2 : P (A y) - y.2 - (P (A y) - x.2) = -(y - x).2 := by simp
  rw [e1, norm_neg] at l1
  rw [e2, norm_neg] at l2
  have hn : ‖y - x‖ ≤ 1 / 8 * ‖y - x‖ := by
    rw [Prod.norm_def]; exact max_le (le_trans l1 (le_of_eq (by rw [Prod.norm_def]))) (le_trans l2 (le_of_eq (by rw [Prod.norm_def])))
  have : ‖y - x‖ = 0 := by linarith [norm_nonneg (y - x)]
  exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm

lemma Psi_injective : Function.Injective Psi := by
  intro x y hxy
  obtain ⟨m1, h1⟩ := exists_small x (1 / 256) (by norm_num)
  obtain ⟨m2, h2⟩ := exists_small y (1 / 256) (by norm_num)
  set m := max m1 m2
  have hm : ∀ z : ℂ × ℂ, ∀ mi ≤ m, N z / 2 ^ mi ≤ 1 / 256 → A^[m] z ∈ closedBall (0 : ℂ × ℂ) (1 / 256) := by
    intro z mi hmi hz
    rw [mem_closedBall, dist_zero_right]
    refine le_trans (norm_le_N _) ?_
    rw [N_iter]
    refine le_trans ?_ hz
    exact div_le_div_of_nonneg_left (N_nonneg z) (by positivity) (pow_le_pow_right₀ (by norm_num) hmi)
  have e : Psi (A^[m] x) = Psi (A^[m] y) := by rw [Psi_iter, Psi_iter, hxy]
  exact (A_injective.iterate m) (Psi_injOn (hm x m1 (le_max_left _ _) h1) (hm y m2 (le_max_right _ _) h2) e)

lemma F_fix : F (3 / 4, 3 / 4) = (3 / 4, 3 / 4) := by
  simp only [F, Prod.mk.injEq]; constructor <;> norm_num

lemma Psi_not_onto (x : ℂ × ℂ) : Psi x ≠ (3 / 4, 3 / 4) := by
  intro h
  obtain ⟨m, hm⟩ := exists_small x (1 / 8) (by norm_num)
  have e : Psi (A^[m] x) = (3 / 4, 3 / 4) := by
    rw [Psi_iter, h]; exact Function.iterate_fixed F_fix m
  set y := A^[m] x
  have hy : N y ≤ 1 / 8 := by rw [N_iter]; exact hm
  have hs := P_small y hy
  have h1 : P y = 3 / 4 := congrArg Prod.fst e
  have hf := fst_le y
  have h0 := N_nonneg y
  have : ‖P y‖ ≤ ‖y.1‖ + ‖P y - y.1‖ := by
    have := norm_add_le y.1 (P y - y.1); simpa using this
  rw [h1] at this hs
  have : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by norm_num
  nlinarith


/-- The key delta extraction. -/
lemma punctured {G : ℂ → ℂ} {L : ℂ} (h : Tendsto G (𝓝[≠] 0) (𝓝 L)) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ w : ℂ, w ≠ 0 → ‖w‖ < δ → ‖G w - L‖ < ε := by
  have := h (ball_mem_nhds L hε)
  rw [mem_map, mem_nhdsWithin_iff_eventually, Metric.eventually_nhds_iff] at this
  obtain ⟨δ, hδ, hh⟩ := this
  exact ⟨δ, hδ, fun w hw hw' => by
    have := hh (y := w) (by simpa using hw') hw
    simpa [dist_eq_norm] using this⟩

theorem inj_surj (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hi : Function.Injective f) :
    Function.Surjective f := by
  have hopen : IsOpenMap f := by
    have ha : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
    rcases ha.is_constant_or_isOpenMap with ⟨w, hw⟩ | h
    · exact absurd (hi ((hw 0).trans (hw 1).symm)) zero_ne_one
    · exact h
  -- a ball around f 0 is covered by the unit disc
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ball (f 0) ε ⊆ f '' ball 0 1 :=
    Metric.isOpen_iff.1 (hopen _ isOpen_ball) (f 0) ⟨0, mem_ball_self one_pos, rfl⟩
  have far : ∀ z : ℂ, 1 ≤ ‖z‖ → ε ≤ ‖f z - f 0‖ := by
    intro z hz
    by_contra hlt
    push Not at hlt
    obtain ⟨z', hz', he⟩ := hball (by rw [mem_ball, dist_eq_norm]; exact hlt)
    have := hi he
    rw [mem_ball, dist_zero_right] at hz'
    rw [this] at hz'; linarith
  have ne0 : ∀ z : ℂ, z ≠ 0 → f z - f 0 ≠ 0 := fun z hz h => hz (hi (sub_eq_zero.1 h))
  set G : ℂ → ℂ := fun w => (f w⁻¹ - f 0)⁻¹ with hG
  have G0 : G 0 = 0 := by simp [hG]
  have hd : ∀ᶠ w in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ G w := by
    filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
    exact (((hf _).comp w (differentiableAt_inv hw)).sub_const _).inv (ne0 _ (inv_ne_zero hw))
  have hb : IsBoundedUnder (· ≤ ·) (𝓝[≠] (0 : ℂ)) fun w => ‖G w - G 0‖ := by
    refine isBoundedUnder_of_eventually_le (a := ε⁻¹) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with
      w (hw : w ≠ 0) hw1
    rw [G0, sub_zero, hG]
    simp only [norm_inv]
    rw [mem_ball, dist_zero_right] at hw1
    have : 1 ≤ ‖w⁻¹‖ := by
      rw [norm_inv]; exact one_le_inv₀ (norm_pos_iff.2 hw) |>.2 hw1.le
    exact inv_anti₀ hε (far _ this)
  have ht := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under hd hb
  set L := limUnder (𝓝[≠] (0 : ℂ)) G
  rcases eq_or_ne L 0 with hL | hL
  · -- f is proper, so its range is closed
    have hcl : IsClosed (Set.range f) := by
      refine isClosed_of_closure_subset (fun c hc => ?_)
      obtain ⟨δ, hδ, hh⟩ := punctured ht (‖c - f 0‖ + 1)⁻¹ (by positivity)
      set R := 2 / δ
      have big : ∀ z : ℂ, R ≤ ‖z‖ → ‖c - f 0‖ + 1 < ‖f z - f 0‖ := by
        intro z hz
        have hR : 0 < R := by positivity
        have hz0 : z ≠ 0 := by
          intro h; rw [h, norm_zero] at hz; linarith
        have hw : ‖z⁻¹‖ < δ := by
          rw [norm_inv]
          have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
          rw [inv_lt_comm₀ hzpos hδ]
          have : δ⁻¹ < R := by
            simp only [R]; rw [div_eq_mul_inv]; linarith [inv_pos.2 hδ]
          linarith
        have := hh z⁻¹ (inv_ne_zero hz0) hw
        rw [hL, sub_zero, hG] at this
        simp only [inv_inv, norm_inv] at this
        have hpos : 0 < ‖f z - f 0‖ := norm_pos_iff.2 (ne0 z hz0)
        rwa [inv_lt_inv₀ hpos (by positivity)] at this
      have hK : IsClosed (f '' closedBall 0 R) :=
        ((isCompact_closedBall 0 R).image hf.continuous).isClosed
      have : c ∈ f '' closedBall 0 R := by
        refine hK.closure_subset (mem_closure_iff.2 (fun o ho hco => ?_))
        obtain ⟨y, ⟨hyo, hyb⟩, z, rfl⟩ :=
          mem_closure_iff.1 hc (o ∩ ball c 1) (ho.inter isOpen_ball) ⟨hco, mem_ball_self one_pos⟩
        refine ⟨f z, hyo, z, ?_, rfl⟩
        rw [mem_closedBall, dist_zero_right]
        by_contra hz
        push Not at hz
        have h1 := big z hz.le
        rw [mem_ball, dist_eq_norm] at hyb
        have := norm_sub_le_norm_sub_add_norm_sub (f z) c (f 0)
        linarith
      obtain ⟨z, -, rfl⟩ := this
      exact ⟨z, rfl⟩
    have hop : IsOpen (Set.range f) := by rw [← Set.image_univ]; exact hopen _ isOpen_univ
    have := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨f 0, 0, rfl⟩
    exact fun c => by
      have : c ∈ Set.range f := by rw [this]; trivial
      exact this
  · -- f is bounded, so constant
    exfalso
    obtain ⟨δ, hδ, hh⟩ := punctured ht (‖L‖ / 2) (by positivity)
    set R := 2 / δ
    have outer : ∀ z : ℂ, R ≤ ‖z‖ → ‖f z‖ ≤ ‖f 0‖ + 2 / ‖L‖ := by
      intro z hz
      have hR : 0 < R := by positivity
      have hz0 : z ≠ 0 := by
        intro h; rw [h, norm_zero] at hz; linarith
      have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have hw : ‖z⁻¹‖ < δ := by
        rw [norm_inv, inv_lt_comm₀ hzpos hδ]
        have : δ⁻¹ < R := by
          simp only [R]; rw [div_eq_mul_inv]; linarith [inv_pos.2 hδ]
        linarith
      have := hh z⁻¹ (inv_ne_zero hz0) hw
      rw [hG] at this
      simp only [inv_inv] at this
      have hpos : 0 < ‖f z - f 0‖ := norm_pos_iff.2 (ne0 z hz0)
      have hL0 : 0 < ‖L‖ := norm_pos_iff.2 hL
      have h1 : ‖L‖ / 2 ≤ ‖(f z - f 0)⁻¹‖ := by
        have := norm_sub_norm_le L (f z - f 0)⁻¹
        rw [norm_sub_rev] at this; linarith
      rw [norm_inv] at h1
      have h2 : ‖f z - f 0‖ ≤ 2 / ‖L‖ := by
        rw [le_div_iff₀ hL0]
        have := (le_inv_comm₀ (by positivity) hpos).1 h1
        rw [inv_div] at this
        rw [le_div_iff₀ (by positivity)] at this
        linarith
      have := norm_le_insert' (f z) (f 0)
      have := norm_sub_norm_le (f z) (f 0)
      linarith
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      hf.continuous.continuousOn
    have hbd : Bornology.IsBounded (Set.range f) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨max C (‖f 0‖ + 2 / ‖L‖), ?_⟩
      rintro _ ⟨z, rfl⟩
      rcases le_or_gt ‖z‖ R with h | h
      · exact le_max_of_le_left (hC z (by rw [mem_closedBall, dist_zero_right]; exact h))
      · exact le_max_of_le_right (outer z h.le)
    exact zero_ne_one (hi (hf.apply_eq_apply_of_bounded hbd 0 1))


lemma pair_diff (k : ℕ) : Differentiable ℂ (fun x : Fin (k + 2) → ℂ => (x 0, x 1)) :=
  (differentiable_apply 0).prodMk (differentiable_apply 1)

/-- The map of `ℂ^(k+2)`: `Psi` on the first two coordinates, the identity on the others. -/
noncomputable def bigMap (k : ℕ) (x : Fin (k + 2) → ℂ) : Fin (k + 2) → ℂ := fun i =>
  if i = 0 then (Psi (x 0, x 1)).1 else if i = 1 then (Psi (x 0, x 1)).2 else x i

lemma one_ne (k : ℕ) : (1 : Fin (k + 2)) ≠ 0 := by simp

lemma bigMap_diff (k : ℕ) : Differentiable ℂ (bigMap k) := by
  refine differentiable_pi.2 (fun i => ?_)
  by_cases h0 : i = 0
  · simp only [bigMap, h0, if_true]
    exact differentiable_fst.comp (differentiable_Psi.comp (pair_diff k))
  · by_cases h1 : i = 1
    · simp only [bigMap, h1, if_true, one_ne k, if_false]
      exact differentiable_snd.comp (differentiable_Psi.comp (pair_diff k))
    · simp only [bigMap, h0, h1, if_false]
      exact differentiable_apply i

lemma bigMap_inj (k : ℕ) : Function.Injective (bigMap k) := by
  intro x y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [bigMap, if_true, one_ne k, if_false] at h0 h1
  have hp : Psi (x 0, x 1) = Psi (y 0, y 1) := Prod.ext h0 h1
  have e := Psi_injective hp
  simp only [Prod.mk.injEq] at e
  funext i
  by_cases i0 : i = 0
  · rw [i0]; exact e.1
  · by_cases i1 : i = 1
    · rw [i1]; exact e.2
    · have := congrFun h i
      simpa [bigMap, i0, i1] using this

lemma bigMap_not_onto (k : ℕ) : ¬ Function.Surjective (bigMap k) := by
  intro hs
  obtain ⟨x, hx⟩ := hs (fun i => if i = 0 then 3 / 4 else if i = 1 then 3 / 4 else 0)
  have h0 := congrFun hx 0
  have h1 := congrFun hx 1
  simp only [bigMap, if_true, one_ne k, if_false] at h0 h1
  exact Psi_not_onto (x 0, x 1) (Prod.ext h0 h1)

theorem answer (n : ℕ) : (∀ f : (Fin n → ℂ) → (Fin n → ℂ), Differentiable ℂ f →
    Function.Injective f → Function.Surjective f) ↔ n ≤ 1 := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact bigMap_not_onto k (h _ (bigMap_diff k) (bigMap_inj k))
  · intro hn f hf hi
    rcases Nat.lt_or_ge n 1 with h | h
    · obtain rfl : n = 0 := by omega
      intro y; exact ⟨y, Subsingleton.elim _ _⟩
    · obtain rfl : n = 1 := by omega
      set e : (Fin 1 → ℂ) ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
      have hg : Differentiable ℂ (fun z : ℂ => e (f (e.symm z))) :=
        e.differentiable.comp (hf.comp e.symm.differentiable)
      have hgi : Function.Injective (fun z : ℂ => e (f (e.symm z))) :=
        e.injective.comp (hi.comp e.symm.injective)
      intro y
      obtain ⟨z, hz⟩ := inj_surj _ hg hgi (e y)
      exact ⟨e.symm z, e.injective hz⟩

end OMA.P_mo_251612_c2

open OMA.P_mo_251612_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_251612_c2.main := answer
