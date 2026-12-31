import OMAReductions.R_pointwise_multiple_ergodic_averages_arithmetic_progressions_R1_H2_R1

open Filter Topology MeasureTheory

/-- Approximate by assigning each point to the first ball of a finite cover. -/
private lemma quantize {X : Type} [MeasurableSpace X] {g : X → ℂ} (hg : Measurable g)
    {C : ℝ} (hb : ∀ x, ‖g x‖ ≤ C) {δ : ℝ} (hd : 0 < δ) :
    ∃ q : SimpleFunc X ℂ, ∀ x, ‖g x - q x‖ ≤ δ := by
  classical
  obtain ⟨s, hs⟩ := (isCompact_closedBall (0 : ℂ) C).elim_finite_subcover
    (fun c : ℂ => Metric.ball c δ) (fun _ => Metric.isOpen_ball)
    (fun z _ => Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self hd⟩)
  have cover (t : Finset ℂ) : ∃ q : SimpleFunc X ℂ, ∀ x,
      g x ∈ ⋃ c ∈ t, Metric.ball c δ → ‖g x - q x‖ ≤ δ := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert c t _ ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨SimpleFunc.piecewise (g ⁻¹' Metric.ball c δ)
        (hg Metric.isOpen_ball.measurableSet) (SimpleFunc.const _ c) q, ?_⟩
      intro x hx
      rw [SimpleFunc.coe_piecewise]
      by_cases h : g x ∈ Metric.ball c δ
      · simp only [Set.piecewise, Set.mem_preimage, h, if_true, SimpleFunc.const_apply]
        exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using h)
      · simp only [Set.piecewise, Set.mem_preimage, h, if_false]
        apply hq
        simpa [h] using hx
  obtain ⟨q, hq⟩ := cover s
  exact ⟨q, fun x => hq x (hs (by simpa [Metric.mem_closedBall] using hb x))⟩

private lemma weighted_bound {X : Type} {w : ℕ → ℂ} {C : ℝ} (hw : ∀ n, ‖w n‖ ≤ C)
    (y : ℕ → X) {g q : X → ℂ} {δ : ℝ} (hq : ∀ x, ‖g x - q x‖ ≤ δ)
    (N : ℕ) (hN : 0 < N) :
    dist ((∑ n ∈ Finset.Icc 1 N, w n * g (y n)) / (N : ℂ))
      ((∑ n ∈ Finset.Icc 1 N, w n * q (y n)) / (N : ℂ)) ≤ C * δ := by
  rw [dist_eq_norm, ← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast,
    div_le_iff₀ (Nat.cast_pos.mpr hN)]
  calc
    _ ≤ ∑ _n ∈ Finset.Icc 1 N, C * δ := by
      apply norm_sum_le_of_le
      intro n _
      rw [← mul_sub, norm_mul]
      exact mul_le_mul (hw n) (hq _) (norm_nonneg _) ((norm_nonneg _).trans (hw n))
    _ = _ := by simp [Nat.card_Icc, mul_comm]

theorem OMA.solution : OMA.R_pointwise_multiple_ergodic_averages_arithmetic_progressions_R1_H2_R1.H1 := by
  intro X _ μ _ w y hw hA g hg hb
  classical
  let M := fun (q : X → ℂ) (x : X) (N : ℕ) =>
    (∑ n ∈ Finset.Icc 1 N, w x n * q (y x n)) / (N : ℂ)
  have simple (q : SimpleFunc X ℂ) : ∀ᵐ x ∂μ, ∃ L : ℂ, Tendsto (M q x) atTop (𝓝 L) := by
    induction q using SimpleFunc.induction with
    | @const c A ha =>
      filter_upwards [hA A ha] with x hx
      obtain ⟨L, hL⟩ := hx
      refine ⟨L * c, (hL.mul_const c).congr (fun N => ?_)⟩
      dsimp only [M]
      rw [div_mul_eq_mul_div, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro n _
      by_cases h : y x n ∈ A <;> simp [SimpleFunc.coe_piecewise, Set.indicator, h]
    | add _ ih₁ ih₂ =>
      filter_upwards [ih₁, ih₂] with x hx hy
      obtain ⟨L, hL⟩ := hx
      obtain ⟨K, hK⟩ := hy
      refine ⟨L + K, (hL.add hK).congr (fun N => ?_)⟩
      simp [M, mul_add, Finset.sum_add_distrib, add_div]
  obtain ⟨C, hC⟩ := hb
  choose q hq using fun r : ℕ => quantize hg hC (show (0 : ℝ) < 1 / ((r : ℝ) + 1) by positivity)
  filter_upwards [ae_all_iff.mpr (fun r => simple (q r))] with x hx
  obtain ⟨B, hB⟩ := hw x
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have he := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul B
  rw [mul_zero] at he
  obtain ⟨r, hr⟩ := (he.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))).exists
  obtain ⟨L, hL⟩ := hx r
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hL.cauchySeq (ε / 3) (by positivity)
  refine ⟨N + 1, fun m hm n hn => ?_⟩
  have hm' : dist (M g x m) (M (q r) x m) < ε / 3 :=
    lt_of_le_of_lt (weighted_bound hB (y x) (hq r) m (by omega)) hr
  have hn' : dist (M g x n) (M (q r) x n) < ε / 3 :=
    lt_of_le_of_lt (weighted_bound hB (y x) (hq r) n (by omega)) hr
  have hmn := hN m (by omega) n (by omega)
  rw [dist_comm] at hn'
  exact lt_of_le_of_lt (dist_triangle4 (M g x m) (M (q r) x m) (M (q r) x n) (M g x n))
    (by linarith only [hm', hn', hmn])
