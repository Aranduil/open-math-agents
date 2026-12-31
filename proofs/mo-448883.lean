import OMAStatements.S_mo_448883

open Filter MeasureTheory Set
open scoped Topology

namespace OMA.P_mo_448883

noncomputable def w (q : ℚ) : ℝ := (1 / 2 : ℝ) ^ (Encodable.encode q)

theorem w_pos (q : ℚ) : 0 < w q := by unfold w; positivity

theorem w_summable : Summable w :=
  summable_geometric_two.comp_injective Encodable.encode_injective

noncomputable def J (x : ℝ) (q : ℚ) : ℝ := if (q : ℝ) < x then w q else 0

theorem J_nonneg (x : ℝ) (q : ℚ) : 0 ≤ J x q := by
  unfold J; split_ifs
  · exact (w_pos q).le
  · exact le_rfl

theorem J_summable (x : ℝ) : Summable (J x) :=
  w_summable.of_nonneg_of_le (J_nonneg x) (fun q => by
    unfold J; split_ifs
    · exact le_rfl
    · exact (w_pos q).le)

theorem J_mono {x y : ℝ} (hxy : x ≤ y) (q : ℚ) : J x q ≤ J y q := by
  unfold J
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans_le hxy) h2
  · exact (w_pos q).le
  · exact le_rfl

noncomputable def F (x : ℝ) : ℝ := x + ∑' q, J x q

theorem G_mono : Monotone (fun x => ∑' q, J x q) := fun x y hxy =>
  (J_summable x).tsum_le_tsum (J_mono hxy) (J_summable y)

theorem F_mono : Monotone F := fun x y hxy => add_le_add hxy (G_mono hxy)

theorem F_jump (q : ℚ) (y : ℝ) (hy : (q : ℝ) < y) : F q + w q ≤ F y := by
  unfold F
  have h1 : ∑' r, J y r - ∑' r, J q r = ∑' r, (J y r - J q r) :=
    ((J_summable y).tsum_sub (J_summable q)).symm
  have h2 : J y q - J q q ≤ ∑' r, (J y r - J q r) :=
    ((J_summable y).sub (J_summable q)).le_tsum q
      (fun r _ => sub_nonneg.mpr (J_mono hy.le r))
  have h3 : J y q - J q q = w q := by
    unfold J; simp [hy]
  linarith

theorem F_not_diff (q : ℚ) : ¬ DifferentiableAt ℝ F q := by
  intro hd
  have hc := hd.continuousAt
  have ht : Tendsto F (𝓝[>] (q : ℝ)) (𝓝 (F q)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ y in 𝓝[>] (q : ℝ), F y < F q + w q :=
    ht.eventually (gt_mem_nhds (by linarith [w_pos q]))
  have hev2 : ∀ᶠ y in 𝓝[>] (q : ℝ), (q : ℝ) < y := self_mem_nhdsWithin
  obtain ⟨y, hy1, hy2⟩ := (hev.and hev2).exists
  linarith [F_jump q y hy2]

theorem deriv_F_ge (x : ℝ) (hd : DifferentiableAt ℝ F x) : 1 ≤ deriv F x := by
  have hG : (fun x => ∑' q, J x q) = fun x => F x - x := by
    funext x; unfold F; ring
  have hGd : DifferentiableAt ℝ (fun x => F x - x) x := hd.sub differentiableAt_id
  have h0 : 0 ≤ deriv (fun x => F x - x) x := by
    rw [← hG]; exact G_mono.deriv_nonneg
  have hD : HasDerivAt (fun x => F x - x) (deriv F x - 1) x :=
    hd.hasDerivAt.sub (hasDerivAt_id x)
  rw [hD.deriv] at h0
  linarith

theorem dense_diff (a b : ℝ) (hab : a < b) : ∃ z ∈ Ioo a b, DifferentiableAt ℝ F z := by
  by_contra hcon
  push_neg at hcon
  have h0 : volume {x | ¬ DifferentiableAt ℝ F x} = 0 := ae_iff.mp F_mono.ae_differentiableAt
  have h1 : volume (Ioo a b) = 0 := measure_mono_null (fun z hz => hcon z hz) h0
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
  linarith

end OMA.P_mo_448883

open OMA.P_mo_448883 in
theorem OMA.solution : type_of% @OMA.S_mo_448883.main := by
  refine ⟨fun f _ => measurable_deriv f, F, F_mono.ae_differentiableAt, ?_⟩
  rintro ⟨u, hu, hlim⟩
  let S : ℕ → Set ℝ := fun N => ⋂ n, {x | |u (N + n) x - u N x| ≤ 1 / 4}
  have hS : ∀ N, IsClosed (S N) := fun N =>
    isClosed_iInter fun n => isClosed_le
      (((hu (N + n)).sub (hu N)).abs) continuous_const
  have hU : ⋃ N, S N = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hlim x) (1 / 8) (by norm_num)
    refine mem_iUnion.mpr ⟨N, mem_iInter.mpr fun n => ?_⟩
    have h1 := hN (N + n) (by omega)
    have h2 := hN N le_rfl
    rw [Real.dist_eq] at h1 h2
    show |u (N + n) x - u N x| ≤ 1 / 4
    calc |u (N + n) x - u N x| = |(u (N + n) x - deriv F x) - (u N x - deriv F x)| := by ring_nf
      _ ≤ |u (N + n) x - deriv F x| + |u N x - deriv F x| := abs_sub _ _
      _ ≤ 1 / 4 := by linarith
  obtain ⟨N, x0, hx0⟩ := nonempty_interior_of_iUnion_of_closed hS hU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x0 hx0
  have hclose : ∀ z ∈ Metric.ball x0 ε, |deriv F z - u N z| ≤ 1 / 4 := by
    intro z hz
    have hzS : z ∈ S N := interior_subset (hball hz)
    have hb : ∀ n, |u (N + n) z - u N z| ≤ 1 / 4 := fun n => mem_iInter.mp hzS n
    have ht0 := (((hlim z).comp (tendsto_add_atTop_nat N)).sub_const (u N z)).abs
    have ht : Tendsto (fun n => |u (N + n) z - u N z|) atTop (𝓝 (|deriv F z - u N z|)) := by
      refine Tendsto.congr (fun n => ?_) ht0
      simp only [Function.comp_apply, add_comm n N]
    exact le_of_tendsto' ht hb
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x0 - ε < x0 + ε by linarith)
  have hqball : (q : ℝ) ∈ Metric.ball x0 ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have hq0 : deriv F q = 0 := deriv_zero_of_not_differentiableAt (F_not_diff q)
  have huq : |u N q| ≤ 1 / 4 := by
    have := hclose q hqball
    rwa [hq0, zero_sub, abs_neg] at this
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (hu N).continuousAt (1 / 4) (by norm_num)
  obtain ⟨z, hz, hzd⟩ := dense_diff (max (q - δ) (x0 - ε)) (min (q + δ) (x0 + ε))
    (by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
  rw [mem_Ioo, max_lt_iff, lt_min_iff] at hz
  have hzball : z ∈ Metric.ball x0 ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have hzq : dist z q < δ := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have h1 := hcont hzq
  rw [Real.dist_eq] at h1
  have h2 := hclose z hzball
  have h3 := deriv_F_ge z hzd
  have h4 := abs_lt.mp h1
  have h5 := abs_le.mp h2
  have h6 := abs_le.mp huq
  linarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]
