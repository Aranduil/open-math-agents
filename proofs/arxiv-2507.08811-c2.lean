import OMAStatements.S_arxiv_2507_08811_c2

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace OMA.P_arxiv_2507_08811_c2

/-! ### Part 1: Closed and open window-mass supremum for a probability measure on `ℝ` -/

private noncomputable def winOpen (ρ : Measure ℝ) (δ c : ℝ) : ℝ≥0∞ :=
  ρ {u | |c + u| < δ}

private noncomputable def winClosed (ρ : Measure ℝ) (δ c : ℝ) : ℝ≥0∞ :=
  ρ {u | |c + u| ≤ δ}

private noncomputable def supOpen (ρ : Measure ℝ) (δ : ℝ) : ℝ≥0∞ :=
  ⨆ c : ℝ, winOpen ρ δ c

private noncomputable def supClosed (ρ : Measure ℝ) (δ : ℝ) : ℝ≥0∞ :=
  ⨆ c : ℝ, winClosed ρ δ c

private lemma winOpen_eq_rat_sup (ρ : Measure ℝ) (δ : ℝ) :
    supOpen ρ δ = ⨆ r : ℚ, winOpen ρ δ (r : ℝ) := by
  refine le_antisymm ?_ (iSup_le fun r => le_iSup (fun c : ℝ => winOpen ρ δ c) (r : ℝ))
  refine iSup_le fun c => ?_
  have hUnion : {u : ℝ | |c + u| < δ} ⊆ ⋃ r : ℚ, {u : ℝ | |(r : ℝ) + u| < δ} := by
    intro u hu
    have hgap : 0 < δ - |c + u| := sub_pos.mpr hu
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show c - (δ - |c + u|) < c + (δ - |c + u|) by linarith)
    refine Set.mem_iUnion.mpr ⟨r, ?_⟩
    have habs : |(r : ℝ) - c| < δ - |c + u| := abs_lt.mpr ⟨by linarith, by linarith⟩
    have htri : |(r : ℝ) + u| ≤ |(r : ℝ) - c| + |c + u| := by
      have h := abs_add_le ((r : ℝ) - c) (c + u)
      rwa [show ((r : ℝ) - c) + (c + u) = (r : ℝ) + u by ring] at h
    simp only [Set.mem_ofPred_eq] at hu ⊢
    linarith
  -- Actually `winOpen ρ δ c = ⨆ k : ℕ, ρ {u | |c + u| < δ - 1/(k+1)}`!
  have hsub_seq : (⋃ k : ℕ, {u : ℝ | |c + u| < δ - 1 / (k + 1 : ℝ)}) = {u : ℝ | |c + u| < δ} := by
    ext u; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩; linarith [show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity]
    · intro hu; obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hu)
      exact ⟨k, by linarith⟩
  have htend : Tendsto (fun k : ℕ => ρ {u : ℝ | |c + u| < δ - 1 / (k + 1 : ℝ)}) atTop
      (𝓝 (ρ {u : ℝ | |c + u| < δ})) := by
    have h := tendsto_measure_iUnion_atTop (μ := ρ)
      (s := fun k : ℕ => {u : ℝ | |c + u| < δ - 1 / (k + 1 : ℝ)})
      (fun i j hij u hu => by
        have h1 : (1 : ℝ) / (j + 1 : ℝ) ≤ 1 / (i + 1 : ℝ) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
        dsimp only [Set.mem_ofPred_eq] at hu ⊢
        exact lt_of_lt_of_le hu (by linarith))
    change Tendsto (fun k : ℕ => ρ {u : ℝ | |c + u| < δ - 1 / (k + 1 : ℝ)}) atTop
      (𝓝 (ρ (⋃ k : ℕ, {u : ℝ | |c + u| < δ - 1 / (k + 1 : ℝ)}))) at h
    rwa [hsub_seq] at h
  refine le_of_tendsto htend (Eventually.of_forall fun k => ?_)
  have hpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show c - 1 / (k + 1 : ℝ) < c + 1 / (k + 1 : ℝ) by linarith)
  have habs : |(r : ℝ) - c| < 1 / (k + 1 : ℝ) := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hmono : {u : ℝ | |c + u| < δ - 1 / (k + 1 : ℝ)} ⊆ {u : ℝ | |(r : ℝ) + u| < δ} := by
    intro u hu
    have htri : |(r : ℝ) + u| ≤ |(r : ℝ) - c| + |c + u| := by
      have h := abs_add_le ((r : ℝ) - c) (c + u)
      rwa [show ((r : ℝ) - c) + (c + u) = (r : ℝ) + u by ring] at h
    simp only [Set.mem_ofPred_eq] at hu ⊢
    linarith
  exact le_trans (measure_mono hmono) (le_iSup (fun q : ℚ => winOpen ρ δ (q : ℝ)) r)

private lemma supClosed_pos (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {δ : ℝ} (hδ : 0 < δ) :
    0 < supClosed ρ δ := by
  have huniv : (⋃ z : ℤ, {u : ℝ | |(-(z : ℝ) * δ - δ / 2) + u| ≤ δ}) = Set.univ := by
    ext u; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨⌊u / δ⌋, ?_⟩
    have h1 : (⌊u / δ⌋ : ℝ) ≤ u / δ := Int.floor_le _
    have h2 : u / δ < (⌊u / δ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hm1 : (⌊u / δ⌋ : ℝ) * δ ≤ u := (le_div_iff₀ hδ).mp h1
    have hm2 : u < (⌊u / δ⌋ : ℝ) * δ + δ := by
      have := (div_lt_iff₀ hδ).mp h2; linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  by_contra h0
  have hzero : supClosed ρ δ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
  have hnull : ∀ z : ℤ, ρ {u : ℝ | |(-(z : ℝ) * δ - δ / 2) + u| ≤ δ} = 0 := fun z =>
    nonpos_iff_eq_zero.mp (hzero ▸ le_iSup (fun c => winClosed ρ δ c) (-(z : ℝ) * δ - δ / 2))
  have h1 : ρ Set.univ = 0 := by rw [← huniv]; exact measure_iUnion_null hnull
  rw [measure_univ] at h1
  exact one_ne_zero h1

/-- Tightness: for any probability measure `ρ` on `ℝ` and `ε > 0`, there is `M > 0` with
`ρ (Icc (-M) M)ᶜ < ε`. -/
private lemma exists_tight_bound (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ρ (Icc (-M) M)ᶜ < ε := by
  have htend : Tendsto (fun n : ℕ => ρ (Icc (-(n : ℝ)) (n : ℝ))ᶜ) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := ρ)
      (s := fun n : ℕ => (Icc (-(n : ℝ)) (n : ℝ))ᶜ)
      (fun _ => measurableSet_Icc.compl.nullMeasurableSet)
      (fun i j hij u hu hmem => hu ⟨by linarith [hmem.1, Nat.cast_le (α := ℝ).mpr hij],
                                     by linarith [hmem.2, Nat.cast_le (α := ℝ).mpr hij]⟩)
      ⟨0, measure_ne_top ρ _⟩
    have hempty : (⋂ n : ℕ, (Icc (-(n : ℝ)) (n : ℝ))ᶜ) = ∅ := by
      ext u; simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      intro hall; obtain ⟨n, hn⟩ := exists_nat_ge |u|
      exact hall n (abs_le.mp hn)
    change Tendsto (fun n : ℕ => ρ (Icc (-(n : ℝ)) (n : ℝ))ᶜ) atTop
      (𝓝 (ρ (⋂ n : ℕ, (Icc (-(n : ℝ)) (n : ℝ))ᶜ))) at h
    rwa [hempty, measure_empty] at h
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  refine ⟨(N : ℝ) + 1, by positivity, lt_of_le_of_lt (measure_mono ?_) hN⟩
  intro u hu hmem
  exact hu ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- Reverse-Fatou compactness lemma: if `c_k` satisfy `S ≤ ρ {u | |c_k + u| < δ + 1/(k+1)} + 1/(k+1)`
with `S > 0`, and `c_k ≤ a + 1/(k+1)` (optional bound), then some limit point `c*` satisfies
`S ≤ ρ {u | |c* + u| ≤ δ}` (and `c* ≤ a`). -/
private lemma closed_win_limit_point (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {δ : ℝ} (hδ : 0 < δ) {S : ℝ≥0∞} (hS : 0 < S)
    {c : ℕ → ℝ}
    (hc : ∀ k : ℕ, S ≤ ρ {u | |c k + u| < δ + 1 / (k + 1 : ℝ)} + ENNReal.ofReal (1 / (k + 1 : ℝ))) :
    ∃ cstar : ℝ, S ≤ winClosed ρ δ cstar ∧
      (∀ a : ℝ, (∀ k : ℕ, c k ≤ a + 1 / (k + 1 : ℝ)) → cstar ≤ a) := by
  have hS_half : 0 < S / 2 := ENNReal.div_pos hS.ne' ENNReal.ofNat_ne_top
  obtain ⟨M, hM, hM_tail⟩ := exists_tight_bound ρ (show 0 < min (S / 2) (1 / 2) from
    lt_min hS_half (by norm_num))
  have hS_ne_top : S ≠ ⊤ := by
    by_contra ht
    -- Wait: `S ≤ 1 + 1 = 2 < ⊤`!
    have h0 := hc 0
    rw [ht] at h0
    have hle1 : ρ {u | |c 0 + u| < δ + 1 / ((0 : ℕ) + 1 : ℝ)} ≤ 1 := by
      simpa [measure_univ] using measure_mono (μ := ρ) (subset_univ _)
    have hle2 : ENNReal.ofReal (1 / ((0 : ℕ) + 1 : ℝ)) = 1 := by norm_num
    have hle_two : (⊤ : ℝ≥0∞) ≤ 2 := by
      calc (⊤ : ℝ≥0∞)
          ≤ ρ {u | |c 0 + u| < δ + 1 / ((0 : ℕ) + 1 : ℝ)} + ENNReal.ofReal (1 / ((0 : ℕ) + 1 : ℝ)) := h0
        _ ≤ 1 + 1 := by rw [hle2]; exact add_le_add hle1 le_rfl
        _ = 2 := by norm_num
    exact absurd (top_le_iff.mp hle_two) ENNReal.ofNat_ne_top
  have hS_pos_r : 0 < S.toReal := ENNReal.toReal_pos hS.ne' hS_ne_top
  -- Actually pick `M` with `ρ (Icc (-M) M)ᶜ < ENNReal.ofReal (S.toReal / 2)`.
  obtain ⟨M', hM', hM'_tail⟩ := exists_tight_bound ρ (ENNReal.ofReal_pos.mpr (by linarith : 0 < S.toReal / 2))
  -- For all large `k`, `|c k| ≤ M' + δ + 2`.
  obtain ⟨K0, hK0⟩ := exists_nat_gt (4 / S.toReal)
  have hbdd : ∀ k : ℕ, K0 ≤ k → |c k| ≤ M' + δ + 2 := by
    intro k hk
    by_contra hbig
    have hbig' : M' + δ + 2 < |c k| := not_le.mp hbig
    have hsub : {u : ℝ | |c k + u| < δ + 1 / (k + 1 : ℝ)} ⊆ (Icc (-M') M')ᶜ := by
      intro u hu ⟨h1, h2⟩
      have hu_abs : |u| ≤ M' := abs_le.mpr ⟨h1, h2⟩
      have htri : |c k| ≤ |c k + u| + |u| := by
        have := abs_add_le (c k + u) (-u)
        simpa [add_neg_cancel_right] using this
      have hk1 : 1 / (k + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      simp only [Set.mem_ofPred_eq] at hu
      linarith
    have hle_m : ρ {u | |c k + u| < δ + 1 / (k + 1 : ℝ)} ≤ ENNReal.ofReal (S.toReal / 2) :=
      le_trans (measure_mono hsub) hM'_tail.le
    have h1k : 1 / (k + 1 : ℝ) < S.toReal / 4 := by
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 4)]
      have : 4 / S.toReal < (k : ℝ) := lt_of_lt_of_le hK0 (Nat.cast_le.mpr hk)
      have := (div_lt_iff₀ hS_pos_r).mp this
      nlinarith
    have hle_S := le_trans (hc k) (add_le_add hle_m (ENNReal.ofReal_le_ofReal h1k.le))
    have hr : S.toReal ≤ S.toReal / 2 + S.toReal / 4 := by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hle_S
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)] at this
      exact this
    linarith
  have hmem : ∀ n : ℕ, c (n + K0) ∈ Icc (-(M' + δ + 2)) (M' + δ + 2) := fun n =>
    abs_le.mp (hbdd (n + K0) (Nat.le_add_left _ _))
  obtain ⟨cstar, _, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hmem
  refine ⟨cstar, ?_, ?_⟩
  · -- Show `S ≤ ρ {u | |cstar + u| ≤ δ}` via shrinking closed intervals `|cstar + u| ≤ δ + 1/(m+1)`.
    have hstep : ∀ m : ℕ, S ≤ ρ {u | |cstar + u| ≤ δ + 1 / (m + 1 : ℝ)} := by
      intro m
      have hη : (0 : ℝ) < 1 / (2 * (m + 1 : ℝ)) := by positivity
      have hev_c : ∀ᶠ n : ℕ in atTop, |c (φ n + K0) - cstar| < 1 / (2 * (m + 1 : ℝ)) := by
        have := hφ_lim.eventually (Metric.ball_mem_nhds cstar hη)
        filter_upwards [this] with n hn
        simpa [Real.dist_eq] using hn
      have hle_m : ∀ ε : ℝ, 0 < ε →
          S ≤ ρ {u | |cstar + u| ≤ δ + 1 / (m + 1 : ℝ)} + ENNReal.ofReal ε := by
        intro ε hε
        obtain ⟨N1, hN1⟩ := exists_nat_gt (2 * (m + 1 : ℝ))
        obtain ⟨N2, hN2⟩ := exists_nat_gt (1 / ε)
        have hev_ge : ∀ᶠ n : ℕ in atTop, max N1 N2 ≤ n := eventually_ge_atTop _
        obtain ⟨n, hn_c, hn_ge⟩ := (hev_c.and hev_ge).exists
        have hφ_ge : n ≤ φ n := hφ_mono.id_le n
        have hk1 : 1 / ((φ n + K0 : ℕ) + 1 : ℝ) < 1 / (2 * (m + 1 : ℝ)) := by
          have : 2 * (m + 1 : ℝ) < (n : ℝ) := lt_of_lt_of_le hN1 (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn_ge))
          exact one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith [Nat.cast_le (α := ℝ).mpr hφ_ge, Nat.cast_nonneg (α := ℝ) K0])
        have hk2 : 1 / ((φ n + K0 : ℕ) + 1 : ℝ) ≤ ε := by
          have : 1 / ε < (n : ℝ) := lt_of_lt_of_le hN2 (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn_ge))
          have hlt : 1 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp this
          rw [div_le_iff₀ (by positivity)]
          have hle_n : (n : ℝ) ≤ ((φ n + K0 : ℕ) : ℝ) + 1 := by
            push_cast; linarith [Nat.cast_le (α := ℝ).mpr hφ_ge, Nat.cast_nonneg (α := ℝ) K0]
          have hlt' : 1 < (((φ n + K0 : ℕ) : ℝ) + 1) * ε :=
            lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hle_n hε.le)
          linarith
        have hsub : {u : ℝ | |c (φ n + K0) + u| < δ + 1 / ((φ n + K0 : ℕ) + 1 : ℝ)} ⊆
            {u : ℝ | |cstar + u| ≤ δ + 1 / (m + 1 : ℝ)} := by
          intro u hu
          have htri : |cstar + u| ≤ |c (φ n + K0) - cstar| + |c (φ n + K0) + u| := by
            have h := abs_add_le (cstar - c (φ n + K0)) (c (φ n + K0) + u)
            rw [show (cstar - c (φ n + K0)) + (c (φ n + K0) + u) = cstar + u by ring,
                abs_sub_comm cstar (c (φ n + K0))] at h
            exact h
          have hsum : 1 / (2 * (m + 1 : ℝ)) + 1 / (2 * (m + 1 : ℝ)) = 1 / (m + 1 : ℝ) := by
            field_simp; ring
          simp only [Set.mem_ofPred_eq] at hu ⊢
          linarith
        exact le_trans (hc (φ n + K0)) (add_le_add (measure_mono hsub) (ENNReal.ofReal_le_ofReal hk2))
      have htend_e : Tendsto (fun j : ℕ => ρ {u | |cstar + u| ≤ δ + 1 / (m + 1 : ℝ)} +
          ENNReal.ofReal (1 / (j + 1 : ℝ))) atTop
          (𝓝 (ρ {u | |cstar + u| ≤ δ + 1 / (m + 1 : ℝ)} + 0)) := by
        refine tendsto_const_nhds.add ?_
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using ge_of_tendsto htend_e (Eventually.of_forall fun j => hle_m (1 / (j + 1 : ℝ)) (by positivity))
    have htend : Tendsto (fun m : ℕ => ρ {u | |cstar + u| ≤ δ + 1 / (m + 1 : ℝ)}) atTop
        (𝓝 (ρ {u | |cstar + u| ≤ δ})) := by
      have h := tendsto_measure_iInter_atTop (μ := ρ)
        (s := fun m : ℕ => {u : ℝ | |cstar + u| ≤ δ + 1 / (m + 1 : ℝ)})
        (fun m => (measurableSet_le (continuous_abs.comp (continuous_const.add continuous_id)).measurable measurable_const).nullMeasurableSet)
        (fun i j hij u hu => by
          have h1 : (1 : ℝ) / (j + 1 : ℝ) ≤ 1 / (i + 1 : ℝ) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
          dsimp only [Set.mem_ofPred_eq] at hu ⊢
          exact le_trans hu (by linarith))
        ⟨0, measure_ne_top ρ _⟩
      have hInter : (⋂ m : ℕ, {u : ℝ | |cstar + u| ≤ δ + 1 / (m + 1 : ℝ)}) = {u : ℝ | |cstar + u| ≤ δ} := by
        ext u; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        constructor
        · intro h; by_contra hgt
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr (not_le.mp hgt))
          linarith [h m]
        · intro h m; linarith [show (0 : ℝ) < 1 / (m + 1 : ℝ) by positivity]
      change Tendsto (fun m : ℕ => ρ {u : ℝ | |cstar + u| ≤ δ + 1 / (m + 1 : ℝ)}) atTop
        (𝓝 (ρ (⋂ m : ℕ, {u : ℝ | |cstar + u| ≤ δ + 1 / (m + 1 : ℝ)}))) at h
      rwa [hInter] at h
    exact ge_of_tendsto htend (Eventually.of_forall hstep)
  · intro a ha
    have hlim_a : Tendsto (fun n : ℕ => a + 1 / ((φ n + K0 : ℕ) + 1 : ℝ)) atTop (𝓝 a) := by
      have hsub : Tendsto (fun n : ℕ => ((φ n + K0 : ℕ) : ℝ) + 1) atTop atTop :=
        tendsto_atTop_mono (fun n => by
          have : n + 1 ≤ φ n + K0 + 1 := Nat.add_le_add_right (le_trans (hφ_mono.id_le n) (Nat.le_add_right _ _)) 1
          exact_mod_cast this)
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      have hinv : Tendsto (fun n : ℕ => 1 / (((φ n + K0 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsub
      simpa using tendsto_const_nhds.add hinv
    exact le_of_tendsto_of_tendsto hφ_lim hlim_a (Eventually.of_forall fun n => ha (φ n + K0))

/-- Exact characterization of `supClosed` as a countable `iInf` of countable `iSup`s. -/
private lemma supClosed_eq_inf_rat_sup (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {δ : ℝ} (hδ : 0 < δ) :
    supClosed ρ δ = ⨅ k : ℕ, ⨆ r : ℚ, ρ {u | |(r : ℝ) + u| < δ + 1 / (k + 1 : ℝ)} := by
  let S' : ℝ≥0∞ := ⨅ k : ℕ, ⨆ r : ℚ, ρ {u | |(r : ℝ) + u| < δ + 1 / (k + 1 : ℝ)}
  apply le_antisymm
  · refine iSup_le fun c => le_iInf fun k => ?_
    have hpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show c - 1 / (k + 1 : ℝ) < c + 1 / (k + 1 : ℝ) by linarith)
    have habs : |(r : ℝ) - c| < 1 / (k + 1 : ℝ) := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hsub : {u : ℝ | |c + u| ≤ δ} ⊆ {u : ℝ | |(r : ℝ) + u| < δ + 1 / (k + 1 : ℝ)} := by
      intro u hu
      have htri : |(r : ℝ) + u| ≤ |(r : ℝ) - c| + |c + u| := by
        have h := abs_add_le ((r : ℝ) - c) (c + u)
        rwa [show ((r : ℝ) - c) + (c + u) = (r : ℝ) + u by ring] at h
      simp only [Set.mem_ofPred_eq] at hu ⊢
      linarith
    exact le_trans (measure_mono hsub) (le_iSup (fun q : ℚ => ρ {u | |(q : ℝ) + u| < δ + 1 / (k + 1 : ℝ)}) r)
  · have hpos_S : 0 < supClosed ρ δ := supClosed_pos ρ hδ
    have hS'_pos : 0 < S' := lt_of_lt_of_le hpos_S (by
      refine iSup_le fun c => le_iInf fun k => ?_
      have hpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show c - 1 / (k + 1 : ℝ) < c + 1 / (k + 1 : ℝ) by linarith)
      have habs : |(r : ℝ) - c| < 1 / (k + 1 : ℝ) := abs_lt.mpr ⟨by linarith, by linarith⟩
      refine le_trans (measure_mono fun u hu => ?_)
        (le_iSup (fun q : ℚ => ρ {u | |(q : ℝ) + u| < δ + 1 / (k + 1 : ℝ)}) r)
      have htri : |(r : ℝ) + u| ≤ |(r : ℝ) - c| + |c + u| := by
        have h := abs_add_le ((r : ℝ) - c) (c + u)
        rwa [show ((r : ℝ) - c) + (c + u) = (r : ℝ) + u by ring] at h
      simp only [Set.mem_ofPred_eq] at hu ⊢
      linarith)
    have hS'_ne_top : S' ≠ ⊤ := by
      have h0 : S' ≤ ⨆ r : ℚ, ρ {u | |(r : ℝ) + u| < δ + 1 / ((0 : ℕ) + 1 : ℝ)} := iInf_le _ 0
      have h1 : ⨆ r : ℚ, ρ {u | |(r : ℝ) + u| < δ + 1 / ((0 : ℕ) + 1 : ℝ)} ≤ 1 :=
        iSup_le fun _ => by simpa [measure_univ] using measure_mono (μ := ρ) (subset_univ _)
      exact ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans h0 h1)
    have hex : ∀ k : ℕ, ∃ r : ℚ, S' ≤ ρ {u | |(r : ℝ) + u| < δ + 1 / (k + 1 : ℝ)} + ENNReal.ofReal (1 / (k + 1 : ℝ)) := by
      intro k
      have hsub_lt : S' - ENNReal.ofReal (1 / (k + 1 : ℝ)) < ⨆ r : ℚ, ρ {u | |(r : ℝ) + u| < δ + 1 / (k + 1 : ℝ)} := by
        refine lt_of_lt_of_le ?_ (iInf_le (fun j : ℕ => ⨆ r : ℚ, ρ {u | |(r : ℝ) + u| < δ + 1 / (j + 1 : ℝ)}) k)
        exact ENNReal.sub_lt_self hS'_ne_top hS'_pos.ne' (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      obtain ⟨r, hr⟩ := lt_iSup_iff.mp hsub_lt
      exact ⟨r, le_trans le_tsub_add (add_le_add hr.le le_rfl)⟩
    choose r hr using hex
    obtain ⟨cstar, hcs, _⟩ := closed_win_limit_point ρ hδ hS'_pos (c := fun k => (r k : ℝ)) hr
    exact le_trans hcs (le_iSup (fun c => winClosed ρ δ c) cstar)

/-- Every probability measure attains `supClosed ρ δ`. -/
private lemma exists_closed_argmax (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {δ : ℝ} (hδ : 0 < δ) :
    ∃ cstar : ℝ, winClosed ρ δ cstar = supClosed ρ δ := by
  have hpos : 0 < supClosed ρ δ := supClosed_pos ρ hδ
  have heq := supClosed_eq_inf_rat_sup ρ hδ
  have hne_top : supClosed ρ δ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun x => by
      change ρ {u | |x + u| ≤ δ} ≤ 1
      simpa [measure_univ] using measure_mono (μ := ρ) (subset_univ _))
  have hex : ∀ k : ℕ, ∃ r : ℚ, supClosed ρ δ ≤
      ρ {u | |(r : ℝ) + u| < δ + 1 / (k + 1 : ℝ)} + ENNReal.ofReal (1 / (k + 1 : ℝ)) := by
    intro k
    have hsub_lt : supClosed ρ δ - ENNReal.ofReal (1 / (k + 1 : ℝ)) <
        ⨆ r : ℚ, ρ {u | |(r : ℝ) + u| < δ + 1 / (k + 1 : ℝ)} := by
      refine lt_of_lt_of_le ?_ (heq ▸ iInf_le _ k)
      exact ENNReal.sub_lt_self hne_top hpos.ne' (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    obtain ⟨r, hr⟩ := lt_iSup_iff.mp hsub_lt
    exact ⟨r, le_trans le_tsub_add (add_le_add hr.le le_rfl)⟩
  choose r hr using hex
  obtain ⟨cstar, hcs, _⟩ := closed_win_limit_point ρ hδ hpos (c := fun k => (r k : ℝ)) hr
  exact ⟨cstar, le_antisymm (le_iSup (fun c => winClosed ρ δ c) cstar) hcs⟩

/-! ### Part 2: Measurable kernel window-mass functions and measurable selectors -/

private lemma measurable_kernel_win {α : Type*} [MeasurableSpace α]
    (κ : Kernel α ℝ) [IsMarkovKernel κ] {r δ : ℝ} (closed : Bool) :
    Measurable (fun d : α => κ d {u | if closed then |r + u| ≤ δ else |r + u| < δ}) := by
  have hm : MeasurableSet {u : ℝ | if closed then |r + u| ≤ δ else |r + u| < δ} := by
    cases closed
    · exact measurableSet_lt (continuous_abs.comp (continuous_const.add continuous_id)).measurable measurable_const
    · exact measurableSet_le (continuous_abs.comp (continuous_const.add continuous_id)).measurable measurable_const
  exact Kernel.measurable_coe κ hm

private lemma measurable_supOpen {α : Type*} [MeasurableSpace α]
    (κ : Kernel α ℝ) [IsMarkovKernel κ] (δ : ℝ) :
    Measurable (fun d : α => supOpen (κ d) δ) := by
  have heq : (fun d : α => supOpen (κ d) δ) = fun d => ⨆ r : ℚ, winOpen (κ d) δ (r : ℝ) := by
    funext d; exact winOpen_eq_rat_sup (κ d) δ
  rw [heq]
  exact Measurable.iSup (fun r : ℚ => measurable_kernel_win κ (r := (r : ℝ)) (δ := δ) false)

private lemma measurable_supClosed {α : Type*} [MeasurableSpace α]
    (κ : Kernel α ℝ) [IsMarkovKernel κ] {δ : ℝ} (hδ : 0 < δ) :
    Measurable (fun d : α => supClosed (κ d) δ) := by
  have heq : (fun d : α => supClosed (κ d) δ) =
      fun d => ⨅ k : ℕ, ⨆ r : ℚ, κ d {u | |(r : ℝ) + u| < δ + 1 / (k + 1 : ℝ)} := by
    funext d; exact supClosed_eq_inf_rat_sup (κ d) hδ
  rw [heq]
  exact Measurable.iInf (fun k : ℕ =>
    Measurable.iSup (fun r : ℚ =>
      measurable_kernel_win κ (r := (r : ℝ)) (δ := δ + 1 / (k + 1 : ℝ)) false))

/-- Measurable argmax selector for `winClosed (κ d) δ` using `sInf` of the maximizer set. -/
private noncomputable def argmaxClosed {α : Type*} [MeasurableSpace α]
    (κ : Kernel α ℝ) (δ : ℝ) (d : α) : ℝ :=
  sInf {c : ℝ | winClosed (κ d) δ c = supClosed (κ d) δ}

private lemma argmaxClosed_attains {α : Type*} [MeasurableSpace α]
    (κ : Kernel α ℝ) [IsMarkovKernel κ] {δ : ℝ} (hδ : 0 < δ) (d : α) :
    winClosed (κ d) δ (argmaxClosed κ δ d) = supClosed (κ d) δ := by
  let M : Set ℝ := {c : ℝ | winClosed (κ d) δ c = supClosed (κ d) δ}
  have hpos : 0 < supClosed (κ d) δ := supClosed_pos (κ d) hδ
  have hne : M.Nonempty := exists_closed_argmax (κ d) hδ
  have hne_top : supClosed (κ d) δ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun x => by
      change κ d {u | |x + u| ≤ δ} ≤ 1
      simpa [measure_univ] using measure_mono (μ := κ d) (subset_univ _))
  have hS_pos_r : 0 < (supClosed (κ d) δ).toReal := ENNReal.toReal_pos hpos.ne' hne_top
  obtain ⟨B, hB, hB_tail⟩ := exists_tight_bound (κ d) (ENNReal.ofReal_pos.mpr (by linarith : 0 < (supClosed (κ d) δ).toReal / 2))
  have hM_bdd : BddBelow M := by
    refine ⟨-(B + δ + 1), fun c hc => ?_⟩
    by_contra hlt
    have hbig : B + δ + 1 < |c| := by
      have : c < -(B + δ + 1) := not_le.mp hlt
      exact by rw [abs_of_neg (by linarith)]; linarith
    have hsub : {u : ℝ | |c + u| ≤ δ} ⊆ (Icc (-B) B)ᶜ := by
      intro u hu ⟨h1, h2⟩
      have hu_abs : |u| ≤ B := abs_le.mpr ⟨h1, h2⟩
      have htri : |c| ≤ |c + u| + |u| := by
        have := abs_add_le (c + u) (-u); simpa [add_neg_cancel_right] using this
      simp only [Set.mem_ofPred_eq] at hu
      linarith
    have hle : supClosed (κ d) δ ≤ ENNReal.ofReal ((supClosed (κ d) δ).toReal / 2) := by
      calc supClosed (κ d) δ = winClosed (κ d) δ c := hc.symm
        _ ≤ κ d (Icc (-B) B)ᶜ := measure_mono hsub
        _ ≤ ENNReal.ofReal ((supClosed (κ d) δ).toReal / 2) := hB_tail.le
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (by linarith)] at this
    linarith
  have hseq : ∀ k : ℕ, ∃ c ∈ M, c < argmaxClosed κ δ d + 1 / (k + 1 : ℝ) := fun k =>
    Real.lt_sInf_add_pos hne (by positivity)
  choose c hcM hclt using hseq
  have hc_ge : ∀ k : ℕ, supClosed (κ d) δ ≤
      κ d {u | |c k + u| < δ + 1 / (k + 1 : ℝ)} + ENNReal.ofReal (1 / (k + 1 : ℝ)) := by
    intro k
    calc supClosed (κ d) δ = winClosed (κ d) δ (c k) := (hcM k).symm
      _ ≤ κ d {u | |c k + u| < δ + 1 / (k + 1 : ℝ)} :=
          measure_mono (fun u hu => by
            simp only [Set.mem_ofPred_eq] at hu ⊢
            exact lt_of_le_of_lt hu (by linarith [show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity]))
      _ ≤ _ := le_self_add
  obtain ⟨cstar, hcs, hcle⟩ := closed_win_limit_point (κ d) hδ hpos hc_ge
  have hcstar_M : cstar ∈ M := le_antisymm (le_iSup (fun x => winClosed (κ d) δ x) cstar) hcs
  have hcstar_eq : cstar = argmaxClosed κ δ d :=
    le_antisymm (hcle (argmaxClosed κ δ d) (fun k => (hclt k).le)) (csInf_le hM_bdd hcstar_M)
  exact hcstar_eq ▸ hcstar_M

private lemma measurable_argmaxClosed {α : Type*} [MeasurableSpace α]
    (κ : Kernel α ℝ) [IsMarkovKernel κ] {δ : ℝ} (hδ : 0 < δ) :
    Measurable (argmaxClosed κ δ) := by
  refine measurable_of_Iic fun a => ?_
  have hiff : ∀ d : α, argmaxClosed κ δ d ≤ a ↔
      ∀ k : ℕ, ∃ r : ℚ, (r : ℝ) ≤ a + 1 / (k + 1 : ℝ) ∧
        supClosed (κ d) δ <
          κ d {u | |(r : ℝ) + u| < δ + 1 / (k + 1 : ℝ)} + ENNReal.ofReal (1 / (k + 1 : ℝ)) := by
    intro d
    have hpos : 0 < supClosed (κ d) δ := supClosed_pos (κ d) hδ
    have hne_top : supClosed (κ d) δ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun x => by
        change κ d {u | |x + u| ≤ δ} ≤ 1
        simpa [measure_univ] using measure_mono (μ := κ d) (subset_univ _))
    constructor
    · intro hle k
      let c := argmaxClosed κ δ d
      have hposk : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show c - 1 / (k + 1 : ℝ) < c + 1 / (k + 1 : ℝ) by linarith)
      refine ⟨r, by linarith, ?_⟩
      have habs : |(r : ℝ) - c| < 1 / (k + 1 : ℝ) := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hle_m : supClosed (κ d) δ ≤ κ d {u | |(r : ℝ) + u| < δ + 1 / (k + 1 : ℝ)} := by
        rw [← argmaxClosed_attains κ hδ d]
        refine measure_mono fun u hu => ?_
        have htri : |(r : ℝ) + u| ≤ |(r : ℝ) - c| + |c + u| := by
          have h := abs_add_le ((r : ℝ) - c) (c + u)
          rwa [show ((r : ℝ) - c) + (c + u) = (r : ℝ) + u by ring] at h
        simp only [Set.mem_ofPred_eq] at hu ⊢
        linarith
      exact lt_of_le_of_lt hle_m (ENNReal.lt_add_right
        (ne_top_of_le_ne_top ENNReal.one_ne_top (by simpa [measure_univ] using measure_mono (μ := κ d) (subset_univ _)))
        (ENNReal.ofReal_pos.mpr hposk).ne')
    · intro hall
      choose r hr_le hr_gt using hall
      obtain ⟨cstar, hcs, hcle⟩ := closed_win_limit_point (κ d) hδ hpos
        (c := fun k => (r k : ℝ)) (fun k => (hr_gt k).le)
      have hcstar_M : cstar ∈ {c : ℝ | winClosed (κ d) δ c = supClosed (κ d) δ} :=
        le_antisymm (le_iSup (fun x => winClosed (κ d) δ x) cstar) hcs
      have hbdd : BddBelow {c : ℝ | winClosed (κ d) δ c = supClosed (κ d) δ} := by
        have hS_r : 0 < (supClosed (κ d) δ).toReal := ENNReal.toReal_pos hpos.ne' hne_top
        obtain ⟨B, _, hB_tail⟩ := exists_tight_bound (κ d) (ENNReal.ofReal_pos.mpr (by linarith : 0 < (supClosed (κ d) δ).toReal / 2))
        refine ⟨-(B + δ + 1), fun c hc => ?_⟩
        by_contra hlt
        have hbig : B + δ + 1 < |c| := by rw [abs_of_neg (by linarith [not_le.mp hlt])]; linarith [not_le.mp hlt]
        have hsub : {u : ℝ | |c + u| ≤ δ} ⊆ (Icc (-B) B)ᶜ := by
          intro u hu ⟨h1, h2⟩
          have htri : |c| ≤ |c + u| + |u| := by
            have := abs_add_le (c + u) (-u); simpa [add_neg_cancel_right] using this
          simp only [Set.mem_ofPred_eq] at hu
          linarith [abs_le.mpr ⟨h1, h2⟩]
        have hle_m : supClosed (κ d) δ ≤ ENNReal.ofReal ((supClosed (κ d) δ).toReal / 2) := by
          calc supClosed (κ d) δ = winClosed (κ d) δ c := hc.symm
            _ ≤ κ d (Icc (-B) B)ᶜ := measure_mono hsub
            _ ≤ ENNReal.ofReal ((supClosed (κ d) δ).toReal / 2) := hB_tail.le
        have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_m
        rw [ENNReal.toReal_ofReal (by linarith)] at hle; linarith
      exact le_trans (csInf_le hbdd hcstar_M) (hcle a hr_le)
  have hpre : argmaxClosed κ δ ⁻¹' Iic a =
      ⋂ k : ℕ, ⋃ r : ℚ,
        if (r : ℝ) ≤ a + 1 / (k + 1 : ℝ) then
          {d : α | supClosed (κ d) δ <
            κ d {u | |(r : ℝ) + u| < δ + 1 / (k + 1 : ℝ)} + ENNReal.ofReal (1 / (k + 1 : ℝ))}
        else ∅ := by
    ext d; simp only [Set.mem_preimage, Set.mem_Iic, hiff, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro h k; obtain ⟨r, hr1, hr2⟩ := h k; exact ⟨r, by rw [if_pos hr1]; exact hr2⟩
    · intro h k; obtain ⟨r, hr⟩ := h k
      split_ifs at hr with hle
      · exact ⟨r, hle, hr⟩
      · exact hr.elim
  rw [hpre]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun r => ?_
  split_ifs
  · exact measurableSet_lt (measurable_supClosed κ hδ)
      ((measurable_kernel_win κ (r := (r : ℝ)) (δ := δ + 1 / (k + 1 : ℝ)) false).add measurable_const)
  · exact MeasurableSet.empty

/-- Finite-prefix greedy measurable selector for `winOpen (κ d) δ` over an enumeration of `ℚ`. -/
private noncomputable def chooseRatOpen {α : Type*} [MeasurableSpace α]
    (κ : Kernel α ℝ) (δ : ℝ) : ℕ → α → ℝ
  | 0, _ => ((Denumerable.ofNat ℚ 0 : ℚ) : ℝ)
  | K + 1, d =>
    let prev := chooseRatOpen κ δ K d
    let next := ((Denumerable.ofNat ℚ (K + 1) : ℚ) : ℝ)
    if winOpen (κ d) δ prev < winOpen (κ d) δ next then next else prev

private lemma measurable_chooseRatOpen {α : Type*} [MeasurableSpace α]
    (κ : Kernel α ℝ) [IsMarkovKernel κ] (δ : ℝ) :
    ∀ K : ℕ, Measurable (chooseRatOpen κ δ K)
  | 0 => measurable_const
  | K + 1 => by
    have hm := measurable_chooseRatOpen κ δ K
    have hm_prev : Measurable (fun d => winOpen (κ d) δ (chooseRatOpen κ δ K d)) := by
      -- Directly by induction on `K`, `chooseRatOpen` takes only finitely many rational values!
      have hfin : ∀ n : ℕ, ∃ S : Finset ℚ, ∀ d, chooseRatOpen κ δ n d ∈ (S.image (fun r : ℚ => (r : ℝ))) := by
        intro n
        induction n with
        | zero => exact ⟨{Denumerable.ofNat ℚ 0}, fun _ => by simp [chooseRatOpen]⟩
        | succ m ih =>
          obtain ⟨S, hS⟩ := ih
          refine ⟨insert (Denumerable.ofNat ℚ (m + 1)) S, fun d => ?_⟩
          simp only [chooseRatOpen]
          split_ifs
          · simp
          · simp only [Finset.mem_image] at hS ⊢
            obtain ⟨r, hr, hre⟩ := hS d
            exact ⟨r, Finset.mem_insert_of_mem hr, hre⟩
      obtain ⟨S, hS⟩ := hfin K
      have hrew : (fun d => winOpen (κ d) δ (chooseRatOpen κ δ K d)) =
          fun d => ∑ r ∈ S, if chooseRatOpen κ δ K d = (r : ℝ) then winOpen (κ d) δ (r : ℝ) else 0 := by
        funext d
        obtain ⟨r0, hr0, hre⟩ := Finset.mem_image.mp (hS d)
        rw [Finset.sum_eq_single r0]
        · simp [hre]
        · intro r _ hne
          have : chooseRatOpen κ δ K d ≠ (r : ℝ) := fun h => hne (by exact_mod_cast (hre.trans h).symm)
          simp [this]
        · intro h; exact (h hr0).elim
      rw [hrew]
      refine Finset.measurable_sum S fun r _ => ?_
      exact Measurable.ite (measurableSet_eq_fun hm measurable_const)
        (measurable_kernel_win κ (r := (r : ℝ)) (δ := δ) false) measurable_const
    exact Measurable.ite
      (measurableSet_lt hm_prev (measurable_kernel_win κ (r := ((Denumerable.ofNat ℚ (K + 1) : ℚ) : ℝ)) (δ := δ) false))
      measurable_const hm

private lemma chooseRatOpen_mono {α : Type*} [MeasurableSpace α]
    (κ : Kernel α ℝ) (δ : ℝ) (d : α) :
    Monotone (fun K => winOpen (κ d) δ (chooseRatOpen κ δ K d)) := by
  refine monotone_nat_of_le_succ fun K => ?_
  simp only [chooseRatOpen]
  split_ifs with h
  · exact h.le
  · exact le_rfl

private lemma chooseRatOpen_iSup {α : Type*} [MeasurableSpace α]
    (κ : Kernel α ℝ) (δ : ℝ) (d : α) :
    (⨆ K : ℕ, winOpen (κ d) δ (chooseRatOpen κ δ K d)) = supOpen (κ d) δ := by
  rw [winOpen_eq_rat_sup]
  apply le_antisymm
  · refine iSup_le fun K => ?_
    have hmem : ∀ n, ∃ r : ℚ, chooseRatOpen κ δ n d = (r : ℝ) := by
      intro n; induction n with
      | zero => exact ⟨Denumerable.ofNat ℚ 0, rfl⟩
      | succ m ih =>
        simp only [chooseRatOpen]
        split_ifs
        · exact ⟨Denumerable.ofNat ℚ (m + 1), rfl⟩
        · exact ih
    obtain ⟨r, hr⟩ := hmem K
    rw [hr]; exact le_iSup (fun q : ℚ => winOpen (κ d) δ (q : ℝ)) r
  · refine iSup_le fun r => ?_
    let K := (Denumerable.eqv ℚ) r
    have hle_K : ∀ n, ∀ j ≤ n, winOpen (κ d) δ ((Denumerable.ofNat ℚ j : ℚ) : ℝ) ≤
        winOpen (κ d) δ (chooseRatOpen κ δ n d) := by
      intro n; induction n with
      | zero => intro j hj; have : j = 0 := Nat.eq_zero_of_le_zero hj; subst this; exact le_rfl
      | succ m ih =>
        intro j hj
        rcases eq_or_lt_of_le hj with rfl | hlt
        · simp only [chooseRatOpen]; split_ifs with h
          · exact le_rfl
          · exact not_lt.mp h
        · exact le_trans (ih j (Nat.lt_succ_iff.mp hlt)) (chooseRatOpen_mono κ δ d (Nat.le_succ m))
    have hK := hle_K K K le_rfl
    have henc : Denumerable.ofNat ℚ K = r := (Denumerable.eqv ℚ).symm_apply_apply r
    rw [henc] at hK
    exact le_trans hK (le_iSup (fun n => winOpen (κ d) δ (chooseRatOpen κ δ n d)) K)

/-! ### Part 3: Hunt--Stein Følner averaging bound via disintegration -/

private lemma hunt_stein_bound (closed : Bool)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (f : (Fin (m + 1) → ℝ) → ℝ) (hf : Measurable f) :
    let toDiff : (Fin (m + 1) → ℝ) ≃ᵐ ((Fin m → ℝ) × ℝ) :=
      { toFun := fun x => (fun i => x i.succ - x 0, x 0)
        invFun := fun p => Fin.cons p.2 (fun i => p.2 + p.1 i)
        left_inv := fun x => by
          funext i; refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp
        right_inv := fun p => by
          ext i <;> simp
        measurable_toFun :=
          Measurable.prodMk
            (measurable_pi_lambda _ fun i => (measurable_pi_apply i.succ).sub (measurable_pi_apply 0))
            (measurable_pi_apply 0)
        measurable_invFun :=
          measurable_pi_lambda _ fun i => Fin.cases measurable_snd
            (fun j => measurable_snd.add ((measurable_pi_apply j).comp measurable_fst)) i }
    let π : Measure ((Fin m → ℝ) × ℝ) := (Measure.pi (fun _ : Fin (m + 1) => μ)).map toDiff
    (⨅ θ : ℝ, Measure.pi (fun _ : Fin (m + 1) => μ)
      {x | if closed then |f (fun i => x i + θ) - θ| ≤ δ else |f (fun i => x i + θ) - θ| < δ}) ≤
    ∫⁻ d, (if closed then supClosed (π.condKernel d) δ else supOpen (π.condKernel d) δ) ∂π.fst := by
  intro toDiff π
  have : IsProbabilityMeasure π := Measure.isProbabilityMeasure_map toDiff.measurable.aemeasurable
  let ν : Measure (Fin m → ℝ) := π.fst
  let κ : Kernel (Fin m → ℝ) ℝ := π.condKernel
  let S : (Fin m → ℝ) → ℝ≥0∞ := fun d =>
    if closed then supClosed (κ d) δ else supOpen (κ d) δ
  have hS_meas : Measurable S := by
    cases closed
    · exact measurable_supOpen κ δ
    · exact measurable_supClosed κ hδ
  let q : ℝ≥0∞ := ⨅ θ : ℝ, Measure.pi (fun _ : Fin (m + 1) => μ)
    {x | if closed then |f (fun i => x i + θ) - θ| ≤ δ else |f (fun i => x i + θ) - θ| < δ}
  let g : (Fin m → ℝ) × ℝ → ℝ := fun p => f (toDiff.symm p) - p.2
  have hg_meas : Measurable g := (hf.comp toDiff.symm.measurable).sub measurable_snd
  let ind : ((Fin m → ℝ) × ℝ) × ℝ → ℝ≥0∞ := fun pθ =>
    if (if closed then |g (pθ.1.1, pθ.1.2 + pθ.2) + pθ.1.2| ≤ δ
        else |g (pθ.1.1, pθ.1.2 + pθ.2) + pθ.1.2| < δ) then 1 else 0
  have hind_meas : Measurable ind := by
    have hval : Measurable (fun pθ : ((Fin m → ℝ) × ℝ) × ℝ => |g (pθ.1.1, pθ.1.2 + pθ.2) + pθ.1.2|) :=
      continuous_abs.measurable.comp
        ((hg_meas.comp (Measurable.prodMk (measurable_fst.comp measurable_fst)
          ((measurable_snd.comp measurable_fst).add measurable_snd))).add (measurable_snd.comp measurable_fst))
    refine Measurable.ite ?_ measurable_const measurable_const
    cases closed
    · exact measurableSet_lt hval measurable_const
    · exact measurableSet_le hval measurable_const
  -- Step 1: For every `θ : ℝ`, `q ≤ ∫⁻ p, ind (p, θ) ∂π`.
  have hq_le : ∀ θ : ℝ, q ≤ ∫⁻ p, ind (p, θ) ∂π := by
    intro θ
    have hset_eq : (fun x : Fin (m + 1) → ℝ =>
        (if closed then |f (fun i => x i + θ) - θ| ≤ δ else |f (fun i => x i + θ) - θ| < δ)) =
        (fun x => (if closed then |g ((toDiff x).1, (toDiff x).2 + θ) + (toDiff x).2| ≤ δ
                   else |g ((toDiff x).1, (toDiff x).2 + θ) + (toDiff x).2| < δ)) := by
      funext x
      have harg : toDiff.symm ((toDiff x).1, (toDiff x).2 + θ) = fun i => x i + θ := by
        funext i; refine Fin.cases ?_ ?_ i
        · simp [toDiff]
        · intro j; simp [toDiff]; ring
      have hg_val : g ((toDiff x).1, (toDiff x).2 + θ) + (toDiff x).2 = f (fun i => x i + θ) - θ := by
        simp only [g, harg]; ring
      rw [hg_val]
    have hmeas_E : MeasurableSet {p : (Fin m → ℝ) × ℝ |
        if closed then |g (p.1, p.2 + θ) + p.2| ≤ δ else |g (p.1, p.2 + θ) + p.2| < δ} := by
      have hv : Measurable (fun p : (Fin m → ℝ) × ℝ => |g (p.1, p.2 + θ) + p.2|) :=
        continuous_abs.measurable.comp
          ((hg_meas.comp (Measurable.prodMk measurable_fst (measurable_snd.add measurable_const))).add measurable_snd)
      cases closed
      · exact measurableSet_lt hv measurable_const
      · exact measurableSet_le hv measurable_const
    calc q ≤ Measure.pi (fun _ : Fin (m + 1) => μ)
            {x | if closed then |f (fun i => x i + θ) - θ| ≤ δ else |f (fun i => x i + θ) - θ| < δ} := iInf_le _ θ
      _ = Measure.pi (fun _ : Fin (m + 1) => μ)
            (toDiff ⁻¹' {p | if closed then |g (p.1, p.2 + θ) + p.2| ≤ δ else |g (p.1, p.2 + θ) + p.2| < δ}) := by
          congr 1
      _ = π {p | if closed then |g (p.1, p.2 + θ) + p.2| ≤ δ else |g (p.1, p.2 + θ) + p.2| < δ} := by
          rw [Measure.map_apply toDiff.measurable hmeas_E]
      _ = ∫⁻ p, ind (p, θ) ∂π := by
          have : (fun p => ind (p, θ)) = Set.indicator
              {p | if closed then |g (p.1, p.2 + θ) + p.2| ≤ δ else |g (p.1, p.2 + θ) + p.2| < δ} 1 := by
            funext p; simp [ind, Set.indicator]
          rw [this, lintegral_indicator_one hmeas_E]
  -- Step 2: Average over `θ ∈ [-R, R]` and shift `y = u + θ` for `|u| ≤ M`.
  have havg : ∀ (M R : ℝ), 0 < M → 0 < R →
      q ≤ ∫⁻ d, S d ∂ν + ENNReal.ofReal (M / (2 * R)) + π.snd (Icc (-M) M)ᶜ := by
    intro M R hM hR
    let μR : Measure ℝ := volume.restrict (Icc (-R) R)
    have hμR_univ : μR Set.univ = ENNReal.ofReal (2 * R) := by
      simp [μR, Real.volume_Icc, show R - -R = 2 * R by ring]
    have h2R_pos : 0 < ENNReal.ofReal (2 * R) := ENNReal.ofReal_pos.mpr (by linarith)
    have hstep1 : q * ENNReal.ofReal (2 * R) ≤ ∫⁻ p, (∫⁻ θ, ind (p, θ) ∂μR) ∂π := by
      calc q * ENNReal.ofReal (2 * R)
          = ∫⁻ _θ, q ∂μR := by rw [lintegral_const, hμR_univ]
        _ ≤ ∫⁻ θ, (∫⁻ p, ind (p, θ) ∂π) ∂μR := lintegral_mono hq_le
        _ = ∫⁻ p, (∫⁻ θ, ind (p, θ) ∂μR) ∂π :=
            lintegral_lintegral_swap (f := fun θ p => ind (p, θ))
              (hind_meas.comp measurable_swap).aemeasurable
    -- For each `p = (d, u)`: if `|u| ≤ M`, bound inner integral by `∫_{[-R, R]} ind_y + M`; else by `2R`.
    let indY : ((Fin m → ℝ) × ℝ) × ℝ → ℝ≥0∞ := fun py =>
      if (if closed then |g (py.1.1, py.2) + py.1.2| ≤ δ
          else |g (py.1.1, py.2) + py.1.2| < δ) then 1 else 0
    have hindY_meas : Measurable indY := by
      have hval : Measurable (fun py : ((Fin m → ℝ) × ℝ) × ℝ => |g (py.1.1, py.2) + py.1.2|) :=
        continuous_abs.measurable.comp
          ((hg_meas.comp (Measurable.prodMk (measurable_fst.comp measurable_fst) measurable_snd)).add
            (measurable_snd.comp measurable_fst))
      refine Measurable.ite ?_ measurable_const measurable_const
      cases closed
      · exact measurableSet_lt hval measurable_const
      · exact measurableSet_le hval measurable_const
    have hinner : ∀ p : (Fin m → ℝ) × ℝ,
        ∫⁻ θ, ind (p, θ) ∂μR ≤
          (∫⁻ y, indY (p, y) ∂μR) +
          (if p.2 ∈ Icc (-M) M then ENNReal.ofReal M else ENNReal.ofReal (2 * R)) := by
      intro p
      by_cases hu : p.2 ∈ Icc (-M) M
      · rw [if_pos hu]
        have hu_abs : |p.2| ≤ M := abs_le.mpr hu
        -- Change variables `y = θ + p.2`.
        have hshift : ∫⁻ θ, ind (p, θ) ∂μR =
            ∫⁻ y in Icc (p.2 - R) (p.2 + R), indY (p, y) := by
          have hm_y : Measurable (fun y : ℝ => indY (p, y)) :=
            hindY_meas.comp (measurable_const.prodMk measurable_id)
          have heq_f : ∀ θ : ℝ, ind (p, θ) = indY (p, θ + p.2) := fun θ => by
            simp [ind, indY, add_comm]
          simp_rw [heq_f]
          have hpre : (fun θ : ℝ => θ + p.2) ⁻¹' Icc (p.2 - R) (p.2 + R) = Icc (-R) R := by
            ext θ; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
          calc ∫⁻ θ in Icc (-R) R, indY (p, θ + p.2)
              = ∫⁻ θ, (Icc (p.2 - R) (p.2 + R)).indicator (fun y => indY (p, y)) (θ + p.2) := by
                rw [← lintegral_indicator measurableSet_Icc]
                congr 1; funext θ
                simp only [Set.indicator]
                by_cases hθ : θ ∈ Icc (-R) R
                · have hy : θ + p.2 ∈ Icc (p.2 - R) (p.2 + R) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
                  rw [if_pos hθ, if_pos hy]
                · have hy : θ + p.2 ∉ Icc (p.2 - R) (p.2 + R) := fun ⟨h1, h2⟩ => hθ ⟨by linarith, by linarith⟩
                  rw [if_neg hθ, if_neg hy]
            _ = ∫⁻ y, (Icc (p.2 - R) (p.2 + R)).indicator (fun y => indY (p, y)) y :=
                lintegral_add_right_eq_self _ p.2
            _ = ∫⁻ y in Icc (p.2 - R) (p.2 + R), indY (p, y) :=
                lintegral_indicator measurableSet_Icc _
        rw [hshift]
        have hsub : Icc (p.2 - R) (p.2 + R) ⊆ Icc (-R) R ∪ (Icc (p.2 - R) (p.2 + R) \ Icc (-R) R) := by
          intro y hy; by_cases h : y ∈ Icc (-R) R <;> [left; right] <;> simp_all
        have hdiff_vol : volume (Icc (p.2 - R) (p.2 + R) \ Icc (-R) R) ≤ ENNReal.ofReal M := by
          by_cases hpos_u : 0 ≤ p.2
          · have hsub_d : Icc (p.2 - R) (p.2 + R) \ Icc (-R) R ⊆ Icc R (p.2 + R) := by
              intro y ⟨⟨h1, h2⟩, hnot⟩
              refine ⟨?_, h2⟩; by_contra hlt; exact hnot ⟨by linarith, (not_le.mp hlt).le⟩
            calc volume (Icc (p.2 - R) (p.2 + R) \ Icc (-R) R)
                ≤ volume (Icc R (p.2 + R)) := measure_mono hsub_d
              _ = ENNReal.ofReal p.2 := by rw [Real.volume_Icc]; congr 1; ring
              _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal hu.2
          · have hsub_d : Icc (p.2 - R) (p.2 + R) \ Icc (-R) R ⊆ Icc (p.2 - R) (-R) := by
              intro y ⟨⟨h1, h2⟩, hnot⟩
              refine ⟨h1, ?_⟩; by_contra hgt; exact hnot ⟨(not_le.mp hgt).le, by linarith⟩
            calc volume (Icc (p.2 - R) (p.2 + R) \ Icc (-R) R)
                ≤ volume (Icc (p.2 - R) (-R)) := measure_mono hsub_d
              _ = ENNReal.ofReal (-p.2) := by rw [Real.volume_Icc]; congr 1; ring
              _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (by linarith [hu.1])
        calc ∫⁻ y in Icc (p.2 - R) (p.2 + R), indY (p, y)
            ≤ ∫⁻ y in (Icc (-R) R ∪ (Icc (p.2 - R) (p.2 + R) \ Icc (-R) R)), indY (p, y) :=
              lintegral_mono_set hsub
          _ ≤ (∫⁻ y in Icc (-R) R, indY (p, y)) +
              (∫⁻ y in (Icc (p.2 - R) (p.2 + R) \ Icc (-R) R), indY (p, y)) :=
              lintegral_union_le _ _ _
          _ ≤ (∫⁻ y, indY (p, y) ∂μR) +
              (∫⁻ _y in (Icc (p.2 - R) (p.2 + R) \ Icc (-R) R), (1 : ℝ≥0∞)) := by
              refine add_le_add le_rfl (lintegral_mono fun y => ?_)
              simp only [indY]; split_ifs <;> simp
          _ = (∫⁻ y, indY (p, y) ∂μR) + volume (Icc (p.2 - R) (p.2 + R) \ Icc (-R) R) := by
              simp
          _ ≤ (∫⁻ y, indY (p, y) ∂μR) + ENNReal.ofReal M := add_le_add le_rfl hdiff_vol
      · rw [if_neg hu]
        calc ∫⁻ θ, ind (p, θ) ∂μR
            ≤ ∫⁻ _θ, (1 : ℝ≥0∞) ∂μR := lintegral_mono fun θ => by simp only [ind]; split_ifs <;> simp
          _ = ENNReal.ofReal (2 * R) := by rw [lintegral_const, one_mul, hμR_univ]
          _ ≤ _ := le_add_self
    -- Integrate `hinner` over `π` and disintegrate `π = ν ⊗ₘ κ`!
    have hstep2 : ∫⁻ p, (∫⁻ y, indY (p, y) ∂μR) ∂π ≤ ENNReal.ofReal (2 * R) * ∫⁻ d, S d ∂ν := by
      rw [lintegral_lintegral_swap hindY_meas.aemeasurable]
      have hy_le : ∀ y : ℝ, ∫⁻ p, indY (p, y) ∂π ≤ ∫⁻ d, S d ∂ν := by
        intro y
        have hm_y : Measurable (fun p : (Fin m → ℝ) × ℝ => indY (p, y)) :=
          hindY_meas.comp (measurable_id.prodMk measurable_const)
        calc ∫⁻ p, indY (p, y) ∂π
            = ∫⁻ p, indY (p, y) ∂(π.fst ⊗ₘ π.condKernel) := by
              conv_lhs => rw [← π.disintegrate π.condKernel]
          _ = ∫⁻ d, ∫⁻ u, indY ((d, u), y) ∂(κ d) ∂ν := Measure.lintegral_compProd hm_y
          _ ≤ ∫⁻ d, S d ∂ν := by
              refine lintegral_mono fun d => ?_
              have hset : (fun u : ℝ => indY ((d, u), y)) =
                  Set.indicator {u | if closed then |g (d, y) + u| ≤ δ else |g (d, y) + u| < δ} 1 := by
                funext u; simp [indY, Set.indicator]
              have hm_u : MeasurableSet {u : ℝ | if closed then |g (d, y) + u| ≤ δ else |g (d, y) + u| < δ} := by
                cases closed
                · exact measurableSet_lt (continuous_abs.comp (continuous_const.add continuous_id)).measurable measurable_const
                · exact measurableSet_le (continuous_abs.comp (continuous_const.add continuous_id)).measurable measurable_const
              rw [hset, lintegral_indicator_one hm_u]
              cases closed
              · exact le_iSup (fun c => winOpen (κ d) δ c) (g (d, y))
              · exact le_iSup (fun c => winClosed (κ d) δ c) (g (d, y))
      calc ∫⁻ y, (∫⁻ p, indY (p, y) ∂π) ∂μR
          ≤ ∫⁻ _y, (∫⁻ d, S d ∂ν) ∂μR := lintegral_mono hy_le
        _ = ENNReal.ofReal (2 * R) * ∫⁻ d, S d ∂ν := by rw [lintegral_const, hμR_univ, mul_comm]
    have hstep3 : ∫⁻ p, (if p.2 ∈ Icc (-M) M then ENNReal.ofReal M else ENNReal.ofReal (2 * R)) ∂π ≤
        ENNReal.ofReal M + ENNReal.ofReal (2 * R) * π.snd (Icc (-M) M)ᶜ := by
      have hle_f : ∀ p : (Fin m → ℝ) × ℝ,
          (if p.2 ∈ Icc (-M) M then ENNReal.ofReal M else ENNReal.ofReal (2 * R)) ≤
          ENNReal.ofReal M + Set.indicator ((Icc (-M) M)ᶜ) (fun _ => ENNReal.ofReal (2 * R)) p.2 := by
        intro p; by_cases hu : p.2 ∈ Icc (-M) M <;> simp [hu]
      calc ∫⁻ p, (if p.2 ∈ Icc (-M) M then ENNReal.ofReal M else ENNReal.ofReal (2 * R)) ∂π
          ≤ ∫⁻ p, (ENNReal.ofReal M + Set.indicator ((Icc (-M) M)ᶜ) (fun _ => ENNReal.ofReal (2 * R)) p.2) ∂π :=
            lintegral_mono hle_f
        _ = ENNReal.ofReal M + ∫⁻ p, Set.indicator (Prod.snd ⁻¹' (Icc (-M) M)ᶜ) (fun _ => ENNReal.ofReal (2 * R)) p ∂π := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]; rfl
        _ = ENNReal.ofReal M + ENNReal.ofReal (2 * R) * π.snd (Icc (-M) M)ᶜ := by
            rw [lintegral_indicator_const (measurable_snd measurableSet_Icc.compl), Measure.snd_apply measurableSet_Icc.compl]
    have htot : q * ENNReal.ofReal (2 * R) ≤
        ENNReal.ofReal (2 * R) * (∫⁻ d, S d ∂ν + ENNReal.ofReal (M / (2 * R)) + π.snd (Icc (-M) M)ᶜ) := by
      calc q * ENNReal.ofReal (2 * R)
          ≤ ∫⁻ p, ((∫⁻ y, indY (p, y) ∂μR) +
              (if p.2 ∈ Icc (-M) M then ENNReal.ofReal M else ENNReal.ofReal (2 * R))) ∂π :=
            le_trans hstep1 (lintegral_mono hinner)
        _ = (∫⁻ p, (∫⁻ y, indY (p, y) ∂μR) ∂π) +
            ∫⁻ p, (if p.2 ∈ Icc (-M) M then ENNReal.ofReal M else ENNReal.ofReal (2 * R)) ∂π := by
            exact lintegral_add_left (hindY_meas.lintegral_prod_right') _
        _ ≤ ENNReal.ofReal (2 * R) * ∫⁻ d, S d ∂ν +
            (ENNReal.ofReal M + ENNReal.ofReal (2 * R) * π.snd (Icc (-M) M)ᶜ) :=
            add_le_add hstep2 hstep3
        _ = ENNReal.ofReal (2 * R) * (∫⁻ d, S d ∂ν + ENNReal.ofReal (M / (2 * R)) + π.snd (Icc (-M) M)ᶜ) := by
            have hM_eq : ENNReal.ofReal (2 * R) * ENNReal.ofReal (M / (2 * R)) = ENNReal.ofReal M := by
              rw [← ENNReal.ofReal_mul (by linarith)]
              congr 1; field_simp [(by linarith : (2 : ℝ) * R ≠ 0)]
            rw [mul_add, mul_add, hM_eq]; ac_rfl
    have hq_le' : ENNReal.ofReal (2 * R) * q ≤
        ENNReal.ofReal (2 * R) * (∫⁻ d, S d ∂ν + ENNReal.ofReal (M / (2 * R)) + π.snd (Icc (-M) M)ᶜ) := by
      rwa [mul_comm] at htot
    exact (ENNReal.mul_le_mul_iff_right h2R_pos.ne' ENNReal.ofReal_ne_top).mp hq_le'
  -- Step 3: Send `R → ∞` for fixed `M`, then `M → ∞`.
  have havg_M : ∀ M : ℝ, 0 < M → q ≤ ∫⁻ d, S d ∂ν + π.snd (Icc (-M) M)ᶜ := by
    intro M hM
    have htend : Tendsto (fun n : ℕ => ∫⁻ d, S d ∂ν + ENNReal.ofReal (M / (2 * ((n : ℝ) + 1))) + π.snd (Icc (-M) M)ᶜ)
        atTop (𝓝 (∫⁻ d, S d ∂ν + 0 + π.snd (Icc (-M) M)ᶜ)) := by
      refine (tendsto_const_nhds.add ?_).add tendsto_const_nhds
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      exact tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    simpa using ge_of_tendsto htend (Eventually.of_forall fun n => havg M ((n : ℝ) + 1) hM (by positivity))
  have htend_M : Tendsto (fun n : ℕ => ∫⁻ d, S d ∂ν + π.snd (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1))ᶜ)
      atTop (𝓝 (∫⁻ d, S d ∂ν + 0)) := by
    refine tendsto_const_nhds.add ?_
    have h := tendsto_measure_iInter_atTop (μ := π.snd)
      (s := fun n : ℕ => (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1))ᶜ)
      (fun _ => measurableSet_Icc.compl.nullMeasurableSet)
      (fun i j hij u hu hmem => hu ⟨by linarith [hmem.1, Nat.cast_le (α := ℝ).mpr hij],
                                     by linarith [hmem.2, Nat.cast_le (α := ℝ).mpr hij]⟩)
      ⟨0, measure_ne_top π.snd _⟩
    have hempty : (⋂ n : ℕ, (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1))ᶜ) = ∅ := by
      ext u; simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      intro hall; obtain ⟨n, hn⟩ := exists_nat_ge |u|
      exact hall n (abs_le.mp (by linarith))
    change Tendsto (fun n : ℕ => π.snd (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1))ᶜ) atTop
      (𝓝 (π.snd (⋂ n : ℕ, (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1))ᶜ))) at h
    rwa [hempty, measure_empty] at h
  simpa using ge_of_tendsto htend_M (Eventually.of_forall fun n => havg_M ((n : ℝ) + 1) (by positivity))

/-! ### Part 4: Quality formula for shift-invariant estimators `e(x) = x₀ + c(toDiff x).1` -/

private lemma shift_inv_quality (closed : Bool)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) (δ : ℝ)
    (c : (Fin m → ℝ) → ℝ) (hc : Measurable c) :
    let toDiff : (Fin (m + 1) → ℝ) ≃ᵐ ((Fin m → ℝ) × ℝ) :=
      { toFun := fun x => (fun i => x i.succ - x 0, x 0)
        invFun := fun p => Fin.cons p.2 (fun i => p.2 + p.1 i)
        left_inv := fun x => by
          funext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun p => by ext i <;> simp
        measurable_toFun :=
          Measurable.prodMk
            (measurable_pi_lambda _ fun i => (measurable_pi_apply i.succ).sub (measurable_pi_apply 0))
            (measurable_pi_apply 0)
        measurable_invFun :=
          measurable_pi_lambda _ fun i => Fin.cases measurable_snd
            (fun j => measurable_snd.add ((measurable_pi_apply j).comp measurable_fst)) i }
    let π : Measure ((Fin m → ℝ) × ℝ) := (Measure.pi (fun _ : Fin (m + 1) => μ)).map toDiff
    let e : (Fin (m + 1) → ℝ) → ℝ := fun x => x 0 + c (toDiff x).1
    Measurable e ∧
    (∀ x θ, e (fun i => x i + θ) = e x + θ) ∧
    (⨅ θ : ℝ, Measure.pi (fun _ : Fin (m + 1) => μ)
      {x | if closed then |e (fun i => x i + θ) - θ| ≤ δ else |e (fun i => x i + θ) - θ| < δ}) =
      ∫⁻ d, π.condKernel d {u | if closed then |c d + u| ≤ δ else |c d + u| < δ} ∂π.fst := by
  intro toDiff π e
  have : IsProbabilityMeasure π := Measure.isProbabilityMeasure_map toDiff.measurable.aemeasurable
  refine ⟨(measurable_pi_apply 0).add (hc.comp (measurable_fst.comp toDiff.measurable)), ?_, ?_⟩
  · intro x θ
    have hd : (toDiff (fun i => x i + θ)).1 = (toDiff x).1 := by
      funext i; simp [toDiff]
    simp only [e, hd]; ring
  · have hconst : ∀ θ : ℝ,
        Measure.pi (fun _ : Fin (m + 1) => μ)
          {x | if closed then |e (fun i => x i + θ) - θ| ≤ δ else |e (fun i => x i + θ) - θ| < δ} =
        ∫⁻ d, π.condKernel d {u | if closed then |c d + u| ≤ δ else |c d + u| < δ} ∂π.fst := by
      intro θ
      have hset : {x : Fin (m + 1) → ℝ |
          if closed then |e (fun i => x i + θ) - θ| ≤ δ else |e (fun i => x i + θ) - θ| < δ} =
          toDiff ⁻¹' {p | if closed then |c p.1 + p.2| ≤ δ else |c p.1 + p.2| < δ} := by
        ext x
        have hd : (toDiff (fun i => x i + θ)).1 = (toDiff x).1 := by funext i; simp [toDiff]
        have hval : e (fun i => x i + θ) - θ = c (toDiff x).1 + (toDiff x).2 := by
          dsimp only [e]; rw [hd]; change x 0 + θ + c (toDiff x).1 - θ = c (toDiff x).1 + x 0; ring
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, hval]
      have hm_E : MeasurableSet {p : (Fin m → ℝ) × ℝ |
          if closed then |c p.1 + p.2| ≤ δ else |c p.1 + p.2| < δ} := by
        have hv : Measurable (fun p : (Fin m → ℝ) × ℝ => |c p.1 + p.2|) :=
          continuous_abs.measurable.comp ((hc.comp measurable_fst).add measurable_snd)
        cases closed
        · exact measurableSet_lt hv measurable_const
        · exact measurableSet_le hv measurable_const
      calc Measure.pi (fun _ : Fin (m + 1) => μ)
              {x | if closed then |e (fun i => x i + θ) - θ| ≤ δ else |e (fun i => x i + θ) - θ| < δ}
          = Measure.pi (fun _ : Fin (m + 1) => μ)
              (toDiff ⁻¹' {p | if closed then |c p.1 + p.2| ≤ δ else |c p.1 + p.2| < δ}) := by
            rw [hset]
        _ = π {p | if closed then |c p.1 + p.2| ≤ δ else |c p.1 + p.2| < δ} :=
            (Measure.map_apply toDiff.measurable hm_E).symm
        _ = (π.fst ⊗ₘ π.condKernel) {p | if closed then |c p.1 + p.2| ≤ δ else |c p.1 + p.2| < δ} := by
            conv_lhs => rw [← π.disintegrate π.condKernel]
        _ = ∫⁻ d, π.condKernel d {u | if closed then |c d + u| ≤ δ else |c d + u| < δ} ∂π.fst :=
            Measure.compProd_apply hm_E
    simp_rw [hconst]; simp

end OMA.P_arxiv_2507_08811_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_08811_c2.main := by
  constructor
  · intro μ _ n hn δ hδ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    let toDiff : (Fin (m + 1) → ℝ) ≃ᵐ ((Fin m → ℝ) × ℝ) :=
      { toFun := fun x => (fun i => x i.succ - x 0, x 0)
        invFun := fun p => Fin.cons p.2 (fun i => p.2 + p.1 i)
        left_inv := fun x => by funext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun p => by ext i <;> simp
        measurable_toFun :=
          Measurable.prodMk
            (measurable_pi_lambda _ fun i => (measurable_pi_apply i.succ).sub (measurable_pi_apply 0))
            (measurable_pi_apply 0)
        measurable_invFun :=
          measurable_pi_lambda _ fun i => Fin.cases measurable_snd
            (fun j => measurable_snd.add ((measurable_pi_apply j).comp measurable_fst)) i }
    let π : Measure ((Fin m → ℝ) × ℝ) := (Measure.pi (fun _ : Fin (m + 1) => μ)).map toDiff
    have : IsProbabilityMeasure π := Measure.isProbabilityMeasure_map toDiff.measurable.aemeasurable
    let c := OMA.P_arxiv_2507_08811_c2.argmaxClosed π.condKernel δ
    have hc : Measurable c := OMA.P_arxiv_2507_08811_c2.measurable_argmaxClosed π.condKernel hδ
    obtain ⟨he_m, he_inv, he_q⟩ := OMA.P_arxiv_2507_08811_c2.shift_inv_quality true μ m δ c hc
    refine ⟨fun x => x 0 + c (toDiff x).1, he_m, he_inv, fun f hf => ?_⟩
    have hhs := OMA.P_arxiv_2507_08811_c2.hunt_stein_bound true μ m hδ f hf
    simp only [↓reduceIte] at hhs he_q
    change (⨅ θ : ℝ, Measure.pi (fun _ : Fin (m + 1) => μ) {x | |f (fun i => x i + θ) - θ| ≤ δ}) ≤
      (⨅ θ : ℝ, Measure.pi (fun _ : Fin (m + 1) => μ) {x | |(fun x => x 0 + c (toDiff x).1) (fun i => x i + θ) - θ| ≤ δ})
    refine le_trans hhs ?_
    rw [he_q]
    refine le_of_eq (lintegral_congr fun d => ?_)
    exact (OMA.P_arxiv_2507_08811_c2.argmaxClosed_attains π.condKernel hδ d).symm
  · intro μ _ n hn δ hδ f hf ε hε
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    let toDiff : (Fin (m + 1) → ℝ) ≃ᵐ ((Fin m → ℝ) × ℝ) :=
      { toFun := fun x => (fun i => x i.succ - x 0, x 0)
        invFun := fun p => Fin.cons p.2 (fun i => p.2 + p.1 i)
        left_inv := fun x => by funext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun p => by ext i <;> simp
        measurable_toFun :=
          Measurable.prodMk
            (measurable_pi_lambda _ fun i => (measurable_pi_apply i.succ).sub (measurable_pi_apply 0))
            (measurable_pi_apply 0)
        measurable_invFun :=
          measurable_pi_lambda _ fun i => Fin.cases measurable_snd
            (fun j => measurable_snd.add ((measurable_pi_apply j).comp measurable_fst)) i }
    let π : Measure ((Fin m → ℝ) × ℝ) := (Measure.pi (fun _ : Fin (m + 1) => μ)).map toDiff
    have : IsProbabilityMeasure π := Measure.isProbabilityMeasure_map toDiff.measurable.aemeasurable
    have hhs := OMA.P_arxiv_2507_08811_c2.hunt_stein_bound false μ m hδ f hf
    simp only [Bool.false_eq_true, ↓reduceIte] at hhs
    have hsup_eq : ∫⁻ d, OMA.P_arxiv_2507_08811_c2.supOpen (π.condKernel d) δ ∂π.fst =
        ⨆ K : ℕ, ∫⁻ d, OMA.P_arxiv_2507_08811_c2.winOpen (π.condKernel d) δ
          (OMA.P_arxiv_2507_08811_c2.chooseRatOpen π.condKernel δ K d) ∂π.fst := by
      have hmeas_K : ∀ K : ℕ, Measurable (fun d => OMA.P_arxiv_2507_08811_c2.winOpen (π.condKernel d) δ
          (OMA.P_arxiv_2507_08811_c2.chooseRatOpen π.condKernel δ K d)) := fun K => by
        -- Finite range of `chooseRatOpen`.
        have hfin : ∃ S : Finset ℚ, ∀ d,
            OMA.P_arxiv_2507_08811_c2.chooseRatOpen π.condKernel δ K d ∈ S.image (fun r : ℚ => (r : ℝ)) := by
          induction K with
          | zero => exact ⟨{Denumerable.ofNat ℚ 0}, fun _ => by simp [OMA.P_arxiv_2507_08811_c2.chooseRatOpen]⟩
          | succ j ih =>
            obtain ⟨S, hS⟩ := ih
            refine ⟨insert (Denumerable.ofNat ℚ (j + 1)) S, fun d => ?_⟩
            simp only [OMA.P_arxiv_2507_08811_c2.chooseRatOpen]
            split_ifs
            · simp
            · obtain ⟨r, hr, hre⟩ := Finset.mem_image.mp (hS d)
              exact Finset.mem_image.mpr ⟨r, Finset.mem_insert_of_mem hr, hre⟩
        obtain ⟨S, hS⟩ := hfin
        have hrew : (fun d => OMA.P_arxiv_2507_08811_c2.winOpen (π.condKernel d) δ
            (OMA.P_arxiv_2507_08811_c2.chooseRatOpen π.condKernel δ K d)) =
            fun d => ∑ r ∈ S, if OMA.P_arxiv_2507_08811_c2.chooseRatOpen π.condKernel δ K d = (r : ℝ)
              then OMA.P_arxiv_2507_08811_c2.winOpen (π.condKernel d) δ (r : ℝ) else 0 := by
          funext d
          obtain ⟨r0, hr0, hre⟩ := Finset.mem_image.mp (hS d)
          rw [Finset.sum_eq_single r0]
          · simp [hre]
          · intro r _ hne
            have : OMA.P_arxiv_2507_08811_c2.chooseRatOpen π.condKernel δ K d ≠ (r : ℝ) :=
              fun h => hne (by exact_mod_cast (hre.trans h).symm)
            simp [this]
          · intro h; exact (h hr0).elim
        rw [hrew]
        exact Finset.measurable_sum S fun r _ => Measurable.ite
          (measurableSet_eq_fun (OMA.P_arxiv_2507_08811_c2.measurable_chooseRatOpen π.condKernel δ K) measurable_const)
          (OMA.P_arxiv_2507_08811_c2.measurable_kernel_win π.condKernel (r := (r : ℝ)) (δ := δ) false)
          measurable_const
      rw [← lintegral_iSup hmeas_K (fun i j hij d => OMA.P_arxiv_2507_08811_c2.chooseRatOpen_mono π.condKernel δ d hij)]
      exact lintegral_congr fun d => (OMA.P_arxiv_2507_08811_c2.chooseRatOpen_iSup π.condKernel δ d).symm
    have hq_le_sup : OMA.S_arxiv_2507_08811_c2.quality μ δ f ≤
        ⨆ K : ℕ, ∫⁻ d, OMA.P_arxiv_2507_08811_c2.winOpen (π.condKernel d) δ
          (OMA.P_arxiv_2507_08811_c2.chooseRatOpen π.condKernel δ K d) ∂π.fst := by
      rw [← hsup_eq]; exact hhs
    have hK_exists : ∃ K : ℕ, OMA.S_arxiv_2507_08811_c2.quality μ δ f ≤
        (∫⁻ d, OMA.P_arxiv_2507_08811_c2.winOpen (π.condKernel d) δ
          (OMA.P_arxiv_2507_08811_c2.chooseRatOpen π.condKernel δ K d) ∂π.fst) + ε := by
      by_cases hq0 : OMA.S_arxiv_2507_08811_c2.quality μ δ f = 0
      · exact ⟨0, by rw [hq0]; exact bot_le⟩
      · have hq_ne_top : OMA.S_arxiv_2507_08811_c2.quality μ δ f ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans (iInf_le _ 0) (by
            simpa [measure_univ] using measure_mono (μ := Measure.pi (fun _ : Fin (m + 1) => μ)) (subset_univ _)))
        have hlt : OMA.S_arxiv_2507_08811_c2.quality μ δ f - ε <
            ⨆ K : ℕ, ∫⁻ d, OMA.P_arxiv_2507_08811_c2.winOpen (π.condKernel d) δ
              (OMA.P_arxiv_2507_08811_c2.chooseRatOpen π.condKernel δ K d) ∂π.fst :=
          lt_of_lt_of_le (ENNReal.sub_lt_self hq_ne_top hq0 hε.ne') hq_le_sup
        obtain ⟨K, hK⟩ := lt_iSup_iff.mp hlt
        exact ⟨K, le_trans le_tsub_add (add_le_add hK.le le_rfl)⟩
    obtain ⟨K, hK⟩ := hK_exists
    let c := OMA.P_arxiv_2507_08811_c2.chooseRatOpen π.condKernel δ K
    have hc : Measurable c := OMA.P_arxiv_2507_08811_c2.measurable_chooseRatOpen π.condKernel δ K
    obtain ⟨he_m, he_inv, he_q⟩ := OMA.P_arxiv_2507_08811_c2.shift_inv_quality false μ m δ c hc
    refine ⟨fun x => x 0 + c (toDiff x).1, he_m, he_inv, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at he_q
    change OMA.S_arxiv_2507_08811_c2.quality μ δ f ≤
      (⨅ θ : ℝ, Measure.pi (fun _ : Fin (m + 1) => μ) {x | |(fun x => x 0 + c (toDiff x).1) (fun i => x i + θ) - θ| < δ}) + ε
    rw [he_q]; exact hK
