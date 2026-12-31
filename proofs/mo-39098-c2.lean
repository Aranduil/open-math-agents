import OMAStatements.S_mo_39098_c2

open MeasureTheory unitInterval Filter Topology
open OMA.S_mo_39098_c2

namespace Mo39098C2Proof

private lemma completeSpace_continuousMap_I_real : CompleteSpace C(I, ℝ) :=
  (ContinuousMap.isometryEquivBoundedOfCompact I ℝ).completeSpace_iff.mpr inferInstance

/-! ### Section 1: Finite reduction and Arzela-Ascoli on C(I, R) -/

private lemma isTightMeasureSet_range_of_ge
    (mu : ℕ → @Measure C(I, ℝ) (borel C(I, ℝ)))
    (hprob : ∀ n, IsProbabilityMeasure (mu n))
    (n0 : ℕ)
    (htail : @IsTightMeasureSet C(I, ℝ) (borel C(I, ℝ)) _ (mu '' Set.Ici n0)) :
    Tight mu := by
  let : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
  have : BorelSpace C(I, ℝ) := ⟨rfl⟩
  have : CompleteSpace C(I, ℝ) := completeSpace_continuousMap_I_real
  have hhead : ∀ m : ℕ, IsTightMeasureSet (mu '' Set.Iio m) := by
    intro m
    induction m with
    | zero =>
      rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
      intro ε _
      exact ⟨∅, isCompact_empty, fun _ h => by simp at h⟩
    | succ k ih =>
      have hsub : mu '' Set.Iio (k + 1) ⊆ (mu '' Set.Iio k) ∪ {mu k} := by
        rintro ν ⟨n, hn, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
        · exact Or.inl ⟨n, hlt, rfl⟩
        · exact Or.inr rfl
      have hsing : IsTightMeasureSet {mu k} := by
        have : IsProbabilityMeasure (mu k) := hprob k
        exact isTightMeasureSet_singleton
      exact (ih.union hsing).subset hsub
  have hcov : Set.range mu ⊆ (mu '' Set.Iio n0) ∪ (mu '' Set.Ici n0) := by
    rintro ν ⟨n, rfl⟩
    rcases lt_or_ge n n0 with hlt | hge
    · exact Or.inl ⟨n, hlt, rfl⟩
    · exact Or.inr ⟨n, hge, rfl⟩
  exact ((hhead n0).union htail).subset hcov

private def equiCompactSet (M : ℝ) (δ : ℕ → ℝ) : Set C(I, ℝ) :=
  {f : C(I, ℝ) | |f 0| ≤ M ∧
    ∀ q : ℕ, ∀ s t : I, |(s : ℝ) - t| ≤ δ q → |f s - f t| ≤ 1 / ((q : ℝ) + 1)}

private lemma isClosed_equiCompactSet (M : ℝ) (δ : ℕ → ℝ) :
    IsClosed (equiCompactSet M δ) := by
  have h0 : IsClosed {f : C(I, ℝ) | |f 0| ≤ M} :=
    isClosed_le (Continuous.abs (continuous_eval_const 0)) continuous_const
  have hmod : IsClosed {f : C(I, ℝ) | ∀ q : ℕ, ∀ s t : I,
      |(s : ℝ) - t| ≤ δ q → |f s - f t| ≤ 1 / ((q : ℝ) + 1)} := by
    have heq : {f : C(I, ℝ) | ∀ q : ℕ, ∀ s t : I,
        |(s : ℝ) - t| ≤ δ q → |f s - f t| ≤ 1 / ((q : ℝ) + 1)} =
        ⋂ q : ℕ, ⋂ s : I, ⋂ t : I,
          {f : C(I, ℝ) | |(s : ℝ) - t| ≤ δ q → |f s - f t| ≤ 1 / ((q : ℝ) + 1)} := by
      ext f
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rw [heq]
    refine isClosed_iInter fun q => isClosed_iInter fun s => isClosed_iInter fun t => ?_
    by_cases hst : |(s : ℝ) - t| ≤ δ q
    · simp only [hst, true_implies]
      exact isClosed_le
        (Continuous.abs ((continuous_eval_const s).sub (continuous_eval_const t)))
        continuous_const
    · simp only [hst, false_implies, Set.ofPred_true]
      exact isClosed_univ
  exact h0.inter hmod

private lemma equiCompactSet_uniform_bound (M : ℝ) (δ : ℕ → ℝ) (hδ0 : 0 < δ 0) :
    ∃ B : ℝ, ∀ f ∈ equiCompactSet M δ, ∀ t : I, f t ∈ Set.Icc (-B) B := by
  let N : ℕ := Nat.ceil (1 / δ 0) + 1
  have hNpos : (0 : ℝ) < N := by positivity
  have hinv : 1 / (N : ℝ) ≤ δ 0 := by
    have h1 : 1 / δ 0 ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil (1 / δ 0)) (by exact_mod_cast Nat.le_succ _)
    rw [div_le_iff₀ hNpos]
    rw [div_le_iff₀ hδ0] at h1
    linarith
  refine ⟨max 0 M + N, fun f hf t => ?_⟩
  have hpt : ∀ j : ℕ, j ≤ N → (j : ℝ) / (N : ℝ) * (t : ℝ) ∈ I := by
    intro j hj
    have hjle : (j : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hNpos]
      exact_mod_cast hj
    constructor
    · exact mul_nonneg (div_nonneg (Nat.cast_nonneg j) hNpos.le) t.2.1
    · calc (j : ℝ) / (N : ℝ) * (t : ℝ) ≤ 1 * 1 :=
            mul_le_mul hjle t.2.2 t.2.1 zero_le_one
        _ = 1 := one_mul 1
  have hstep : ∀ j : ℕ, (hj : j ≤ N) →
      |f ⟨(j : ℝ) / (N : ℝ) * (t : ℝ), hpt j hj⟩ - f 0| ≤ (j : ℝ) := by
    intro j
    induction j with
    | zero =>
      intro _
      have hz : (⟨((0 : ℕ) : ℝ) / (N : ℝ) * (t : ℝ), hpt 0 (Nat.zero_le N)⟩ : I) = 0 := by
        ext
        simp
      rw [hz, sub_self, abs_zero, Nat.cast_zero]
    | succ k ih =>
      intro hk
      have hk_le : k ≤ N := Nat.le_of_succ_le hk
      let p1 : I := ⟨((k + 1 : ℕ) : ℝ) / (N : ℝ) * (t : ℝ), hpt (k + 1) hk⟩
      let p0 : I := ⟨(k : ℝ) / (N : ℝ) * (t : ℝ), hpt k hk_le⟩
      have hdist : |(p1 : ℝ) - p0| ≤ δ 0 := by
        have hdiff : (p1 : ℝ) - p0 = 1 / (N : ℝ) * (t : ℝ) := by
          simp only [p1, p0, Nat.cast_add, Nat.cast_one]
          ring
        rw [hdiff, abs_of_nonneg (mul_nonneg (div_nonneg zero_le_one hNpos.le) t.2.1)]
        calc 1 / (N : ℝ) * (t : ℝ) ≤ 1 / (N : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left t.2.2 (div_nonneg zero_le_one hNpos.le)
          _ = 1 / (N : ℝ) := mul_one _
          _ ≤ δ 0 := hinv
      have hinc : |f p1 - f p0| ≤ 1 := by
        simpa using hf.2 0 p1 p0 hdist
      have hprev := ih hk_le
      calc |f p1 - f 0| = |(f p1 - f p0) + (f p0 - f 0)| := by ring_nf
        _ ≤ |f p1 - f p0| + |f p0 - f 0| := abs_add_le _ _
        _ ≤ 1 + (k : ℝ) := add_le_add hinc hprev
        _ = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  have hNt : (⟨(N : ℝ) / (N : ℝ) * (t : ℝ), hpt N le_rfl⟩ : I) = t := by
    ext
    simp
  have hft : |f t - f 0| ≤ (N : ℝ) := by
    simpa [hNt] using hstep N le_rfl
  have habs : |f t| ≤ max 0 M + (N : ℝ) := by
    calc |f t| = |(f t - f 0) + f 0| := by ring_nf
      _ ≤ |f t - f 0| + |f 0| := abs_add_le _ _
      _ ≤ (N : ℝ) + M := add_le_add hft hf.1
      _ ≤ max 0 M + (N : ℝ) := by linarith [le_max_right (0 : ℝ) M]
  exact abs_le.mp habs

private lemma isCompact_equiCompactSet (M : ℝ) (δ : ℕ → ℝ) (hδ : ∀ q, 0 < δ q) :
    IsCompact (equiCompactSet M δ) := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact I ℝ
  have hclosed : IsClosed (e '' equiCompactSet M δ) := by
    have hpre : e '' equiCompactSet M δ = e.symm ⁻¹' equiCompactSet M δ := by
      ext g
      exact ⟨fun ⟨f, hf, hfg⟩ => by
          rw [← hfg, Set.mem_preimage, e.symm_apply_apply]
          exact hf,
        fun hg => ⟨e.symm g, hg, e.apply_symm_apply g⟩⟩
    rw [hpre]
    exact (isClosed_equiCompactSet M δ).preimage e.symm.continuous
  obtain ⟨B, hB⟩ := equiCompactSet_uniform_bound M δ (hδ 0)
  have hin : ∀ (g : BoundedContinuousFunction I ℝ) (x : I),
      g ∈ e '' equiCompactSet M δ → g x ∈ Set.Icc (-B) B := by
    rintro _ x ⟨f, hf, rfl⟩
    exact hB f hf x
  have hequi : Equicontinuous ((↑) : (e '' equiCompactSet M δ) → I → ℝ) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
    refine ⟨δ q, hδ q, fun y hy g => ?_⟩
    rcases g.2 with ⟨f, hf, hfg⟩
    have hxy : |(x : ℝ) - y| ≤ δ q := by
      have : dist y x < δ q := hy
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] at this
      exact this.le
    have hval : dist (g.1 x) (g.1 y) = |f x - f y| := by
      rw [← hfg, Real.dist_eq]
      rfl
    rw [hval]
    exact lt_of_le_of_lt (hf.2 q x y hxy) hq
  have hcomp_img : IsCompact (e '' equiCompactSet M δ) :=
    BoundedContinuousFunction.arzela_ascoli₂ (Set.Icc (-B) B) isCompact_Icc
      (e '' equiCompactSet M δ) hclosed hin hequi
  have hpre : e.symm '' (e '' equiCompactSet M δ) = equiCompactSet M δ := by
    ext f
    simp
  rw [← hpre]
  exact hcomp_img.image e.symm.continuous

private lemma isCompact_uniformEquicontinuous (K : Set C(I, ℝ)) (hK : IsCompact K) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ f ∈ K, ∀ s t : I, |(s : ℝ) - t| ≤ δ → |f s - f t| < ε := by
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨F, hcov⟩ := hK.elim_finite_subcover
    (fun f : C(I, ℝ) => Metric.ball f (ε / 3))
    (fun _ => Metric.isOpen_ball)
    (fun f _ => Set.mem_iUnion.mpr ⟨f, Metric.mem_ball_self hε3⟩)
  have huc : ∀ f : C(I, ℝ), ∃ δ : ℝ, 0 < δ ∧
      ∀ s t : I, |(s : ℝ) - t| ≤ δ → |f s - f t| < ε / 3 := by
    intro f
    have hfuc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
    rw [Metric.uniformContinuous_iff] at hfuc
    obtain ⟨δ0, hδ0, hδ0_prop⟩ := hfuc (ε / 3) hε3
    refine ⟨δ0 / 2, by linarith, fun s t hst => ?_⟩
    have hd : dist s t < δ0 := by
      rw [Subtype.dist_eq, Real.dist_eq]
      linarith
    simpa [Real.dist_eq] using hδ0_prop hd
  choose δf hδf_pos hδf_prop using huc
  let δ : ℝ := if hF : F.Nonempty then F.inf' hF δf else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hF
    · rw [Finset.lt_inf'_iff]
      intro f _
      exact hδf_pos f
    · exact zero_lt_one
  refine ⟨δ, hδ_pos, fun f hf s t hst => ?_⟩
  have hfmem : f ∈ ⋃ g ∈ F, Metric.ball g (ε / 3) := hcov hf
  rw [Set.mem_iUnion₂] at hfmem
  obtain ⟨g, hgF, hfg⟩ := hfmem
  have hFne : F.Nonempty := ⟨g, hgF⟩
  have hδ_le : δ ≤ δf g := by
    dsimp only [δ]
    rw [dif_pos hFne]
    exact Finset.inf'_le δf hgF
  have hgs : |f s - g s| < ε / 3 := by
    have h1 : dist (f s) (g s) ≤ dist f g := ContinuousMap.dist_apply_le_dist s
    rw [Real.dist_eq] at h1
    exact lt_of_le_of_lt h1 (Metric.mem_ball.mp hfg)
  have hgt : |g t - f t| < ε / 3 := by
    have h1 : dist (f t) (g t) ≤ dist f g := ContinuousMap.dist_apply_le_dist t
    rw [Real.dist_eq, abs_sub_comm] at h1
    exact lt_of_le_of_lt h1 (Metric.mem_ball.mp hfg)
  have hg_st : |g s - g t| < ε / 3 := hδf_prop g s t (le_trans hst hδ_le)
  calc |f s - f t| = |(f s - g s) + (g s - g t) + (g t - f t)| := by ring_nf
    _ ≤ |(f s - g s) + (g s - g t)| + |g t - f t| := abs_add_le _ _
    _ ≤ |f s - g s| + |g s - g t| + |g t - f t| := by linarith [abs_add_le (f s - g s) (g s - g t)]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-! ### Section 2: Deterministic dyadic chaining -/

private noncomputable def dyadicPt (r j : ℕ) : I :=
  ⟨((min j (2 ^ r) : ℕ) : ℝ) / (2 : ℝ) ^ r, by
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      exact_mod_cast Nat.min_le_right j (2 ^ r)⟩

private lemma dyadicPt_val_of_le {r j : ℕ} (hj : j ≤ 2 ^ r) :
    (dyadicPt r j : ℝ) = (j : ℝ) / (2 : ℝ) ^ r := by
  simp [dyadicPt, Nat.min_eq_left hj]

private lemma dyadicPt_step_dist (r j : ℕ) (hj : j < 2 ^ r) :
    |(dyadicPt r (j + 1) : ℝ) - (dyadicPt r j : ℝ)| ≤ (2 : ℝ) ^ (-(r : ℤ)) := by
  rw [dyadicPt_val_of_le (Nat.succ_le_of_lt hj), dyadicPt_val_of_le hj.le]
  have hdiff : ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ r - (j : ℝ) / (2 : ℝ) ^ r = (2 : ℝ) ^ (-(r : ℤ)) := by
    rw [zpow_neg, zpow_natCast, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  rw [hdiff, abs_of_pos (by positivity)]

private noncomputable def dyadicIdx (r : ℕ) (x : I) : ℕ :=
  Nat.floor ((2 : ℝ) ^ r * (x : ℝ))

private lemma dyadicIdx_le (r : ℕ) (x : I) : dyadicIdx r x ≤ 2 ^ r := by
  unfold dyadicIdx
  apply Nat.floor_le_of_le
  push_cast
  calc (2 : ℝ) ^ r * (x : ℝ) ≤ (2 : ℝ) ^ r * 1 :=
        mul_le_mul_of_nonneg_left x.2.2 (by positivity)
    _ = (2 : ℝ) ^ r := mul_one _

private lemma dyadicPt_dyadicIdx_val (r : ℕ) (x : I) :
    (dyadicPt r (dyadicIdx r x) : ℝ) = (dyadicIdx r x : ℝ) / (2 : ℝ) ^ r :=
  dyadicPt_val_of_le (dyadicIdx_le r x)

private lemma dyadicPt_dyadicIdx_dist (r : ℕ) (x : I) :
    |(x : ℝ) - (dyadicPt r (dyadicIdx r x) : ℝ)| ≤ (2 : ℝ) ^ (-(r : ℤ)) := by
  rw [dyadicPt_dyadicIdx_val]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hnn : 0 ≤ (2 : ℝ) ^ r * (x : ℝ) := mul_nonneg hpow.le x.2.1
  have hlo : (dyadicIdx r x : ℝ) ≤ (2 : ℝ) ^ r * (x : ℝ) := Nat.floor_le hnn
  have hhi : (2 : ℝ) ^ r * (x : ℝ) < (dyadicIdx r x : ℝ) + 1 := Nat.lt_floor_add_one _
  have h0 : 0 ≤ (x : ℝ) - (dyadicIdx r x : ℝ) / (2 : ℝ) ^ r := by
    rw [sub_nonneg, div_le_iff₀ hpow]
    linarith
  have h1 : (x : ℝ) - (dyadicIdx r x : ℝ) / (2 : ℝ) ^ r ≤ 1 / (2 : ℝ) ^ r := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hpow]
    linarith
  rw [abs_of_nonneg h0, zpow_neg, zpow_natCast, ← one_div]
  exact h1

private lemma tendsto_dyadicPt_dyadicIdx (x : I) :
    Tendsto (fun r : ℕ => dyadicPt r (dyadicIdx r x)) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim : Tendsto (fun r : ℕ => ((1 / 2 : ℝ) ^ r)) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨N, fun r hr => ?_⟩
  have h1 := dyadicPt_dyadicIdx_dist r x
  have h2 : (2 : ℝ) ^ (-(r : ℤ)) = (1 / 2 : ℝ) ^ r := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  have h3 : |(1 / 2 : ℝ) ^ r - 0| < ε := by
    simpa [Real.dist_eq] using hN r hr
  rw [sub_zero, abs_of_pos (by positivity)] at h3
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (by rwa [h2] at h1) h3

private lemma dyadicPt_succ_double (r j : ℕ) (hj : j ≤ 2 ^ r) :
    dyadicPt (r + 1) (2 * j) = dyadicPt r j := by
  ext
  have hj2 : 2 * j ≤ 2 ^ (r + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 hj
  rw [dyadicPt_val_of_le hj2, dyadicPt_val_of_le hj]
  push_cast
  rw [pow_succ']
  field_simp

private lemma dyadicIdx_succ_cases (r : ℕ) (x : I) :
    dyadicIdx (r + 1) x = 2 * dyadicIdx r x ∨ dyadicIdx (r + 1) x = 2 * dyadicIdx r x + 1 := by
  have hnn : 0 ≤ (2 : ℝ) ^ r * (x : ℝ) := mul_nonneg (by positivity) x.2.1
  have hnn1 : 0 ≤ (2 : ℝ) ^ (r + 1) * (x : ℝ) := mul_nonneg (by positivity) x.2.1
  have hlo : (dyadicIdx r x : ℝ) ≤ (2 : ℝ) ^ r * (x : ℝ) := Nat.floor_le hnn
  have hhi : (2 : ℝ) ^ r * (x : ℝ) < (dyadicIdx r x : ℝ) + 1 := Nat.lt_floor_add_one _
  have hge : 2 * dyadicIdx r x ≤ dyadicIdx (r + 1) x := by
    dsimp only [dyadicIdx] at hlo ⊢
    rw [Nat.le_floor_iff hnn1]
    push_cast
    rw [pow_succ']
    linarith
  have hlt : dyadicIdx (r + 1) x < 2 * dyadicIdx r x + 2 := by
    dsimp only [dyadicIdx] at hhi ⊢
    rw [Nat.floor_lt hnn1]
    push_cast
    rw [pow_succ']
    linarith
  omega

private lemma dyadic_chain_bound
    (f : C(I, ℝ)) (m : ℕ) (b : ℕ → ℝ)
    (hb_nonneg : ∀ r, 0 ≤ b r) (hb_sum : Summable b)
    (hf : ∀ r ≥ m, ∀ j < 2 ^ r,
      |f (dyadicPt r (j + 1)) - f (dyadicPt r j)| ≤ b r)
    (s t : I) (hst : |(t : ℝ) - s| ≤ (2 : ℝ) ^ (-(m : ℤ))) :
    |f t - f s| ≤ 3 * ∑' k : ℕ, b (m + k) := by
  have hstep : ∀ x : I, ∀ r ≥ m,
      |f (dyadicPt (r + 1) (dyadicIdx (r + 1) x)) - f (dyadicPt r (dyadicIdx r x))| ≤ b (r + 1) := by
    intro x r hr
    rw [← dyadicPt_succ_double r (dyadicIdx r x) (dyadicIdx_le r x)]
    rcases dyadicIdx_succ_cases r x with h0 | h1
    · rw [h0, sub_self, abs_zero]
      exact hb_nonneg (r + 1)
    · rw [h1]
      have hlt : 2 * dyadicIdx r x < 2 ^ (r + 1) := by
        have hle := dyadicIdx_le (r + 1) x
        omega
      exact hf (r + 1) (by omega) (2 * dyadicIdx r x) hlt
  have htail_approx : ∀ x : I,
      |f x - f (dyadicPt m (dyadicIdx m x))| ≤ ∑' k : ℕ, b (m + 1 + k) := by
    intro x
    have hfin : ∀ N : ℕ,
        |f (dyadicPt (m + N) (dyadicIdx (m + N) x)) - f (dyadicPt m (dyadicIdx m x))| ≤
          ∑ k ∈ Finset.range N, b (m + 1 + k) := by
      intro N
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hs1 := hstep x (m + k) (by omega)
        have hadd : m + (k + 1) = (m + k) + 1 := by omega
        have hadd2 : m + 1 + k = (m + k) + 1 := by omega
        rw [hadd, hadd2]
        calc |f (dyadicPt (m + k + 1) (dyadicIdx (m + k + 1) x)) - f (dyadicPt m (dyadicIdx m x))|
            = |(f (dyadicPt (m + k + 1) (dyadicIdx (m + k + 1) x)) -
                f (dyadicPt (m + k) (dyadicIdx (m + k) x))) +
               (f (dyadicPt (m + k) (dyadicIdx (m + k) x)) - f (dyadicPt m (dyadicIdx m x)))| := by
              ring_nf
          _ ≤ |f (dyadicPt (m + k + 1) (dyadicIdx (m + k + 1) x)) -
                f (dyadicPt (m + k) (dyadicIdx (m + k) x))| +
              |f (dyadicPt (m + k) (dyadicIdx (m + k) x)) - f (dyadicPt m (dyadicIdx m x))| :=
              abs_add_le _ _
          _ ≤ b (m + k + 1) + ∑ i ∈ Finset.range k, b (m + 1 + i) := add_le_add hs1 ih
          _ = (∑ i ∈ Finset.range k, b (m + 1 + i)) + b (m + k + 1) := add_comm _ _
    have hlimL : Tendsto (fun N : ℕ =>
        |f (dyadicPt (m + N) (dyadicIdx (m + N) x)) - f (dyadicPt m (dyadicIdx m x))|)
        atTop (𝓝 |f x - f (dyadicPt m (dyadicIdx m x))|) := by
      have h1 : Tendsto (fun N : ℕ => dyadicPt (m + N) (dyadicIdx (m + N) x)) atTop (𝓝 x) := by
        have h0 := (tendsto_dyadicPt_dyadicIdx x).comp (tendsto_add_atTop_nat m)
        exact h0.congr (fun N => by simp only [Function.comp_apply, Nat.add_comm])
      exact ((f.continuous.tendsto x).comp h1 |>.sub_const _).abs
    have hsum_shift : Summable (fun k : ℕ => b (m + 1 + k)) := by
      have := (summable_nat_add_iff (m + 1)).mpr hb_sum
      exact this.congr (fun k => by rw [Nat.add_comm])
    have hlimR : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, b (m + 1 + k))
        atTop (𝓝 (∑' k : ℕ, b (m + 1 + k))) :=
      hsum_shift.hasSum.tendsto_sum_nat
    exact le_of_tendsto_of_tendsto hlimL hlimR (Eventually.of_forall hfin)
  have hbase_le : ∀ u v : I, (u : ℝ) ≤ (v : ℝ) → (v : ℝ) - (u : ℝ) ≤ (2 : ℝ) ^ (-(m : ℤ)) →
      |f (dyadicPt m (dyadicIdx m v)) - f (dyadicPt m (dyadicIdx m u))| ≤ b m := by
    intro u v huv hvud
    have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hle_idx : dyadicIdx m u ≤ dyadicIdx m v := by
      unfold dyadicIdx
      exact Nat.floor_mono (mul_le_mul_of_nonneg_left huv hpow.le)
    have hlt_idx : dyadicIdx m v < dyadicIdx m u + 2 := by
      unfold dyadicIdx
      rw [Nat.floor_lt (mul_nonneg hpow.le v.2.1)]
      have h1 : (2 : ℝ) ^ m * (u : ℝ) < (Nat.floor ((2 : ℝ) ^ m * (u : ℝ)) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h2 : (2 : ℝ) ^ m * ((v : ℝ) - (u : ℝ)) ≤ 1 := by
        calc (2 : ℝ) ^ m * ((v : ℝ) - (u : ℝ))
            ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℤ)) :=
              mul_le_mul_of_nonneg_left hvud hpow.le
          _ = 1 := by rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ hpow.ne']
      push_cast
      linarith
    have hcases : dyadicIdx m v = dyadicIdx m u ∨ dyadicIdx m v = dyadicIdx m u + 1 := by omega
    rcases hcases with heq | hsucc
    · rw [heq, sub_self, abs_zero]
      exact hb_nonneg m
    · rw [hsucc]
      have hlt : dyadicIdx m u < 2 ^ m := by
        have hv_le := dyadicIdx_le m v
        omega
      exact hf m le_rfl (dyadicIdx m u) hlt
  have hbase : |f (dyadicPt m (dyadicIdx m t)) - f (dyadicPt m (dyadicIdx m s))| ≤ b m := by
    rcases le_total (s : ℝ) (t : ℝ) with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hst
      exact hbase_le s t hle hst
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hst
      rw [abs_sub_comm]
      exact hbase_le t s hle hst
  have htsum_split : ∑' k : ℕ, b (m + k) = b m + ∑' k : ℕ, b (m + 1 + k) := by
    have hsum_m : Summable (fun k : ℕ => b (m + k)) := by
      have := (summable_nat_add_iff m).mpr hb_sum
      exact this.congr (fun k => by rw [Nat.add_comm])
    rw [hsum_m.tsum_eq_zero_add, add_zero]
    congr 1
    exact tsum_congr (fun k => congrArg b (by omega))
  have hS_nn : 0 ≤ ∑' k : ℕ, b (m + 1 + k) :=
    tsum_nonneg (fun k => hb_nonneg (m + 1 + k))
  calc |f t - f s|
      = |(f t - f (dyadicPt m (dyadicIdx m t))) +
         (f (dyadicPt m (dyadicIdx m t)) - f (dyadicPt m (dyadicIdx m s))) +
         (f (dyadicPt m (dyadicIdx m s)) - f s)| := by ring_nf
    _ ≤ |(f t - f (dyadicPt m (dyadicIdx m t))) +
         (f (dyadicPt m (dyadicIdx m t)) - f (dyadicPt m (dyadicIdx m s)))| +
        |f (dyadicPt m (dyadicIdx m s)) - f s| := abs_add_le _ _
    _ ≤ |f t - f (dyadicPt m (dyadicIdx m t))| +
        |f (dyadicPt m (dyadicIdx m t)) - f (dyadicPt m (dyadicIdx m s))| +
        |f s - f (dyadicPt m (dyadicIdx m s))| := by
        rw [abs_sub_comm (f (dyadicPt m (dyadicIdx m s))) (f s)]
        linarith [abs_add_le (f t - f (dyadicPt m (dyadicIdx m t)))
          (f (dyadicPt m (dyadicIdx m t)) - f (dyadicPt m (dyadicIdx m s)))]
    _ ≤ (∑' k : ℕ, b (m + 1 + k)) + b m + (∑' k : ℕ, b (m + 1 + k)) := by
        linarith [htail_approx t, htail_approx s, hbase]
    _ ≤ 3 * (b m + ∑' k : ℕ, b (m + 1 + k)) := by linarith [hb_nonneg m, hS_nn]
    _ = 3 * ∑' k : ℕ, b (m + k) := by rw [htsum_split]

/-! ### Section 3: Master theorem — Conjunct 4 (General dyadic chaining) -/

private lemma measurable_inc_rpow (gam : ℝ) (hgam : 0 < gam) (t1 t2 : I) :
    @Measurable C(I, ℝ) ENNReal (borel C(I, ℝ)) _
      (fun f : C(I, ℝ) => ENNReal.ofReal (|f t2 - f t1| ^ gam)) := by
  let : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
  have : BorelSpace C(I, ℝ) := ⟨rfl⟩
  have hcont : Continuous (fun f : C(I, ℝ) => |f t2 - f t1| ^ gam) :=
    Continuous.rpow_const
      (Continuous.abs ((continuous_eval_const t2).sub (continuous_eval_const t1)))
      (fun _ => Or.inr hgam.le)
  exact ENNReal.continuous_ofReal.comp hcont |>.measurable

private lemma conjunct4_dyadic :
    ∀ mu : ℕ → @Measure C(I, ℝ) (borel C(I, ℝ)), (∀ n, IsProbabilityMeasure (mu n)) →
      ∀ (gam : ℝ) (w : ℕ → ℝ), 0 < gam → (∀ k, 0 ≤ w k) →
        Summable (fun k : ℕ => ((2 : ℝ) ^ k * w k) ^ (1 / (gam + 1))) →
        TightAtZero mu →
        (∃ n0 : ℕ, ∀ n ≥ n0, ∀ k : ℕ, ∀ t1 t2 : I, |(t2 : ℝ) - t1| ≤ (2 : ℝ) ^ (-(k : ℤ)) →
          ∫⁻ f, ENNReal.ofReal (|f t2 - f t1| ^ gam) ∂(mu n) ≤ ENNReal.ofReal (w k)) →
        Tight mu := by
  intro mu hprob gam w hgam hw hsum htight0 ⟨n0, hbound⟩
  let : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
  have : BorelSpace C(I, ℝ) := ⟨rfl⟩
  refine isTightMeasureSet_range_of_ge mu hprob n0 ?_
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  let εr : ℝ := (min ε 1).toReal
  have hmin_pos : 0 < min ε 1 := lt_min hε zero_lt_one
  have hmin_ne_top : min ε 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right ε 1)
  have hεr_pos : 0 < εr := ENNReal.toReal_pos hmin_pos.ne' hmin_ne_top
  have hεr_le : ENNReal.ofReal εr ≤ ε := by
    rw [ENNReal.ofReal_toReal hmin_ne_top]
    exact min_le_left ε 1
  -- Bound at 0 from TightAtZero
  have htight0' := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le).mp htight0
  obtain ⟨K0, hK0_comp, hK0_le⟩ :=
    htight0' (ENNReal.ofReal (εr / 2)) (ENNReal.ofReal_pos.mpr (by linarith))
  obtain ⟨M0, hM0⟩ := hK0_comp.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max 0 M0
  have hM_bound : ∀ n : ℕ, mu n {f : C(I, ℝ) | ¬ |f 0| ≤ M} ≤ ENNReal.ofReal (εr / 2) := by
    intro n
    have heval_meas : Measurable (fun f : C(I, ℝ) => f 0) :=
      (continuous_eval_const 0).measurable
    have hK0_meas : MeasurableSet K0ᶜ := hK0_comp.isClosed.measurableSet.compl
    have hsub : {f : C(I, ℝ) | ¬ |f 0| ≤ M} ⊆ (fun f : C(I, ℝ) => f 0) ⁻¹' K0ᶜ := by
      intro f hf hfK0
      have hball : f 0 ∈ Metric.closedBall (0 : ℝ) M0 := hM0 hfK0
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
      exact hf (le_trans hball (le_max_right 0 M0))
    calc mu n {f : C(I, ℝ) | ¬ |f 0| ≤ M}
        ≤ mu n ((fun f : C(I, ℝ) => f 0) ⁻¹' K0ᶜ) := measure_mono hsub
      _ = ((mu n).map (fun f : C(I, ℝ) => f 0)) K0ᶜ :=
          (Measure.map_apply heval_meas hK0_meas).symm
      _ ≤ ENNReal.ofReal (εr / 2) := hK0_le _ ⟨n, rfl⟩
  -- Dyadic chaining sequence
  let a : ℕ → ℝ := fun k => ((2 : ℝ) ^ k * w k) ^ (1 / (gam + 1))
  have ha_nn : ∀ k, 0 ≤ a k := fun k => Real.rpow_nonneg (mul_nonneg (by positivity) (hw k)) _
  have ha_zero_imp : ∀ k, a k = 0 → w k = 0 := by
    intro k hak
    have hpos_exp : 0 < 1 / (gam + 1) := by positivity
    have hprod_nn : 0 ≤ (2 : ℝ) ^ k * w k := mul_nonneg (by positivity) (hw k)
    have h0 : (2 : ℝ) ^ k * w k = 0 := by
      have := (Real.rpow_eq_zero hprod_nn hpos_exp.ne').mp hak
      exact this
    rcases mul_eq_zero.mp h0 with h2 | hwk
    · exact absurd h2 (by positivity)
    · exact hwk
  have hbad_zero : ∀ n ≥ n0, ∀ r : ℕ, w r = 0 →
      mu n {f : C(I, ℝ) | ∃ j ∈ Finset.range (2 ^ r),
        0 < |f (dyadicPt r (j + 1)) - f (dyadicPt r j)|} = 0 := by
    intro n hn r hwr
    have heq_set : {f : C(I, ℝ) | ∃ j ∈ Finset.range (2 ^ r),
        0 < |f (dyadicPt r (j + 1)) - f (dyadicPt r j)|} =
        ⋃ j ∈ Finset.range (2 ^ r),
          {f : C(I, ℝ) | 0 < |f (dyadicPt r (j + 1)) - f (dyadicPt r j)|} := by
      ext f
      simp
    rw [heq_set]
    refine le_antisymm ?_ zero_le
    refine (measure_biUnion_finset_le _ _).trans ?_
    rw [Finset.sum_eq_zero]
    intro j hj
    rw [Finset.mem_range] at hj
    have hint0 : ∫⁻ f, ENNReal.ofReal (|f (dyadicPt r (j + 1)) - f (dyadicPt r j)| ^ gam) ∂(mu n) = 0 := by
      refine le_antisymm ?_ zero_le
      have hb := hbound n hn r (dyadicPt r j) (dyadicPt r (j + 1)) (dyadicPt_step_dist r j hj)
      simpa [hwr] using hb
    have hae := (lintegral_eq_zero_iff (measurable_inc_rpow gam hgam (dyadicPt r j)
      (dyadicPt r (j + 1)))).mp hint0
    have hnull : mu n {f : C(I, ℝ) |
        ENNReal.ofReal (|f (dyadicPt r (j + 1)) - f (dyadicPt r j)| ^ gam) ≠ 0} = 0 :=
      ae_iff.mp hae
    have hsub : {f : C(I, ℝ) | 0 < |f (dyadicPt r (j + 1)) - f (dyadicPt r j)|} ⊆
        {f : C(I, ℝ) | ENNReal.ofReal (|f (dyadicPt r (j + 1)) - f (dyadicPt r j)| ^ gam) ≠ 0} := by
      intro f hf
      simp only [Set.mem_ofPred_eq, ne_eq, ENNReal.ofReal_eq_zero, not_le] at hf ⊢
      exact Real.rpow_pos_of_pos hf gam
    exact le_antisymm ((measure_mono hsub).trans hnull.le) zero_le
  let T : ℕ → ℝ := fun m => ∑' k : ℕ, a (m + k)
  have hT_nn : ∀ m, 0 ≤ T m := fun m => tsum_nonneg (fun k => ha_nn (m + k))
  have hT_tendsto : Tendsto T atTop (𝓝 0) := by
    have hTeq : ∀ m, T m = (∑' k : ℕ, a k) - ∑ k ∈ Finset.range m, a k := by
      intro m
      have h := hsum.sum_add_tsum_nat_add m
      have hshift : (∑' k : ℕ, a (k + m)) = T m := by
        dsimp only [T]
        congr 1
        ext k
        rw [Nat.add_comm]
      linarith
    have h1 : Tendsto (fun m : ℕ => (∑' k : ℕ, a k) - ∑ k ∈ Finset.range m, a k) atTop
        (𝓝 ((∑' k : ℕ, a k) - ∑' k : ℕ, a k)) :=
      tendsto_const_nhds.sub hsum.hasSum.tendsto_sum_nat
    rw [sub_self] at h1
    exact h1.congr (fun m => (hTeq m).symm)
  -- Modulus control for each q : ℕ
  have hmod_exists : ∀ q : ℕ, ∃ δq : ℝ, 0 < δq ∧ ∀ n ≥ n0,
      mu n {f : C(I, ℝ) | ¬ ∀ s t : I, |(s : ℝ) - t| ≤ δq → |f s - f t| ≤ 1 / ((q : ℝ) + 1)} ≤
        ENNReal.ofReal (εr / (2 : ℝ) ^ (q + 2)) := by
    intro q
    let η : ℝ := 1 / ((q : ℝ) + 1)
    let εq : ℝ := εr / (2 : ℝ) ^ (q + 2)
    have hη_pos : 0 < η := by positivity
    have hεq_pos : 0 < εq := by positivity
    by_cases hzero : ∃ m : ℕ, T m = 0
    · obtain ⟨m, hm⟩ := hzero
      refine ⟨(2 : ℝ) ^ (-(m : ℤ)), by positivity, fun n hn => ?_⟩
      have hsum_m : Summable (fun k : ℕ => a (m + k)) := by
        have h1 : Summable (fun k : ℕ => a (k + m)) := (summable_nat_add_iff m).mpr hsum
        exact h1.congr (fun k => by rw [Nat.add_comm])
      have ha_zero : ∀ k : ℕ, a (m + k) = 0 := by
        intro k
        have hle : a (m + k) ≤ ∑' i : ℕ, a (m + i) := by
          simpa using Summable.sum_le_tsum ({k} : Finset ℕ)
            (fun i _ => ha_nn (m + i)) hsum_m
        exact le_antisymm (hle.trans hm.le) (ha_nn (m + k))
      have hsub : {f : C(I, ℝ) | ¬ ∀ s t : I, |(s : ℝ) - t| ≤ (2 : ℝ) ^ (-(m : ℤ)) →
          |f s - f t| ≤ η} ⊆
          ⋃ k : ℕ, {f : C(I, ℝ) | ∃ j ∈ Finset.range (2 ^ (m + k)),
            0 < |f (dyadicPt (m + k) (j + 1)) - f (dyadicPt (m + k) j)|} := by
        intro f hf
        by_contra hnot
        apply hf
        intro s t hst
        have hgood : ∀ r ≥ m, ∀ j < 2 ^ r,
            |f (dyadicPt r (j + 1)) - f (dyadicPt r j)| ≤ (0 : ℝ) := by
          intro r hr j hj
          by_contra hgt
          push Not at hgt
          apply hnot
          refine Set.mem_iUnion.mpr ⟨r - m, ?_⟩
          have hrk : m + (r - m) = r := by omega
          rw [hrk]
          exact ⟨j, Finset.mem_range.mpr hj, hgt⟩
        have hchain := dyadic_chain_bound f m (fun _ => 0) (fun _ => le_rfl) summable_zero
          hgood s t (by rwa [abs_sub_comm])
        simp only [tsum_zero, mul_zero] at hchain
        rw [abs_sub_comm]
        exact le_trans hchain hη_pos.le
      calc mu n {f : C(I, ℝ) | ¬ ∀ s t : I, |(s : ℝ) - t| ≤ (2 : ℝ) ^ (-(m : ℤ)) →
              |f s - f t| ≤ η}
          ≤ mu n (⋃ k : ℕ, {f : C(I, ℝ) | ∃ j ∈ Finset.range (2 ^ (m + k)),
              0 < |f (dyadicPt (m + k) (j + 1)) - f (dyadicPt (m + k) j)|}) := measure_mono hsub
        _ ≤ ∑' k : ℕ, mu n {f : C(I, ℝ) | ∃ j ∈ Finset.range (2 ^ (m + k)),
              0 < |f (dyadicPt (m + k) (j + 1)) - f (dyadicPt (m + k) j)|} := measure_iUnion_le _
        _ = 0 := by
            rw [ENNReal.tsum_eq_zero]
            intro k
            exact hbad_zero n hn (m + k) (ha_zero_imp (m + k) (ha_zero k))
        _ ≤ ENNReal.ofReal εq := zero_le
    · push Not at hzero
      have hT_pos : ∀ m, 0 < T m := fun m => lt_of_le_of_ne (hT_nn m) (Ne.symm (hzero m))
      have hphi_tendsto : Tendsto (fun m : ℕ => (3 / η) ^ gam * (T m) ^ (gam + 1)) atTop (𝓝 0) := by
        have hcont : Continuous (fun x : ℝ => (3 / η) ^ gam * x ^ (gam + 1)) :=
          continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr (by linarith)))
        have h0val : (3 / η) ^ gam * (0 : ℝ) ^ (gam + 1) = 0 := by
          rw [Real.zero_rpow (by linarith), mul_zero]
        have hcomp : Tendsto (fun m : ℕ => (3 / η) ^ gam * (T m) ^ (gam + 1)) atTop
            (𝓝 ((3 / η) ^ gam * (0 : ℝ) ^ (gam + 1))) :=
          (hcont.tendsto 0).comp hT_tendsto
        rwa [h0val] at hcomp
      have hev : ∀ᶠ m in atTop, (3 / η) ^ gam * (T m) ^ (gam + 1) < εq :=
        hphi_tendsto.eventually (Iio_mem_nhds hεq_pos)
      obtain ⟨m, hm_ineq⟩ := hev.exists
      let c : ℝ := η / (3 * T m)
      have hc_pos : 0 < c := div_pos hη_pos (mul_pos (by norm_num) (hT_pos m))
      let b : ℕ → ℝ := fun r => c * a r
      have hb_nn : ∀ r, 0 ≤ b r := fun r => mul_nonneg hc_pos.le (ha_nn r)
      have hb_sum : Summable b := hsum.mul_left c
      have h3b : 3 * ∑' k : ℕ, b (m + k) = η := by
        have h1 : ∑' k : ℕ, b (m + k) = c * T m := by
          dsimp only [b, T]
          exact tsum_mul_left
        rw [h1]
        dsimp only [c]
        have hTm : T m ≠ 0 := (hT_pos m).ne'
        field_simp
      refine ⟨(2 : ℝ) ^ (-(m : ℤ)), by positivity, fun n hn => ?_⟩
      have hsub : {f : C(I, ℝ) | ¬ ∀ s t : I, |(s : ℝ) - t| ≤ (2 : ℝ) ^ (-(m : ℤ)) →
          |f s - f t| ≤ η} ⊆
          ⋃ k : ℕ, {f : C(I, ℝ) | ∃ j ∈ Finset.range (2 ^ (m + k)),
            b (m + k) < |f (dyadicPt (m + k) (j + 1)) - f (dyadicPt (m + k) j)|} := by
        intro f hf
        by_contra hnot
        apply hf
        intro s t hst
        have hgood : ∀ r ≥ m, ∀ j < 2 ^ r,
            |f (dyadicPt r (j + 1)) - f (dyadicPt r j)| ≤ b r := by
          intro r hr j hj
          by_contra hgt
          push Not at hgt
          apply hnot
          refine Set.mem_iUnion.mpr ⟨r - m, ?_⟩
          have hrk : m + (r - m) = r := by omega
          rw [hrk]
          exact ⟨j, Finset.mem_range.mpr hj, hgt⟩
        have hchain := dyadic_chain_bound f m b hb_nn hb_sum hgood s t (by rwa [abs_sub_comm])
        rw [h3b] at hchain
        rwa [abs_sub_comm]
      have hstep_meas : ∀ r : ℕ,
          mu n {f : C(I, ℝ) | ∃ j ∈ Finset.range (2 ^ r),
            b r < |f (dyadicPt r (j + 1)) - f (dyadicPt r j)|} ≤
            ENNReal.ofReal (c ^ (-gam) * a r) := by
        intro r
        by_cases har : a r = 0
        · have hbr : b r = 0 := by simp [b, har]
          have hwr : w r = 0 := ha_zero_imp r har
          rw [hbr, hbad_zero n hn r hwr]
          exact zero_le
        · have har_pos : 0 < a r := lt_of_le_of_ne (ha_nn r) (Ne.symm har)
          have hbr_pos : 0 < b r := mul_pos hc_pos har_pos
          have hbr_gam_pos : 0 < (b r) ^ gam := Real.rpow_pos_of_pos hbr_pos gam
          have heq_set : {f : C(I, ℝ) | ∃ j ∈ Finset.range (2 ^ r),
              b r < |f (dyadicPt r (j + 1)) - f (dyadicPt r j)|} =
              ⋃ j ∈ Finset.range (2 ^ r),
                {f : C(I, ℝ) | b r < |f (dyadicPt r (j + 1)) - f (dyadicPt r j)|} := by
            ext f
            simp
          rw [heq_set]
          have hmarkov : ∀ j ∈ Finset.range (2 ^ r),
              mu n {f : C(I, ℝ) | b r < |f (dyadicPt r (j + 1)) - f (dyadicPt r j)|} ≤
                ENNReal.ofReal (w r / (b r) ^ gam) := by
            intro j hj
            rw [Finset.mem_range] at hj
            let g : C(I, ℝ) → ENNReal :=
              fun f => ENNReal.ofReal (|f (dyadicPt r (j + 1)) - f (dyadicPt r j)| ^ gam)
            let thr : ENNReal := ENNReal.ofReal ((b r) ^ gam)
            have hthr_pos : thr ≠ 0 := (ENNReal.ofReal_pos.mpr hbr_gam_pos).ne'
            have hthr_top : thr ≠ ⊤ := ENNReal.ofReal_ne_top
            have hsub_j : {f : C(I, ℝ) | b r < |f (dyadicPt r (j + 1)) - f (dyadicPt r j)|} ⊆
                {f : C(I, ℝ) | thr ≤ g f} := by
              intro f hf
              exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hbr_pos.le hf.le hgam.le)
            have hmk := mul_meas_ge_le_lintegral (μ := mu n)
              (measurable_inc_rpow gam hgam (dyadicPt r j) (dyadicPt r (j + 1))) thr
            have hbound_j : ∫⁻ f, g f ∂(mu n) ≤ ENNReal.ofReal (w r) :=
              hbound n hn r (dyadicPt r j) (dyadicPt r (j + 1)) (dyadicPt_step_dist r j hj)
            have hmul_le : thr * mu n {f : C(I, ℝ) | thr ≤ g f} ≤ ENNReal.ofReal (w r) :=
              hmk.trans hbound_j
            have hdiv : mu n {f : C(I, ℝ) | thr ≤ g f} ≤ ENNReal.ofReal (w r) / thr := by
              rw [ENNReal.le_div_iff_mul_le (Or.inl hthr_pos) (Or.inl hthr_top), mul_comm]
              exact hmul_le
            calc mu n {f : C(I, ℝ) | b r < |f (dyadicPt r (j + 1)) - f (dyadicPt r j)|}
                ≤ mu n {f : C(I, ℝ) | thr ≤ g f} := measure_mono hsub_j
              _ ≤ ENNReal.ofReal (w r) / ENNReal.ofReal ((b r) ^ gam) := hdiv
              _ = ENNReal.ofReal (w r / (b r) ^ gam) :=
                  (ENNReal.ofReal_div_of_pos hbr_gam_pos).symm
          have hsum_j : mu n (⋃ j ∈ Finset.range (2 ^ r),
              {f : C(I, ℝ) | b r < |f (dyadicPt r (j + 1)) - f (dyadicPt r j)|}) ≤
              ENNReal.ofReal ((2 : ℝ) ^ r * (w r / (b r) ^ gam)) := by
            calc mu n (⋃ j ∈ Finset.range (2 ^ r),
                  {f : C(I, ℝ) | b r < |f (dyadicPt r (j + 1)) - f (dyadicPt r j)|})
                ≤ ∑ j ∈ Finset.range (2 ^ r),
                    mu n {f : C(I, ℝ) | b r < |f (dyadicPt r (j + 1)) - f (dyadicPt r j)|} :=
                  measure_biUnion_finset_le _ _
              _ ≤ ∑ _j ∈ Finset.range (2 ^ r), ENNReal.ofReal (w r / (b r) ^ gam) :=
                  Finset.sum_le_sum hmarkov
              _ = ((2 ^ r : ℕ) : ENNReal) * ENNReal.ofReal (w r / (b r) ^ gam) := by
                  simp
              _ = ENNReal.ofReal ((2 : ℝ) ^ r) * ENNReal.ofReal (w r / (b r) ^ gam) := by
                  congr 1
                  rw [← ENNReal.ofReal_natCast]
                  simp
              _ = ENNReal.ofReal ((2 : ℝ) ^ r * (w r / (b r) ^ gam)) :=
                  (ENNReal.ofReal_mul (by positivity)).symm
          have halg : (2 : ℝ) ^ r * (w r / (b r) ^ gam) = c ^ (-gam) * a r := by
            have ha_pow : (a r) ^ (gam + 1) = (2 : ℝ) ^ r * w r := by
              dsimp only [a]
              rw [← Real.rpow_mul (mul_nonneg (by positivity) (hw r))]
              have hne : gam + 1 ≠ 0 := by linarith
              rw [one_div_mul_cancel hne, Real.rpow_one]
            have hb_pow : (b r) ^ gam = c ^ gam * (a r) ^ gam :=
              Real.mul_rpow hc_pos.le (ha_nn r)
            have ha_gam_ne : (a r) ^ gam ≠ 0 := (Real.rpow_pos_of_pos har_pos gam).ne'
            have hc_gam_ne : c ^ gam ≠ 0 := (Real.rpow_pos_of_pos hc_pos gam).ne'
            rw [mul_div_assoc', ← ha_pow, hb_pow, Real.rpow_add har_pos, Real.rpow_one,
              Real.rpow_neg hc_pos.le]
            field_simp
          rwa [halg] at hsum_j
      have hsum_ca : Summable (fun k : ℕ => c ^ (-gam) * a (m + k)) := by
        have h1 : Summable (fun k : ℕ => a (m + k)) := by
          have h2 : Summable (fun k : ℕ => a (k + m)) := (summable_nat_add_iff m).mpr hsum
          exact h2.congr (fun k => by rw [Nat.add_comm])
        exact h1.mul_left (c ^ (-gam))
      have hca_eq : (∑' k : ℕ, c ^ (-gam) * a (m + k)) = (3 / η) ^ gam * (T m) ^ (gam + 1) := by
        rw [tsum_mul_left]
        change c ^ (-gam) * T m = (3 / η) ^ gam * (T m) ^ (gam + 1)
        dsimp only [c]
        rw [Real.rpow_neg (div_nonneg hη_pos.le (mul_nonneg (by norm_num) (hT_nn m))),
          ← Real.inv_rpow (div_nonneg hη_pos.le (mul_nonneg (by norm_num) (hT_nn m))),
          inv_div, show 3 * T m / η = (3 / η) * T m by ring,
          Real.mul_rpow (div_nonneg (by norm_num) hη_pos.le) (hT_nn m),
          mul_assoc, Real.rpow_add (hT_pos m), Real.rpow_one]
      calc mu n {f : C(I, ℝ) | ¬ ∀ s t : I, |(s : ℝ) - t| ≤ (2 : ℝ) ^ (-(m : ℤ)) →
              |f s - f t| ≤ η}
          ≤ mu n (⋃ k : ℕ, {f : C(I, ℝ) | ∃ j ∈ Finset.range (2 ^ (m + k)),
              b (m + k) < |f (dyadicPt (m + k) (j + 1)) - f (dyadicPt (m + k) j)|}) :=
            measure_mono hsub
        _ ≤ ∑' k : ℕ, mu n {f : C(I, ℝ) | ∃ j ∈ Finset.range (2 ^ (m + k)),
              b (m + k) < |f (dyadicPt (m + k) (j + 1)) - f (dyadicPt (m + k) j)|} :=
            measure_iUnion_le _
        _ ≤ ∑' k : ℕ, ENNReal.ofReal (c ^ (-gam) * a (m + k)) :=
            ENNReal.tsum_le_tsum (fun k => hstep_meas (m + k))
        _ = ENNReal.ofReal (∑' k : ℕ, c ^ (-gam) * a (m + k)) :=
            (ENNReal.ofReal_tsum_of_nonneg
              (fun k => mul_nonneg (Real.rpow_nonneg hc_pos.le _) (ha_nn (m + k))) hsum_ca).symm
        _ = ENNReal.ofReal ((3 / η) ^ gam * (T m) ^ (gam + 1)) := by rw [hca_eq]
        _ ≤ ENNReal.ofReal εq := ENNReal.ofReal_le_ofReal hm_ineq.le
  choose δ hδ_pos hδ_bound using hmod_exists
  refine ⟨equiCompactSet M δ, isCompact_equiCompactSet M δ hδ_pos, ?_⟩
  rintro ν ⟨n, hn, rfl⟩
  have hcompl : (equiCompactSet M δ)ᶜ ⊆
      {f : C(I, ℝ) | ¬ |f 0| ≤ M} ∪
      ⋃ q : ℕ, {f : C(I, ℝ) | ¬ ∀ s t : I, |(s : ℝ) - t| ≤ δ q →
        |f s - f t| ≤ 1 / ((q : ℝ) + 1)} := by
    intro f hf
    rw [Set.mem_compl_iff, equiCompactSet, Set.mem_ofPred_eq, not_and_or, not_forall] at hf
    rcases hf with h0 | ⟨q, hq⟩
    · exact Or.inl h0
    · exact Or.inr (Set.mem_iUnion.mpr ⟨q, hq⟩)
  have hsum_eps : Summable (fun q : ℕ => εr / (2 : ℝ) ^ (q + 2)) := by
    have hgeom : Summable (fun q : ℕ => (1 / 2 : ℝ) ^ q) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have heq : (fun q : ℕ => εr / (2 : ℝ) ^ (q + 2)) =
        fun q : ℕ => (εr / 4) * (1 / 2 : ℝ) ^ q := by
      ext q
      rw [pow_add, one_div, inv_pow]
      ring
    rw [heq]
    exact hgeom.mul_left (εr / 4)
  have htsum_eps : (∑' q : ℕ, εr / (2 : ℝ) ^ (q + 2)) = εr / 2 := by
    have heq : (fun q : ℕ => εr / (2 : ℝ) ^ (q + 2)) =
        fun q : ℕ => (εr / 4) * (1 / 2 : ℝ) ^ q := by
      ext q
      rw [pow_add, one_div, inv_pow]
      ring
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  calc mu n (equiCompactSet M δ)ᶜ
      ≤ mu n ({f : C(I, ℝ) | ¬ |f 0| ≤ M} ∪
          ⋃ q : ℕ, {f : C(I, ℝ) | ¬ ∀ s t : I, |(s : ℝ) - t| ≤ δ q →
            |f s - f t| ≤ 1 / ((q : ℝ) + 1)}) := measure_mono hcompl
    _ ≤ mu n {f : C(I, ℝ) | ¬ |f 0| ≤ M} +
        mu n (⋃ q : ℕ, {f : C(I, ℝ) | ¬ ∀ s t : I, |(s : ℝ) - t| ≤ δ q →
          |f s - f t| ≤ 1 / ((q : ℝ) + 1)}) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (εr / 2) +
        ∑' q : ℕ, mu n {f : C(I, ℝ) | ¬ ∀ s t : I, |(s : ℝ) - t| ≤ δ q →
          |f s - f t| ≤ 1 / ((q : ℝ) + 1)} :=
        add_le_add (hM_bound n) (measure_iUnion_le _)
    _ ≤ ENNReal.ofReal (εr / 2) + ∑' q : ℕ, ENNReal.ofReal (εr / (2 : ℝ) ^ (q + 2)) :=
        add_le_add le_rfl (ENNReal.tsum_le_tsum (fun q => hδ_bound q n hn))
    _ = ENNReal.ofReal (εr / 2) + ENNReal.ofReal (∑' q : ℕ, εr / (2 : ℝ) ^ (q + 2)) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun q => by positivity) hsum_eps]
    _ = ENNReal.ofReal (εr / 2) + ENNReal.ofReal (εr / 2) := by rw [htsum_eps]
    _ = ENNReal.ofReal εr := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
        ring_nf
    _ ≤ ε := hεr_le

/-! ### Section 4: Positive corollaries — Conjuncts 1, 5, 6, 7 -/

private lemma conjunct1_kolmogorov :
    ∀ mu : ℕ → @Measure C(I, ℝ) (borel C(I, ℝ)), (∀ n, IsProbabilityMeasure (mu n)) →
      ∀ gam alp K : ℝ, 0 < gam → 1 < alp → 0 < K → TightAtZero mu →
        (∃ n0 : ℕ, ∀ n ≥ n0, ∀ t1 t2 : I, MomentBound mu gam alp K n t1 t2) → Tight mu := by
  intro mu hprob gam alp K hgam halp hK htight0 ⟨n0, hmb⟩
  let w : ℕ → ℝ := fun k => K * ((2 : ℝ) ^ (-(k : ℤ))) ^ alp
  have hw : ∀ k, 0 ≤ w k := fun k => mul_nonneg hK.le (Real.rpow_nonneg (by positivity) _)
  have hsum : Summable (fun k : ℕ => ((2 : ℝ) ^ k * w k) ^ (1 / (gam + 1))) := by
    let r : ℝ := (2 : ℝ) ^ ((1 - alp) / (gam + 1))
    have hr_nn : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
    have hr_lt : r < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
        (div_neg_of_neg_of_pos (by linarith) (by linarith))
    have hgeom : Summable (fun k : ℕ => K ^ (1 / (gam + 1)) * r ^ k) :=
      (summable_geometric_of_lt_one hr_nn hr_lt).mul_left _
    refine hgeom.congr fun k => ?_
    dsimp only [w, r]
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have h1 : (2 : ℝ) ^ k * (K * ((2 : ℝ) ^ (-(k : ℤ))) ^ alp) =
        K * (2 : ℝ) ^ ((1 - alp) * (k : ℝ)) := by
      have hz : (2 : ℝ) ^ (-(k : ℤ)) = (2 : ℝ) ^ (-(k : ℝ)) := by
        rw [← Real.rpow_intCast]
        simp
      rw [hz, ← Real.rpow_mul h2pos.le, ← Real.rpow_natCast (2 : ℝ) k]
      rw [mul_left_comm, ← Real.rpow_add h2pos]
      congr 2
      ring
    rw [h1, Real.mul_rpow hK.le (Real.rpow_nonneg h2pos.le _),
      ← Real.rpow_mul h2pos.le, ← Real.rpow_natCast, ← Real.rpow_mul h2pos.le]
    congr 2
    ring
  refine conjunct4_dyadic mu hprob gam w hgam hw hsum htight0 ⟨n0, fun n hn k t1 t2 hdist => ?_⟩
  refine (hmb n hn t1 t2).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hdist (by linarith)) hK.le

private lemma conjunct5_hypercontractive :
    ∀ mu : ℕ → @Measure C(I, ℝ) (borel C(I, ℝ)), (∀ n, IsProbabilityMeasure (mu n)) →
      ∀ gam K p C : ℝ, 0 < gam → 0 < K → 1 < p → 0 < C → TightAtZero mu →
        (∃ n0 : ℕ, ∀ n ≥ n0, ∀ t1 t2 : I,
          MomentBound mu gam 1 K n t1 t2 ∧
          ∫⁻ f, ENNReal.ofReal (|f t2 - f t1| ^ (p * gam)) ∂(mu n) ≤
            ENNReal.ofReal C * (∫⁻ f, ENNReal.ofReal (|f t2 - f t1| ^ gam) ∂(mu n)) ^ p) →
        Tight mu := by
  intro mu hprob gam K p C hgam hK hp hC htight0 ⟨n0, hhyp⟩
  refine conjunct1_kolmogorov mu hprob (p * gam) p (C * K ^ p)
    (mul_pos (by linarith) hgam) hp (mul_pos hC (Real.rpow_pos_of_pos hK p)) htight0 ?_
  refine ⟨n0, fun n hn t1 t2 => ?_⟩
  obtain ⟨h1, h2⟩ := hhyp n hn t1 t2
  have hp_nn : 0 ≤ p := by linarith
  have h1' : ∫⁻ f, ENNReal.ofReal (|f t2 - f t1| ^ gam) ∂(mu n) ≤
      ENNReal.ofReal (K * |(t2 : ℝ) - t1|) := by
    simpa [MomentBound, Real.rpow_one] using h1
  calc ∫⁻ f, ENNReal.ofReal (|f t2 - f t1| ^ (p * gam)) ∂(mu n)
      ≤ ENNReal.ofReal C * (∫⁻ f, ENNReal.ofReal (|f t2 - f t1| ^ gam) ∂(mu n)) ^ p := h2
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (K * |(t2 : ℝ) - t1|)) ^ p :=
        mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h1' hp_nn)
    _ = ENNReal.ofReal C * ENNReal.ofReal ((K * |(t2 : ℝ) - t1|) ^ p) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hK.le (abs_nonneg _)) hp_nn]
    _ = ENNReal.ofReal (C * (K * |(t2 : ℝ) - t1|) ^ p) :=
        (ENNReal.ofReal_mul hC.le).symm
    _ = ENNReal.ofReal (C * K ^ p * |(t2 : ℝ) - t1| ^ p) := by
        rw [Real.mul_rpow hK.le (abs_nonneg _), mul_assoc]

private lemma gaussianReal_fourth_moment (v : NNReal) :
    ∫ x : ℝ, x ^ 4 ∂(ProbabilityTheory.gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
  have hmgf : ∫ x : ℝ, x ^ 4 ∂(ProbabilityTheory.gaussianReal 0 v) =
      iteratedDeriv 4 (ProbabilityTheory.mgf (fun x : ℝ => x)
        (ProbabilityTheory.gaussianReal 0 v)) 0 := by
    rw [ProbabilityTheory.iteratedDeriv_mgf_zero (by simp)]
    rfl
  rw [hmgf, ProbabilityTheory.mgf_fun_id_gaussianReal]
  let c : ℝ := (v : ℝ)
  have hf0 : (fun t : ℝ => Real.exp (0 * t + c * t ^ 2 / 2)) =
      fun t : ℝ => Real.exp (c * t ^ 2 / 2) := by
    ext t
    simp
  rw [hf0]
  have hexp : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Real.exp (c * s ^ 2 / 2))
      (c * t * Real.exp (c * t ^ 2 / 2)) t := by
    intro t
    have h := HasDerivAt.exp ((((hasDerivAt_pow 2 t).const_mul c).div_const 2))
    convert h using 1
    ring
  have hd1 : deriv (fun t : ℝ => Real.exp (c * t ^ 2 / 2)) =
      fun t : ℝ => c * t * Real.exp (c * t ^ 2 / 2) := by
    ext t
    exact (hexp t).deriv
  have hd2 : deriv (fun t : ℝ => c * t * Real.exp (c * t ^ 2 / 2)) =
      fun t : ℝ => (c + c ^ 2 * t ^ 2) * Real.exp (c * t ^ 2 / 2) := by
    ext t
    have hmul := ((hasDerivAt_id' t).const_mul c).fun_mul (hexp t)
    rw [hmul.deriv]
    ring
  have hd3 : deriv (fun t : ℝ => (c + c ^ 2 * t ^ 2) * Real.exp (c * t ^ 2 / 2)) =
      fun t : ℝ => (3 * c ^ 2 * t + c ^ 3 * t ^ 3) * Real.exp (c * t ^ 2 / 2) := by
    ext t
    have hpoly : HasDerivAt (fun s : ℝ => c + c ^ 2 * s ^ 2) (2 * c ^ 2 * t) t := by
      refine ((hasDerivAt_const t c).fun_add ((hasDerivAt_pow 2 t).const_mul (c ^ 2))).congr_deriv ?_
      simp
      ring
    have hmul := hpoly.fun_mul (hexp t)
    rw [hmul.deriv]
    ring
  have hd4 : deriv (fun t : ℝ => (3 * c ^ 2 * t + c ^ 3 * t ^ 3) * Real.exp (c * t ^ 2 / 2)) =
      fun t : ℝ => (3 * c ^ 2 + 6 * c ^ 3 * t ^ 2 + c ^ 4 * t ^ 4) * Real.exp (c * t ^ 2 / 2) := by
    ext t
    have hpoly : HasDerivAt (fun s : ℝ => 3 * c ^ 2 * s + c ^ 3 * s ^ 3)
        (3 * c ^ 2 + 3 * c ^ 3 * t ^ 2) t := by
      refine (((hasDerivAt_id' t).const_mul (3 * c ^ 2)).fun_add
        ((hasDerivAt_pow 3 t).const_mul (c ^ 3))).congr_deriv ?_
      simp
      ring
    have hmul := hpoly.fun_mul (hexp t)
    rw [hmul.deriv]
    ring
  have hiter4 : ∀ g : ℝ → ℝ, iteratedDeriv 4 g 0 = deriv (deriv (deriv (deriv g))) 0 := fun g => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  rw [hiter4, hd1, hd2, hd3, hd4]
  simp [c]

private lemma conjunct6_gaussian :
    ∀ mu : ℕ → @Measure C(I, ℝ) (borel C(I, ℝ)), (∀ n, IsProbabilityMeasure (mu n)) →
      ∀ K : ℝ, 0 < K → TightAtZero mu →
        (∃ n0 : ℕ, ∀ n ≥ n0, ∀ t1 t2 : I,
          ∃ v : NNReal, (v : ℝ) ≤ K * |(t2 : ℝ) - t1| ∧
            @Measure.map C(I, ℝ) ℝ (borel C(I, ℝ)) _ (fun f => f t2 - f t1) (mu n) =
              ProbabilityTheory.gaussianReal 0 v) →
        Tight mu := by
  intro mu hprob K hK htight0 ⟨n0, hgauss⟩
  let : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
  have : BorelSpace C(I, ℝ) := ⟨rfl⟩
  refine conjunct1_kolmogorov mu hprob 4 2 (3 * K ^ 2)
    (by norm_num) (by norm_num) (by positivity) htight0 ?_
  refine ⟨n0, fun n hn t1 t2 => ?_⟩
  obtain ⟨v, hv_le, hmap⟩ := hgauss n hn t1 t2
  have hmeas_inc : Measurable (fun f : C(I, ℝ) => f t2 - f t1) :=
    ((continuous_eval_const t2).sub (continuous_eval_const t1)).measurable
  have hmeas_pow : Measurable (fun x : ℝ => ENNReal.ofReal (|x| ^ (4 : ℝ))) :=
    (ENNReal.continuous_ofReal.comp
      (continuous_abs.rpow_const (fun _ => Or.inr (by norm_num)))).measurable
  have h4eq : ∀ x : ℝ, |x| ^ (4 : ℝ) = x ^ 4 := by
    intro x
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have : |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
    rw [this, sq_abs]
    ring
  have hlhs : ∫⁻ f, ENNReal.ofReal (|f t2 - f t1| ^ (4 : ℝ)) ∂(mu n) =
      ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 4) ∂(ProbabilityTheory.gaussianReal 0 v) := by
    have hstep := lintegral_map hmeas_pow hmeas_inc (μ := mu n)
    rw [hmap] at hstep
    rw [← hstep]
    congr 1
    ext x
    rw [h4eq]
  have hint4 : Integrable (fun x : ℝ => x ^ 4) (ProbabilityTheory.gaussianReal 0 v) := by
    have hmem := ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := v) 4
    have hnorm := hmem.integrable_norm_pow (by norm_num)
    refine hnorm.congr (Eventually.of_forall fun x => ?_)
    simp only [id_eq, Real.norm_eq_abs]
    have : |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
    rw [this, sq_abs]
    ring
  have hnonneg4 : 0 ≤ᵐ[ProbabilityTheory.gaussianReal 0 v] (fun x : ℝ => x ^ 4) :=
    Eventually.of_forall (fun x => by positivity)
  have hlint_eq : ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 4) ∂(ProbabilityTheory.gaussianReal 0 v) =
      ENNReal.ofReal (3 * (v : ℝ) ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint4 hnonneg4, gaussianReal_fourth_moment]
  change ∫⁻ f, ENNReal.ofReal (|f t2 - f t1| ^ (4 : ℝ)) ∂(mu n) ≤
    ENNReal.ofReal (3 * K ^ 2 * |(t2 : ℝ) - t1| ^ (2 : ℝ))
  rw [hlhs, hlint_eq]
  apply ENNReal.ofReal_le_ofReal
  have hsq : (v : ℝ) ^ 2 ≤ (K * |(t2 : ℝ) - t1|) ^ 2 :=
    pow_le_pow_left₀ v.2 hv_le 2
  calc 3 * (v : ℝ) ^ 2 ≤ 3 * (K * |(t2 : ℝ) - t1|) ^ 2 := by linarith
    _ = 3 * K ^ 2 * |(t2 : ℝ) - t1| ^ (2 : ℕ) := by ring
    _ = 3 * K ^ 2 * |(t2 : ℝ) - t1| ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma conjunct7_logarithmic :
    ∀ mu : ℕ → @Measure C(I, ℝ) (borel C(I, ℝ)), (∀ n, IsProbabilityMeasure (mu n)) →
      ∀ gam K β : ℝ, 0 < gam → 0 < K → gam + 1 < β → TightAtZero mu →
        (∃ n0 : ℕ, ∀ n ≥ n0, ∀ t1 t2 : I,
          ∫⁻ f, ENNReal.ofReal (|f t2 - f t1| ^ gam) ∂(mu n) ≤
            ENNReal.ofReal (K * |(t2 : ℝ) - t1| / (1 + abs (Real.log |(t2 : ℝ) - t1|)) ^ β)) →
        Tight mu := by
  intro mu hprob gam K β hgam hK hβ htight0 ⟨n0, hlogb⟩
  have hβ_pos : 0 < β := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let w : ℕ → ℝ := fun k => K * (2 : ℝ) ^ (-(k : ℤ)) / (1 + (k : ℝ) * Real.log 2) ^ β
  have hw_nn : ∀ k, 0 ≤ w k := fun k => by
    dsimp only [w]
    positivity
  have hsum : Summable (fun k : ℕ => ((2 : ℝ) ^ k * w k) ^ (1 / (gam + 1))) := by
    let p : ℝ := β / (gam + 1)
    have hp : 1 < p := by
      dsimp only [p]
      rw [one_lt_div (by linarith)]
      exact hβ
    have hp_sum : Summable (fun k : ℕ => ((k : ℝ) ^ p)⁻¹) :=
      Real.summable_nat_rpow_inv.mpr hp
    let C : ℝ := K ^ (1 / (gam + 1)) / (Real.log 2) ^ p
    have hdom : Summable (fun k : ℕ => C * (((k + 1 : ℕ) : ℝ) ^ p)⁻¹) := by
      have h1 : Summable (fun k : ℕ => C * ((k : ℝ) ^ p)⁻¹) := hp_sum.mul_left C
      exact (summable_nat_add_iff 1).mpr h1
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (mul_nonneg (by positivity) (hw_nn _)) _)
      (fun k => ?_) hdom
    have hsimp : (2 : ℝ) ^ (k + 1) * w (k + 1) =
        K / (1 + ((k + 1 : ℕ) : ℝ) * Real.log 2) ^ β := by
      dsimp only [w]
      have hpow : (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = 1 := by
        rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
      calc (2 : ℝ) ^ (k + 1) * (K * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) /
            (1 + ((k + 1 : ℕ) : ℝ) * Real.log 2) ^ β)
          = K * ((2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) /
            (1 + ((k + 1 : ℕ) : ℝ) * Real.log 2) ^ β := by ring
        _ = K / (1 + ((k + 1 : ℕ) : ℝ) * Real.log 2) ^ β := by rw [hpow, mul_one]
    rw [hsimp, Real.div_rpow hK.le (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity)]
    have hexp : β * (1 / (gam + 1)) = p := by
      dsimp only [p]
      ring
    rw [hexp]
    have hpos1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * Real.log 2 := by positivity
    have hle1 : ((k + 1 : ℕ) : ℝ) * Real.log 2 ≤ 1 + ((k + 1 : ℕ) : ℝ) * Real.log 2 := by linarith
    have hpow_le : (((k + 1 : ℕ) : ℝ) * Real.log 2) ^ p ≤
        (1 + ((k + 1 : ℕ) : ℝ) * Real.log 2) ^ p :=
      Real.rpow_le_rpow hpos1.le hle1 (by linarith)
    calc K ^ (1 / (gam + 1)) / (1 + ((k + 1 : ℕ) : ℝ) * Real.log 2) ^ p
        ≤ K ^ (1 / (gam + 1)) / (((k + 1 : ℕ) : ℝ) * Real.log 2) ^ p :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hK.le _) (Real.rpow_pos_of_pos hpos1 p) hpow_le
      _ = K ^ (1 / (gam + 1)) / (((k + 1 : ℕ) : ℝ) ^ p * (Real.log 2) ^ p) := by
          rw [Real.mul_rpow (Nat.cast_nonneg _) hlog2_pos.le]
      _ = C * (((k + 1 : ℕ) : ℝ) ^ p)⁻¹ := by
          dsimp only [C]
          rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
          ring
  refine conjunct4_dyadic mu hprob gam w hgam hw_nn hsum htight0 ⟨n0, fun n hn k t1 t2 hdist => ?_⟩
  refine (hlogb n hn t1 t2).trans (ENNReal.ofReal_le_ofReal ?_)
  let x : ℝ := |(t2 : ℝ) - t1|
  let y : ℝ := (2 : ℝ) ^ (-(k : ℤ))
  have hy_pos : 0 < y := by positivity
  have hy_le1 : y ≤ 1 := by
    dsimp only [y]
    rw [zpow_neg, zpow_natCast, inv_le_one₀ (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have hy_log : abs (Real.log y) = (k : ℝ) * Real.log 2 := by
    dsimp only [y]
    rw [Real.log_zpow, Int.cast_neg, Int.cast_natCast, neg_mul, abs_neg,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hlog2_pos.le)]
  by_cases hx0 : x = 0
  · change K * x / (1 + abs (Real.log x)) ^ β ≤ w k
    rw [hx0, mul_zero, zero_div]
    exact hw_nn k
  · have hx_pos : 0 < x := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hx0)
    have hlogx_le : Real.log x ≤ Real.log y := Real.log_le_log hx_pos hdist
    have hlogy_le : Real.log y ≤ 0 := Real.log_nonpos hy_pos.le hy_le1
    have habs_le : abs (Real.log y) ≤ abs (Real.log x) := by
      rw [abs_of_nonpos hlogy_le, abs_of_nonpos (le_trans hlogx_le hlogy_le)]
      linarith
    have hden_pos : 0 < (1 + (k : ℝ) * Real.log 2) ^ β := by positivity
    have hden_le : (1 + (k : ℝ) * Real.log 2) ^ β ≤ (1 + abs (Real.log x)) ^ β := by
      rw [← hy_log]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hβ_pos.le
    change K * x / (1 + abs (Real.log x)) ^ β ≤ K * y / (1 + (k : ℝ) * Real.log 2) ^ β
    calc K * x / (1 + abs (Real.log x)) ^ β
        ≤ K * y / (1 + abs (Real.log x)) ^ β :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdist hK.le) (by positivity)
      _ ≤ K * y / (1 + (k : ℝ) * Real.log 2) ^ β :=
          div_le_div_of_nonneg_left (mul_nonneg hK.le hy_pos.le) hden_pos hden_le

/-! ### Section 5: Tent functions and sharp counterexamples — Conjuncts 2 and 3 -/

private noncomputable def tentReal (a b h x : ℝ) : ℝ :=
  max 0 (h * (1 - |x - (a + b) / 2| / ((b - a) / 2)))

private noncomputable def tentMap (a b h : ℝ) : C(I, ℝ) :=
  ⟨fun t : I => tentReal a b h (t : ℝ), by
    unfold tentReal
    fun_prop⟩

private lemma tentReal_mid {a b h : ℝ} (hh : 0 ≤ h) :
    tentReal a b h ((a + b) / 2) = h := by
  simp [tentReal, hh]

private lemma tentReal_eq_zero_of_le_left {a b h x : ℝ} (hab : a < b) (hh : 0 ≤ h) (hx : x ≤ a) :
    tentReal a b h x = 0 := by
  unfold tentReal
  apply max_eq_left
  have hr : 0 < (b - a) / 2 := by linarith
  have hge : (b - a) / 2 ≤ |x - (a + b) / 2| := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hdiv : 1 ≤ |x - (a + b) / 2| / ((b - a) / 2) := (one_le_div hr).mpr hge
  exact mul_nonpos_of_nonneg_of_nonpos hh (by linarith)

private lemma tentReal_eq_zero_of_right_le {a b h x : ℝ} (hab : a < b) (hh : 0 ≤ h) (hx : b ≤ x) :
    tentReal a b h x = 0 := by
  unfold tentReal
  apply max_eq_left
  have hr : 0 < (b - a) / 2 := by linarith
  have hge : (b - a) / 2 ≤ |x - (a + b) / 2| := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hdiv : 1 ≤ |x - (a + b) / 2| / ((b - a) / 2) := (one_le_div hr).mpr hge
  exact mul_nonpos_of_nonneg_of_nonpos hh (by linarith)

private lemma tentReal_nonneg (a b h x : ℝ) : 0 ≤ tentReal a b h x :=
  le_max_left _ _

private lemma tentReal_le {a b h : ℝ} (hab : a < b) (hh : 0 ≤ h) (x : ℝ) :
    tentReal a b h x ≤ h := by
  unfold tentReal
  apply max_le hh
  have hr : 0 < (b - a) / 2 := by linarith
  have hdiv_nn : 0 ≤ |x - (a + b) / 2| / ((b - a) / 2) := div_nonneg (abs_nonneg _) hr.le
  nlinarith

private lemma tentReal_diff_le {a b h : ℝ} (hab : a < b) (hh : 0 ≤ h) (x y : ℝ) :
    |tentReal a b h y - tentReal a b h x| ≤ h := by
  rw [abs_le]
  constructor <;> linarith [tentReal_nonneg a b h x, tentReal_nonneg a b h y,
    tentReal_le hab hh x, tentReal_le hab hh y]

private lemma tentReal_lip {a b h : ℝ} (hab : a < b) (hh : 0 ≤ h) (x y : ℝ) :
    |tentReal a b h y - tentReal a b h x| ≤ (2 * h / (b - a)) * |y - x| := by
  unfold tentReal
  have hba : 0 < b - a := sub_pos.mpr hab
  have hcoef_nn : 0 ≤ 2 * h / (b - a) := div_nonneg (mul_nonneg zero_le_two hh) hba.le
  have hmax : ∀ u v : ℝ, |max 0 u - max 0 v| ≤ |u - v| := by
    intro u v
    rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
    · simp [max_eq_right hu, max_eq_right hv]
    · rw [max_eq_right hu, max_eq_left hv, sub_zero, abs_of_nonneg hu, abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hu, max_eq_right hv, zero_sub, abs_neg, abs_of_nonneg hv,
        abs_of_nonpos (by linarith)]
      linarith
    · simp [max_eq_left hu, max_eq_left hv]
  have h1 := hmax (h * (1 - |y - (a + b) / 2| / ((b - a) / 2)))
    (h * (1 - |x - (a + b) / 2| / ((b - a) / 2)))
  have hdiff : h * (1 - |y - (a + b) / 2| / ((b - a) / 2)) -
      h * (1 - |x - (a + b) / 2| / ((b - a) / 2)) =
      (2 * h / (b - a)) * (|x - (a + b) / 2| - |y - (a + b) / 2|) := by
    field_simp
    ring
  rw [hdiff, abs_mul, abs_of_nonneg hcoef_nn] at h1
  have htri : abs (|x - (a + b) / 2| - |y - (a + b) / 2|) ≤ |y - x| := by
    have h2 := abs_abs_sub_abs_le_abs_sub (x - (a + b) / 2) (y - (a + b) / 2)
    have h3 : (x - (a + b) / 2) - (y - (a + b) / 2) = x - y := by ring
    rw [h3, abs_sub_comm x y] at h2
    exact h2
  exact le_trans h1 (mul_le_mul_of_nonneg_left htri hcoef_nn)

private lemma conjunct2_pointwise :
    (∀ gam alp K : ℝ, 0 < gam → 1 < alp → 0 < K →
      ∃ mu : ℕ → @Measure C(I, ℝ) (borel C(I, ℝ)), (∀ n, IsProbabilityMeasure (mu n)) ∧
        TightAtZero mu ∧
        (∀ t1 t2 : I, ∃ n0 : ℕ, ∀ n ≥ n0, MomentBound mu gam alp K n t1 t2) ∧
        ¬ Tight mu) ∧ ¬ QA := by
  have hfirst : ∀ gam alp K : ℝ, 0 < gam → 1 < alp → 0 < K →
      ∃ mu : ℕ → @Measure C(I, ℝ) (borel C(I, ℝ)), (∀ n, IsProbabilityMeasure (mu n)) ∧
        TightAtZero mu ∧
        (∀ t1 t2 : I, ∃ n0 : ℕ, ∀ n ≥ n0, MomentBound mu gam alp K n t1 t2) ∧
        ¬ Tight mu := by
    intro gam alp K hgam _ hK
    let : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
    have : BorelSpace C(I, ℝ) := ⟨rfl⟩
    let fn : ℕ → C(I, ℝ) := fun n =>
      tentMap (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)) 1
    let mu : ℕ → @Measure C(I, ℝ) (borel C(I, ℝ)) := fun n => Measure.dirac (fn n)
    have hab : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) := by
      intro n
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hf0 : ∀ n : ℕ, fn n 0 = 0 := by
      intro n
      exact tentReal_eq_zero_of_le_left (hab n) zero_le_one (by positivity)
    refine ⟨mu, fun n => Measure.dirac.isProbabilityMeasure, ?_, ?_, ?_⟩
    · -- TightAtZero mu
      rw [TightAtZero, isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
      intro ε _
      refine ⟨{0}, isCompact_singleton, ?_⟩
      rintro _ ⟨n, rfl⟩
      have heval : Measurable (fun f : C(I, ℝ) => f 0) :=
        (continuous_eval_const 0).measurable
      have hset : MeasurableSet ((fun f : C(I, ℝ) => f 0) ⁻¹' ({0} : Set ℝ)ᶜ) :=
        heval (isClosed_singleton.measurableSet.compl)
      rw [Measure.map_apply heval (isClosed_singleton.measurableSet.compl)]
      have hnm : fn n ∉ (fun f : C(I, ℝ) => f 0) ⁻¹' ({0} : Set ℝ)ᶜ := by
        simp [hf0 n]
      dsimp only [mu]
      rw [Measure.dirac_apply' _ hset, Set.indicator_of_notMem hnm]
      exact zero_le
    · -- Pointwise MomentBound
      intro t1 t2
      have hvan : ∀ t : I, ∃ m : ℕ, ∀ n ≥ m, fn n t = 0 := by
        intro t
        by_cases ht0 : (t : ℝ) = 0
        · refine ⟨0, fun n _ => ?_⟩
          have htI : t = 0 := Subtype.ext ht0
          rw [htI, hf0 n]
        · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt ht_pos
          refine ⟨m, fun n hn => ?_⟩
          have hle : 1 / ((n : ℝ) + 1) ≤ (t : ℝ) := by
            have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
            exact le_trans h1 hm.le
          exact tentReal_eq_zero_of_right_le (hab n) zero_le_one hle
      obtain ⟨m1, hm1⟩ := hvan t1
      obtain ⟨m2, hm2⟩ := hvan t2
      refine ⟨max m1 m2, fun n hn => ?_⟩
      have h1 : fn n t1 = 0 := hm1 n (le_trans (le_max_left m1 m2) hn)
      have h2 : fn n t2 = 0 := hm2 n (le_trans (le_max_right m1 m2) hn)
      change ∫⁻ f, ENNReal.ofReal (|f t2 - f t1| ^ gam) ∂(Measure.dirac (fn n)) ≤
        ENNReal.ofReal (K * |(t2 : ℝ) - t1| ^ alp)
      rw [lintegral_dirac' _ (measurable_inc_rpow gam hgam t1 t2), h1, h2, sub_self, abs_zero,
        Real.zero_rpow hgam.ne', ENNReal.ofReal_zero]
      exact zero_le
    · -- ¬ Tight mu
      intro htight
      rw [Tight, isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight
      obtain ⟨Kc, hKc_comp, hKc_le⟩ := htight (1 / 2) (by norm_num)
      have hmem : ∀ n : ℕ, fn n ∈ Kc := by
        intro n
        by_contra hnot
        have hle := hKc_le (mu n) ⟨n, rfl⟩
        have hmeas : MeasurableSet Kcᶜ := hKc_comp.isClosed.measurableSet.compl
        rw [Measure.dirac_apply' _ hmeas, Set.indicator_of_mem hnot] at hle
        have hlt : (1 / 2 : ENNReal) < 1 := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
        exact not_lt_of_ge hle hlt
      obtain ⟨δ, hδ_pos, hequi⟩ := isCompact_uniformEquicontinuous Kc hKc_comp (1 / 2) (by norm_num)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ_pos
      let mval : ℝ := (1 / ((n : ℝ) + 2) + 1 / ((n : ℝ) + 1)) / 2
      have hmI : mval ∈ I := by
        constructor
        · positivity
        · have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          dsimp only [mval]
          linarith
      let mpt : I := ⟨mval, hmI⟩
      have hdist : |(mpt : ℝ) - (0 : I)| ≤ δ := by
        have hle1 : mval ≤ 1 / ((n : ℝ) + 1) := by
          have := hab n
          dsimp only [mval]
          linarith
        change |mval - 0| ≤ δ
        rw [sub_zero, abs_of_nonneg hmI.1]
        exact le_trans hle1 hn.le
      have hlt := hequi (fn n) (hmem n) mpt 0 hdist
      have hval_mid : fn n mpt = 1 := tentReal_mid zero_le_one
      rw [hval_mid, hf0 n, sub_zero, abs_one] at hlt
      norm_num at hlt
  refine ⟨hfirst, fun hQA => ?_⟩
  obtain ⟨mu, hprob, htight0, hpt, hnot⟩ :=
    hfirst 1 2 1 (by norm_num) (by norm_num) (by norm_num)
  exact hnot (hQA mu hprob 1 2 1 (by norm_num) (by norm_num) (by norm_num) htight0 hpt)

end Mo39098C2Proof

theorem OMA.solution : type_of% @OMA.S_mo_39098_c2.main := by
  exact ⟨Mo39098C2Proof.conjunct2_pointwise,
    Mo39098C2Proof.conjunct4_dyadic,
    Mo39098C2Proof.conjunct5_hypercontractive,
    Mo39098C2Proof.conjunct6_gaussian,
    Mo39098C2Proof.conjunct7_logarithmic⟩
