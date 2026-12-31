import OMAStatements.S_mo_301738_c2

namespace Mo301738C2Proof

open OMA.S_mo_301738_c2 Filter

/-! ### Basic properties of `PosOrth` and differentiability -/

private lemma isOpen_posOrth (n : ℕ) : IsOpen (PosOrth n) := by
  have h : PosOrth n = Set.pi Set.univ (fun _ : Fin n => Set.Ioi (0 : ℝ)) := by
    ext c
    simp [PosOrth]
  rw [h]
  exact isOpen_set_pi (Set.toFinite Set.univ) (fun _ _ => isOpen_Ioi)

private lemma posOrth_smul {n : ℕ} {c : Fin n → ℝ} (hc : c ∈ PosOrth n)
    {t : ℝ} (ht : 0 < t) : t • c ∈ PosOrth n :=
  fun i => mul_pos ht (hc i)

private lemma posOrth_update {n : ℕ} {c : Fin n → ℝ} (hc : c ∈ PosOrth n)
    (j : Fin n) {s : ℝ} (hs : 0 < s) : Function.update c j s ∈ PosOrth n := by
  intro k
  by_cases h : k = j
  · subst h
    simp [hs]
  · simp [h, hc k]

private lemma update_eq_add_smul_single {n : ℕ} (c : Fin n → ℝ) (j : Fin n) (s : ℝ) :
    Function.update c j s = c + (s - c j) • Pi.single j (1 : ℝ) := by
  ext k
  by_cases h : k = j
  · subst h
    simp
  · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]

private lemma hasDerivAt_update {n : ℕ} (c : Fin n → ℝ) (j : Fin n) (s₀ : ℝ) :
    HasDerivAt (fun s => Function.update c j s) (Pi.single j (1 : ℝ)) s₀ := by
  let e : Fin n → ℝ := Pi.single j (1 : ℝ)
  have hfun : (fun s => Function.update c j s) =
      fun s => c + (s - c j) • e := by
    funext s
    exact update_eq_add_smul_single c j s
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ => (s - c j) • e) ((1 : ℝ) • e) s₀ :=
    ((hasDerivAt_id' s₀).sub_const (c j)).smul_const e
  simpa [e] using h1.const_add c

private lemma hasFDerivAt_of_hyp {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : SatisfiesHypotheses n f) {c : Fin n → ℝ} (hc : c ∈ PosOrth n) :
    HasFDerivAt f (fderiv ℝ f c) c :=
  (hf.1.differentiableAt ((isOpen_posOrth n).mem_nhds hc)).hasFDerivAt

private lemma hasFDerivAt_coord_of_hyp {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : SatisfiesHypotheses n f) {c : Fin n → ℝ} (hc : c ∈ PosOrth n) (i : Fin n) :
    HasFDerivAt (fun x => f x i) ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ f c)) c := by
  simpa [Function.comp_def] using
    (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp c (hasFDerivAt_of_hyp hf hc)

private lemma hasDerivAt_update_coord {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : SatisfiesHypotheses n f) {c : Fin n → ℝ} (hc : c ∈ PosOrth n)
    (i j : Fin n) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t => f (Function.update c j t) i)
      ((fderiv ℝ f (Function.update c j s) (Pi.single j (1 : ℝ))) i) s := by
  have hc' : Function.update c j s ∈ PosOrth n := posOrth_update hc j hs
  have hcomp := (hasFDerivAt_coord_of_hyp hf hc' i).comp_hasDerivAt s (hasDerivAt_update c j s)
  simpa [Function.comp_def] using hcomp

private lemma deriv_update_eq_fderiv_single {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : SatisfiesHypotheses n f) {c : Fin n → ℝ} (hc : c ∈ PosOrth n) (i j : Fin n) :
    deriv (fun t => f (Function.update c j t) i) (c j) =
      (fderiv ℝ f c (Pi.single j (1 : ℝ))) i := by
  have h := hasDerivAt_update_coord hf hc i j (hc j)
  simpa [Function.update_eq_self] using h.deriv

private lemma fderiv_single_pos {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : SatisfiesHypotheses n f) {c : Fin n → ℝ} (hc : c ∈ PosOrth n) (i : Fin n) :
    0 < (fderiv ℝ f c (Pi.single i (1 : ℝ))) i := by
  rw [← deriv_update_eq_fderiv_single hf hc i i]
  exact hf.2.1 c hc i

private lemma fderiv_single_neg {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : SatisfiesHypotheses n f) {c : Fin n → ℝ} (hc : c ∈ PosOrth n)
    {i j : Fin n} (hij : i ≠ j) :
    (fderiv ℝ f c (Pi.single j (1 : ℝ))) i < 0 := by
  rw [← deriv_update_eq_fderiv_single hf hc i j]
  exact hf.2.2.1 c hc i j hij

private lemma strictAntiOn_update_offdiag {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : SatisfiesHypotheses n f) {c : Fin n → ℝ} (hc : c ∈ PosOrth n)
    {i j : Fin n} (hij : i ≠ j) :
    StrictAntiOn (fun s => f (Function.update c j s) i) (Set.Ioi (0 : ℝ)) := by
  have hdiff : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t => f (Function.update c j t) i)
        ((fderiv ℝ f (Function.update c j s) (Pi.single j (1 : ℝ))) i) s :=
    fun s hs => hasDerivAt_update_coord hf hc i j hs
  have hcont : ContinuousOn (fun s => f (Function.update c j s) i) (Set.Ioi (0 : ℝ)) :=
    fun s hs => (hdiff s hs).continuousAt.continuousWithinAt
  apply strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) hcont
  intro s hs
  rw [interior_Ioi] at hs
  rw [(hdiff s hs).deriv]
  exact fderiv_single_neg hf (posOrth_update hc j hs) hij

private def mixVec {n : ℕ} (c d : Fin n → ℝ) (s : Finset (Fin n)) (k : Fin n) : ℝ :=
  if k ∈ s then d k else c k

private lemma mixVec_mem_posOrth {n : ℕ} {c d : Fin n → ℝ}
    (hc : c ∈ PosOrth n) (hd : d ∈ PosOrth n) (s : Finset (Fin n)) :
    mixVec c d s ∈ PosOrth n := by
  intro k
  unfold mixVec
  split_ifs
  · exact hd k
  · exact hc k

private lemma mixVec_insert {n : ℕ} (c d : Fin n → ℝ) {s : Finset (Fin n)} {j : Fin n}
    (hj : j ∉ s) :
    mixVec c d (insert j s) = Function.update (mixVec c d s) j (d j) := by
  ext k
  unfold mixVec
  by_cases hkj : k = j
  · subst hkj
    simp
  · simp [hkj]

private lemma coord_anti_mix {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : SatisfiesHypotheses n f) {c d : Fin n → ℝ}
    (hc : c ∈ PosOrth n) (hd : d ∈ PosOrth n)
    {i : Fin n} (hi : c i = d i) (hle : ∀ j, c j ≤ d j) (s : Finset (Fin n)) :
    f (mixVec c d s) i ≤ f c i ∧ ((∃ j ∈ s, c j < d j) → f (mixVec c d s) i < f c i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hempty : mixVec c d ∅ = c := by
      ext k
      simp [mixVec]
    rw [hempty]
    exact ⟨le_rfl, fun ⟨j, hj, _⟩ => (Finset.notMem_empty j hj).elim⟩
  | @insert j s hj ih =>
    have hmem : mixVec c d s ∈ PosOrth n := mixVec_mem_posOrth hc hd s
    have hm_j : mixVec c d s j = c j := by simp [mixVec, hj]
    by_cases hji : j = i
    · subst hji
      have heq : mixVec c d (insert j s) = mixVec c d s := by
        rw [mixVec_insert c d hj, ← hi, ← hm_j, Function.update_eq_self]
      rw [heq]
      refine ⟨ih.1, ?_⟩
      rintro ⟨k, hk, hlt⟩
      rcases Finset.mem_insert.mp hk with rfl | hks
      · exact absurd hlt (by linarith)
      · exact ih.2 ⟨k, hks, hlt⟩
    · have hij : i ≠ j := Ne.symm hji
      have hupd_c : Function.update (mixVec c d s) j (c j) = mixVec c d s := by
        rw [← hm_j, Function.update_eq_self]
      have hupd_d : Function.update (mixVec c d s) j (d j) = mixVec c d (insert j s) :=
        (mixVec_insert c d hj).symm
      rcases eq_or_lt_of_le (hle j) with heqj | hltj
      · have heq : mixVec c d (insert j s) = mixVec c d s := by
          rw [← hupd_d, ← heqj, hupd_c]
        rw [heq]
        refine ⟨ih.1, ?_⟩
        rintro ⟨k, hk, hlt⟩
        rcases Finset.mem_insert.mp hk with rfl | hks
        · exact absurd hlt (by linarith)
        · exact ih.2 ⟨k, hks, hlt⟩
      · have hstrict := strictAntiOn_update_offdiag hf hmem hij (hc j) (hd j) hltj
        dsimp only at hstrict
        rw [hupd_d, hupd_c] at hstrict
        have hlt_c : f (mixVec c d (insert j s)) i < f c i := lt_of_lt_of_le hstrict ih.1
        exact ⟨hlt_c.le, fun _ => hlt_c⟩

private lemma coord_anti {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : SatisfiesHypotheses n f) {c d : Fin n → ℝ}
    (hc : c ∈ PosOrth n) (hd : d ∈ PosOrth n)
    {i : Fin n} (hi : c i = d i) (hle : ∀ j, c j ≤ d j) :
    f d i ≤ f c i ∧ ((∃ j, c j < d j) → f d i < f c i) := by
  have huniv : mixVec c d Finset.univ = d := by
    ext k
    simp [mixVec]
  have h := coord_anti_mix hf hc hd hi hle Finset.univ
  rw [huniv] at h
  exact ⟨h.1, fun ⟨j, hj⟩ => h.2 ⟨j, Finset.mem_univ j, hj⟩⟩

private lemma sum_smul_single {n : ℕ} (c : Fin n → ℝ) :
    ∑ j : Fin n, c j • Pi.single j (1 : ℝ) = c := by
  ext k
  simp [Pi.single_apply]

private lemma euler_homogeneity {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : SatisfiesHypotheses n f) {c : Fin n → ℝ} (hc : c ∈ PosOrth n) (i : Fin n) :
    ∑ j : Fin n, c j * (fderiv ℝ f c (Pi.single j (1 : ℝ))) i = 0 := by
  have hray : HasDerivAt (fun t : ℝ => t • c) c 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const c
  have hcomp : HasDerivAt (fun t : ℝ => f (t • c) i) ((fderiv ℝ f c c) i) 1 := by
    have hf1 : HasFDerivAt (fun x => f x i)
        ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ f c)) ((1 : ℝ) • c) := by
      simpa using hasFDerivAt_coord_of_hyp hf hc i
    have h1 := hf1.comp_hasDerivAt (1 : ℝ) hray
    simpa [Function.comp_def] using h1
  have hconst : HasDerivAt (fun t : ℝ => f (t • c) i) 0 1 := by
    have hev : (fun t : ℝ => f (t • c) i) =ᶠ[nhds (1 : ℝ)] (fun _ => f c i) := by
      filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
      rw [(hf.2.2).2.2.2 c hc t ht]
    exact (hasDerivAt_const (1 : ℝ) (f c i)).congr_of_eventuallyEq hev
  have hzero : (fderiv ℝ f c c) i = 0 := hcomp.unique hconst
  have hexpand : fderiv ℝ f c c =
      ∑ j : Fin n, c j • fderiv ℝ f c (Pi.single j (1 : ℝ)) := by
    have h1 : fderiv ℝ f c (∑ j : Fin n, c j • Pi.single j (1 : ℝ)) =
        ∑ j : Fin n, c j • fderiv ℝ f c (Pi.single j (1 : ℝ)) := by
      simp [map_sum, map_smul]
    rwa [sum_smul_single] at h1
  rw [hexpand, Finset.sum_apply] at hzero
  simpa [Pi.smul_apply, smul_eq_mul] using hzero

/-! ### Part 1: Uniqueness up to positive scaling (`n ≥ 2`) -/

private theorem part1 (n : ℕ) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (hn : 2 ≤ n) (hf : SatisfiesHypotheses n f)
    (c : Fin n → ℝ) (hc : c ∈ PosOrth n)
    (d : Fin n → ℝ) (hd : d ∈ PosOrth n)
    (hfc : AllEqual (f c)) (hfd : AllEqual (f d)) :
    ∃ t : ℝ, 0 < t ∧ d = t • c := by
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let tMax : ℝ := Finset.univ.sup' huniv (fun k => d k / c k)
  let tMin : ℝ := Finset.univ.inf' huniv (fun k => d k / c k)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' huniv (fun k => d k / c k)
  obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_inf' huniv (fun k => d k / c k)
  have htMax_pos : 0 < tMax := by
    change 0 < Finset.univ.sup' huniv (fun k => d k / c k)
    rw [hi₀]
    exact div_pos (hd i₀) (hc i₀)
  have htMin_pos : 0 < tMin := by
    change 0 < Finset.univ.inf' huniv (fun k => d k / c k)
    rw [hi₁]
    exact div_pos (hd i₁) (hc i₁)
  have hle_max : ∀ j, d j ≤ (tMax • c) j := by
    intro j
    have h1 : d j / c j ≤ tMax := Finset.le_sup' (fun k => d k / c k) (Finset.mem_univ j)
    simpa [Pi.smul_apply, smul_eq_mul] using (div_le_iff₀ (hc j)).mp h1
  have heq_max : d i₀ = (tMax • c) i₀ := by
    have h1 : tMax = d i₀ / c i₀ := hi₀
    simp only [Pi.smul_apply, smul_eq_mul, h1]
    exact (div_mul_cancel₀ (d i₀) (hc i₀).ne').symm
  have hle_min : ∀ j, (tMin • c) j ≤ d j := by
    intro j
    have h1 : tMin ≤ d j / c j := Finset.inf'_le (fun k => d k / c k) (Finset.mem_univ j)
    simpa [Pi.smul_apply, smul_eq_mul] using (le_div_iff₀ (hc j)).mp h1
  have heq_min : (tMin • c) i₁ = d i₁ := by
    have h1 : tMin = d i₁ / c i₁ := hi₁
    simp only [Pi.smul_apply, smul_eq_mul, h1]
    exact div_mul_cancel₀ (d i₁) (hc i₁).ne'
  have hanti_max := coord_anti hf hd (posOrth_smul hc htMax_pos) heq_max hle_max
  have hanti_min := coord_anti hf (posOrth_smul hc htMin_pos) hd heq_min hle_min
  rw [(hf.2.2).2.2.2 c hc tMax htMax_pos] at hanti_max
  rw [(hf.2.2).2.2.2 c hc tMin htMin_pos] at hanti_min
  have hle_back : f d i₀ ≤ f c i₀ := by
    calc f d i₀ = f d i₁ := hfd i₀ i₁
      _ ≤ f c i₁ := hanti_min.1
      _ = f c i₀ := hfc i₁ i₀
  have hno_strict : ¬ ∃ j, d j < (tMax • c) j := by
    intro hstrict
    linarith [hanti_max.2 hstrict]
  refine ⟨tMax, htMax_pos, ?_⟩
  ext j
  have hnotlt : ¬ d j < (tMax • c) j := fun hlt => hno_strict ⟨j, hlt⟩
  exact le_antisymm (hle_max j) (le_of_not_gt hnotlt)

/-! ### Part 2: Existence for `n = 2` -/

private lemma update_ones_zero (s : ℝ) :
    Function.update (![1, 1] : Fin 2 → ℝ) 0 s = ![s, 1] := by
  ext k
  fin_cases k <;> simp

private lemma update_ones_one (u : ℝ) :
    Function.update (![1, 1] : Fin 2 → ℝ) 1 u = ![1, u] := by
  ext k
  fin_cases k <;> simp

private lemma vec2_mem_posOrth {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (![a, b] : Fin 2 → ℝ) ∈ PosOrth 2 := by
  intro k
  fin_cases k <;> simpa using ‹_›

private lemma vec2_inv_smul {u : ℝ} (hu : u ≠ 0) :
    (![u⁻¹, 1] : Fin 2 → ℝ) = u⁻¹ • (![1, u] : Fin 2 → ℝ) := by
  ext k
  fin_cases k
  · simp
  · simp [inv_mul_cancel₀ hu]

private theorem part2 (f : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hf : SatisfiesHypotheses 2 f) :
    ∃ c ∈ PosOrth 2, AllEqual (f c) := by
  let g : ℝ → ℝ := fun s => f ![s, 1] 0 - f ![s, 1] 1
  have hones : (![1, 1] : Fin 2 → ℝ) ∈ PosOrth 2 := vec2_mem_posOrth zero_lt_one zero_lt_one
  have hcont_g : ContinuousOn g (Set.Ioi (0 : ℝ)) := by
    have hmap : Continuous (fun s : ℝ => (![s, 1] : Fin 2 → ℝ)) := by
      have hfn : (fun s : ℝ => (![s, 1] : Fin 2 → ℝ)) =
          fun s => Function.update (![1, 1] : Fin 2 → ℝ) 0 s := by
        funext s
        exact (update_ones_zero s).symm
      rw [hfn]
      exact continuous_iff_continuousAt.mpr fun s => (hasDerivAt_update _ 0 s).continuousAt
    have hmaps : Set.MapsTo (fun s : ℝ => (![s, 1] : Fin 2 → ℝ)) (Set.Ioi (0 : ℝ)) (PosOrth 2) :=
      fun s hs => vec2_mem_posOrth hs zero_lt_one
    have hcomp : ContinuousOn (fun s : ℝ => f ![s, 1]) (Set.Ioi (0 : ℝ)) :=
      hf.1.continuousOn.comp hmap.continuousOn hmaps
    exact ((continuous_apply 0).comp_continuousOn hcomp).sub
      ((continuous_apply 1).comp_continuousOn hcomp)
  obtain ⟨A, hA⟩ := (hf.2.2).2.2.1
  have ht_pos0 : Tendsto (fun s => f ![s, 1] 0) atTop atTop := by
    simpa [update_ones_zero] using (hf.2.2).2.1 ![1, 1] hones 0
  have ht_pos1 : Tendsto (fun s => f ![s, 1] 1) atTop (nhds (A 1)) := by
    simpa [update_ones_zero] using hA ![1, 1] hones 1 0 (by decide)
  have hev_b : ∀ᶠ s : ℝ in atTop, 0 < s ∧ A 1 + 1 ≤ f ![s, 1] 0 ∧ f ![s, 1] 1 < A 1 + 1 := by
    have h1 : ∀ᶠ s : ℝ in atTop, (0 : ℝ) < s := eventually_gt_atTop 0
    have h2 : ∀ᶠ s : ℝ in atTop, A 1 + 1 ≤ f ![s, 1] 0 :=
      ht_pos0.eventually (eventually_ge_atTop (A 1 + 1))
    have h3 : ∀ᶠ s : ℝ in atTop, f ![s, 1] 1 < A 1 + 1 :=
      ht_pos1.eventually (Iio_mem_nhds (by linarith))
    exact h1.and (h2.and h3)
  obtain ⟨b, hb_pos, hb0, hb1⟩ := hev_b.exists
  have hgb : 0 ≤ g b := by
    change 0 ≤ f ![b, 1] 0 - f ![b, 1] 1
    linarith
  have ht_neg1 : Tendsto (fun u => f ![1, u] 1) atTop atTop := by
    simpa [update_ones_one] using (hf.2.2).2.1 ![1, 1] hones 1
  have ht_neg0 : Tendsto (fun u => f ![1, u] 0) atTop (nhds (A 0)) := by
    simpa [update_ones_one] using hA ![1, 1] hones 0 1 (by decide)
  have hev_u : ∀ᶠ u : ℝ in atTop,
      0 < u ∧ b⁻¹ ≤ u ∧ A 0 + 1 ≤ f ![1, u] 1 ∧ f ![1, u] 0 < A 0 + 1 := by
    have h1 : ∀ᶠ u : ℝ in atTop, (0 : ℝ) < u := eventually_gt_atTop 0
    have h2 : ∀ᶠ u : ℝ in atTop, b⁻¹ ≤ u := eventually_ge_atTop b⁻¹
    have h3 : ∀ᶠ u : ℝ in atTop, A 0 + 1 ≤ f ![1, u] 1 :=
      ht_neg1.eventually (eventually_ge_atTop (A 0 + 1))
    have h4 : ∀ᶠ u : ℝ in atTop, f ![1, u] 0 < A 0 + 1 :=
      ht_neg0.eventually (Iio_mem_nhds (by linarith))
    exact h1.and (h2.and (h3.and h4))
  obtain ⟨u, hu_pos, hbu, hu1, hu0⟩ := hev_u.exists
  let a : ℝ := u⁻¹
  have ha_pos : 0 < a := inv_pos.mpr hu_pos
  have hab : a ≤ b := by
    have h := inv_anti₀ (inv_pos.mpr hb_pos) hbu
    simpa [a] using h
  have hga : g a ≤ 0 := by
    have hhom : f ![a, 1] = f ![1, u] := by
      change f ![u⁻¹, 1] = f ![1, u]
      rw [vec2_inv_smul hu_pos.ne']
      exact (hf.2.2).2.2.2 ![1, u] (vec2_mem_posOrth zero_lt_one hu_pos) u⁻¹ (inv_pos.mpr hu_pos)
    change f ![a, 1] 0 - f ![a, 1] 1 ≤ 0
    rw [hhom]
    linarith
  have hsub : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun s hs => lt_of_lt_of_le ha_pos hs.1
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (g a) (g b) := ⟨hga, hgb⟩
  obtain ⟨s, hsIcc, hgs⟩ := intermediate_value_Icc hab (hcont_g.mono hsub) hzero_mem
  have hs_pos : 0 < s := lt_of_lt_of_le ha_pos hsIcc.1
  refine ⟨![s, 1], vec2_mem_posOrth hs_pos zero_lt_one, ?_⟩
  have h01 : f ![s, 1] 0 = f ![s, 1] 1 := sub_eq_zero.mp hgs
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h01]

/-! ### Part 3: Counterexample for every `n ≥ 3` -/

private def counterexConst (n : ℕ) (i : Fin n) : ℝ :=
  if i.val + 1 = n then 1 else 0

private noncomputable def counterex (n : ℕ) (c : Fin n → ℝ) (i : Fin n) : ℝ :=
  counterexConst n i + c i / ∑ k ∈ Finset.univ.erase i, c k

private lemma erase_nonempty {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (Finset.univ.erase i).Nonempty := by
  by_cases h0 : i.val = 0
  · refine ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    intro heq
    have := congr_arg Fin.val heq
    simp at this
    omega
  · refine ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    intro heq
    have := congr_arg Fin.val heq
    simp at this
    omega

private lemma erase_sum_pos {n : ℕ} (hn : 2 ≤ n) {c : Fin n → ℝ} (hc : c ∈ PosOrth n) (i : Fin n) :
    0 < ∑ k ∈ Finset.univ.erase i, c k :=
  Finset.sum_pos (fun k _ => hc k) (erase_nonempty hn i)

private lemma counterex_update_diag {n : ℕ} (c : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    counterex n (Function.update c i s) i =
      counterexConst n i + s / ∑ k ∈ Finset.univ.erase i, c k := by
  unfold counterex
  have hsum : ∑ k ∈ Finset.univ.erase i, Function.update c i s k =
      ∑ k ∈ Finset.univ.erase i, c k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hk) s c
  simp [hsum]

private lemma counterex_update_offdiag {n : ℕ} (c : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) (s : ℝ) :
    counterex n (Function.update c j s) i =
      counterexConst n i + c i / (s + ∑ k ∈ (Finset.univ.erase i).erase j, c k) := by
  unfold counterex
  have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hsplit := (Finset.add_sum_erase (Finset.univ.erase i) (Function.update c j s) hjmem).symm
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, Function.update c j s k =
      ∑ k ∈ (Finset.univ.erase i).erase j, c k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hk) s c
  rw [hsplit, hrest, Function.update_self, Function.update_of_ne hij]

private theorem part3 (n : ℕ) (hn : 3 ≤ n) :
    ∃ f : (Fin n → ℝ) → (Fin n → ℝ),
      ContDiffOn ℝ ⊤ f (PosOrth n) ∧ SatisfiesHypotheses n f ∧
      ∀ c ∈ PosOrth n, ¬ AllEqual (f c) := by
  have hn2 : 2 ≤ n := by omega
  have hsmooth : ContDiffOn ℝ ⊤ (counterex n) (PosOrth n) := by
    refine contDiffOn_pi.mpr fun i => ?_
    have hnum : ContDiffOn ℝ ⊤ (fun c : Fin n → ℝ => c i) (PosOrth n) :=
      (contDiff_apply ℝ ℝ i).contDiffOn
    have hden : ContDiffOn ℝ ⊤ (fun c : Fin n → ℝ => ∑ k ∈ Finset.univ.erase i, c k) (PosOrth n) :=
      ContDiffOn.sum fun k _ => (contDiff_apply ℝ ℝ k).contDiffOn
    exact contDiffOn_const.add (hnum.div hden fun c hc => (erase_sum_pos hn2 hc i).ne')
  refine ⟨counterex n, hsmooth, ?_, ?_⟩
  · refine ⟨hsmooth.differentiableOn (by simp), ?_, ?_, ?_, ?_, ?_⟩
    · -- Diagonal derivative > 0
      intro c hc i
      have hfn : (fun s => counterex n (Function.update c i s) i) =
          fun s => counterexConst n i + s / ∑ k ∈ Finset.univ.erase i, c k := by
        funext s
        exact counterex_update_diag c i s
      rw [hfn]
      have hS : 0 < ∑ k ∈ Finset.univ.erase i, c k := erase_sum_pos hn2 hc i
      have hd : HasDerivAt (fun s => counterexConst n i + s / ∑ k ∈ Finset.univ.erase i, c k)
          (1 / ∑ k ∈ Finset.univ.erase i, c k) (c i) :=
        ((hasDerivAt_id' (c i)).div_const (∑ k ∈ Finset.univ.erase i, c k)).const_add
          (counterexConst n i)
      rw [hd.deriv]
      exact div_pos zero_lt_one hS
    · -- Off-diagonal derivative < 0
      intro c hc i j hij
      have hfn : (fun s => counterex n (Function.update c j s) i) =
          fun s => counterexConst n i + c i / (s + ∑ k ∈ (Finset.univ.erase i).erase j, c k) := by
        funext s
        exact counterex_update_offdiag c hij s
      rw [hfn]
      let R : ℝ := ∑ k ∈ (Finset.univ.erase i).erase j, c k
      have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      have hS_eq : c j + R = ∑ k ∈ Finset.univ.erase i, c k :=
        Finset.add_sum_erase (Finset.univ.erase i) c hjmem
      have hS_pos : 0 < c j + R := by
        rw [hS_eq]
        exact erase_sum_pos hn2 hc i
      have hd_den : HasDerivAt (fun s => s + R) 1 (c j) := (hasDerivAt_id' (c j)).add_const R
      have hd_div : HasDerivAt (fun s => c i / (s + R))
          ((0 * (c j + R) - c i * 1) / (c j + R) ^ 2) (c j) :=
        (hasDerivAt_const (c j) (c i)).div hd_den hS_pos.ne'
      have hd : HasDerivAt (fun s => counterexConst n i + c i / (s + R))
          ((0 * (c j + R) - c i * 1) / (c j + R) ^ 2) (c j) :=
        hd_div.const_add (counterexConst n i)
      rw [hd.deriv]
      have hnum_neg : 0 * (c j + R) - c i * 1 < 0 := by linarith [hc i]
      exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos hS_pos)
    · -- Diagonal limit → +∞
      intro c hc i
      have hfn : (fun s => counterex n (Function.update c i s) i) =
          fun s => counterexConst n i + s / ∑ k ∈ Finset.univ.erase i, c k := by
        funext s
        exact counterex_update_diag c i s
      rw [hfn]
      have hS : 0 < ∑ k ∈ Finset.univ.erase i, c k := erase_sum_pos hn2 hc i
      have h1 : Tendsto (fun s : ℝ => s / ∑ k ∈ Finset.univ.erase i, c k) atTop atTop := by
        simpa [div_eq_mul_inv] using tendsto_id.atTop_mul_const (inv_pos.mpr hS)
      exact tendsto_atTop_add_const_left atTop (counterexConst n i) h1
    · -- Off-diagonal limit → A i
      refine ⟨counterexConst n, fun c _ i j hij => ?_⟩
      have hfn : (fun s => counterex n (Function.update c j s) i) =
          fun s => counterexConst n i + c i / (s + ∑ k ∈ (Finset.univ.erase i).erase j, c k) := by
        funext s
        exact counterex_update_offdiag c hij s
      rw [hfn]
      let R : ℝ := ∑ k ∈ (Finset.univ.erase i).erase j, c k
      have h1 : Tendsto (fun s : ℝ => s + R) atTop atTop :=
        tendsto_atTop_add_const_right atTop R tendsto_id
      have h2 : Tendsto (fun s : ℝ => (s + R)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp h1
      have h3 : Tendsto (fun s : ℝ => c i / (s + R)) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using h2.const_mul (c i)
      simpa using h3.const_add (counterexConst n i)
    · -- Positive homogeneity
      intro c _ t ht
      ext i
      unfold counterex
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum, mul_div_mul_left _ _ ht.ne']
  · -- No point in PosOrth n has AllEqual (counterex n c)
    intro c hc hEq
    let iLast : Fin n := ⟨n - 1, by omega⟩
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hLast_gt : 1 < counterex n c iLast := by
      unfold counterex counterexConst
      have hcond : iLast.val + 1 = n := by simp [iLast]; omega
      rw [if_pos hcond]
      have hfrac : 0 < c iLast / ∑ k ∈ Finset.univ.erase iLast, c k :=
        div_pos (hc iLast) (erase_sum_pos hn2 hc iLast)
      linarith
    have hi0_val : counterex n c i0 = c i0 / ∑ k ∈ Finset.univ.erase i0, c k := by
      unfold counterex counterexConst
      have hcond : ¬ (i0.val + 1 = n) := by simp [i0]; omega
      rw [if_neg hcond, zero_add]
    have hi1_val : counterex n c i1 = c i1 / ∑ k ∈ Finset.univ.erase i1, c k := by
      unfold counterex counterexConst
      have hcond : ¬ (i1.val + 1 = n) := by simp [i1]; omega
      rw [if_neg hcond, zero_add]
    have h0_gt : 1 < c i0 / ∑ k ∈ Finset.univ.erase i0, c k := by
      rw [← hi0_val, hEq i0 iLast]
      exact hLast_gt
    have h1_gt : 1 < c i1 / ∑ k ∈ Finset.univ.erase i1, c k := by
      rw [← hi1_val, hEq i1 iLast]
      exact hLast_gt
    have hS0_lt : ∑ k ∈ Finset.univ.erase i0, c k < c i0 := by
      have h := (one_lt_div (erase_sum_pos hn2 hc i0)).mp h0_gt
      exact h
    have hS1_lt : ∑ k ∈ Finset.univ.erase i1, c k < c i1 := by
      have h := (one_lt_div (erase_sum_pos hn2 hc i1)).mp h1_gt
      exact h
    have h01_ne : i0 ≠ i1 := by
      intro h
      have := congr_arg Fin.val h
      simp [i0, i1] at this
    have hc1_le : c i1 ≤ ∑ k ∈ Finset.univ.erase i0, c k :=
      Finset.single_le_sum (fun k _ => (hc k).le)
        (Finset.mem_erase.mpr ⟨h01_ne.symm, Finset.mem_univ i1⟩)
    have hc0_le : c i0 ≤ ∑ k ∈ Finset.univ.erase i1, c k :=
      Finset.single_le_sum (fun k _ => (hc k).le)
        (Finset.mem_erase.mpr ⟨h01_ne, Finset.mem_univ i0⟩)
    linarith

/-! ### Part 4: Existence for all `n ≥ 2` under `SpreadProper` -/

private lemma continuousOn_finset_sup' {α β : Type*} [TopologicalSpace α] {s : Set α}
    {t : Finset β} (ht : t.Nonempty) {g : β → α → ℝ}
    (hg : ∀ b ∈ t, ContinuousOn (g b) s) :
    ContinuousOn (fun x => t.sup' ht (fun b => g b x)) s := by
  induction ht using Finset.Nonempty.cons_induction with
  | singleton b =>
    simpa using hg b (Finset.mem_singleton_self b)
  | cons a t ha ht ih =>
    have h1 : ContinuousOn (g a) s := hg a (Finset.mem_cons_self a t)
    have h2 : ContinuousOn (fun x => t.sup' ht (fun b => g b x)) s :=
      ih fun b hb => hg b (Finset.mem_cons_of_mem hb)
    have hfun : (fun x => (Finset.cons a t ha).sup' (Finset.cons_nonempty ha) (fun b => g b x)) =
        fun x => g a x ⊔ t.sup' ht (fun b => g b x) := by
      funext x
      apply le_antisymm
      · rw [Finset.sup'_le_iff]
        intro b hb
        rcases Finset.mem_cons.mp hb with rfl | hbt
        · exact le_sup_left
        · exact le_trans (Finset.le_sup' (fun b => g b x) hbt) le_sup_right
      · exact sup_le (Finset.le_sup' (fun b => g b x) (Finset.mem_cons_self a t))
          (Finset.sup'_le ht _ fun b hb =>
            Finset.le_sup' (fun b => g b x) (Finset.mem_cons_of_mem hb))
    rw [hfun]
    exact h1.sup h2

private lemma continuousOn_finset_inf' {α β : Type*} [TopologicalSpace α] {s : Set α}
    {t : Finset β} (ht : t.Nonempty) {g : β → α → ℝ}
    (hg : ∀ b ∈ t, ContinuousOn (g b) s) :
    ContinuousOn (fun x => t.inf' ht (fun b => g b x)) s := by
  induction ht using Finset.Nonempty.cons_induction with
  | singleton b =>
    simpa using hg b (Finset.mem_singleton_self b)
  | cons a t ha ht ih =>
    have h1 : ContinuousOn (g a) s := hg a (Finset.mem_cons_self a t)
    have h2 : ContinuousOn (fun x => t.inf' ht (fun b => g b x)) s :=
      ih fun b hb => hg b (Finset.mem_cons_of_mem hb)
    have hfun : (fun x => (Finset.cons a t ha).inf' (Finset.cons_nonempty ha) (fun b => g b x)) =
        fun x => g a x ⊓ t.inf' ht (fun b => g b x) := by
      funext x
      apply le_antisymm
      · exact le_inf (Finset.inf'_le (fun b => g b x) (Finset.mem_cons_self a t))
          (Finset.le_inf' ht _ fun b hb =>
            Finset.inf'_le (fun b => g b x) (Finset.mem_cons_of_mem hb))
      · rw [Finset.le_inf'_iff]
        intro b hb
        rcases Finset.mem_cons.mp hb with rfl | hbt
        · exact inf_le_left
        · exact le_trans inf_le_right (Finset.inf'_le (fun b => g b x) hbt)
    rw [hfun]
    exact h1.inf h2

private lemma eventually_lt_of_hasDerivAt_neg {h : ℝ → ℝ} {d : ℝ}
    (hh : HasDerivAt h d 0) (hd : d < 0) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), h ε < h 0 := by
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hh
  have hsub : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin (0 : ℝ) ({0}ᶜ) :=
    nhdsWithin_mono 0 (fun x hx => ne_of_gt hx)
  have hlt : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε⁻¹ * (h ε - h 0) < 0 := by
    have h1 := (hslope.mono_left hsub).eventually (Iio_mem_nhds hd)
    simpa [smul_eq_mul] using h1
  filter_upwards [hlt, self_mem_nhdsWithin] with ε hε hε_pos
  have hmul : ε * (ε⁻¹ * (h ε - h 0)) < 0 := mul_neg_of_pos_of_neg hε_pos hε
  rw [← mul_assoc, mul_inv_cancel₀ hε_pos.ne', one_mul] at hmul
  linarith

private lemma eventually_gt_of_hasDerivAt_pos {h : ℝ → ℝ} {d : ℝ}
    (hh : HasDerivAt h d 0) (hd : 0 < d) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), h 0 < h ε := by
  have hneg := eventually_lt_of_hasDerivAt_neg hh.neg (neg_lt_zero.mpr hd)
  filter_upwards [hneg] with ε hε
  simp only [Pi.neg_apply] at hε
  linarith

private theorem part4 (n : ℕ) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (hn : 2 ≤ n) (hf : SatisfiesHypotheses n f) (hprop : SpreadProper n f) :
    ∃ c ∈ PosOrth n, AllEqual (f c) := by
  classical
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let Φ : (Fin n → ℝ) → ℝ := fun c =>
    Finset.univ.sup' huniv (f c) - Finset.univ.inf' huniv (f c)
  have hΦ_cont : ContinuousOn Φ (PosOrth n) := by
    have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        ContinuousOn (fun c => f c i) (PosOrth n) :=
      fun i _ => (continuous_apply i).comp_continuousOn hf.1.continuousOn
    exact (continuousOn_finset_sup' huniv hcoord).sub (continuousOn_finset_inf' huniv hcoord)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let c₀ : Fin n → ℝ := fun _ => (n : ℝ)⁻¹
  have hc₀_simplex : c₀ ∈ OpenSimplex n := by
    refine ⟨fun _ => inv_pos.mpr hn_pos, ?_⟩
    simp [c₀, mul_inv_cancel₀ hn_pos.ne']
  obtain ⟨δ, hδ_pos, hδ⟩ := hprop (Φ c₀)
  let δ' : ℝ := min δ (n : ℝ)⁻¹
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (inv_pos.mpr hn_pos)
  let K : Set (Fin n → ℝ) := {c | (∀ i, δ' ≤ c i ∧ c i ≤ 1) ∧ ∑ i, c i = 1}
  have hc₀K : c₀ ∈ K := by
    refine ⟨fun _ => ⟨min_le_right _ _, ?_⟩, hc₀_simplex.2⟩
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    exact inv_le_one_of_one_le₀ hn_ge1
  have hK_sub_simplex : K ⊆ OpenSimplex n := fun c hc =>
    ⟨fun i => lt_of_lt_of_le hδ'_pos (hc.1 i).1, hc.2⟩
  have hSimplex_sub_pos : OpenSimplex n ⊆ PosOrth n := fun _ hc => hc.1
  have hK_compact : IsCompact K := by
    have hK_eq : K = Set.pi Set.univ (fun _ : Fin n => Set.Icc δ' 1) ∩
        ((fun c : Fin n → ℝ => ∑ i, c i) ⁻¹' {1}) := by
      ext c
      simp only [K, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies,
        Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    rw [hK_eq]
    have hbox : IsCompact (Set.pi Set.univ (fun _ : Fin n => Set.Icc δ' 1)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hclosed : IsClosed ((fun c : Fin n → ℝ => ∑ i, c i) ⁻¹' {1}) :=
      isClosed_singleton.preimage (continuous_finsetSum _ fun i _ => continuous_apply i)
    exact hbox.inter_right hclosed
  obtain ⟨cStar, hcStarK, hcStarMinK⟩ :=
    hK_compact.exists_isMinOn ⟨c₀, hc₀K⟩ (hΦ_cont.mono (hK_sub_simplex.trans hSimplex_sub_pos))
  have hcStar_pos : cStar ∈ PosOrth n := hSimplex_sub_pos (hK_sub_simplex hcStarK)
  have hmin_simplex : ∀ c ∈ OpenSimplex n, Φ cStar ≤ Φ c := by
    intro c hc
    by_cases hlow : ∀ i, δ' ≤ c i
    · have hcK : c ∈ K := by
        refine ⟨fun i => ⟨hlow i, ?_⟩, hc.2⟩
        have hle := Finset.single_le_sum (fun j _ => (hc.1 j).le) (Finset.mem_univ i)
        linarith [hc.2]
      exact hcStarMinK hcK
    · push Not at hlow
      obtain ⟨i₀, hi₀⟩ := hlow
      have hi₀_δ : c i₀ < δ := lt_of_lt_of_le hi₀ (min_le_left _ _)
      obtain ⟨i, j, hij⟩ := hδ c hc ⟨i₀, hi₀_δ⟩
      have hsup : f c i ≤ Finset.univ.sup' huniv (f c) :=
        Finset.le_sup' (f c) (Finset.mem_univ i)
      have hinf : Finset.univ.inf' huniv (f c) ≤ f c j :=
        Finset.inf'_le (f c) (Finset.mem_univ j)
      have hc₀_le : Φ cStar ≤ Φ c₀ := hcStarMinK hc₀K
      dsimp only [Φ] at *
      linarith
  have hmin_pos : ∀ c ∈ PosOrth n, Φ cStar ≤ Φ c := by
    intro c hc
    have hS : 0 < ∑ i, c i := Finset.sum_pos (fun i _ => hc i) huniv
    have hsc : (∑ i, c i)⁻¹ • c ∈ OpenSimplex n := by
      refine ⟨fun i => mul_pos (inv_pos.mpr hS) (hc i), ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum, inv_mul_cancel₀ hS.ne']
    have hhom : f ((∑ i, c i)⁻¹ • c) = f c :=
      (hf.2.2).2.2.2 c hc (∑ i, c i)⁻¹ (inv_pos.mpr hS)
    have h := hmin_simplex _ hsc
    simpa [Φ, hhom] using h
  refine ⟨cStar, hcStar_pos, ?_⟩
  by_contra hnotEq
  let supVal : ℝ := Finset.univ.sup' huniv (f cStar)
  let infVal : ℝ := Finset.univ.inf' huniv (f cStar)
  have hinf_lt_sup : infVal < supVal := by
    by_contra hge
    apply hnotEq
    intro i j
    have hi_le : f cStar i ≤ supVal := Finset.le_sup' (f cStar) (Finset.mem_univ i)
    have hj_le : f cStar j ≤ supVal := Finset.le_sup' (f cStar) (Finset.mem_univ j)
    have hi_ge : infVal ≤ f cStar i := Finset.inf'_le (f cStar) (Finset.mem_univ i)
    have hj_ge : infVal ≤ f cStar j := Finset.inf'_le (f cStar) (Finset.mem_univ j)
    linarith
  let Mset : Finset (Fin n) := Finset.univ.filter (fun i => f cStar i = supVal)
  have hM_ne : Mset.Nonempty := by
    obtain ⟨iMax, _, hiMax⟩ := Finset.exists_mem_eq_sup' huniv (f cStar)
    exact ⟨iMax, Finset.mem_filter.mpr ⟨Finset.mem_univ iMax, hiMax.symm⟩⟩
  have hMc_ne : (Msetᶜ).Nonempty := by
    obtain ⟨iMin, _, hiMin⟩ := Finset.exists_mem_eq_inf' huniv (f cStar)
    refine ⟨iMin, Finset.mem_compl.mpr ?_⟩
    intro hmem
    have h1 := (Finset.mem_filter.mp hmem).2
    linarith
  let w : Fin n → ℝ := ∑ j ∈ Mset, cStar j • Pi.single j (1 : ℝ)
  have hw_apply : ∀ k : Fin n, w k = if k ∈ Mset then cStar k else 0 := by
    intro k
    simp [w, Pi.single_apply]
  let γ : ℝ → Fin n → ℝ := fun ε => cStar + ε • (-w)
  have hγ0 : γ 0 = cStar := by simp [γ]
  have hγ_deriv : HasDerivAt γ (-w) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ => ε • (-w)) ((1 : ℝ) • (-w)) 0 :=
      (hasDerivAt_id' (0 : ℝ)).smul_const (-w)
    simpa [γ] using h1.const_add cStar
  have hγ_pos : ∀ ε : ℝ, ε < 1 → γ ε ∈ PosOrth n := by
    intro ε hε k
    simp only [γ, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, hw_apply]
    split_ifs
    · have : cStar k + ε * -cStar k = (1 - ε) * cStar k := by ring
      rw [this]
      exact mul_pos (by linarith) (hcStar_pos k)
    · simpa using hcStar_pos k
  have hcoord_deriv : ∀ i : Fin n,
      HasDerivAt (fun ε => f (γ ε) i)
        (- ∑ j ∈ Mset, cStar j * (fderiv ℝ f cStar (Pi.single j (1 : ℝ))) i) 0 := by
    intro i
    have hf0 : HasFDerivAt (fun x => f x i)
        ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ f cStar)) (γ 0) := by
      rw [hγ0]
      exact hasFDerivAt_coord_of_hyp hf hcStar_pos i
    have hcomp := hf0.comp_hasDerivAt (0 : ℝ) hγ_deriv
    have hval : (fderiv ℝ f cStar (-w)) i =
        - ∑ j ∈ Mset, cStar j * (fderiv ℝ f cStar (Pi.single j (1 : ℝ))) i := by
      rw [map_neg, Pi.neg_apply]
      congr 1
      simp only [w, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change HasDerivAt (fun ε => f (γ ε) i) ((fderiv ℝ f cStar (-w)) i) 0 at hcomp
    rwa [hval] at hcomp
  have hev_coord : ∀ i : Fin n,
      ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), infVal < f (γ ε) i ∧ f (γ ε) i < supVal := by
    intro i
    have hcont : ContinuousAt (fun ε => f (γ ε) i) 0 := (hcoord_deriv i).continuousAt
    by_cases hi : i ∈ Mset
    · have hfi : f cStar i = supVal := (Finset.mem_filter.mp hi).2
      have hd_neg : - ∑ j ∈ Mset, cStar j * (fderiv ℝ f cStar (Pi.single j (1 : ℝ))) i < 0 := by
        have heuler := euler_homogeneity hf hcStar_pos i
        have hsplit := Finset.sum_add_sum_compl Mset
          (fun j => cStar j * (fderiv ℝ f cStar (Pi.single j (1 : ℝ))) i)
        have hrewrite : - ∑ j ∈ Mset, cStar j * (fderiv ℝ f cStar (Pi.single j (1 : ℝ))) i =
            ∑ j ∈ Msetᶜ, cStar j * (fderiv ℝ f cStar (Pi.single j (1 : ℝ))) i := by
          linarith
        rw [hrewrite]
        apply Finset.sum_neg
        · intro j hj
          have hj_not : j ∉ Mset := Finset.mem_compl.mp hj
          have hij : i ≠ j := fun heq => hj_not (heq ▸ hi)
          exact mul_neg_of_pos_of_neg (hcStar_pos j) (fderiv_single_neg hf hcStar_pos hij)
        · exact hMc_ne
      have hlt_sup : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), f (γ ε) i < supVal := by
        have h1 := eventually_lt_of_hasDerivAt_neg (hcoord_deriv i) hd_neg
        simpa [hγ0, hfi] using h1
      have hgt_inf : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), infVal < f (γ ε) i := by
        have h1 : ∀ᶠ ε in nhds (0 : ℝ), infVal < f (γ ε) i :=
          hcont.eventually (Ioi_mem_nhds (by dsimp only; rw [hγ0, hfi]; exact hinf_lt_sup))
        exact h1.filter_mono nhdsWithin_le_nhds
      exact hgt_inf.and hlt_sup
    · have hfi_lt : f cStar i < supVal := by
        have hle : f cStar i ≤ supVal := Finset.le_sup' (f cStar) (Finset.mem_univ i)
        have hne : f cStar i ≠ supVal := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        exact lt_of_le_of_ne hle hne
      have hd_pos : 0 < - ∑ j ∈ Mset, cStar j * (fderiv ℝ f cStar (Pi.single j (1 : ℝ))) i := by
        have hneg : ∑ j ∈ Mset, cStar j * (fderiv ℝ f cStar (Pi.single j (1 : ℝ))) i < 0 := by
          apply Finset.sum_neg
          · intro j hj
            have hij : i ≠ j := fun heq => hi (heq ▸ hj)
            exact mul_neg_of_pos_of_neg (hcStar_pos j) (fderiv_single_neg hf hcStar_pos hij)
          · exact hM_ne
        linarith
      have hgt_inf : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), infVal < f (γ ε) i := by
        have h1 := eventually_gt_of_hasDerivAt_pos (hcoord_deriv i) hd_pos
        have hinf_le : infVal ≤ f cStar i := Finset.inf'_le (f cStar) (Finset.mem_univ i)
        filter_upwards [h1] with ε hε
        rw [hγ0] at hε
        exact lt_of_le_of_lt hinf_le hε
      have hlt_sup : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), f (γ ε) i < supVal := by
        have h1 : ∀ᶠ ε in nhds (0 : ℝ), f (γ ε) i < supVal :=
          hcont.eventually (Iio_mem_nhds (by dsimp only; rw [hγ0]; exact hfi_lt))
        exact h1.filter_mono nhdsWithin_le_nhds
      exact hgt_inf.and hlt_sup
  have hev_all : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ε < 1 ∧ ∀ i : Fin n, infVal < f (γ ε) i ∧ f (γ ε) i < supVal := by
    have hlt1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε < (1 : ℝ) :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
    exact hlt1.and (Filter.eventually_all.mpr hev_coord)
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsGT_neBot 0
  obtain ⟨ε, hε1, hbounds⟩ := hev_all.exists
  have hsup_lt : Finset.univ.sup' huniv (f (γ ε)) < supVal :=
    (Finset.sup'_lt_iff huniv).mpr fun i _ => (hbounds i).2
  have hinf_gt : infVal < Finset.univ.inf' huniv (f (γ ε)) :=
    (Finset.lt_inf'_iff huniv).mpr fun i _ => (hbounds i).1
  have hΦ_lt : Φ (γ ε) < Φ cStar := by
    dsimp only [Φ, supVal, infVal] at *
    linarith
  have hΦ_ge : Φ cStar ≤ Φ (γ ε) := hmin_pos (γ ε) (hγ_pos ε hε1)
  linarith

end Mo301738C2Proof

theorem OMA.solution : type_of% @OMA.S_mo_301738_c2.main :=
  ⟨Mo301738C2Proof.part1, Mo301738C2Proof.part2, Mo301738C2Proof.part3, Mo301738C2Proof.part4⟩
