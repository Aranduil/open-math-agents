import OMAStatements.S_mo_180678_c2

namespace OMA_mo_180678_c2

open MeasureTheory TopologicalSpace Set Filter

/-! ### Part 1: Edgar's Hausdorff-dimension obstruction on `NonemptyCompacts [0, 1]` -/

private noncomputable def embedPt (N : ℕ) (hN : 1 ≤ N)
    (t : Fin N → Set.Icc (0 : ℝ) (1 / (4 * (N : ℝ)))) (k : Fin N) :
    Set.Icc (0 : ℝ) 1 :=
  ⟨(k : ℝ) / (N : ℝ) + (t k : ℝ), by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
    have ht0 : (0 : ℝ) ≤ (t k : ℝ) := (t k).2.1
    have ht1 : (t k : ℝ) ≤ 1 / (4 * (N : ℝ)) := (t k).2.2
    have hk : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast k.2
    constructor
    · positivity
    · have h1 : (k : ℝ) / (N : ℝ) + 1 / (4 * (N : ℝ)) ≤ 1 := by
        rw [div_add_div _ _ hNpos.ne' (by positivity)]
        rw [div_le_one (by positivity)]
        nlinarith
      linarith⟩

private lemma dist_embedPt_same (N : ℕ) (hN : 1 ≤ N)
    (s t : Fin N → Set.Icc (0 : ℝ) (1 / (4 * (N : ℝ)))) (k : Fin N) :
    edist (embedPt N hN s k) (embedPt N hN t k) = edist (s k) (t k) := by
  rw [Subtype.edist_eq, Subtype.edist_eq]
  simp only [embedPt, edist_dist, Real.dist_eq]
  congr 1
  ring_nf

private lemma dist_embedPt_le (N : ℕ) (hN : 1 ≤ N)
    (s t : Fin N → Set.Icc (0 : ℝ) (1 / (4 * (N : ℝ)))) (k j : Fin N) :
    edist (s k) (t k) ≤ edist (embedPt N hN s k) (embedPt N hN t j) := by
  by_cases hkj : k = j
  · subst hkj
    exact (dist_embedPt_same N hN s t k).ge
  · rw [Subtype.edist_eq, Subtype.edist_eq, edist_dist, edist_dist]
    apply ENNReal.ofReal_le_ofReal
    simp only [embedPt, Real.dist_eq]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
    have hsk0 : (0 : ℝ) ≤ (s k : ℝ) := (s k).2.1
    have hsk1 : (s k : ℝ) ≤ 1 / (4 * (N : ℝ)) := (s k).2.2
    have htk0 : (0 : ℝ) ≤ (t k : ℝ) := (t k).2.1
    have htk1 : (t k : ℝ) ≤ 1 / (4 * (N : ℝ)) := (t k).2.2
    have htj0 : (0 : ℝ) ≤ (t j : ℝ) := (t j).2.1
    have htj1 : (t j : ℝ) ≤ 1 / (4 * (N : ℝ)) := (t j).2.2
    have hleft : |(s k : ℝ) - (t k : ℝ)| ≤ 1 / (4 * (N : ℝ)) := by
      rw [abs_le]; constructor <;> linarith
    have hdiff : (1 : ℝ) ≤ |(k : ℝ) - (j : ℝ)| := by
      have hne : (k : ℕ) ≠ (j : ℕ) := fun h => hkj (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have hfrac : 1 / (N : ℝ) ≤ |(k : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ)| := by
      rw [← sub_div, abs_div, abs_of_pos hNpos]
      exact div_le_div_of_nonneg_right hdiff hNpos.le
    have hstj : |(s k : ℝ) - (t j : ℝ)| ≤ 1 / (4 * (N : ℝ)) := by
      rw [abs_le]; constructor <;> linarith
    have htri : |(k : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ)| - |(s k : ℝ) - (t j : ℝ)| ≤
        |((k : ℝ) / (N : ℝ) + (s k : ℝ)) - ((j : ℝ) / (N : ℝ) + (t j : ℝ))| := by
      have heq : ((k : ℝ) / (N : ℝ) + (s k : ℝ)) - ((j : ℝ) / (N : ℝ) + (t j : ℝ)) =
          ((k : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ)) - ((t j : ℝ) - (s k : ℝ)) := by ring
      rw [heq]
      have h := abs_sub_abs_le_abs_sub ((k : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ)) ((t j : ℝ) - (s k : ℝ))
      rw [abs_sub_comm (t j : ℝ) (s k : ℝ)] at h
      exact h
    have hgap : 1 / (4 * (N : ℝ)) ≤ 1 / (N : ℝ) - 1 / (4 * (N : ℝ)) := by
      have : 1 / (N : ℝ) = 4 * (1 / (4 * (N : ℝ))) := by field_simp
      linarith [show (0 : ℝ) < 1 / (4 * (N : ℝ)) by positivity]
    linarith

private noncomputable def embedCube (N : ℕ) (hN : 1 ≤ N)
    (t : Fin N → Set.Icc (0 : ℝ) (1 / (4 * (N : ℝ)))) :
    NonemptyCompacts (Set.Icc (0 : ℝ) 1) :=
  ⟨⟨Set.range (embedPt N hN t), (Set.finite_range _).isCompact⟩, by
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    exact Set.range_nonempty _⟩

private lemma isometry_embedCube (N : ℕ) (hN : 1 ≤ N) :
    Isometry (embedCube N hN) := by
  intro s t
  change Metric.hausdorffEDist (Set.range (embedPt N hN s)) (Set.range (embedPt N hN t)) = edist s t
  apply le_antisymm
  · refine Metric.hausdorffEDist_le_of_mem_edist ?_ ?_
    · rintro _ ⟨k, rfl⟩
      refine ⟨embedPt N hN t k, ⟨k, rfl⟩, ?_⟩
      rw [dist_embedPt_same]
      exact edist_le_pi_edist s t k
    · rintro _ ⟨k, rfl⟩
      refine ⟨embedPt N hN s k, ⟨k, rfl⟩, ?_⟩
      rw [edist_comm, dist_embedPt_same]
      exact edist_le_pi_edist s t k
  · rw [edist_pi_def]
    refine Finset.sup_le fun k _ => ?_
    have h1 : Metric.infEDist (embedPt N hN s k) (Set.range (embedPt N hN t)) ≤
        Metric.hausdorffEDist (Set.range (embedPt N hN s)) (Set.range (embedPt N hN t)) :=
      Metric.infEDist_le_hausdorffEDist_of_mem ⟨k, rfl⟩
    refine le_trans ?_ h1
    rw [Metric.le_infEDist]
    rintro _ ⟨j, rfl⟩
    exact dist_embedPt_le N hN s t k j

private lemma part1 :
    ((∀ N : ℕ, 1 ≤ N →
        ∃ ι : (Fin N → Set.Icc (0 : ℝ) (1 / (4 * (N : ℝ)))) →
            NonemptyCompacts (Set.Icc (0 : ℝ) 1),
          Isometry ι) ∧
      (letI : MeasurableSpace (NonemptyCompacts (Set.Icc (0 : ℝ) 1)) :=
         borel (NonemptyCompacts (Set.Icc (0 : ℝ) 1))
       letI : BorelSpace (NonemptyCompacts (Set.Icc (0 : ℝ) 1)) := ⟨rfl⟩
       ∀ d : ℝ, 0 ≤ d →
        Measure.hausdorffMeasure d
          (Set.univ : Set (NonemptyCompacts (Set.Icc (0 : ℝ) 1))) = ⊤)) := by
  refine ⟨fun N hN => ⟨embedCube N hN, isometry_embedCube N hN⟩, ?_⟩
  let _ : MeasurableSpace (NonemptyCompacts (Set.Icc (0 : ℝ) 1)) :=
    borel (NonemptyCompacts (Set.Icc (0 : ℝ) 1))
  let _ : BorelSpace (NonemptyCompacts (Set.Icc (0 : ℝ) 1)) := ⟨rfl⟩
  intro d hd
  let N : ℕ := Nat.floor d + 1
  have hN : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have hdN : d < (N : ℝ) := by
    change d < ((Nat.floor d + 1 : ℕ) : ℝ)
    push_cast
    exact Nat.lt_floor_add_one d
  let j : (Fin N → Set.Icc (0 : ℝ) (1 / (4 * (N : ℝ)))) → (Fin N → ℝ) := fun t k => (t k : ℝ)
  have hj : Isometry j := by
    intro s t
    simp [edist_pi_def, j, Subtype.edist_eq]
  have hrange_j : Set.range j = Set.univ.pi (fun _ : Fin N => Set.Icc (0 : ℝ) (1 / (4 * (N : ℝ)))) := by
    ext x
    simp only [Set.mem_range, Set.mem_univ_pi, j]
    constructor
    · rintro ⟨t, rfl⟩ k
      exact (t k).2
    · intro hx
      exact ⟨fun k => ⟨x k, hx k⟩, rfl⟩
  have hNpos : (0 : ℝ) < 1 / (4 * (N : ℝ)) := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
    positivity
  have hvol_pos : (0 : ENNReal) <
      Measure.hausdorffMeasure (N : ℝ)
        (Set.univ : Set (Fin N → Set.Icc (0 : ℝ) (1 / (4 * (N : ℝ))))) := by
    rw [← hj.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg N)), Set.image_univ, hrange_j]
    have hcard : (Fintype.card (Fin N) : ℝ) = (N : ℝ) := by simp
    rw [← hcard, MeasureTheory.hausdorffMeasure_pi_real, MeasureTheory.volume_pi_pi]
    simp only [Real.volume_Icc, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hNpos) N
  have htop_cube :
      Measure.hausdorffMeasure d
        (Set.univ : Set (Fin N → Set.Icc (0 : ℝ) (1 / (4 * (N : ℝ))))) = ⊤ := by
    rcases Measure.hausdorffMeasure_zero_or_top hdN
        (Set.univ : Set (Fin N → Set.Icc (0 : ℝ) (1 / (4 * (N : ℝ))))) with h0 | htop
    · exact absurd h0 hvol_pos.ne'
    · exact htop
  have htop_img :
      Measure.hausdorffMeasure d
        (embedCube N hN '' (Set.univ : Set (Fin N → Set.Icc (0 : ℝ) (1 / (4 * (N : ℝ)))))) = ⊤ := by
    rw [(isometry_embedCube N hN).hausdorffMeasure_image (Or.inl hd), htop_cube]
  exact top_unique (htop_img ▸ measure_mono (Set.subset_univ _))

/-! ### Part 2: Functorial Matheron-Poisson random compact set measure -/

private lemma coe_finset_sup_singleton {X : Type} [TopologicalSpace X] {n : ℕ}
    (x : Fin n → X) :
    ((Finset.univ.sup fun i : Fin n => ({x i} : Compacts X) : Compacts X) : Set X) =
      Set.range x := by
  have h : ∀ s : Finset (Fin n),
      ((s.sup fun i : Fin n => ({x i} : Compacts X) : Compacts X) : Set X) =
        ⋃ i ∈ s, {x i} := by
    intro s
    classical
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro a s _ ih
      rw [Finset.sup_insert, Compacts.coe_sup, ih, Finset.set_biUnion_insert]
      rfl
  rw [h Finset.univ]
  ext y
  simp [eq_comm]

private lemma continuous_finset_sup_singleton {X : Type} [TopologicalSpace X] (n : ℕ) :
    Continuous (fun x : Fin n → X => Finset.univ.sup fun i => ({x i} : Compacts X)) := by
  have h : ∀ s : Finset (Fin n),
      Continuous (fun x : Fin n → X => s.sup fun i => ({x i} : Compacts X)) := by
    intro s
    classical
    refine Finset.induction_on s ?_ ?_
    · simpa using continuous_const
    · intro a s _ ih
      simp_rw [Finset.sup_insert]
      exact (Compacts.continuous_singleton.comp (continuous_apply a)).sup ih
  exact h Finset.univ

private lemma poisson_exp_series (lam a u : ℝ) (hlam : 0 < lam) (ha : 0 ≤ a) :
    ∑' n : ℕ,
      ENNReal.ofReal (Real.exp (-lam * u) * lam ^ n / (n.factorial : ℝ)) *
        (ENNReal.ofReal a) ^ n =
      ENNReal.ofReal (Real.exp (-lam * (u - a))) := by
  have hterm : ∀ n : ℕ,
      ENNReal.ofReal (Real.exp (-lam * u) * lam ^ n / (n.factorial : ℝ)) *
        (ENNReal.ofReal a) ^ n =
      ENNReal.ofReal (Real.exp (-lam * u) * ((lam * a) ^ n / (n.factorial : ℝ))) := by
    intro n
    rw [← ENNReal.ofReal_pow ha, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow]
    ring
  simp_rw [hterm]
  have hhas : HasSum (fun n : ℕ => (lam * a) ^ n / (n.factorial : ℝ)) (Real.exp (lam * a)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (lam * a)
  have hhas2 : HasSum (fun n : ℕ => Real.exp (-lam * u) * ((lam * a) ^ n / (n.factorial : ℝ)))
      (Real.exp (-lam * u) * Real.exp (lam * a)) :=
    hhas.mul_left (Real.exp (-lam * u))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hhas2.summable, hhas2.tsum_eq,
    ← Real.exp_add]
  congr 2
  ring

private lemma poissonCompacts_subsets_of_measurable {X : Type} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (lam : ℝ) (hlam : 0 < lam)
    (B : Set X) (hBm : MeasurableSet B)
    (hKB : @MeasurableSet (Compacts X) (borel (Compacts X))
      {K : Compacts X | (K : Set X) ⊆ B}) :
    letI : MeasurableSpace (Compacts X) := borel (Compacts X)
    OMA.S_mo_180678_c2.poissonCompacts μ lam {K : Compacts X | (K : Set X) ⊆ B} =
      ENNReal.ofReal (Real.exp (-lam * μ.real Bᶜ)) := by
  let _ : MeasurableSpace (Compacts X) := borel (Compacts X)
  have _ : BorelSpace (Compacts X) := ⟨rfl⟩
  dsimp only [OMA.S_mo_180678_c2.poissonCompacts]
  rw [Measure.sum_apply _ hKB]
  have hterm : ∀ n : ℕ,
      (ENNReal.ofReal (Real.exp (-lam * μ.real Set.univ) * lam ^ n / (n.factorial : ℝ)) •
        (Measure.pi (fun _ : Fin n => μ)).map
          (fun x : Fin n → X => Finset.univ.sup fun i => ({x i} : Compacts X)))
          {K : Compacts X | (K : Set X) ⊆ B} =
      ENNReal.ofReal (Real.exp (-lam * μ.real Set.univ) * lam ^ n / (n.factorial : ℝ)) *
        (ENNReal.ofReal (μ.real B)) ^ n := by
    intro n
    rw [Measure.smul_apply, smul_eq_mul,
      Measure.map_apply (continuous_finset_sup_singleton n).measurable hKB]
    have hpre :
        (fun x : Fin n → X => Finset.univ.sup fun i => ({x i} : Compacts X)) ⁻¹'
          {K : Compacts X | (K : Set X) ⊆ B} =
        Set.univ.pi (fun _ : Fin n => B) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, coe_finset_sup_singleton,
        Set.range_subset_iff, Set.mem_univ_pi]
    rw [hpre, Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show ENNReal.ofReal (μ.real B) = μ B from ENNReal.ofReal_toReal (measure_ne_top μ B)]
  simp_rw [hterm]
  rw [poisson_exp_series lam (μ.real B) (μ.real Set.univ) hlam measureReal_nonneg]
  congr 2
  have hcompl : μ.real Bᶜ = μ.real Set.univ - μ.real B := by
    rw [measureReal_compl hBm]
  rw [hcompl]

private lemma poissonCompacts_avoidance {X : Type} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (lam : ℝ) (hlam : 0 < lam)
    (A : Set X) (hAm : MeasurableSet A) :
    letI : MeasurableSpace (Compacts X) := borel (Compacts X)
    OMA.S_mo_180678_c2.poissonCompacts μ lam {K : Compacts X | (K : Set X) ⊆ A} =
      ENNReal.ofReal (Real.exp (-lam * μ.real Aᶜ)) := by
  let _ : MeasurableSpace (Compacts X) := borel (Compacts X)
  have _ : BorelSpace (Compacts X) := ⟨rfl⟩
  let ν := OMA.S_mo_180678_c2.poissonCompacts μ lam
  have hle_exp : ∀ ε : ℝ, 0 < ε →
      ν {K : Compacts X | (K : Set X) ⊆ A} ≤
        ENNReal.ofReal (Real.exp (-lam * (μ.real Aᶜ - ε))) := by
    intro ε hε
    obtain ⟨U, hAU, hUo, hμU⟩ :=
      Set.exists_isOpen_lt_add A (measure_ne_top μ A) (ENNReal.ofReal_pos.mpr hε).ne'
    have hUreal : μ.real U ≤ μ.real A + ε := by
      have h1 : μ U ≤ ENNReal.ofReal (μ.real A + ε) := by
        rw [ENNReal.ofReal_add measureReal_nonneg hε.le, Measure.real,
          ENNReal.ofReal_toReal (measure_ne_top μ A)]
        exact hμU.le
      exact ENNReal.toReal_le_of_le_ofReal (by linarith [measureReal_nonneg (μ := μ) (s := A)]) h1
    have hUc : μ.real Aᶜ - ε ≤ μ.real Uᶜ := by
      rw [measureReal_compl hAm, measureReal_compl hUo.measurableSet]
      linarith
    have hmono : ν {K : Compacts X | (K : Set X) ⊆ A} ≤ ν {K : Compacts X | (K : Set X) ⊆ U} :=
      measure_mono fun K hK => hK.trans hAU
    rw [poissonCompacts_subsets_of_measurable μ lam hlam U hUo.measurableSet
      (Compacts.isOpen_subsets_of_isOpen hUo).measurableSet] at hmono
    refine hmono.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    nlinarith
  have hge_exp : ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal (Real.exp (-lam * (μ.real Aᶜ + ε))) ≤
        ν {K : Compacts X | (K : Set X) ⊆ A} := by
    intro ε hε
    obtain ⟨W, hAcW, hWo, hμW⟩ :=
      Set.exists_isOpen_lt_add Aᶜ (measure_ne_top μ Aᶜ) (ENNReal.ofReal_pos.mpr hε).ne'
    have hWreal : μ.real W ≤ μ.real Aᶜ + ε := by
      have h1 : μ W ≤ ENNReal.ofReal (μ.real Aᶜ + ε) := by
        rw [ENNReal.ofReal_add measureReal_nonneg hε.le, Measure.real,
          ENNReal.ofReal_toReal (measure_ne_top μ Aᶜ)]
        exact hμW.le
      exact ENNReal.toReal_le_of_le_ofReal (by linarith [measureReal_nonneg (μ := μ) (s := Aᶜ)]) h1
    let F : Set X := Wᶜ
    have hFA : F ⊆ A := Set.compl_subset_comm.mp hAcW
    have hFc : IsClosed F := hWo.isClosed_compl
    have hmono : ν {K : Compacts X | (K : Set X) ⊆ F} ≤ ν {K : Compacts X | (K : Set X) ⊆ A} :=
      measure_mono fun K hK => hK.trans hFA
    rw [poissonCompacts_subsets_of_measurable μ lam hlam F hFc.measurableSet
      (Compacts.isClosed_subsets_of_isClosed hFc).measurableSet] at hmono
    have hFcompl : Fᶜ = W := compl_compl W
    rw [hFcompl] at hmono
    refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)).trans hmono
    nlinarith
  apply le_antisymm
  · have hcont : Tendsto (fun n : ℕ =>
        ENNReal.ofReal (Real.exp (-lam * (μ.real Aᶜ - (1 : ℝ) / ((n : ℝ) + 1)))))
        atTop (nhds (ENNReal.ofReal (Real.exp (-lam * μ.real Aᶜ)))) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun n : ℕ => -lam * (μ.real Aᶜ - (1 : ℝ) / ((n : ℝ) + 1)))
          atTop (nhds (-lam * μ.real Aᶜ)) := by
        simpa using (tendsto_const_nhds.sub h1).const_mul (-lam)
      exact (ENNReal.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp h2
    exact ge_of_tendsto' hcont fun n => hle_exp _ (by positivity)
  · have hcont : Tendsto (fun n : ℕ =>
        ENNReal.ofReal (Real.exp (-lam * (μ.real Aᶜ + (1 : ℝ) / ((n : ℝ) + 1)))))
        atTop (nhds (ENNReal.ofReal (Real.exp (-lam * μ.real Aᶜ)))) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun n : ℕ => -lam * (μ.real Aᶜ + (1 : ℝ) / ((n : ℝ) + 1)))
          atTop (nhds (-lam * μ.real Aᶜ)) := by
        simpa using (tendsto_const_nhds.add h1).const_mul (-lam)
      exact (ENNReal.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp h2
    exact le_of_tendsto' hcont fun n => hge_exp _ (by positivity)

private lemma measureReal_sdiff_biUnion_finset {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (ν : Measure Ω) [IsFiniteMeasure ν] (E₀ : Set Ω) (hE₀ : MeasurableSet E₀)
    (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (t : Finset ι) :
    (ν (E₀ \ ⋃ i ∈ t, A i)).toReal =
      ∑ s ∈ t.powerset, (-1 : ℝ) ^ s.card * (ν (E₀ ∩ ⋂ i ∈ s, A i)).toReal := by
  induction t using Finset.induction_on generalizing E₀ with
  | empty =>
    simp
  | @insert a t ha ih =>
    have hset : E₀ \ ⋃ i ∈ insert a t, A i =
        (E₀ \ ⋃ i ∈ t, A i) \ ((E₀ ∩ A a) \ ⋃ i ∈ t, A i) := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_iUnion, Finset.mem_insert, exists_prop,
        Set.mem_inter_iff]
      constructor
      · rintro ⟨hxE, hnot⟩
        refine ⟨⟨hxE, fun ⟨i, hit, hxi⟩ => hnot ⟨i, Or.inr hit, hxi⟩⟩, ?_⟩
        rintro ⟨⟨_, hxa⟩, _⟩
        exact hnot ⟨a, Or.inl rfl, hxa⟩
      · rintro ⟨⟨hxE, hnot⟩, hnot2⟩
        refine ⟨hxE, ?_⟩
        rintro ⟨i, rfl | hit, hxi⟩
        · exact hnot2 ⟨⟨hxE, hxi⟩, hnot⟩
        · exact hnot ⟨i, hit, hxi⟩
    have hsub : (E₀ ∩ A a) \ ⋃ i ∈ t, A i ⊆ E₀ \ ⋃ i ∈ t, A i := by
      intro x hx
      exact ⟨hx.1.1, hx.2⟩
    have hm2 : MeasurableSet ((E₀ ∩ A a) \ ⋃ i ∈ t, A i) :=
      (hE₀.inter (hA a)).diff (Finset.measurableSet_biUnion t fun i _ => hA i)
    rw [hset, measure_sdiff hsub hm2.nullMeasurableSet (measure_ne_top ν _),
      ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top ν _),
      ih E₀ hE₀, ih (E₀ ∩ A a) (hE₀.inter (hA a))]
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun s hs => ?_
        have has : a ∉ s := fun h => ha (Finset.mem_powerset.mp hs h)
        rw [Finset.card_insert_of_notMem has, pow_succ]
        have hinter : E₀ ∩ ⋂ i ∈ insert a s, A i = (E₀ ∩ A a) ∩ ⋂ i ∈ s, A i := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_insert]
          constructor
          · rintro ⟨hxE, hall⟩
            exact ⟨⟨hxE, hall a (Or.inl rfl)⟩, fun i his => hall i (Or.inr his)⟩
          · rintro ⟨⟨hxE, hxa⟩, hall⟩
            refine ⟨hxE, fun i hi => ?_⟩
            rcases hi with rfl | his
            · exact hxa
            · exact hall i his
        rw [hinter]
        ring
      · intro s₁ hs₁ s₂ hs₂ h
        have h1 : a ∉ s₁ := fun hmem => ha (Finset.mem_powerset.mp hs₁ hmem)
        have h2 : a ∉ s₂ := fun hmem => ha (Finset.mem_powerset.mp hs₂ hmem)
        have := congrArg (fun u => Finset.erase u a) h
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · rw [Finset.disjoint_left]
      intro s hs1 hs2
      rw [Finset.mem_image] at hs2
      obtain ⟨s', _, rfl⟩ := hs2
      exact ha (Finset.mem_powerset.mp hs1 (Finset.mem_insert_self a s'))

private lemma isOpen_atLeast_encard {X : Type} [TopologicalSpace X] [T2Space X] (m : ℕ) :
    IsOpen {K : Compacts X | (m : ENat) ≤ (K : Set X).encard} := by
  rw [isOpen_iff_forall_mem_open]
  intro K hK
  simp only [Set.mem_ofPred_eq] at hK
  have hex : ∃ f : Fin m → X, Function.Injective f ∧ ∀ i, f i ∈ (K : Set X) := by
    have hfinset : ∃ t : Finset X, (t : Set X) ⊆ (K : Set X) ∧ t.card = m := by
      by_cases hfin : (K : Set X).Finite
      · have hle : m ≤ hfin.toFinset.card := by
          rw [hfin.encard_eq_coe_toFinset_card] at hK
          exact_mod_cast hK
        obtain ⟨t, htsub, hcard⟩ := Finset.exists_subset_card_eq hle
        exact ⟨t, fun x hx => hfin.mem_toFinset.mp (htsub hx), hcard⟩
      · obtain ⟨t, htsub, hcard⟩ := Set.Infinite.exists_subset_card_eq hfin m
        exact ⟨t, htsub, hcard⟩
    obtain ⟨t, htsub, hcard⟩ := hfinset
    let e : Fin m ≃ t := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
    exact ⟨fun i => (e i).1, fun i j h => e.injective (Subtype.ext h), fun i => htsub (e i).2⟩
  obtain ⟨f, hfinj, hfK⟩ := hex
  have hsep : ∀ i j : Fin m, i ≠ j →
      ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ f i ∈ U ∧ f j ∈ V ∧ Disjoint U V :=
    fun i j hij => t2_separation (fun h => hij (hfinj h))
  choose U V hUo hVo hfi hfj hdisj using hsep
  let W : Fin m → Set X := fun i =>
    ⋂ (j : Fin m) (hij : i ≠ j), U i j hij ∩ ⋂ (k : Fin m) (hki : k ≠ i), V k i hki
  have hWo : ∀ i, IsOpen (W i) := fun i =>
    isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun hij =>
      (hUo i j hij).inter (isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun hki =>
        hVo k i hki)
  have hfW : ∀ i, f i ∈ W i := fun i => by
    simp only [W, Set.mem_iInter, Set.mem_inter_iff]
    intro j hij
    exact ⟨hfi i j hij, fun k hki => hfj k i hki⟩
  have hWdisj : Pairwise fun i j => Disjoint (W i) (W j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    simp only [W, Set.mem_iInter, Set.mem_inter_iff] at hxi hxj
    have hxU : x ∈ U i j hij := (hxi j hij).1
    have hxV : x ∈ V i j hij := (hxj i hij.symm).2 i hij
    exact Set.disjoint_left.mp (hdisj i j hij) hxU hxV
  refine ⟨⋂ i : Fin m, {L : Compacts X | ((L : Set X) ∩ W i).Nonempty}, ?_, ?_, ?_⟩
  · intro L hL
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hL
    choose g hgL hgW using hL
    have hginj : Function.Injective g := by
      intro i j hij
      by_contra hne
      exact Set.disjoint_left.mp (hWdisj hne) (hgW i) (hij ▸ hgW j)
    have hsub : Set.range g ⊆ (L : Set X) := by
      rintro _ ⟨i, rfl⟩
      exact hgL i
    calc (m : ENat) = ENat.card (Fin m) := by rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      _ ≤ (Set.range g).encard := hginj.encard_range
      _ ≤ (L : Set X).encard := Set.encard_le_encard hsub
  · exact isOpen_iInter_of_finite fun i => Compacts.isOpen_inter_nonempty_of_isOpen (hWo i)
  · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro i
    exact ⟨f i, hfK i, hfW i⟩

private lemma measure_pi_eq_coord_zero {X : Type} [MeasurableSpace X]
    [TopologicalSpace X] [SecondCountableTopology X] [T2Space X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ]
    {k : ℕ} (i j : Fin k) (hij : i ≠ j) :
    Measure.pi (fun _ : Fin k => μ) {x : Fin k → X | x i = x j} = 0 := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ m =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => X) i
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) i
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
    have hpre : e ⁻¹' {p : X × (Fin m → X) | p.1 = p.2 j'} =
        {x : Fin (m + 1) → X | x i = x (i.succAbove j')} := by
      ext x
      simp [e, Fin.removeNth]
    have hcont2 : Continuous (fun p : X × (Fin m → X) => p.2 j') :=
      (continuous_apply j').comp continuous_snd
    have hmeas_p : MeasurableSet {p : X × (Fin m → X) | p.1 = p.2 j'} :=
      (isClosed_eq continuous_fst hcont2).measurableSet
    rw [← hpre, hmp.measure_preimage hmeas_p.nullMeasurableSet,
      Measure.prod_apply_symm hmeas_p]
    simp

private lemma measure_pi_map_pi_same {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] (n : ℕ) (f : X → Y) (hf : Measurable f) :
    (Measure.pi (fun _ : Fin n => μ)).map (fun x : Fin n → X => fun i => f (x i)) =
      Measure.pi (fun _ : Fin n => μ.map f) := by
  have _ : IsFiniteMeasure (μ.map f) := Measure.isFiniteMeasure_map μ f
  have hfm : Measurable (fun x : Fin n → X => fun i => f (x i)) :=
    measurable_pi_lambda _ fun i => hf.comp (measurable_pi_apply i)
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hfm (MeasurableSet.univ_pi hs)]
  have hpre : (fun x : Fin n → X => fun i => f (x i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => f ⁻¹' s i) := by
    ext x; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.map_apply hf (hs i)]

private lemma part2 :
    ((∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
        (μ : Measure X) [IsFiniteMeasure μ] (lam : ℝ), 0 < lam →
        letI : MeasurableSpace (Compacts X) := borel (Compacts X)
        let ν := OMA.S_mo_180678_c2.poissonCompacts μ lam
        IsProbabilityMeasure ν ∧
        (∀ A : Set X, MeasurableSet A →
          ν {K : Compacts X | (K : Set X) ⊆ A} = ENNReal.ofReal (Real.exp (-lam * μ.real Aᶜ))) ∧
        (∀ (U₀ : Set X) (m : ℕ) (U : Fin m → Set X),
          IsOpen U₀ → (∀ i, IsOpen (U i)) →
          (ν {K : Compacts X | (K : Set X) ⊆ U₀ ∧
              ∀ i : Fin m, ((K : Set X) ∩ U i).Nonempty}).toReal =
            ∑ s : Finset (Fin m), (-1 : ℝ) ^ s.card *
              Real.exp (-lam * μ.real (U₀ \ ⋃ i ∈ s, U i)ᶜ)) ∧
        ((∀ U : Set X, IsOpen U → U.Nonempty → 0 < μ U) →
          ∀ V : Set (Compacts X), IsOpen V → V.Nonempty → 0 < ν V) ∧
        (NullSingletonClass μ → 0 < μ Set.univ → ∀ k : ℕ,
          0 < ν {K : Compacts X | (K : Set X).Finite ∧ (K : Set X).ncard = k})) ∧
      (∀ (X Y : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
        [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
        (μ : Measure X) [IsFiniteMeasure μ] (lam : ℝ) (f : X → Y) (hf : Continuous f),
        0 < lam →
        letI : MeasurableSpace (Compacts X) := borel (Compacts X)
        letI : MeasurableSpace (Compacts Y) := borel (Compacts Y)
        (OMA.S_mo_180678_c2.poissonCompacts μ lam).map (Compacts.map f hf) =
          OMA.S_mo_180678_c2.poissonCompacts (μ.map f) lam)) := by
  constructor
  · intro X _ _ _ _ μ _ lam hlam
    let _ : MeasurableSpace (Compacts X) := borel (Compacts X)
    have _ : BorelSpace (Compacts X) := ⟨rfl⟩
    let ν := OMA.S_mo_180678_c2.poissonCompacts μ lam
    have hprob : IsProbabilityMeasure ν := by
      refine ⟨?_⟩
      have h1 : (Set.univ : Set (Compacts X)) = {K : Compacts X | (K : Set X) ⊆ Set.univ} := by
        ext K; simp
      rw [h1, poissonCompacts_avoidance μ lam hlam Set.univ MeasurableSet.univ]
      simp
    refine ⟨hprob, fun A hA => poissonCompacts_avoidance μ lam hlam A hA, ?_, ?_, ?_⟩
    · intro U₀ m U hU₀ hU
      let E₀ : Set (Compacts X) := {K : Compacts X | (K : Set X) ⊆ U₀}
      let A : Fin m → Set (Compacts X) := fun i => {K : Compacts X | (K : Set X) ⊆ U₀ \ U i}
      have hE₀m : MeasurableSet E₀ := (Compacts.isOpen_subsets_of_isOpen hU₀).measurableSet
      have hAm : ∀ i, MeasurableSet (A i) := fun i => by
        have : A i = E₀ ∩ {K : Compacts X | (K : Set X) ⊆ (U i)ᶜ} := by
          ext K; simp [A, E₀, Set.subset_sdiff, Set.subset_compl_iff_disjoint_right]
        rw [this]
        exact hE₀m.inter (Compacts.isClosed_subsets_of_isClosed (hU i).isClosed_compl).measurableSet
      have htarget : {K : Compacts X | (K : Set X) ⊆ U₀ ∧
          ∀ i : Fin m, ((K : Set X) ∩ U i).Nonempty} = E₀ \ ⋃ i ∈ (Finset.univ : Finset (Fin m)), A i := by
        ext K
        simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_univ, exists_true_left,
          E₀, A, not_exists, Set.subset_sdiff]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun i ⟨_, hdisj⟩ => ?_⟩
          obtain ⟨x, hxK, hxU⟩ := h2 i
          exact Set.disjoint_left.mp hdisj hxK hxU
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun i => ?_⟩
          by_contra hne
          rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hne
          exact h2 i ⟨h1, hne⟩
      rw [htarget, measureReal_sdiff_biUnion_finset ν E₀ hE₀m A hAm Finset.univ]
      rw [Finset.powerset_univ]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hinter : E₀ ∩ ⋂ i ∈ s, A i = {K : Compacts X | (K : Set X) ⊆ U₀ \ ⋃ i ∈ s, U i} := by
        ext K
        simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, E₀, A]
        constructor
        · rintro ⟨h1, h2⟩ x hx
          refine ⟨h1 hx, ?_⟩
          simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
          intro i his hxi
          exact (h2 i his hx).2 hxi
        · intro h
          refine ⟨fun x hx => (h hx).1, fun i his x hx => ⟨(h hx).1, fun hxi => (h hx).2 ?_⟩⟩
          exact Set.mem_biUnion his hxi
      rw [hinter]
      have hms : MeasurableSet (U₀ \ ⋃ i ∈ s, U i) :=
        hU₀.measurableSet.diff (Finset.measurableSet_biUnion s fun i _ => (hU i).measurableSet)
      rw [poissonCompacts_avoidance μ lam hlam _ hms, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    · intro hμ V hVo ⟨K, hKV⟩
      rw [Compacts.isTopologicalBasis.isOpen_iff] at hVo
      obtain ⟨B, ⟨u, ⟨hu_fin, hu_open⟩, rfl⟩, hKB, hBV⟩ := hVo K hKV
      let uF : Finset (Set X) := hu_fin.toFinset
      let m := uF.card
      let e : Fin m ≃ uF := (Fintype.equivFinOfCardEq (Fintype.card_coe uF)).symm
      let U : Fin m → Set X := fun i => (e i).1
      have hU_mem : ∀ i, U i ∈ u := fun i => hu_fin.mem_toFinset.mp (e i).2
      have hU_open : ∀ i, IsOpen (U i) := fun i => hu_open _ (hU_mem i)
      have hU_ne : ∀ i, (U i).Nonempty := fun i => (hKB.2 _ (hU_mem i)).mono Set.inter_subset_right
      have hBm : MeasurableSet {L : Compacts X | (L : Set X) ⊆ ⋃₀ u ∧ ∀ W ∈ u, ((L : Set X) ∩ W).Nonempty} := by
        have hopen : IsOpen {L : Compacts X | (L : Set X) ⊆ ⋃₀ u ∧ ∀ W ∈ u, ((L : Set X) ∩ W).Nonempty} :=
          Compacts.isTopologicalBasis.isOpen ⟨u, ⟨hu_fin, hu_open⟩, rfl⟩
        exact hopen.measurableSet
      have hle_sum :
          (ENNReal.ofReal (Real.exp (-lam * μ.real Set.univ) * lam ^ m / (m.factorial : ℝ)) •
            (Measure.pi (fun _ : Fin m => μ)).map
              (fun x : Fin m → X => Finset.univ.sup fun i => ({x i} : Compacts X)))
              {L : Compacts X | (L : Set X) ⊆ ⋃₀ u ∧ ∀ W ∈ u, ((L : Set X) ∩ W).Nonempty} ≤
          ν V := by
        refine le_trans ?_ (measure_mono hBV)
        dsimp only [ν, OMA.S_mo_180678_c2.poissonCompacts]
        rw [Measure.sum_apply _ hBm]
        exact ENNReal.le_tsum m
      refine lt_of_lt_of_le ?_ hle_sum
      rw [Measure.smul_apply, smul_eq_mul,
        Measure.map_apply (continuous_finset_sup_singleton m).measurable hBm]
      have hpi_sub : Set.univ.pi U ⊆
          (fun x : Fin m → X => Finset.univ.sup fun i => ({x i} : Compacts X)) ⁻¹'
            {L : Compacts X | (L : Set X) ⊆ ⋃₀ u ∧ ∀ W ∈ u, ((L : Set X) ∩ W).Nonempty} := by
        intro x hx
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, coe_finset_sup_singleton]
        constructor
        · rintro _ ⟨i, rfl⟩
          exact Set.mem_sUnion_of_mem (hx i (Set.mem_univ i)) (hU_mem i)
        · intro W hW
          let i : Fin m := e.symm ⟨W, hu_fin.mem_toFinset.mpr hW⟩
          have hi : U i = W := by simp [U, i]
          refine ⟨x i, ⟨i, rfl⟩, ?_⟩
          rw [← hi]
          exact hx i (Set.mem_univ i)
      have hw_pos : (0 : ENNReal) <
          ENNReal.ofReal (Real.exp (-lam * μ.real Set.univ) * lam ^ m / (m.factorial : ℝ)) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      have hprod_pos : (0 : ENNReal) < (Measure.pi (fun _ : Fin m => μ)) (Set.univ.pi U) := by
        rw [Measure.pi_pi, pos_iff_ne_zero]
        rw [Finset.prod_ne_zero_iff]
        intro i _
        exact (hμ (U i) (hU_open i) (hU_ne i)).ne'
      exact ENNReal.mul_pos hw_pos.ne' (lt_of_lt_of_le hprod_pos (measure_mono hpi_sub)).ne'
    · intro hnull hμpos k
      let S : Set (Compacts X) := {K : Compacts X | (K : Set X).Finite ∧ (K : Set X).ncard = k}
      have hSeq : S =
          {K : Compacts X | (k : ENat) ≤ (K : Set X).encard} \
          {K : Compacts X | ((k + 1 : ℕ) : ENat) ≤ (K : Set X).encard} := by
        ext K
        simp only [S, Set.mem_ofPred_eq, Set.mem_sdiff]
        constructor
        · rintro ⟨hfin, hcard⟩
          have henc : (K : Set X).encard = k := by
            rw [← hcard, hfin.cast_ncard_eq]
          rw [henc]
          exact ⟨le_rfl, by norm_cast; omega⟩
        · rintro ⟨hle, hnot⟩
          have hlt : (K : Set X).encard < ((k + 1 : ℕ) : ENat) := lt_of_not_ge hnot
          have hfin : (K : Set X).Finite := Set.encard_lt_top_iff.mp (hlt.trans_le le_top)
          have h1 : k ≤ (K : Set X).ncard := by
            rw [← hfin.cast_ncard_eq] at hle; exact_mod_cast hle
          have h2 : (K : Set X).ncard < k + 1 := by
            rw [← hfin.cast_ncard_eq] at hlt; exact_mod_cast hlt
          exact ⟨hfin, by omega⟩
      have hSm : MeasurableSet S := by
        rw [hSeq]
        exact (isOpen_atLeast_encard k).measurableSet.diff
          (isOpen_atLeast_encard (k + 1)).measurableSet
      dsimp only [ν, OMA.S_mo_180678_c2.poissonCompacts]
      rw [Measure.sum_apply _ hSm]
      refine lt_of_lt_of_le ?_ (ENNReal.le_tsum k)
      rw [Measure.smul_apply, smul_eq_mul,
        Measure.map_apply (continuous_finset_sup_singleton k).measurable hSm]
      have hpre :
          (fun x : Fin k → X => Finset.univ.sup fun i => ({x i} : Compacts X)) ⁻¹' S =
            {x : Fin k → X | Function.Injective x} := by
        ext x
        simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, coe_finset_sup_singleton]
        classical
        have hrg : Set.range x = ↑(Finset.univ.image x) := by
          ext y; simp
        constructor
        · rintro ⟨_, hcard⟩
          rw [hrg, Set.ncard_coe_finset] at hcard
          have h2 : (Finset.univ.image x).card = (Finset.univ : Finset (Fin k)).card := by
            simpa using hcard
          intro i j hij
          exact Finset.injOn_of_card_image_eq h2 (Finset.mem_univ i) (Finset.mem_univ j) hij
        · intro hinj
          refine ⟨Set.finite_range x, ?_⟩
          rw [hrg, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj,
            Finset.card_univ, Fintype.card_fin]
      rw [hpre]
      have hcompl0 : Measure.pi (fun _ : Fin k => μ) {x : Fin k → X | Function.Injective x}ᶜ = 0 := by
        have hsub : {x : Fin k → X | Function.Injective x}ᶜ ⊆
            ⋃ i : Fin k, ⋃ j : Fin k, ⋃ (_ : i ≠ j), {x : Fin k → X | x i = x j} := by
          intro x hx
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Function.Injective, not_forall] at hx
          obtain ⟨i, j, hxy, hij⟩ := hx
          exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hij, hxy⟩⟩⟩
        refine measure_mono_null hsub ?_
        refine measure_iUnion_null fun i => measure_iUnion_null fun j =>
          measure_iUnion_null fun hij => measure_pi_eq_coord_zero μ i j hij
      have hmeas_inj : MeasurableSet {x : Fin k → X | Function.Injective x} := by
        rw [← hpre]
        exact (continuous_finset_sup_singleton k).measurable hSm
      have hpi_val : Measure.pi (fun _ : Fin k => μ) {x : Fin k → X | Function.Injective x} =
          (μ Set.univ) ^ k := by
        have huniv : Measure.pi (fun _ : Fin k => μ) Set.univ = (μ Set.univ) ^ k := by
          rw [← Set.pi_univ, Measure.pi_pi]
          simp
        rw [← huniv, ← measure_add_measure_compl hmeas_inj, hcompl0, add_zero]
      rw [hpi_val]
      have hw_pos : (0 : ENNReal) <
          ENNReal.ofReal (Real.exp (-lam * μ.real Set.univ) * lam ^ k / (k.factorial : ℝ)) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      exact ENNReal.mul_pos hw_pos.ne' (ENNReal.pow_pos hμpos k).ne'
  · intro X Y _ _ _ _ _ _ _ _ μ _ lam f hf _
    let _ : MeasurableSpace (Compacts X) := borel (Compacts X)
    let _ : MeasurableSpace (Compacts Y) := borel (Compacts Y)
    have _ : BorelSpace (Compacts X) := ⟨rfl⟩
    have _ : BorelSpace (Compacts Y) := ⟨rfl⟩
    have hfm : Measurable (Compacts.map f hf) := hf.compacts_map.measurable
    ext s hs
    rw [Measure.map_apply hfm hs]
    dsimp only [OMA.S_mo_180678_c2.poissonCompacts]
    rw [Measure.sum_apply _ (hfm hs), Measure.sum_apply _ hs]
    refine tsum_congr fun n => ?_
    have huniv : (μ.map f).real Set.univ = μ.real Set.univ := by
      simp [Measure.real, Measure.map_apply hf.measurable MeasurableSet.univ]
    rw [huniv, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    congr 1
    have hmap_n : Measurable (fun x : Fin n → X => fun i => f (x i)) :=
      measurable_pi_lambda _ fun i => hf.measurable.comp (measurable_pi_apply i)
    rw [Measure.map_apply (continuous_finset_sup_singleton n).measurable (hfm hs),
      Measure.map_apply (continuous_finset_sup_singleton n).measurable hs,
      ← measure_pi_map_pi_same μ n f hf.measurable,
      Measure.map_apply hmap_n ((continuous_finset_sup_singleton n).measurable hs)]
    congr 1
    ext x
    simp only [Set.mem_preimage]
    have heq : Compacts.map f hf (Finset.univ.sup fun i : Fin n => ({x i} : Compacts X)) =
        Finset.univ.sup fun i : Fin n => ({f (x i)} : Compacts Y) := by
      apply SetLike.coe_injective
      rw [Compacts.coe_map, coe_finset_sup_singleton, coe_finset_sup_singleton, ← Set.range_comp]
      rfl
    rw [heq]

/-! ### Part 3A: Cantor space `2^omega`, uniform product measure, and binary expansion onto `[0, 1]` -/

private lemma isProbabilityMeasure_fairBool :
    IsProbabilityMeasure OMA.S_mo_180678_c2.fairBool := by
  refine ⟨?_⟩
  simp only [OMA.S_mo_180678_c2.fairBool, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.add_halves 1

private lemma fairBool_singleton (b : Bool) :
    OMA.S_mo_180678_c2.fairBool {b} = (1 / 2 : ENNReal) := by
  cases b <;> simp [OMA.S_mo_180678_c2.fairBool]

private lemma isProbabilityMeasure_cantorMeasure :
    IsProbabilityMeasure OMA.S_mo_180678_c2.cantorMeasure := by
  have _ : IsProbabilityMeasure OMA.S_mo_180678_c2.fairBool := isProbabilityMeasure_fairBool
  dsimp only [OMA.S_mo_180678_c2.cantorMeasure]
  infer_instance

private lemma cantorMeasure_cyl (w : List Bool) :
    OMA.S_mo_180678_c2.cantorMeasure (OMA.S_mo_180678_c2.cyl w) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ w.length) := by
  have _ : IsProbabilityMeasure OMA.S_mo_180678_c2.fairBool := isProbabilityMeasure_fairBool
  have hcyl : OMA.S_mo_180678_c2.cyl w =
      ((Finset.range w.length : Finset ℕ) : Set ℕ).pi
        (fun i => if h : i < w.length then {w.get ⟨i, h⟩} else Set.univ) := by
    ext x
    simp only [OMA.S_mo_180678_c2.cyl, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe,
      Finset.mem_range]
    constructor
    · intro hx i hi
      simp [hi, hx ⟨i, hi⟩]
    · intro hx ⟨i, hi⟩
      have := hx i hi
      simpa [hi] using this
  rw [hcyl, OMA.S_mo_180678_c2.cantorMeasure, Measure.infinitePi_pi]
  · have hprod : ∏ i ∈ Finset.range w.length,
        OMA.S_mo_180678_c2.fairBool (if h : i < w.length then {w.get ⟨i, h⟩} else Set.univ) =
        ∏ _ ∈ Finset.range w.length, (1 / 2 : ENNReal) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [dif_pos hi, fairBool_singleton]
    rw [hprod, Finset.prod_const, Finset.card_range, ENNReal.ofReal_pow (by norm_num)]
    congr 1
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  · intro i _
    split_ifs <;> simp

private lemma cantorMeasure_singleton (x : ℕ → Bool) :
    OMA.S_mo_180678_c2.cantorMeasure {x} = 0 := by
  have _ : IsProbabilityMeasure OMA.S_mo_180678_c2.fairBool := isProbabilityMeasure_fairBool
  have hle : ∀ n : ℕ,
      OMA.S_mo_180678_c2.cantorMeasure {x} ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
    intro n
    let w : List Bool := List.ofFn fun i : Fin n => x i.1
    have hsub : {x} ⊆ OMA.S_mo_180678_c2.cyl w := by
      rintro y rfl ⟨i, hi⟩
      simp [w]
    calc OMA.S_mo_180678_c2.cantorMeasure {x}
        ≤ OMA.S_mo_180678_c2.cantorMeasure (OMA.S_mo_180678_c2.cyl w) := measure_mono hsub
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by rw [cantorMeasure_cyl]; simp [w]
  have htend : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  exact le_antisymm (ge_of_tendsto' htend hle) zero_le

private def wordOf (x : ℕ → Bool) (n : ℕ) : List Bool :=
  List.ofFn fun i : Fin n => x i.1

private lemma wordOf_length (x : ℕ → Bool) (n : ℕ) : (wordOf x n).length = n := by
  simp [wordOf]

private lemma mem_cyl_wordOf (x : ℕ → Bool) (n : ℕ) :
    x ∈ OMA.S_mo_180678_c2.cyl (wordOf x n) := by
  intro i
  rw [List.get_eq_getElem]
  simp only [wordOf, List.getElem_ofFn]

private lemma mem_cyl_iff_wordOf (x : ℕ → Bool) (w : List Bool) :
    x ∈ OMA.S_mo_180678_c2.cyl w ↔ wordOf x w.length = w := by
  constructor
  · intro hx
    apply List.ext_getElem (wordOf_length x w.length)
    intro i hi1 hi2
    have h := hx ⟨i, hi2⟩
    rw [List.get_eq_getElem] at h
    simp only [wordOf, List.getElem_ofFn]
    exact h
  · intro h ⟨i, hi⟩
    have h1 := congrArg (fun l : List Bool => l[i]?) h
    simpa [wordOf, hi, List.get_eq_getElem] using h1

private lemma wordOf_take (x : ℕ → Bool) {m n : ℕ} (h : m ≤ n) :
    (wordOf x n).take m = wordOf x m := by
  apply List.ext_getElem
  · simp [wordOf, Nat.min_eq_left h]
  · intro i hi1 hi2
    simp [wordOf]

private lemma isClopen_cyl (w : List Bool) : IsClopen (OMA.S_mo_180678_c2.cyl w) := by
  have heq : OMA.S_mo_180678_c2.cyl w =
      ⋂ i : Fin w.length, {x : ℕ → Bool | x i.1 = w.get i} := by
    ext x
    simp [OMA.S_mo_180678_c2.cyl]
  rw [heq]
  exact isClopen_iInter_of_finite fun i =>
    (isClopen_discrete {w.get i}).preimage (continuous_apply i.1)

private lemma isOpen_cyl (w : List Bool) : IsOpen (OMA.S_mo_180678_c2.cyl w) :=
  (isClopen_cyl w).isOpen

private lemma isTopologicalBasis_cyl :
    IsTopologicalBasis (Set.range OMA.S_mo_180678_c2.cyl) := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨w, rfl⟩
    exact isOpen_cyl w
  · intro x U hx hUo
    rw [isOpen_pi_iff] at hUo
    obtain ⟨I, u, hux, hIu⟩ := hUo x hx
    let N : ℕ := I.sup id + 1
    refine ⟨OMA.S_mo_180678_c2.cyl (wordOf x N), ⟨wordOf x N, rfl⟩, mem_cyl_wordOf x N, ?_⟩
    intro y hy
    apply hIu
    intro i hi
    have hiN : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    have hxy : y i = x i := by
      have h1 := hy ⟨i, by rw [wordOf_length]; exact hiN⟩
      rw [List.get_eq_getElem] at h1
      simpa only [wordOf, List.getElem_ofFn] using h1
    rw [hxy]
    exact (hux i hi).2

private lemma summable_cantorTerm (x : ℕ → Bool) :
    Summable fun n : ℕ => (if x n then (1 : ℝ) else 0) * ((1 / 2 : ℝ) ^ (n + 1)) := by
  have hsum : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) := by
    have h1 := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ)
    simpa [pow_succ, mul_comm] using h1
  exact Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
    (fun n => by split_ifs <;> simp) hsum

private lemma continuous_cantorToIcc_val :
    Continuous (fun x : ℕ → Bool => (OMA.S_mo_180678_c2.cantorToIcc x : ℝ)) := by
  have hsum : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) := by
    have h1 := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ)
    simpa [pow_succ, mul_comm] using h1
  refine continuous_tsum ?_ hsum ?_
  · intro n
    have h1 : Continuous (fun x : ℕ → Bool => if x n then (1 : ℝ) else 0) :=
      (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℝ) else 0)).comp
        (continuous_apply n)
    exact h1.mul continuous_const
  · intro n x
    rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
    split_ifs <;> simp

private lemma continuous_cantorToIcc : Continuous OMA.S_mo_180678_c2.cantorToIcc :=
  continuous_cantorToIcc_val.subtype_mk _

private lemma tsum_half_pow_shift (m : ℕ) :
    ∑' j : ℕ, (1 / 2 : ℝ) ^ (m + j + 1) = (1 / 2 : ℝ) ^ m := by
  have h : (fun j : ℕ => (1 / 2 : ℝ) ^ (m + j + 1)) =
      fun j : ℕ => ((1 / 2 : ℝ) ^ (m + 1)) * (1 / 2 : ℝ) ^ j := by
    funext j
    rw [pow_add, pow_add, pow_one]
    ring
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  rw [pow_succ]
  ring

private lemma cantorToIcc_eq_dichotomy {x y : ℕ → Bool}
    (hxy : x ≠ y)
    (heq : (OMA.S_mo_180678_c2.cantorToIcc x : ℝ) = (OMA.S_mo_180678_c2.cantorToIcc y : ℝ)) :
    ((∃ m : ℕ, ∀ j : ℕ, x (m + j) = false) ∧ (∃ m : ℕ, ∀ j : ℕ, y (m + j) = true)) ∨
    ((∃ m : ℕ, ∀ j : ℕ, y (m + j) = false) ∧ (∃ m : ℕ, ∀ j : ℕ, x (m + j) = true)) := by
  classical
  have hex : ∃ n : ℕ, x n ≠ y n := Function.ne_iff.mp hxy
  let m : ℕ := Nat.find hex
  have hm : x m ≠ y m := Nat.find_spec hex
  have hlt : ∀ k < m, x k = y k := fun k hk => of_not_not (Nat.find_min hex hk)
  have haux : ∀ u v : ℕ → Bool,
      (∀ k < m, u k = v k) → u m = true → v m = false →
      (OMA.S_mo_180678_c2.cantorToIcc u : ℝ) = (OMA.S_mo_180678_c2.cantorToIcc v : ℝ) →
      (∀ j : ℕ, u (m + 1 + j) = false) ∧ (∀ j : ℕ, v (m + 1 + j) = true) := by
    intro u v hlt' hum hvm heq'
    dsimp only [OMA.S_mo_180678_c2.cantorToIcc] at heq'
    have hu := (summable_cantorTerm u).sum_add_tsum_nat_add (m + 1)
    have hv := (summable_cantorTerm v).sum_add_tsum_nat_add (m + 1)
    rw [← hu, ← hv, Finset.sum_range_succ, Finset.sum_range_succ] at heq'
    have hsum_eq :
        ∑ k ∈ Finset.range m, (if u k then (1 : ℝ) else 0) * (1 / 2 : ℝ) ^ (k + 1) =
        ∑ k ∈ Finset.range m, (if v k then (1 : ℝ) else 0) * (1 / 2 : ℝ) ^ (k + 1) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hlt' k (Finset.mem_range.mp hk)]
    rw [hsum_eq, hum, hvm] at heq'
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, add_zero] at heq'
    have htail :
        (1 / 2 : ℝ) ^ (m + 1) +
          ∑' j : ℕ, (if u (j + (m + 1)) then (1 : ℝ) else 0) * (1 / 2 : ℝ) ^ (j + (m + 1) + 1) =
        ∑' j : ℕ, (if v (j + (m + 1)) then (1 : ℝ) else 0) * (1 / 2 : ℝ) ^ (j + (m + 1) + 1) := by
      linarith
    have hgeom : ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + (m + 1) + 1) = (1 / 2 : ℝ) ^ (m + 1) := by
      simpa [add_comm, add_left_comm, add_assoc] using tsum_half_pow_shift (m + 1)
    have hs1 : Summable fun j : ℕ =>
        (if u (j + (m + 1)) then (1 : ℝ) else 0) * (1 / 2 : ℝ) ^ (j + (m + 1) + 1) :=
      (summable_cantorTerm u).comp_injective (add_left_injective (m + 1))
    have hs2 : Summable fun j : ℕ =>
        (if v (j + (m + 1)) then (1 : ℝ) else 0) * (1 / 2 : ℝ) ^ (j + (m + 1) + 1) :=
      (summable_cantorTerm v).comp_injective (add_left_injective (m + 1))
    have hs3 : Summable fun j : ℕ => (1 / 2 : ℝ) ^ (j + (m + 1) + 1) := by
      have h := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ((1 / 2 : ℝ) ^ (m + 2))
      refine h.congr fun j => ?_
      rw [← pow_add]
      congr 1
      omega
    have hdiff0 :
        ∑' j : ℕ,
          (((if u (j + (m + 1)) then (1 : ℝ) else 0) + (1 - if v (j + (m + 1)) then (1 : ℝ) else 0)) *
            (1 / 2 : ℝ) ^ (j + (m + 1) + 1)) = 0 := by
      have hcomb :
          (fun j : ℕ =>
            ((if u (j + (m + 1)) then (1 : ℝ) else 0) + (1 - if v (j + (m + 1)) then (1 : ℝ) else 0)) *
              (1 / 2 : ℝ) ^ (j + (m + 1) + 1)) =
          fun j : ℕ =>
            ((1 / 2 : ℝ) ^ (j + (m + 1) + 1) +
              (if u (j + (m + 1)) then (1 : ℝ) else 0) * (1 / 2 : ℝ) ^ (j + (m + 1) + 1)) -
            (if v (j + (m + 1)) then (1 : ℝ) else 0) * (1 / 2 : ℝ) ^ (j + (m + 1) + 1) := by
        funext j; ring
      rw [hcomb, Summable.tsum_sub (hs3.add hs1) hs2, Summable.tsum_add hs3 hs1, hgeom]
      linarith
    have hterm_nonneg : ∀ j : ℕ,
        0 ≤ ((if u (j + (m + 1)) then (1 : ℝ) else 0) +
          (1 - if v (j + (m + 1)) then (1 : ℝ) else 0)) * (1 / 2 : ℝ) ^ (j + (m + 1) + 1) := by
      intro j
      have h1 : (0 : ℝ) ≤ (if u (j + (m + 1)) then (1 : ℝ) else 0) +
          (1 - if v (j + (m + 1)) then (1 : ℝ) else 0) := by
        cases u (j + (m + 1)) <;> cases v (j + (m + 1)) <;> norm_num
      positivity
    have hs_tot : Summable fun j : ℕ =>
        ((if u (j + (m + 1)) then (1 : ℝ) else 0) +
          (1 - if v (j + (m + 1)) then (1 : ℝ) else 0)) * (1 / 2 : ℝ) ^ (j + (m + 1) + 1) := by
      have hcomb :
          (fun j : ℕ =>
            ((if u (j + (m + 1)) then (1 : ℝ) else 0) + (1 - if v (j + (m + 1)) then (1 : ℝ) else 0)) *
              (1 / 2 : ℝ) ^ (j + (m + 1) + 1)) =
          fun j : ℕ =>
            ((1 / 2 : ℝ) ^ (j + (m + 1) + 1) +
              (if u (j + (m + 1)) then (1 : ℝ) else 0) * (1 / 2 : ℝ) ^ (j + (m + 1) + 1)) -
            (if v (j + (m + 1)) then (1 : ℝ) else 0) * (1 / 2 : ℝ) ^ (j + (m + 1) + 1) := by
        funext j; ring
      rw [hcomb]
      exact (hs3.add hs1).sub hs2
    have hterm0 : ∀ j : ℕ,
        ((if u (j + (m + 1)) then (1 : ℝ) else 0) +
          (1 - if v (j + (m + 1)) then (1 : ℝ) else 0)) * (1 / 2 : ℝ) ^ (j + (m + 1) + 1) = 0 := by
      intro j
      exact le_antisymm ((hs_tot.le_tsum j fun k _ => hterm_nonneg k).trans_eq hdiff0)
        (hterm_nonneg j)
    constructor
    · intro j
      have hj := hterm0 j
      rw [add_comm (m + 1) j]
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (j + (m + 1) + 1) := by positivity
      have hz := (mul_eq_zero.mp hj).resolve_right hpos.ne'
      cases hu' : u (j + (m + 1)) <;> cases hv' : v (j + (m + 1)) <;> simp_all
    · intro j
      have hj := hterm0 j
      rw [add_comm (m + 1) j]
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (j + (m + 1) + 1) := by positivity
      have hz := (mul_eq_zero.mp hj).resolve_right hpos.ne'
      cases hu' : u (j + (m + 1)) <;> cases hv' : v (j + (m + 1)) <;> simp_all
  cases hxm : x m <;> cases hym : y m
  · exact absurd (hxm.trans hym.symm) hm
  · right
    have h := haux y x (fun k hk => (hlt k hk).symm) hym hxm heq.symm
    exact ⟨⟨m + 1, h.1⟩, ⟨m + 1, h.2⟩⟩
  · left
    have h := haux x y hlt hxm hym heq
    exact ⟨⟨m + 1, h.1⟩, ⟨m + 1, h.2⟩⟩
  · exact absurd (hxm.trans hym.symm) hm

private lemma cantorToIcc_preimage_singleton_finite (r : ℝ) :
    {x : ℕ → Bool | (OMA.S_mo_180678_c2.cantorToIcc x : ℝ) = r}.Finite := by
  let S : Set (ℕ → Bool) := {x | (OMA.S_mo_180678_c2.cantorToIcc x : ℝ) = r}
  change S.Finite
  by_cases hne : S.Nonempty
  · obtain ⟨x, hx⟩ := hne
    by_cases hne2 : (S \ {x}).Nonempty
    · obtain ⟨y, hy, hyx⟩ := hne2
      have hsub : S ⊆ {x, y} := by
        intro z hz
        by_contra hnot
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
        have hdisj : ∀ u : ℕ → Bool,
            ¬ ((∃ m, ∀ j, u (m + j) = false) ∧ (∃ m, ∀ j, u (m + j) = true)) := by
          rintro u ⟨⟨m1, h1⟩, ⟨m2, h2⟩⟩
          have hf := h1 m2
          have ht := h2 m1
          rw [add_comm] at ht
          exact Bool.false_ne_true (hf.symm.trans ht)
        have h1 := cantorToIcc_eq_dichotomy (Ne.symm hyx) (hx.trans hy.symm)
        have h2 := cantorToIcc_eq_dichotomy (Ne.symm hnot.1) (hx.trans hz.symm)
        have h3 := cantorToIcc_eq_dichotomy (Ne.symm hnot.2) (hy.trans hz.symm)
        rcases h1 with ⟨hx0, hy1⟩ | ⟨hy0, hx1⟩
        · rcases h2 with ⟨_, hz1⟩ | ⟨_, hx1⟩
          · rcases h3 with ⟨hy0, _⟩ | ⟨hz0, _⟩
            · exact hdisj y ⟨hy0, hy1⟩
            · exact hdisj z ⟨hz0, hz1⟩
          · exact hdisj x ⟨hx0, hx1⟩
        · rcases h2 with ⟨hx0, _⟩ | ⟨hz0, _⟩
          · exact hdisj x ⟨hx0, hx1⟩
          · rcases h3 with ⟨_, hz1⟩ | ⟨_, hy1⟩
            · exact hdisj z ⟨hz0, hz1⟩
            · exact hdisj y ⟨hy0, hy1⟩
      exact (Set.finite_singleton y |>.insert x).subset hsub
    · have hsub : S ⊆ {x} := by
        intro z hz
        by_contra hzx
        exact hne2 ⟨z, hz, hzx⟩
      exact (Set.finite_singleton x).subset hsub
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.finite_empty

private def natVal : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then 2 ^ w.length else 0) + natVal w

private lemma natVal_lt (w : List Bool) : natVal w < 2 ^ w.length := by
  induction w with
  | nil => simp [natVal]
  | cons b w ih =>
    simp only [natVal, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

private lemma natVal_inj {w₁ w₂ : List Bool} (hlen : w₁.length = w₂.length)
    (hval : natVal w₁ = natVal w₂) : w₁ = w₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons b₁ w₁ ih =>
    cases w₂ with
    | nil => simp at hlen
    | cons b₂ w₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [natVal, hlen] at hval
      have h1 := natVal_lt w₁
      have h2 := natVal_lt w₂
      rw [hlen] at h1
      have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂
        · rfl
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hval; omega
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hval; omega
        · rfl
      subst hb
      have hw : natVal w₁ = natVal w₂ := by omega
      rw [ih hlen hw]

private def wordOfNat : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, k => decide (2 ^ n ≤ k) :: wordOfNat n (if 2 ^ n ≤ k then k - 2 ^ n else k)

private lemma wordOfNat_length (n k : ℕ) : (wordOfNat n k).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [wordOfNat, ih]

private lemma natVal_wordOfNat (n k : ℕ) (hk : k < 2 ^ n) : natVal (wordOfNat n k) = k := by
  induction n generalizing k with
  | zero =>
    simp only [pow_zero] at hk
    simp [wordOfNat, natVal]
    omega
  | succ n ih =>
    simp only [wordOfNat, natVal, wordOfNat_length]
    by_cases h : 2 ^ n ≤ k
    · have hk' : k - 2 ^ n < 2 ^ n := by
        rw [pow_succ'] at hk; omega
      simp only [h, decide_true, ite_true]
      rw [ih (k - 2 ^ n) hk']
      omega
    · have hk' : k < 2 ^ n := Nat.lt_of_not_ge h
      simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact ih k hk'

private lemma sum_wordOf_eq_natVal (x : ℕ → Bool) (n : ℕ) :
    ∑ i ∈ Finset.range n, (if x i then (1 : ℝ) else 0) * ((1 / 2 : ℝ) ^ (i + 1)) =
      (natVal (wordOf x n) : ℝ) / (2 : ℝ) ^ n := by
  induction n generalizing x with
  | zero => simp [wordOf, natVal]
  | succ n ih =>
    have hcons : wordOf x (n + 1) = x 0 :: wordOf (fun k => x (k + 1)) n := by
      apply List.ext_getElem
      · simp [wordOf]
      · intro i hi1 hi2
        cases i with
        | zero => simp [wordOf]
        | succ j => simp [wordOf]
    rw [Finset.sum_range_succ', hcons, natVal, wordOf_length]
    have hshift :
        ∑ k ∈ Finset.range n, (if x (k + 1) then (1 : ℝ) else 0) * (1 / 2 : ℝ) ^ (k + 1 + 1) =
        (1 / 2 : ℝ) *
          ∑ k ∈ Finset.range n, (if x (k + 1) then (1 : ℝ) else 0) * (1 / 2 : ℝ) ^ (k + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ]
      ring
    rw [hshift, ih (fun k => x (k + 1))]
    cases hx0 : x 0
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, zero_add, pow_succ]
      ring
    · simp only [↓reduceIte, one_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
      field_simp
      ring

private lemma cantorToIcc_bounds_of_mem_cyl {x : ℕ → Bool} {w : List Bool}
    (hx : x ∈ OMA.S_mo_180678_c2.cyl w) :
    (natVal w : ℝ) / (2 : ℝ) ^ w.length ≤ (OMA.S_mo_180678_c2.cantorToIcc x : ℝ) ∧
    (OMA.S_mo_180678_c2.cantorToIcc x : ℝ) ≤ ((natVal w : ℝ) + 1) / (2 : ℝ) ^ w.length := by
  have hw : wordOf x w.length = w := (mem_cyl_iff_wordOf x w).mp hx
  have hsplit := (summable_cantorTerm x).sum_add_tsum_nat_add w.length
  dsimp only [OMA.S_mo_180678_c2.cantorToIcc]
  rw [← hsplit, sum_wordOf_eq_natVal, hw]
  have htail_nn : 0 ≤ ∑' j : ℕ,
      (if x (j + w.length) then (1 : ℝ) else 0) * (1 / 2 : ℝ) ^ (j + w.length + 1) :=
    tsum_nonneg fun j => by split_ifs <;> positivity
  have htail_le : ∑' j : ℕ,
      (if x (j + w.length) then (1 : ℝ) else 0) * (1 / 2 : ℝ) ^ (j + w.length + 1) ≤
      (1 / 2 : ℝ) ^ w.length := by
    have hs1 : Summable fun j : ℕ =>
        (if x (j + w.length) then (1 : ℝ) else 0) * (1 / 2 : ℝ) ^ (j + w.length + 1) :=
      (summable_cantorTerm x).comp_injective (add_left_injective w.length)
    have hs2 : Summable fun j : ℕ => (1 / 2 : ℝ) ^ (j + w.length + 1) := by
      have h := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ((1 / 2 : ℝ) ^ (w.length + 1))
      refine h.congr fun j => ?_
      rw [← pow_add]; congr 1; omega
    have hgeom : ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + w.length + 1) = (1 / 2 : ℝ) ^ w.length := by
      simpa [add_comm, add_left_comm, add_assoc] using tsum_half_pow_shift w.length
    exact (hs1.tsum_le_tsum (fun j => by split_ifs <;> simp) hs2).trans_eq hgeom
  constructor
  · linarith
  · rw [add_div, one_div, ← one_div_pow]
    linarith

private lemma cantorMeasure_Iic_dyadic (n k : ℕ) (hk : k ≤ 2 ^ n) :
    OMA.S_mo_180678_c2.cantorMeasure
      ((fun x : ℕ → Bool => (OMA.S_mo_180678_c2.cantorToIcc x : ℝ)) ⁻¹'
        Set.Iic ((k : ℝ) / (2 : ℝ) ^ n)) =
    ENNReal.ofReal ((k : ℝ) / (2 : ℝ) ^ n) := by
  let f : (ℕ → Bool) → ℝ := fun x => (OMA.S_mo_180678_c2.cantorToIcc x : ℝ)
  let q : ℝ := (k : ℝ) / (2 : ℝ) ^ n
  let U : Set (ℕ → Bool) := ⋃ j ∈ Finset.range k, OMA.S_mo_180678_c2.cyl (wordOfNat n j)
  have hsub1 : f ⁻¹' Set.Iio q ⊆ U := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_Iio, f, q] at hx
    let w := wordOf x n
    have hbounds := cantorToIcc_bounds_of_mem_cyl (mem_cyl_wordOf x n)
    rw [wordOf_length] at hbounds
    have hlt : (natVal w : ℝ) < (k : ℝ) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      exact (div_lt_div_iff_of_pos_right hpos).mp (lt_of_le_of_lt hbounds.1 hx)
    have hjk : natVal w < k := by exact_mod_cast hlt
    have hw_eq : wordOfNat n (natVal w) = w := by
      apply natVal_inj
      · rw [wordOfNat_length, wordOf_length]
      · exact natVal_wordOfNat n (natVal w) (lt_of_lt_of_le hjk hk)
    refine Set.mem_biUnion (Finset.mem_range.mpr hjk) ?_
    rw [hw_eq]
    exact mem_cyl_wordOf x n
  have hsub2 : U ⊆ f ⁻¹' Set.Iic q := by
    intro x hx
    simp only [U, Set.mem_iUnion, Finset.mem_range, exists_prop] at hx
    obtain ⟨j, hjk, hxj⟩ := hx
    have hbounds := cantorToIcc_bounds_of_mem_cyl hxj
    rw [wordOfNat_length, natVal_wordOfNat n j (lt_of_lt_of_le hjk hk)] at hbounds
    have hj1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hjk
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    exact hbounds.2.trans (div_le_div_of_nonneg_right hj1 hpos.le)
  have hdisj : Set.PairwiseDisjoint (Finset.range k : Set ℕ)
      (fun j => OMA.S_mo_180678_c2.cyl (wordOfNat n j)) := by
    intro j₁ hj₁ j₂ hj₂ hne
    show Disjoint _ _
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rw [mem_cyl_iff_wordOf, wordOfNat_length] at hx₁ hx₂
    have heq : wordOfNat n j₁ = wordOfNat n j₂ := hx₁.symm.trans hx₂
    have hval := congrArg natVal heq
    rw [natVal_wordOfNat n j₁ (lt_of_lt_of_le (Finset.mem_range.mp hj₁) hk),
      natVal_wordOfNat n j₂ (lt_of_lt_of_le (Finset.mem_range.mp hj₂) hk)] at hval
    exact hne hval
  have hU_meas : OMA.S_mo_180678_c2.cantorMeasure U = ENNReal.ofReal q := by
    rw [measure_biUnion_finset hdisj (fun j _ => (isOpen_cyl _).measurableSet)]
    have hterm : ∀ j ∈ Finset.range k,
        OMA.S_mo_180678_c2.cantorMeasure (OMA.S_mo_180678_c2.cyl (wordOfNat n j)) =
          ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
      intro j _
      rw [cantorMeasure_cyl, wordOfNat_length]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
    congr 1
    dsimp only [q]
    rw [one_div_pow, mul_one_div]
  have hnull : OMA.S_mo_180678_c2.cantorMeasure (f ⁻¹' {q}) = 0 := by
    have hfin := cantorToIcc_preimage_singleton_finite q
    have hunion : f ⁻¹' {q} = ⋃ x ∈ hfin.toFinset, ({x} : Set (ℕ → Bool)) := by
      ext x; simp [f]
    rw [hunion]
    exact measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr fun x _ =>
      cantorMeasure_singleton x
  have hIic_eq : f ⁻¹' Set.Iic q = f ⁻¹' Set.Iio q ∪ f ⁻¹' {q} := by
    ext x
    simp [le_iff_lt_or_eq]
  have hle1 : OMA.S_mo_180678_c2.cantorMeasure U ≤
      OMA.S_mo_180678_c2.cantorMeasure (f ⁻¹' Set.Iic q) := measure_mono hsub2
  have hle2 : OMA.S_mo_180678_c2.cantorMeasure (f ⁻¹' Set.Iic q) ≤
      OMA.S_mo_180678_c2.cantorMeasure U := by
    calc OMA.S_mo_180678_c2.cantorMeasure (f ⁻¹' Set.Iic q)
        ≤ OMA.S_mo_180678_c2.cantorMeasure (f ⁻¹' Set.Iio q) +
          OMA.S_mo_180678_c2.cantorMeasure (f ⁻¹' {q}) := by
            rw [hIic_eq]; exact measure_union_le _ _
      _ = OMA.S_mo_180678_c2.cantorMeasure (f ⁻¹' Set.Iio q) := by rw [hnull, add_zero]
      _ ≤ OMA.S_mo_180678_c2.cantorMeasure U := measure_mono hsub1
  exact le_antisymm (hle2.trans_eq hU_meas) (hU_meas.symm.trans_le hle1)

private lemma cantorMeasure_map_cantorToIcc :
    OMA.S_mo_180678_c2.cantorMeasure.map
        (fun x : ℕ → Bool => (OMA.S_mo_180678_c2.cantorToIcc x : ℝ)) =
      volume.restrict (Set.Icc (0 : ℝ) 1) := by
  have _ : IsProbabilityMeasure OMA.S_mo_180678_c2.cantorMeasure :=
    isProbabilityMeasure_cantorMeasure
  let f : (ℕ → Bool) → ℝ := fun x => (OMA.S_mo_180678_c2.cantorToIcc x : ℝ)
  have hfm : Measurable f := continuous_cantorToIcc_val.measurable
  have _ : IsFiniteMeasure (OMA.S_mo_180678_c2.cantorMeasure.map f) :=
    Measure.isFiniteMeasure_map _ f
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply hfm measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  by_cases ht0 : t < 0
  · have h1 : f ⁻¹' Set.Iic t = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le ht0 (OMA.S_mo_180678_c2.cantorToIcc x).2.1
    have h2 : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and]; intro h _; linarith
    rw [h1, h2, measure_empty, measure_empty]
  · push Not at ht0
    by_cases ht1 : 1 ≤ t
    · have h1 : f ⁻¹' Set.Iic t = Set.univ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
        exact (OMA.S_mo_180678_c2.cantorToIcc x).2.2.trans ht1
      have h2 : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 :=
        Set.inter_eq_right.mpr fun y hy => hy.2.trans ht1
      rw [h1, h2, measure_univ, Real.volume_Icc]
      norm_num
    · push Not at ht1
      have h2 : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) t := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        constructor
        · rintro ⟨hyt, hy0, _⟩; exact ⟨hy0, hyt⟩
        · rintro ⟨hy0, hyt⟩; exact ⟨hyt, hy0, hyt.trans ht1.le⟩
      rw [h2, Real.volume_Icc, sub_zero]
      let k : ℕ → ℕ := fun n => Nat.floor (t * (2 : ℝ) ^ n)
      have hk_lt : ∀ n : ℕ, k n < 2 ^ n := by
        intro n
        have hlt : t * (2 : ℝ) ^ n < ((2 ^ n : ℕ) : ℝ) := by
          push_cast; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
        exact (Nat.floor_lt (by positivity)).mpr hlt
      have hlo : ∀ n : ℕ, ENNReal.ofReal ((k n : ℝ) / (2 : ℝ) ^ n) ≤
          OMA.S_mo_180678_c2.cantorMeasure (f ⁻¹' Set.Iic t) := by
        intro n
        rw [← cantorMeasure_Iic_dyadic n (k n) (hk_lt n).le]
        refine measure_mono (Set.preimage_mono (Set.Iic_subset_Iic.mpr ?_))
        rw [div_le_iff₀ (by positivity)]
        exact Nat.floor_le (by positivity)
      have hhi : ∀ n : ℕ,
          OMA.S_mo_180678_c2.cantorMeasure (f ⁻¹' Set.Iic t) ≤
            ENNReal.ofReal ((((k n + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ n) := by
        intro n
        rw [← cantorMeasure_Iic_dyadic n (k n + 1) (hk_lt n)]
        refine measure_mono (Set.preimage_mono (Set.Iic_subset_Iic.mpr ?_))
        rw [le_div_iff₀ (by positivity)]
        push_cast
        exact (Nat.lt_floor_add_one (t * (2 : ℝ) ^ n)).le
      have hgap : ∀ n : ℕ,
          t - (1 / 2 : ℝ) ^ n ≤ (k n : ℝ) / (2 : ℝ) ^ n ∧
          (((k n + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ n ≤ t + (1 / 2 : ℝ) ^ n := by
        intro n
        have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have h1 : t * (2 : ℝ) ^ n - 1 ≤ (k n : ℝ) := by
          linarith [Nat.lt_floor_add_one (t * (2 : ℝ) ^ n)]
        have h2 : (k n : ℝ) ≤ t * (2 : ℝ) ^ n := Nat.floor_le (by positivity)
        constructor
        · rw [le_div_iff₀ hpos, sub_mul, one_div, inv_pow, inv_mul_cancel₀ hpos.ne']
          exact h1
        · rw [div_le_iff₀ hpos, add_mul, one_div, inv_pow, inv_mul_cancel₀ hpos.ne']
          push_cast; linarith
      have htend_lo : Tendsto (fun n : ℕ => ENNReal.ofReal (t - (1 / 2 : ℝ) ^ n))
          atTop (nhds (ENNReal.ofReal t)) := by
        have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (by simpa using tendsto_const_nhds.sub h0)
      have htend_hi : Tendsto (fun n : ℕ => ENNReal.ofReal (t + (1 / 2 : ℝ) ^ n))
          atTop (nhds (ENNReal.ofReal t)) := by
        have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (by simpa using tendsto_const_nhds.add h0)
      apply le_antisymm
      · exact ge_of_tendsto' htend_hi fun n =>
          (hhi n).trans (ENNReal.ofReal_le_ofReal (hgap n).2)
      · exact le_of_tendsto' htend_lo fun n =>
          (ENNReal.ofReal_le_ofReal (hgap n).1).trans (hlo n)

private lemma surjective_cantorToIcc :
    Function.Surjective OMA.S_mo_180678_c2.cantorToIcc := by
  intro ⟨y, hy0, hy1⟩
  have hclosed : IsClosed (Set.range fun x : ℕ → Bool => (OMA.S_mo_180678_c2.cantorToIcc x : ℝ)) :=
    (isCompact_univ.image continuous_cantorToIcc_val).isClosed |> fun h => by
      simpa [Set.image_univ] using h
  suffices hmem : y ∈ Set.range fun x : ℕ → Bool => (OMA.S_mo_180678_c2.cantorToIcc x : ℝ) by
    obtain ⟨x, hx⟩ := hmem
    exact ⟨x, Subtype.ext hx⟩
  by_cases hy_eq1 : y = 1
  · refine ⟨fun _ => true, ?_⟩
    subst hy_eq1
    dsimp only [OMA.S_mo_180678_c2.cantorToIcc]
    simpa using tsum_half_pow_shift 0
  · have hylt : y < 1 := lt_of_le_of_ne hy1 hy_eq1
    let seq : ℕ → ℝ := fun n => ((Nat.floor (y * (2 : ℝ) ^ n) : ℕ) : ℝ) / (2 : ℝ) ^ n
    have hseq_mem : ∀ n : ℕ,
        seq n ∈ Set.range fun x : ℕ → Bool => (OMA.S_mo_180678_c2.cantorToIcc x : ℝ) := by
      intro n
      let k := Nat.floor (y * (2 : ℝ) ^ n)
      have hk : k < 2 ^ n := by
        have hlt : y * (2 : ℝ) ^ n < ((2 ^ n : ℕ) : ℝ) := by
          push_cast; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
        exact (Nat.floor_lt (by positivity)).mpr hlt
      let w := wordOfNat n k
      let x : ℕ → Bool := fun i => if h : i < n then w.get ⟨i, by rw [wordOfNat_length]; exact h⟩ else false
      refine ⟨x, ?_⟩
      have hsplit := (summable_cantorTerm x).sum_add_tsum_nat_add n
      have htail0 : ∑' j : ℕ,
          (if x (j + n) then (1 : ℝ) else 0) * (1 / 2 : ℝ) ^ (j + n + 1) = 0 := by
        have hfun : ∀ j : ℕ,
            (if x (j + n) then (1 : ℝ) else 0) * (1 / 2 : ℝ) ^ (j + n + 1) = 0 := by
          intro j
          have hnot : ¬ j + n < n := by omega
          simp [x, hnot]
        simp only [hfun, tsum_zero]
      have hw : wordOf x n = w := by
        apply List.ext_getElem
        · rw [wordOf_length, wordOfNat_length]
        · intro i hi1 hi2
          have hin : i < n := by rw [wordOf_length] at hi1; exact hi1
          simp only [wordOf, List.getElem_ofFn, x, hin, ↓reduceDIte, List.get_eq_getElem]
      dsimp only [OMA.S_mo_180678_c2.cantorToIcc]
      rw [← hsplit, htail0, add_zero, sum_wordOf_eq_natVal, hw, natVal_wordOfNat n k hk]
    have hseq_tend : Tendsto seq atTop (nhds y) := by
      have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using tendsto_const_nhds.sub h0) tendsto_const_nhds ?_ ?_
      · intro n
        have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        dsimp only [seq]
        rw [le_div_iff₀ hpos, sub_mul, inv_mul_cancel₀ hpos.ne']
        linarith [Nat.lt_floor_add_one (y * (2 : ℝ) ^ n)]
      · intro n
        have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        dsimp only [seq]
        rw [div_le_iff₀ hpos]
        exact Nat.floor_le (by positivity)
    exact hclosed.mem_of_tendsto hseq_tend (Eventually.of_forall hseq_mem)

/-! ### Part 3B: Mandelbrot-Lyons `p = 3/4` fractal percolation on `2^omega` and `[0, 1]` -/

private noncomputable def percBool : Measure Bool :=
  (1 / 4 : ENNReal) • Measure.dirac false + (3 / 4 : ENNReal) • Measure.dirac true

private lemma isProbabilityMeasure_percBool : IsProbabilityMeasure percBool := by
  refine ⟨?_⟩
  simp only [percBool, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.add_div, show (1 : ENNReal) + 3 = 4 by norm_num,
    ENNReal.div_self (by norm_num) (by norm_num)]

private lemma percBool_true : percBool {true} = ENNReal.ofReal (3 / 4 : ℝ) := by
  simp only [percBool, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (MeasurableSet.singleton true)]
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

private lemma percBool_false : percBool {false} = ENNReal.ofReal (1 / 4 : ℝ) := by
  simp only [percBool, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (MeasurableSet.singleton false)]
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

private lemma measurableSet_eval_eq {ι : Type*} (i : ι) (b : Bool) :
    MeasurableSet {f : ι → Bool | f i = b} := by
  have h : {f : ι → Bool | f i = b} = (fun f : ι → Bool => f i) ⁻¹' {b} := by
    ext f; simp
  rw [h]
  exact (measurable_pi_apply i) (MeasurableSet.singleton b)

private noncomputable def percP : Measure (List Bool → Bool) :=
  Measure.infinitePi (fun _ : List Bool => percBool)

private lemma isProbabilityMeasure_percP : IsProbabilityMeasure percP := by
  have _ : IsProbabilityMeasure percBool := isProbabilityMeasure_percBool
  dsimp only [percP]
  infer_instance

private lemma percP_map_inj {ι : Type*} (f : ι → List Bool) (hf : Function.Injective f) :
    percP.map (fun ξ i => ξ (f i)) = Measure.infinitePi (fun _ : ι => percBool) := by
  have _ : IsProbabilityMeasure percBool := isProbabilityMeasure_percBool
  exact Measure.map_infinitePi_infinitePi_of_inj hf

private lemma percP_indep_blocks {α : Type*} [Fintype α] {κ : α → Type*}
    (f : (a : α) → κ a → List Bool)
    (hf : Function.Injective (fun p : (a : α) × κ a => f p.1 p.2))
    (A : (a : α) → Set (κ a → Bool)) (hA : ∀ a, MeasurableSet (A a)) :
    percP (⋂ a : α, {ξ : List Bool → Bool | (fun j => ξ (f a j)) ∈ A a}) =
      ∏ a : α, (Measure.infinitePi (fun _ : κ a => percBool)) (A a) := by
  have _ : IsProbabilityMeasure percBool := isProbabilityMeasure_percBool
  let g1 : (List Bool → Bool) → ((a : α) × κ a → Bool) := fun ξ p => ξ (f p.1 p.2)
  let g2 : ((a : α) × κ a → Bool) → ((a : α) → (κ a → Bool)) :=
    MeasurableEquiv.piCurry (fun _ _ => Bool)
  have hg1 : Measurable g1 :=
    measurable_pi_lambda _ fun p => measurable_pi_apply (f p.1 p.2)
  have hg2 : Measurable g2 := (MeasurableEquiv.piCurry (fun _ _ => Bool)).measurable
  have hmap : percP.map (g2 ∘ g1) =
      Measure.infinitePi (fun a : α => Measure.infinitePi (fun _ : κ a => percBool)) := by
    rw [← Measure.map_map hg2 hg1, percP_map_inj _ hf]
    exact Measure.infinitePi_map_piCurry (fun _ _ => percBool)
  have hset : (g2 ∘ g1) ⁻¹' ((Finset.univ : Finset α) : Set α).pi A =
      ⋂ a : α, {ξ : List Bool → Bool | (fun j => ξ (f a j)) ∈ A a} := by
    ext ξ
    simp only [Set.mem_preimage, Set.mem_pi, Finset.coe_univ, Set.mem_univ, forall_true_left,
      Set.mem_iInter, Set.mem_ofPred_eq, Function.comp_apply, g2, g1]
    rfl
  rw [← hset, ← Measure.map_apply (hg2.comp hg1)
    (MeasurableSet.pi (Finset.countable_toSet _) fun a _ => hA a), hmap,
    Measure.infinitePi_pi _ (fun a _ => hA a)]

private def percSet (ξ : List Bool → Bool) : Set (ℕ → Bool) :=
  {x : ℕ → Bool | ∀ n : ℕ, ξ (wordOf x (n + 1)) = true}

private lemma isClosed_percSet (ξ : List Bool → Bool) : IsClosed (percSet ξ) := by
  have heq : percSet ξ = ⋂ n : ℕ, {x : ℕ → Bool | ξ (wordOf x (n + 1)) = true} := by
    ext x; simp [percSet]
  rw [heq]
  refine isClosed_iInter fun n => ?_
  have hcont : Continuous (fun x : ℕ → Bool => ξ (wordOf x (n + 1))) := by
    have hword : Continuous (fun x : ℕ → Bool => wordOf x (n + 1)) := by
      rw [continuous_discrete_rng]
      intro w
      by_cases hlen : w.length = n + 1
      · have hpre : (fun x : ℕ → Bool => wordOf x (n + 1)) ⁻¹' {w} = OMA.S_mo_180678_c2.cyl w := by
          ext x
          simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_cyl_iff_wordOf, hlen]
        rw [hpre]
        exact isOpen_cyl w
      · have hpre : (fun x : ℕ → Bool => wordOf x (n + 1)) ⁻¹' {w} = ∅ := by
          ext x
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          intro h
          exact hlen ((congrArg List.length h).symm.trans (wordOf_length x (n + 1)))
        rw [hpre]
        exact isOpen_empty
    exact continuous_of_discreteTopology.comp hword
  exact (isClosed_discrete {true}).preimage hcont

private def percCompact (ξ : List Bool → Bool) : Compacts (ℕ → Bool) :=
  ⟨percSet ξ, (isClosed_percSet ξ).isCompact⟩

private def allOpen (ξ : List Bool → Bool) (w : List Bool) : Prop :=
  ∀ k : Fin w.length, ξ (w.take (k.1 + 1)) = true

private lemma percSet_inter_cyl_nonempty_iff (ξ : List Bool → Bool) (w : List Bool) :
    (percSet ξ ∩ OMA.S_mo_180678_c2.cyl w).Nonempty ↔
      ∀ N : ℕ, ∃ v : List Bool, v.length = w.length + N ∧ v.take w.length = w ∧ allOpen ξ v := by
  constructor
  · rintro ⟨x, hxP, hxw⟩ N
    refine ⟨wordOf x (w.length + N), wordOf_length x _, ?_, ?_⟩
    · rw [wordOf_take x (Nat.le_add_right _ _)]
      exact (mem_cyl_iff_wordOf x w).mp hxw
    · intro ⟨k, hk⟩
      rw [wordOf_length] at hk
      rw [wordOf_take x hk]
      exact hxP k
  · intro hall
    let C : ℕ → Set (ℕ → Bool) := fun N =>
      OMA.S_mo_180678_c2.cyl w ∩ {x : ℕ → Bool | allOpen ξ (wordOf x (w.length + N))}
    have hclosed : ∀ N : ℕ, IsClosed (C N) := by
      intro N
      have h2 : {x : ℕ → Bool | allOpen ξ (wordOf x (w.length + N))} =
          ⋂ k : Fin (w.length + N), {x : ℕ → Bool | ξ (wordOf x (k.1 + 1)) = true} := by
        ext x
        simp only [allOpen, Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · intro h ⟨k, hk⟩
          have h1 := h ⟨k, by rw [wordOf_length]; exact hk⟩
          rwa [wordOf_take x hk] at h1
        · intro h ⟨k, hk⟩
          rw [wordOf_length] at hk
          rw [wordOf_take x hk]
          exact h ⟨k, hk⟩
      refine (isClopen_cyl w).isClosed.inter ?_
      rw [h2]
      refine isClosed_iInter fun k => ?_
      have hword : Continuous (fun x : ℕ → Bool => wordOf x (k.1 + 1)) := by
        rw [continuous_discrete_rng]
        intro u
        by_cases hlen : u.length = k.1 + 1
        · have : (fun x : ℕ → Bool => wordOf x (k.1 + 1)) ⁻¹' {u} = OMA.S_mo_180678_c2.cyl u := by
            ext x; simp [mem_cyl_iff_wordOf, hlen]
          rw [this]; exact isOpen_cyl u
        · have : (fun x : ℕ → Bool => wordOf x (k.1 + 1)) ⁻¹' {u} = ∅ := by
            ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
              iff_false]
            intro h; exact hlen ((congrArg List.length h).symm.trans (wordOf_length x _))
          rw [this]; exact isOpen_empty
      exact (isClosed_discrete {true}).preimage (continuous_of_discreteTopology.comp hword)
    have hanti : Antitone C := by
      intro N₁ N₂ hN x ⟨hxw, hxopen⟩
      refine ⟨hxw, fun ⟨k, hk⟩ => ?_⟩
      rw [wordOf_length] at hk
      rw [wordOf_take x (Nat.succ_le_of_lt hk)]
      have hk2 : k < w.length + N₂ := Nat.lt_of_lt_of_le hk (Nat.add_le_add_left hN _)
      have h1 := hxopen ⟨k, by rw [wordOf_length]; exact hk2⟩
      rwa [wordOf_take x (Nat.succ_le_of_lt hk2)] at h1
    have hne : ∀ N : ℕ, (C N).Nonempty := by
      intro N
      obtain ⟨v, hvlen, hvtake, hvopen⟩ := hall N
      let x : ℕ → Bool := fun i => if h : i < v.length then v.get ⟨i, h⟩ else false
      have hxword : wordOf x (w.length + N) = v := by
        apply List.ext_getElem
        · rw [wordOf_length, hvlen]
        · intro i hi1 hi2
          have hiv : i < v.length := hi2
          simp [wordOf, x, hiv, List.get_eq_getElem]
      refine ⟨x, ?_, ?_⟩
      · rw [mem_cyl_iff_wordOf, ← wordOf_take x (Nat.le_add_right w.length N), hxword, hvtake]
      · simp only [Set.mem_ofPred_eq, hxword]
        exact hvopen
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      C (fun N => hanti (Nat.le_succ N)) hne (hclosed 0).isCompact hclosed
    refine ⟨x, ?_, (Set.mem_iInter.mp hx 0).1⟩
    intro n
    have hmem := (Set.mem_iInter.mp hx (n + 1)).2
    simp only [Set.mem_ofPred_eq] at hmem
    have hk : n < (wordOf x (w.length + (n + 1))).length := by
      rw [wordOf_length]; omega
    have h1 := hmem ⟨n, hk⟩
    rwa [wordOf_take x (by omega : n + 1 ≤ w.length + (n + 1))] at h1

private lemma measurableSet_perc_hit_cyl (w : List Bool) :
    MeasurableSet {ξ : List Bool → Bool | (percSet ξ ∩ OMA.S_mo_180678_c2.cyl w).Nonempty} := by
  have heq : {ξ : List Bool → Bool | (percSet ξ ∩ OMA.S_mo_180678_c2.cyl w).Nonempty} =
      ⋂ N : ℕ, ⋃ v : List Bool,
        ⋃ (_ : v.length = w.length + N ∧ v.take w.length = w),
          ⋂ k : Fin v.length, {ξ : List Bool → Bool | ξ (v.take (k.1 + 1)) = true} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, percSet_inter_cyl_nonempty_iff, Set.mem_iInter,
      Set.mem_iUnion, exists_prop, allOpen]
    constructor
    · intro h N
      obtain ⟨v, h1, h2, h3⟩ := h N
      exact ⟨v, ⟨h1, h2⟩, h3⟩
    · intro h N
      obtain ⟨v, ⟨h1, h2⟩, h3⟩ := h N
      exact ⟨v, h1, h2, h3⟩
  rw [heq]
  refine MeasurableSet.iInter fun N => MeasurableSet.iUnion fun v =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun k => ?_
  exact measurableSet_eval_eq (v.take (k.1 + 1)) true

private lemma measurableSet_perc_subset_biUnion_cyl (u : Finset (List Bool)) :
    MeasurableSet {ξ : List Bool → Bool | percSet ξ ⊆ ⋃ w ∈ u, OMA.S_mo_180678_c2.cyl w} := by
  let M : ℕ := u.sup List.length
  let bad : Set (List Bool) := {v : List Bool | v.length = M ∧ ∀ w ∈ u, v.take w.length ≠ w}
  have heq : {ξ : List Bool → Bool | percSet ξ ⊆ ⋃ w ∈ u, OMA.S_mo_180678_c2.cyl w} =
      ⋂ v : List Bool, ⋂ (_ : v ∈ bad),
        {ξ : List Bool → Bool | (percSet ξ ∩ OMA.S_mo_180678_c2.cyl v).Nonempty}ᶜ := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, Set.not_nonempty_iff_eq_empty]
    constructor
    · intro hsub v hv
      by_contra hne
      obtain ⟨x, hxP, hxv⟩ := Set.nonempty_iff_ne_empty.mpr hne
      obtain ⟨w, hwu, hxw⟩ := Set.mem_iUnion₂.mp (hsub hxP)
      have hle : w.length ≤ M := Finset.le_sup (f := List.length) hwu
      have h1 : wordOf x M = v := by
        rw [← hv.1]; exact (mem_cyl_iff_wordOf x v).mp hxv
      have h2 : v.take w.length = w := by
        rw [← h1, wordOf_take x hle]
        exact (mem_cyl_iff_wordOf x w).mp hxw
      exact hv.2 w hwu h2
    · intro hbad x hxP
      let v := wordOf x M
      have hvlen : v.length = M := wordOf_length x M
      by_contra hnot
      have hvbad : v ∈ bad := by
        refine ⟨hvlen, fun w hwu htake => hnot (Set.mem_biUnion hwu ?_)⟩
        rw [mem_cyl_iff_wordOf]
        have hle : w.length ≤ M := Finset.le_sup (f := List.length) hwu
        rw [← wordOf_take x hle]
        exact htake
      have hempty := hbad v hvbad
      have hmem : x ∈ percSet ξ ∩ OMA.S_mo_180678_c2.cyl v := ⟨hxP, mem_cyl_wordOf x M⟩
      rw [hempty] at hmem
      exact hmem
  rw [heq]
  exact MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ =>
    (measurableSet_perc_hit_cyl v).compl

private lemma measurable_percCompact :
    letI : MeasurableSpace (Compacts (ℕ → Bool)) := borel (Compacts (ℕ → Bool))
    Measurable percCompact := by
  let _ : MeasurableSpace (Compacts (ℕ → Bool)) := borel (Compacts (ℕ → Bool))
  refine measurable_generateFrom fun V hVo => ?_
  have hB := isTopologicalBasis_cyl.compacts
  obtain ⟨S, hSB, rfl⟩ := hB.open_eq_sUnion hVo
  have hBcount :
      ((fun u : Set (Set (ℕ → Bool)) =>
          {K : Compacts (ℕ → Bool) | (K : Set (ℕ → Bool)) ⊆ ⋃₀ u ∧
            ∀ U ∈ u, ((K : Set (ℕ → Bool)) ∩ U).Nonempty}) ''
        {u | u.Finite ∧ u ⊆ Set.range OMA.S_mo_180678_c2.cyl}).Countable :=
    (Set.countable_ofPred_finite_subset (Set.countable_range OMA.S_mo_180678_c2.cyl)).image _
  have hScount : S.Countable := hBcount.mono hSB
  rw [Set.preimage_sUnion]
  refine MeasurableSet.biUnion hScount fun B hBS => ?_
  obtain ⟨u, ⟨hufin, husub⟩, rfl⟩ := hSB hBS
  classical
  have hex : ∀ U : u, ∃ w : List Bool, OMA.S_mo_180678_c2.cyl w = U.1 :=
    fun U => husub U.2
  choose fw hfw using hex
  have _ : Fintype u := hufin.fintype
  let uw : Finset (List Bool) := Finset.univ.image fw
  have hsUnion : ⋃₀ u = ⋃ w ∈ uw, OMA.S_mo_180678_c2.cyl w := by
    ext x
    simp only [Set.mem_sUnion, Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and,
      exists_prop, uw]
    constructor
    · rintro ⟨U, hUu, hxU⟩
      refine ⟨fw ⟨U, hUu⟩, ⟨⟨U, hUu⟩, rfl⟩, ?_⟩
      rwa [hfw ⟨U, hUu⟩]
    · rintro ⟨w, ⟨⟨U, hUu⟩, rfl⟩, hxw⟩
      refine ⟨U, hUu, ?_⟩
      rwa [hfw ⟨U, hUu⟩] at hxw
  have hpre : percCompact ⁻¹'
      {K : Compacts (ℕ → Bool) | (K : Set (ℕ → Bool)) ⊆ ⋃₀ u ∧
        ∀ U ∈ u, ((K : Set (ℕ → Bool)) ∩ U).Nonempty} =
      {ξ : List Bool → Bool | percSet ξ ⊆ ⋃ w ∈ uw, OMA.S_mo_180678_c2.cyl w} ∩
      ⋂ w ∈ uw, {ξ : List Bool → Bool | (percSet ξ ∩ OMA.S_mo_180678_c2.cyl w).Nonempty} := by
    ext ξ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, percCompact, Compacts.coe_mk, hsUnion,
      Set.mem_inter_iff, Set.mem_iInter, uw, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun w ⟨⟨U, hUu⟩, hw⟩ => ?_⟩
      rw [← hw, hfw ⟨U, hUu⟩]
      exact h2 U hUu
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun U hUu => ?_⟩
      have := h2 (fw ⟨U, hUu⟩) ⟨⟨U, hUu⟩, rfl⟩
      rwa [hfw ⟨U, hUu⟩] at this
  rw [hpre]
  exact (measurableSet_perc_subset_biUnion_cyl uw).inter
    (Finset.measurableSet_biInter uw fun w _ => measurableSet_perc_hit_cyl w)

/-! #### Exact survival probability `8/9` via finite-horizon recursion -/

private def branchSurvN : ℕ → Set (List Bool → Bool)
  | 0 => {ξ : List Bool → Bool | ξ [] = true}
  | N + 1 =>
      {ξ : List Bool → Bool | ξ [] = true} ∩
        ({ξ : List Bool → Bool | (fun v => ξ (false :: v)) ∈ branchSurvN N} ∪
         {ξ : List Bool → Bool | (fun v => ξ (true :: v)) ∈ branchSurvN N})

private def branchSurv : Set (List Bool → Bool) :=
  {ξ : List Bool → Bool | ξ [] = true ∧ (percSet ξ).Nonempty}

private lemma measurableSet_branchSurvN (N : ℕ) : MeasurableSet (branchSurvN N) := by
  induction N with
  | zero => exact measurableSet_eval_eq ([] : List Bool) true
  | succ N ih =>
    have h0 : MeasurableSet {ξ : List Bool → Bool | ξ [] = true} :=
      measurableSet_eval_eq ([] : List Bool) true
    have hf : Measurable (fun ξ : List Bool → Bool => fun v => ξ (false :: v)) :=
      measurable_pi_lambda _ fun v => measurable_pi_apply (false :: v)
    have ht : Measurable (fun ξ : List Bool → Bool => fun v => ξ (true :: v)) :=
      measurable_pi_lambda _ fun v => measurable_pi_apply (true :: v)
    exact h0.inter ((hf ih).union (ht ih))

private lemma antitone_branchSurvN : Antitone branchSurvN := by
  refine antitone_nat_of_succ_le fun N => ?_
  induction N with
  | zero => exact Set.inter_subset_left
  | succ N ih =>
    intro ξ ⟨h0, h1⟩
    refine ⟨h0, ?_⟩
    rcases h1 with hL | hR
    · exact Or.inl (ih hL)
    · exact Or.inr (ih hR)

private lemma mem_branchSurvN_iff (N : ℕ) (ξ : List Bool → Bool) :
    ξ ∈ branchSurvN N ↔
      ∃ v : List Bool, v.length = N ∧ ∀ k : Fin (N + 1), ξ (v.take k.1) = true := by
  induction N generalizing ξ with
  | zero =>
    simp only [branchSurvN, Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨[], rfl, fun k => ?_⟩
      have hk : k.1 = 0 := by omega
      simpa [hk] using h
    · rintro ⟨v, _, hv⟩
      simpa using hv ⟨0, Nat.zero_lt_one⟩
  | succ N ih =>
    simp only [branchSurvN, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union, ih]
    constructor
    · rintro ⟨h0, ⟨v, hvlen, hv⟩ | ⟨v, hvlen, hv⟩⟩
      · refine ⟨false :: v, by simp [hvlen], fun ⟨k, hk⟩ => ?_⟩
        cases k with
        | zero => simpa using h0
        | succ j => exact hv ⟨j, by omega⟩
      · refine ⟨true :: v, by simp [hvlen], fun ⟨k, hk⟩ => ?_⟩
        cases k with
        | zero => simpa using h0
        | succ j => exact hv ⟨j, by omega⟩
    · rintro ⟨v, hvlen, hv⟩
      cases v with
      | nil => simp at hvlen
      | cons b v =>
        simp only [List.length_cons, Nat.succ.injEq] at hvlen
        refine ⟨by simpa using hv ⟨0, Nat.zero_lt_succ _⟩, ?_⟩
        cases b
        · exact Or.inl ⟨v, hvlen, fun ⟨j, hj⟩ => hv ⟨j + 1, by omega⟩⟩
        · exact Or.inr ⟨v, hvlen, fun ⟨j, hj⟩ => hv ⟨j + 1, by omega⟩⟩

private lemma branchSurv_eq_iInter : branchSurv = ⋂ N : ℕ, branchSurvN N := by
  ext ξ
  simp only [branchSurv, Set.mem_ofPred_eq, Set.mem_iInter, mem_branchSurvN_iff]
  constructor
  · rintro ⟨h0, ⟨x, hx⟩⟩ N
    refine ⟨wordOf x N, wordOf_length x N, fun ⟨k, hk⟩ => ?_⟩
    cases k with
    | zero => simpa using h0
    | succ j =>
      rw [wordOf_take x (by omega : j + 1 ≤ N)]
      exact hx j
  · intro hall
    refine ⟨?_, ?_⟩
    · obtain ⟨v, _, hv⟩ := hall 0
      simpa using hv ⟨0, Nat.zero_lt_one⟩
    · have hcyl : percSet ξ = percSet ξ ∩ OMA.S_mo_180678_c2.cyl [] := by
        ext x; simp [OMA.S_mo_180678_c2.cyl]
      rw [hcyl, percSet_inter_cyl_nonempty_iff]
      intro N
      obtain ⟨v, hvlen, hv⟩ := hall N
      refine ⟨v, by simpa using hvlen, by simp, fun ⟨k, hk⟩ => ?_⟩
      exact hv ⟨k + 1, by omega⟩

private lemma measurableSet_branchSurv : MeasurableSet branchSurv := by
  rw [branchSurv_eq_iInter]
  exact MeasurableSet.iInter measurableSet_branchSurvN

private lemma percP_branchSurv_indep_children {A B : Set (List Bool → Bool)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    percP ({ξ : List Bool → Bool | (fun v => ξ (false :: v)) ∈ A} ∩
           {ξ : List Bool → Bool | (fun v => ξ (true :: v)) ∈ B}) =
      percP A * percP B := by
  let f : Bool → List Bool → List Bool := fun b v => b :: v
  have hf : Function.Injective (fun p : (_ : Bool) × List Bool => f p.1 p.2) := by
    rintro ⟨b₁, v₁⟩ ⟨b₂, v₂⟩ h
    simp only [f, List.cons.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  let S : Bool → Set (List Bool → Bool) := fun b => if b then B else A
  have hS : ∀ b, MeasurableSet (S b) := fun b => by cases b <;> assumption
  have hinter : (⋂ b : Bool, {ξ : List Bool → Bool | (fun v => ξ (f b v)) ∈ S b}) =
      {ξ : List Bool → Bool | (fun v => ξ (false :: v)) ∈ A} ∩
      {ξ : List Bool → Bool | (fun v => ξ (true :: v)) ∈ B} := by
    ext ξ
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_inter_iff, Bool.forall_bool, f, S]
    simp
  rw [← hinter, percP_indep_blocks f hf S hS]
  simp [percP, S, mul_comm]

private lemma percP_root_and_children {E : Set (List Bool → Bool)} (hE : MeasurableSet E)
    (hE_dep : ∀ ξ₁ ξ₂ : List Bool → Bool,
      (∀ u : List Bool, u ≠ [] → ξ₁ u = ξ₂ u) → (ξ₁ ∈ E ↔ ξ₂ ∈ E)) :
    percP ({ξ : List Bool → Bool | ξ [] = true} ∩ E) =
      ENNReal.ofReal (3 / 4 : ℝ) * percP E := by
  let U := {u : List Bool // u ≠ []}
  let extU : (U → Bool) → (List Bool → Bool) := fun η w =>
    if h : w = [] then false else η ⟨w, h⟩
  have hextU : Measurable extU := by
    refine measurable_pi_lambda _ fun w => ?_
    by_cases hw : w = []
    · simp only [extU, hw, ↓reduceDIte]; exact measurable_const
    · simp only [extU, hw, ↓reduceDIte]; exact measurable_pi_apply (⟨w, hw⟩ : U)
  let E' : Set (U → Bool) := extU ⁻¹' E
  have hE'm : MeasurableSet E' := hextU hE
  have hE_iff : ∀ ξ : List Bool → Bool, ξ ∈ E ↔ (fun u : U => ξ u.1) ∈ E' := by
    intro ξ
    simp only [E', Set.mem_preimage]
    exact hE_dep ξ (extU fun u : U => ξ u.1) fun u hu => by simp [extU, hu]
  let κ : Bool → Type := fun b => if b then U else Unit
  let f : (b : Bool) → κ b → List Bool := fun b =>
    match b with
    | false => fun _ => []
    | true => fun u => u.1
  have hf : Function.Injective (fun p : (b : Bool) × κ b => f p.1 p.2) := by
    rintro ⟨b₁, x₁⟩ ⟨b₂, x₂⟩ h
    cases b₁ <;> cases b₂
    · cases x₁; cases x₂; rfl
    · exact absurd h.symm x₂.2
    · exact absurd h x₁.2
    · exact Sigma.ext rfl (heq_of_eq (Subtype.ext h))
  let A : (b : Bool) → Set (κ b → Bool) := fun b =>
    match b with
    | false => {η : Unit → Bool | η () = true}
    | true => E'
  have hA : ∀ b, MeasurableSet (A b) := by
    intro b
    cases b
    · exact measurableSet_eval_eq () true
    · exact hE'm
  have hinter : (⋂ b : Bool, {ξ : List Bool → Bool | (fun j => ξ (f b j)) ∈ A b}) =
      {ξ : List Bool → Bool | ξ [] = true} ∩ E := by
    ext ξ
    simp only [Set.mem_iInter, Bool.forall_bool, Set.mem_ofPred_eq, Set.mem_inter_iff, f, A]
    rw [hE_iff ξ]
    exact Iff.rfl
  rw [← hinter, percP_indep_blocks f hf A hA]
  have hroot : (Measure.infinitePi fun _ : Unit => percBool) {η : Unit → Bool | η () = true} =
      ENNReal.ofReal (3 / 4 : ℝ) := by
    have _ : IsProbabilityMeasure percBool := isProbabilityMeasure_percBool
    have hset : {η : Unit → Bool | η () = true} =
        ((Finset.univ : Finset Unit) : Set Unit).pi (fun _ => {true}) := by
      ext η; simp
    rw [hset, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.singleton true)]
    simp [percBool_true]
  have hrest : (Measure.infinitePi fun _ : U => percBool) E' = percP E := by
    have hsub : percP.map (fun ξ (u : U) => ξ u.1) = Measure.infinitePi (fun _ : U => percBool) :=
      percP_map_inj Subtype.val Subtype.val_injective
    rw [← hsub, Measure.map_apply (measurable_pi_lambda _ fun u => measurable_pi_apply u.1) hE'm]
    congr 1
    ext ξ
    exact (hE_iff ξ).symm
  rw [Fintype.prod_bool]
  change (Measure.infinitePi fun _ : U => percBool) E' *
      (Measure.infinitePi fun _ : Unit => percBool) {η : Unit → Bool | η () = true} = _
  rw [hroot, hrest, mul_comm]

private lemma percP_branchSurv :
    percP branchSurv = ENNReal.ofReal (2 / 3 : ℝ) ∧
    percP branchSurvᶜ = ENNReal.ofReal (1 / 3 : ℝ) := by
  have _ : IsProbabilityMeasure percP := isProbabilityMeasure_percP
  let d : ℕ → ℝ := fun N => (percP (branchSurvN N)ᶜ).toReal
  have hd0 : d 0 = 1 / 4 := by
    dsimp only [d, branchSurvN]
    have hset : {ξ : List Bool → Bool | ξ [] = true}ᶜ =
        ((({[]} : Finset (List Bool)) : Set (List Bool))).pi (fun _ => {false}) := by
      ext ξ
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_singleton,
        Set.mem_singleton_iff, forall_eq, Bool.eq_false_iff]
    have _ : IsProbabilityMeasure percBool := isProbabilityMeasure_percBool
    rw [hset, percP, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.singleton false)]
    simp only [Finset.prod_singleton, percBool_false, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hd_rec : ∀ N : ℕ, d (N + 1) = 1 / 4 + (3 / 4) * (d N) ^ 2 := by
    intro N
    let E := {ξ : List Bool → Bool | (fun v => ξ (false :: v)) ∈ branchSurvN N} ∪
             {ξ : List Bool → Bool | (fun v => ξ (true :: v)) ∈ branchSurvN N}
    have hEm : MeasurableSet E :=
      ((measurable_pi_lambda _ fun v => measurable_pi_apply (false :: v))
        (measurableSet_branchSurvN N)).union
      ((measurable_pi_lambda _ fun v => measurable_pi_apply (true :: v))
        (measurableSet_branchSurvN N))
    have hEdep : ∀ ξ₁ ξ₂ : List Bool → Bool,
        (∀ u, u ≠ [] → ξ₁ u = ξ₂ u) → (ξ₁ ∈ E ↔ ξ₂ ∈ E) := by
      intro ξ₁ ξ₂ heq
      have hL : (fun v => ξ₁ (false :: v)) = (fun v => ξ₂ (false :: v)) :=
        funext fun v => heq (false :: v) (List.cons_ne_nil _ _)
      have hR : (fun v => ξ₁ (true :: v)) = (fun v => ξ₂ (true :: v)) :=
        funext fun v => heq (true :: v) (List.cons_ne_nil _ _)
      simp only [E, Set.mem_union, Set.mem_ofPred_eq, hL, hR]
    have hEcompl : Eᶜ =
        {ξ : List Bool → Bool | (fun v => ξ (false :: v)) ∈ (branchSurvN N)ᶜ} ∩
        {ξ : List Bool → Bool | (fun v => ξ (true :: v)) ∈ (branchSurvN N)ᶜ} := by
      ext ξ; simp [E]
    have hPEc : percP Eᶜ = percP (branchSurvN N)ᶜ * percP (branchSurvN N)ᶜ := by
      rw [hEcompl]
      exact percP_branchSurv_indep_children (measurableSet_branchSurvN N).compl
        (measurableSet_branchSurvN N).compl
    have hPE_real : (percP E).toReal = 1 - (d N) ^ 2 := by
      have h1 : percP E = 1 - percP Eᶜ := by
        rw [prob_compl_eq_one_sub hEm, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
      rw [h1, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one, hPEc,
        ENNReal.toReal_mul, sq]
    have hPN1 : percP (branchSurvN (N + 1)) = ENNReal.ofReal (3 / 4 : ℝ) * percP E :=
      percP_root_and_children hEm hEdep
    have hPN1_real : (percP (branchSurvN (N + 1))).toReal = (3 / 4) * (1 - (d N) ^ 2) := by
      rw [hPN1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), hPE_real]
    have hd_eq : d (N + 1) = 1 - (percP (branchSurvN (N + 1))).toReal := by
      dsimp only [d]
      rw [prob_compl_eq_one_sub (measurableSet_branchSurvN (N + 1)),
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    rw [hd_eq, hPN1_real]
    ring
  have hbounds : ∀ N : ℕ, 0 ≤ d N ∧ d N ≤ 1 / 3 ∧ 1 / 3 - d N ≤ (1 / 2 : ℝ) ^ N := by
    intro N
    induction N with
    | zero =>
      rw [hd0]; norm_num
    | succ N ih =>
      rcases ih with ⟨h0, h1, h2⟩
      rw [hd_rec N]
      refine ⟨by positivity, ?_, ?_⟩
      · nlinarith
      · have hfact : 1 / 3 - (1 / 4 + 3 / 4 * d N ^ 2) =
            (3 / 4) * (1 / 3 + d N) * (1 / 3 - d N) := by ring
        rw [hfact, pow_succ']
        have h3 : (3 / 4) * (1 / 3 + d N) ≤ 1 / 2 := by linarith
        nlinarith
  have hd_tend : Tendsto d atTop (nhds (1 / 3)) := by
    have h0 : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub h0) tendsto_const_nhds ?_ ?_
    · intro N
      have h1 := (hbounds N).2.2
      simp only [one_div, inv_pow] at h1
      dsimp only
      linarith
    · intro N; exact (hbounds N).2.1
  have hP_tend : Tendsto (fun N => percP (branchSurvN N)) atTop (nhds (percP branchSurv)) := by
    rw [branchSurv_eq_iInter]
    exact tendsto_measure_iInter_atTop (fun N => (measurableSet_branchSurvN N).nullMeasurableSet)
      antitone_branchSurvN ⟨0, measure_ne_top percP _⟩
  have hP_tend2 : Tendsto (fun N => percP (branchSurvN N)) atTop (nhds (ENNReal.ofReal (2 / 3 : ℝ))) := by
    have heq : ∀ N : ℕ, percP (branchSurvN N) = ENNReal.ofReal (1 - d N) := by
      intro N
      have h1 : percP (branchSurvN N) = 1 - percP (branchSurvN N)ᶜ := by
        rw [prob_compl_eq_one_sub (measurableSet_branchSurvN N),
          ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
      rw [h1, ← ENNReal.ofReal_toReal (measure_ne_top percP _), ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
    simp_rw [heq]
    have hsub : Tendsto (fun N => 1 - d N) atTop (nhds (2 / 3 : ℝ)) := by
      have := tendsto_const_nhds (x := (1 : ℝ)).sub hd_tend
      norm_num at this
      exact this
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub
  have hsurv : percP branchSurv = ENNReal.ofReal (2 / 3 : ℝ) :=
    tendsto_nhds_unique hP_tend hP_tend2
  refine ⟨hsurv, ?_⟩
  rw [prob_compl_eq_one_sub measurableSet_branchSurv, hsurv, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (by norm_num)]
  norm_num

private lemma percP_nonempty :
    percP {ξ : List Bool → Bool | (percSet ξ).Nonempty} = ENNReal.ofReal (8 / 9 : ℝ) ∧
    percP {ξ : List Bool → Bool | percSet ξ = ∅} = ENNReal.ofReal (1 / 9 : ℝ) := by
  have _ : IsProbabilityMeasure percP := isProbabilityMeasure_percP
  have hempty_eq : {ξ : List Bool → Bool | percSet ξ = ∅} =
      {ξ : List Bool → Bool | (fun v => ξ (false :: v)) ∈ branchSurvᶜ} ∩
      {ξ : List Bool → Bool | (fun v => ξ (true :: v)) ∈ branchSurvᶜ} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, branchSurv,
      ← Set.not_nonempty_iff_eq_empty]
    constructor
    · intro hne
      constructor
      · rintro ⟨h0, x, hx⟩
        apply hne
        refine ⟨fun n => match n with | 0 => false | k + 1 => x k, fun n => ?_⟩
        cases n with
        | zero => simpa [wordOf] using h0
        | succ k =>
          have hcons : wordOf (fun m => match m with | 0 => false | j + 1 => x j) (k + 2) =
              false :: wordOf x (k + 1) := by
            apply List.ext_get
            · simp [wordOf]
            · intro i hi1 hi2
              cases i with
              | zero => simp [wordOf]
              | succ j => simp [wordOf]
          rw [hcons]
          exact hx k
      · rintro ⟨h0, x, hx⟩
        apply hne
        refine ⟨fun n => match n with | 0 => true | k + 1 => x k, fun n => ?_⟩
        cases n with
        | zero => simpa [wordOf] using h0
        | succ k =>
          have hcons : wordOf (fun m => match m with | 0 => true | j + 1 => x j) (k + 2) =
              true :: wordOf x (k + 1) := by
            apply List.ext_get
            · simp [wordOf]
            · intro i hi1 hi2
              cases i with
              | zero => simp [wordOf]
              | succ j => simp [wordOf]
          rw [hcons]
          exact hx k
    · rintro ⟨hL, hR⟩ ⟨x, hx⟩
      have htail : ∀ k : ℕ, wordOf x (k + 2) = x 0 :: wordOf (fun j => x (j + 1)) (k + 1) := by
        intro k
        apply List.ext_get
        · simp [wordOf]
        · intro i hi1 hi2
          cases i with
          | zero => simp [wordOf]
          | succ j => simp [wordOf]
      cases hx0 : x 0
      · apply hL
        refine ⟨by simpa [wordOf, hx0] using hx 0, fun j => x (j + 1), fun k => ?_⟩
        have := hx (k + 1)
        rw [htail k, hx0] at this
        exact this
      · apply hR
        refine ⟨by simpa [wordOf, hx0] using hx 0, fun j => x (j + 1), fun k => ?_⟩
        have := hx (k + 1)
        rw [htail k, hx0] at this
        exact this
  have hPe : percP {ξ : List Bool → Bool | percSet ξ = ∅} = ENNReal.ofReal (1 / 9 : ℝ) := by
    rw [hempty_eq, percP_branchSurv_indep_children measurableSet_branchSurv.compl
      measurableSet_branchSurv.compl, percP_branchSurv.2, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hne_eq : {ξ : List Bool → Bool | (percSet ξ).Nonempty} =
      {ξ : List Bool → Bool | percSet ξ = ∅}ᶜ := by
    ext ξ; simp [Set.nonempty_iff_ne_empty]
  have hm_ne : MeasurableSet {ξ : List Bool → Bool | (percSet ξ).Nonempty} := by
    have : {ξ : List Bool → Bool | (percSet ξ).Nonempty} =
        {ξ : List Bool → Bool | (percSet ξ ∩ OMA.S_mo_180678_c2.cyl []).Nonempty} := by
      ext ξ; simp [OMA.S_mo_180678_c2.cyl]
    rw [this]; exact measurableSet_perc_hit_cyl []
  refine ⟨?_, hPe⟩
  have hcompl : {ξ : List Bool → Bool | percSet ξ = ∅} =
      {ξ : List Bool → Bool | (percSet ξ).Nonempty}ᶜ := by
    rw [hne_eq, compl_compl]
  have h1 : percP {ξ : List Bool → Bool | (percSet ξ).Nonempty} =
      1 - percP {ξ : List Bool → Bool | percSet ξ = ∅} := by
    rw [hcompl, prob_compl_eq_one_sub hm_ne, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
  rw [h1, hPe, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
  norm_num

private lemma percP_hit_cyl (w : List Bool) :
    percP {ξ : List Bool → Bool | (percSet ξ ∩ OMA.S_mo_180678_c2.cyl w).Nonempty} =
      ENNReal.ofReal ((8 / 9 : ℝ) * (3 / 4 : ℝ) ^ w.length) := by
  have _ : IsProbabilityMeasure percBool := isProbabilityMeasure_percBool
  let U := {u : List Bool // u ≠ []}
  let extU : (U → Bool) → (List Bool → Bool) := fun η v =>
    if h : v = [] then false else η ⟨v, h⟩
  have hextU : Measurable extU := by
    refine measurable_pi_lambda _ fun v => ?_
    by_cases hv : v = []
    · simp only [extU, hv, ↓reduceDIte]; exact measurable_const
    · simp only [extU, hv, ↓reduceDIte]; exact measurable_pi_apply (⟨v, hv⟩ : U)
  have hm_ne : MeasurableSet {η : List Bool → Bool | (percSet η).Nonempty} := by
    have : {η : List Bool → Bool | (percSet η).Nonempty} =
        {η : List Bool → Bool | (percSet η ∩ OMA.S_mo_180678_c2.cyl []).Nonempty} := by
      ext η; simp [OMA.S_mo_180678_c2.cyl]
    rw [this]; exact measurableSet_perc_hit_cyl []
  let S_sub : Set (U → Bool) := extU ⁻¹' {η : List Bool → Bool | (percSet η).Nonempty}
  have hS_sub_m : MeasurableSet S_sub := hextU hm_ne
  let κ : Bool → Type := fun b => if b then U else Fin w.length
  let f : (b : Bool) → κ b → List Bool := fun b =>
    match b with
    | false => fun k => w.take (k.1 + 1)
    | true => fun u => w ++ u.1
  have hf : Function.Injective (fun p : (b : Bool) × κ b => f p.1 p.2) := by
    rintro ⟨b₁, x₁⟩ ⟨b₂, x₂⟩ h
    cases b₁ <;> cases b₂
    · have hlen := congrArg List.length h
      simp only [f, List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt x₁.2),
        Nat.min_eq_left (Nat.succ_le_of_lt x₂.2), Nat.succ.injEq] at hlen
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hlen))
    · have hlen := congrArg List.length h
      simp only [f, List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt x₁.2),
        List.length_append] at hlen
      have hu : 0 < x₂.1.length := List.length_pos_iff.mpr x₂.2
      omega
    · have hlen := congrArg List.length h
      simp only [f, List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt x₂.2),
        List.length_append] at hlen
      have hu : 0 < x₁.1.length := List.length_pos_iff.mpr x₁.2
      omega
    · exact Sigma.ext rfl (heq_of_eq (Subtype.ext (List.append_cancel_left h)))
  let A : (b : Bool) → Set (κ b → Bool) := fun b =>
    match b with
    | false => {η : Fin w.length → Bool | ∀ k, η k = true}
    | true => S_sub
  have hA : ∀ b, MeasurableSet (A b) := by
    intro b
    cases b
    · have : A false = ((Finset.univ : Finset (Fin w.length)) : Set (Fin w.length)).pi
          (fun _ => {true}) := by
        ext η
        change (∀ k : Fin w.length, η k = true) ↔ _
        simp
      rw [this]
      exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => MeasurableSet.singleton true
    · exact hS_sub_m
  have hsplit : {ξ : List Bool → Bool | (percSet ξ ∩ OMA.S_mo_180678_c2.cyl w).Nonempty} =
      ⋂ b : Bool, {ξ : List Bool → Bool | (fun j => ξ (f b j)) ∈ A b} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Bool.forall_bool, f, A, S_sub, Set.mem_preimage]
    constructor
    · rintro ⟨x, hxP, hxw⟩
      have hwx : wordOf x w.length = w := (mem_cyl_iff_wordOf x w).mp hxw
      refine ⟨fun k => ?_, fun j => x (w.length + j), fun n => ?_⟩
      · have h1 : w.take (k.1 + 1) = wordOf x (k.1 + 1) := by
          rw [← wordOf_take x (Nat.succ_le_of_lt k.2)]
          exact congrArg (List.take (k.1 + 1)) hwx.symm
        dsimp only
        rw [h1]
        exact hxP k.1
      · have hne : wordOf (fun j => x (w.length + j)) (n + 1) ≠ [] := by
          intro h; have := congrArg List.length h; simp [wordOf] at this
        simp only [extU, hne, ↓reduceDIte]
        have happ : w ++ wordOf (fun j => x (w.length + j)) (n + 1) = wordOf x (w.length + n + 1) := by
          apply List.ext_getElem
          · simp [wordOf, add_assoc]
          · intro i hi1 hi2
            by_cases hiw : i < w.length
            · rw [List.getElem_append_left hiw]
              have h1 := hxw ⟨i, hiw⟩
              rw [List.get_eq_getElem] at h1
              simp only [wordOf, List.getElem_ofFn]
              exact h1.symm
            · push Not at hiw
              rw [List.getElem_append_right hiw]
              simp only [wordOf, List.getElem_ofFn]
              congr 1
              omega
        rw [happ]
        exact hxP (w.length + n)
    · rintro ⟨hpref, y, hy⟩
      let x : ℕ → Bool := fun i =>
        if h : i < w.length then w.get ⟨i, h⟩ else y (i - w.length)
      refine ⟨x, fun n => ?_, fun ⟨i, hi⟩ => by simp [x, hi]⟩
      by_cases hn : n < w.length
      · have h1 : wordOf x (n + 1) = w.take (n + 1) := by
          apply List.ext_getElem
          · simp [wordOf, Nat.min_eq_left (Nat.succ_le_of_lt hn)]
          · intro i hi1 hi2
            have hiw : i < w.length := by rw [wordOf_length] at hi1; omega
            simp only [wordOf, List.getElem_ofFn, List.getElem_take, x, hiw, ↓reduceDIte,
              List.get_eq_getElem]
        rw [h1]
        exact hpref ⟨n, hn⟩
      · push Not at hn
        have hyn := hy (n - w.length)
        have hne : wordOf y (n - w.length + 1) ≠ [] := by
          intro h; have := congrArg List.length h; simp [wordOf] at this
        simp only [extU, hne, ↓reduceDIte] at hyn
        have happ : w ++ wordOf y (n - w.length + 1) = wordOf x (n + 1) := by
          apply List.ext_getElem
          · simp [wordOf]; omega
          · intro i hi1 hi2
            by_cases hiw : i < w.length
            · rw [List.getElem_append_left hiw]
              simp only [wordOf, List.getElem_ofFn, x, hiw, ↓reduceDIte, List.get_eq_getElem]
            · push Not at hiw
              rw [List.getElem_append_right hiw]
              simp only [wordOf, List.getElem_ofFn, x, Nat.not_lt_of_ge hiw, ↓reduceDIte]
        rwa [happ] at hyn
  rw [hsplit, percP_indep_blocks f hf A hA]
  have h0 : (Measure.infinitePi fun _ : Fin w.length => percBool)
      {η : Fin w.length → Bool | ∀ k, η k = true} =
      ENNReal.ofReal ((3 / 4 : ℝ) ^ w.length) := by
    have hset : {η : Fin w.length → Bool | ∀ k, η k = true} =
        ((Finset.univ : Finset (Fin w.length)) : Set (Fin w.length)).pi (fun _ => {true}) := by
      ext η; simp
    rw [hset, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.singleton true)]
    simp only [percBool_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  have h1 : (Measure.infinitePi fun _ : U => percBool) S_sub = ENNReal.ofReal (8 / 9 : ℝ) := by
    have hsub : percP.map (fun ξ (u : U) => ξ u.1) = Measure.infinitePi (fun _ : U => percBool) :=
      percP_map_inj Subtype.val Subtype.val_injective
    rw [← hsub, Measure.map_apply (measurable_pi_lambda _ fun u => measurable_pi_apply u.1) hS_sub_m]
    have hpre : (fun ξ (u : U) => ξ u.1) ⁻¹' S_sub =
        {ξ : List Bool → Bool | (percSet ξ).Nonempty} := by
      ext ξ
      simp only [Set.mem_preimage, S_sub, Set.mem_ofPred_eq]
      have hsame : percSet (extU fun u : U => ξ u.1) = percSet ξ := by
        ext x
        simp only [percSet, Set.mem_ofPred_eq]
        refine forall_congr' fun n => ?_
        have hne : wordOf x (n + 1) ≠ [] := by
          intro h; have := congrArg List.length h; simp [wordOf] at this
        simp [extU, hne]
      rw [hsame]
    rw [hpre, percP_nonempty.1]
  rw [Fintype.prod_bool]
  change (Measure.infinitePi fun _ : U => percBool) S_sub *
      (Measure.infinitePi fun _ : Fin w.length => percBool)
        {η : Fin w.length → Bool | ∀ k, η k = true} = _
  rw [h0, h1, ← ENNReal.ofReal_mul (by norm_num)]

/-! #### XOR-translation invariance, full support, and almost-surely perfect property -/

private def xorWord (a : ℕ → Bool) (w : List Bool) : List Bool :=
  List.ofFn fun i : Fin w.length => xor (w.get i) (a i.1)

private lemma xorWord_length (a : ℕ → Bool) (w : List Bool) :
    (xorWord a w).length = w.length := by
  simp [xorWord]

private lemma xorWord_invol (a : ℕ → Bool) (w : List Bool) :
    xorWord a (xorWord a w) = w := by
  apply List.ext_getElem
  · simp [xorWord]
  · intro i hi1 hi2
    simp only [xorWord, List.getElem_ofFn, List.get_eq_getElem]
    cases w[i] <;> cases a i <;> rfl

private lemma xorWord_wordOf (a x : ℕ → Bool) (n : ℕ) :
    xorWord a (wordOf x n) = wordOf (fun k => xor (x k) (a k)) n := by
  apply List.ext_getElem
  · simp [xorWord, wordOf]
  · intro i hi1 hi2
    simp [xorWord, wordOf]

private lemma percP_xor_invariant (a : ℕ → Bool)
    (ha : Continuous fun x : ℕ → Bool => fun n => xor (x n) (a n)) :
    letI : MeasurableSpace (Compacts (ℕ → Bool)) := borel (Compacts (ℕ → Bool))
    (percP.map percCompact).map (Compacts.map (fun x : ℕ → Bool => fun n => xor (x n) (a n)) ha) =
      percP.map percCompact := by
  let _ : MeasurableSpace (Compacts (ℕ → Bool)) := borel (Compacts (ℕ → Bool))
  have _ : BorelSpace (Compacts (ℕ → Bool)) := ⟨rfl⟩
  have _ : IsProbabilityMeasure percBool := isProbabilityMeasure_percBool
  let e : List Bool ≃ List Bool :=
    { toFun := xorWord a
      invFun := xorWord a
      left_inv := xorWord_invol a
      right_inv := xorWord_invol a }
  let Φ : (List Bool → Bool) → (List Bool → Bool) := fun ξ w => ξ (xorWord a w)
  have hΦm : Measurable Φ := measurable_pi_lambda _ fun w => measurable_pi_apply (xorWord a w)
  have hΦmap : percP.map Φ = percP := percP_map_inj (xorWord a) e.injective
  have hequiv :
      (Compacts.map (fun x : ℕ → Bool => fun n => xor (x n) (a n)) ha) ∘ percCompact =
        percCompact ∘ Φ := by
    funext ξ
    apply SetLike.coe_injective
    ext y
    simp only [Function.comp_apply, Compacts.coe_map, percCompact, Compacts.coe_mk,
      Set.mem_image, percSet, Set.mem_ofPred_eq, Φ]
    constructor
    · rintro ⟨x, hx, rfl⟩ n
      rw [← xorWord_wordOf, xorWord_invol]
      exact hx n
    · intro hy
      refine ⟨fun n => xor (y n) (a n), fun n => ?_, ?_⟩
      · rw [← xorWord_wordOf]
        exact hy n
      · funext n
        dsimp only
        cases y n <;> cases a n <;> rfl
  rw [Measure.map_map ha.compacts_map.measurable measurable_percCompact, hequiv,
    ← Measure.map_map measurable_percCompact hΦm, hΦmap]

private lemma perc_full_support :
    letI : MeasurableSpace (Compacts (ℕ → Bool)) := borel (Compacts (ℕ → Bool))
    ∀ V : Set (Compacts (ℕ → Bool)), IsOpen V → V.Nonempty → 0 < (percP.map percCompact) V := by
  let _ : MeasurableSpace (Compacts (ℕ → Bool)) := borel (Compacts (ℕ → Bool))
  have _ : BorelSpace (Compacts (ℕ → Bool)) := ⟨rfl⟩
  have _ : IsProbabilityMeasure percBool := isProbabilityMeasure_percBool
  intro V hVo ⟨K, hKV⟩
  have hVom : MeasurableSet V := hVo.measurableSet
  have hB := isTopologicalBasis_cyl.compacts
  rw [hB.isOpen_iff] at hVo
  obtain ⟨B, ⟨u, ⟨hufin, husub⟩, rfl⟩, hKB, hBV⟩ := hVo K hKV
  classical
  have hex : ∀ U : u, ∃ w : List Bool, OMA.S_mo_180678_c2.cyl w = U.1 := fun U => husub U.2
  choose fw hfw using hex
  have _ : Fintype u := hufin.fintype
  let uw : Finset (List Bool) := Finset.univ.image fw
  by_cases hu_empty : uw = ∅
  · have hbot_mem : (⊥ : Compacts (ℕ → Bool)) ∈ V := by
      apply hBV
      refine ⟨?_, fun U hUu => ?_⟩
      · simp
      · exfalso
        have : fw ⟨U, hUu⟩ ∈ uw := Finset.mem_image_of_mem fw (Finset.mem_univ _)
        rw [hu_empty] at this
        exact Finset.notMem_empty _ this
    have hbot_sub : {(⊥ : Compacts (ℕ → Bool))} ⊆ V := Set.singleton_subset_iff.mpr hbot_mem
    refine lt_of_lt_of_le ?_ (measure_mono hbot_sub)
    rw [Measure.map_apply measurable_percCompact Compacts.isClopen_singleton_bot.isOpen.measurableSet]
    have hpre : percCompact ⁻¹' {(⊥ : Compacts (ℕ → Bool))} =
        {ξ : List Bool → Bool | percSet ξ = ∅} := by
      ext ξ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        ← SetLike.coe_set_eq, percCompact, Compacts.coe_mk, Compacts.coe_bot]
    rw [hpre, percP_nonempty.2]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  · let M : ℕ := uw.sup List.length + 1
    have hMpos : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
    have hx_ex : ∀ w : uw, ∃ x : ℕ → Bool, x ∈ (K : Set (ℕ → Bool)) ∩ OMA.S_mo_180678_c2.cyl w.1 := by
      intro ⟨w, hw⟩
      obtain ⟨⟨U, hUu⟩, _, rfl⟩ := Finset.mem_image.mp hw
      rw [hfw ⟨U, hUu⟩]
      exact hKB.2 U hUu
    choose xw hxw using hx_ex
    let S : Finset (List Bool) := Finset.univ.image fun w : uw => wordOf (xw w) M
    let FinNode := {p : List Bool // 1 ≤ p.length ∧ p.length ≤ M}
    have hFinNode_fin : Finite FinNode := by
      have hsub : {p : List Bool | 1 ≤ p.length ∧ p.length ≤ M} ⊆
          ⋃ k ∈ Finset.range (M + 1), Set.range (List.ofFn : (Fin k → Bool) → List Bool) := by
        intro p hp
        refine Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hp.2)) ?_
        exact ⟨fun i => p.get i, List.ofFn_get p⟩
      exact ((Finset.finite_toSet _).biUnion fun k _ => Set.finite_range _).subset hsub
    have _ : Fintype FinNode := Fintype.ofFinite FinNode
    let isOpenNode (p : FinNode) : Prop := ∃ v ∈ S, v.take p.1.length = p.1
    let isClosedNode (p : FinNode) : Prop := p.1.length = M ∧ p.1 ∉ S
    let U := {r : List Bool // r ≠ []}
    let extU : (U → Bool) → (List Bool → Bool) := fun η v =>
      if h : v = [] then false else η ⟨v, h⟩
    have hextU : Measurable extU := by
      refine measurable_pi_lambda _ fun v => ?_
      by_cases hv : v = []
      · simp only [extU, hv, ↓reduceDIte]; exact measurable_const
      · simp only [extU, hv, ↓reduceDIte]; exact measurable_pi_apply (⟨v, hv⟩ : U)
    have hm_ne : MeasurableSet {η : List Bool → Bool | (percSet η).Nonempty} := by
      have : {η : List Bool → Bool | (percSet η).Nonempty} =
          {η : List Bool → Bool | (percSet η ∩ OMA.S_mo_180678_c2.cyl []).Nonempty} := by
        ext η; simp [OMA.S_mo_180678_c2.cyl]
      rw [this]; exact measurableSet_perc_hit_cyl []
    let S_sub : Set (U → Bool) := extU ⁻¹' {η : List Bool → Bool | (percSet η).Nonempty}
    have hS_sub_m : MeasurableSet S_sub := hextU hm_ne
    let κ : Option S → Type := fun o =>
      match o with
      | none => FinNode
      | some _ => U
    let f : (o : Option S) → κ o → List Bool := fun o =>
      match o with
      | none => fun p => p.1
      | some v => fun r => v.1 ++ r.1
    have hS_len : ∀ v ∈ S, v.length = M := by
      intro v hv
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
      exact wordOf_length _ M
    have hf : Function.Injective (fun p : (o : Option S) × κ o => f p.1 p.2) := by
      rintro ⟨o₁, x₁⟩ ⟨o₂, x₂⟩ h
      cases o₁ with
      | none =>
        cases o₂ with
        | none => exact Sigma.ext rfl (heq_of_eq (Subtype.ext h))
        | some v₂ =>
          have hlen := congrArg List.length h
          simp only [f, List.length_append, hS_len v₂.1 v₂.2] at hlen
          have hr : 0 < x₂.1.length := List.length_pos_iff.mpr x₂.2
          have hle : x₁.1.length ≤ M := x₁.2.2
          omega
      | some v₁ =>
        cases o₂ with
        | none =>
          have hlen := congrArg List.length h
          simp only [f, List.length_append, hS_len v₁.1 v₁.2] at hlen
          have hr : 0 < x₁.1.length := List.length_pos_iff.mpr x₁.2
          have hle : x₂.1.length ≤ M := x₂.2.2
          omega
        | some v₂ =>
          have htake := congrArg (fun l : List Bool => l.take M) h
          simp only [f, List.take_left' (hS_len v₁.1 v₁.2), List.take_left' (hS_len v₂.1 v₂.2)] at htake
          have hv : v₁ = v₂ := Subtype.ext htake
          subst hv
          exact Sigma.ext rfl (heq_of_eq (Subtype.ext (List.append_cancel_left h)))
    let A0 : Set (FinNode → Bool) :=
      ((Finset.univ : Finset FinNode) : Set FinNode).pi fun p =>
        if isOpenNode p then {true} else if isClosedNode p then {false} else Set.univ
    let A : (o : Option S) → Set (κ o → Bool) := fun o =>
      match o with
      | none => A0
      | some _ => S_sub
    have hA : ∀ o, MeasurableSet (A o) := by
      intro o
      cases o
      · exact MeasurableSet.pi (Finset.countable_toSet _) fun p _ => by
          split_ifs <;> simp
      · exact hS_sub_m
    let Good : Set (List Bool → Bool) :=
      ⋂ o : Option S, {ξ : List Bool → Bool | (fun j => ξ (f o j)) ∈ A o}
    have hGood_sub : Good ⊆ percCompact ⁻¹' V := by
      intro ξ hξ
      apply hBV
      simp only [Good, Set.mem_iInter, Set.mem_ofPred_eq] at hξ
      have h0 := hξ none
      simp only [A, A0, f, Set.mem_pi, Finset.coe_univ, Set.mem_univ, forall_true_left] at h0
      have hopen : ∀ p : FinNode, isOpenNode p → ξ p.1 = true := by
        intro p hp
        have := h0 p
        simpa [hp] using this
      have hclosed : ∀ p : FinNode, isClosedNode p → ξ p.1 = false := by
        intro p hp
        have hnot : ¬ isOpenNode p := by
          rintro ⟨v, hvS, htake⟩
          have hvlen : v.length = M := hS_len v hvS
          have hveq : v = p.1 := by
            rw [hp.1] at htake
            exact (List.take_of_length_le hvlen.le).symm.trans htake
          exact hp.2 (hveq ▸ hvS)
        have := h0 p
        simpa [hnot, hp] using this
      refine ⟨?_, ?_⟩
      · intro x hxP
        let v := wordOf x M
        have hvlen : v.length = M := wordOf_length x M
        have hvS : v ∈ S := by
          by_contra hvnot
          have hfalse := hclosed ⟨v, hMpos.trans_eq hvlen.symm, hvlen.le⟩ ⟨hvlen, hvnot⟩
          have htrue : ξ v = true := by
            have := hxP (uw.sup List.length)
            simpa [v, M] using this
          exact Bool.false_ne_true (hfalse.symm.trans htrue)
        obtain ⟨w, _, hwv⟩ := Finset.mem_image.mp hvS
        have hwx : x ∈ OMA.S_mo_180678_c2.cyl w.1 := by
          rw [mem_cyl_iff_wordOf]
          have hle : w.1.length ≤ M := Nat.le_succ_of_le (Finset.le_sup (f := List.length) w.2)
          rw [← wordOf_take x hle]
          change v.take w.1.length = w.1
          rw [← hwv, wordOf_take _ hle]
          exact (mem_cyl_iff_wordOf (xw w) w.1).mp (hxw w).2
        obtain ⟨⟨U, hUu⟩, _, hw_eq⟩ := Finset.mem_image.mp w.2
        rw [← hw_eq, hfw ⟨U, hUu⟩] at hwx
        exact Set.mem_sUnion_of_mem hwx hUu
      · intro U hUu
        let w : uw := ⟨fw ⟨U, hUu⟩, Finset.mem_image_of_mem fw (Finset.mem_univ _)⟩
        let v : S := ⟨wordOf (xw w) M, Finset.mem_image_of_mem _ (Finset.mem_univ w)⟩
        have hvS := hξ (some v)
        simp only [A, f, S_sub, Set.mem_preimage, Set.mem_ofPred_eq] at hvS
        obtain ⟨y, hy⟩ := hvS
        let x : ℕ → Bool := fun i =>
          if h : i < M then v.1.get ⟨i, by rw [hS_len v.1 v.2]; exact h⟩ else y (i - M)
        refine ⟨x, fun n => ?_, ?_⟩
        · by_cases hn : n < M
          · have h1 : wordOf x (n + 1) = v.1.take (n + 1) := by
              apply List.ext_getElem
              · simp [wordOf, hS_len v.1 v.2, Nat.min_eq_left (Nat.succ_le_of_lt hn)]
              · intro i hi1 hi2
                have hiM : i < M := by rw [wordOf_length] at hi1; omega
                simp only [wordOf, List.getElem_ofFn, List.getElem_take, x, hiM, ↓reduceDIte,
                  List.get_eq_getElem]
            rw [h1]
            let p : FinNode := ⟨v.1.take (n + 1), by
              simp [hS_len v.1 v.2, Nat.min_eq_left (Nat.succ_le_of_lt hn)]
              omega⟩
            exact hopen p ⟨v.1, v.2, by
              simp [p, hS_len v.1 v.2, Nat.min_eq_left (Nat.succ_le_of_lt hn)]⟩
          · push Not at hn
            have hyn := hy (n - M)
            have hne : wordOf y (n - M + 1) ≠ [] := by
              intro h; have := congrArg List.length h; simp [wordOf] at this
            simp only [extU, hne, ↓reduceDIte] at hyn
            have happ : v.1 ++ wordOf y (n - M + 1) = wordOf x (n + 1) := by
              apply List.ext_getElem
              · simp [wordOf, hS_len v.1 v.2]; omega
              · intro i hi1 hi2
                by_cases hiM : i < M
                · rw [List.getElem_append_left (by rw [hS_len v.1 v.2]; exact hiM)]
                  simp only [wordOf, List.getElem_ofFn, x, hiM, ↓reduceDIte, List.get_eq_getElem]
                · push Not at hiM
                  rw [List.getElem_append_right (by rw [hS_len v.1 v.2]; exact hiM)]
                  simp only [wordOf, List.getElem_ofFn, x, hS_len v.1 v.2,
                    Nat.not_lt_of_ge hiM, ↓reduceDIte]
            rwa [happ] at hyn
        · have hUeq : OMA.S_mo_180678_c2.cyl w.1 = U := hfw ⟨U, hUu⟩
          rw [← hUeq, mem_cyl_iff_wordOf]
          have hle : w.1.length ≤ M := Nat.le_succ_of_le (Finset.le_sup (f := List.length) w.2)
          have hwx : wordOf x M = v.1 := by
            apply List.ext_getElem
            · rw [wordOf_length, hS_len v.1 v.2]
            · intro i hi1 hi2
              have hiM : i < M := by rw [wordOf_length] at hi1; exact hi1
              simp only [wordOf, List.getElem_ofFn, x, hiM, ↓reduceDIte, List.get_eq_getElem]
          rw [← wordOf_take x hle, hwx]
          exact (wordOf_take (xw w) hle).trans ((mem_cyl_iff_wordOf (xw w) w.1).mp (hxw w).2)
    rw [Measure.map_apply measurable_percCompact hVom]
    refine lt_of_lt_of_le ?_ (measure_mono hGood_sub)
    rw [percP_indep_blocks f hf A hA, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro o _
    cases o with
    | none =>
      dsimp only [A, A0, κ]
      rw [Measure.infinitePi_pi _ (fun p _ => by split_ifs <;> simp)]
      rw [Finset.prod_ne_zero_iff]
      intro p _
      split_ifs
      · rw [percBool_true]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      · rw [percBool_false]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      · rw [measure_univ]; exact one_ne_zero
    | some _ =>
      dsimp only [A, κ]
      have hsub : percP.map (fun ξ (r : U) => ξ r.1) = Measure.infinitePi (fun _ : U => percBool) :=
        percP_map_inj Subtype.val Subtype.val_injective
      rw [← hsub, Measure.map_apply (measurable_pi_lambda _ fun r => measurable_pi_apply r.1) hS_sub_m]
      have hpre : (fun ξ (r : U) => ξ r.1) ⁻¹' S_sub =
          {ξ : List Bool → Bool | (percSet ξ).Nonempty} := by
        ext ξ
        simp only [Set.mem_preimage, S_sub, Set.mem_ofPred_eq]
        have hsame : percSet (extU fun r : U => ξ r.1) = percSet ξ := by
          ext x
          simp only [percSet, Set.mem_ofPred_eq]
          refine forall_congr' fun n => ?_
          have hne : wordOf x (n + 1) ≠ [] := by
            intro h; have := congrArg List.length h; simp [wordOf] at this
          simp [extU, hne]
        rw [hsame]
      rw [hpre, percP_nonempty.1]
      exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'

private lemma not_countable_nat_bool : ¬ Countable (ℕ → Bool) := by
  intro hc
  have _ : Nonempty (ℕ → Bool) := ⟨fun _ => false⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  let d : ℕ → Bool := fun n => !(g n n)
  obtain ⟨n, hn⟩ := hg d
  have h := congrFun hn n
  dsimp only [d] at h
  cases hgn : g n n <;> simp [hgn] at h

private lemma perfect_not_countable {α : Type*} [TopologicalSpace α] [IsCompletelyMetrizableSpace α]
    {C : Set α} (hC : Perfect C) (hne : C.Nonempty) : ¬ C.Countable := by
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable α
  obtain ⟨f, hrange, -, hinj⟩ := hC.exists_nat_bool_injection hne
  intro hc
  have hsub : Countable C := hc.to_subtype
  have hnb : Countable (ℕ → Bool) :=
    Function.Injective.countable (f := fun x => (⟨f x, hrange ⟨x, rfl⟩⟩ : C))
      fun x y h => hinj (congrArg Subtype.val h)
  exact not_countable_nat_bool hnb

private def uniqueInCyl (w : List Bool) : Set (Compacts (ℕ → Bool)) :=
  {K : Compacts (ℕ → Bool) | ∃! x : ℕ → Bool, x ∈ (K : Set (ℕ → Bool)) ∩ OMA.S_mo_180678_c2.cyl w}

private lemma measurableSet_uniqueInCyl (w : List Bool) :
    letI : MeasurableSpace (Compacts (ℕ → Bool)) := borel (Compacts (ℕ → Bool))
    MeasurableSet (uniqueInCyl w) := by
  let _ : MeasurableSpace (Compacts (ℕ → Bool)) := borel (Compacts (ℕ → Bool))
  have _ : BorelSpace (Compacts (ℕ → Bool)) := ⟨rfl⟩
  have heq : uniqueInCyl w =
      {K : Compacts (ℕ → Bool) | ((K : Set (ℕ → Bool)) ∩ OMA.S_mo_180678_c2.cyl w).Nonempty} \
      ⋃ (v₁ : List Bool) (v₂ : List Bool)
        (_ : v₁.length = v₂.length ∧ v₁ ≠ v₂ ∧
          OMA.S_mo_180678_c2.cyl v₁ ⊆ OMA.S_mo_180678_c2.cyl w ∧
          OMA.S_mo_180678_c2.cyl v₂ ⊆ OMA.S_mo_180678_c2.cyl w),
        ({K : Compacts (ℕ → Bool) | ((K : Set (ℕ → Bool)) ∩ OMA.S_mo_180678_c2.cyl v₁).Nonempty} ∩
         {K : Compacts (ℕ → Bool) | ((K : Set (ℕ → Bool)) ∩ OMA.S_mo_180678_c2.cyl v₂).Nonempty}) := by
    ext K
    simp only [uniqueInCyl, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion, Set.mem_inter_iff,
      exists_prop, not_exists, not_and]
    constructor
    · rintro ⟨x, hx, huniq⟩
      refine ⟨⟨x, hx⟩, fun v₁ v₂ ⟨hlen, hne, hsub₁, hsub₂⟩ ⟨y₁, hy₁K, hy₁v⟩ ⟨y₂, hy₂K, hy₂v⟩ => ?_⟩
      have h1 : y₁ = x := huniq y₁ ⟨hy₁K, hsub₁ hy₁v⟩
      have h2 : y₂ = x := huniq y₂ ⟨hy₂K, hsub₂ hy₂v⟩
      subst h1; subst h2
      rw [mem_cyl_iff_wordOf] at hy₁v hy₂v
      rw [hlen] at hy₁v
      exact hne (hy₁v.symm.trans hy₂v)
    · rintro ⟨⟨x, hxK, hxw⟩, hno⟩
      refine ⟨x, ⟨hxK, hxw⟩, fun y ⟨hyK, hyw⟩ => ?_⟩
      by_contra hyx
      obtain ⟨m, hm⟩ := Function.ne_iff.mp hyx
      let M := max w.length (m + 1)
      let v₁ := wordOf x M
      let v₂ := wordOf y M
      have hlen : v₁.length = v₂.length := by simp [v₁, v₂, wordOf]
      have hne : v₁ ≠ v₂ := by
        intro h
        have hmM : m < M := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _)
        have hget := congrArg (fun l : List Bool => l[m]?) h
        simp [v₁, v₂, wordOf, hmM] at hget
        exact hm hget.symm
      have hsub₁ : OMA.S_mo_180678_c2.cyl v₁ ⊆ OMA.S_mo_180678_c2.cyl w := by
        intro z hz
        rw [mem_cyl_iff_wordOf] at hz ⊢
        rw [wordOf_length] at hz
        rw [← wordOf_take z (le_max_left w.length (m + 1)), hz,
          wordOf_take x (le_max_left w.length (m + 1))]
        exact (mem_cyl_iff_wordOf x w).mp hxw
      have hsub₂ : OMA.S_mo_180678_c2.cyl v₂ ⊆ OMA.S_mo_180678_c2.cyl w := by
        intro z hz
        rw [mem_cyl_iff_wordOf] at hz ⊢
        rw [wordOf_length] at hz
        rw [← wordOf_take z (le_max_left w.length (m + 1)), hz,
          wordOf_take y (le_max_left w.length (m + 1))]
        exact (mem_cyl_iff_wordOf y w).mp hyw
      exact hno v₁ v₂ ⟨hlen, hne, hsub₁, hsub₂⟩ ⟨x, hxK, mem_cyl_wordOf x M⟩
        ⟨y, hyK, mem_cyl_wordOf y M⟩
  rw [heq]
  refine (Compacts.isOpen_inter_nonempty_of_isOpen (isOpen_cyl w)).measurableSet.diff ?_
  exact MeasurableSet.iUnion fun v₁ => MeasurableSet.iUnion fun v₂ =>
    MeasurableSet.iUnion fun _ =>
      (Compacts.isOpen_inter_nonempty_of_isOpen (isOpen_cyl v₁)).measurableSet.inter
        (Compacts.isOpen_inter_nonempty_of_isOpen (isOpen_cyl v₂)).measurableSet

private def branchUnique : Set (List Bool → Bool) :=
  {ξ : List Bool → Bool | ξ [] = true ∧ ∃! x : ℕ → Bool, x ∈ percSet ξ}

private lemma measurableSet_branchUnique : MeasurableSet branchUnique := by
  let _ : MeasurableSpace (Compacts (ℕ → Bool)) := borel (Compacts (ℕ → Bool))
  have heq : branchUnique =
      {ξ : List Bool → Bool | ξ [] = true} ∩ (percCompact ⁻¹' uniqueInCyl []) := by
    ext ξ
    simp [branchUnique, uniqueInCyl, percCompact, OMA.S_mo_180678_c2.cyl]
    intro _
    rfl
  rw [heq]
  exact (measurableSet_eval_eq ([] : List Bool) true).inter
    (measurable_percCompact (measurableSet_uniqueInCyl []))

private lemma percP_branchUnique_zero : percP branchUnique = 0 := by
  have _ : IsProbabilityMeasure percP := isProbabilityMeasure_percP
  let E : Set (List Bool → Bool) :=
    ({ξ : List Bool → Bool | (fun v => ξ (false :: v)) ∈ branchUnique} ∩
     {ξ : List Bool → Bool | (fun v => ξ (true :: v)) ∈ branchSurvᶜ}) ∪
    ({ξ : List Bool → Bool | (fun v => ξ (true :: v)) ∈ branchUnique} ∩
     {ξ : List Bool → Bool | (fun v => ξ (false :: v)) ∈ branchSurvᶜ})
  have hsub : branchUnique ⊆ {ξ : List Bool → Bool | ξ [] = true} ∩ E := by
    intro ξ ⟨h0, x, hxP, huniq⟩
    refine ⟨h0, ?_⟩
    have htail : ∀ y : ℕ → Bool, ∀ k : ℕ,
        wordOf y (k + 2) = y 0 :: wordOf (fun j => y (j + 1)) (k + 1) := by
      intro y k
      apply List.ext_getElem
      · simp [wordOf]
      · intro i hi1 hi2
        cases i with
        | zero => simp [wordOf]
        | succ j => simp [wordOf]
    have hlift : ∀ (b : Bool) (y : ℕ → Bool),
        ξ [b] = true → y ∈ percSet (fun v => ξ (b :: v)) →
        (fun n => match n with | 0 => b | k + 1 => y k) ∈ percSet ξ := by
      intro b y hb hy n
      cases n with
      | zero => simpa [wordOf] using hb
      | succ k =>
        have h1 : wordOf (fun m => match m with | 0 => b | j + 1 => y j) (k + 2) =
            b :: wordOf y (k + 1) := by
          simpa using htail (fun m => match m with | 0 => b | j + 1 => y j) k
        rw [h1]
        exact hy k
    cases hx0 : x 0
    · left
      refine ⟨⟨by simpa [wordOf, hx0] using hxP 0, fun j => x (j + 1), fun k => ?_, ?_⟩, ?_⟩
      · have := hxP (k + 1); rw [htail x k, hx0] at this; exact this
      · intro y hy
        have hxeq := huniq (fun n => match n with | 0 => false | k + 1 => y k)
          (hlift false y (by simpa [wordOf, hx0] using hxP 0) hy)
        funext j
        exact congrFun hxeq (j + 1)
      · rintro ⟨h1, y, hy⟩
        have hxeq := huniq (fun n => match n with | 0 => true | k + 1 => y k)
          (hlift true y h1 hy)
        have h0' := congrFun hxeq 0
        simp [hx0] at h0'
    · right
      refine ⟨⟨by simpa [wordOf, hx0] using hxP 0, fun j => x (j + 1), fun k => ?_, ?_⟩, ?_⟩
      · have := hxP (k + 1); rw [htail x k, hx0] at this; exact this
      · intro y hy
        have hxeq := huniq (fun n => match n with | 0 => true | k + 1 => y k)
          (hlift true y (by simpa [wordOf, hx0] using hxP 0) hy)
        funext j
        exact congrFun hxeq (j + 1)
      · rintro ⟨h1, y, hy⟩
        have hxeq := huniq (fun n => match n with | 0 => false | k + 1 => y k)
          (hlift false y h1 hy)
        have h0' := congrFun hxeq 0
        simp [hx0] at h0'
  have hf_m : Measurable (fun ξ : List Bool → Bool => fun v => ξ (false :: v)) :=
    measurable_pi_lambda _ fun v => measurable_pi_apply (false :: v)
  have ht_m : Measurable (fun ξ : List Bool → Bool => fun v => ξ (true :: v)) :=
    measurable_pi_lambda _ fun v => measurable_pi_apply (true :: v)
  have hEm : MeasurableSet E :=
    ((hf_m measurableSet_branchUnique).inter (ht_m measurableSet_branchSurv.compl)).union
      ((ht_m measurableSet_branchUnique).inter (hf_m measurableSet_branchSurv.compl))
  have hEdep : ∀ ξ₁ ξ₂ : List Bool → Bool,
      (∀ u, u ≠ [] → ξ₁ u = ξ₂ u) → (ξ₁ ∈ E ↔ ξ₂ ∈ E) := by
    intro ξ₁ ξ₂ heq
    have hL : (fun v => ξ₁ (false :: v)) = (fun v => ξ₂ (false :: v)) :=
      funext fun v => heq (false :: v) (List.cons_ne_nil _ _)
    have hR : (fun v => ξ₁ (true :: v)) = (fun v => ξ₂ (true :: v)) :=
      funext fun v => heq (true :: v) (List.cons_ne_nil _ _)
    simp only [E, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, hL, hR]
  have hle1 : percP branchUnique ≤ ENNReal.ofReal (3 / 4 : ℝ) * percP E := by
    rw [← percP_root_and_children hEm hEdep]
    exact measure_mono hsub
  have hE_le : percP E ≤
      percP branchUnique * ENNReal.ofReal (1 / 3 : ℝ) +
      ENNReal.ofReal (1 / 3 : ℝ) * percP branchUnique := by
    refine (measure_union_le _ _).trans ?_
    have h1 := percP_branchSurv_indep_children measurableSet_branchUnique
      measurableSet_branchSurv.compl
    have h2 := percP_branchSurv_indep_children measurableSet_branchSurv.compl
      measurableSet_branchUnique
    rw [percP_branchSurv.2] at h1 h2
    rw [h1]
    have hswap :
        ({ξ : List Bool → Bool | (fun v => ξ (true :: v)) ∈ branchUnique} ∩
         {ξ : List Bool → Bool | (fun v => ξ (false :: v)) ∈ branchSurvᶜ}) =
        ({ξ : List Bool → Bool | (fun v => ξ (false :: v)) ∈ branchSurvᶜ} ∩
         {ξ : List Bool → Bool | (fun v => ξ (true :: v)) ∈ branchUnique}) := Set.inter_comm _ _
    rw [hswap, h2]
  have hle2 : percP branchUnique ≤ ENNReal.ofReal (1 / 2 : ℝ) * percP branchUnique := by
    calc percP branchUnique
        ≤ ENNReal.ofReal (3 / 4 : ℝ) * percP E := hle1
      _ ≤ ENNReal.ofReal (3 / 4 : ℝ) *
            (percP branchUnique * ENNReal.ofReal (1 / 3 : ℝ) +
             ENNReal.ofReal (1 / 3 : ℝ) * percP branchUnique) := by gcongr
      _ = ENNReal.ofReal (1 / 2 : ℝ) * percP branchUnique := by
            have hadd : percP branchUnique * ENNReal.ofReal (1 / 3 : ℝ) +
                ENNReal.ofReal (1 / 3 : ℝ) * percP branchUnique =
                ENNReal.ofReal (2 / 3 : ℝ) * percP branchUnique := by
              rw [mul_comm (percP branchUnique), ← add_mul,
                ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
              norm_num
            rw [hadd, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
            norm_num
  have hreal : (percP branchUnique).toReal ≤ (1 / 2 : ℝ) * (percP branchUnique).toReal := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top percP _)) hle2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h
  have hzero : (percP branchUnique).toReal = 0 := by
    linarith [ENNReal.toReal_nonneg (a := percP branchUnique)]
  rw [ENNReal.toReal_eq_zero_iff] at hzero
  exact hzero.resolve_right (measure_ne_top percP _)

private lemma percP_uniqueInCyl_zero (w : List Bool) :
    percP (percCompact ⁻¹' uniqueInCyl w) = 0 := by
  have _ : IsProbabilityMeasure percP := isProbabilityMeasure_percP
  have hnil : percP {ξ : List Bool → Bool | ∃! x : ℕ → Bool, x ∈ percSet ξ} = 0 := by
    let E : Set (List Bool → Bool) :=
      ({ξ : List Bool → Bool | (fun v => ξ (false :: v)) ∈ branchUnique} ∩
       {ξ : List Bool → Bool | (fun v => ξ (true :: v)) ∈ branchSurvᶜ}) ∪
      ({ξ : List Bool → Bool | (fun v => ξ (true :: v)) ∈ branchUnique} ∩
       {ξ : List Bool → Bool | (fun v => ξ (false :: v)) ∈ branchSurvᶜ})
    have hsub : {ξ : List Bool → Bool | ∃! x : ℕ → Bool, x ∈ percSet ξ} ⊆ E := by
      intro ξ ⟨x, hxP, huniq⟩
      have htail : ∀ y : ℕ → Bool, ∀ k : ℕ,
          wordOf y (k + 2) = y 0 :: wordOf (fun j => y (j + 1)) (k + 1) := by
        intro y k
        apply List.ext_getElem
        · simp [wordOf]
        · intro i hi1 hi2
          cases i with
          | zero => simp [wordOf]
          | succ j => simp [wordOf]
      have hlift : ∀ (b : Bool) (y : ℕ → Bool),
          ξ [b] = true → y ∈ percSet (fun v => ξ (b :: v)) →
          (fun n => match n with | 0 => b | k + 1 => y k) ∈ percSet ξ := by
        intro b y hb hy n
        cases n with
        | zero => simpa [wordOf] using hb
        | succ k =>
          have h1 : wordOf (fun m => match m with | 0 => b | j + 1 => y j) (k + 2) =
              b :: wordOf y (k + 1) := by
            simpa using htail (fun m => match m with | 0 => b | j + 1 => y j) k
          rw [h1]; exact hy k
      cases hx0 : x 0
      · left
        refine ⟨⟨by simpa [wordOf, hx0] using hxP 0, fun j => x (j + 1), fun k => ?_, ?_⟩, ?_⟩
        · have := hxP (k + 1); rw [htail x k, hx0] at this; exact this
        · intro y hy
          have hxeq := huniq (fun n => match n with | 0 => false | k + 1 => y k)
            (hlift false y (by simpa [wordOf, hx0] using hxP 0) hy)
          funext j; exact congrFun hxeq (j + 1)
        · rintro ⟨h1, y, hy⟩
          have hxeq := huniq (fun n => match n with | 0 => true | k + 1 => y k)
            (hlift true y h1 hy)
          have h0' := congrFun hxeq 0; simp [hx0] at h0'
      · right
        refine ⟨⟨by simpa [wordOf, hx0] using hxP 0, fun j => x (j + 1), fun k => ?_, ?_⟩, ?_⟩
        · have := hxP (k + 1); rw [htail x k, hx0] at this; exact this
        · intro y hy
          have hxeq := huniq (fun n => match n with | 0 => true | k + 1 => y k)
            (hlift true y (by simpa [wordOf, hx0] using hxP 0) hy)
          funext j; exact congrFun hxeq (j + 1)
        · rintro ⟨h1, y, hy⟩
          have hxeq := huniq (fun n => match n with | 0 => false | k + 1 => y k)
            (hlift false y h1 hy)
          have h0' := congrFun hxeq 0; simp [hx0] at h0'
    refine measure_mono_null hsub ?_
    refine le_antisymm ((measure_union_le _ _).trans ?_) zero_le
    have h1 := percP_branchSurv_indep_children measurableSet_branchUnique
      measurableSet_branchSurv.compl
    have h2 := percP_branchSurv_indep_children measurableSet_branchSurv.compl
      measurableSet_branchUnique
    rw [percP_branchUnique_zero, zero_mul] at h1
    rw [percP_branchUnique_zero, mul_zero] at h2
    have hswap :
        ({ξ : List Bool → Bool | (fun v => ξ (true :: v)) ∈ branchUnique} ∩
         {ξ : List Bool → Bool | (fun v => ξ (false :: v)) ∈ branchSurvᶜ}) =
        ({ξ : List Bool → Bool | (fun v => ξ (false :: v)) ∈ branchSurvᶜ} ∩
         {ξ : List Bool → Bool | (fun v => ξ (true :: v)) ∈ branchUnique}) := Set.inter_comm _ _
    rw [h1, hswap, h2, add_zero]
  have hsub_w : percCompact ⁻¹' uniqueInCyl w ⊆
      (fun ξ : List Bool → Bool => fun u => ξ (w ++ u)) ⁻¹'
        {η : List Bool → Bool | ∃! y : ℕ → Bool, y ∈ percSet η} := by
    intro ξ ⟨x, ⟨hxP, hxw⟩, huniq⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have happ_x : ∀ n : ℕ, w ++ wordOf (fun j => x (w.length + j)) (n + 1) =
        wordOf x (w.length + n + 1) := by
      intro n
      apply List.ext_getElem
      · simp [wordOf, add_assoc]
      · intro i hi1 hi2
        by_cases hiw : i < w.length
        · rw [List.getElem_append_left hiw]
          have h1 := hxw ⟨i, hiw⟩
          rw [List.get_eq_getElem] at h1
          simp only [wordOf, List.getElem_ofFn]
          exact h1.symm
        · push Not at hiw
          rw [List.getElem_append_right hiw]
          simp only [wordOf, List.getElem_ofFn]; congr 1; omega
    refine ⟨fun j => x (w.length + j), fun n => ?_, fun y hy => ?_⟩
    · change ξ (w ++ wordOf (fun j => x (w.length + j)) (n + 1)) = true
      rw [happ_x n]; exact hxP (w.length + n)
    · let z : ℕ → Bool := fun i => if h : i < w.length then w.get ⟨i, h⟩ else y (i - w.length)
      have hzP : z ∈ percSet ξ := by
        intro n
        by_cases hn : n < w.length
        · have h1 : wordOf z (n + 1) = wordOf x (n + 1) := by
            apply List.ext_getElem
            · simp [wordOf]
            · intro i hi1 hi2
              have hiw : i < w.length := by rw [wordOf_length] at hi1; omega
              have h1 := hxw ⟨i, hiw⟩
              rw [List.get_eq_getElem] at h1
              simp only [wordOf, List.getElem_ofFn, z, hiw, ↓reduceDIte, List.get_eq_getElem]
              exact h1.symm
          rw [h1]; exact hxP n
        · push Not at hn
          have happ_z : w ++ wordOf y (n - w.length + 1) = wordOf z (n + 1) := by
            apply List.ext_getElem
            · simp [wordOf]; omega
            · intro i hi1 hi2
              by_cases hiw : i < w.length
              · rw [List.getElem_append_left hiw]
                simp only [wordOf, List.getElem_ofFn, z, hiw, ↓reduceDIte, List.get_eq_getElem]
              · push Not at hiw
                rw [List.getElem_append_right hiw]
                simp only [wordOf, List.getElem_ofFn, z, Nat.not_lt_of_ge hiw, ↓reduceDIte]
          rw [← happ_z]
          exact hy (n - w.length)
      have hzw : z ∈ OMA.S_mo_180678_c2.cyl w := fun ⟨i, hi⟩ => by simp [z, hi]
      have hzx := huniq z ⟨hzP, hzw⟩
      funext j
      have h1 := congrFun hzx (w.length + j)
      have hnot : ¬ w.length + j < w.length := by omega
      simpa [z, hnot] using h1
  let _ : MeasurableSpace (Compacts (ℕ → Bool)) := borel (Compacts (ℕ → Bool))
  have hm_nil : MeasurableSet {η : List Bool → Bool | ∃! y : ℕ → Bool, y ∈ percSet η} := by
    have : {η : List Bool → Bool | ∃! y : ℕ → Bool, y ∈ percSet η} =
        percCompact ⁻¹' uniqueInCyl [] := by
      ext η
      simp [uniqueInCyl, percCompact, OMA.S_mo_180678_c2.cyl]
      rfl
    rw [this]; exact measurable_percCompact (measurableSet_uniqueInCyl [])
  have hshift : percP.map (fun ξ : List Bool → Bool => fun u => ξ (w ++ u)) = percP :=
    percP_map_inj (fun u => w ++ u) (List.append_right_injective w)
  have hm_shift : Measurable (fun ξ : List Bool → Bool => fun u => ξ (w ++ u)) :=
    measurable_pi_lambda _ fun u => measurable_pi_apply (w ++ u)
  refine measure_mono_null hsub_w ?_
  rw [← Measure.map_apply hm_shift hm_nil, hshift]
  exact hnil

private lemma part3 :
    (OMA.S_mo_180678_c2.cantorMeasure.map
        (fun x : ℕ → Bool => (OMA.S_mo_180678_c2.cantorToIcc x : ℝ)) =
        volume.restrict (Set.Icc (0 : ℝ) 1) ∧
      ∃ hbin : Continuous OMA.S_mo_180678_c2.cantorToIcc,
      letI : MeasurableSpace (Compacts (ℕ → Bool)) := borel (Compacts (ℕ → Bool))
      letI : MeasurableSpace (Compacts (Set.Icc (0 : ℝ) 1)) :=
        borel (Compacts (Set.Icc (0 : ℝ) 1))
      ∃ νC : Measure (Compacts (ℕ → Bool)),
        IsProbabilityMeasure νC ∧
        (∀ w : List Bool, 0 < w.length →
          OMA.S_mo_180678_c2.cantorMeasure (OMA.S_mo_180678_c2.cyl w) =
            ENNReal.ofReal ((1 / 2 : ℝ) ^ w.length) ∧
          νC {K : Compacts (ℕ → Bool) |
              ((K : Set (ℕ → Bool)) ∩ OMA.S_mo_180678_c2.cyl w).Nonempty} =
            ENNReal.ofReal ((8 / 9 : ℝ) * (3 / 4 : ℝ) ^ w.length)) ∧
        (∀ (a : ℕ → Bool) (ha : Continuous fun x : ℕ → Bool => fun n => xor (x n) (a n)),
          νC.map (Compacts.map (fun x : ℕ → Bool => fun n => xor (x n) (a n)) ha) = νC) ∧
        (∀ V : Set (Compacts (ℕ → Bool)), IsOpen V → V.Nonempty → 0 < νC V) ∧
        νC {K : Compacts (ℕ → Bool) |
            (K : Set (ℕ → Bool)).Nonempty ∧ (K : Set (ℕ → Bool)).Countable} = 0 ∧
        νC {K : Compacts (ℕ → Bool) | ¬ (K : Set (ℕ → Bool)).Countable} =
          ENNReal.ofReal (8 / 9) ∧
        let νI := νC.map (Compacts.map OMA.S_mo_180678_c2.cantorToIcc hbin)
        IsProbabilityMeasure νI ∧
        (∀ V : Set (Compacts (Set.Icc (0 : ℝ) 1)), IsOpen V → V.Nonempty → 0 < νI V) ∧
        νI {K : Compacts (Set.Icc (0 : ℝ) 1) |
            (K : Set (Set.Icc (0 : ℝ) 1)).Nonempty ∧ (K : Set (Set.Icc (0 : ℝ) 1)).Countable} = 0 ∧
        νI {K : Compacts (Set.Icc (0 : ℝ) 1) |
            ¬ (K : Set (Set.Icc (0 : ℝ) 1)).Countable} = ENNReal.ofReal (8 / 9)) := by
  refine ⟨cantorMeasure_map_cantorToIcc, continuous_cantorToIcc, ?_⟩
  let _ : MeasurableSpace (Compacts (ℕ → Bool)) := borel (Compacts (ℕ → Bool))
  let _ : MeasurableSpace (Compacts (Set.Icc (0 : ℝ) 1)) := borel (Compacts (Set.Icc (0 : ℝ) 1))
  have _ : BorelSpace (Compacts (ℕ → Bool)) := ⟨rfl⟩
  have _ : BorelSpace (Compacts (Set.Icc (0 : ℝ) 1)) := ⟨rfl⟩
  have _ : IsProbabilityMeasure percP := isProbabilityMeasure_percP
  have _ : IsCompletelyMetrizableSpace Bool :=
    ((continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℝ) else 0)).isClosedEmbedding
      fun a b h => by cases a <;> cases b <;> first | rfl | simp at h).IsCompletelyMetrizableSpace
  let νC : Measure (Compacts (ℕ → Bool)) := percP.map percCompact
  have hprobC : IsProbabilityMeasure νC :=
    Measure.isProbabilityMeasure_map measurable_percCompact.aemeasurable
  let isoC : Set (Compacts (ℕ → Bool)) := ⋃ w : List Bool, uniqueInCyl w
  have hisoC_m : MeasurableSet isoC := MeasurableSet.iUnion measurableSet_uniqueInCyl
  have hisoC_zero : νC isoC = 0 := by
    dsimp only [νC, isoC]
    rw [Measure.map_apply measurable_percCompact hisoC_m, Set.preimage_iUnion]
    exact measure_iUnion_null percP_uniqueInCyl_zero
  have hC_perf : ∀ K : Compacts (ℕ → Bool), (K : Set (ℕ → Bool)).Nonempty → K ∉ isoC →
      ¬ (K : Set (ℕ → Bool)).Countable := by
    intro K hne hnot
    refine perfect_not_countable ⟨K.isCompact.isClosed, ?_⟩ hne
    rw [preperfect_iff_nhds]
    intro x hxK U hU
    obtain ⟨V, ⟨w, rfl⟩, hxw, hVU⟩ := isTopologicalBasis_cyl.mem_nhds_iff.mp hU
    by_contra hnone
    push Not at hnone
    apply hnot
    refine Set.mem_iUnion.mpr ⟨w, x, ⟨hxK, hxw⟩, fun y ⟨hyK, hyw⟩ => ?_⟩
    exact hnone y ⟨hVU hyw, hyK⟩
  have hC_ne : νC {K : Compacts (ℕ → Bool) | (K : Set (ℕ → Bool)).Nonempty} =
      ENNReal.ofReal (8 / 9 : ℝ) := by
    have hm : MeasurableSet {K : Compacts (ℕ → Bool) | (K : Set (ℕ → Bool)).Nonempty} := by
      have : {K : Compacts (ℕ → Bool) | (K : Set (ℕ → Bool)).Nonempty} =
          {K : Compacts (ℕ → Bool) | ((K : Set (ℕ → Bool)) ∩ Set.univ).Nonempty} := by
        ext K; simp
      rw [this]; exact (Compacts.isOpen_inter_nonempty_of_isOpen isOpen_univ).measurableSet
    dsimp only [νC]
    rw [Measure.map_apply measurable_percCompact hm]
    exact percP_nonempty.1
  have hC_count0 : νC {K : Compacts (ℕ → Bool) |
      (K : Set (ℕ → Bool)).Nonempty ∧ (K : Set (ℕ → Bool)).Countable} = 0 := by
    refine measure_mono_null (fun K ⟨hne, hc⟩ => ?_) hisoC_zero
    by_contra hnot
    exact hC_perf K hne hnot hc
  have hC_uncount : νC {K : Compacts (ℕ → Bool) | ¬ (K : Set (ℕ → Bool)).Countable} =
      ENNReal.ofReal (8 / 9 : ℝ) := by
    have hsub1 : {K : Compacts (ℕ → Bool) | (K : Set (ℕ → Bool)).Nonempty} \ isoC ⊆
        {K : Compacts (ℕ → Bool) | ¬ (K : Set (ℕ → Bool)).Countable} :=
      fun K ⟨hne, hnot⟩ => hC_perf K hne hnot
    have hsub2 : {K : Compacts (ℕ → Bool) | ¬ (K : Set (ℕ → Bool)).Countable} ⊆
        {K : Compacts (ℕ → Bool) | (K : Set (ℕ → Bool)).Nonempty} := by
      intro K hnc
      by_contra hempty
      simp only [Set.mem_ofPred_eq, Set.not_nonempty_iff_eq_empty] at hempty
      exact hnc (hempty ▸ Set.countable_empty)
    have hdiff : νC ({K : Compacts (ℕ → Bool) | (K : Set (ℕ → Bool)).Nonempty} \ isoC) =
        ENNReal.ofReal (8 / 9 : ℝ) := by
      rw [measure_sdiff_null hisoC_zero, hC_ne]
    exact le_antisymm ((measure_mono hsub2).trans_eq hC_ne) (hdiff ▸ measure_mono hsub1)
  let mapI : Compacts (ℕ → Bool) → Compacts (Set.Icc (0 : ℝ) 1) :=
    Compacts.map OMA.S_mo_180678_c2.cantorToIcc continuous_cantorToIcc
  have hmapI_cont : Continuous mapI := continuous_cantorToIcc.compacts_map
  have hmapI_meas : Measurable mapI := hmapI_cont.measurable
  let νI : Measure (Compacts (Set.Icc (0 : ℝ) 1)) := νC.map mapI
  have hprobI : IsProbabilityMeasure νI :=
    Measure.isProbabilityMeasure_map hmapI_meas.aemeasurable
  let Urat (a b : ℚ) : Set (Set.Icc (0 : ℝ) 1) :=
    {y : Set.Icc (0 : ℝ) 1 | (a : ℝ) < (y : ℝ) ∧ (y : ℝ) < (b : ℝ)}
  have hUrat_open : ∀ a b : ℚ, IsOpen (Urat a b) := fun a b =>
    (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  let isoI : Set (Compacts (Set.Icc (0 : ℝ) 1)) :=
    ⋃ (a : ℚ) (b : ℚ),
      {L : Compacts (Set.Icc (0 : ℝ) 1) | ∃! y, y ∈ (L : Set (Set.Icc (0 : ℝ) 1)) ∩ Urat a b}
  have hisoI_m : MeasurableSet isoI := by
    refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => ?_
    have heq : {L : Compacts (Set.Icc (0 : ℝ) 1) |
          ∃! y, y ∈ (L : Set (Set.Icc (0 : ℝ) 1)) ∩ Urat a b} =
        {L : Compacts (Set.Icc (0 : ℝ) 1) |
          ((L : Set (Set.Icc (0 : ℝ) 1)) ∩ Urat a b).Nonempty} \
        ⋃ q : ℚ,
          ({L : Compacts (Set.Icc (0 : ℝ) 1) |
              ((L : Set (Set.Icc (0 : ℝ) 1)) ∩
                (Urat a b ∩ {y : Set.Icc (0 : ℝ) 1 | (y : ℝ) < (q : ℝ)})).Nonempty} ∩
           {L : Compacts (Set.Icc (0 : ℝ) 1) |
              ((L : Set (Set.Icc (0 : ℝ) 1)) ∩
                (Urat a b ∩ {y : Set.Icc (0 : ℝ) 1 | (q : ℝ) < (y : ℝ)})).Nonempty}) := by
      ext L
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion, Set.mem_inter_iff, not_exists,
        not_and]
      constructor
      · rintro ⟨y, hy, huniq⟩
        refine ⟨⟨y, hy⟩, fun q ⟨y₁, hy₁L, hy₁U, hy₁lt⟩ ⟨y₂, hy₂L, hy₂U, hy₂gt⟩ => ?_⟩
        have h1 : y₁ = y := huniq y₁ ⟨hy₁L, hy₁U⟩
        have h2 : y₂ = y := huniq y₂ ⟨hy₂L, hy₂U⟩
        subst h1; subst h2
        simp only [Set.mem_ofPred_eq] at hy₁lt hy₂gt
        linarith
      · rintro ⟨⟨y, hyL, hyU⟩, hno⟩
        refine ⟨y, ⟨hyL, hyU⟩, fun z ⟨hzL, hzU⟩ => ?_⟩
        by_contra hzy
        have hne : (z : ℝ) ≠ (y : ℝ) := fun h => hzy (Subtype.ext h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨q, hzq, hqy⟩ := exists_rat_btwn hlt
          exact hno q ⟨z, hzL, hzU, hzq⟩ ⟨y, hyL, hyU, hqy⟩
        · obtain ⟨q, hyq, hqz⟩ := exists_rat_btwn hgt
          exact hno q ⟨y, hyL, hyU, hyq⟩ ⟨z, hzL, hzU, hqz⟩
    rw [heq]
    refine (Compacts.isOpen_inter_nonempty_of_isOpen (hUrat_open a b)).measurableSet.diff ?_
    refine MeasurableSet.iUnion fun q => ?_
    have ho1 : IsOpen (Urat a b ∩ {y : Set.Icc (0 : ℝ) 1 | (y : ℝ) < (q : ℝ)}) :=
      (hUrat_open a b).inter (isOpen_lt continuous_subtype_val continuous_const)
    have ho2 : IsOpen (Urat a b ∩ {y : Set.Icc (0 : ℝ) 1 | (q : ℝ) < (y : ℝ)}) :=
      (hUrat_open a b).inter (isOpen_lt continuous_const continuous_subtype_val)
    exact (Compacts.isOpen_inter_nonempty_of_isOpen ho1).measurableSet.inter
      (Compacts.isOpen_inter_nonempty_of_isOpen ho2).measurableSet
  have hisoI_zero : νI isoI = 0 := by
    dsimp only [νI]
    rw [Measure.map_apply hmapI_meas hisoI_m]
    refine measure_mono_null ?_ hisoC_zero
    intro K hK
    simp only [Set.mem_preimage, isoI, Set.mem_iUnion, Set.mem_ofPred_eq] at hK
    obtain ⟨a, b, y, ⟨hyimg, hyU⟩, huniq⟩ := hK
    simp only [mapI, Compacts.coe_map] at hyimg huniq
    obtain ⟨x, hxK, hxy⟩ := hyimg
    let pre : Set (ℕ → Bool) := (K : Set (ℕ → Bool)) ∩ OMA.S_mo_180678_c2.cantorToIcc ⁻¹' Urat a b
    have hpre_sub : pre ⊆ {z : ℕ → Bool | (OMA.S_mo_180678_c2.cantorToIcc z : ℝ) = (y : ℝ)} := by
      intro z ⟨hzK, hzU⟩
      have hzeq : OMA.S_mo_180678_c2.cantorToIcc z = y :=
        huniq (OMA.S_mo_180678_c2.cantorToIcc z) ⟨⟨z, hzK, rfl⟩, hzU⟩
      exact congrArg Subtype.val hzeq
    have hpre_fin : pre.Finite := (cantorToIcc_preimage_singleton_finite (y : ℝ)).subset hpre_sub
    let W : Set (ℕ → Bool) :=
      (OMA.S_mo_180678_c2.cantorToIcc ⁻¹' Urat a b) \ (pre \ {x})
    have hWo : IsOpen W :=
      ((hUrat_open a b).preimage continuous_cantorToIcc).sdiff
        (hpre_fin.subset Set.sdiff_subset).isClosed
    have hxW : x ∈ W := ⟨by simpa [hxy] using hyU, fun h => h.2 rfl⟩
    obtain ⟨V, ⟨w, rfl⟩, hxw, hVW⟩ := isTopologicalBasis_cyl.mem_nhds_iff.mp (hWo.mem_nhds hxW)
    refine Set.mem_iUnion.mpr ⟨w, x, ⟨hxK, hxw⟩, fun z ⟨hzK, hzw⟩ => ?_⟩
    have hzW := hVW hzw
    by_contra hzx
    exact hzW.2 ⟨⟨hzK, hzW.1⟩, hzx⟩
  have hI_perf : ∀ L : Compacts (Set.Icc (0 : ℝ) 1), (L : Set (Set.Icc (0 : ℝ) 1)).Nonempty →
      L ∉ isoI → ¬ (L : Set (Set.Icc (0 : ℝ) 1)).Countable := by
    intro L hne hnot
    refine perfect_not_countable ⟨L.isCompact.isClosed, ?_⟩ hne
    rw [preperfect_iff_nhds]
    intro y hyL U hU
    rw [Metric.mem_nhds_iff] at hU
    obtain ⟨ε, hε, hball⟩ := hU
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (sub_lt_self (y : ℝ) hε)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (lt_add_of_pos_right (y : ℝ) hε)
    by_contra hnone
    push Not at hnone
    apply hnot
    refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, y, ⟨hyL, ha2, hb1⟩, fun z ⟨hzL, hza, hzb⟩ => ?_⟩⟩
    have hdist : dist z y < ε := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      constructor <;> linarith
    exact hnone z ⟨hball hdist, hzL⟩
  have hI_ne : νI {L : Compacts (Set.Icc (0 : ℝ) 1) | (L : Set (Set.Icc (0 : ℝ) 1)).Nonempty} =
      ENNReal.ofReal (8 / 9 : ℝ) := by
    have hm : MeasurableSet
        {L : Compacts (Set.Icc (0 : ℝ) 1) | (L : Set (Set.Icc (0 : ℝ) 1)).Nonempty} := by
      have : {L : Compacts (Set.Icc (0 : ℝ) 1) | (L : Set (Set.Icc (0 : ℝ) 1)).Nonempty} =
          {L : Compacts (Set.Icc (0 : ℝ) 1) |
            ((L : Set (Set.Icc (0 : ℝ) 1)) ∩ Set.univ).Nonempty} := by
        ext L; simp
      rw [this]; exact (Compacts.isOpen_inter_nonempty_of_isOpen isOpen_univ).measurableSet
    dsimp only [νI]
    rw [Measure.map_apply hmapI_meas hm]
    have hpre : mapI ⁻¹'
        {L : Compacts (Set.Icc (0 : ℝ) 1) | (L : Set (Set.Icc (0 : ℝ) 1)).Nonempty} =
        {K : Compacts (ℕ → Bool) | (K : Set (ℕ → Bool)).Nonempty} := by
      ext K
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, mapI, Compacts.coe_map, Set.image_nonempty]
    rw [hpre, hC_ne]
  have hI_count0 : νI {L : Compacts (Set.Icc (0 : ℝ) 1) |
      (L : Set (Set.Icc (0 : ℝ) 1)).Nonempty ∧ (L : Set (Set.Icc (0 : ℝ) 1)).Countable} = 0 := by
    refine measure_mono_null (fun L ⟨hne, hc⟩ => ?_) hisoI_zero
    by_contra hnot
    exact hI_perf L hne hnot hc
  have hI_uncount : νI {L : Compacts (Set.Icc (0 : ℝ) 1) |
      ¬ (L : Set (Set.Icc (0 : ℝ) 1)).Countable} = ENNReal.ofReal (8 / 9 : ℝ) := by
    have hsub1 : {L : Compacts (Set.Icc (0 : ℝ) 1) | (L : Set (Set.Icc (0 : ℝ) 1)).Nonempty} \ isoI ⊆
        {L : Compacts (Set.Icc (0 : ℝ) 1) | ¬ (L : Set (Set.Icc (0 : ℝ) 1)).Countable} :=
      fun L ⟨hne, hnot⟩ => hI_perf L hne hnot
    have hsub2 : {L : Compacts (Set.Icc (0 : ℝ) 1) | ¬ (L : Set (Set.Icc (0 : ℝ) 1)).Countable} ⊆
        {L : Compacts (Set.Icc (0 : ℝ) 1) | (L : Set (Set.Icc (0 : ℝ) 1)).Nonempty} := by
      intro L hnc
      by_contra hempty
      simp only [Set.mem_ofPred_eq, Set.not_nonempty_iff_eq_empty] at hempty
      exact hnc (hempty ▸ Set.countable_empty)
    have hdiff : νI ({L : Compacts (Set.Icc (0 : ℝ) 1) |
          (L : Set (Set.Icc (0 : ℝ) 1)).Nonempty} \ isoI) =
        ENNReal.ofReal (8 / 9 : ℝ) := by
      rw [measure_sdiff_null hisoI_zero, hI_ne]
    exact le_antisymm ((measure_mono hsub2).trans_eq hI_ne) (hdiff ▸ measure_mono hsub1)
  refine ⟨νC, hprobC, ?_, percP_xor_invariant, perc_full_support, hC_count0, hC_uncount,
    hprobI, ?_, hI_count0, hI_uncount⟩
  · intro w _
    refine ⟨cantorMeasure_cyl w, ?_⟩
    dsimp only [νC]
    rw [Measure.map_apply measurable_percCompact
      (Compacts.isOpen_inter_nonempty_of_isOpen (isOpen_cyl w)).measurableSet]
    exact percP_hit_cyl w
  · intro V hVo ⟨L, hLV⟩
    rw [Measure.map_apply hmapI_meas hVo.measurableSet]
    refine perc_full_support (mapI ⁻¹' V) (hVo.preimage hmapI_cont) ?_
    let K : Compacts (ℕ → Bool) :=
      ⟨OMA.S_mo_180678_c2.cantorToIcc ⁻¹' (L : Set (Set.Icc (0 : ℝ) 1)),
        (L.isCompact.isClosed.preimage continuous_cantorToIcc).isCompact⟩
    refine ⟨K, ?_⟩
    have hKL : mapI K = L := by
      apply SetLike.coe_injective
      simp only [mapI, Compacts.coe_map, K, Compacts.coe_mk]
      exact Set.image_preimage_eq (L : Set _) surjective_cantorToIcc
    simpa [hKL] using hLV

end OMA_mo_180678_c2

theorem OMA.solution : type_of% @OMA.S_mo_180678_c2.main :=
  ⟨OMA_mo_180678_c2.part1, OMA_mo_180678_c2.part2, OMA_mo_180678_c2.part3⟩

