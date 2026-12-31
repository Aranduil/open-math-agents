import OMAStatements.S_mo_294379_c2

namespace OMA.P_mo_294379_c2

open OMA.S_mo_294379_c2 Filter Topology Cardinal

abbrev W := (aleph 1).ord.ToType

theorem hc (a : W) : (Set.Iic a).Countable := by
  rw [← Set.Iio_insert]
  exact ((countable_iff_lt_aleph_one _).2 (mk_Iio_toType_ord_lt a)).insert a

theorem hb (s : Set W) (hs : s.Countable) : ∃ a, ∀ x ∈ s, x < a :=
  not_isCofinal_iff.1 fun h => (Order.cof_le h).not_gt <| by
    rw [Ordinal.cof_toType, isRegular_aleph_one.cof_ord]
    exact hs.le_aleph0.trans_lt aleph0_lt_aleph_one

instance : Nonempty W := ⟨(hb ∅ Set.countable_empty).choose⟩

def Cl (g : W → W) : Set W := {d | (∃ b, b < d) ∧ ∀ b < d, g b < d}

theorem cl_max {g g' : W → W} {d : W} (h : d ∈ Cl fun b => max (g b) (g' b)) : d ∈ Cl g ∧ d ∈ Cl g' :=
  ⟨⟨h.1, fun b hb => (max_lt_iff.1 (h.2 b hb)).1⟩, h.1, fun b hb => (max_lt_iff.1 (h.2 b hb)).2⟩

theorem cl_diag (G : ℕ → W → W → W) : ∃ h, ∀ d ∈ Cl h, ∀ n, ∀ a < d, d ∈ Cl (G n a) := by
  choose h hh using fun c : W =>
    hb _ (Set.countable_iUnion fun n => ((hc c).prod (hc c)).image fun p => G n p.1 p.2)
  exact ⟨h, fun d hd n a had => ⟨hd.1, fun b hbd => (hh (max a b) _ (Set.mem_iUnion.2
    ⟨n, (a, b), ⟨le_max_left a b, le_max_right a b⟩, rfl⟩)).trans (hd.2 _ (max_lt had hbd))⟩⟩

theorem cl_nonempty (g : W → W) : ∃ d, d ∈ Cl g := by
  choose h hh using fun c => hb _ (((hc c).image g).insert c)
  let u n := h^[n] (Classical.arbitrary W)
  obtain ⟨d, hd, hm⟩ := wellFounded_lt.has_min {d | ∀ n, u n < d} <|
    (hb _ (Set.countable_range u)).imp fun a ha n => ha _ ⟨n, rfl⟩
  refine ⟨d, ⟨_, hd 0⟩, fun b hbd => ?_⟩
  obtain ⟨n, hn⟩ := not_forall.1 fun h => hm b h hbd
  exact (hh _ _ (Set.mem_insert_of_mem _ ⟨b, not_lt.1 hn, rfl⟩)).trans
    (Function.iterate_succ_apply' h n _ ▸ hd (n+1))

instance : TopologicalSpace (Option W) where
  IsOpen U := none ∈ U → ∃ g, ∀ d ∈ Cl g, some d ∈ U
  isOpen_univ _ := ⟨id, fun _ _ => trivial⟩
  isOpen_inter _ _ hs ht h := by
    obtain ⟨g, hg⟩ := hs h.1
    obtain ⟨g', hg'⟩ := ht h.2
    exact ⟨_, fun d hd => ⟨hg d (cl_max hd).1, hg' d (cl_max hd).2⟩⟩
  isOpen_sUnion _ hs := fun ⟨t, ht, h⟩ =>
    let ⟨g, hg⟩ := hs t ht h
    ⟨g, fun d hd => ⟨t, ht, hg d hd⟩⟩

theorem usc_iff (f : Option W → ℝ) :
    UpperSemicontinuous f ↔ ∃ g, ∀ d ∈ Cl g, f (some d) ≤ f none := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  refine ⟨fun h => ?_, fun ⟨g, hg⟩ _ hy => ⟨g, fun d hd => (hg d hd).trans_lt hy⟩⟩
  obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictAnti_tendsto (f none)
  choose G hG using fun n => h (u n) (hu n)
  obtain ⟨g, hg⟩ := cl_diag fun n _ => G n
  exact ⟨g, fun d hd => ge_of_tendsto' hlim fun n => (hG n d (hg d hd n _ hd.1.choose_spec)).le⟩

instance : T1Space (Option W) := ⟨fun x => ⟨fun h => by
  rcases x with _ | c
  · exact absurd rfl h
  · exact ⟨fun _ => c, fun d hd e => (hd.2 _ hd.1.choose_spec).ne' (Option.some.inj e)⟩⟩⟩

instance : NormalSpace (Option W) := ⟨fun s t hs ht h => by
  by_cases hn : none ∈ s
  · exact ⟨tᶜ, t, ht.isOpen_compl, fun h' => absurd h' (h.notMem_of_mem_left hn),
      h.subset_compl_right, subset_rfl, disjoint_compl_left⟩
  · exact ⟨s, sᶜ, fun h' => absurd h' hn, hs.isOpen_compl, subset_rfl, h.subset_compl_left,
      disjoint_compl_right⟩⟩

instance : T4Space (Option W) := {}

/-- a continuous function on the function space is determined near a point by countably many
coordinates -/
theorem countable_det {Y Z : Type} [TopologicalSpace Y] [MetricSpace Z] {R : Set ℝ} (G : USC Y R → Z)
    (hG : Continuous G) (y : USC Y R) :
    ∃ A : Set Y, A.Countable ∧ ∀ y' : USC Y R, (∀ x ∈ A, y'.1 x = y.1 x) → G y' = G y := by
  have key : ∀ n : ℕ, ∃ F : Set Y, F.Finite ∧ ∀ y' : USC Y R, (∀ x ∈ F, y'.1 x = y.1 x) →
      dist (G y') (G y) < 1 / (n + 1) := by
    intro n
    have := hG.continuousAt (x := y) (Metric.ball_mem_nhds _ (Nat.one_div_pos_of_nat (n := n)))
    rw [nhds_subtype_eq_comap, nhds_pi] at this
    obtain ⟨t, ht, hts⟩ := this
    obtain ⟨I, hI, u, hu, hut⟩ := Filter.mem_pi.1 ht
    exact ⟨I, hI, fun y' h => hts <| hut fun x hx => h x hx ▸ mem_of_mem_nhds (hu x)⟩
  choose F hF hF' using key
  refine ⟨⋃ n, F n, Set.countable_iUnion fun n => (hF n).countable, fun y' h =>
    eq_of_forall_dist_le fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact ((hF' n y' fun x hx => h x (Set.mem_iUnion.2 ⟨n, hx⟩)).trans hn).le

/-- indicator functions of closed sets, as points of the space -/
noncomputable abbrev ind {X : Type} [TopologicalSpace X] {R : Set ℝ} (hR : Set.Icc 0 1 ⊆ R) (s : Set X)
    (hs : IsClosed s) (e : ℝ) (he : e ∈ Set.Icc 0 1) : USC X R :=
  ⟨s.indicator fun _ => e, hs.upperSemicontinuous_indicator he.1, fun x => hR
    ⟨Set.indicator_nonneg (fun _ _ => he.1) x,
      Set.indicator_le' (g := fun _ => 1) (fun _ _ => he.2) (fun _ _ => zero_le_one) x⟩⟩

/-- the test functions -/
noncomputable abbrev tf {R : Set ℝ} (hR : Set.Icc 0 1 ⊆ R) (n : ℕ) (B : Set W) (b : W) : USC (Option W) R :=
  ind hR (some '' (B ∩ Set.Iic b))
    (isOpen_compl_iff.1 fun _ => ⟨fun _ => b, fun _ hd ⟨_, h, e⟩ =>
      h.2.not_gt ((hd.2 _ hd.1.choose_spec).trans_eq (Option.some.inj e).symm)⟩)
    (1 / (n + 1)) ⟨by positivity, div_le_one_of_le₀ (by simp) (by positivity)⟩

theorem not_hom {R : Set ℝ} (hR : Set.Icc 0 1 ⊆ R) : ¬ Homogeneous (USC (Option W) R) := by
  intro H
  let f1 : USC (Option W) R := ⟨fun _ => 0, upperSemicontinuous_const, fun _ => hR ⟨le_rfl, zero_le_one⟩⟩
  let f2 : USC (Option W) R := ind hR {none} isClosed_singleton 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨φ, hφ⟩ := H f1 f2
  have hcont : ∀ x, Continuous fun y : USC (Option W) R => (φ y).1 x := fun x =>
    (continuous_apply x).comp (continuous_subtype_val.comp φ.continuous)
  -- step A
  have stepA : ∀ d : W, ∃ (r : W) (n : ℕ), ((∃ b, b < d) → r < d) ∧
      ∀ B, (∀ c ∈ B, r < c) → (φ (tf hR n B d)).1 (some d) < (φ (tf hR n B d)).1 none := by
    intro d
    have h1 := (isOpen_lt (hcont (some d)) (hcont none)).mem_nhds (x := f1) (by simp [hφ, f2, ind])
    rw [nhds_subtype_eq_comap, nhds_pi] at h1
    obtain ⟨t, ht, hts⟩ := h1
    obtain ⟨I, hI, u, hu, hut⟩ := Filter.mem_pi.1 ht
    obtain ⟨n, hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_mem (hu (some d))).exists
    let _ := WellFoundedLT.toOrderBot W
    have hfin : (some ⁻¹' I ∩ Set.Iio d).Finite :=
      (hI.preimage (Option.some_injective _).injOn).inter_of_left _
    refine ⟨hfin.toFinset.sup id, n, fun ⟨b, hb⟩ => (Finset.sup_lt_iff (bot_le.trans_lt hb)).2
      fun c hc => (hfin.mem_toFinset.1 hc).2, fun B hB => hts (hut fun x hx => ?_)⟩
    by_cases h : x ∈ some '' (B ∩ Set.Iic d)
    · obtain ⟨c, hc, rfl⟩ := h
      obtain rfl : c = d := hc.2.eq_of_not_lt fun h =>
        (Finset.le_sup (f := id) (hfin.mem_toFinset.2 ⟨hx, h⟩)).not_gt (hB c hc.1)
      simpa [Set.indicator_of_mem (Set.mem_image_of_mem some hc)] using hn
    · simpa [h] using mem_of_mem_nhds (hu x)
  choose r n hr hA using stepA
  obtain ⟨c0, k, hE⟩ : ∃ c k, ∀ g, ∃ d ∈ Cl g, r d = c ∧ n d = k ∧ c < d := by
    by_contra! H
    choose G hG using H
    obtain ⟨h, hh⟩ := cl_diag fun k c => G c k
    obtain ⟨d, hd⟩ := cl_nonempty h
    exact (hG _ _ d (hh d hd _ _ (hr d hd.1)) rfl rfl).not_gt (hr d hd.1)
  let E : Set W := {d | r d = c0 ∧ n d = k ∧ c0 < d}
  -- local determination
  have stepB : ∀ (b : W) (z : USC (Option W) R), ∃ a, ∀ y' : USC (Option W) R,
      y'.1 none = z.1 none → (∀ c ≤ a, y'.1 (some c) = z.1 (some c)) →
      (φ y').1 (some b) = (φ z).1 (some b) ∧ (φ y').1 none = (φ z).1 none := by
    intro b z
    obtain ⟨A, hA, hA'⟩ := countable_det (fun y => ((φ y).1 (some b), (φ y).1 none))
      ((hcont _).prodMk (hcont _)) z
    obtain ⟨a, ha⟩ := hb _ (hA.preimage (Option.some_injective _))
    refine ⟨a, fun y' h0 h => Prod.mk.inj (hA' y' fun x hx => ?_)⟩
    rcases x with _ | c
    exacts [h0, h c (ha c hx).le]
  choose a ha using stepB
  obtain ⟨g, hg⟩ : ∃ g : W → W, ∀ b, g b = a b (tf hR k (E ∩ Cl g ∩ Set.Iic b) b) := by
    refine ⟨wellFounded_lt.fix fun b ih => a b (tf hR k
      {d | ∃ h : d ≤ b, d ∈ E ∧ (∃ c, c < d) ∧ ∀ c (hc : c < d), ih c (hc.trans_le h) < d} b), fun b => ?_⟩
    rw [WellFounded.fix_eq]
    exact congrArg (fun B => a b (tf hR k B b)) <| Set.ext fun d =>
      ⟨fun ⟨h, h1, h2, h3⟩ => ⟨⟨h1, h2, h3⟩, h⟩, fun ⟨⟨h1, h2, h3⟩, h⟩ => ⟨h, h1, h2, h3⟩⟩
  let y b := tf hR k (E ∩ Cl g) b
  have hg' : ∀ b, g b = a b (y b) := fun b =>
    (hg b).trans (by simp only [y, tf, Set.inter_assoc, Set.inter_self])
  have hy : ∀ x b b', (∀ c ∈ E ∩ Cl g, some c = x → (c ≤ b ↔ c ≤ b')) → (y b).1 x = (y b').1 x :=
    fun x b b' h => by
      simp only [y]
      refine Set.indicator_eq_indicator ?_ rfl
      exact exists_congr fun c => and_congr_left fun e => and_congr_right fun hc => h c hc e
  -- stability
  have stab : ∀ b b', b ≤ b' → (φ (y b')).1 (some b) = (φ (y b)).1 (some b) ∧
      (φ (y b')).1 none = (φ (y b)).1 none := fun b b' hbb =>
    ha b (y b) (y b') (hy _ _ _ fun _ _ e => nomatch e) fun c hca => hy _ _ _ fun d hd e =>
      have : d ≤ b := le_of_not_gt fun h =>
        (hd.2.2 b h).not_ge (((Option.some.inj e).trans_le hca).trans_eq (hg' b).symm)
      iff_of_true (this.trans hbb) this
  have hv : ∀ b b', (φ (y b)).1 none = (φ (y b')).1 none := fun b b' =>
    (le_total b b').elim (fun h => (stab b b' h).2.symm) fun h => (stab b' b h).2
  -- the limit function
  let w : USC (Option W) R := ⟨fun x => x.elim ((φ (y c0)).1 none) fun d => (φ (y d)).1 (some d), by
    rw [usc_iff]
    choose G hG using fun b => (usc_iff _).1 (φ (y b)).2.1
    obtain ⟨h, hh⟩ := cl_diag fun _ => G
    refine ⟨h, fun d hd => ?_⟩
    show (φ (y d)).1 (some d) ≤ (φ (y c0)).1 none
    rw [hv c0 d]
    by_cases hdP : d ∈ E ∩ Cl g
    · obtain ⟨h1, h2, -⟩ := hdP.1
      have := hA d (E ∩ Cl g) fun c hc => h1 ▸ hc.1.2.2
      rw [h2] at this
      exact this.le
    · have : Nonempty (Set.Iio d) := ⟨⟨_, hd.1.choose_spec⟩⟩
      refine le_of_tendsto' (((hcont (some d)).tendsto (y d)).comp
        (show Tendsto (fun b : Set.Iio d => y b) atTop (𝓝 (y d)) from ?_))
        fun b => (hG b d (hh d hd 0 b b.2)).trans_eq (hv _ _)
      rw [tendsto_subtype_rng, tendsto_pi_nhds]
      refine fun x => tendsto_nhds_of_eventually_eq ?_
      by_cases hx : ∃ c < d, some c = x
      · obtain ⟨c, hcd, rfl⟩ := hx
        filter_upwards [eventually_ge_atTop (⟨c, hcd⟩ : Set.Iio d)] with b hb
        exact hy _ _ _ fun _ _ e => Option.some.inj e ▸ iff_of_true hb hcd.le
      · exact .of_forall fun b => hy _ _ _ fun c hc e =>
          have : d < c := (le_of_not_gt fun h => hx ⟨c, h, e⟩).lt_of_ne fun h => hdP (h ▸ hc)
          iff_of_false (b.2.trans this).not_ge this.not_ge,
    fun x => by cases x <;> exact (φ _).2.2 _⟩
  have hlim : Tendsto (fun b => φ (y b)) atTop (𝓝 w) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro x
    refine tendsto_nhds_of_eventually_eq ?_
    rcases x with _ | d
    · exact .of_forall fun b => hv _ _
    · exact (eventually_ge_atTop d).mono fun b hb => (stab d b hb).1
  have hlim2 : Tendsto y atTop (𝓝 (φ.symm w)) := by
    simpa [Function.comp_def] using (φ.symm.continuous.tendsto w).comp hlim
  rw [tendsto_subtype_rng, tendsto_pi_nhds] at hlim2
  obtain ⟨g', hz⟩ := (usc_iff _).1 (φ.symm w).2.1
  obtain ⟨d, hd, hdE⟩ := hE fun b => max (g b) (g' b)
  have h0 : (φ.symm w).1 none = 0 := tendsto_nhds_unique (hlim2 none) <|
    tendsto_nhds_of_eventually_eq <| .of_forall fun b => by simp [y]
  have h1 : (φ.symm w).1 (some d) = 1 / (k + 1) := tendsto_nhds_unique (hlim2 (some d)) <|
    tendsto_nhds_of_eventually_eq <| (eventually_ge_atTop d).mono fun b hb => by
      simp only [y]
      exact Set.indicator_of_mem (Set.mem_image_of_mem some (by exact ⟨⟨hdE, (cl_max hd).1⟩, hb⟩)) _
  have := hz d (cl_max hd).2
  rw [h0, h1] at this
  exact this.not_gt (by positivity)

theorem second (Y : Type) [TopologicalSpace Y] [T35Space Y] [TopologicalSpace.SeparableSpace Y]
    [Uncountable Y] : ¬ Homogeneous (USC Y (Set.Icc 0 1)) := by
  classical
  intro H
  let o : USC Y (Set.Icc 0 1) := ⟨fun _ => 1, upperSemicontinuous_const, fun _ => by simp⟩
  let z : USC Y (Set.Icc 0 1) := ⟨fun _ => 0, upperSemicontinuous_const, fun _ => by simp⟩
  obtain ⟨φ, hφ⟩ := H z o
  have hcont : ∀ x : Y, Continuous fun y : USC Y (Set.Icc 0 1) => (φ y).1 x := fun x =>
    (continuous_apply x).comp (continuous_subtype_val.comp φ.continuous)
  obtain ⟨A, hAc, hAd⟩ := TopologicalSpace.exists_countable_dense Y
  choose B hB hB' using fun x => countable_det _ (hcont x) z
  obtain ⟨p, hp⟩ := (Set.ne_univ_iff_exists_notMem _).1 fun h : (⋃ x ∈ A, B x) = Set.univ =>
    Set.not_countable_univ (h ▸ hAc.biUnion fun x _ => hB x)
  let q : USC Y (Set.Icc 0 1) := ind subset_rfl {p} isClosed_singleton 1 ⟨zero_le_one, le_rfl⟩
  have h1 : ∀ x ∈ A, (φ q).1 x = 1 := fun x hx =>
    (hB' x q fun c hc => by
      simp [q, z, show c ≠ p from fun h => hp (h ▸ Set.mem_biUnion hx hc)]).trans (by rw [hφ])
  have h2 : φ q = o := by
    refine Subtype.ext <| funext fun x => le_antisymm ((φ q).2.2 x).2 <| not_lt.1 fun hlt => ?_
    obtain ⟨c, hc, hcA⟩ := hAd.inter_open_nonempty _ ((φ q).2.1.isOpen_preimage 1) ⟨x, hlt⟩
    exact hc.ne (h1 c hcA)
  simpa [q, z, ind] using congrFun (congrArg Subtype.val (φ.injective (h2.trans hφ.symm))) p

end OMA.P_mo_294379_c2

open OMA.P_mo_294379_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_294379_c2.main := by
  exact ⟨⟨Option W, inferInstance, inferInstance, not_hom (Set.subset_univ _), not_hom fun _ h => h.1,
    not_hom subset_rfl⟩, fun Y _ _ _ _ => second Y⟩
