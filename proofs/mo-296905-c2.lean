import OMAStatements.S_mo_296905_c2

namespace OMA.P_mo_296905_c2

open MeasureTheory ProbabilityTheory OMA.S_mo_296905_c2
open scoped ENNReal

section general

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

lemma dis_bind {f : X → Y} {μ : Measure X} {K : Kernel Y X} (h : IsDisintegration f μ K) :
    μ = (μ.map f).bind K :=
  Measure.ext fun B hB => (h.2.2 B hB).trans (Measure.bind_apply hB K.aemeasurable).symm

lemma dis_compProd {f : X → Y} (hf : Measurable f) {μ : Measure X} [IsProbabilityMeasure μ]
    {K : Kernel Y X} (h : IsDisintegration f μ K) :
    (μ.map f) ⊗ₘ K = μ.map (fun x => (f x, x)) := by
  have := h.1
  ext S hS
  have hm : Measurable (fun x => (f x, x)) := by fun_prop
  rw [Measure.compProd_apply hS, Measure.map_apply hm hS, h.2.2 _ (hm hS)]
  refine lintegral_congr_ae (h.2.1.mono fun y hy => measure_congr ?_)
  filter_upwards [mem_ae_iff.2 hy] with x (hx : f x = y)
  subst hx
  rfl

lemma dis_unique [MeasurableSpace.CountableOrCountablyGenerated Y X]
    {f : X → Y} (hf : Measurable f) {μ : Measure X} [IsProbabilityMeasure μ]
    {K K' : Kernel Y X} (h : IsDisintegration f μ K) (h' : IsDisintegration f μ K') :
    ∀ᵐ y ∂(μ.map f), K y = K' y := by
  have := h.1
  have := h'.1
  exact Kernel.ae_eq_of_compProd_eq ((dis_compProd hf h).trans (dis_compProd hf h').symm)

lemma dis_exists [StandardBorelSpace X] [Nonempty X] [MeasurableEq Y]
    {f : X → Y} (hf : Measurable f) (μ : Measure X) [IsProbabilityMeasure μ] :
    ∃ K, IsDisintegration f μ K := by
  refine ⟨condDistrib id f μ, inferInstance, ?_, fun B hB => ?_⟩
  · refine Measure.ae_ae_of_ae_compProd (p := fun z => f z.2 = z.1) ?_
    rw [compProd_map_condDistrib aemeasurable_id]
    exact (ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) (by fun_prop))).2
      (ae_of_all _ fun _ => rfl)
  · rw [← Measure.bind_apply hB (Kernel.aemeasurable _),
      condDistrib_comp_map hf.aemeasurable aemeasurable_id, Measure.map_id]

lemma dis_map {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Y] {t : X → Z}
    (ht : Measurable t) {g : Z → Y} (hg : Measurable g) {μ : Measure X} {K : Kernel Y X}
    (h : IsDisintegration (fun x => g (t x)) μ K) :
    IsDisintegration g (μ.map t) (K.map t) := by
  have := h.1
  unfold IsDisintegration
  rw [Measure.map_map hg ht]
  refine ⟨Kernel.IsMarkovKernel.map _ ht, h.2.1.mono fun y hy => ?_, fun B hB => ?_⟩
  · rwa [Kernel.map_apply' _ ht _ (hg (measurableSet_singleton y)).compl]
  · simp only [Measure.map_apply ht hB, h.2.2 _ (ht hB), Kernel.map_apply' _ ht _ hB]
    rfl

lemma dis_atom [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {f : X → Y} {μ : Measure X} {K : Kernel Y X}
    (h : IsDisintegration f μ K) (x : X) :
    μ {x} = K (f x) {x} * (μ.map f) {f x} := by
  rw [h.2.2 _ (measurableSet_singleton x), ← lintegral_indicator_const (measurableSet_singleton (f x))]
  refine lintegral_congr_ae (h.2.1.mono fun y hy => ?_)
  by_cases hxy : y = f x <;> simp [hxy]
  exact measure_mono_null (Set.singleton_subset_iff.2 (Ne.symm hxy)) hy

end general

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] (N : Subgroup G) [N.Normal]

lemma proj_mul (a b : G) : proj N (a * b) = proj N a * proj N b := rfl

lemma proj_meas : Measurable (proj N) := measurable_quotient_mk''

/-- the product kernel followed by multiplication -/
noncomputable def P (K L : Kernel (G ⧸ N) G) : Kernel ((G ⧸ N) × (G ⧸ N)) G :=
  (K.parallelComp L).map (fun z : G × G => z.1 * z.2)

lemma P_apply (K L : Kernel (G ⧸ N) G) [IsMarkovKernel K] [IsMarkovKernel L] (q) :
    P N K L q = (K q.1).mconv (L q.2) := by
  rw [P, Kernel.map_apply _ (by fun_prop), Kernel.parallelComp_apply]
  rfl

lemma prod_bind {μ ν : Measure G} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K L : Kernel (G ⧸ N) G} (hK : IsDisintegration (proj N) μ K)
    (hL : IsDisintegration (proj N) ν L) :
    μ.mconv ν = ((μ.map (proj N)).prod (ν.map (proj N))).bind (P N K L) := by
  have := hK.1
  have := hL.1
  conv_lhs => rw [Measure.mconv, dis_bind hK, dis_bind hL, Measure.prod_comp_left,
    Measure.prod_comp_right, Measure.comp_assoc, Kernel.parallelComp_comp_parallelComp,
    Kernel.comp_id, Kernel.id_comp, Measure.map_comp _ _ measurable_mul]
  rfl

variable [hN : IsClosed (N : Set G)]

lemma map_conv (μ ν : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (μ.mconv ν).map (proj N) =
      ((μ.map (proj N)).prod (ν.map (proj N))).map (fun q => q.1 * q.2) :=
  Measure.map_mconv_monoidHom (QuotientGroup.mk' N) (proj_meas N)

lemma formula_dis {μ ν : Measure G} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K L : Kernel (G ⧸ N) G} {γ : Kernel (G ⧸ N) ((G ⧸ N) × (G ⧸ N))}
    (hK : IsDisintegration (proj N) μ K)
    (hL : IsDisintegration (proj N) ν L)
    (hγ : IsDisintegration (fun q : (G ⧸ N) × (G ⧸ N) => q.1 * q.2)
          ((μ.map (proj N)).prod (ν.map (proj N))) γ) :
    IsDisintegration (proj N) (μ.mconv ν) ((P N K L).comp γ) := by
  have := hK.1
  have := hL.1
  have := hγ.1
  have : IsMarkovKernel (P N K L) := Kernel.IsMarkovKernel.map _ (by fun_prop)
  refine ⟨inferInstance, ?_, fun B hB => ?_⟩
  · rw [map_conv]
    have h1 : ∀ᵐ q ∂((μ.map (proj N)).prod (ν.map (proj N))),
        ∀ᵐ x ∂(P N K L q), proj N x = q.1 * q.2 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hK.2.1,
        Measure.quasiMeasurePreserving_snd.ae hL.2.1] with q h1 h2
      rw [P_apply]
      refine (ae_map_iff (by fun_prop) (proj_meas N (measurableSet_singleton _))).2 ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (mem_ae_iff.2 h1),
        Measure.quasiMeasurePreserving_snd.ae (mem_ae_iff.2 h2)]
        with z (h1 : proj N z.1 = q.1) (h2 : proj N z.2 = q.2)
      simp [proj_mul, h1, h2]
    rw [dis_bind hγ] at h1
    filter_upwards [Measure.ae_ae_of_ae_bind (Kernel.aemeasurable _) h1, hγ.2.1] with h hh hh'
    refine (Kernel.ae_comp_iff (p := fun x => proj N x = h)
      (proj_meas N (measurableSet_singleton h))).2 ?_
    filter_upwards [hh, mem_ae_iff.2 hh'] with q hq (hq' : q.1 * q.2 = h)
    rwa [hq'] at hq
  · rw [map_conv, ← Measure.bind_apply hB (Kernel.aemeasurable _), ← Measure.comp_assoc,
      ← dis_bind hγ, ← prod_bind N hK hL]

/-- two-point measures -/
noncomputable def tp (a b : ℝ≥0∞) (x g : G) : Measure G :=
  a • Measure.dirac x + b • Measure.dirac g

lemma tp_prob {a b : ℝ≥0∞} (hab : a + b = 1) (x g : G) : IsProbabilityMeasure (tp a b x g) :=
  ⟨by simp [tp, hab]⟩

lemma tp_ac {a b a' b' : ℝ≥0∞} (ha : a ≠ 0) (hb : b ≠ 0) (x g : G) :
    (tp a' b' x g).map (proj N) ≪ (tp a b x g).map (proj N) :=
  ((Measure.smul_absolutelyContinuous.trans (Measure.absolutelyContinuous_smul ha)).add
    (Measure.smul_absolutelyContinuous.trans (Measure.absolutelyContinuous_smul hb))).map
    (proj_meas N)

lemma ker_dis {x g : G} (hxg : proj N x ≠ proj N g) :
    ∃ K, ∀ a b, IsDisintegration (proj N) (tp a b x g) K := by
  classical
  have hp := proj_meas N
  have hs : Measurable fun y => if y = proj N g then g else x :=
    .ite (measurableSet_singleton _) measurable_const measurable_const
  refine ⟨.deterministic _ hs, fun a b => ?_⟩
  have e : (tp a b x g).map (proj N) =
      a • Measure.dirac (proj N x) + b • Measure.dirac (proj N g) := by
    simp [tp, Measure.map_add _ _ hp, Measure.map_smul, Measure.map_dirac' hp]
  refine ⟨inferInstance, ?_, fun B hB => ?_⟩
  · rw [e, ae_add_measure_iff]
    constructor <;> apply Measure.ae_smul_measure <;>
      simp [ae_dirac_eq, Kernel.deterministic_apply, hxg, hp (measurableSet_singleton _)]
  · rw [e]
    simp [tp, lintegral_add_measure, lintegral_smul_measure, Kernel.deterministic_apply, hxg]

lemma tp_conv (a b c d : ℝ≥0∞) (x g y k : G) :
    (tp a b x g).mconv (tp c d y k) = c • (a • Measure.dirac (x * y) + b • Measure.dirac (g * y))
      + d • (a • Measure.dirac (x * k) + b • Measure.dirac (g * k)) := by
  simp [tp, Measure.add_mconv, Measure.mconv_add, Measure.mconv_smul_left,
    Measure.mconv_smul_right, smul_add]

lemma not_det (h1 : N ≠ ⊥) (h2 : N ≠ ⊤) : ¬ FamiliesDetermine N := by
  intro H
  obtain ⟨n, hnN, hn⟩ := N.bot_or_exists_ne_one.resolve_left h1
  obtain ⟨g, hg⟩ := not_forall.1 (mt N.eq_top_iff'.2 h2)
  have hp := proj_meas N
  have pn : proj N n = 1 := (QuotientGroup.eq_one_iff n).2 hnN
  have pg : proj N g ≠ 1 := fun h => hg ((QuotientGroup.eq_one_iff g).1 h)
  have h12 := ENNReal.inv_two_add_inv_two
  have h13 : (3⁻¹ : ℝ≥0∞) + (3⁻¹ + 3⁻¹) = 1 := by
    rw [← add_assoc, ENNReal.inv_three_add_inv_three]
  have n12 : (2⁻¹ : ℝ≥0∞) ≠ 0 := by simp
  have := tp_prob h12 1 g
  have := tp_prob h13 1 g
  have := tp_prob h12 n g
  obtain ⟨M, hM⟩ := dis_exists hp ((tp 2⁻¹ 2⁻¹ 1 g).mconv (tp 2⁻¹ 2⁻¹ n g))
  obtain ⟨M', hM'⟩ := dis_exists hp ((tp 3⁻¹ (3⁻¹ + 3⁻¹) 1 g).mconv (tp 2⁻¹ 2⁻¹ n g))
  obtain ⟨K, hK⟩ := ker_dis N (x := 1) (g := g) pg.symm
  obtain ⟨L, hL⟩ := ker_dis N (x := n) (g := g) (pn ▸ pg.symm)
  have hae := H _ _ _ _ K L M M' (tp_ac N (by simp) (by simp) _ _) (tp_ac N n12 n12 _ _)
    (tp_ac N n12 n12 _ _) (tp_ac N n12 n12 _ _) (hK _ _) (hK _ _) (hL _ _) (hL _ _) hM hM'
  have w : ∀ a b : ℝ≥0∞, a + b = 1 →
      (((tp a b 1 g).mconv (tp 2⁻¹ 2⁻¹ n g)).map (proj N)) {proj N g} = 2⁻¹ := by
    intro a b hab
    rw [Measure.map_apply hp (measurableSet_singleton _), tp_conv]
    simp [proj_mul, pn, pg, pg.symm]
    rw [← mul_add, add_comm, hab, mul_one]
  have v : ∀ a b : ℝ≥0∞, ((tp a b 1 g).mconv (tp 2⁻¹ 2⁻¹ n g)) {g} = 2⁻¹ * a := by
    intro a b
    have hg1 : g ≠ 1 := fun h => hg (h ▸ N.one_mem)
    have hng : n ≠ g := fun h => hg (h ▸ hnN)
    simp [tp_conv, hn, hg1, hng]
  have hh : M (proj N g) = M' (proj N g) := by
    by_contra hc
    have h0 := measure_mono_null (Set.singleton_subset_iff.2 hc) (ae_iff.1 hae)
    rw [w _ _ h12] at h0
    exact n12 h0
  have a1 := dis_atom hM g
  have a2 := dis_atom hM' g
  rw [w _ _ h12, v, hh] at a1
  rw [w _ _ h13, v, ← a1] at a2
  exact absurd ((ENNReal.mul_right_inj n12 (by simp)).1 a2) (by norm_num)

lemma det_bot (h : N = ⊥) : FamiliesDetermine N := by
  subst h
  intro μ μ' ν ν' _ _ _ _ K L M M' h1 _ h3 _ _ _ _ _ hM hM'
  have := hM.1
  have := hM'.1
  have hac : (μ.mconv ν).map (proj ⊥) ≪ (μ'.mconv ν').map (proj ⊥) := by
    rw [map_conv, map_conv]
    exact (h1.prod h3).map (by fun_prop)
  filter_upwards [hM.2.1, hac.ae_le hM'.2.1] with y hy hy'
  obtain ⟨x, rfl⟩ : ∃ x, proj ⊥ x = y := QuotientGroup.mk_surjective y
  have e : ∀ ρ : Measure G, [IsProbabilityMeasure ρ] → ρ (proj ⊥ ⁻¹' {proj ⊥ x})ᶜ = 0 →
      ρ = Measure.dirac x := by
    intro ρ _ h0
    have : id =ᵐ[ρ] fun _ => x := by
      filter_upwards [mem_ae_iff.2 h0] with z hz
      simpa [proj, QuotientGroup.eq, inv_mul_eq_one] using hz
    simpa using Measure.map_congr this
  rw [e _ hy, e _ hy']

lemma det_top (h : N = ⊤) : FamiliesDetermine N := by
  intro μ μ' ν ν' _ _ _ _ K L M M' _ _ _ _ hK hK' hL hL' hM hM'
  have hp := proj_meas N
  have : Subsingleton (G ⧸ N) := h ▸ QuotientGroup.subsingleton_quotient_top
  have e : ∀ (ρ : Measure G) [IsProbabilityMeasure ρ] (T : Kernel (G ⧸ N) G),
      IsDisintegration (proj N) ρ T → ρ = T 1 := by
    intro ρ _ T hT
    have := Measure.isProbabilityMeasure_map (μ := ρ) hp.aemeasurable
    ext B hB
    have e : ∀ y, T y B = T 1 B := fun y => by rw [Subsingleton.elim y 1]
    simp [hT.2.2 B hB, e]
  obtain rfl := (e μ K hK).trans (e μ' K hK').symm
  obtain rfl := (e ν L hL).trans (e ν' L hL').symm
  exact dis_unique hp hM hM'

end OMA.P_mo_296905_c2

open MeasureTheory ProbabilityTheory OMA.S_mo_296905_c2 OMA.P_mo_296905_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_296905_c2.main := by
  intro G _ _ _ _ _ _ N _ hN
  have hp := proj_meas N
  refine ⟨fun μ _ => dis_exists hp μ, fun μ ν _ _ => ⟨?_, fun K L M γ hK hL hM hγ => ?_⟩,
    fun H => or_iff_not_and_not.2 fun hc => not_det N hc.1 hc.2 H,
    fun h => h.elim (det_bot N) (det_top N)⟩
  · obtain ⟨K, hK⟩ := dis_exists (f := fun z : G × G => proj N z.1 * proj N z.2) (by fun_prop)
      (μ.prod ν)
    have := dis_map (g := fun q : (G ⧸ N) × (G ⧸ N) => q.1 * q.2) (hp.prodMap hp) (by fun_prop) hK
    rw [← Measure.map_prod_map _ _ hp hp] at this
    exact ⟨_, this⟩
  · have := hK.1
    have := hL.1
    filter_upwards [dis_unique hp hM (formula_dis N hK hL hγ)] with h hh B hB
    simp only [hh, Kernel.comp_apply' _ _ _ hB, P_apply]
