import OMAReductions.R_mo_515364_R1

-- Credit: @bigdegenenergy

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
open OMA.S_mo_515364

namespace OMA.CompactCoefficients

private theorem compactOpenSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] {U : Set G} (hU : U ∈ 𝓝 1) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ (K : Set G) ⊆ U := by
  obtain ⟨L, ⟨hLn, hLc⟩, hLU⟩ := (compact_basis_nhds (1 : G)).mem_iff.mp hU
  obtain ⟨C, hCo, hC1, hCL⟩ :=
    (loc_compact_Haus_tot_disc_of_zero_dim (H := G)).mem_nhds_iff.mp hLn
  have hCc := hLc.of_isClosed_subset hCo.1 hCL
  let K : Subgroup G :=
    { carrier := {g | ∀ x : G, g * x ∈ C ↔ x ∈ C}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb x
        rw [mul_assoc, ha (b * x), hb x]
      inv_mem' := by
        intro a ha x
        simpa using (ha (a⁻¹ * x)).symm }
  have hpre : IsOpen ((fun p : G × G => p.1 * p.2) ⁻¹' C) :=
    hCo.2.preimage continuous_mul
  obtain ⟨D, E, hDo, _, hD1, hCE, hDE⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1 : G))) hCc hpre (by
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      change a ∈ ({1} : Set G) at ha
      change a * b ∈ C
      rw [Set.mem_singleton_iff.mp ha, one_mul]
      exact hb)
  have hm (g : G) (hg : g ∈ D) (x : G) (hx : x ∈ C) : g * x ∈ C :=
    hDE (show (g, x) ∈ D ×ˢ E from ⟨hg, hCE hx⟩)
  have hDn : D ∈ 𝓝 (1 : G) := hDo.mem_nhds (hD1 (mem_singleton 1))
  have hDin : (fun g : G => g⁻¹) ⁻¹' D ∈ 𝓝 (1 : G) :=
    continuous_inv.continuousAt.preimage_mem_nhds (by simpa only [inv_one] using hDn)
  have hKn : (K : Set G) ∈ 𝓝 (1 : G) := by
    refine Filter.mem_of_superset (inter_mem hDn hDin) ?_
    rintro g ⟨hg, hgi⟩ x
    exact ⟨fun hx => by simpa using hm g⁻¹ hgi (g * x) hx, hm g hg x⟩
  let K' : OpenSubgroup G := ⟨K, K.isOpen_of_mem_nhds hKn⟩
  have hKC : (K : Set G) ⊆ C := by
    intro g hg
    simpa using (hg 1).mpr hC1
  exact ⟨K', hCc.of_isClosed_subset K'.isClosed hKC, hKC.trans (hCL.trans hLU)⟩

private theorem pglCompactOpen {F : Type} [NontriviallyNormedField F]
    [IsUltrametricDist F] [LocallyCompactSpace F] {N : ℕ} {U : Set (PGL F N)}
    (hU : U ∈ 𝓝 1) :
    ∃ K : OpenSubgroup (PGL F N), IsCompact (K : Set (PGL F N)) ∧ (K : Set (PGL F N)) ⊆ U := by
  let M := Matrix (Fin N) (Fin N) F
  let L := Matrix.GeneralLinearGroup (Fin N) F
  have : LocallyCompactSpace M :=
    inferInstanceAs (LocallyCompactSpace (Fin N → Fin N → F))
  have : TotallyDisconnectedSpace M :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin N → Fin N → F))
  have : LocallyCompactSpace Mᵐᵒᵖ := MulOpposite.opHomeomorph.locallyCompactSpace_iff.mp ‹LocallyCompactSpace M›
  have : TotallyDisconnectedSpace Mᵐᵒᵖ := MulOpposite.opHomeomorph.totallyDisconnectedSpace
  have emb : IsClosedEmbedding (Units.embedProduct M) := Units.isClosedEmbedding_embedProduct
  letI : LocallyCompactSpace L := emb.locallyCompactSpace
  letI : T2Space L := emb.isEmbedding.t2Space
  haveI : TotallyDisconnectedSpace L := emb.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  let q : L →* PGL F N := QuotientGroup.mk' (Subgroup.center L)
  have hq : Continuous q := QuotientGroup.continuous_mk
  have hqo : IsOpenMap q := QuotientGroup.isOpenMap_coe
  have hpre : q ⁻¹' U ∈ 𝓝 (1 : L) := hq.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨K, hKc, hKU⟩ := compactOpenSubgroup hpre
  let K' : OpenSubgroup (PGL F N) := ⟨K.toSubgroup.map q, hqo _ K.isOpen⟩
  refine ⟨K', hKc.image hq, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hKU hx

section Coefficients

noncomputable section

variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V)

private theorem coeffLocallyConstant (hs : IsSmoothRep ρ) (w : V) (l : Module.Dual ℂ V) :
    IsLocallyConstant (fun g => l (ρ g w)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hn : ∀ᶠ y in 𝓝 g, g⁻¹ * y ∈ {k : G | ρ k w = w} := by
    apply (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
    change {k : G | ρ k w = w} ∈ 𝓝 (g⁻¹ * g)
    rw [inv_mul_cancel]
    exact (hs w).mem_nhds (show ρ 1 w = w by simp)
  filter_upwards [hn] with y hy
  change ρ (g⁻¹ * y) w = w at hy
  have he := congrArg (fun v => l (ρ g v)) hy
  rw [← Module.End.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel, one_mul] at he
  exact he

private def dualStabilizer (l : Module.Dual ℂ V) : Subgroup G where
  carrier := {g | ∀ w, l (ρ g w) = l w}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb w
    change l (ρ (a * b) w) = l w
    rw [map_mul, Module.End.mul_apply, ha, hb]
  inv_mem' := by
    intro a ha w
    have he := ha (ρ a⁻¹ w)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one] at he
    exact he.symm

private def integratedDual (m : Measure G) (l : Module.Dual ℂ V)
    (hi : ∀ w, Integrable (fun x => l (ρ x⁻¹ w)) m) : Module.Dual ℂ V where
  toFun w := ∫ x, l (ρ x⁻¹ w) ∂m
  map_add' a b := by
    simp only [map_add, integral_add (hi a) (hi b)]
  map_smul' c w := by
    simp only [map_smul, RingHom.id_apply, integral_smul]

private theorem smoothDualExists (hs : IsSmoothRep ρ) (ν : Measure G) [ν.IsHaarMeasure] (K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) (v : V) (hv : v ≠ 0) (hfix : ∀ k ∈ K, ρ k v = v) :
    ∃ l : Module.Dual ℂ V, IsSmoothFunctional ρ l ∧ l v ≠ 0 := by
  obtain ⟨l₀, hl₀⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  have hmeas := K.isOpen.measurableSet
  have hcont (w : V) : Continuous (fun x : G => l₀ (ρ x⁻¹ w)) :=
    (coeffLocallyConstant ρ hs w l₀).continuous.comp continuous_inv
  let l := integratedDual ρ (ν.restrict K) l₀
    (fun w => (hcont w).continuousOn.integrableOn_compact' hK hmeas)
  refine ⟨l, Subgroup.isOpen_mono (H₁ := K.toSubgroup) (H₂ := dualStabilizer ρ l) ?_ K.isOpen, ?_⟩
  · intro k hk w
    change (∫ x in (K : Set G), l₀ (ρ x⁻¹ (ρ k w)) ∂ν) = ∫ x in (K : Set G), l₀ (ρ x⁻¹ w) ∂ν
    rw [← integral_indicator hmeas, ← integral_indicator hmeas]
    rw [← integral_mul_left_eq_self _ k]
    apply integral_congr_ae
    filter_upwards with x
    have hh : k * x ∈ K ↔ x ∈ K :=
      ⟨fun hx => by simpa using K.mul_mem (K.inv_mem hk) hx, K.mul_mem hk⟩
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hh.mpr hx)]
      simp [← Module.End.mul_apply, ← map_mul, mul_assoc]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hh.mp hx)]
  · change (∫ x in (K : Set G), l₀ (ρ x⁻¹ v) ∂ν) ≠ 0
    rw [setIntegral_congr_fun hmeas (g := fun _ => (1 : ℂ)) (fun x hx => by
      rw [hfix _ (K.inv_mem hx), hl₀]), setIntegral_const]
    have hp : 0 < ν (K : Set G) := K.isOpen.measure_pos ν ⟨1, K.one_mem⟩
    have hfin := hK.measure_ne_top (μ := ν)
    have hr : 0 < ν.real (K : Set G) := ENNReal.toReal_pos hp.ne' hfin
    simpa using hr.ne'

private theorem coeffWitness (hs : IsSmoothRep ρ) (ν : Measure G) [ν.IsHaarMeasure]
    (v : V) (l : Module.Dual ℂ V) (hlv : l v ≠ 0)
    (hc : ∀ w : V, ∀ m : Module.Dual ℂ V, IsSmoothFunctional ρ m →
      HasCompactSupport (fun g => m (ρ g w))) (hl : IsSmoothFunctional ρ l)
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ (g : G) (s : Set G), μ ((fun x => g * x * g⁻¹) ⁻¹' s) = μ s) :
    ∃ h : G → ℂ, IsHecke h ∧ ActsNonzero ν ρ h ∧ IsHecke (conv μ h) := by
  let c : G → ℂ := fun g => l (ρ g v)
  have hcl : IsLocallyConstant c := coeffLocallyConstant ρ hs v l
  have hcc : HasCompactSupport c := hc v l hl
  refine ⟨fun g => conj (c g), ⟨hcl.comp conj, hcc.comp_left (map_zero _)⟩, ⟨v, l, ?_⟩, ?_⟩
  · have hreal : 0 < ∫ g, ‖c g‖ ^ 2 ∂ν := by
      refine ((hcl.continuous.norm).pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
        (hcc.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))
        (fun g => sq_nonneg _) (x := (1 : G)) ?_
      simpa [c] using hlv
    change (∫ g, conj (c g) * c g ∂ν) ≠ 0
    have hh : (fun g => conj (c g) * c g) = fun g => ((‖c g‖ ^ 2 : ℝ) : ℂ) := by
      funext g
      rw [Complex.ofReal_pow]
      exact RCLike.conj_mul (c g)
    rw [hh, integral_complex_ofReal]
    exact_mod_cast hreal.ne'
  · let l' := integratedDual ρ μ l (fun w =>
      ((coeffLocallyConstant ρ hs w l).continuous.comp continuous_inv).integrable_of_hasCompactSupport
        ((hc w l hl).comp_homeomorph (Homeomorph.inv G)))
    have hl' : IsSmoothFunctional ρ l' := by
      apply Subgroup.isOpen_mono (H₁ := dualStabilizer ρ l) (H₂ := dualStabilizer ρ l') _ hl
      intro k hk w
      change (∫ x, l (ρ x⁻¹ (ρ k w)) ∂μ) = ∫ x, l (ρ x⁻¹ w) ∂μ
      have hkm : Measurable (fun x : G => k * x * k⁻¹) :=
        ((continuous_const.mul continuous_id).mul_const _).measurable
      have hp : Measure.map (fun x : G => k * x * k⁻¹) μ = μ := by
        ext s hsm
        rw [Measure.map_apply hkm hsm, hμ]
      have he := integral_map (μ := μ) hkm.aemeasurable
        (f := fun x => l (ρ x⁻¹ (ρ k w)))
        (((coeffLocallyConstant ρ hs (ρ k w) l).continuous.comp continuous_inv).aestronglyMeasurable)
      rw [hp] at he
      rw [he]
      apply integral_congr_ae
      filter_upwards with x
      have e : (k * x * k⁻¹)⁻¹ * k = k * x⁻¹ := by group
      rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply]
      exact hk (ρ x⁻¹ w)
    have heq : conv μ (fun g => conj (c g)) = fun g => conj (l' (ρ g v)) := by
      funext g
      unfold conv
      rw [integral_conj]
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      simp only [c, map_mul, Module.End.mul_apply]
    rw [heq]
    exact ⟨(coeffLocallyConstant ρ hs v l').comp conj, (hc v l' hl').comp_left (map_zero _)⟩

end
end Coefficients

end OMA.CompactCoefficients

open OMA.CompactCoefficients in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_mo_515364_R1.H1 := by
  intro F _ _ _ N ν _ V _ _ ρ hs hn hc μ hm hμ
  letI : BorelSpace (PGL F N) := ⟨rfl⟩
  letI := hn
  letI := hm
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨K, hK, hKV⟩ := pglCompactOpen ((hs v).mem_nhds (show ρ 1 v = v by simp))
  obtain ⟨l, hl, hlv⟩ := smoothDualExists ρ hs ν K hK v hv (fun k hk => hKV hk)
  exact coeffWitness ρ hs ν v l hlv hc hl μ hμ
