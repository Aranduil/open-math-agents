import OMAStatements.S_mo_502020
import Mathlib.Order.Zorn
import Mathlib.Topology.Separation.Profinite
-- Source: https://mathoverflow.net/questions/502020
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1bbedee57bfc20c8f0083c78ed34a1b229bd0b76/proofs/mo-502020.lean

open Set OMA.S_mo_502020

section

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

private theorem isPreconnected_iInter_of_directed {ι : Type*} [Nonempty ι]
    {K : ι → Set X} (hdir : Directed (· ⊇ ·) K) (hclosed : ∀ i, IsClosed (K i))
    (hconn : ∀ i, IsPreconnected (K i)) : IsPreconnected (⋂ i, K i) := by
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed (isClosed_iInter hclosed)]
  intro A B hA hB hcover hdisj
  obtain ⟨V, W, hV, hW, hAV, hBW, hVW⟩ := normal_separation hA hB hdisj
  obtain ⟨i, hi⟩ := exists_subset_nhds_of_compactSpace hdir hclosed
    (fun x hx ↦ (hV.union hW).mem_nhds (union_subset_union hAV hBW (hcover hx)))
  have hVW' : K i ∩ (V ∩ W) = ∅ := by rw [hVW.inter_eq, inter_empty]
  rcases (isPreconnected_iff_subset_of_disjoint.mp (hconn i) V W hV hW hi hVW') with hiV | hiW
  · left
    intro x hx
    exact (hcover hx).resolve_right
      (fun hxB ↦ disjoint_left.mp hVW (hiV (iInter_subset K i hx)) (hBW hxB))
  · right
    intro x hx
    exact (hcover hx).resolve_left
      (fun hxA ↦ disjoint_left.mp hVW (hAV hxA) (hiW (iInter_subset K i hx)))

private theorem exists_minimal_subcontinuum [ConnectedSpace X] {U : Set X}
    (hne : U.Nonempty) :
    ∃ K : Set X, Minimal (fun S ↦ Subcontinuum S ∧ U ⊆ S) K := by
  let S : Set (Set X) := {C | Subcontinuum C ∧ U ⊆ C}
  have huniv : univ ∈ S := ⟨⟨isCompact_univ, isConnected_univ⟩, subset_univ U⟩
  have hbound : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ lb ∈ S, ∀ R ∈ c, lb ⊆ R := by
    intro c hc hchain hnonempty
    have : Nonempty c := hnonempty.to_subtype
    have hclosed (i : c) : IsClosed (i : Set X) := (hc i.2).1.1.isClosed
    have hcontains : U ⊆ ⋂ i : c, (i : Set X) :=
      subset_iInter (fun i ↦ (hc i.2).2)
    have hdir : Directed (· ⊇ ·) (fun i : c ↦ (i : Set X)) := by
      intro i j
      rcases hchain.total i.2 j.2 with hij | hji
      · exact ⟨i, Subset.rfl, hij⟩
      · exact ⟨j, hji, Subset.rfl⟩
    have hconn : IsPreconnected (⋂ i : c, (i : Set X)) :=
      isPreconnected_iInter_of_directed hdir hclosed
        (fun i ↦ (hc i.2).1.2.isPreconnected)
    exact ⟨_, ⟨⟨(isClosed_iInter hclosed).isCompact, hne.mono hcontains, hconn⟩, hcontains⟩,
      fun i hi ↦ iInter_subset (fun j : c ↦ (j : Set X)) ⟨i, hi⟩⟩
  obtain ⟨K, _, hK⟩ := zorn_superset_nonempty S hbound univ huniv
  exact ⟨K, hK⟩

/-- Adjoin every component of `F` that intersects `A`. -/
private def adjoinComponents (F A : Set X) : Set X :=
  A ∪ (Subtype.val : F → X) ''
    (ConnectedComponents.mk ⁻¹' (ConnectedComponents.mk '' ((Subtype.val : F → X) ⁻¹' A)))

private theorem adjoinComponents_subcontinuum {F A : Set X} (hF : IsClosed F)
    (hA : Subcontinuum A) : Subcontinuum (adjoinComponents F A) := by
  have : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  let q : F → ConnectedComponents F := ConnectedComponents.mk
  have hq : Continuous q := ConnectedComponents.continuous_coe
  have himage : IsClosed (q '' ((Subtype.val : F → X) ⁻¹' A)) :=
    ((hA.1.isClosed.preimage continuous_subtype_val).isCompact.image hq).isClosed
  refine ⟨hA.1.union ((himage.preimage hq).isCompact.image continuous_subtype_val),
    hA.2.nonempty.mono subset_union_left, ?_⟩
  obtain ⟨a, ha⟩ := hA.2.nonempty
  apply isPreconnected_of_forall a
  rintro x (hx | ⟨z, ⟨y, hy, hyz⟩, rfl⟩)
  · exact ⟨A, subset_union_left, ha, hx, hA.2.isPreconnected⟩
  · let C : Set X := (Subtype.val : F → X) '' connectedComponent y
    have hyC : (y : X) ∈ C := ⟨y, mem_connectedComponent, rfl⟩
    have hC : IsPreconnected C :=
      isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
    refine ⟨A ∪ C, union_subset subset_union_left ?_, Or.inl ha, Or.inr ?_,
      IsPreconnected.union (y : X) (show (y : X) ∈ A from hy) hyC hA.2.isPreconnected hC⟩
    · rintro w ⟨w', hw', rfl⟩
      exact Or.inr ⟨w', ⟨y, hy, ConnectedComponents.coe_eq_coe'.2 hw' |>.symm⟩, rfl⟩
    · exact ⟨z, ConnectedComponents.coe_eq_coe'.1 hyz.symm, rfl⟩

/-- Every component of the complement of U meets any closed set K containing U. -/
private theorem adjoin_cover [ConnectedSpace X] {U K : Set X}
    (ho : IsOpen U) (hne : U.Nonempty) (hK : IsClosed K) (hUK : U ⊆ K) :
    adjoinComponents Uᶜ K = univ := by
  apply eq_univ_of_forall
  intro z
  by_cases hz : z ∈ U
  · exact Or.inl (hUK hz)
  let F : Set X := Uᶜ
  let x : F := ⟨z, hz⟩
  refine Or.inr ⟨x, ?_, rfl⟩
  have hF : IsClosed F := ho.isClosed_compl
  have : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  let q : F → ConnectedComponents F := ConnectedComponents.mk
  have hq : Continuous q := ConnectedComponents.continuous_coe
  let P : Set (ConnectedComponents F) := q '' ((Subtype.val : F → X) ⁻¹' K)
  change q x ∈ P
  by_contra hx
  have hP : IsClosed P :=
    ((hK.preimage continuous_subtype_val).isCompact.image hq).isClosed
  obtain ⟨V, hV, hxV, hVP⟩ := compact_exists_isClopen_in_isOpen hP.isOpen_compl hx
  let D : Set F := q ⁻¹' V
  have hD : IsClopen D := hV.preimage hq
  obtain ⟨O, hO, hOD⟩ := isOpen_induced_iff.mp hD.isOpen
  -- The image is relatively open in F and avoids K, so it is open in X.
  let C : Set X := (Subtype.val : F → X) '' D
  have outside : C ⊆ Kᶜ := by
    rintro _ ⟨w, hw, rfl⟩
    intro hwK
    exact hVP hw ⟨w, hwK, rfl⟩
  have hC : IsClopen C := ⟨hF.isClosedEmbedding_subtypeVal.isClosedMap _ hD.isClosed, by
    rw [← inter_eq_self_of_subset_left outside]
    unfold C
    rw [← hOD, image_preimage_eq_inter_range, Subtype.range_coe, inter_assoc,
      inter_eq_self_of_subset_right (compl_subset_compl.mpr hUK)]
    exact hO.inter hK.isOpen_compl⟩
  have hCu := hC.eq_univ ⟨x, x, hxV, rfl⟩
  obtain ⟨u, hu⟩ := hne
  exact outside (show u ∈ C from hCu ▸ mem_univ u) (hUK hu)

end

theorem OMA.solution : type_of% @OMA.S_mo_502020.main := by
  intro X _ _ _ _ _ hHD U ho hne
  have hU : U.Nontrivial := by
    rcases hne.exists_eq_singleton_or_nontrivial with ⟨x, hx⟩ | h
    · have hcl : IsClosed U := hx ▸ isClosed_singleton
      have heq := IsClopen.eq_univ ⟨hcl, ho⟩ hne
      exact (nontrivial_univ.not_subset_singleton (heq ▸ hx).subset).elim
    · exact h
  obtain ⟨K, hK⟩ := exists_minimal_subcontinuum hne
  obtain ⟨A, B, hA, hB, hAK, hBK, hAB⟩ := hHD K hK.prop.1 (hU.mono hK.prop.2)
  have hmiss (C : Set X) (hC : Subcontinuum C) (hCK : C ⊂ K) :
      ¬ U ⊆ adjoinComponents Uᶜ C := by
    intro h
    apply hCK.ne
    apply hK.eq_of_subset ⟨hC, ?_⟩ hCK.subset
    intro x hx
    rcases h hx with hxC | ⟨z, _, rfl⟩
    · exact hxC
    · exact (z.2 hx).elim
  have hAu := hmiss A hA hAK
  have hBu := hmiss B hB hBK
  have hcover := adjoin_cover ho hne hK.prop.1.1.isClosed hK.prop.2
  rw [← hAB] at hcover
  have proper {C : Set X} (h : ¬ U ⊆ C) : C ⊂ univ :=
    ssubset_of_subset_of_ne (subset_univ _) (fun e ↦ h (e ▸ subset_univ _))
  refine ⟨_, _, ⟨adjoinComponents_subcontinuum ho.isClosed_compl hA,
    adjoinComponents_subcontinuum ho.isClosed_compl hB, proper hAu, proper hBu, ?_⟩, hAu, hBu⟩
  -- Adjoining the components that meet a union distributes over its two sides.
  simpa only [adjoinComponents, preimage_union, image_union, union_assoc,
    union_comm, union_left_comm] using hcover
