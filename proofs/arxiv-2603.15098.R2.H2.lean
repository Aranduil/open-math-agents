import OMAReductions.R_arxiv_2603_15098_R2

/-!
以下内容从 OpenAI, openai/math, commit 0364b3e06d1c3b91010358658966a9ae79491f15
的 OAI/Analysis/CircleDomains、OAI/Geometry/StableBernstein 和 OAI/Geometry/Cannon
移植至本题。沿用原题球面及坐标定义，裁去无关模块并适配 Mathlib v4.33.1。
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- OAI.Analysis.CircleDomains.Topology.ComponentControl
section
namespace OMA
namespace S_arxiv_2603_15098
def IsComplementaryComponent (G K : Set Sphere) : Prop :=
  ∃ p ∈ Gᶜ, K = connectedComponentIn Gᶜ p
theorem IsComplementaryComponent.nonempty {G K : Set Sphere}
    (h : IsComplementaryComponent G K) : K.Nonempty := by
  obtain ⟨p, hp, rfl⟩ := h
  exact ⟨p, mem_connectedComponentIn hp⟩
theorem isCircleDomain_of_component_control
    {G : Set Sphere} (hopen : IsOpen G) (hconn : IsConnected G)
    {B : Type*} (component : B → Set Sphere) (marked : Set B)
    (coverage : ∀ K, IsComplementaryComponent G K → ∃ b, K = component b)
    (collapse : ∀ b, b ∉ marked → ∃ p, component b = {p})
    (filling : ∀ b, b ∈ marked → IsRoundClosedDisk (component b)) :
    IsCircleDomain G := by
  refine ⟨hopen, hconn, ?_⟩
  intro p hp
  obtain ⟨b, hb⟩ := coverage _ ⟨p, hp, rfl⟩
  rw [hb]
  by_cases hb : b ∈ marked
  · exact Or.inr (filling b hb)
  · exact Or.inl (collapse b hb)
theorem eq_zero_of_arbitrarily_small_bound {length C : ℝ}
    (hlength : 0 ≤ length) (hC : 0 ≤ C)
    (hbound : ∀ ε : ℝ, 0 < ε → length ≤ C * ε) : length = 0 := by
  by_contra hne
  have hpos : 0 < length := lt_of_le_of_ne hlength (Ne.symm hne)
  have hden : 0 < C + 1 := by linarith
  have heps : 0 < length / (2 * (C + 1)) :=
    div_pos hpos (mul_pos (by norm_num) hden)
  have hb := hbound _ heps
  have hmul := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hden)).mp
    (show length ≤ (C * length) / (2 * (C + 1)) by
      simpa only [mul_div_assoc] using hb)
  nlinarith
theorem singleton_of_arbitrarily_small_dist {X : Type*} [MetricSpace X]
    {K : Set X} (hne : K.Nonempty) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x ∈ K, ∀ y ∈ K, ∀ ε : ℝ, 0 < ε → dist x y ≤ C * ε) :
    ∃ x, K = {x} := by
  obtain ⟨x, hx⟩ := hne
  refine ⟨x, Set.Subset.antisymm ?_ ?_⟩
  · intro y hy
    have hdist := eq_zero_of_arbitrarily_small_bound dist_nonneg hC
      (hbound y hy x hx)
    exact Set.mem_singleton_iff.mpr (dist_eq_zero.mp hdist)
  · exact Set.singleton_subset_iff.mpr hx
end S_arxiv_2603_15098
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.ComponentTopology
section
namespace OMA
open Set Topology
namespace S_arxiv_2603_15098
theorem IsComplementaryComponent.disjoint_of_ne {G K L : Set Sphere}
    (hK : IsComplementaryComponent G K) (hL : IsComplementaryComponent G L)
    (hne : K ≠ L) : Disjoint K L := by
  obtain ⟨p, _, rfl⟩ := hK
  obtain ⟨q, _, rfl⟩ := hL
  apply Set.disjoint_left.mpr
  intro x hpx hqx
  exact hne ((connectedComponentIn_eq hpx).trans (connectedComponentIn_eq hqx).symm)
theorem countable_complementaryComponents_with_interior (G : Set Sphere) :
    {K : Set Sphere | IsComplementaryComponent G K ∧ (interior K).Nonempty}.Countable := by
  let : TopologicalSpace.SeparableSpace Sphere :=
    (OnePoint.isDenseEmbedding_coe (X := ℂ)).separableSpace
  let A := {K : Set Sphere | IsComplementaryComponent G K ∧ (interior K).Nonempty}
  have hdisj : A.PairwiseDisjoint id := by
    intro K hK L hL hne
    exact hK.1.disjoint_of_ne hL.1 hne
  exact hdisj.countable_of_nonempty_interior (fun _ hK => hK.2)
theorem totallyDisconnected_quotient_complement
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (G : Set X) (hG : IsOpen G) (π : X → Y) (hπ : IsQuotientMap π)
    (hsat : π ⁻¹' (π '' G) = G)
    (hfiber : ∀ y, IsConnected (π ⁻¹' {y}))
    (hcomponent : ∀ x ∈ Gᶜ, π ⁻¹' {π x} = connectedComponentIn Gᶜ x) :
    IsTotallyDisconnected (π '' G)ᶜ := by
  have hopen : IsOpen (π '' G) := hπ.isOpen_preimage.mp (by simpa only [hsat] using hG)
  intro A hAB hA y hy z hz
  have hcl : closure A ⊆ (π '' G)ᶜ :=
    hopen.isClosed_compl.closure_subset_iff.mpr hAB
  have hconn : IsConnected (closure A) := (show IsConnected A from ⟨⟨y, hy⟩, hA⟩).closure
  have hpre : IsConnected (π ⁻¹' closure A) :=
    IsCoinducing.isConnected_preimage_of_isClosed hfiber hπ.isCoinducing
      isClosed_closure hconn
  obtain ⟨p, hp⟩ := hπ.surjective y
  obtain ⟨q, hq⟩ := hπ.surjective z
  have hpA : p ∈ π ⁻¹' closure A := by simpa [hp] using subset_closure hy
  have hqA : q ∈ π ⁻¹' closure A := by simpa [hq] using subset_closure hz
  have hpreG : π ⁻¹' closure A ⊆ Gᶜ := by
    intro x hx hxG
    exact hcl hx ⟨x, hxG, rfl⟩
  have hpG : p ∈ Gᶜ := hpreG hpA
  have hsubset := hpre.isPreconnected.subset_connectedComponentIn hpA hpreG
  have hsame : q ∈ π ⁻¹' {π p} := by
    rw [hcomponent p hpG]
    exact hsubset hqA
  simpa only [mem_preimage, mem_singleton_iff, hp, hq] using hsame.symm
theorem totallyDisconnected_of_component_collapse
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (G : Set X) (hG : IsOpen G) (π : X → Y) (hcont : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Function.Surjective π)
    (hrel : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x)) :
    IsTotallyDisconnected (π '' G)ᶜ := by
  have hcomponent (x : X) (hx : x ∈ Gᶜ) :
      π ⁻¹' {π x} = connectedComponentIn Gᶜ x := by
    ext y
    constructor
    · intro hy
      have hxy : π x = π y := (show π y = π x from hy).symm
      rcases (hrel x y).mp hxy with heq | ⟨_, hmem⟩
      · simpa only [← heq] using mem_connectedComponentIn hx
      · exact hmem
    · intro hy
      exact ((hrel x y).mpr (Or.inr ⟨hx, hy⟩)).symm
  have hsingleton (x : X) (hx : x ∈ G) : π ⁻¹' {π x} = {x} := by
    ext y
    constructor
    · intro hy
      rcases (hrel x y).mp (show π x = π y from hy.symm) with hxy | ⟨hx', _⟩
      · exact hxy.symm
      · exact (hx' hx).elim
    · rintro rfl
      rfl
  have hsat : π ⁻¹' (π '' G) = G := by
    ext x
    constructor
    · rintro ⟨y, hy, heq⟩
      have hxy : x ∈ π ⁻¹' {π y} := heq.symm
      rw [hsingleton y hy] at hxy
      exact hxy ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hfiber (y : Y) : IsConnected (π ⁻¹' {y}) := by
    obtain ⟨x, rfl⟩ := hsurj y
    by_cases hx : x ∈ G
    · rw [hsingleton x hx]
      exact isConnected_singleton
    · rw [hcomponent x hx]
      exact isConnected_connectedComponentIn_iff.mpr hx
  exact totallyDisconnected_quotient_complement G hG π
    (hclosed.isQuotientMap hcont hsurj) hsat hfiber hcomponent
end S_arxiv_2603_15098
end OMA
end

-- OAI.Analysis.CircleDomains.Selection.CollapseRelation
section
namespace OMA
open Set Topology
namespace S_arxiv_2603_15098
theorem isClosed_componentCollapseRelation
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {F : Set X} (hF : IsClosed F) :
    IsClosed {p : X × X | p.1 = p.2 ∨
      (p.1 ∈ F ∧ p.2 ∈ connectedComponentIn F p.1)} := by
  let : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  let K : Set (F × F) := {p |
    ConnectedComponents.mk p.2 = ConnectedComponents.mk p.1}
  have hK : IsClosed K :=
    isClosed_eq (ConnectedComponents.continuous_coe.comp continuous_snd)
      (ConnectedComponents.continuous_coe.comp continuous_fst)
  let valPair : F × F → X × X := fun p => (p.1.val, p.2.val)
  have hval : Continuous valPair :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have himage : IsClosed (valPair '' K) := (hK.isCompact.image hval).isClosed
  have hdiag : IsClosed {p : X × X | p.1 = p.2} :=
    isClosed_eq continuous_fst continuous_snd
  convert hdiag.union himage using 1
  ext p
  constructor
  · rintro (heq | ⟨hx, hy⟩)
    · exact Or.inl heq
    · right
      rw [connectedComponentIn_eq_image hx] at hy
      obtain ⟨y, hy, hvaly⟩ := hy
      refine ⟨(⟨p.1, hx⟩, y), ?_, ?_⟩
      · exact ConnectedComponents.coe_eq_coe'.mpr hy
      · exact Prod.ext rfl hvaly
  · rintro (heq | ⟨⟨x, y⟩, hxy, hpair⟩)
    · exact Or.inl heq
    · have hx : x.val = p.1 := congrArg Prod.fst hpair
      have hy : y.val = p.2 := congrArg Prod.snd hpair
      right
      refine ⟨hx ▸ x.property, ?_⟩
      have hmem : y ∈ connectedComponent x := ConnectedComponents.coe_eq_coe'.mp hxy
      have hin : y.val ∈ connectedComponentIn F x.val := by
        rw [connectedComponentIn_eq_image x.property]
        exact ⟨y, hmem, rfl⟩
      simpa only [hx, hy] using hin
end S_arxiv_2603_15098
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.BoundaryBumping
section
namespace OMA
open Set Topology
namespace S_arxiv_2603_15098
theorem component_meets_frontier
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PreconnectedSpace X] {F : Set X} (hF : IsClosed F) (hproper : F ≠ univ)
    {x : X} (hx : x ∈ F) :
    (connectedComponentIn F x ∩ frontier F).Nonempty := by
  classical
  by_contra hnonempty
  have hdisj : Disjoint (frontier F) (connectedComponentIn F x) :=
    (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hnonempty)).symm
  let : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  let xf : F := ⟨x, hx⟩
  let K : Set F := (Subtype.val : F → X) ⁻¹' frontier F
  have hK : IsClosed K := isClosed_frontier.preimage continuous_subtype_val
  have hd : Disjoint K (connectedComponent xf) := by
    apply Set.disjoint_left.mpr
    intro z hzK hzC
    apply Set.disjoint_left.mp hdisj hzK
    rw [connectedComponentIn_eq_image hx]
    exact ⟨z, hzC, rfl⟩
  rw [connectedComponent_eq_iInter_isClopen xf] at hd
  obtain ⟨s, hs⟩ := hK.isCompact.elim_finite_subfamily_closed
    (fun U : {U : Set F // IsClopen U ∧ xf ∈ U} => U.val)
    (fun U => U.property.1.isClosed) (Set.disjoint_iff_inter_eq_empty.mp hd)
  let U : Set F := ⋂ V ∈ s, (V : Set F)
  have hU : IsClopen U := isClopen_biInter_finset fun V _ => V.property.1
  have hxU : xf ∈ U := mem_iInter₂.mpr fun V _ => V.property.2
  let W : Set X := (Subtype.val : F → X) '' U
  have hWclosed : IsClosed W := hF.isClosedMap_subtype_val U hU.isClosed
  have hWF : W ⊆ F := by
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  have hWint : W ⊆ interior F := by
    rintro _ ⟨z, hz, rfl⟩
    by_contra hzi
    have hzK : z ∈ K := ⟨subset_closure z.property, hzi⟩
    exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hs) hzK hz
  obtain ⟨O, hO, hWO⟩ :=
    Topology.IsInducing.subtypeVal.image_eq_isOpen_inter_range hU.isOpen
  change W = O ∩ range (Subtype.val : F → X) at hWO
  have hWeq : W = O ∩ interior F := by
    apply Subset.antisymm
    · intro z hz
      exact ⟨(hWO ▸ hz).1, hWint hz⟩
    · intro z hz
      rw [hWO]
      exact ⟨hz.1, ⟨⟨z, interior_subset hz.2⟩, rfl⟩⟩
  have hWopen : IsOpen W := hWeq ▸ hO.inter isOpen_interior
  have hWuniv : W = univ := (show IsClopen W from ⟨hWclosed, hWopen⟩).eq_univ
    ⟨x, xf, hxU, rfl⟩
  apply hproper
  apply Set.eq_univ_of_univ_subset
  rw [← hWuniv]
  exact hWF
theorem continuum_subset_closed_of_totallyDisconnected
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {C F B : Set X} (hC : IsCompact C) (hconn : IsConnected C)
    (hnt : C.Nontrivial) (hF : IsClosed F) (hB : IsTotallyDisconnected B)
    (hsub : C ⊆ F ∪ B) : C ⊆ F := by
  classical
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let : PreconnectedSpace C := Subtype.preconnectedSpace hconn.isPreconnected
  intro x hx
  by_contra hxF
  obtain ⟨y, hy, hyx⟩ := hnt.exists_ne x
  let xc : C := ⟨x, hx⟩
  let yc : C := ⟨y, hy⟩
  let O : Set C := ((Subtype.val : C → X) ⁻¹' F)ᶜ ∩ {yc}ᶜ
  have hO : IsOpen O := (hF.preimage continuous_subtype_val).isOpen_compl.inter
    isClosed_singleton.isOpen_compl
  have hxO : xc ∈ O := ⟨hxF, fun h => hyx (congrArg Subtype.val h).symm⟩
  obtain ⟨N, hNnhds, hNclosed, hNO⟩ := exists_mem_nhds_isClosed_subset (hO.mem_nhds hxO)
  have hxN : xc ∈ N := mem_of_mem_nhds hNnhds
  have hNproper : N ≠ univ := by
    intro h
    have hyN : yc ∈ N := by rw [h]; trivial
    exact (hNO hyN).2 rfl
  obtain ⟨z, hzC, hzfront⟩ := component_meets_frontier hNclosed hNproper hxN
  have hconnN : IsPreconnected (connectedComponentIn N xc) :=
    isPreconnected_connectedComponentIn
  have himageB : (Subtype.val : C → X) '' connectedComponentIn N xc ⊆ B := by
    rintro _ ⟨w, hw, rfl⟩
    have hwN := connectedComponentIn_subset N xc hw
    exact (hsub w.property).resolve_left (hNO hwN).1
  have hsingle := hB _ himageB (hconnN.image _ continuous_subtype_val.continuousOn)
  have hzxeq : z.val = x := hsingle ⟨z, hzC, rfl⟩
    ⟨xc, mem_connectedComponentIn hxN, rfl⟩
  have hzxc : z = xc := Subtype.ext hzxeq
  have hxfront : xc ∈ frontier N := hzxc ▸ hzfront
  exact hxfront.2 (mem_interior_iff_mem_nhds.mpr hNnhds)
end S_arxiv_2603_15098
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.ClopenNeighborhood
section
namespace OMA
open Set
namespace S_arxiv_2603_15098
theorem exists_clopen_between_component_and_open
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (x : X) {O : Set X} (hO : IsOpen O) (hC : connectedComponent x ⊆ O) :
    ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ V ⊆ O := by
  classical
  have hd : Disjoint Oᶜ (connectedComponent x) :=
    Set.disjoint_left.mpr (fun y hy hyC => hy (hC hyC))
  rw [connectedComponent_eq_iInter_isClopen x] at hd
  obtain ⟨s, hs⟩ := hO.isClosed_compl.isCompact.elim_finite_subfamily_closed
    (fun V : {V : Set X // IsClopen V ∧ x ∈ V} => V.val)
    (fun V => V.property.1.isClosed) (Set.disjoint_iff_inter_eq_empty.mp hd)
  refine ⟨⋂ V ∈ s, (V : Set X), isClopen_biInter_finset (fun V _ => V.property.1),
    mem_iInter₂.mpr (fun V _ => V.property.2), ?_⟩
  intro y hy
  by_contra hyO
  exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hs) hyO hy
theorem exists_clopen_neighborhood_of_singleton_component
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (x : X) (hC : connectedComponent x = {x}) {O : Set X}
    (hO : IsOpen O) (hx : x ∈ O) :
    ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ V ⊆ O :=
  exists_clopen_between_component_and_open x hO (by simpa only [hC, singleton_subset_iff] using hx)
end S_arxiv_2603_15098
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.FiniteClopenRefinement
section
namespace OMA
open Set Function
noncomputable section
namespace S_arxiv_2603_15098
lemma finite_disjoint_clopen_refinement
    {X : Type*} [TopologicalSpace X] (I : Type*) [Finite I] :
    ∀ (D : I → Set X), (∀ i, IsClopen (D i)) →
      ∃ C : I → Set X, (∀ i, IsClopen (C i)) ∧
        Pairwise (fun i j => Disjoint (C i) (C j)) ∧
        (∀ i, C i ⊆ D i) ∧ (⋃ i, C i) = ⋃ i, D i := by
  induction I using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro D hD
    obtain ⟨C,hC,hd,hsub,hcov⟩ := ih (D ∘ e) (fun i => hD (e i))
    refine ⟨C ∘ e.symm,fun i => hC (e.symm i),?_,?_,?_⟩
    · intro i j hij
      exact hd (fun h => hij (e.symm.injective h))
    · intro i
      simpa only [Function.comp_apply,e.apply_symm_apply] using hsub (e.symm i)
    · simp only [Function.comp_apply] at hcov ⊢
      rw [e.symm.surjective.iUnion_comp C,hcov,e.surjective.iUnion_comp D]
  | h_empty =>
    intro D hD
    exact ⟨D,hD,fun i => PEmpty.elim i,fun _ => Subset.rfl,rfl⟩
  | @h_option I inst ih =>
    intro D hD
    let D' : I → Set X := fun i => D (some i) \ D none
    obtain ⟨C,hC,hd,hsub,hcov⟩ := ih D' (fun i => (hD (some i)).diff (hD none))
    let C' : Option I → Set X := fun i => Option.casesOn i (D none) C
    refine ⟨C',?_,?_,?_,?_⟩
    · rintro (_ | i)
      · exact hD none
      · exact hC i
    · rintro (_ | i) (_ | j) hij
      · exact (hij rfl).elim
      · exact Set.disjoint_left.mpr (fun x hx hxC => (hsub j hxC).2 hx)
      · exact Set.disjoint_left.mpr (fun x hxC hx => (hsub i hxC).2 hx)
      · exact hd (fun h => hij (congrArg some h))
    · rintro (_ | i)
      · exact Subset.rfl
      · exact (hsub i).trans sdiff_subset
    · apply Subset.antisymm
      · intro x hx
        obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        cases i with
        | none => exact mem_iUnion.mpr ⟨none,hi⟩
        | some i => exact mem_iUnion.mpr ⟨some i,(hsub i hi).1⟩
      · intro x hx
        by_cases hx0 : x ∈ D none
        · exact mem_iUnion.mpr ⟨none,hx0⟩
        · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
          cases i with
          | none => exact (hx0 hi).elim
          | some i =>
            have hx' : x ∈ ⋃ j, D' j := mem_iUnion.mpr ⟨i,hi,hx0⟩
            rw [← hcov] at hx'
            obtain ⟨j,hj⟩ := mem_iUnion.mp hx'
            exact mem_iUnion.mpr ⟨some j,hj⟩
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.CompactClopenPartition
section
namespace OMA
open Set Topology
noncomputable section
namespace S_arxiv_2603_15098
lemma compact_clopen_partition_of_component_cover
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (O : X → Set X) (hO : ∀ x, IsOpen (O x))
    (hcomp : ∀ x, connectedComponent x ⊆ O x) :
    ∃ (s : Finset X) (C : s → Set X),
      (∀ i, IsClopen (C i)) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      (⋃ i, C i) = univ ∧ ∀ i, C i ⊆ O i.val := by
  classical
  choose V hV hxV hVO using fun x =>
    exists_clopen_between_component_and_open x (hO x) (hcomp x)
  have hcover : (univ : Set X) ⊆ ⋃ x, V x := by
    intro x _
    exact mem_iUnion.mpr ⟨x,hxV x⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover V (fun x => (hV x).isOpen) hcover
  obtain ⟨C,hC,hd,hCV,hcov⟩ := finite_disjoint_clopen_refinement s
    (fun i => V i.val) (fun i => hV i.val)
  refine ⟨s,C,hC,hd,?_,fun i => (hCV i).trans (hVO i.val)⟩
  rw [hcov]
  apply eq_univ_of_forall
  intro x
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,hxi⟩
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.CompactObstaclePartition
section
namespace OMA
open Set Topology
noncomputable section
namespace S_arxiv_2603_15098
lemma compact_obstacle_partition
    {F : Set ℂ} (hF : IsCompact F) (O : F → Set ℂ)
    (hO : ∀ x, IsOpen (O x))
    (hcomp : ∀ x : F, connectedComponentIn F x.val ⊆ O x) :
    ∃ (s : Finset F) (A : s → Set ℂ),
      (∀ i, IsCompact (A i)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (⋃ i, A i) = F ∧ (∀ i, A i ⊆ O i.val) ∧
      (∀ i, A i ⊆ F) ∧ ∀ i, IsClosed (F \ A i) := by
  let : CompactSpace F := isCompact_iff_compactSpace.mp hF
  have hcomponent (x : F) : connectedComponent x ⊆ Subtype.val ⁻¹' O x := by
    intro y hy
    apply hcomp x
    rw [connectedComponentIn_eq_image x.property]
    exact ⟨y,hy,rfl⟩
  obtain ⟨s,C,hC,hd,hcover,hCO⟩ := compact_clopen_partition_of_component_cover
    (fun x : F => Subtype.val ⁻¹' O x)
    (fun x => (hO x).preimage continuous_subtype_val) hcomponent
  let A (i : s) : Set ℂ := Subtype.val '' C i
  have hAF (i : s) : A i ⊆ F := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  refine ⟨s,A,fun i => (hC i).isClosed.isCompact.image continuous_subtype_val,?_,?_,?_,hAF,?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨a,ha,he⟩ ⟨b,hb,hbval⟩
    have hab : a=b := Subtype.ext (he.trans hbval.symm)
    exact Set.disjoint_left.mp (hd hij) ha (hab.symm ▸ hb)
  · apply Subset.antisymm
    · exact iUnion_subset hAF
    · intro x hx
      have hh : (⟨x,hx⟩ : F) ∈ ⋃ i, C i := by rw [hcover]; trivial
      obtain ⟨i,hi⟩ := mem_iUnion.mp hh
      exact mem_iUnion.mpr ⟨i,⟨⟨x,hx⟩,hi,rfl⟩⟩
  · intro i x hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact hCO i hy
  · intro i
    have he : F \ A i = Subtype.val '' (C i)ᶜ := by
      ext x
      constructor
      · rintro ⟨hxF,hxA⟩
        exact ⟨⟨x,hxF⟩,fun h => hxA ⟨⟨x,hxF⟩,h,rfl⟩,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        refine ⟨x.property,?_⟩
        rintro ⟨y,hy,hyx⟩
        exact hx (Subtype.ext hyx ▸ hy)
    rw [he]
    exact hF.isClosed.isClosedMap_subtype_val _ (hC i).isOpen.isClosed_compl
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Selection.Nonseparation
section
namespace OMA
open Set Topology
namespace S_arxiv_2603_15098
private theorem isClosed_componentIn {X : Type*} [TopologicalSpace X]
    {F : Set X} (hF : IsClosed F) (x : X) : IsClosed (connectedComponentIn F x) := by
  by_cases hx : x ∈ F
  · rw [connectedComponentIn_eq_image hx]
    exact hF.isClosedMap_subtype_val _ isClosed_connectedComponent
  · rw [connectedComponentIn_eq_empty hx]
    exact isClosed_empty
theorem nonseparating_complementaryComponent
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    {G : Set X} (hopen : IsOpen G) (hconn : IsConnected G) {p : X} (hp : p ∉ G) :
    IsConnected (connectedComponentIn Gᶜ p)ᶜ := by
  let Q := connectedComponentIn Gᶜ p
  have hQF : Q ⊆ Gᶜ := connectedComponentIn_subset _ _
  have hQclosed : IsClosed Q := isClosed_componentIn hopen.isClosed_compl p
  have hQconn : IsConnected Q := isConnected_connectedComponentIn_iff.mpr hp
  obtain ⟨a, ha⟩ := hconn.nonempty
  have haQ : a ∈ Qᶜ := fun ha' => hQF ha' ha
  have hcommon : ∀ x ∈ Qᶜ, a ∈ connectedComponentIn Qᶜ x := by
    intro x hx
    let V := connectedComponentIn Qᶜ x
    have hxV : x ∈ V := mem_connectedComponentIn hx
    have hVconn : IsConnected V := isConnected_connectedComponentIn_iff.mpr hx
    have hVopen : IsOpen V := hQclosed.isOpen_compl.connectedComponentIn
    by_contra haV
    have hVF : V ⊆ Gᶜ := by
      intro y hyV hyG
      have hGy : G ⊆ connectedComponentIn Qᶜ y :=
        hconn.isPreconnected.subset_connectedComponentIn hyG
          (fun z hz hQz => hQF hQz hz)
      have heq : V = connectedComponentIn Qᶜ y := connectedComponentIn_eq hyV
      apply haV
      change a ∈ V
      rw [heq]
      exact hGy ha
    have hVne : V ≠ univ := by
      intro h
      apply haV
      change a ∈ V
      rw [h]
      exact mem_univ a
    obtain ⟨z, hz⟩ := nonempty_frontier_iff.mpr ⟨⟨x, hxV⟩, hVne⟩
    have hznotV : z ∉ V := by
      have hn : z ∉ interior V := hz.2
      simpa only [hVopen.interior_eq] using hn
    have hzQ : z ∈ Q := by
      by_contra hzQ
      let W := connectedComponentIn Qᶜ z
      have hzW : z ∈ W := mem_connectedComponentIn hzQ
      have hWopen : IsOpen W := hQclosed.isOpen_compl.connectedComponentIn
      obtain ⟨t, htW, htV⟩ := mem_closure_iff.mp hz.1 W hWopen hzW
      have heq : V = W :=
        (connectedComponentIn_eq htV).trans (connectedComponentIn_eq htW).symm
      exact hznotV (heq.symm ▸ hzW)
    have hclVF : closure V ⊆ Gᶜ :=
      hopen.isClosed_compl.closure_subset_iff.mpr hVF
    have hunion : IsConnected (Q ∪ closure V) :=
      hQconn.union ⟨z, hzQ, hz.1⟩ hVconn.closure
    have hmax : Q ∪ closure V ⊆ Q :=
      hunion.isPreconnected.subset_connectedComponentIn
        (Or.inl (mem_connectedComponentIn hp)) (union_subset hQF hclVF)
    exact hx (hmax (Or.inr (subset_closure hxV)))
  have heq : connectedComponentIn Qᶜ a = Qᶜ := by
    apply Set.Subset.antisymm (connectedComponentIn_subset _ _)
    intro x hx
    rw [← connectedComponentIn_eq (hcommon x hx)]
    exact mem_connectedComponentIn hx
  rw [← heq]
  exact isConnected_connectedComponentIn_iff.mpr haQ
end S_arxiv_2603_15098
end OMA
end

-- OAI.Analysis.CircleDomains.Selection.SaturatedNonseparation
section
namespace OMA
open Set Topology
namespace S_arxiv_2603_15098
lemma nonseparating_closed_saturated_complement
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    {G A : Set X} (hG : IsOpen G) (hc : IsConnected G) (hA : IsClosed A)
    (hAF : A ⊆ Gᶜ)
    (hsat : ∀ x ∈ A, connectedComponentIn Gᶜ x ⊆ A) : IsConnected Aᶜ := by
  obtain ⟨a,ha⟩ := hc.nonempty
  have haA : a ∈ Aᶜ := fun h => hAF h ha
  have hcommon : ∀ x ∈ Aᶜ, a ∈ connectedComponentIn Aᶜ x := by
    intro x hx
    let V := connectedComponentIn Aᶜ x
    have hxV : x ∈ V := mem_connectedComponentIn hx
    have hVc : IsConnected V := isConnected_connectedComponentIn_iff.mpr hx
    have hVo : IsOpen V := hA.isOpen_compl.connectedComponentIn
    by_contra haV
    have hVF : V ⊆ Gᶜ := by
      intro y hy hyG
      have hGsub : G ⊆ connectedComponentIn Aᶜ y :=
        hc.isPreconnected.subset_connectedComponentIn hyG (fun z hz hzA => hAF hzA hz)
      have he : V = connectedComponentIn Aᶜ y := connectedComponentIn_eq hy
      apply haV
      change a ∈ V
      rw [he]
      exact hGsub ha
    have hVne : V ≠ univ := by
      intro he
      apply haV
      change a ∈ V
      rw [he]
      exact mem_univ a
    obtain ⟨z,hz⟩ := nonempty_frontier_iff.mpr ⟨⟨x,hxV⟩,hVne⟩
    have hznot : z ∉ V := by
      simpa only [hVo.interior_eq] using hz.2
    have hzA : z ∈ A := by
      by_contra hn
      let W := connectedComponentIn Aᶜ z
      have hzW : z ∈ W := mem_connectedComponentIn hn
      have hWo : IsOpen W := hA.isOpen_compl.connectedComponentIn
      obtain ⟨t,htW,htV⟩ := mem_closure_iff.mp hz.1 W hWo hzW
      have he : V=W := (connectedComponentIn_eq htV).trans (connectedComponentIn_eq htW).symm
      exact hznot (he.symm ▸ hzW)
    have hclVF : closure V ⊆ Gᶜ := hG.isClosed_compl.closure_subset_iff.mpr hVF
    have hclVsub : closure V ⊆ connectedComponentIn Gᶜ z :=
      hVc.closure.isPreconnected.subset_connectedComponentIn hz.1 hclVF
    exact hx (hsat z hzA (hclVsub (subset_closure hxV)))
  have he : connectedComponentIn Aᶜ a=Aᶜ := by
    apply Subset.antisymm (connectedComponentIn_subset _ _)
    intro x hx
    rw [← connectedComponentIn_eq (hcommon x hx)]
    exact mem_connectedComponentIn hx
  rw [← he]
  exact isConnected_connectedComponentIn_iff.mpr haA
lemma saturated_of_closed_relative_piece
    {X : Type*} [TopologicalSpace X] {F A : Set X}
    (hA : IsClosed A) (hFA : IsClosed (F \ A)) (hAF : A ⊆ F) :
    ∀ x ∈ A, connectedComponentIn F x ⊆ A := by
  intro x hx
  have hcomp := isPreconnected_connectedComponentIn (F := F) (x := x)
  have hcover : connectedComponentIn F x ⊆ A ∪ (F \ A) := by
    intro y hy
    by_cases hyA : y ∈ A
    · exact Or.inl hyA
    · exact Or.inr ⟨connectedComponentIn_subset _ _ hy,hyA⟩
  have hd : Disjoint A (F \ A) := Set.disjoint_left.mpr fun _ ha hb => hb.2 ha
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hcomp A (F \ A) hA hFA
    hcover (by rw [hd.inter_eq,inter_empty]) with h | h
  · exact h
  · exact (h (mem_connectedComponentIn (hAF hx))).2 hx |>.elim
lemma nonseparating_closed_relative_complement_piece
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    {G A : Set X} (hG : IsOpen G) (hc : IsConnected G) (hA : IsClosed A)
    (hGA : IsClosed (Gᶜ \ A)) (hAF : A ⊆ Gᶜ) : IsConnected Aᶜ :=
  nonseparating_closed_saturated_complement hG hc hA hAF
    (saturated_of_closed_relative_piece hA hGA hAF)
end S_arxiv_2603_15098
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.CutoffStaircase
section
end

-- OAI.Analysis.CircleDomains.Topology.CollarExtension
section
end

-- OAI.Analysis.CircleDomains.Sobolev.SmoothContours
section
namespace OMA
open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff
namespace S_arxiv_2603_15098
theorem exists_smooth_planar_cutoff {A O : Set ℂ}
    (hA : IsCompact A) (hO : IsOpen O) (hAO : A ⊆ O) :
    ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ O ∧ (∀ z, f z ∈ Icc 0 1) ∧
      ∀ᶠ z in 𝓝ˢ A, f z = 1 := by
  obtain ⟨V, hV, hAV, hVO, hVc⟩ :=
    exists_open_between_and_isCompact_closure hA hO hAO
  have hdisj : Disjoint Vᶜ A :=
    Set.disjoint_left.mpr (fun z hz hzA => hz (hAV hzA))
  obtain ⟨f, hzero, hone, hrange⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓘(ℝ, ℂ))
      hV.isClosed_compl hA.isClosed hdisj (n := (⊤ : ℕ∞))
  have hsupp : Function.support (f : ℂ → ℝ) ⊆ V := by
    intro z hz
    by_contra hzV
    exact hz (hzero.self_of_nhdsSet z hzV)
  have htsupp : tsupport (f : ℂ → ℝ) ⊆ closure V := closure_mono hsupp
  refine ⟨f, contMDiff_iff_contDiff.mp f.contMDiff, ?_, htsupp.trans hVO, hrange, hone⟩
  exact hVc.of_isClosed_subset isClosed_closure htsupp
def IsPlanarRegularValue (f : ℂ → ℝ) (t : ℝ) : Prop :=
  ∀ z, f z = t → fderiv ℝ f z ≠ 0
def SmoothPlanarSard : Prop :=
  ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    volume (f '' {z | fderiv ℝ f z = 0}) = 0
theorem exists_regular_value_in_interval (hsard : SmoothPlanarSard)
    {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hcompact : HasCompactSupport f)
    {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, IsPlanarRegularValue f t := by
  have hnull := hsard f hf hcompact
  have hpositive : 0 < volume (Ioo a b \ (f '' {z | fderiv ℝ f z = 0})) := by
    rw [measure_sdiff_null hnull, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  obtain ⟨t, ht, htnot⟩ := nonempty_of_measure_ne_zero hpositive.ne'
  refine ⟨t, ht, ?_⟩
  intro z hz hcrit
  exact htnot ⟨z, hcrit, hz⟩
theorem closure_superlevel_subset_tsupport {f : ℂ → ℝ} {t : ℝ} (ht : 0 < t) :
    closure {z | t < f z} ⊆ tsupport f := by
  apply closure_mono
  intro z hz
  exact ne_of_gt (ht.trans hz)
theorem isCompact_nonzero_level {f : ℂ → ℝ} (hf : Continuous f)
    (hcompact : HasCompactSupport f) {t : ℝ} (ht : t ≠ 0) :
    IsCompact {z | f z = t} := by
  apply hcompact.of_isClosed_subset (isClosed_eq hf continuous_const)
  intro z hz
  apply subset_tsupport
  change f z ≠ 0
  rwa [hz]
theorem exists_smooth_regular_superlevel_neighborhood
    (hsard : SmoothPlanarSard) {A O : Set ℂ}
    (hA : IsCompact A) (hO : IsOpen O) (hAO : A ⊆ O) :
    ∃ (f : ℂ → ℝ) (t : ℝ), ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ O ∧ (∀ z, f z ∈ Icc 0 1) ∧ t ∈ Ioo 0 1 ∧
      IsOpen {z | t < f z} ∧ A ⊆ {z | t < f z} ∧
      IsCompact (closure {z | t < f z}) ∧ closure {z | t < f z} ⊆ O ∧
      IsCompact {z | f z = t} ∧ IsPlanarRegularValue f t ∧
      frontier {z | t < f z} ⊆ {z | f z = t} := by
  obtain ⟨f, hf, hcompact, hsupp, hrange, hone⟩ := exists_smooth_planar_cutoff hA hO hAO
  obtain ⟨t, ht, hregular⟩ := exists_regular_value_in_interval hsard hf hcompact zero_lt_one
  have hclosure := closure_superlevel_subset_tsupport (f := f) ht.1
  refine ⟨f, t, hf, hcompact, hsupp, hrange, ht, isOpen_lt continuous_const hf.continuous,
    ?_, hcompact.of_isClosed_subset isClosed_closure hclosure, hclosure.trans hsupp,
    isCompact_nonzero_level hf.continuous hcompact ht.1.ne', hregular, ?_⟩
  · intro z hz
    change t < f z
    rw [hone.self_of_nhdsSet z hz]
    exact ht.2
  · intro z hz
    exact (frontier_lt_subset_eq continuous_const hf.continuous hz).symm
theorem exists_regular_superlevel_isolating_obstacle
    (hsard : SmoothPlanarSard) {A F V : Set ℂ}
    (hA : IsCompact A) (hAF : A ⊆ F) (hFA : IsClosed (F \ A))
    (hV : IsOpen V) (hAV : A ⊆ V) :
    ∃ (f : ℂ → ℝ) (t : ℝ), ContDiff ℝ ∞ f ∧ t ∈ Ioo 0 1 ∧
      IsOpen {z | t < f z} ∧ A ⊆ {z | t < f z} ∧
      IsCompact (closure {z | t < f z}) ∧ closure {z | t < f z} ⊆ V ∧
      closure {z | t < f z} ∩ F = A ∧ IsCompact {z | f z = t} ∧
      IsPlanarRegularValue f t ∧ Disjoint {z | f z = t} F ∧
      Disjoint (frontier {z | t < f z}) F := by
  let O : Set ℂ := V ∩ (F \ A)ᶜ
  have hO : IsOpen O := hV.inter hFA.isOpen_compl
  have hAO : A ⊆ O := fun z hz => ⟨hAV hz, fun hbad => hbad.2 hz⟩
  obtain ⟨f, t, hf, _, hsupp, _, ht, hopen, hAU, hcompact, hclO,
    hlevel, hregular, hfront⟩ := exists_smooth_regular_superlevel_neighborhood hsard hA hO hAO
  have hclF : closure {z | t < f z} ∩ F = A := by
    apply Set.Subset.antisymm
    · intro z hz
      have hnot : z ∉ F \ A := (hclO hz.1).2
      by_contra hzA
      exact hnot ⟨hz.2, hzA⟩
    · intro z hz
      exact ⟨subset_closure (hAU hz), hAF hz⟩
  have hdisj : Disjoint {z | f z = t} F := by
    apply Set.disjoint_left.mpr
    intro z hz hzF
    have hzSupp : z ∈ tsupport f := subset_tsupport f (by
      change f z ≠ 0
      rw [hz]
      exact ht.1.ne')
    have hzA : z ∈ A := by
      by_contra hnot
      exact (hsupp hzSupp).2 ⟨hzF, hnot⟩
    have := hAU hzA
    change t < f z at this
    rw [hz] at this
    exact lt_irrefl _ this
  exact ⟨f, t, hf, ht, hopen, hAU, hcompact, fun z hz => (hclO hz).1,
    hclF, hlevel, hregular, hdisj, hdisj.mono_left hfront⟩
end S_arxiv_2603_15098
end OMA
end

-- OAI.Analysis.CircleDomains.Sobolev.ComplexCovectorWedge
section
namespace OMA
open Set Function
noncomputable section
namespace S_arxiv_2603_15098
 theorem complexCovector_apply (L : ℂ →L[ℝ] ℝ) (z : ℂ) :
    L z = z.re * L 1 + z.im * L Complex.I := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  calc
    L z = L (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg L hz
    _ = _ := by simp only [map_add, map_smul, smul_eq_mul]
 theorem complexCovector_dualVector_norm_le (L : ℂ →L[ℝ] ℝ) :
    ‖(L 1 : ℂ) + (L Complex.I : ℂ) * Complex.I‖ ≤ ‖L‖ := by
  let z : ℂ := (L 1 : ℂ) + (L Complex.I : ℂ) * Complex.I
  have hzre : z.re = L 1 := by simp [z]
  have hzim : z.im = L Complex.I := by simp [z]
  have hnorm : ‖z‖ ^ 2 = (L 1) ^ 2 + (L Complex.I) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hzre, hzim]
    ring
  have hval : L z = ‖z‖ ^ 2 := by
    rw [complexCovector_apply, hzre, hzim, hnorm]
    ring
  have hle := L.le_opNorm z
  rw [hval, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hle
  by_cases hz : ‖z‖ = 0
  · change ‖z‖ ≤ ‖L‖
    rw [hz]
    exact norm_nonneg _
  · have hzpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    change ‖z‖ ≤ ‖L‖
    nlinarith
 theorem complexCovector_wedge_bound (A B : ℂ →L[ℝ] ℝ) :
    |A 1 * B Complex.I - A Complex.I * B 1| ≤ ‖A‖ * ‖B‖ := by
  let z : ℂ := (B 1 : ℂ) + (B Complex.I : ℂ) * Complex.I
  let w : ℂ := -Complex.I * z
  have hwre : w.re = B Complex.I := by simp [w, z]
  have hwim : w.im = -B 1 := by simp [w, z]
  have hval : A w = A 1 * B Complex.I - A Complex.I * B 1 := by
    rw [complexCovector_apply, hwre, hwim]
    ring
  have hwnorm : ‖w‖ = ‖z‖ := by simp only [w, norm_mul, norm_neg, Complex.norm_I, one_mul]
  calc
    _ = ‖A w‖ := by rw [hval, Real.norm_eq_abs]
    _ ≤ ‖A‖ * ‖w‖ := A.le_opNorm w
    _ = ‖A‖ * ‖z‖ := by rw [hwnorm]
    _ ≤ ‖A‖ * ‖B‖ := mul_le_mul_of_nonneg_left
      (complexCovector_dualVector_norm_le B) (norm_nonneg _)
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.CompactTransverseField
section
namespace OMA
open Set Function Filter
open scoped Topology ContDiff NNReal
noncomputable section
namespace S_arxiv_2603_15098
 def complexScalarGradient (f : ℂ → ℝ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1 : ℂ) + (fderiv ℝ f z Complex.I : ℂ) * Complex.I
lemma complexScalarGradient_smooth {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (complexScalarGradient f) := by
  have hd := hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  exact (Complex.ofRealCLM.contDiff.comp (hd.clm_apply contDiff_const)).add
    ((Complex.ofRealCLM.contDiff.comp (hd.clm_apply contDiff_const)).mul contDiff_const)
lemma complexScalarGradient_positive {f : ℂ → ℝ} {z : ℂ}
    (hz : fderiv ℝ f z ≠ 0) : 0 < fderiv ℝ f z (complexScalarGradient f z) := by
  have he : fderiv ℝ f z (complexScalarGradient f z) =
      (fderiv ℝ f z 1)^2 + (fderiv ℝ f z Complex.I)^2 := by
    rw [complexCovector_apply]
    simp only [complexScalarGradient, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  rw [he]
  have hn : fderiv ℝ f z 1 ≠ 0 ∨ fderiv ℝ f z Complex.I ≠ 0 := by
    by_contra! hc
    apply hz
    ext v
    rw [complexCovector_apply, hc.1, hc.2]
    simp
  rcases hn with hn | hn <;> nlinarith [sq_pos_of_ne_zero hn,
    sq_nonneg (fderiv ℝ f z 1), sq_nonneg (fderiv ℝ f z Complex.I)]
lemma exists_compact_transverse_field {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    {K : Set ℂ} (hK : IsCompact K) (hregular : ∀ z ∈ K, fderiv ℝ f z ≠ 0) :
    ∃ (V : ℂ → ℂ) (L : ℝ≥0), ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
      LipschitzWith L V ∧ ∀ z ∈ K, 0 < fderiv ℝ f z (V z) := by
  obtain ⟨χ, hχ, hc, _, _, hone⟩ :=
    exists_smooth_planar_cutoff hK isOpen_univ (subset_univ _)
  let V : ℂ → ℂ := fun z => χ z • complexScalarGradient f z
  have hs : ContDiff ℝ ∞ V := hχ.smul (complexScalarGradient_smooth hf)
  have hVc : HasCompactSupport V := hc.smul_right
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hVc hs (by simp)
  refine ⟨V, L, hs, hVc, hL, ?_⟩
  intro z hz
  have hχz := hone.self_of_nhdsSet z hz
  simpa only [V, hχz, one_smul] using complexScalarGradient_positive (hregular z hz)
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.CompactLevelTangent
section
namespace OMA
open Set Function Filter
open scoped Topology ContDiff NNReal
noncomputable section
namespace S_arxiv_2603_15098
lemma complexScalarGradient_tangent (f : ℂ → ℝ) (z : ℂ) :
    (fderiv ℝ f z) (Complex.I * complexScalarGradient f z) = 0 := by
  rw [complexCovector_apply]
  simp only [complexScalarGradient,Complex.mul_re,Complex.mul_im,Complex.add_re,
    Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring
lemma complexScalarGradient_ne_zero {f : ℂ → ℝ} {z : ℂ} (hz : fderiv ℝ f z ≠ 0) :
    complexScalarGradient f z ≠ 0 := by
  intro h
  have hp := complexScalarGradient_positive hz
  rw [h,map_zero] at hp
  exact (lt_irrefl 0) hp
lemma exists_compact_level_tangent {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    {K : Set ℂ} (hK : IsCompact K) (hregular : ∀ z ∈ K, fderiv ℝ f z ≠ 0) :
    ∃ (V : ℂ → ℂ) (L : ℝ≥0), ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
      LipschitzWith L V ∧ (∀ z, (fderiv ℝ f z) (V z) = 0) ∧
      (∀ z ∈ K, V z ≠ 0) := by
  obtain ⟨χ,hχ,hc,_,_,hone⟩ :=
    exists_smooth_planar_cutoff hK isOpen_univ (subset_univ _)
  let V : ℂ → ℂ := fun z => χ z • (Complex.I * complexScalarGradient f z)
  have hs : ContDiff ℝ ∞ V := hχ.smul (contDiff_const.mul (complexScalarGradient_smooth hf))
  have hVc : HasCompactSupport V := hc.smul_right
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hVc hs (by simp)
  refine ⟨V,L,hs,hVc,hL,?_,?_⟩
  · intro z
    simp only [V,map_smul,complexScalarGradient_tangent,smul_zero]
  · intro z hz
    have hχz := hone.self_of_nhdsSet z hz
    simp only [V,hχz,one_smul]
    exact mul_ne_zero Complex.I_ne_zero (complexScalarGradient_ne_zero (hregular z hz))
lemma integral_curve_preserves_scalar {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    {V : ℂ → ℂ} (htangent : ∀ z, (fderiv ℝ f z) (V z) = 0)
    {γ : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (V (γ t)) t) (s t : ℝ) :
    f (γ s) = f (γ t) := by
  have hd (t : ℝ) : HasDerivAt (f ∘ γ) 0 t := by
    have h := (hf.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)
    simpa only [htangent] using h
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) s t
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.CompactVectorFieldFlow
section
namespace OMA
open Set Function Filter Metric
open scoped Topology ContDiff Manifold NNReal
noncomputable section
namespace S_arxiv_2603_15098
lemma compact_vector_field_global_curve {V : ℂ → ℂ}
    (hV : ContDiff ℝ ∞ V) (hc : HasCompactSupport V) (x : ℂ) :
    ∃ γ : ℝ → ℂ, γ 0 = x ∧ ∀ t, HasDerivAt γ (V (γ t)) t := by
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hV (by simp)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hV.continuous
  let M : ℝ≥0 := ⟨max C 0,le_max_right _ _⟩
  have hM (z : ℂ) : ‖V z‖ ≤ M := (hC z).trans (le_max_left _ _)
  have hlocal (z : ℂ) : ∃ γ : ℝ → ℂ, γ 0 = z ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt γ (V (γ t)) t := by
    let t₀ : Icc (-1 : ℝ) 1 := ⟨0,by norm_num⟩
    have hp : IsPicardLindelof (fun _ : ℝ => V) t₀ z (M+1) 0 M L := by
      refine ⟨fun _ _ => hL.lipschitzOnWith,fun _ _ => continuousOn_const,
        fun _ _ w _ => hM w,?_⟩
      simp only [t₀,NNReal.coe_add,NNReal.coe_one,NNReal.coe_zero,sub_zero,zero_sub,
        neg_neg,max_self]
      simp
    obtain ⟨γ,hγ0,hγ⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt
      (mem_closedBall_self (show (0 : ℝ) ≤ (0 : ℝ≥0) from le_rfl))
    refine ⟨γ,hγ0,?_⟩
    intro t ht
    exact (hγ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hv : ContMDiff (𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ)).tangent 1
      (fun z : ℂ => (⟨z,V z⟩ : TangentBundle (𝓘(ℝ,ℂ)) ℂ)) := by
    intro z
    apply (Bundle.contMDiffAt_section (IB := 𝓘(ℝ,ℂ))
      (E := TangentSpace (𝓘(ℝ,ℂ))) (s := fun z : ℂ => V z) z).mpr
    convert ((hV.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).contMDiff).contMDiffAt using 1
    simp [mfld_simps]
  obtain ⟨γ,hγ0,hγ⟩ := exists_isMIntegralCurve_of_isMIntegralCurveOn hv
    (show (0 : ℝ) < 1 by norm_num) (fun z => by
      obtain ⟨γ,hγ0,hγ⟩ := hlocal z
      refine ⟨γ,hγ0,?_⟩
      intro t ht
      exact (hasMFDerivAt_iff_hasFDerivAt.mpr (hγ t ht).hasFDerivAt).hasMFDerivWithinAt) x
  refine ⟨γ,hγ0,?_⟩
  intro t
  exact hasDerivAt_iff_hasFDerivAt.mpr (hasMFDerivAt_iff_hasFDerivAt.mp (hγ t))
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Selection.RegularLevelFlow
section
namespace OMA
open Set Function Filter
open scoped Topology ContDiff NNReal
noncomputable section
namespace S_arxiv_2603_15098
lemma smooth_integral_curve {V : ℂ → ℂ} (hV : ContDiff ℝ ∞ V)
    {γ : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (V (γ t)) t) : ContDiff ℝ ∞ γ := by
  have hd : Differentiable ℝ γ := fun t => (hγ t).differentiableAt
  have he : deriv γ = V ∘ γ := funext fun t => (hγ t).deriv
  apply contDiff_infty.mpr
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr hd.continuous
  | succ n ih =>
    rw [Nat.cast_add,Nat.cast_one,contDiff_succ_iff_deriv]
    refine ⟨hd,by simp,?_⟩
    rw [he]
    exact (contDiff_infty.mp hV n).comp ih
structure CompactRegularLevelFlow (f : ℂ → ℝ) (a : ℝ) where
  field : ℂ → ℂ
  lipschitzConstant : ℝ≥0
  smooth : ContDiff ℝ ∞ field
  compact : HasCompactSupport field
  lipschitz : LipschitzWith lipschitzConstant field
  tangent : ∀ z, (fderiv ℝ f z) (field z) = 0
  trajectory : {z // f z = a} → ℝ → ℂ
  initial : ∀ z, trajectory z 0 = z.val
  equation : ∀ z t, HasDerivAt (trajectory z) (field (trajectory z t)) t
  scalar : ∀ z t, f (trajectory z t) = a
  trajectory_smooth : ∀ z, ContDiff ℝ ∞ (trajectory z)
  regular : ∀ z t, deriv (trajectory z) t ≠ 0
lemma exists_compact_regular_level_flow {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    {a : ℝ} (ha : IsPlanarRegularValue f a) (hc : IsCompact {z | f z = a}) :
    Nonempty (CompactRegularLevelFlow f a) := by
  obtain ⟨V,L,hV,hVc,hVL,ht,hne⟩ := exists_compact_level_tangent hf hc (fun z hz => ha z hz)
  have he (z : {z // f z = a}) : ∃ γ : ℝ → ℂ, γ 0 = z.val ∧ ∀ t, HasDerivAt γ (V (γ t)) t :=
    compact_vector_field_global_curve hV hVc z.val
  choose γ hγ0 hγ using he
  have hscalar (z : {z // f z = a}) (t : ℝ) : f (γ z t) = a := by
    calc
      f (γ z t) = f (γ z 0) := integral_curve_preserves_scalar hf ht (hγ z) t 0
      _ = a := by rw [hγ0]; exact z.property
  refine ⟨⟨V,L,hV,hVc,hVL,ht,γ,hγ0,hγ,hscalar,fun z => smooth_integral_curve hV (hγ z),?_⟩⟩
  intro z t
  rw [(hγ z t).deriv]
  exact hne _ (hscalar z t)
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Selection.RegularLevelFlowOrbit
section
namespace OMA
open Set Function
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
lemma CompactRegularLevelFlow.trajectory_shift {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (x : {z // f z = a}) (s t : ℝ) :
    F.trajectory ⟨F.trajectory x s,F.scalar x s⟩ t = F.trajectory x (t+s) := by
  have h := ODE_solution_unique_univ (v := fun _ : ℝ => F.field)
    (s := fun _ : ℝ => (univ : Set ℂ)) (t₀ := 0)
    (fun _ => F.lipschitz.lipschitzOnWith)
    (fun u => ⟨F.equation ⟨F.trajectory x s,F.scalar x s⟩ u,mem_univ _⟩)
    (fun u => ⟨(F.equation x (u+s)).comp_add_const u s,mem_univ _⟩)
    (by rw [F.initial,zero_add])
  exact congrFun h t
lemma CompactRegularLevelFlow.trajectory_shift_of_eq {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) {x y : {z // f z = a}} {s : ℝ}
    (hxy : F.trajectory x s = y.val) (t : ℝ) :
    F.trajectory y t = F.trajectory x (t+s) := by
  have hy : (⟨F.trajectory x s,F.scalar x s⟩ : {z // f z = a}) = y := Subtype.ext hxy
  simpa only [hy] using F.trajectory_shift x s t
lemma CompactRegularLevelFlow.range_eq_of_mem {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) {x y : {z // f z = a}}
    (hy : y.val ∈ range (F.trajectory x)) :
    range (F.trajectory y) = range (F.trajectory x) := by
  obtain ⟨s,hs⟩ := hy
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t+s,(F.trajectory_shift_of_eq hs t).symm⟩
  · rintro ⟨t,rfl⟩
    refine ⟨t-s,?_⟩
    rw [F.trajectory_shift_of_eq hs,sub_add_cancel]
lemma CompactRegularLevelFlow.periodic_of_return {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (x : {z // f z = a}) {p : ℝ}
    (hp : F.trajectory x p = x.val) : Periodic (F.trajectory x) p := by
  intro t
  exact (F.trajectory_shift_of_eq hp t).symm
lemma CompactRegularLevelFlow.orbits_eq_or_disjoint {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (x y : {z // f z = a}) :
    range (F.trajectory x) = range (F.trajectory y) ∨
      Disjoint (range (F.trajectory x)) (range (F.trajectory y)) := by
  by_cases h : Disjoint (range (F.trajectory x)) (range (F.trajectory y))
  · exact Or.inr h
  · obtain ⟨z,hzx,hzy⟩ := Set.not_disjoint_iff.mp h
    let w : {z // f z = a} := ⟨z,by obtain ⟨t,rfl⟩ := hzx; exact F.scalar x t⟩
    have h1 : range (F.trajectory w) = range (F.trajectory x) := F.range_eq_of_mem hzx
    have h2 : range (F.trajectory w) = range (F.trajectory y) := F.range_eq_of_mem hzy
    exact Or.inl (h1.symm.trans h2)
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Selection.RegularContours
section
namespace OMA
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace S_arxiv_2603_15098
theorem finrank_ker_planar_functional {L : ℂ →L[ℝ] ℝ} (hL : L ≠ 0) :
    Module.finrank ℝ L.ker = 1 := by
  have hlin : (L : ℂ →ₗ[ℝ] ℝ) ≠ 0 := by
    intro h
    apply hL
    ext z
    exact congrArg (fun T : ℂ →ₗ[ℝ] ℝ => T z) h
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero hlin
  rw [Complex.finrank_real_complex] at h
  change Module.finrank ℝ L.ker + 1 = 2 at h
  omega
theorem exists_smooth_planar_level_chart {f : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) {z : ℂ} (hz : fderiv ℝ f z ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ (ℝ × ℝ), z ∈ e.source ∧
      (∀ w, (e w).1 = f w) ∧ ContDiff ℝ ∞ e ∧
      ContDiffOn ℝ ∞ e.symm e.target := by
  let L := fderiv ℝ f z
  have hL : L ≠ 0 := hz
  have hlin : (L : ℂ →ₗ[ℝ] ℝ) ≠ 0 := by
    intro h
    apply hL
    ext w
    exact congrArg (fun T : ℂ →ₗ[ℝ] ℝ => T w) h
  have hsurj : L.range = ⊤ := Module.Dual.range_eq_top_of_ne_zero hlin
  have hd : HasStrictFDerivAt f L z := hf.contDiffAt.hasStrictFDerivAt (by simp)
  let p := hd.implicitFunctionDataOfComplemented f L hsurj
    L.ker_closedComplemented_of_finiteDimensional_range
  let k : L.ker ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_ker_planar_functional hL, Module.finrank_self])
  let c : (ℝ × L.ker) ≃L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ) k
  let g : ℂ → ℝ × ℝ := c ∘ p.prodFun
  have hp : ContDiff ℝ ∞ p.prodFun := by
    apply hf.prodMk
    exact (Classical.choose L.ker_closedComplemented_of_finiteDimensional_range).contDiff.comp
      (contDiff_id.sub contDiff_const)
  have hg : ContDiff ℝ ∞ g := c.contDiff.comp hp
  let d : ℂ ≃L[ℝ] (ℝ × L.ker) :=
    p.leftDeriv.equivProdOfSurjectiveOfIsCompl p.rightDeriv
      p.range_leftDeriv p.range_rightDeriv p.isCompl_ker
  have hgd : HasFDerivAt g ((d.trans c : ℂ ≃L[ℝ] (ℝ × ℝ)) : ℂ →L[ℝ] (ℝ × ℝ)) z :=
    c.hasFDerivAt.comp z p.hasStrictFDerivAt.hasFDerivAt
  let e₀ := hg.contDiffAt.toOpenPartialHomeomorph g hgd (by simp)
  let S := {w | (fderiv ℝ g w).IsInvertible}
  have hS : IsOpen S :=
    ContinuousLinearEquiv.isOpen.preimage (hg.continuous_fderiv (by simp))
  have hzS : z ∈ S := by
    change (fderiv ℝ g z).IsInvertible
    rw [hgd.fderiv]
    exact ContinuousLinearMap.isInvertible_equiv
  let e := e₀.restrOpen S hS
  have he : (e : ℂ → ℝ × ℝ) = g := rfl
  refine ⟨e, ⟨hg.contDiffAt.mem_toOpenPartialHomeomorph_source hgd (by simp), hzS⟩,
    ?_, he ▸ hg, ?_⟩
  · intro w
    rfl
  · intro y hy
    obtain ⟨d', hd'⟩ := (e.map_target hy).2
    apply ContDiffAt.contDiffWithinAt
    apply e.contDiffAt_symm hy (f₀' := d')
    · rw [he, hd']
      exact hg.differentiable (by simp) |>.differentiableAt.hasFDerivAt
    · rw [he]
      exact hg.contDiffAt
private noncomputable def levelChartInverse {f : ℂ → ℝ} {t : ℝ}
    (e : OpenPartialHomeomorph ℂ (ℝ × ℝ))
    (he : ∀ w, (e w).1 = f w) (z : {w // f w = t}) (y : ℝ) : {w // f w = t} := by
  classical
  exact if h : (t, y) ∈ e.target then
    ⟨e.symm (t, y), by
      rw [← he, e.right_inv h]⟩
  else z
private theorem levelChartInverse_coe {f : ℂ → ℝ} {t : ℝ}
    (e : OpenPartialHomeomorph ℂ (ℝ × ℝ))
    (he : ∀ w, (e w).1 = f w) (z : {w // f w = t})
    {y : ℝ} (hy : (t, y) ∈ e.target) :
    (levelChartInverse e he z y : ℂ) = e.symm (t, y) := by
  simp only [levelChartInverse, dif_pos hy]
noncomputable def planarLevelChart {f : ℂ → ℝ} {t : ℝ}
    (e : OpenPartialHomeomorph ℂ (ℝ × ℝ))
    (he : ∀ w, (e w).1 = f w) (z : {w // f w = t}) :
    OpenPartialHomeomorph {w // f w = t} ℝ where
  toFun w := (e w).2
  invFun := levelChartInverse e he z
  source := Subtype.val ⁻¹' e.source
  target := (fun y : ℝ => (t, y)) ⁻¹' e.target
  map_source' := by
    intro w hw
    change (t, (e w).2) ∈ e.target
    have hp : (t, (e w).2) = e w :=
      Prod.ext ((he w).trans w.property).symm rfl
    rw [hp]
    exact e.map_source hw
  map_target' := by
    intro y hy
    change (levelChartInverse e he z y : ℂ) ∈ e.source
    rw [levelChartInverse_coe e he z hy]
    exact e.map_target hy
  left_inv' := by
    intro w hw
    apply Subtype.ext
    have hw' : (t, (e w).2) ∈ e.target := by
      have hp : (t, (e w).2) = e w :=
        Prod.ext ((he w).trans w.property).symm rfl
      rw [hp]
      exact e.map_source hw
    rw [levelChartInverse_coe e he z hw']
    have hp : (t, (e w).2) = e w :=
      Prod.ext ((he w).trans w.property).symm rfl
    rw [hp, e.left_inv hw]
  right_inv' := by
    intro y hy
    rw [levelChartInverse_coe e he z hy, e.right_inv hy]
  open_source := e.open_source.preimage continuous_subtype_val
  open_target := e.open_target.preimage (continuous_const.prodMk continuous_id)
  continuousOn_toFun :=
    (e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hw => hw)).snd
  continuousOn_invFun := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply continuous_induced_rng.mpr
    have hc : ContinuousOn (fun y : ℝ => (levelChartInverse e he z y : ℂ))
        {y | (t, y) ∈ e.target} := by
      apply (e.continuousOn_symm.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => hy)).congr
      intro y hy
      exact levelChartInverse_coe e he z hy
    exact continuousOn_iff_continuous_domRestrict.mp hc
private theorem contDiffOn_planarLevelChart_transition {f : ℂ → ℝ} {t : ℝ}
    (e₁ e₂ : OpenPartialHomeomorph ℂ (ℝ × ℝ))
    (he₁ : ∀ w, (e₁ w).1 = f w) (he₂ : ∀ w, (e₂ w).1 = f w)
    (h₁ : ContDiffOn ℝ ∞ e₁.symm e₁.target) (h₂ : ContDiff ℝ ∞ e₂)
    (z₁ z₂ : {w // f w = t}) :
    ContDiffOn ℝ ∞ ((planarLevelChart e₁ he₁ z₁).symm.trans
      (planarLevelChart e₂ he₂ z₂))
      ((planarLevelChart e₁ he₁ z₁).symm.trans
        (planarLevelChart e₂ he₂ z₂)).source := by
  have hbase : ContDiffOn ℝ ∞ (fun y : ℝ => (e₂ (e₁.symm (t, y))).2)
      (planarLevelChart e₁ he₁ z₁).target := by
    exact (h₂.comp_contDiffOn (h₁.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy => hy))).snd
  apply (hbase.mono inter_subset_left).congr
  intro y hy
  change (e₂ (levelChartInverse e₁ he₁ z₁ y)).2 = (e₂ (e₁.symm (t, y))).2
  rw [levelChartInverse_coe e₁ he₁ z₁ hy.1]
private noncomputable def regularLevelAmbient {f : ℂ → ℝ} {t : ℝ}
    (hf : ContDiff ℝ ∞ f) (ht : IsPlanarRegularValue f t) (z : {w // f w = t}) :
    OpenPartialHomeomorph ℂ (ℝ × ℝ) :=
  Classical.choose (exists_smooth_planar_level_chart hf (ht z z.property))
private theorem regularLevelAmbient_spec {f : ℂ → ℝ} {t : ℝ}
    (hf : ContDiff ℝ ∞ f) (ht : IsPlanarRegularValue f t) (z : {w // f w = t}) :
    z.val ∈ (regularLevelAmbient hf ht z).source ∧
      (∀ w, (regularLevelAmbient hf ht z w).1 = f w) ∧
      ContDiff ℝ ∞ (regularLevelAmbient hf ht z) ∧
      ContDiffOn ℝ ∞ (regularLevelAmbient hf ht z).symm
        (regularLevelAmbient hf ht z).target :=
  Classical.choose_spec (exists_smooth_planar_level_chart hf (ht z z.property))
noncomputable abbrev regularLevelChartedSpace {f : ℂ → ℝ} {t : ℝ}
    (hf : ContDiff ℝ ∞ f) (ht : IsPlanarRegularValue f t) :
    ChartedSpace ℝ {w // f w = t} where
  atlas := Set.range (fun z => planarLevelChart (regularLevelAmbient hf ht z)
    (regularLevelAmbient_spec hf ht z).2.1 z)
  chartAt z := planarLevelChart (regularLevelAmbient hf ht z)
    (regularLevelAmbient_spec hf ht z).2.1 z
  mem_chart_source z := (regularLevelAmbient_spec hf ht z).1
  chart_mem_atlas z := Set.mem_range_self z
theorem regularLevel_isManifold {f : ℂ → ℝ} {t : ℝ}
    (hf : ContDiff ℝ ∞ f) (ht : IsPlanarRegularValue f t) :
    letI := regularLevelChartedSpace hf ht
    IsManifold (𝓘(ℝ)) ∞ {w // f w = t} := by
  let := regularLevelChartedSpace hf ht
  apply isManifold_of_contDiffOn
  rintro e₁ e₂ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩
  simpa using contDiffOn_planarLevelChart_transition
    (regularLevelAmbient hf ht z₁) (regularLevelAmbient hf ht z₂)
    (regularLevelAmbient_spec hf ht z₁).2.1
    (regularLevelAmbient_spec hf ht z₂).2.1
    (regularLevelAmbient_spec hf ht z₁).2.2.2
    (regularLevelAmbient_spec hf ht z₂).2.2.1 z₁ z₂
theorem regularLevel_subtype_contMDiff {f : ℂ → ℝ} {t : ℝ}
    (hf : ContDiff ℝ ∞ f) (ht : IsPlanarRegularValue f t) :
    letI := regularLevelChartedSpace hf ht
    ContMDiff (𝓘(ℝ)) (𝓘(ℝ, ℂ)) ∞ (Subtype.val : {w // f w = t} → ℂ) := by
  let := regularLevelChartedSpace hf ht
  intro z
  rw [contMDiffAt_iff]
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  let e := regularLevelAmbient hf ht z
  have he := (regularLevelAmbient_spec hf ht z).2.1
  let c := planarLevelChart e he z
  have hz : z ∈ c.source := (regularLevelAmbient_spec hf ht z).1
  have hy : (t, c z) ∈ e.target := c.map_source hz
  have hc : ContDiffAt ℝ ∞ (fun y : ℝ => e.symm (t, y)) (c z) :=
    ((regularLevelAmbient_spec hf ht z).2.2.2.contDiffAt (e.open_target.mem_nhds hy)).comp _
      (contDiffAt_const.prodMk contDiffAt_id)
  have heq : (fun y => (c.symm y : ℂ)) =ᶠ[𝓝 (c z)] (fun y => e.symm (t, y)) := by
    filter_upwards [c.open_target.mem_nhds (c.map_source hz)] with y hy
    exact levelChartInverse_coe e he z hy
  have hcinv := hc.congr_of_eventuallyEq heq
  have hchart : chartAt ℝ z = c := rfl
  simpa [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq, hchart,
    Function.comp_def] using
    hcinv.contDiffWithinAt (s := (Set.univ : Set ℝ))
theorem regularLevel_locallyConnectedSpace {f : ℂ → ℝ} {t : ℝ}
    (hf : ContDiff ℝ ∞ f) (ht : IsPlanarRegularValue f t) :
    LocallyConnectedSpace {w // f w = t} := by
  let := regularLevelChartedSpace hf ht
  exact ChartedSpace.locallyConnectedSpace ℝ {w // f w = t}
theorem finite_connectedComponents_regularLevel {f : ℂ → ℝ} {t : ℝ}
    (hf : ContDiff ℝ ∞ f) (ht : IsPlanarRegularValue f t)
    (hc : IsCompact {w | f w = t}) :
    Finite (ConnectedComponents {w // f w = t}) := by
  let : CompactSpace {w // f w = t} := isCompact_iff_compactSpace.mp hc
  let := regularLevel_locallyConnectedSpace hf ht
  infer_instance
theorem finite_connectedComponents_nonzero_regularLevel {f : ℂ → ℝ} {t : ℝ}
    (hf : ContDiff ℝ ∞ f) (hcompact : HasCompactSupport f)
    (ht : IsPlanarRegularValue f t) (ht0 : t ≠ 0) :
    Finite (ConnectedComponents {w // f w = t}) :=
  finite_connectedComponents_regularLevel hf ht
    (isCompact_nonzero_level hf.continuous hcompact ht0)
end S_arxiv_2603_15098
end OMA
end

-- OAI.Analysis.CircleDomains.Selection.LevelFlowCoordinate
section
namespace OMA
open Set Function Filter
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
lemma level_flow_coordinate_deriv_ne_zero {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (x : {z // f z = a}) (t : ℝ)
    (e : OpenPartialHomeomorph ℂ (ℝ × ℝ))
    (ht : F.trajectory x t ∈ e.source) (he : ∀ z, (e z).1 = f z)
    (hs : ContDiff ℝ ∞ e) (hi : ContDiffOn ℝ ∞ e.symm e.target) :
    deriv (fun s => (e (F.trajectory x s)).2) t ≠ 0 := by
  let γ := F.trajectory x
  have hg : ContDiff ℝ ∞ (fun s => (e (γ s)).2) := (hs.comp (F.trajectory_smooth x)).snd
  have hfirst : (fun s => (e (γ s)).1) = (fun _ => a) := by
    funext s
    exact (he (γ s)).trans (F.scalar x s)
  have h1 : HasDerivAt (fun s => (e (γ s)).1) 0 t := by
    rw [hfirst]
    exact hasDerivAt_const t a
  intro hzero
  have h2 : HasDerivAt (fun s => (e (γ s)).2) 0 t := by
    rw [← hzero]
    exact (hg.differentiable (by simp) t).hasDerivAt
  have heγ : HasDerivAt (fun s => e (γ s)) (0 : ℝ × ℝ) t := h1.prodMk h2
  have hei := (hi.contDiffAt (e.open_target.mem_nhds (e.map_source ht))).differentiableAt (by simp)
  have hd := hei.hasFDerivAt.comp_hasDerivAt t heγ
  have hfun : (e.symm ∘ fun s => e (γ s)) =ᶠ[𝓝 t] γ := by
    filter_upwards [((F.trajectory_smooth x).continuous.continuousAt).preimage_mem_nhds
      (e.open_source.mem_nhds ht)] with s hs
    exact e.left_inv hs
  have hz : HasDerivAt γ 0 t := by
    simpa only [map_zero] using hd.congr_of_eventuallyEq hfun.symm
  exact F.regular x t hz.deriv
lemma level_flow_coordinate_open_image {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (x : {z // f z = a}) (t : ℝ)
    (e : OpenPartialHomeomorph ℂ (ℝ × ℝ))
    (ht : F.trajectory x t ∈ e.source) (he : ∀ z, (e z).1 = f z)
    (hs : ContDiff ℝ ∞ e) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    {U : Set ℝ} (hU : U ∈ 𝓝 t) :
    (fun s => (e (F.trajectory x s)).2) '' U ∈ 𝓝 ((e (F.trajectory x t)).2) := by
  have hg : ContDiff ℝ ∞ (fun s => (e (F.trajectory x s)).2) :=
    (hs.comp (F.trajectory_smooth x)).snd
  have hd := (hg.contDiffAt (x := t)).hasStrictDerivAt (by simp)
  rw [← hd.map_nhds_eq (level_flow_coordinate_deriv_ne_zero F x t e ht he hs hi)]
  exact Filter.mem_map_iff_exists_image.mpr ⟨U,hU,subset_refl _⟩
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.RegularLevelOpenOrbit
section
namespace OMA
open Set Function Filter
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
def CompactRegularLevelFlow.levelTrajectory {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (x : {z // f z = a}) (t : ℝ) : {z // f z = a} :=
  ⟨F.trajectory x t,F.scalar x t⟩
lemma CompactRegularLevelFlow.continuous_levelTrajectory {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (x : {z // f z = a}) : Continuous (F.levelTrajectory x) :=
  (F.trajectory_smooth x).continuous.subtype_mk _
lemma CompactRegularLevelFlow.isOpenMap_levelTrajectory {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (hf : ContDiff ℝ ∞ f) (ha : IsPlanarRegularValue f a)
    (x : {z // f z = a}) : IsOpenMap (F.levelTrajectory x) := by
  intro B hB
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨t,htB,rfl⟩
  obtain ⟨e,ht,he,hs,hi⟩ := exists_smooth_planar_level_chart hf (ha _ (F.scalar x t))
  let U : Set ℝ := (F.trajectory x) ⁻¹' e.source ∩ B
  have hU : U ∈ 𝓝 t := inter_mem
    ((F.trajectory_smooth x).continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds ht))
    (hB.mem_nhds htB)
  let J := (fun s => (e (F.trajectory x s)).2) '' U
  have hJ : J ∈ 𝓝 ((e (F.trajectory x t)).2) :=
    level_flow_coordinate_open_image F x t e ht he hs hi hU
  have hcont : Continuous (fun y : {z // f z = a} => (e y.val).2) :=
    (hs.continuous.comp continuous_subtype_val).snd
  have hsource : {y : {z // f z = a} | y.val ∈ e.source} ∈ 𝓝 (F.levelTrajectory x t) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds ht)
  filter_upwards [hsource,hcont.continuousAt.preimage_mem_nhds hJ] with y hyS hyJ
  obtain ⟨s,hsU,hsJ⟩ := hyJ
  have hsS : F.trajectory x s ∈ e.source := hsU.1
  have hp : e (F.trajectory x s) = e y.val := by
    apply Prod.ext
    · rw [he,he,F.scalar,y.property]
    · exact hsJ
  have hy : F.levelTrajectory x s = y := Subtype.ext (e.injOn hsS hyS hp)
  exact ⟨s,hsU.2,hy⟩
lemma CompactRegularLevelFlow.isOpen_range_levelTrajectory {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (hf : ContDiff ℝ ∞ f) (ha : IsPlanarRegularValue f a)
    (x : {z // f z = a}) : IsOpen (range (F.levelTrajectory x)) := by
  simpa only [image_univ] using F.isOpenMap_levelTrajectory hf ha x univ isOpen_univ
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.RegularLevelCompactOrbit
section
namespace OMA
open Set Function
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
lemma CompactRegularLevelFlow.mem_range_levelTrajectory {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (x y : {z // f z = a}) :
    y ∈ range (F.levelTrajectory x) ↔ y.val ∈ range (F.trajectory x) := by
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t,rfl⟩
  · rintro ⟨t,ht⟩
    exact ⟨t,Subtype.ext ht⟩
lemma CompactRegularLevelFlow.level_orbits_eq_or_disjoint {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (x y : {z // f z = a}) :
    range (F.levelTrajectory x) = range (F.levelTrajectory y) ∨
      Disjoint (range (F.levelTrajectory x)) (range (F.levelTrajectory y)) := by
  rcases F.orbits_eq_or_disjoint x y with he | hd
  · left
    ext z
    rw [F.mem_range_levelTrajectory,F.mem_range_levelTrajectory,he]
  · right
    apply Set.disjoint_left.mpr
    intro z hzx hzy
    exact Set.disjoint_left.mp hd ((F.mem_range_levelTrajectory x z).mp hzx)
      ((F.mem_range_levelTrajectory y z).mp hzy)
lemma CompactRegularLevelFlow.isClopen_range_levelTrajectory {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (hf : ContDiff ℝ ∞ f) (ha : IsPlanarRegularValue f a)
    (x : {z // f z = a}) : IsClopen (range (F.levelTrajectory x)) := by
  refine ⟨isOpen_compl_iff.mp ?_,F.isOpen_range_levelTrajectory hf ha x⟩
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have hyself : y ∈ range (F.levelTrajectory y) := ⟨0,Subtype.ext (F.initial y)⟩
  have hdis : Disjoint (range (F.levelTrajectory x)) (range (F.levelTrajectory y)) := by
    rcases F.level_orbits_eq_or_disjoint x y with he | hd
    · exact (hy (he ▸ hyself)).elim
    · exact hd
  exact Filter.mem_of_superset ((F.isOpen_range_levelTrajectory hf ha y).mem_nhds hyself)
    (fun z hz hx => Set.disjoint_left.mp hdis hx hz)
lemma CompactRegularLevelFlow.compact_range_levelTrajectory {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (hf : ContDiff ℝ ∞ f) (ha : IsPlanarRegularValue f a)
    (hc : IsCompact {z | f z = a}) (x : {z // f z = a}) :
    IsCompact (range (F.levelTrajectory x)) := by
  let : CompactSpace {z // f z = a} := isCompact_iff_compactSpace.mp hc
  exact (F.isClopen_range_levelTrajectory hf ha x).isClosed.isCompact
lemma CompactRegularLevelFlow.not_injective_trajectory {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (hf : ContDiff ℝ ∞ f) (ha : IsPlanarRegularValue f a)
    (hc : IsCompact {z | f z = a}) (x : {z // f z = a}) :
    ¬ Injective (F.trajectory x) := by
  intro hi
  have hi' : Injective (F.levelTrajectory x) := fun s t h => hi (congrArg Subtype.val h)
  have he := Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (F.continuous_levelTrajectory x) hi' (F.isOpenMap_levelTrajectory hf ha x)
  have hk : IsCompact (univ : Set ℝ) := he.isEmbedding.isCompact_iff.mpr (by
    simpa only [image_univ] using F.compact_range_levelTrajectory hf ha hc x)
  exact noncompact_univ ℝ hk
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Selection.RegularLevelReturn
section
namespace OMA
open Set Function
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
lemma CompactRegularLevelFlow.return_of_collision {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (x : {z // f z = a}) {s t : ℝ}
    (hst : F.trajectory x s = F.trajectory x t) :
    F.trajectory x (t-s) = x.val := by
  have h := ODE_solution_unique_univ (v := fun _ : ℝ => F.field)
    (s := fun _ : ℝ => (univ : Set ℂ)) (t₀ := 0)
    (fun _ => F.lipschitz.lipschitzOnWith)
    (fun u => ⟨(F.equation x (u+s)).comp_add_const u s,mem_univ _⟩)
    (fun u => ⟨(F.equation x (u+t)).comp_add_const u t,mem_univ _⟩)
    (by simpa only [zero_add] using hst)
  have he := congrFun h (-s)
  simpa only [neg_add_cancel,neg_add_eq_sub,F.initial] using he.symm
lemma CompactRegularLevelFlow.exists_positive_period {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (hf : ContDiff ℝ ∞ f) (ha : IsPlanarRegularValue f a)
    (hc : IsCompact {z | f z = a}) (x : {z // f z = a}) :
    ∃ p > 0, Periodic (F.trajectory x) p := by
  obtain ⟨s,t,hst,hne⟩ := not_injective_iff.mp (F.not_injective_trajectory hf ha hc x)
  have hp := F.periodic_of_return x (F.return_of_collision x hst)
  have hne' : t-s ≠ 0 := sub_ne_zero.mpr hne.symm
  rcases lt_or_gt_of_ne hne' with hneg | hpos
  · exact ⟨-(t-s),neg_pos.mpr hneg,hp.neg⟩
  · exact ⟨t-s,hpos,hp⟩
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Selection.RegularLevelLeastPeriod
section
namespace OMA
open Set Function
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098
def CompactRegularLevelFlow.returnSubgroup {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (x : {z // f z = a}) : AddSubgroup ℝ where
  carrier := {t | F.trajectory x t = x.val}
  zero_mem' := F.initial x
  add_mem' := by
    intro s t hs ht
    exact ((F.periodic_of_return x ht) s).trans hs
  neg_mem' := by
    intro t ht
    change F.trajectory x (-t) = x.val
    simpa only [zero_add] using ((F.periodic_of_return x ht).neg 0).trans (F.initial x)
lemma CompactRegularLevelFlow.returnSubgroup_closed {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (x : {z // f z = a}) :
    IsClosed (F.returnSubgroup x : Set ℝ) :=
  isClosed_eq (F.trajectory_smooth x).continuous continuous_const
lemma CompactRegularLevelFlow.returnSubgroup_not_dense {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (x : {z // f z = a}) :
    ¬ Dense (F.returnSubgroup x : Set ℝ) := by
  intro hd
  have he : (F.returnSubgroup x : Set ℝ) = univ :=
    (F.returnSubgroup_closed x).closure_eq.symm.trans hd.closure_eq
  have hc : F.trajectory x = fun _ => x.val := by
    funext t
    have ht : t ∈ (F.returnSubgroup x : Set ℝ) := he.symm ▸ mem_univ t
    exact ht
  exact F.regular x 0 (by rw [hc]; simp)
lemma CompactRegularLevelFlow.exists_least_positive_period {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (hf : ContDiff ℝ ∞ f) (ha : IsPlanarRegularValue f a)
    (hc : IsCompact {z | f z = a}) (x : {z // f z = a}) :
    ∃ p : ℝ, IsLeast {t | F.trajectory x t = x.val ∧ 0 < t} p := by
  have hb : F.returnSubgroup x ≠ ⊥ := by
    obtain ⟨p,hp,hper⟩ := F.exists_positive_period hf ha hc x
    intro he
    have hm : p ∈ F.returnSubgroup x := by
      change F.trajectory x p = x.val
      simpa only [zero_add] using (hper 0).trans (F.initial x)
    have hz : p = 0 := by simpa only [he, AddSubgroup.mem_bot] using hm
    exact hp.ne' hz
  by_contra hn
  exact F.returnSubgroup_not_dense x
    ((F.returnSubgroup x).dense_of_no_min hb hn)
lemma CompactRegularLevelFlow.injOn_fundamental_interval {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (x : {z // f z = a}) {p : ℝ}
    (hp : IsLeast {t | F.trajectory x t = x.val ∧ 0 < t} p) :
    InjOn (F.trajectory x) (Ico 0 p) := by
  intro s hs t ht hst
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hret := F.return_of_collision x hst
    have hle := hp.2 ⟨hret,sub_pos.mpr hlt⟩
    linarith [hs.1, ht.2]
  · have hret := F.return_of_collision x hst.symm
    have hle := hp.2 ⟨hret,sub_pos.mpr hlt⟩
    linarith [ht.1, hs.2]
lemma CompactRegularLevelFlow.range_levelTrajectory_eq_component {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (hf : ContDiff ℝ ∞ f) (ha : IsPlanarRegularValue f a)
    (x : {z // f z = a}) :
    range (F.levelTrajectory x) = connectedComponent x := by
  have hx : x ∈ range (F.levelTrajectory x) := ⟨0,Subtype.ext (F.initial x)⟩
  exact Subset.antisymm
    ((isPreconnected_range (F.continuous_levelTrajectory x)).subset_connectedComponent hx)
    ((F.isClopen_range_levelTrajectory hf ha x).connectedComponent_subset hx)
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Modulus.NormalizedArgumentBasic
section
namespace OMA
open Set Function Filter
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098.FiniteTransfer
def normalizedArgument (z : ℂ) : UnitAddCircle :=
  AddCircle.equivAddCircle (2 * Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z : Real.Angle)
theorem normalizedArgument_eq (z : ℂ) :
    normalizedArgument z = (Complex.arg z / (2 * Real.pi) : ℝ) := by
  change ((Complex.arg z * ((2 * Real.pi)⁻¹ * 1) : ℝ) : UnitAddCircle) = _
  congr 1
  simp only [mul_one, div_eq_mul_inv]
theorem normalizedArgument_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    normalizedArgument (z * w) = normalizedArgument z + normalizedArgument w := by
  let e : Real.Angle ≃+ UnitAddCircle :=
    AddCircle.equivAddCircle (2 * Real.pi) 1 (by positivity) one_ne_zero
  change e (Complex.arg (z * w) : Real.Angle) = e (Complex.arg z) + e (Complex.arg w)
  rw [Complex.arg_mul_coe_angle hz hw]
  exact e.map_add _ _
theorem normalizedArgument_neg {z : ℂ} (hz : z ≠ 0) :
    normalizedArgument (-z) = normalizedArgument z + (1 / 2 : ℝ) := by
  let e : Real.Angle ≃+ UnitAddCircle :=
    AddCircle.equivAddCircle (2 * Real.pi) 1 (by positivity) one_ne_zero
  change e (Complex.arg (-z) : Real.Angle) = e (Complex.arg z) + _
  rw [Complex.arg_neg_coe_angle hz, e.map_add]
  congr 1
  change ((Real.pi * ((2 * Real.pi)⁻¹ * 1) : ℝ) : UnitAddCircle) = _
  congr 1
  field_simp
end S_arxiv_2603_15098.FiniteTransfer
end
end OMA
end

-- OAI.Analysis.CircleDomains.Sobolev.LocalArgumentBranch
section
namespace OMA
open Set Function Filter
open scoped Topology ContDiff
noncomputable section
namespace S_arxiv_2603_15098.FiniteTransfer
 def localArgumentBranch (a w : ℂ) : ℝ :=
  (Complex.log (w/a)).im / (2*Real.pi) + Complex.arg a / (2*Real.pi)
lemma localArgumentBranch_projects {a w : ℂ} (ha : a ≠ 0) (hw : w ≠ 0) :
    (localArgumentBranch a w : UnitAddCircle) = normalizedArgument w := by
  unfold localArgumentBranch
  rw [Complex.log_im, AddCircle.coe_add, ← normalizedArgument_eq,
    ← normalizedArgument_eq, ← normalizedArgument_mul (div_ne_zero hw ha) ha]
  rw [div_mul_cancel₀ _ ha]
lemma localArgumentBranch_smooth {a : ℂ} (ha : a ≠ 0) :
    ContDiffAt ℝ ∞ (localArgumentBranch a) a := by
  have hsl : a/a ∈ Complex.slitPlane := by simpa only [div_self ha] using Complex.one_mem_slitPlane
  have hv : ContDiffAt ℝ ∞ (fun w : ℂ => w/a) a := contDiffAt_id.div_const a
  have hh : ContDiffAt ℝ ∞ (fun w : ℂ => Complex.log (w/a)) a :=
    ((Complex.contDiffAt_log hsl).restrict_scalars ℝ).comp (f := fun w : ℂ => w/a) a hv
  exact ((Complex.imCLM.contDiff.contDiffAt.comp a hh).div_const _).add contDiffAt_const
end S_arxiv_2603_15098.FiniteTransfer
end
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.PeriodicCircleDescent
section
namespace OMA
open Set Function Filter
open scoped Topology Manifold ContDiff
noncomputable section
namespace S_arxiv_2603_15098
open FiniteTransfer
lemma toCircle_normalizedArgument (z : Circle) :
    AddCircle.toCircle (normalizedArgument (z : ℂ)) = z := by
  rw [normalizedArgument_eq, AddCircle.toCircle_apply_mk]
  have he : 2 * Real.pi / (1 : ℝ) * (Complex.arg (z : ℂ) / (2*Real.pi)) =
      Complex.arg (z : ℂ) := by field_simp
  rw [he, Circle.exp_arg]
lemma normalizedArgument_circleExp (t : ℝ) :
    normalizedArgument (Circle.exp (2*Real.pi*t) : ℂ) = (t : UnitAddCircle) := by
  apply AddCircle.injective_toCircle one_ne_zero
  rw [toCircle_normalizedArgument, AddCircle.toCircle_apply_mk, div_one]
lemma normalizedArgument_injective_circle :
    Injective (fun z : Circle => normalizedArgument (z : ℂ)) := by
  intro z w h
  have he := congrArg AddCircle.toCircle h
  simpa only [toCircle_normalizedArgument] using he
def periodicCircleDescent {γ : ℝ → ℂ} (hγ : Periodic γ 1) (z : Circle) : ℂ :=
  hγ.lift (normalizedArgument (z : ℂ))
lemma periodicCircleDescent_exp {γ : ℝ → ℂ} (hγ : Periodic γ 1) (t : ℝ) :
    periodicCircleDescent hγ (Circle.exp (2*Real.pi*t)) = γ t := by
  rw [periodicCircleDescent, normalizedArgument_circleExp, hγ.lift_coe]
lemma periodicCircleDescent_smooth {γ : ℝ → ℂ} (hγ : Periodic γ 1)
    (hs : ContDiff ℝ ∞ γ) : ContMDiff (𝓡 1) (𝓘(ℝ,ℂ)) ∞ (periodicCircleDescent hγ) := by
  let : Fact (Module.finrank ℝ ℂ = 1+1) := ⟨by norm_num⟩
  have hcoe : ContMDiff (𝓡 1) (𝓘(ℝ,ℂ)) ∞ (fun z : Circle => (z : ℂ)) :=
    contMDiff_coe_sphere
  intro z
  let u : ℂ → ℂ := γ ∘ localArgumentBranch (z : ℂ)
  have hu : ContDiffAt ℝ ∞ u (z : ℂ) :=
    hs.contDiffAt.comp _ (localArgumentBranch_smooth z.coe_ne_zero)
  have he : periodicCircleDescent hγ =ᶠ[𝓝 z] (fun w : Circle => u (w : ℂ)) := by
    filter_upwards [] with w
    dsimp [periodicCircleDescent, u, Function.comp_def]
    rw [← localArgumentBranch_projects z.coe_ne_zero w.coe_ne_zero, hγ.lift_coe]
  exact (hu.contMDiffAt.comp z hcoe.contMDiffAt).congr_of_eventuallyEq he
lemma periodicCircleDescent_injective {γ : ℝ → ℂ} (hγ : Periodic γ 1)
    (hi : InjOn γ (Ico 0 1)) : Injective (periodicCircleDescent hγ) := by
  intro z w he
  let r := AddCircle.equivIco 1 0 (normalizedArgument (z : ℂ))
  let s := AddCircle.equivIco 1 0 (normalizedArgument (w : ℂ))
  have hr : (r.val : UnitAddCircle) = normalizedArgument (z : ℂ) := AddCircle.coe_equivIco
  have hs : (s.val : UnitAddCircle) = normalizedArgument (w : ℂ) := AddCircle.coe_equivIco
  have he' : γ r.val = γ s.val := by
    simpa only [periodicCircleDescent, ← hr, ← hs, hγ.lift_coe] using he
  have hrs := hi (by simpa only [zero_add] using r.property)
    (by simpa only [zero_add] using s.property) he'
  exact normalizedArgument_injective_circle
    (hr.symm.trans ((congrArg (fun t : ℝ => (t : UnitAddCircle)) hrs).trans hs))
lemma periodicCircleDescent_range {γ : ℝ → ℂ} (hγ : Periodic γ 1) :
    range (periodicCircleDescent hγ) = range γ := by
  apply Subset.antisymm
  · rintro y ⟨z,rfl⟩
    let r := AddCircle.equivIco 1 0 (normalizedArgument (z : ℂ))
    refine ⟨r.val,?_⟩
    have hr : (r.val : UnitAddCircle) = normalizedArgument (z : ℂ) := AddCircle.coe_equivIco
    rw [periodicCircleDescent, ← hr, hγ.lift_coe]
  · rintro y ⟨t,rfl⟩
    exact ⟨Circle.exp (2*Real.pi*t),periodicCircleDescent_exp hγ t⟩
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Selection.RegularLevelPeriodicParametrization
section
namespace OMA
open Set Function
open scoped Topology Manifold ContDiff
noncomputable section
namespace S_arxiv_2603_15098
lemma CompactRegularLevelFlow.exists_regular_period_one {f : ℂ → ℝ} {a : ℝ}
    (F : CompactRegularLevelFlow f a) (hf : ContDiff ℝ ∞ f) (ha : IsPlanarRegularValue f a)
    (hc : IsCompact {z | f z = a}) (x : {z // f z = a}) :
    ∃ σ : ℝ → ℂ, ContDiff ℝ ∞ σ ∧ Periodic σ 1 ∧ InjOn σ (Ico 0 1) ∧
      (∀ t, deriv σ t ≠ 0) ∧ range σ = Subtype.val '' connectedComponent x := by
  obtain ⟨p,hp⟩ := F.exists_least_positive_period hf ha hc x
  have hp0 : 0 < p := hp.1.2
  have hper := F.periodic_of_return x hp.1.1
  let σ : ℝ → ℂ := fun t => F.trajectory x (p*t)
  have hσ : ContDiff ℝ ∞ σ := (F.trajectory_smooth x).comp (contDiff_const.mul contDiff_id)
  refine ⟨σ,hσ,?_,?_,?_,?_⟩
  · intro t
    dsimp [σ]
    convert hper (p*t) using 1
    congr 1
    ring
  · intro s hs t ht hst
    have he := F.injOn_fundamental_interval x hp
      (show p*s ∈ Ico 0 p from ⟨mul_nonneg hp0.le hs.1, mul_lt_of_lt_one_right hp0 hs.2⟩)
      (show p*t ∈ Ico 0 p from ⟨mul_nonneg hp0.le ht.1, mul_lt_of_lt_one_right hp0 ht.2⟩) hst
    exact (mul_left_cancel₀ hp0.ne' he)
  · intro t
    have hm : HasDerivAt (fun u : ℝ => p*u) p t := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul p
    have hd : HasDerivAt σ (p • F.field (F.trajectory x (p*t))) t :=
      (F.equation x (p*t)).scomp t hm
    rw [hd.deriv]
    apply smul_ne_zero hp0.ne'
    simpa only [(F.equation x (p*t)).deriv] using F.regular x (p*t)
  · have hr : range σ = range (F.trajectory x) := by
      ext y
      constructor
      · rintro ⟨t,rfl⟩
        exact ⟨p*t,rfl⟩
      · rintro ⟨t,rfl⟩
        refine ⟨t/p,?_⟩
        dsimp [σ]
        rw [mul_div_cancel₀ _ hp0.ne']
    rw [hr, ← F.range_levelTrajectory_eq_component hf ha x]
    exact (range_comp Subtype.val (F.levelTrajectory x))
lemma exists_smooth_circle_of_compact_regular_level {f : ℂ → ℝ} {a : ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : IsPlanarRegularValue f a)
    (hc : IsCompact {z | f z = a}) (x : {z // f z = a}) :
    ∃ g : Circle → ℂ, ContMDiff (𝓡 1) (𝓘(ℝ,ℂ)) ∞ g ∧ Topology.IsEmbedding g ∧
      range g = Subtype.val '' connectedComponent x := by
  obtain ⟨F⟩ := exists_compact_regular_level_flow hf ha hc
  obtain ⟨σ,hs,hp,hi,_,hr⟩ := F.exists_regular_period_one hf ha hc x
  refine ⟨periodicCircleDescent hp,periodicCircleDescent_smooth hp hs,?_,?_⟩
  · exact ((periodicCircleDescent_smooth hp hs).continuous.isClosedEmbedding
      (periodicCircleDescent_injective hp hi)).isEmbedding
  · exact (periodicCircleDescent_range hp).trans hr
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.CompactRegularLevelContours
section
namespace OMA
open Set Function TopologicalSpace
open scoped Topology Manifold ContDiff
noncomputable section
namespace S_arxiv_2603_15098
lemma compact_regular_level_circle_contours {f : ℂ → ℝ} {t : ℝ}
    (hf : ContDiff ℝ ∞ f) (ht : IsPlanarRegularValue f t)
    (hc : IsCompact {z | f z = t}) :
    Finite (ConnectedComponents {z // f z = t}) ∧
      ∃ γ : ConnectedComponents {z // f z = t} → Circle → ℂ,
        (∀ c, ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ c) ∧ Topology.IsEmbedding (γ c)) ∧
        Pairwise (fun c d => Disjoint (range (γ c)) (range (γ d))) ∧
        (⋃ c, range (γ c)) = {z | f z = t} := by
  classical
  let M := {z : ℂ // f z = t}
  let x (c : ConnectedComponents M) : M :=
    Classical.choose (ConnectedComponents.surjective_coe c)
  have hx (c : ConnectedComponents M) : ConnectedComponents.mk (x c) = c :=
    Classical.choose_spec (ConnectedComponents.surjective_coe c)
  have hex (c : ConnectedComponents M) := exists_smooth_circle_of_compact_regular_level hf ht hc (x c)
  choose γ hγ using hex
  have hm (c : ConnectedComponents M) {z : ℂ} (hz : z ∈ range (γ c)) :
      ∃ w : M, w.val = z ∧ ConnectedComponents.mk w = c := by
    rw [hγ c |>.2.2] at hz
    obtain ⟨w,hw,rfl⟩ := hz
    exact ⟨w,rfl,(ConnectedComponents.coe_eq_coe'.mpr hw).trans (hx c)⟩
  refine ⟨finite_connectedComponents_regularLevel hf ht hc,γ,fun c => ⟨(hγ c).1, (hγ c).2.1⟩,?_,?_⟩
  · intro c d hcd
    apply Set.disjoint_left.mpr
    intro z hzc hzd
    obtain ⟨u,hu,huc⟩ := hm c hzc
    obtain ⟨v,hv,hvd⟩ := hm d hzd
    have huv : u = v := Subtype.ext (hu.trans hv.symm)
    exact hcd (huc.symm.trans (huv ▸ hvd))
  · ext z
    constructor
    · intro hz
      obtain ⟨c,hzc⟩ := mem_iUnion.mp hz
      obtain ⟨w,rfl,_⟩ := hm c hzc
      exact w.property
    · intro hz
      let w : M := ⟨z,hz⟩
      let c := ConnectedComponents.mk w
      apply mem_iUnion.mpr
      refine ⟨c,?_⟩
      rw [(hγ c).2.2]
      refine ⟨w,?_,rfl⟩
      apply ConnectedComponents.coe_eq_coe'.mp
      exact (hx c).symm
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.JordanContours
section
namespace OMA
open Set Filter Function TopologicalSpace
open scoped Topology Manifold ContDiff
namespace S_arxiv_2603_15098
def CompactOneManifoldClassification : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace ℝ M],
    IsManifold (𝓘(ℝ)) ∞ M → CompactSpace M → ConnectedSpace M →
    Nonempty (Circle ≃ₘ⟮𝓡 1, 𝓘(ℝ)⟯ M)
def PlanarSchoenflies : Prop :=
  ∀ γ : Circle → ℂ, Continuous γ → Injective γ →
    ∃ H : ℂ ≃ₜ ℂ, ∀ z : Circle, H (z : ℂ) = γ z
private def componentOpen (M : Type) [TopologicalSpace M] [LocallyConnectedSpace M]
    (c : ConnectedComponents M) : Opens M :=
  ⟨ConnectedComponents.mk ⁻¹' {c}, by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    simpa only [connectedComponents_preimage_singleton] using
      (isOpen_connectedComponent (x := x))⟩
private theorem componentOpen_connectedSpace (M : Type) [TopologicalSpace M]
    [LocallyConnectedSpace M] (c : ConnectedComponents M) :
    ConnectedSpace (componentOpen M c) := by
  apply isConnected_iff_connectedSpace.mp
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  change IsConnected (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
  simpa only [connectedComponents_preimage_singleton] using
    (isConnected_connectedComponent (x := x))
private theorem componentOpen_compactSpace (M : Type) [TopologicalSpace M]
    [LocallyConnectedSpace M] [CompactSpace M] (c : ConnectedComponents M) :
    CompactSpace (componentOpen M c) := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  change IsClosed (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
  simpa only [connectedComponents_preimage_singleton] using
    (isClosed_connectedComponent (x := x))
theorem finite_smooth_circle_contours_of_regularLevel
    (legacyClassification : CompactOneManifoldClassification) {f : ℂ → ℝ} {t : ℝ}
    (hf : ContDiff ℝ ∞ f) (ht : IsPlanarRegularValue f t)
    (hc : IsCompact {z | f z = t}) :
    Finite (ConnectedComponents {z // f z = t}) ∧
      ∃ γ : ConnectedComponents {z // f z = t} → Circle → ℂ,
        (∀ c, ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ c) ∧ Topology.IsEmbedding (γ c)) ∧
        Pairwise (fun c d => Disjoint (range (γ c)) (range (γ d))) ∧
        (⋃ c, range (γ c)) = {z | f z = t} := by
  classical
  let M := {z // f z = t}
  let : ChartedSpace ℝ M := regularLevelChartedSpace hf ht
  let : IsManifold (𝓘(ℝ)) ∞ M := regularLevel_isManifold hf ht
  let : LocallyConnectedSpace M := regularLevel_locallyConnectedSpace hf ht
  let : CompactSpace M := isCompact_iff_compactSpace.mp hc
  let V := componentOpen M
  have hd (c : ConnectedComponents M) : Nonempty (Circle ≃ₘ⟮𝓡 1, 𝓘(ℝ)⟯ V c) := by
    exact legacyClassification (V c) inferInstance (componentOpen_compactSpace M c)
      (componentOpen_connectedSpace M c)
  let d (c : ConnectedComponents M) := Classical.choice (hd c)
  let γ (c : ConnectedComponents M) (z : Circle) : ℂ := ((d c z).val : ℂ)
  refine ⟨finite_connectedComponents_regularLevel hf ht hc, γ, ?_, ?_, ?_⟩
  · intro c
    constructor
    · exact (regularLevel_subtype_contMDiff hf ht).comp
        (contMDiff_subtype_val.comp (d c).contMDiff)
    · exact Topology.IsEmbedding.subtypeVal.comp
        (Topology.IsEmbedding.subtypeVal.comp (d c).toHomeomorph.isEmbedding)
  · intro c₁ c₂ hne
    apply Set.disjoint_left.mpr
    rintro z ⟨x, hx⟩ ⟨y, hy⟩
    have hxy : (d c₁ x).val = (d c₂ y).val := Subtype.ext (hx.trans hy.symm)
    have heq := congrArg ConnectedComponents.mk hxy
    have hx' : ConnectedComponents.mk (d c₁ x).val = c₁ := (d c₁ x).property
    have hy' : ConnectedComponents.mk (d c₂ y).val = c₂ := (d c₂ y).property
    exact hne (hx'.symm.trans (heq.trans hy'))
  · ext z
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, x, rfl⟩
      exact (d c x).val.property
    · intro hz
      let w : M := ⟨z, hz⟩
      let c := ConnectedComponents.mk w
      have hw : w ∈ V c := rfl
      obtain ⟨x, hx⟩ := (d c).surjective ⟨w, hw⟩
      apply Set.mem_iUnion.mpr
      refine ⟨c, x, ?_⟩
      exact congrArg (fun q : V c => (q.val : ℂ)) hx
theorem exists_filled_disk_of_circle (hschoenflies : PlanarSchoenflies)
    (γ : Circle → ℂ) (hγ : Continuous γ) (hinj : Injective γ) :
    ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ IsCompact (closure U) ∧
      frontier U = range γ ∧
      Nonempty ((Metric.closedBall (0 : ℂ) 1) ≃ₜ closure U) := by
  obtain ⟨H, hH⟩ := hschoenflies γ hγ hinj
  let U := H '' Metric.ball (0 : ℂ) 1
  have hcl : closure U = H '' Metric.closedBall (0 : ℂ) 1 := by
    dsimp only [U]
    rw [← H.image_closure, closure_ball _ one_ne_zero]
  have hsphere : H '' Metric.sphere (0 : ℂ) 1 = range γ := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, (hH ⟨z, hz⟩).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, z.property, hH z⟩
  refine ⟨U, H.isOpenMap _ Metric.isOpen_ball,
    (Metric.isConnected_ball zero_lt_one).image H H.continuous.continuousOn, ?_, ?_, ?_⟩
  · rw [hcl]
    exact (isCompact_closedBall (0 : ℂ) 1).image H.continuous
  · dsimp only [U]
    rw [← H.image_frontier, frontier_ball _ one_ne_zero, hsphere]
  · exact ⟨(H.image _).trans (Homeomorph.setCongr hcl.symm)⟩
theorem exists_finite_contours_isolating_obstacle
    (hsard : SmoothPlanarSard) {A F V : Set ℂ} (hA : IsCompact A) (hAF : A ⊆ F)
    (hFA : IsClosed (F \ A)) (hV : IsOpen V) (hAV : A ⊆ V) :
    ∃ (f : ℂ → ℝ) (t : ℝ)
      (γ : ConnectedComponents {z // f z = t} → Circle → ℂ),
      Finite (ConnectedComponents {z // f z = t}) ∧
      ContDiff ℝ ∞ f ∧ t ∈ Ioo 0 1 ∧
      IsOpen {z | t < f z} ∧ A ⊆ {z | t < f z} ∧
      IsCompact (closure {z | t < f z}) ∧ closure {z | t < f z} ⊆ V ∧
      closure {z | t < f z} ∩ F = A ∧
      (∀ c, ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ c) ∧
        Topology.IsEmbedding (γ c) ∧ Disjoint (range (γ c)) F) ∧
      Pairwise (fun c d => Disjoint (range (γ c)) (range (γ d))) ∧
      (⋃ c, range (γ c)) = {z | f z = t} := by
  obtain ⟨f, t, hf, ht, hopen, hAU, hc, hclV, hclF, hlevel, hregular, hdisj, _⟩ :=
    exists_regular_superlevel_isolating_obstacle hsard hA hAF hFA hV hAV
  obtain ⟨hfinite, γ, hγ, hpair, hcover⟩ :=
    compact_regular_level_circle_contours hf hregular hlevel
  refine ⟨f, t, γ, hfinite, hf, ht, hopen, hAU, hc, hclV, hclF, ?_, hpair, hcover⟩
  intro c
  refine ⟨(hγ c).1, (hγ c).2, hdisj.mono_left ?_⟩
  rw [← hcover]
  exact Set.subset_iUnion_of_subset c subset_rfl
end S_arxiv_2603_15098
end OMA
end

-- OAI.Analysis.CircleDomains.Selection.OuterContours
section
namespace OMA
open Set Filter Function
open scoped Topology
namespace S_arxiv_2603_15098
def jordanInterior (H : ℂ ≃ₜ ℂ) : Set ℂ := H '' Metric.ball (0 : ℂ) 1
theorem jordanInterior_isOpen (H : ℂ ≃ₜ ℂ) : IsOpen (jordanInterior H) :=
  H.isOpenMap _ Metric.isOpen_ball
theorem closure_jordanInterior (H : ℂ ≃ₜ ℂ) :
    closure (jordanInterior H) = H '' Metric.closedBall (0 : ℂ) 1 := by
  rw [jordanInterior, ← H.image_closure, closure_ball _ one_ne_zero]
theorem isCompact_closure_jordanInterior (H : ℂ ≃ₜ ℂ) :
    IsCompact (closure (jordanInterior H)) := by
  rw [closure_jordanInterior]
  exact (isCompact_closedBall (0 : ℂ) 1).image H.continuous
theorem interior_closure_jordanInterior (H : ℂ ≃ₜ ℂ) :
    interior (closure (jordanInterior H)) = jordanInterior H := by
  rw [closure_jordanInterior, ← H.image_interior, interior_closedBall _ one_ne_zero]
  rfl
theorem frontier_jordanInterior (H : ℂ ≃ₜ ℂ) :
    frontier (jordanInterior H) = H '' Metric.sphere (0 : ℂ) 1 := by
  rw [jordanInterior, ← H.image_frontier, frontier_ball _ one_ne_zero]
theorem isConnected_jordanInterior (H : ℂ ≃ₜ ℂ) : IsConnected (jordanInterior H) :=
  (Metric.isConnected_ball zero_lt_one).image H H.continuous.continuousOn
private theorem planar_unit_sphere_connected : IsConnected (Metric.sphere (0 : ℂ) 1) :=
  isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one
theorem isConnected_frontier_jordanInterior (H : ℂ ≃ₜ ℂ) :
    IsConnected (frontier (jordanInterior H)) := by
  rw [frontier_jordanInterior]
  exact planar_unit_sphere_connected.image H H.continuous.continuousOn
private theorem planar_unit_exterior_connected :
    IsConnected (Metric.closedBall (0 : ℂ) 1)ᶜ := by
  let g : ℂ × ℝ → ℂ := fun p => p.2 • p.1
  have hg : Continuous g := continuous_snd.smul continuous_fst
  have heq : g '' (Metric.sphere (0 : ℂ) 1 ×ˢ Ioi (1 : ℝ)) =
      (Metric.closedBall (0 : ℂ) 1)ᶜ := by
    ext z
    constructor
    · rintro ⟨⟨w, r⟩, ⟨hw, hr⟩, rfl⟩
      have hw' : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
      have hr0 : 0 < r := zero_lt_one.trans hr
      simpa [g, norm_smul, Real.norm_eq_abs, abs_of_pos hr0, hw'] using hr
    · intro hz
      have hz' : 1 < ‖z‖ := by simpa using hz
      have hn : ‖z‖ ≠ 0 := (zero_lt_one.trans hz').ne'
      refine ⟨(‖z‖⁻¹ • z, ‖z‖), ⟨?_, hz'⟩, ?_⟩
      · apply mem_sphere_zero_iff_norm.mpr
        simp [hn]
      · simp [g, hn]
  rw [← heq]
  exact (planar_unit_sphere_connected.prod isConnected_Ioi).image g hg.continuousOn
theorem isConnected_exterior_jordanInterior (H : ℂ ≃ₜ ℂ) :
    IsConnected (closure (jordanInterior H))ᶜ := by
  rw [closure_jordanInterior, ← H.image_compl]
  exact planar_unit_exterior_connected.image H H.continuous.continuousOn
private theorem subset_inside_or_exterior {S U : Set ℂ} (hU : IsOpen U)
    (hS : IsPreconnected S) (hdisj : Disjoint S (frontier U)) :
    S ⊆ U ∨ S ⊆ (closure U)ᶜ := by
  apply hS.subset_or_subset hU isClosed_closure.isOpen_compl
  · exact Set.disjoint_left.mpr (fun z hz hz' => hz' (subset_closure hz))
  · intro z hz
    by_cases hzU : z ∈ U
    · exact Or.inl hzU
    · right
      intro hzcl
      apply Set.disjoint_left.mp hdisj hz
      rw [frontier, hU.interior_eq]
      exact ⟨hzcl, hzU⟩
private theorem exterior_not_bounded {U : Set ℂ} (hU : Bornology.IsBounded U) :
    ¬ Bornology.IsBounded Uᶜ := by
  intro hUc
  apply NormedSpace.unbounded_univ ℝ ℂ
  simpa only [union_compl_self] using hU.union hUc
private theorem closed_fill_subset_of_frontier_subset {U V : Set ℂ}
    (hU : IsOpen U) (_hV : IsOpen V)
    (hVregular : interior (closure V) = V)
    (hUcompact : IsCompact (closure U)) (hVcompact : IsCompact (closure V))
    (hVexterior : IsPreconnected (closure V)ᶜ)
    (hfront : frontier U ⊆ V) : closure U ⊆ V := by
  have hdisj : Disjoint (closure V)ᶜ (frontier U) :=
    Set.disjoint_left.mpr (fun z hz hz' => hz (subset_closure (hfront hz')))
  have hext : (closure V)ᶜ ⊆ (closure U)ᶜ := by
    rcases subset_inside_or_exterior hU hVexterior hdisj with h | h
    · exact False.elim (exterior_not_bounded hVcompact.isBounded
        ((hUcompact.isBounded.subset subset_closure).subset h))
    · exact h
  have hcl : closure U ⊆ closure V := compl_subset_compl.mp hext
  have hUV : U ⊆ V := by
    calc
      U = interior U := hU.interior_eq.symm
      _ ⊆ interior (closure V) := interior_mono (subset_closure.trans hcl)
      _ = V := hVregular
  rw [closure_eq_self_union_frontier]
  exact union_subset hUV hfront
theorem closed_jordanInterior_subset_of_frontier_subset (H K : ℂ ≃ₜ ℂ)
    (hfront : frontier (jordanInterior H) ⊆ jordanInterior K) :
    closure (jordanInterior H) ⊆ jordanInterior K :=
  closed_fill_subset_of_frontier_subset (jordanInterior_isOpen H) (jordanInterior_isOpen K)
    (interior_closure_jordanInterior K) (isCompact_closure_jordanInterior H)
    (isCompact_closure_jordanInterior K)
    (isConnected_exterior_jordanInterior K).isPreconnected hfront
private theorem disjoint_or_nested_closed_fills {U V : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V)
    (hVregular : interior (closure V) = V)
    (hUcompact : IsCompact (closure U)) (hVcompact : IsCompact (closure V))
    (hUfront : IsPreconnected (frontier U)) (hVconn : IsPreconnected V)
    (hVext : IsPreconnected (closure V)ᶜ)
    (hdisj : Disjoint (frontier U) (frontier V)) :
    Disjoint (closure U) (closure V) ∨ closure U ⊆ V ∨ closure V ⊆ U := by
  rcases subset_inside_or_exterior hV hUfront hdisj with hfront | hfront
  · exact Or.inr (Or.inl (closed_fill_subset_of_frontier_subset hU hV hVregular
      hUcompact hVcompact hVext hfront))
  · have hd : Disjoint V (frontier U) := Set.disjoint_left.mpr (fun z hz hz' =>
      hfront hz' (subset_closure hz))
    rcases subset_inside_or_exterior hU hVconn hd with hVU | hVout
    · right; right
      intro z hz
      have hzclU := closure_mono hVU hz
      by_contra hzU
      have hzfront : z ∈ frontier U := by
        rw [frontier, hU.interior_eq]
        exact ⟨hzclU, hzU⟩
      exact hfront hzfront hz
    · left
      have hVclout : closure V ⊆ Uᶜ := by
        apply closure_minimal _ hU.isClosed_compl
        intro z hz hzU
        exact hVout hz (subset_closure hzU)
      apply Set.disjoint_left.mpr
      intro z hzU hzV
      have hnotU := hVclout hzV
      have hzfront : z ∈ frontier U := by
        rw [frontier, hU.interior_eq]
        exact ⟨hzU, hnotU⟩
      exact hfront hzfront hzV
theorem disjoint_or_nested_jordanInteriors (H K : ℂ ≃ₜ ℂ)
    (hdisj : Disjoint (frontier (jordanInterior H)) (frontier (jordanInterior K))) :
    Disjoint (closure (jordanInterior H)) (closure (jordanInterior K)) ∨
      closure (jordanInterior H) ⊆ jordanInterior K ∨
      closure (jordanInterior K) ⊆ jordanInterior H :=
  disjoint_or_nested_closed_fills (jordanInterior_isOpen H) (jordanInterior_isOpen K)
    (interior_closure_jordanInterior K) (isCompact_closure_jordanInterior H)
    (isCompact_closure_jordanInterior K) (isConnected_frontier_jordanInterior H).isPreconnected
    (isConnected_jordanInterior K).isPreconnected
    (isConnected_exterior_jordanInterior K).isPreconnected hdisj
theorem exists_outer_jordanInteriors {ι : Type*} [Finite ι]
    (H : ι → ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (fun i j => Disjoint (frontier (jordanInterior (H i)))
      (frontier (jordanInterior (H j))))) :
    ∃ s : Set ι, s.Finite ∧
      s.Pairwise (fun i j => Disjoint (closure (jordanInterior (H i)))
        (closure (jordanInterior (H j)))) ∧
      (∀ i, ∃ j ∈ s, closure (jordanInterior (H i)) ⊆ closure (jordanInterior (H j))) ∧
      (⋃ i ∈ s, closure (jordanInterior (H i))) = ⋃ i, closure (jordanInterior (H i)) := by
  classical
  let C : ι → Set ℂ := fun i => closure (jordanInterior (H i))
  let s : Set ι := {i | ∀ j, C i ⊆ C j → C j ⊆ C i}
  have hdom (i : ι) : ∃ j ∈ s, C i ⊆ C j := by
    obtain ⟨D, hiD, hD⟩ := (Set.finite_range C).exists_le_maximal (Set.mem_range_self i)
    obtain ⟨j, rfl⟩ := hD.1
    exact ⟨j, fun k hk => hD.2 (Set.mem_range_self k) hk, hiD⟩
  refine ⟨s, s.toFinite, ?_, hdom, ?_⟩
  · intro i hi j hj hij
    rcases disjoint_or_nested_jordanInteriors (H i) (H j) (hdisj hij) with h | h | h
    · exact h
    · have hji : C j ⊆ C i := hi j (h.trans subset_closure)
      have hbad : C j ⊆ jordanInterior (H j) := hji.trans h
      obtain ⟨z, hz⟩ := (isConnected_frontier_jordanInterior (H j)).nonempty
      have hz' := hbad (frontier_subset_closure hz)
      have hn : z ∉ jordanInterior (H j) := by
        simpa [frontier, (jordanInterior_isOpen (H j)).interior_eq] using hz.2
      exact (hn hz').elim
    · have hij' : C i ⊆ C j := hj i (h.trans subset_closure)
      have hbad : C i ⊆ jordanInterior (H i) := hij'.trans h
      obtain ⟨z, hz⟩ := (isConnected_frontier_jordanInterior (H i)).nonempty
      have hz' := hbad (frontier_subset_closure hz)
      have hn : z ∉ jordanInterior (H i) := by
        simpa [frontier, (jordanInterior_isOpen (H i)).interior_eq] using hz.2
      exact (hn hz').elim
  · apply Set.Subset.antisymm
    · exact Set.iUnion₂_subset fun i _ => Set.subset_iUnion_of_subset i subset_rfl
    · intro z hz
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
      obtain ⟨j, hj, hij⟩ := hdom i
      exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, hij hi⟩⟩
theorem exists_outer_jordanInteriors_in_container {ι : Type*} [Finite ι]
    (H : ι → ℂ ≃ₜ ℂ) (K : ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (fun i j => Disjoint (frontier (jordanInterior (H i)))
      (frontier (jordanInterior (H j)))))
    (hinside : ∀ i, frontier (jordanInterior (H i)) ⊆ jordanInterior K) :
    ∃ s : Set ι, s.Finite ∧
      s.Pairwise (fun i j => Disjoint (closure (jordanInterior (H i)))
        (closure (jordanInterior (H j)))) ∧
      (∀ i, ∃ j ∈ s, closure (jordanInterior (H i)) ⊆ closure (jordanInterior (H j))) ∧
      ∀ i ∈ s, closure (jordanInterior (H i)) ⊆ jordanInterior K := by
  obtain ⟨s, hs, hpair, hdom, _⟩ := exists_outer_jordanInteriors H hdisj
  exact ⟨s, hs, hpair, hdom, fun i _ =>
    closed_jordanInterior_subset_of_frontier_subset (H i) K (hinside i)⟩
theorem frontier_jordanInterior_eq_circle_range (H : ℂ ≃ₜ ℂ) (γ : Circle → ℂ)
    (hH : ∀ z : Circle, H (z : ℂ) = γ z) :
    frontier (jordanInterior H) = range γ := by
  rw [frontier_jordanInterior]
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, (hH ⟨z, hz⟩).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, z.property, hH z⟩
theorem exists_outer_circle_fills_in_container {ι : Type*} [Finite ι]
    (hschoenflies : PlanarSchoenflies) (γ : ι → Circle → ℂ)
    (hγ : ∀ i, Continuous (γ i)) (hinj : ∀ i, Injective (γ i))
    (hdisj : Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))))
    (K : ℂ ≃ₜ ℂ) (hinside : ∀ i, range (γ i) ⊆ jordanInterior K) :
    ∃ (H : ι → ℂ ≃ₜ ℂ) (s : Set ι), s.Finite ∧
      (∀ i, frontier (jordanInterior (H i)) = range (γ i)) ∧
      s.Pairwise (fun i j => Disjoint (closure (jordanInterior (H i)))
        (closure (jordanInterior (H j)))) ∧
      (∀ i, ∃ j ∈ s, closure (jordanInterior (H i)) ⊆ closure (jordanInterior (H j))) ∧
      ∀ i ∈ s, closure (jordanInterior (H i)) ⊆ jordanInterior K := by
  classical
  choose H hH using fun i => hschoenflies (γ i) (hγ i) (hinj i)
  have hfront i := frontier_jordanInterior_eq_circle_range (H i) (γ i) (hH i)
  have hpair : Pairwise (fun i j => Disjoint (frontier (jordanInterior (H i)))
      (frontier (jordanInterior (H j)))) := by
    intro i j hij
    simpa only [hfront] using hdisj hij
  have hc i : frontier (jordanInterior (H i)) ⊆ jordanInterior K := by
    rw [hfront]
    exact hinside i
  obtain ⟨s, hs, hp, hd, hc⟩ := exists_outer_jordanInteriors_in_container H K hpair hc
  exact ⟨H, s, hs, hfront, hp, hd, hc⟩
end S_arxiv_2603_15098
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.JordanExteriors
section
namespace OMA
open Set Filter Function Metric
open scoped Topology
namespace S_arxiv_2603_15098
theorem isPreconnected_compl_finite_open_disks
    {X I : Type*} [TopologicalSpace X] [PreconnectedSpace X] [Finite I]
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hfront : ∀ i, IsPreconnected (frontier (U i)))
    (hdisj : Pairwise (Disjoint on fun i => closure (U i))) :
    IsPreconnected (⋃ i, U i)ᶜ := by
  classical
  let C : Set X := (⋃ i, U i)ᶜ
  have hC : IsClosed C := (isOpen_iUnion hU).isClosed_compl
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed hC).mpr
  intro A B hA hB hcover hAB
  let A₀ := A ∩ C
  let B₀ := B ∩ C
  have hfrontC (i : I) : frontier (U i) ⊆ C := by
    intro x hx hxU
    obtain ⟨j, hj⟩ := mem_iUnion.mp hxU
    by_cases hij : i = j
    · subst j
      rw [(hU i).frontier_eq] at hx
      exact hx.2 hj
    · exact Set.disjoint_left.mp (hdisj hij) (frontier_subset_closure hx)
        (subset_closure hj)
  have hchoice (i : I) : frontier (U i) ⊆ A₀ ∨ frontier (U i) ⊆ B₀ := by
    apply (isPreconnected_iff_subset_of_disjoint_closed.mp (hfront i)) A₀ B₀
      (hA.inter hC) (hB.inter hC)
    · intro x hx
      exact (hcover (hfrontC i hx)).imp (fun h => ⟨h, hfrontC i hx⟩)
        (fun h => ⟨h, hfrontC i hx⟩)
    · apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨_, hxA, hxB⟩
      exact Set.disjoint_left.mp hAB hxA.1 hxB.1
  let P : Set I := {i | frontier (U i) ⊆ A₀}
  have hBfront (i : I) (hi : i ∉ P) : frontier (U i) ⊆ B₀ :=
    (hchoice i).resolve_left hi
  let A' := A₀ ∪ ⋃ i ∈ P, closure (U i)
  let B' := B₀ ∪ ⋃ i ∈ Pᶜ, closure (U i)
  have hA' : IsClosed A' := (hA.inter hC).union
    (P.toFinite.isClosed_biUnion (fun _ _ => isClosed_closure))
  have hB' : IsClosed B' := (hB.inter hC).union
    (Pᶜ.toFinite.isClosed_biUnion (fun _ _ => isClosed_closure))
  have hclC (i : I) : closure (U i) ∩ C ⊆ frontier (U i) := by
    intro x hx
    rw [frontier, (hU i).interior_eq]
    exact ⟨hx.1, fun hxU => hx.2 (mem_iUnion.mpr ⟨i, hxU⟩)⟩
  have hA'B' : Disjoint A' B' := by
    apply Set.disjoint_left.mpr
    intro x hxA hxB
    rcases hxA with hxA | hxA <;> rcases hxB with hxB | hxB
    · exact Set.disjoint_left.mp hAB hxA.1 hxB.1
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxB
      exact Set.disjoint_left.mp hAB hxA.1 (hBfront i hi (hclC i ⟨hxi, hxA.2⟩)).1
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxA
      exact Set.disjoint_left.mp hAB (hi (hclC i ⟨hxi, hxB.2⟩)).1 hxB.1
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxA
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxB
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      exact Set.disjoint_left.mp (hdisj hij) hxi hxj
  have htotal : (univ : Set X) ⊆ A' ∪ B' := by
    intro x _
    by_cases hx : x ∈ C
    · exact (hcover hx).imp (fun h => Or.inl ⟨h, hx⟩) (fun h => Or.inl ⟨h, hx⟩)
    · have hxU : x ∈ ⋃ i, U i := by simpa only [C, mem_compl_iff, not_not] using hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
      by_cases hiP : i ∈ P
      · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i, hiP, subset_closure hi⟩))
      · exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨i, hiP, subset_closure hi⟩))
  have hside := (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_univ).mp
    isPreconnected_univ A' B' hA' hB' htotal hA'B'
  rcases hside with hside | hside
  · left
    intro x hx
    rcases hside (mem_univ x) with hxA | hxA
    · exact hxA.1
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxA
      exact (hi (hclC i ⟨hxi, hx⟩)).1
  · right
    intro x hx
    rcases hside (mem_univ x) with hxB | hxB
    · exact hxB.1
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxB
      exact (hBfront i hi (hclC i ⟨hxi, hx⟩)).1
theorem exists_disjoint_jordan_enlargements
    {I : Type*} [Finite I] (H : I → ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (Disjoint on fun i => closure (jordanInterior (H i))))
    (O : I → Set ℂ) (hO : ∀ i, IsOpen (O i))
    (hsub : ∀ i, closure (jordanInterior (H i)) ⊆ O i) :
    ∃ r : I → ℝ, (∀ i, 1 < r i) ∧
      (∀ i, H i '' closedBall (0 : ℂ) (r i) ⊆ O i) ∧
      Pairwise (Disjoint on fun i => H i '' closedBall (0 : ℂ) (r i)) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  have hn : Pairwise (Disjoint on fun i => 𝓝ˢ (closure (jordanInterior (H i)))) := by
    intro i j hij
    exact disjoint_nhdsSet_nhdsSet isClosed_closure isClosed_closure (hdisj hij)
  obtain ⟨V, hV, hVdisj⟩ := hn.exists_mem_filter_basis_of_disjoint
    (fun i => hasBasis_nhdsSet (closure (jordanInterior (H i))))
  have hex (i : I) : ∃ r : ℝ, 1 < r ∧
      H i '' closedBall (0 : ℂ) r ⊆ V i ∩ O i := by
    have hopen : IsOpen ((H i) ⁻¹' (V i ∩ O i)) :=
      ((hV i).1.inter (hO i)).preimage (H i).continuous
    have hcontain : closedBall (0 : ℂ) 1 ⊆ (H i) ⁻¹' (V i ∩ O i) := by
      intro x hx
      have hx' : H i x ∈ closure (jordanInterior (H i)) := by
        rw [closure_jordanInterior]
        exact mem_image_of_mem _ hx
      exact ⟨(hV i).2 hx', hsub i hx'⟩
    obtain ⟨δ, hδ, hδsub⟩ :=
      (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hopen hcontain
    refine ⟨δ + 1, by linarith, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    apply hδsub
    simpa only [cthickening_closedBall hδ.le zero_le_one] using hx
  choose r hr hrsub using hex
  refine ⟨r, hr, fun i x hx => (hrsub i hx).2, ?_⟩
  intro i j hij
  exact (hVdisj hij).mono (fun x hx => (hrsub i hx).1)
    (fun x hx => (hrsub j hx).1)
theorem isPreconnected_exterior_finite_jordanInteriors
    {I : Type*} [Finite I] (H : I → ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (Disjoint on fun i => closure (jordanInterior (H i)))) :
    IsPreconnected (⋃ i, closure (jordanInterior (H i)))ᶜ := by
  classical
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  let O : Set ℂ := ({x, y} : Set ℂ)ᶜ
  have hO : IsOpen O := ((Set.finite_singleton y).insert x).isClosed.isOpen_compl
  have hsub (i : I) : closure (jordanInterior (H i)) ⊆ O := by
    intro z hz hzxy
    rcases hzxy with rfl | hzxy
    · exact hx (mem_iUnion.mpr ⟨i, hz⟩)
    · have hzy : z = y := mem_singleton_iff.mp hzxy
      subst z
      exact hy (mem_iUnion.mpr ⟨i, hz⟩)
  obtain ⟨r, hr, hrsub, hrdisj⟩ :=
    exists_disjoint_jordan_enlargements H hdisj (fun _ => O) (fun _ => hO) hsub
  let U : I → Set ℂ := fun i => H i '' ball (0 : ℂ) (r i)
  have hUopen (i : I) : IsOpen (U i) := (H i).isOpenMap _ isOpen_ball
  have hUcl (i : I) : closure (U i) = H i '' closedBall (0 : ℂ) (r i) := by
    change closure (H i '' ball (0 : ℂ) (r i)) = _
    rw [← (H i).image_closure, closure_ball _ (by linarith [hr i])]
  have hUfront (i : I) : IsPreconnected (frontier (U i)) := by
    change IsPreconnected (frontier (H i '' ball (0 : ℂ) (r i)))
    rw [← (H i).image_frontier, frontier_ball _ (by linarith [hr i])]
    exact ((isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num)
      (0 : ℂ) (by linarith [hr i])).image (H i) (H i).continuous.continuousOn).isPreconnected
  have hUd : Pairwise (Disjoint on fun i => closure (U i)) := by
    intro i j hij
    simpa only [hUcl] using hrdisj hij
  refine ⟨(⋃ i, U i)ᶜ, ?_, ?_, ?_,
    isPreconnected_compl_finite_open_disks U hUopen hUfront hUd⟩
  · intro z hz hzcl
    obtain ⟨i, hi⟩ := mem_iUnion.mp hzcl
    rw [closure_jordanInterior] at hi
    obtain ⟨w, hw, rfl⟩ := hi
    apply hz
    exact mem_iUnion.mpr ⟨i, w, (closedBall_subset_ball (hr i)) hw, rfl⟩
  · intro hxU
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
    have hxO := hrsub i (hUcl i ▸ subset_closure hi)
    exact hxO (by simp)
  · intro hyU
    obtain ⟨i, hi⟩ := mem_iUnion.mp hyU
    have hyO := hrsub i (hUcl i ▸ subset_closure hi)
    exact hyO (by simp)
theorem open_subset_finite_jordan_fills_of_frontier_subset
    {I : Type*} [Finite I] (H : I → ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (Disjoint on fun i => closure (jordanInterior (H i))))
    {U : Set ℂ} (hU : IsOpen U) (hUbdd : Bornology.IsBounded U)
    (hfront : frontier U ⊆ ⋃ i, closure (jordanInterior (H i))) :
    U ⊆ ⋃ i, closure (jordanInterior (H i)) := by
  let K : Set ℂ := ⋃ i, closure (jordanInterior (H i))
  have hKbdd : Bornology.IsBounded K :=
    (isCompact_iUnion (fun i => isCompact_closure_jordanInterior (H i))).isBounded
  have hS := isPreconnected_exterior_finite_jordanInteriors H hdisj
  have hsplit : Kᶜ ⊆ U ∨ Kᶜ ⊆ (closure U)ᶜ := by
    apply hS.subset_or_subset hU isClosed_closure.isOpen_compl
    · exact Set.disjoint_left.mpr (fun z hz hz' => hz' (subset_closure hz))
    · intro z hz
      by_cases hzU : z ∈ U
      · exact Or.inl hzU
      · right
        intro hzcl
        have hzfront : z ∈ frontier U := by
          rw [hU.frontier_eq]
          exact ⟨hzcl, hzU⟩
        exact hz (hfront hzfront)
  rcases hsplit with hin | hout
  · have hbad := hKbdd.union (hUbdd.subset hin)
    rw [union_compl_self] at hbad
    exact (NormedSpace.unbounded_univ ℝ ℂ hbad).elim
  · intro z hzU
    by_contra hzK
    exact hout hzK (subset_closure hzU)
theorem open_subset_finite_jordanInteriors_of_frontier_subset
    {I : Type*} [Finite I] (H : I → ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (Disjoint on fun i => closure (jordanInterior (H i))))
    {U : Set ℂ} (hU : IsOpen U) (hUbdd : Bornology.IsBounded U)
    (hcover : frontier U ⊆ ⋃ i, closure (jordanInterior (H i)))
    (hselected : ∀ i, frontier (jordanInterior (H i)) ⊆ frontier U) :
    U ⊆ ⋃ i, jordanInterior (H i) := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp
    (open_subset_finite_jordan_fills_of_frontier_subset H hdisj hU hUbdd hcover hx)
  refine mem_iUnion.mpr ⟨i, ?_⟩
  by_contra hxi
  have hxfront : x ∈ frontier (jordanInterior (H i)) := by
    rw [(jordanInterior_isOpen (H i)).frontier_eq]
    exact ⟨hi, hxi⟩
  have hxf := hselected i hxfront
  rw [hU.frontier_eq] at hxf
  exact hxf.2 hx
end S_arxiv_2603_15098
end OMA
end

-- OAI.Analysis.CircleDomains.Sobolev.SmoothJordanNeighborhoods
section
namespace OMA
open Set Filter Function
open scoped Topology ContDiff Manifold
namespace S_arxiv_2603_15098
theorem frontier_superlevel_eq_regular_level {f : ℂ → ℝ} {t : ℝ}
    (hf : Continuous f) (ht : IsPlanarRegularValue f t) :
    frontier {z | t < f z} = {z | f z = t} := by
  have hU : IsOpen {z | t < f z} := isOpen_lt continuous_const hf
  apply Set.Subset.antisymm
  · intro z hz
    exact (frontier_lt_subset_eq continuous_const hf hz).symm
  · intro z hz
    change f z = t at hz
    rw [hU.frontier_eq]
    refine ⟨?_, by simp [hz]⟩
    by_contra hnot
    have hlocal : IsLocalMax f z := by
      have hnbd : (closure {w | t < f w})ᶜ ∈ 𝓝 z :=
        isClosed_closure.isOpen_compl.mem_nhds hnot
      filter_upwards [hnbd] with w hw
      have hw' : ¬ t < f w := fun h => hw (subset_closure h)
      simpa only [hz] using le_of_not_gt hw'
    exact ht z hz hlocal.fderiv_eq_zero
theorem closed_jordanInterior_subset_of_unbounded_connected_compl
    (H : ℂ ≃ₜ ℂ) {V : Set ℂ}
    (hV : IsPreconnected Vᶜ) (hVunbounded : ¬ Bornology.IsBounded Vᶜ)
    (hfront : frontier (jordanInterior H) ⊆ V) :
    closure (jordanInterior H) ⊆ V := by
  have hsplit : Vᶜ ⊆ jordanInterior H ∨ Vᶜ ⊆ (closure (jordanInterior H))ᶜ := by
    apply hV.subset_or_subset (jordanInterior_isOpen H) isClosed_closure.isOpen_compl
    · exact Set.disjoint_left.mpr (fun z hz hz' => hz' (subset_closure hz))
    · intro z hz
      by_cases hzin : z ∈ jordanInterior H
      · exact Or.inl hzin
      · right
        intro hzcl
        apply hz
        apply hfront
        rw [(jordanInterior_isOpen H).frontier_eq]
        exact ⟨hzcl, hzin⟩
  rcases hsplit with hin | hout
  · exact (hVunbounded ((isCompact_closure_jordanInterior H).isBounded.subset
      (hin.trans subset_closure))).elim
  · exact compl_subset_compl.mp hout
theorem exists_finite_smooth_jordan_cover
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    {A F V : Set ℂ} (hA : IsCompact A) (hAF : A ⊆ F)
    (hFA : IsClosed (F \ A)) (hV : IsOpen V) (hAV : A ⊆ V)
    (hVconn : IsPreconnected Vᶜ) (hVunbounded : ¬ Bornology.IsBounded Vᶜ) :
    ∃ (f : ℂ → ℝ) (t : ℝ)
      (γ : ConnectedComponents {z // f z = t} → Circle → ℂ)
      (H : ConnectedComponents {z // f z = t} → ℂ ≃ₜ ℂ)
      (s : Set (ConnectedComponents {z // f z = t})),
      s.Finite ∧ A ⊆ ⋃ i ∈ s, jordanInterior (H i) ∧
      s.Pairwise (fun i j => Disjoint (closure (jordanInterior (H i)))
        (closure (jordanInterior (H j)))) ∧
      (∀ i ∈ s, closure (jordanInterior (H i)) ⊆ V) ∧
      ∀ i ∈ s, ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ i) ∧
        Topology.IsEmbedding (γ i) ∧
        frontier (jordanInterior (H i)) = range (γ i) ∧
        Disjoint (frontier (jordanInterior (H i))) F := by
  classical
  obtain ⟨f, t, hf, ht, hU, hAU, hUc, hUV, _, hlevel, hregular, havoid, _⟩ :=
    exists_regular_superlevel_isolating_obstacle hsard hA hAF hFA hV hAV
  obtain ⟨hfinite, γ, hγ, hγdisj, hγcover⟩ :=
    compact_regular_level_circle_contours hf hregular hlevel
  let : Finite (ConnectedComponents {z // f z = t}) := hfinite
  choose H hH using fun i => hschoenflies (γ i) (hγ i).2.continuous (hγ i).2.injective
  have hfront (i) : frontier (jordanInterior (H i)) = range (γ i) :=
    frontier_jordanInterior_eq_circle_range (H i) (γ i) (hH i)
  have hUd : frontier {z | t < f z} = {z | f z = t} :=
    frontier_superlevel_eq_regular_level hf.continuous hregular
  have hfrontlevel (i) : frontier (jordanInterior (H i)) ⊆ {z | f z = t} := by
    rw [hfront, ← hγcover]
    exact subset_iUnion (fun i => range (γ i)) i
  have hpair : Pairwise (fun i j => Disjoint (frontier (jordanInterior (H i)))
      (frontier (jordanInterior (H j)))) := by
    intro i j hij
    simpa only [hfront] using hγdisj hij
  obtain ⟨s, hs, hsd, hdom, _⟩ := exists_outer_jordanInteriors H hpair
  let : Finite s := hs.to_subtype
  have hsd' : Pairwise (Disjoint on fun i : s => closure (jordanInterior (H i))) := by
    intro i j hij
    exact hsd i.property j.property (fun h => hij (Subtype.ext h))
  have hcover : frontier {z | t < f z} ⊆ ⋃ i : s, closure (jordanInterior (H i)) := by
    intro z hz
    rw [hUd, ← hγcover] at hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    have hi' : z ∈ closure (jordanInterior (H i)) := by
      apply frontier_subset_closure
      simpa only [hfront] using hi
    obtain ⟨j, hj, hij⟩ := hdom i
    exact mem_iUnion.mpr ⟨⟨j, hj⟩, hij hi'⟩
  have hUcover : {z | t < f z} ⊆ ⋃ i : s, jordanInterior (H i) :=
    open_subset_finite_jordanInteriors_of_frontier_subset (fun i : s => H i) hsd'
      hU (hUc.isBounded.subset subset_closure) hcover
      (fun i => hUd.symm ▸ hfrontlevel i)
  refine ⟨f, t, γ, H, s, hs, ?_, hsd, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hUcover (hAU hz))
    exact mem_iUnion₂.mpr ⟨i, i.property, hi⟩
  · intro i _
    apply closed_jordanInterior_subset_of_unbounded_connected_compl (H i) hVconn hVunbounded
    intro z hz
    apply hUV
    apply frontier_subset_closure
    rw [hUd]
    exact hfrontlevel i hz
  · intro i _
    exact ⟨(hγ i).1, (hγ i).2, hfront i, havoid.mono_left (hfrontlevel i)⟩
end S_arxiv_2603_15098
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.ComponentLocalization
section
namespace OMA
open Set Topology
namespace S_arxiv_2603_15098
theorem exists_nontrivial_subcontinuum_in_open
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {C U : Set X} (hcompact : IsCompact C) (hconn : IsConnected C)
    (hnt : C.Nontrivial) {x : X} (hx : x ∈ C) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ D : Set X, IsCompact D ∧ IsConnected D ∧ D.Nontrivial ∧ x ∈ D ∧ D ⊆ C ∩ U := by
  classical
  let : CompactSpace C := isCompact_iff_compactSpace.mp hcompact
  let : PreconnectedSpace C := Subtype.preconnectedSpace hconn.isPreconnected
  obtain ⟨y, hy, hyx⟩ := hnt.exists_ne x
  let xc : C := ⟨x, hx⟩
  let yc : C := ⟨y, hy⟩
  let O : Set C := (Subtype.val ⁻¹' U) ∩ {yc}ᶜ
  have hO : IsOpen O := (hU.preimage continuous_subtype_val).inter
    isClosed_singleton.isOpen_compl
  have hxO : xc ∈ O := ⟨hxU, fun heq => hyx (congrArg Subtype.val heq).symm⟩
  obtain ⟨N, hNnhds, hNclosed, hNO⟩ := exists_mem_nhds_isClosed_subset (hO.mem_nhds hxO)
  have hxN : xc ∈ N := mem_of_mem_nhds hNnhds
  have hNproper : N ≠ univ := by
    intro heq
    have hyN : yc ∈ N := by rw [heq]; trivial
    exact (hNO hyN).2 rfl
  obtain ⟨z, hz, hzfront⟩ := component_meets_frontier hNclosed hNproper hxN
  let K := connectedComponentIn N xc
  have hKclosed : IsClosed K := by
    change IsClosed (connectedComponentIn N xc)
    rw [connectedComponentIn_eq_image hxN]
    exact hNclosed.isClosedMap_subtype_val _ isClosed_connectedComponent
  have hKconn : IsConnected K := isConnected_connectedComponentIn_iff.mpr hxN
  let D : Set X := Subtype.val '' K
  have hxD : x ∈ D := ⟨xc, mem_connectedComponentIn hxN, rfl⟩
  have hzD : z.val ∈ D := ⟨z, hz, rfl⟩
  have hzx : z.val ≠ x := by
    intro heq
    have hzc : z = xc := Subtype.ext heq
    have hxfront : xc ∈ frontier N := hzc ▸ hzfront
    exact hxfront.2 (mem_interior_iff_mem_nhds.mpr hNnhds)
  refine ⟨D, hKclosed.isCompact.image continuous_subtype_val,
    hKconn.image _ continuous_subtype_val.continuousOn,
    ⟨x, hxD, z.val, hzD, hzx.symm⟩, hxD, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w.property, (hNO (connectedComponentIn_subset N xc hw)).1⟩
theorem component_eq_singleton_of_local_no_continuum
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {F U : Set X} (hF : IsClosed F) {x : X} (hx : x ∈ F)
    (hU : IsOpen U) (hxU : x ∈ U)
    (hno : ∀ D : Set X, IsCompact D → IsConnected D → x ∈ D →
      D ⊆ F ∩ U → ¬ D.Nontrivial) :
    connectedComponentIn F x = {x} := by
  have hclosed : IsClosed (connectedComponentIn F x) := by
    rw [connectedComponentIn_eq_image hx]
    exact hF.isClosedMap_subtype_val _ isClosed_connectedComponent
  have hconn := isConnected_connectedComponentIn_iff.mpr hx
  have hsub : (connectedComponentIn F x).Subsingleton := by
    by_contra hn
    have hnt : (connectedComponentIn F x).Nontrivial := Set.not_subsingleton_iff.mp hn
    obtain ⟨D, hDcompact, hDconn, hDnt, hxD, hDsub⟩ :=
      exists_nontrivial_subcontinuum_in_open hclosed.isCompact hconn hnt
        (mem_connectedComponentIn hx) hU hxU
    exact hno D hDcompact hDconn hxD
      (fun y hy => ⟨connectedComponentIn_subset F x (hDsub hy).1, (hDsub hy).2⟩) hDnt
  exact hsub.eq_singleton_of_mem (mem_connectedComponentIn hx)
theorem component_union_dust_eq_singleton
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {F B : Set X} (hF : IsClosed F) (hB : IsClosed B)
    (htd : IsTotallyDisconnected B) {x : X} (hx : x ∈ F ∪ B)
    (hsing : x ∈ F → connectedComponentIn F x = {x}) :
    connectedComponentIn (F ∪ B) x = {x} := by
  let C := connectedComponentIn (F ∪ B) x
  have hclosed : IsClosed C := by
    change IsClosed (connectedComponentIn (F ∪ B) x)
    rw [connectedComponentIn_eq_image hx]
    exact (hF.union hB).isClosedMap_subtype_val _ isClosed_connectedComponent
  have hconn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hx
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hsub : C.Subsingleton := by
    by_contra hn
    have hnt : C.Nontrivial := Set.not_subsingleton_iff.mp hn
    have hCF : C ⊆ F := continuum_subset_closed_of_totallyDisconnected
      hclosed.isCompact hconn hnt hF htd (connectedComponentIn_subset (F ∪ B) x)
    have hCsing : C ⊆ {x} := by
      rw [← hsing (hCF hxC)]
      exact hconn.isPreconnected.subset_connectedComponentIn hxC hCF
    exact hn (fun _ ha _ hb => (mem_singleton_iff.mp (hCsing ha)).trans
      (mem_singleton_iff.mp (hCsing hb)).symm)
  exact hsub.eq_singleton_of_mem hxC
theorem component_finite_union_eq_singleton
    {X ι : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (s : Finset ι) (H : ι → Set X) (hH : ∀ i ∈ s, IsClosed (H i))
    {x : X} (hx : x ∈ ⋃ i ∈ s, H i)
    (hpresent : connectedComponentIn (⋃ i ∈ s, ⋃ (_ : x ∈ H i), H i) x = {x}) :
    connectedComponentIn (⋃ i ∈ s, H i) x = {x} := by
  classical
  let F := ⋃ i ∈ s, H i
  let B := ⋃ i ∈ s.filter (fun i => x ∉ H i), H i
  have hF : IsClosed F := isClosed_biUnion_finset (fun i hi => hH i hi)
  have hB : IsClosed B := isClosed_biUnion_finset (fun i hi => hH i (Finset.mem_filter.mp hi).1)
  have hxB : x ∉ B := by
    simp only [B, mem_iUnion, exists_prop, Finset.mem_filter]
    rintro ⟨i, ⟨_, hxi⟩, hxi'⟩
    exact hxi hxi'
  apply component_eq_singleton_of_local_no_continuum hF hx hB.isOpen_compl hxB
  intro D hDcompact hDconn hxD hDsub hDnt
  have hsub : D ⊆ ⋃ i ∈ s, ⋃ (_ : x ∈ H i), H i := by
    intro y hy
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (hDsub hy).1
    have hxi : x ∈ H i := by
      by_contra hn
      exact (hDsub hy).2 (mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hn⟩, hyi⟩)
    exact mem_iUnion₂.mpr ⟨i, hi, mem_iUnion.mpr ⟨hxi, hyi⟩⟩
  have hsingle : D ⊆ {x} := by
    rw [← hpresent]
    exact hDconn.isPreconnected.subset_connectedComponentIn hxD hsub
  exact hDnt.not_subsingleton (fun _ ha _ hb => (mem_singleton_iff.mp (hsingle ha)).trans
    (mem_singleton_iff.mp (hsingle hb)).symm)
end S_arxiv_2603_15098
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.MooreReduction
section
namespace OMA
open Set Topology
namespace S_arxiv_2603_15098
def MooreSphereDecomposition : Prop :=
  ∀ r : Setoid Sphere,
    IsClosed {p : Sphere × Sphere | r.r p.1 p.2} →
    (∀ x, {y | r.r x y} = {x} ∨
      (IsConnected {y | r.r x y} ∧ IsConnected {y | r.r x y}ᶜ)) →
    ∃ π : Sphere → Sphere, Continuous π ∧ Function.Surjective π ∧
      ∀ x y, π x = π y ↔ r.r x y
def componentSetoid (G : Set Sphere) : Setoid Sphere where
  r x y := x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x)
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      intro x y h
      rcases h with h | ⟨hx, hxy⟩
      · exact Or.inl h.symm
      · refine Or.inr ⟨connectedComponentIn_subset _ _ hxy, ?_⟩
        rw [← connectedComponentIn_eq hxy]
        exact mem_connectedComponentIn hx
    trans := by
      intro x y z hxy hyz
      rcases hxy with rfl | ⟨hx, hxy⟩
      · exact hyz
      rcases hyz with rfl | ⟨_, hyz⟩
      · exact Or.inr ⟨hx, hxy⟩
      · refine Or.inr ⟨hx, ?_⟩
        rw [connectedComponentIn_eq hxy]
        exact hyz }
private theorem componentSetoid_class_of_mem {G : Set Sphere} {x : Sphere} (hx : x ∈ G) :
    {y | (componentSetoid G).r x y} = {x} := by
  ext y
  constructor
  · rintro (h | ⟨hx', _⟩)
    · exact h.symm
    · exact (hx' hx).elim
  · intro h
    exact Or.inl h.symm
private theorem componentSetoid_class_of_notMem {G : Set Sphere} {x : Sphere} (hx : x ∉ G) :
    {y | (componentSetoid G).r x y} = connectedComponentIn Gᶜ x := by
  ext y
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact h ▸ mem_connectedComponentIn hx
    · exact h
  · exact fun h => Or.inr ⟨hx, h⟩
private theorem locallyConnected_sphere : LocallyConnectedSpace Sphere := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let : LocallyConnectedSpace S :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  let e : Sphere ≃ₜ S := onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) (by simp)
  exact e.locallyConnectedSpace
theorem componentSphereQuotient_of_moore (hMoore : MooreSphereDecomposition)
    {G : Set Sphere} (hopen : IsOpen G) (hconn : IsConnected G) :
    ∃ π : Sphere → Sphere, Continuous π ∧ IsClosedMap π ∧ Function.Surjective π ∧
      (∀ x y, π x = π y ↔
        x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x)) ∧
      IsTotallyDisconnected (π '' G)ᶜ := by
  let : LocallyConnectedSpace Sphere := locallyConnected_sphere
  have hclosed : IsClosed {p : Sphere × Sphere | (componentSetoid G).r p.1 p.2} :=
    isClosed_componentCollapseRelation hopen.isClosed_compl
  have hclasses (x : Sphere) : {y | (componentSetoid G).r x y} = {x} ∨
      (IsConnected {y | (componentSetoid G).r x y} ∧
        IsConnected {y | (componentSetoid G).r x y}ᶜ) := by
    by_cases hx : x ∈ G
    · exact Or.inl (componentSetoid_class_of_mem hx)
    · right
      rw [componentSetoid_class_of_notMem hx]
      exact ⟨isConnected_connectedComponentIn_iff.mpr hx,
        nonseparating_complementaryComponent hopen hconn hx⟩
  obtain ⟨π, hc, hs, hr⟩ := hMoore (componentSetoid G) hclosed hclasses
  have hcl : IsClosedMap π := hc.isClosedMap
  exact ⟨π, hc, hcl, hs, hr,
    totallyDisconnected_of_component_collapse G hopen π hc hcl hs hr⟩
end S_arxiv_2603_15098
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.QuotientTopology
section
namespace OMA
open Set Topology
namespace S_arxiv_2603_15098
theorem homeomorph_of_component_collapse
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (G : Set X) (hG : IsOpen G) (π : X → Y) (hc : Continuous π)
    (hcl : IsClosedMap π) (hs : Function.Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x)) :
    IsOpen (π '' G) ∧ ∃ e : G ≃ₜ (π '' G), ∀ x, (e x).val = π x.val := by
  have hsat : π ⁻¹' (π '' G) = G := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      rcases (hr y x).mp hxy with rfl | ⟨hy', _⟩
      · exact hy
      · exact (hy' hy).elim
    · exact fun hx => ⟨x, hx, rfl⟩
  have hq : IsQuotientMap π := hcl.isQuotientMap hc hs
  have hopen : IsOpen (π '' G) := hq.isOpen_preimage.mp (by simpa [hsat] using hG)
  let f := (π '' G).restrictPreimage π
  have hfq : IsQuotientMap f := hq.restrictPreimage_isOpen hopen
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have hx : x.val ∈ G := hsat.subset x.property
    rcases (hr x.val y.val).mp (congrArg Subtype.val hxy) with h | ⟨hx', _⟩
    · exact h
    · exact (hx' hx).elim
  let e := Equiv.ofBijective f ⟨hinj, hfq.surjective⟩
  let eh : (π ⁻¹' (π '' G)) ≃ₜ (π '' G) :=
    e.toHomeomorphOfContinuousOpen hfq.continuous
      (hfq.isCoinducing.isOpenMap_of_injective hinj)
  exact ⟨hopen, (Homeomorph.setCongr hsat.symm).trans eh, fun _ => rfl⟩
theorem connected_fibers_of_component_collapse
    {X Y : Type*} [TopologicalSpace X] (G : Set X) (π : X → Y)
    (hs : Function.Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x)) :
    ∀ y, IsConnected (π ⁻¹' {y}) := by
  intro y
  obtain ⟨x, rfl⟩ := hs y
  by_cases hx : x ∈ G
  · have heq : π ⁻¹' {π x} = {x} := by
      ext z
      constructor
      · intro hz
        rcases (hr x z).mp (show π x = π z from hz.symm) with heq | ⟨hx', _⟩
        · exact heq.symm
        · exact (hx' hx).elim
      · rintro rfl
        rfl
    rw [heq]
    exact isConnected_singleton
  · have heq : π ⁻¹' {π x} = connectedComponentIn Gᶜ x := by
      ext z
      constructor
      · intro hz
        rcases (hr x z).mp (show π x = π z from hz.symm) with heq | ⟨_, hz'⟩
        · exact heq ▸ mem_connectedComponentIn hx
        · exact hz'
      · intro hz
        exact ((hr x z).mpr (Or.inr ⟨hx, hz⟩)).symm
    rw [heq]
    exact isConnected_connectedComponentIn_iff.mpr hx
theorem quotientSphere_of_moore (hMoore : MooreSphereDecomposition)
    {G : Set Sphere} (hopen : IsOpen G) (hconn : IsConnected G) :
    ∃ π : Sphere → Sphere, Continuous π ∧ IsClosedMap π ∧ Function.Surjective π ∧
      (∀ x y, π x = π y ↔
        x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x)) ∧
      IsOpen (π '' G) ∧ (∃ e : G ≃ₜ (π '' G), ∀ x, (e x).val = π x.val) ∧
      IsCompact (π '' G)ᶜ ∧ IsTotallyDisconnected (π '' G)ᶜ ∧
      (∀ K : Set Sphere, IsClosed K → IsConnected K → IsConnected (π ⁻¹' K)) := by
  obtain ⟨π, hc, hcl, hs, hr, hdust⟩ := componentSphereQuotient_of_moore hMoore hopen hconn
  obtain ⟨himage, he⟩ := homeomorph_of_component_collapse G hopen π hc hcl hs hr
  refine ⟨π, hc, hcl, hs, hr, himage, he, himage.isClosed_compl.isCompact, hdust, ?_⟩
  intro K hK hKconn
  exact IsCoinducing.isConnected_preimage_of_isClosed
    (connected_fibers_of_component_collapse G π hs hr)
    (hcl.isQuotientMap hc hs).isCoinducing hK hKconn
end S_arxiv_2603_15098
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.SmallPhysicalDisks
section
namespace OMA
open Set Function
open scoped Topology Manifold ContDiff
namespace S_arxiv_2603_15098
theorem exists_compact_piece_of_singleton_component
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {F V : Set X} (hF : IsClosed F) {x : X} (hx : x ∈ F)
    (hcomponent : connectedComponentIn F x = {x})
    (hV : IsOpen V) (hxV : x ∈ V) :
    ∃ A : Set X, IsCompact A ∧ x ∈ A ∧ A ⊆ F ∧ A ⊆ V ∧ IsClosed (F \ A) := by
  let : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  let xf : F := ⟨x, hx⟩
  have hcomp : connectedComponent xf = {xf} := by
    apply Set.Subset.antisymm
    · intro y hy
      have hy' : y.val ∈ connectedComponentIn F x := by
        rw [connectedComponentIn_eq_image hx]
        exact ⟨y, hy, rfl⟩
      rw [hcomponent] at hy'
      exact mem_singleton_iff.mpr (Subtype.ext (mem_singleton_iff.mp hy'))
    · exact singleton_subset_iff.mpr mem_connectedComponent
  obtain ⟨B, hB, hxB, hBV⟩ := exists_clopen_neighborhood_of_singleton_component xf hcomp
    (hV.preimage continuous_subtype_val) hxV
  let A : Set X := Subtype.val '' B
  have hdiff : F \ A = Subtype.val '' Bᶜ := by
    ext y
    constructor
    · rintro ⟨hyF, hyA⟩
      exact ⟨⟨y, hyF⟩, fun h => hyA ⟨⟨y, hyF⟩, h, rfl⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.property, ?_⟩
      rintro ⟨z, hz, hzy⟩
      have hzy' : z = y := Subtype.ext hzy
      exact hy (hzy' ▸ hz)
  refine ⟨A, hB.isClosed.isCompact.image continuous_subtype_val,
    ⟨xf, hxB, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨y, _, rfl⟩
    exact y.property
  · rintro _ ⟨y, hy, rfl⟩
    exact hBV hy
  · rw [hdiff]
    exact hF.isClosedMap_subtype_val _ hB.isOpen.isClosed_compl
theorem isCompact_finite_preimage {K : Set Sphere} (hK : IsClosed K) (hinfty : OnePoint.infty ∉ K) :
    IsCompact (((↑) : ℂ → Sphere) ⁻¹' K) :=
  ((OnePoint.isClosed_iff_of_notMem hinfty).mp hK).2
theorem exists_small_physical_disks_at_singleton_component
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (π : Sphere → X) (hπ : Continuous π) {F V : Set X}
    (hF : IsClosed F) {x : X} (hx : x ∈ F)
    (hcomponent : connectedComponentIn F x = {x})
    (hV : IsOpen V) (hxV : x ∈ V) (hinfty : π OnePoint.infty ∉ V)
    (hVconn : IsPreconnected ((fun z : ℂ => π (z : Sphere)) ⁻¹' V)ᶜ)
    (hVunbounded : ¬ Bornology.IsBounded ((fun z : ℂ => π (z : Sphere)) ⁻¹' V)ᶜ)
    {G : Set Sphere} (hbad : ∀ p ∈ Gᶜ, π p ∈ F) :
    ∃ (f : ℂ → ℝ) (t : ℝ)
      (γ : ConnectedComponents {z // f z = t} → Circle → ℂ)
      (H : ConnectedComponents {z // f z = t} → ℂ ≃ₜ ℂ)
      (s : Set (ConnectedComponents {z // f z = t})),
      s.Finite ∧
      (∀ z : ℂ, π (z : Sphere) = x → z ∈ ⋃ i ∈ s, jordanInterior (H i)) ∧
      s.Pairwise (fun i j => Disjoint (closure (jordanInterior (H i)))
        (closure (jordanInterior (H j)))) ∧
      (∀ i ∈ s, closure (jordanInterior (H i)) ⊆
        (fun z : ℂ => π (z : Sphere)) ⁻¹' V) ∧
      ∀ i ∈ s, ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ i) ∧
        Topology.IsEmbedding (γ i) ∧ frontier (jordanInterior (H i)) = range (γ i) ∧
        (∀ z ∈ frontier (jordanInterior (H i)), (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ F) := by
  obtain ⟨A, hAc, hxA, hAF, hAV, hFA⟩ :=
    exists_compact_piece_of_singleton_component hF hx hcomponent hV hxV
  let q : ℂ → X := fun z => π (z : Sphere)
  have hq : Continuous q := hπ.comp OnePoint.continuous_coe
  have hAp : IsCompact (q ⁻¹' A) := by
    apply isCompact_finite_preimage (hAc.isClosed.preimage hπ)
    exact fun h => hinfty (hAV h)
  have hFp : IsClosed ((q ⁻¹' F) \ (q ⁻¹' A)) := by
    simpa only [preimage_sdiff] using hFA.preimage hq
  obtain ⟨f, t, γ, H, s, hs, hcov, hd, hinside, hcurves⟩ :=
    exists_finite_smooth_jordan_cover hsard hschoenflies hAp
      (preimage_mono hAF) hFp (hV.preimage hq) (preimage_mono hAV) hVconn hVunbounded
  refine ⟨f, t, γ, H, s, hs, ?_, hd, hinside, ?_⟩
  · intro z hz
    apply hcov
    change π (z : Sphere) ∈ A
    simpa only [hz] using hxA
  · intro i hi
    obtain ⟨hγsmooth, hγemb, hγfront, havoid⟩ := hcurves i hi
    refine ⟨hγsmooth, hγemb, hγfront, ?_⟩
    intro z hz
    have hnotF : π (z : Sphere) ∉ F := fun h => Set.disjoint_left.mp havoid hz h
    refine ⟨?_, hnotF⟩
    by_contra h
    exact hnotF (hbad _ h)
end S_arxiv_2603_15098
end OMA
end

-- OAI.Analysis.CircleDomains.Transfer.FiniteChartConnectivity
section
namespace OMA
open Set Filter Function Metric
open scoped Topology OnePoint
namespace S_arxiv_2603_15098
private theorem puncture_subset_of_boundary_color
    {X : Type*} [TopologicalSpace X] [T1Space X]
    {S A B U : Set X} {p : X} (hp : p ∉ S)
    (hconn : IsPreconnected (insert p S))
    (hA : IsClosed A) (hB : IsClosed B) (hcover : S ⊆ A ∪ B)
    (hAB : S ∩ (A ∩ B) = ∅) (hU : U ∈ 𝓝 p)
    (hcolor : U \ {p} ⊆ A) : S ⊆ A := by
  have hpB : p ∉ closure (S ∩ B) := by
    intro h
    obtain ⟨z, hzU, hzS, hzB⟩ := mem_closure_iff_nhds.mp h U hU
    have hzp : z ≠ p := fun heq => hp (heq ▸ hzS)
    have hzA := hcolor ⟨hzU, by simpa using hzp⟩
    have hbad : z ∈ S ∩ (A ∩ B) := ⟨hzS, hzA, hzB⟩
    simp only [hAB, mem_empty_iff_false] at hbad
  let A' := closure (S ∩ A) ∪ {p}
  let B' := closure (S ∩ B)
  have hcov : insert p S ⊆ A' ∪ B' := by
    intro z hz
    rcases hz with rfl | hz
    · exact Or.inl (Or.inr rfl)
    · rcases hcover hz with hzA | hzB
      · exact Or.inl (Or.inl (subset_closure ⟨hz, hzA⟩))
      · exact Or.inr (subset_closure ⟨hz, hzB⟩)
  have hdisj : insert p S ∩ (A' ∩ B') = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hz, hzA, hzB⟩
    rcases hz with rfl | hz
    · exact hpB hzB
    · have hzA' : z ∈ A := by
        rcases hzA with hzA | hzA
        · exact closure_minimal inter_subset_right hA hzA
        · exact (hp (mem_singleton_iff.mp hzA ▸ hz)).elim
      have hzB' : z ∈ B := closure_minimal inter_subset_right hB hzB
      have hbad : z ∈ S ∩ (A ∩ B) := ⟨hz, hzA', hzB'⟩
      simp only [hAB, mem_empty_iff_false] at hbad
  have hside := (isPreconnected_iff_subset_of_disjoint_closed.mp hconn) A' B'
    (isClosed_closure.union isClosed_singleton) isClosed_closure hcov hdisj
  rcases hside with hside | hside
  · intro z hz
    rcases hside (Or.inr hz) with hzA | hzA
    · exact closure_minimal inter_subset_right hA hzA
    · exact (hp (mem_singleton_iff.mp hzA ▸ hz)).elim
  · exact (hpB (hside (Or.inl rfl))).elim
theorem isPreconnected_puncture_of_connected_neighborhood
    {X : Type*} [TopologicalSpace X] [T1Space X]
    {S U : Set X} {p : X} (hp : p ∉ S)
    (hconn : IsPreconnected (insert p S)) (hU : U ∈ 𝓝 p)
    (hUS : U \ {p} ⊆ S) (hpuncture : IsPreconnected (U \ {p})) :
    IsPreconnected S := by
  apply isPreconnected_iff_subset_of_disjoint_closed.mpr
  intro A B hA hB hcover hAB
  have hchoice := (isPreconnected_iff_subset_of_disjoint_closed.mp hpuncture)
    A B hA hB (hUS.trans hcover) (by
      apply eq_empty_iff_forall_notMem.mpr
      rintro z ⟨hz, hzA, hzB⟩
      have hbad : z ∈ S ∩ (A ∩ B) := ⟨hUS hz, hzA, hzB⟩
      simp only [hAB, mem_empty_iff_false] at hbad)
  rcases hchoice with hchoice | hchoice
  · exact Or.inl (puncture_subset_of_boundary_color hp hconn hA hB hcover hAB hU hchoice)
  · right
    apply puncture_subset_of_boundary_color hp hconn hB hA
      (by simpa only [union_comm] using hcover) _ hU hchoice
    simpa only [inter_comm A B] using hAB
theorem isConnected_complex_exterior_closedBall {R : ℝ} (hR : 0 ≤ R) :
    IsConnected (closedBall (0 : ℂ) R)ᶜ := by
  let g : ℂ × ℝ → ℂ := fun p => p.2 • p.1
  have hg : Continuous g := continuous_snd.smul continuous_fst
  have heq : g '' (sphere (0 : ℂ) 1 ×ˢ Ioi R) = (closedBall (0 : ℂ) R)ᶜ := by
    ext z
    constructor
    · rintro ⟨⟨w, r⟩, ⟨hw, hr⟩, rfl⟩
      have hw' : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
      have hr0 : 0 < r := hR.trans_lt hr
      simpa [g, norm_smul, Real.norm_eq_abs, abs_of_pos hr0, hw'] using hr
    · intro hz
      have hz' : R < ‖z‖ := by simpa using hz
      have hn : ‖z‖ ≠ 0 := (hR.trans_lt hz').ne'
      refine ⟨(‖z‖⁻¹ • z, ‖z‖), ⟨?_, hz'⟩, ?_⟩
      · apply mem_sphere_zero_iff_norm.mpr
        simp [hn]
      · simp [g, hn]
  rw [← heq]
  exact ((isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num)
    (0 : ℂ) zero_le_one).prod isConnected_Ioi).image g hg.continuousOn
theorem finite_part_connected_unbounded {K : Set Sphere}
    (hK : IsPreconnected K) (hinfty : ∞ ∈ interior K) :
    IsPreconnected (((↑) : ℂ → Sphere) ⁻¹' K) ∧
      ¬ Bornology.IsBounded (((↑) : ℂ → Sphere) ⁻¹' K) := by
  have hsmall := (OnePoint.isOpen_iff_of_mem hinfty).mp isOpen_interior
  obtain ⟨R, hR, hbound⟩ := hsmall.2.isBounded.exists_pos_norm_lt
  let E : Set ℂ := (closedBall (0 : ℂ) R)ᶜ
  let U : Set Sphere := (((↑) : ℂ → Sphere) '' closedBall (0 : ℂ) R)ᶜ
  have hUopen : IsOpen U :=
    (OnePoint.isClosed_image_coe.mpr ⟨isClosed_closedBall, isCompact_closedBall _ _⟩).isOpen_compl
  have hinftyU : (∞ : Sphere) ∈ U := OnePoint.infty_notMem_image_coe
  have hUeq : U \ {∞} = ((↑) : ℂ → Sphere) '' E := by
    ext p
    cases p using OnePoint.rec with
    | infty => simp [U]
    | coe z => simp [U, E, OnePoint.coe_injective.mem_set_image]
  have hEs : E ⊆ ((↑) : ℂ → Sphere) ⁻¹' K := by
    intro z hz
    by_contra hzK
    have hzsmall : z ∈ (((↑) : ℂ → Sphere) ⁻¹' interior K)ᶜ := by
      intro h
      apply hzK
      change (z : Sphere) ∈ K
      exact interior_subset h
    have hn : R < ‖z‖ := by simpa [E] using hz
    exact (not_lt_of_ge (hbound z hzsmall).le) hn
  have hpuncture : IsPreconnected (U \ {∞}) := by
    rw [hUeq]
    exact (isConnected_complex_exterior_closedBall hR.le).isPreconnected.image _
      OnePoint.continuous_coe.continuousOn
  have hset : insert (∞ : Sphere) (K \ {∞}) = K := by
    rw [insert_sdiff_singleton, insert_eq_of_mem (interior_subset hinfty)]
  have hfinite : IsPreconnected (K \ {∞}) := by
    apply isPreconnected_puncture_of_connected_neighborhood
      (by simp) (hset.symm ▸ hK) (hUopen.mem_nhds hinftyU) _ hpuncture
    rw [hUeq]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hEs hz, by simp⟩
  have himage : ((↑) : ℂ → Sphere) '' (((↑) : ℂ → Sphere) ⁻¹' K) = K \ {∞} := by
    ext p
    cases p using OnePoint.rec with
    | infty => simp
    | coe z => simp [OnePoint.coe_injective.mem_set_image]
  refine ⟨OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isPreconnected_image.mp
    (himage.symm ▸ hfinite), ?_⟩
  intro hb
  have hball : Bornology.IsBounded (closedBall (0 : ℂ) R) := isBounded_closedBall
  have htotal := hball.union (hb.subset hEs)
  rw [union_compl_self] at htotal
  exact NormedSpace.unbounded_univ ℝ ℂ htotal
theorem physical_exterior_connected_unbounded_of_quotient
    {X : Type*} [TopologicalSpace X]
    (π : Sphere → X) (hπ : Continuous π) (hclosed : IsClosedMap π)
    (hsurj : Surjective π) (hfibers : ∀ x, IsConnected (π ⁻¹' {x}))
    {V : Set X} (hV : IsOpen V) (hVconn : IsConnected Vᶜ)
    (hinfty : π ∞ ∉ closure V) :
    IsPreconnected ((fun z : ℂ => π (z : Sphere)) ⁻¹' V)ᶜ ∧
      ¬ Bornology.IsBounded ((fun z : ℂ => π (z : Sphere)) ⁻¹' V)ᶜ := by
  have hK : IsConnected (π ⁻¹' Vᶜ) :=
    (hclosed.isQuotientMap hπ hsurj).isCoinducing.isConnected_preimage_of_isClosed
      hfibers hV.isClosed_compl hVconn
  have hnbd : π ⁻¹' (closure V)ᶜ ∈ 𝓝 (∞ : Sphere) :=
    (isClosed_closure.isOpen_compl.preimage hπ).mem_nhds hinfty
  have hnear : π ⁻¹' Vᶜ ∈ 𝓝 (∞ : Sphere) :=
    Filter.mem_of_superset hnbd (preimage_mono (compl_subset_compl.mpr subset_closure))
  have h := finite_part_connected_unbounded hK.isPreconnected
    (mem_interior_iff_mem_nhds.mpr hnear)
  simpa only [preimage_compl, preimage_preimage, Function.comp_def] using h
theorem physical_exterior_connected_unbounded_of_component_collapse
    {X : Type*} [TopologicalSpace X]
    (G : Set Sphere) (π : Sphere → X) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {V : Set X} (hV : IsOpen V) (hVconn : IsConnected Vᶜ)
    (hinfty : π ∞ ∉ closure V) :
    IsPreconnected ((fun z : ℂ => π (z : Sphere)) ⁻¹' V)ᶜ ∧
      ¬ Bornology.IsBounded ((fun z : ℂ => π (z : Sphere)) ⁻¹' V)ᶜ :=
  physical_exterior_connected_unbounded_of_quotient π hπ hclosed hsurj
    (connected_fibers_of_component_collapse G π hsurj hr) hV hVconn hinfty
end S_arxiv_2603_15098
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.ConnectedExteriorNeighborhood
section
namespace OMA
open Set Metric Topology
noncomputable section
namespace S_arxiv_2603_15098
lemma exists_closed_connected_enlargement
    {W A E : Set ℂ} (hW : IsOpen W) (hWc : IsConnected W)
    (hA : IsCompact A) (hAW : A ⊆ W)
    (hE : IsClosed E) (hEc : IsConnected E) (hEW : E ⊆ W) :
    ∃ F : Set ℂ, IsClosed F ∧ IsConnected F ∧ A ∪ E ⊆ F ∧ F ⊆ W := by
  classical
  obtain ⟨p,hp⟩ := hEc.nonempty
  have hpath : IsPathConnected W := hW.isConnected_iff_isPathConnected.mp hWc
  have hlocal (x : A) : ∃ (r : ℝ) (C : Set ℂ), 0 < r ∧
      IsCompact C ∧ IsConnected C ∧ p ∈ C ∧ C ⊆ W ∧ ball x.val r ⊆ C := by
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hW x.val (hAW x.property)
    let γ := (hpath.joinedIn p (hEW hp) x.val (hAW x.property)).somePath
    have hγ : range γ ⊆ W := by
      rintro _ ⟨t,rfl⟩
      exact (hpath.joinedIn p (hEW hp) x.val (hAW x.property)).somePath_mem t
    have hcb : closedBall x.val (r/2) ⊆ W :=
      (closedBall_subset_ball (by linarith)).trans hball
    refine ⟨r/2, range γ ∪ closedBall x.val (r/2), by positivity,
      (isCompact_range γ.continuous).union (isCompact_closedBall _ _), ?_, ?_,
      union_subset hγ hcb, subset_union_of_subset_right ball_subset_closedBall _⟩
    · exact (isConnected_range γ.continuous).union
        ⟨x.val, γ.target_mem_range, mem_closedBall_self (by positivity)⟩
        (isConnected_closedBall (by positivity))
    · exact Or.inl γ.source_mem_range
  choose r C hr hCc hCconn hpC hCW hballC using hlocal
  have hcover : A ⊆ ⋃ x : A, ball x.val (r x) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, mem_ball_self (hr ⟨x,hx⟩)⟩
  obtain ⟨t,ht⟩ := hA.elim_finite_subcover (fun x : A => ball x.val (r x))
    (fun _ => isOpen_ball) hcover
  have hconn (s : Finset A) : IsConnected (E ∪ ⋃ x ∈ s, C x) := by
    induction s using Finset.induction_on with
    | empty => simpa using hEc
    | @insert x s hxs ih =>
      have h := ih.union ⟨p, Or.inl hp, hpC x⟩ (hCconn x)
      simpa only [Finset.mem_insert, iUnion_iUnion_eq_or_left, union_assoc,
        union_left_comm, union_comm] using h
  refine ⟨E ∪ ⋃ x ∈ t, C x,
    hE.union (isClosed_biUnion_finset fun x _ => (hCc x).isClosed), hconn t, ?_, ?_⟩
  · rintro x (hx | hx)
    · obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (ht hx)
      exact Or.inr (mem_iUnion₂.mpr ⟨y,hy,hballC y hxy⟩)
    · exact Or.inl hx
  · exact union_subset hEW (iUnion₂_subset fun x _ => hCW x)
lemma exists_open_connected_exterior_neighborhood
    {K U : Set ℂ} (hK : IsCompact K) (hKc : IsConnected Kᶜ)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      IsConnected Vᶜ ∧ ¬ Bornology.IsBounded Vᶜ := by
  obtain ⟨R,hR,hbound⟩ := hK.isBounded.exists_pos_norm_lt
  let E : Set ℂ := closure ((closedBall (0 : ℂ) R)ᶜ)
  have hEc : IsConnected E := (isConnected_complex_exterior_closedBall hR.le).closure
  have hEW' : E ⊆ (ball (0 : ℂ) R)ᶜ := by
    apply closure_minimal
    · exact compl_subset_compl.mpr ball_subset_closedBall
    · exact isOpen_ball.isClosed_compl
  have hEK : E ⊆ Kᶜ := by
    intro z hz hzK
    exact hEW' hz (mem_ball_zero_iff.mpr (hbound z hzK))
  let A := closedBall (0 : ℂ) R ∩ Uᶜ
  have hA : IsCompact A := (isCompact_closedBall _ _).inter_right hU.isClosed_compl
  have hAW : A ⊆ Kᶜ := fun _ hz hzK => hz.2 (hKU hzK)
  obtain ⟨F,hF,hFc,hAF,hFW⟩ := exists_closed_connected_enlargement
    hK.isClosed.isOpen_compl hKc hA hAW isClosed_closure hEc hEK
  refine ⟨Fᶜ,hF.isOpen_compl,?_,?_,by simpa using hFc,?_⟩
  · intro z hz hzF
    exact hFW hzF hz
  · intro z hz
    by_contra hzU
    by_cases hb : z ∈ closedBall (0 : ℂ) R
    · exact hz (hAF (Or.inl ⟨hb,hzU⟩))
    · exact hz (hAF (Or.inr (subset_closure hb)))
  · simp only [compl_compl]
    intro hb
    have hbE : Bornology.IsBounded ((closedBall (0 : ℂ) R)ᶜ) :=
      hb.subset (subset_closure.trans (fun _ hz => hAF (Or.inr hz)))
    have htotal := (isBounded_closedBall (x := (0 : ℂ)) (r := R)).union hbE
    rw [union_compl_self] at htotal
    exact NormedSpace.unbounded_univ ℝ ℂ htotal
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.SmallQuotientDisks
section
namespace OMA
open Set Function
open scoped Topology Manifold ContDiff
namespace S_arxiv_2603_15098
def SmoothPhysicalDiskCover {X : Type*} (π : Sphere → X) (x : X)
    (V F : Set X) (G : Set Sphere) : Prop :=
  ∃ (f : ℂ → ℝ) (t : ℝ)
    (γ : ConnectedComponents {z // f z = t} → Circle → ℂ)
    (H : ConnectedComponents {z // f z = t} → ℂ ≃ₜ ℂ)
    (s : Set (ConnectedComponents {z // f z = t})),
    s.Finite ∧
    (∀ z : ℂ, π (z : Sphere) = x → z ∈ ⋃ i ∈ s, jordanInterior (H i)) ∧
    s.Pairwise (fun i j => Disjoint (closure (jordanInterior (H i)))
      (closure (jordanInterior (H j)))) ∧
    (∀ i ∈ s, closure (jordanInterior (H i)) ⊆
      (fun z : ℂ => π (z : Sphere)) ⁻¹' V) ∧
    ∀ i ∈ s, ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ i) ∧
      Topology.IsEmbedding (γ i) ∧ frontier (jordanInterior (H i)) = range (γ i) ∧
      (∀ z ∈ frontier (jordanInterior (H i)), (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ F)
theorem smoothPhysicalDiskCover_of_component_quotient
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (G : Set Sphere) (π : Sphere → X) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {F V : Set X} (hF : IsClosed F) {x : X} (hx : x ∈ F)
    (hcomponent : connectedComponentIn F x = {x})
    (hV : IsOpen V) (hxV : x ∈ V) (hVconn : IsConnected Vᶜ)
    (hinfty : π OnePoint.infty ∉ closure V)
    (hbad : ∀ p ∈ Gᶜ, π p ∈ F) :
    SmoothPhysicalDiskCover π x V F G := by
  obtain ⟨hphysical, hunbounded⟩ :=
    physical_exterior_connected_unbounded_of_component_collapse G π hπ hclosed hsurj hr
      hV hVconn hinfty
  exact exists_small_physical_disks_at_singleton_component hsard hschoenflies
    π hπ hF hx hcomponent hV hxV (fun h => hinfty (subset_closure h))
      hphysical hunbounded hbad
theorem smoothPhysicalDiskCover_after_adjoining_dust
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (G : Set Sphere) (π : Sphere → X) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {F B V : Set X} (hF : IsClosed F) (hB : IsClosed B)
    (hTD : IsTotallyDisconnected B) {x : X} (hx : x ∈ F ∪ B)
    (hsing : x ∈ F → connectedComponentIn F x = {x})
    (hV : IsOpen V) (hxV : x ∈ V) (hVconn : IsConnected Vᶜ)
    (hinfty : π OnePoint.infty ∉ closure V)
    (hbad : ∀ p ∈ Gᶜ, π p ∈ B) :
    SmoothPhysicalDiskCover π x V (F ∪ B) G := by
  apply smoothPhysicalDiskCover_of_component_quotient hsard hschoenflies
    G π hπ hclosed hsurj hr (hF.union hB) hx
    (component_union_dust_eq_singleton hF hB hTD hx hsing) hV hxV hVconn hinfty
  intro p hp
  exact Or.inr (hbad p hp)
end S_arxiv_2603_15098
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.SinglePhysicalDisk
section
namespace OMA
open Set Function
open scoped Topology Manifold ContDiff
namespace S_arxiv_2603_15098
theorem exists_member_containing_connected_set
    {X I : Type*} [TopologicalSpace X] {S : Set X} (hS : IsConnected S)
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hd : Pairwise (Disjoint on U)) (hcover : S ⊆ ⋃ i, U i) :
    ∃ i, S ⊆ U i := by
  classical
  obtain ⟨x, hx⟩ := hS.nonempty
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover hx)
  let V : Set X := ⋃ j ∈ ({i}ᶜ : Set I), U j
  have hV : IsOpen V := isOpen_biUnion (fun j _ => hU j)
  have hUV : Disjoint (U i) V := by
    apply Set.disjoint_left.mpr
    intro z hz hzV
    obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.mp hzV
    exact Set.disjoint_left.mp (hd (fun h => hj (mem_singleton_iff.mpr h.symm))) hz hzj
  have hSC : S ⊆ U i ∪ V := by
    intro z hz
    obtain ⟨j, hzj⟩ := mem_iUnion.mp (hcover hz)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hzj)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j, by simpa using hji, hzj⟩)
  rcases hS.isPreconnected.subset_or_subset (hU i) hV hUV hSC with h | h
  · exact ⟨i, h⟩
  · exact (Set.disjoint_left.mp hUV hxi (h hx)).elim
theorem isConnected_finite_fiber
    {X : Type*} (π : Sphere → X) (hfibers : ∀ x, IsConnected (π ⁻¹' {x}))
    {x : X} (hne : π OnePoint.infty ≠ x) :
    IsConnected {z : ℂ | π (z : Sphere) = x} := by
  have heq : ((↑) : ℂ → Sphere) '' {z : ℂ | π (z : Sphere) = x} = π ⁻¹' {x} := by
    ext p
    cases p using OnePoint.rec with
    | infty => simp [hne]
    | coe z => simp [OnePoint.coe_injective.mem_set_image]
  have hconn : IsConnected (((↑) : ℂ → Sphere) '' {z : ℂ | π (z : Sphere) = x}) :=
    heq.symm ▸ hfibers x
  refine ⟨?_, OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isPreconnected_image.mp
    hconn.isPreconnected⟩
  obtain ⟨p, hp⟩ := hconn.nonempty
  obtain ⟨z, hz, _⟩ := hp
  exact ⟨z, hz⟩
theorem SmoothPhysicalDiskCover.exists_single_disk
    {X : Type*} {π : Sphere → X} {x : X} {V F : Set X} {G : Set Sphere}
    (hcover : SmoothPhysicalDiskCover π x V F G)
    (hfiber : IsConnected {z : ℂ | π (z : Sphere) = x}) :
    ∃ (H : ℂ ≃ₜ ℂ) (γ : Circle → ℂ),
      {z : ℂ | π (z : Sphere) = x} ⊆ jordanInterior H ∧
      closure (jordanInterior H) ⊆ (fun z : ℂ => π (z : Sphere)) ⁻¹' V ∧
      ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ γ ∧ Topology.IsEmbedding γ ∧
      frontier (jordanInterior H) = range γ ∧
      ∀ z ∈ frontier (jordanInterior H), (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ F := by
  classical
  obtain ⟨f, t, γ, H, s, _, hcov, hd, hinside, hcurves⟩ := hcover
  have hpair : Pairwise (Disjoint on fun i : s => jordanInterior (H i)) := by
    intro i j hij
    exact (hd i.property j.property (fun h => hij (Subtype.ext h))).mono
      subset_closure subset_closure
  have hcov' : {z : ℂ | π (z : Sphere) = x} ⊆ ⋃ i : s, jordanInterior (H i) := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hcov z hz)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hzi⟩
  obtain ⟨i, hi⟩ := exists_member_containing_connected_set hfiber
    (fun i : s => jordanInterior (H i)) (fun i => jordanInterior_isOpen (H i)) hpair hcov'
  exact ⟨H i, γ i, hi, hinside i i.property, hcurves i i.property⟩
theorem exists_single_small_physical_disk
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (G : Set Sphere) (π : Sphere → X) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {F V : Set X} (hF : IsClosed F) {x : X} (hx : x ∈ F)
    (hcomponent : connectedComponentIn F x = {x})
    (hV : IsOpen V) (hxV : x ∈ V) (hVconn : IsConnected Vᶜ)
    (hinfty : π OnePoint.infty ∉ closure V)
    (hbad : ∀ p ∈ Gᶜ, π p ∈ F) :
    ∃ (H : ℂ ≃ₜ ℂ) (γ : Circle → ℂ),
      {z : ℂ | π (z : Sphere) = x} ⊆ jordanInterior H ∧
      closure (jordanInterior H) ⊆ (fun z : ℂ => π (z : Sphere)) ⁻¹' V ∧
      ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ γ ∧ Topology.IsEmbedding γ ∧
      frontier (jordanInterior H) = range γ ∧
      ∀ z ∈ frontier (jordanInterior H), (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ F := by
  have hcover := smoothPhysicalDiskCover_of_component_quotient hsard hschoenflies
    G π hπ hclosed hsurj hr hF hx hcomponent hV hxV hVconn hinfty hbad
  apply hcover.exists_single_disk
  apply isConnected_finite_fiber π (connected_fibers_of_component_collapse G π hsurj hr)
  intro heq
  exact hinfty (subset_closure (heq.symm ▸ hxV))
end S_arxiv_2603_15098
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.SaturatedDisks
section
namespace OMA
open Set Function
open scoped Topology
namespace S_arxiv_2603_15098
theorem preimage_image_open_of_singleton_boundary_fibers
    {X Y : Type*} [TopologicalSpace X]
    (π : X → Y) (hfibers : ∀ y, IsPreconnected (π ⁻¹' {y}))
    {U : Set X} (hU : IsOpen U)
    (hsing : ∀ p ∈ frontier U, ∀ q, π q = π p → q = p) :
    π ⁻¹' (π '' U) = U := by
  apply Set.Subset.antisymm
  · rintro q ⟨p, hp, hpq⟩
    let K : Set X := π ⁻¹' {π p}
    have hpK : p ∈ K := rfl
    have hmiss : Disjoint K (frontier U) := by
      apply Set.disjoint_left.mpr
      intro z hz hzfront
      have hpz : p = z := hsing z hzfront p hz.symm
      have hpfront : p ∈ frontier U := hpz.symm ▸ hzfront
      rw [hU.frontier_eq] at hpfront
      exact hpfront.2 hp
    have hsplit : K ⊆ U ∨ K ⊆ (closure U)ᶜ := by
      apply (hfibers (π p)).subset_or_subset hU isClosed_closure.isOpen_compl
      · exact Set.disjoint_left.mpr (fun z hz hz' => hz' (subset_closure hz))
      · intro z hz
        by_cases hzU : z ∈ U
        · exact Or.inl hzU
        · right
          intro hzcl
          apply Set.disjoint_left.mp hmiss hz
          rw [hU.frontier_eq]
          exact ⟨hzcl, hzU⟩
    rcases hsplit with hin | hout
    · exact hin hpq.symm
    · exact (hout hpK (subset_closure hp)).elim
  · exact subset_preimage_image π U
theorem closure_sphere_image_jordanInterior (H : ℂ ≃ₜ ℂ) :
    closure (((↑) : ℂ → Sphere) '' jordanInterior H) =
      ((↑) : ℂ → Sphere) '' closure (jordanInterior H) := by
  apply Set.Subset.antisymm
  · apply closure_minimal (image_mono subset_closure)
    exact OnePoint.isClosed_image_coe.mpr
      ⟨isClosed_closure, isCompact_closure_jordanInterior H⟩
  · exact image_closure_subset_closure_image OnePoint.continuous_coe
theorem frontier_sphere_image_jordanInterior (H : ℂ ≃ₜ ℂ) :
    frontier (((↑) : ℂ → Sphere) '' jordanInterior H) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) := by
  have ho : IsOpen (((↑) : ℂ → Sphere) '' jordanInterior H) :=
    OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen H)
  rw [ho.frontier_eq, closure_sphere_image_jordanInterior,
    (jordanInterior_isOpen H).frontier_eq, Set.image_sdiff OnePoint.coe_injective]
theorem preimage_image_jordanInterior_of_component_collapse
    {Y : Type*} (G : Set Sphere) (π : Sphere → Y) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (H : ℂ ≃ₜ ℂ) (hboundary : ∀ z ∈ frontier (jordanInterior H), (z : Sphere) ∈ G) :
    π ⁻¹' (π '' (((↑) : ℂ → Sphere) '' jordanInterior H)) =
      ((↑) : ℂ → Sphere) '' jordanInterior H := by
  apply preimage_image_open_of_singleton_boundary_fibers π
    (fun y => (connected_fibers_of_component_collapse G π hsurj hr y).isPreconnected)
    (OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen H))
  intro p hp q hqp
  rw [frontier_sphere_image_jordanInterior] at hp
  obtain ⟨z, hz, rfl⟩ := hp
  rcases (hr (z : Sphere) q).mp hqp.symm with heq | ⟨hznot, _⟩
  · exact heq.symm
  · exact (hznot (hboundary z hz)).elim
theorem isOpen_image_jordanInterior_of_component_collapse
    {Y : Type*} [TopologicalSpace Y]
    (G : Set Sphere) (π : Sphere → Y) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (H : ℂ ≃ₜ ℂ) (hboundary : ∀ z ∈ frontier (jordanInterior H), (z : Sphere) ∈ G) :
    IsOpen (π '' (((↑) : ℂ → Sphere) '' jordanInterior H)) := by
  apply (hclosed.isQuotientMap hπ hsurj).isOpen_preimage.mp
  rw [preimage_image_jordanInterior_of_component_collapse G π hsurj hr H hboundary]
  exact OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen H)
end S_arxiv_2603_15098
end OMA
end

-- OAI.Analysis.CircleDomains.Selection.DustCover
section
namespace OMA
open Set Metric TopologicalSpace Filter Function
open scoped Topology
namespace S_arxiv_2603_15098
theorem exists_small_disjoint_open_cover_of_compact_dust
    {X : Type*} [MetricSpace X] {B : Set X}
    (hB : IsCompact B) (hTD : IsTotallyDisconnected B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (U : Fin n → Set X),
      (∀ i, IsOpen (U i)) ∧ B ⊆ ⋃ i, U i ∧
      Pairwise (Disjoint on fun i => closure (U i)) ∧
      ∀ i, diam (closure (U i)) < ε := by
  classical
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let : TotallyDisconnectedSpace B := totallyDisconnectedSpace_subtype_iff.mpr hTD
  have hcover : IsOpenCover (fun b : B => (⟨ball b (ε / 4), isOpen_ball⟩ : Opens B)) := by
    apply IsOpenCover.of_sets
    apply Set.eq_univ_of_forall
    intro b
    exact mem_iUnion.mpr ⟨b, mem_ball_self (by positivity)⟩
  obtain ⟨n, C, hC, hCov, hDisj⟩ := hcover.exists_finite_nonempty_disjoint_clopen_cover
  let A : Fin n → Set X := fun i => Subtype.val '' (C i : Set B)
  have hAc (i) : IsCompact (A i) := (C i).isClosed.isCompact.image continuous_subtype_val
  have hAd : Pairwise (Disjoint on A) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro z ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
    have heq : v = u := Subtype.ext huv
    subst v
    exact Set.disjoint_left.mp (Clopens.coe_disjoint.mpr (hDisj hij)) hu hv
  have hAn : Pairwise (Disjoint on fun i => 𝓝ˢ (A i)) := by
    intro i j hij
    exact disjoint_nhdsSet_nhdsSet (hAc i).isClosed (hAc j).isClosed (hAd hij)
  obtain ⟨V, hV, hVd⟩ := hAn.exists_mem_filter_basis_of_disjoint
    (fun i => hasBasis_nhdsSet (A i))
  have hsmall (i : Fin n) : ∃ b : B, A i ⊆ ball (b : X) (ε / 4) := by
    obtain ⟨b, hb⟩ := (hC i).2
    refine ⟨b, ?_⟩
    rintro z ⟨u, hu, rfl⟩
    exact hb hu
  choose b hb using hsmall
  have hshrink (i : Fin n) : ∃ U : Set X,
      IsOpen U ∧ A i ⊆ U ∧ closure U ⊆ V i ∩ ball (b i : X) (ε / 4) := by
    apply (hAc i).exists_isOpen_closure_subset
    exact ((hV i).1.inter isOpen_ball).mem_nhdsSet.mpr
      (subset_inter (hV i).2 (hb i))
  choose U hUo hAU hUV using hshrink
  refine ⟨n, U, hUo, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hCov (mem_univ (⟨x, hx⟩ : B)))
    exact mem_iUnion.mpr ⟨i, hAU i ⟨⟨x, hx⟩, hi, rfl⟩⟩
  · intro i j hij
    exact (hVd hij).mono (fun _ hx => (hUV i hx).1) (fun _ hx => (hUV j hx).1)
  · intro i
    have hdiam : diam (closure (U i)) ≤ 2 * (ε / 4) :=
      diam_le_of_subset_closedBall (by positivity)
        (fun _ hx => ball_subset_closedBall ((hUV i hx).2))
    linarith
end S_arxiv_2603_15098
end OMA
end

-- OAI.Analysis.CircleDomains.Selection.DisjointDustContours
section
namespace OMA
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace S_arxiv_2603_15098
theorem exists_disjoint_dust_contours
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    {I : Type*} [Finite I] (A V : I → Set ℂ) (F : Set ℂ)
    (hAc : ∀ i, IsCompact (A i)) (hAd : Pairwise (Disjoint on A))
    (hAF : ∀ i, A i ⊆ F) (hFA : ∀ i, IsClosed (F \ A i))
    (hVo : ∀ i, IsOpen (V i)) (hAV : ∀ i, A i ⊆ V i)
    (hVc : ∀ i, IsPreconnected (V i)ᶜ)
    (hVu : ∀ i, ¬ Bornology.IsBounded (V i)ᶜ) :
    ∃ (f : I → ℂ → ℝ) (t : I → ℝ)
      (γ : (Σ i, ConnectedComponents {z // f i z = t i}) → Circle → ℂ)
      (H : (Σ i, ConnectedComponents {z // f i z = t i}) → ℂ ≃ₜ ℂ)
      (s : Set (Σ i, ConnectedComponents {z // f i z = t i})),
      s.Finite ∧ ((⋃ i, A i) ⊆ ⋃ p ∈ s, jordanInterior (H p)) ∧
      s.Pairwise (fun p q => Disjoint (closure (jordanInterior (H p)))
        (closure (jordanInterior (H q)))) ∧
      ∀ p ∈ s, closure (jordanInterior (H p)) ⊆ V p.1 ∧
        ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ p) ∧ Topology.IsEmbedding (γ p) ∧
        frontier (jordanInterior (H p)) = range (γ p) ∧
        Disjoint (frontier (jordanInterior (H p))) F := by
  classical
  let : Fintype I := Fintype.ofFinite I
  have hn : Pairwise (Disjoint on fun i => 𝓝ˢ (A i)) := by
    intro i j hij
    exact disjoint_nhdsSet_nhdsSet (hAc i).isClosed (hAc j).isClosed (hAd hij)
  obtain ⟨W, hW, hWd⟩ := hn.exists_mem_filter_basis_of_disjoint
    (fun i => hasBasis_nhdsSet (A i))
  let O : I → Set ℂ := fun i => W i ∩ V i
  have hOo (i) : IsOpen (O i) := (hW i).1.inter (hVo i)
  have hAO (i) : A i ⊆ O i := subset_inter (hW i).2 (hAV i)
  choose f t hf ht hUo hAU hUc hUO hUF hlevel hreg havoid hfrontavoid using
    fun i => exists_regular_superlevel_isolating_obstacle hsard (hAc i) (hAF i)
      (hFA i) (hOo i) (hAO i)
  have hdata (i) := compact_regular_level_circle_contours
    (hf i) (hreg i) (hlevel i)
  have : ∀ i, Finite (ConnectedComponents {z // f i z = t i}) := fun i => (hdata i).1
  choose γ₀ hγ₀ hγd hγcover using fun i => (hdata i).2
  let γ : (Σ i, ConnectedComponents {z // f i z = t i}) → Circle → ℂ :=
    fun p => γ₀ p.1 p.2
  have hfrontU (i) : frontier {z | t i < f i z} = {z | f i z = t i} :=
    frontier_superlevel_eq_regular_level (hf i).continuous (hreg i)
  have hγO (p : Σ i, ConnectedComponents {z // f i z = t i}) : range (γ p) ⊆ O p.1 := by
    intro z hz
    apply hUO p.1
    apply frontier_subset_closure
    rw [hfrontU, ← hγcover p.1]
    exact mem_iUnion.mpr ⟨p.2, hz⟩
  have hpair : Pairwise (fun p q => Disjoint (range (γ p)) (range (γ q))) := by
    intro p q hpq
    by_cases hi : p.1 = q.1
    · obtain ⟨i, c⟩ := p
      obtain ⟨j, d⟩ := q
      dsimp at hi
      subst j
      exact hγd i (fun h => hpq (Sigma.ext rfl (heq_of_eq h)))
    · exact (hWd hi).mono (fun z hz => (hγO p hz).1) (fun z hz => (hγO q hz).1)
  choose H hH using fun p => hschoenflies (γ p) (hγ₀ p.1 p.2).2.continuous
    (hγ₀ p.1 p.2).2.injective
  have hfront (p) : frontier (jordanInterior (H p)) = range (γ p) :=
    frontier_jordanInterior_eq_circle_range (H p) (γ p) (hH p)
  have hHpair : Pairwise (fun p q => Disjoint (frontier (jordanInterior (H p)))
      (frontier (jordanInterior (H q)))) := by
    intro p q hpq
    simpa only [hfront] using hpair hpq
  obtain ⟨s, hs, hsd, hdom, _⟩ := exists_outer_jordanInteriors H hHpair
  let : Finite s := hs.to_subtype
  let U : Set ℂ := ⋃ i, {z | t i < f i z}
  have hUopen : IsOpen U := isOpen_iUnion hUo
  have hUbdd : Bornology.IsBounded U :=
    (isCompact_iUnion hUc).isBounded.subset (iUnion_mono fun _ => subset_closure)
  have hselected (p : s) : frontier (jordanInterior (H p)) ⊆ frontier U := by
    intro z hz
    have hzo : z ∈ O p.val.1 := hγO p (hfront p ▸ hz)
    have hzlevel : f p.val.1 z = t p.val.1 := by
      change z ∈ {w | f p.val.1 w = t p.val.1}
      rw [← hγcover p.val.1]
      exact mem_iUnion.mpr ⟨p.val.2, hfront p ▸ hz⟩
    rw [hUopen.frontier_eq]
    refine ⟨?_, ?_⟩
    · apply closure_mono (subset_iUnion (fun i => {z | t i < f i z}) p.val.1)
      apply frontier_subset_closure
      rwa [hfrontU]
    · intro hzU
      obtain ⟨j, hzj⟩ := mem_iUnion.mp hzU
      by_cases hij : p.val.1 = j
      · subst j
        change t p.val.1 < f p.val.1 z at hzj
        linarith [hzlevel]
      · have hzjO := hUO j (subset_closure hzj)
        exact Set.disjoint_left.mp (hWd hij) hzo.1 hzjO.1
  have hcover : frontier U ⊆ ⋃ p : s, closure (jordanInterior (H p)) := by
    intro z hz
    have hzi : z ∈ ⋃ i, frontier {z | t i < f i z} := by
      rw [hUopen.frontier_eq] at hz
      have hc : z ∈ closure (⋃ i, {w | t i < f i w}) := hz.1
      rw [closure_iUnion_of_finite] at hc
      obtain ⟨i, hi⟩ := mem_iUnion.mp hc
      refine mem_iUnion.mpr ⟨i, hi, ?_⟩
      intro hz'
      exact hz.2 (mem_iUnion.mpr ⟨i, interior_subset hz'⟩)
    obtain ⟨i, hi⟩ := mem_iUnion.mp hzi
    rw [hfrontU, ← hγcover i] at hi
    obtain ⟨c, hc⟩ := mem_iUnion.mp hi
    let p : Σ i, ConnectedComponents {z // f i z = t i} := ⟨i, c⟩
    have hp : z ∈ closure (jordanInterior (H p)) := by
      apply frontier_subset_closure
      rw [hfront p]
      exact hc
    obtain ⟨q, hq, hpq⟩ := hdom p
    exact mem_iUnion.mpr ⟨⟨q, hq⟩, hpq hp⟩
  have hsd' : Pairwise (Disjoint on fun p : s => closure (jordanInterior (H p))) := by
    intro p q hpq
    exact hsd p.property q.property (fun h => hpq (Subtype.ext h))
  have hUcover := open_subset_finite_jordanInteriors_of_frontier_subset
    (fun p : s => H p) hsd' hUopen hUbdd hcover hselected
  refine ⟨f, t, γ, H, s, hs, ?_, hsd, ?_⟩
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    obtain ⟨p, hp⟩ := mem_iUnion.mp (hUcover (mem_iUnion.mpr ⟨i, hAU i hi⟩))
    exact mem_iUnion₂.mpr ⟨p, p.property, hp⟩
  · intro p _
    refine ⟨closed_jordanInterior_subset_of_unbounded_connected_compl (H p)
      (hVc p.1) (hVu p.1) ?_, (hγ₀ p.1 p.2).1, (hγ₀ p.1 p.2).2, hfront p, ?_⟩
    · exact fun z hz => (hγO p (hfront p ▸ hz)).2
    · apply (havoid p.1).mono_left
      intro z hz
      rw [← hγcover p.1]
      exact mem_iUnion.mpr ⟨p.2, hfront p ▸ hz⟩
end S_arxiv_2603_15098
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.ComponentwiseJordanCover
section
namespace OMA
open Set Function
noncomputable section
namespace S_arxiv_2603_15098
lemma exists_componentwise_jordan_cover
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    {F : Set ℂ} (hF : IsCompact F) (hFc : IsConnected Fᶜ)
    (O : F → Set ℂ) (hO : ∀ x, IsOpen (O x))
    (hcomp : ∀ x : F, connectedComponentIn F x.val ⊆ O x) :
    ∃ (n : ℕ) (H : Fin n → ℂ ≃ₜ ℂ),
      (F ⊆ ⋃ i, jordanInterior (H i)) ∧
      Pairwise (fun i j => Disjoint (closure (jordanInterior (H i)))
        (closure (jordanInterior (H j)))) ∧
      ∀ i, Disjoint (frontier (jordanInterior (H i))) F ∧
        ∃ x : F, closure (jordanInterior (H i)) ⊆ O x := by
  classical
  obtain ⟨s,A,hA,hd,hcover,hAO,hAF,hFA⟩ := compact_obstacle_partition hF O hO hcomp
  have hAc (i : s) : IsConnected (A i)ᶜ := by
    apply nonseparating_closed_relative_complement_piece
      hF.isClosed.isOpen_compl hFc (hA i).isClosed
    · simpa only [compl_compl] using hFA i
    · simpa only [compl_compl] using hAF i
  choose V hVo hAV hVO hVc hVu using fun i : s =>
    exists_open_connected_exterior_neighborhood (hA i) (hAc i) (hO i.val) (hAO i)
  obtain ⟨f,t,γ,H,S,hS,hcov,hpair,hcurves⟩ := exists_disjoint_dust_contours hsard hsch
    A V F hA hd hAF hFA hVo hAV (fun i => (hVc i).isPreconnected) hVu
  let : Fintype S := hS.fintype
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  refine ⟨Fintype.card S,fun i => H (e.symm i),?_,?_,?_⟩
  · intro z hz
    have hzA : z ∈ ⋃ i, A i := hcover.symm ▸ hz
    obtain ⟨p,hp,hzp⟩ := mem_iUnion₂.mp (hcov hzA)
    refine mem_iUnion.mpr ⟨e ⟨p,hp⟩,?_⟩
    simpa only [e.symm_apply_apply] using hzp
  · intro i j hij
    exact hpair (e.symm i).property (e.symm j).property
      (fun he => hij (e.symm.injective (Subtype.ext he)))
  · intro i
    let p := e.symm i
    obtain ⟨hinside,_,_,_,havoid⟩ := hcurves p p.property
    exact ⟨havoid,p.val.1.val,hinside.trans (hVO p.val.1)⟩
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.RadialDiskCompression
section
namespace OMA
open Set Metric Topology
noncomputable section
namespace S_arxiv_2603_15098
def diskCompressionDenom (a t : ℝ) : ℝ := 1 + (a-1) * max (1-t) 0
def diskCompression (a : ℝ) (z : ℂ) : ℂ :=
  (diskCompressionDenom a ‖z‖)⁻¹ • z
lemma diskCompressionDenom_pos {a t : ℝ} (ha : 0<a) (ht : 0≤t) :
    0 < diskCompressionDenom a t := by
  unfold diskCompressionDenom
  by_cases h : t≤1
  · rw [max_eq_left (by linarith)]
    by_cases hzero : t=0
    · simpa [hzero] using ha
    · have htpos : 0<t := lt_of_le_of_ne ht (Ne.symm hzero)
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr h)]
  · rw [max_eq_right (by linarith)]
    simp
lemma diskCompression_norm {a : ℝ} (ha : 0<a) (z : ℂ) :
    ‖diskCompression a z‖ = ‖z‖ / diskCompressionDenom a ‖z‖ := by
  rw [diskCompression,norm_smul,Real.norm_eq_abs,abs_of_pos
    (inv_pos.mpr (diskCompressionDenom_pos ha (norm_nonneg z)))]
  rw [div_eq_mul_inv,mul_comm]
lemma diskCompression_eq_self {a : ℝ} {z : ℂ} (hz : 1≤‖z‖) :
    diskCompression a z=z := by
  simp [diskCompression,diskCompressionDenom,max_eq_right (show 1-‖z‖≤0 by linarith)]
lemma diskCompressionDenom_inverse {a t : ℝ} (ha : 0<a) (ht : 0≤t) :
    diskCompressionDenom a⁻¹ (t / diskCompressionDenom a t) =
      (diskCompressionDenom a t)⁻¹ := by
  have hd := diskCompressionDenom_pos ha ht
  by_cases h : t≤1
  · have he : diskCompressionDenom a t=1+(a-1)*(1-t) := by
      simp [diskCompressionDenom,max_eq_left (show 0≤1-t by linarith)]
    have htd : t≤diskCompressionDenom a t := by
      rw [he]
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr h)]
    have hh : 0≤1-t/diskCompressionDenom a t := by
      have := (div_le_one hd).mpr htd
      linarith
    have hd0 : 1+(a-1)*(1-t)≠0 := he ▸ hd.ne'
    rw [diskCompressionDenom,max_eq_left hh,he]
    field_simp [ha.ne',hd0]
    ring
  · have he : diskCompressionDenom a t=1 := by
      simp [diskCompressionDenom,max_eq_right (show 1-t≤0 by linarith)]
    rw [he,div_one]
    simp [diskCompressionDenom,max_eq_right (show 1-t≤0 by linarith)]
lemma diskCompression_inverse {a : ℝ} (ha : 0<a) (z : ℂ) :
    diskCompression a⁻¹ (diskCompression a z)=z := by
  rw [diskCompression,diskCompression_norm ha,
    diskCompressionDenom_inverse ha (norm_nonneg z),inv_inv]
  unfold diskCompression
  rw [smul_smul,mul_inv_cancel₀ (diskCompressionDenom_pos ha (norm_nonneg z)).ne',one_smul]
lemma diskCompression_continuous {a : ℝ} (ha : 0<a) : Continuous (diskCompression a) := by
  have hd : Continuous (fun z : ℂ => diskCompressionDenom a ‖z‖) := by
    unfold diskCompressionDenom
    fun_prop
  have hi : Continuous (fun z : ℂ => (diskCompressionDenom a ‖z‖)⁻¹) :=
    hd.inv₀ (fun z => (diskCompressionDenom_pos ha (norm_nonneg z)).ne')
  exact hi.smul (continuous_id : Continuous (fun z : ℂ => z))
def diskCompressionHomeomorph (a : ℝ) (ha : 0<a) : ℂ ≃ₜ ℂ where
  toFun := diskCompression a
  invFun := diskCompression a⁻¹
  left_inv := diskCompression_inverse ha
  right_inv := by
    intro z
    simpa only [inv_inv] using diskCompression_inverse (inv_pos.mpr ha) z
  continuous_toFun := diskCompression_continuous ha
  continuous_invFun := diskCompression_continuous (inv_pos.mpr ha)
lemma diskCompression_norm_bound {a R : ℝ} (ha : 0<a) (hR : R<1)
    {z : ℂ} (hz : ‖z‖≤R) :
    ‖diskCompression a z‖ ≤ R / (a*(1-R)) := by
  have hR0 : 0≤R := (norm_nonneg z).trans hz
  have hb : 0<a*(1-R) := mul_pos ha (sub_pos.mpr hR)
  have hdge : a*(1-R) ≤ diskCompressionDenom a ‖z‖ := by
    unfold diskCompressionDenom
    rw [max_eq_left (by linarith [norm_nonneg z])]
    nlinarith [norm_nonneg z, mul_nonneg ha.le (sub_nonneg.mpr hz)]
  rw [diskCompression_norm ha]
  exact div_le_div₀ hR0 hz hb hdge
lemma exists_disk_compression {R ε : ℝ} (hR0 : 0≤R) (hR : R<1) (hε : 0<ε) :
    ∃ a : ℝ, 0<a ∧ ∀ z : ℂ, ‖z‖≤R → ‖diskCompression a z‖<ε := by
  let a := (R+1)/(ε*(1-R))+1
  have hb : 0<ε*(1-R) := mul_pos hε (sub_pos.mpr hR)
  have ha : 0<a := by dsimp [a]; positivity
  have hab : R<a*(ε*(1-R)) := by
    dsimp [a]
    rw [add_mul,div_mul_cancel₀ _ hb.ne',one_mul]
    linarith
  refine ⟨a,ha,?_⟩
  intro z hz
  apply (diskCompression_norm_bound ha hR hz).trans_lt
  apply (div_lt_iff₀ (mul_pos ha (sub_pos.mpr hR))).mpr
  nlinarith [hab]
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.CellularJordanNeighborhood
section
namespace OMA
open Set Topology
noncomputable section
namespace S_arxiv_2603_15098
lemma connected_subset_one_of_disjoint_open_cover
    {X ι : Type*} [TopologicalSpace X] {K : Set X} (hK : IsConnected K)
    (s : Set ι) (D : ι → Set X) (hD : ∀ i ∈ s, IsOpen (D i))
    (hd : s.Pairwise (fun i j => Disjoint (D i) (D j)))
    (hcover : K ⊆ ⋃ i ∈ s, D i) : ∃ i ∈ s, K ⊆ D i := by
  classical
  obtain ⟨x,hx⟩ := hK.nonempty
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hcover hx)
  let V := ⋃ j ∈ s \ {i}, D j
  have hV : IsOpen V := isOpen_biUnion fun j hj => hD j hj.1
  have hdisj : Disjoint (D i) V := by
    apply Set.disjoint_left.mpr
    intro y hyI hyV
    obtain ⟨j,hj,hyj⟩ := mem_iUnion₂.mp hyV
    exact Set.disjoint_left.mp (hd hi hj.1 (fun he => hj.2 (mem_singleton_iff.mpr he.symm))) hyI hyj
  have hc : K ⊆ D i ∪ V := by
    intro y hy
    obtain ⟨j,hj,hyj⟩ := mem_iUnion₂.mp (hcover hy)
    by_cases he : j=i
    · exact Or.inl (he ▸ hyj)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j,⟨hj,by simpa using he⟩,hyj⟩)
  exact ⟨i,hi,hK.isPreconnected.subset_left_of_subset_union
    (hD i hi) hV hdisj hc ⟨x,hx,hxi⟩⟩
lemma exists_jordan_neighborhood_of_nonseparating_continuum
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    {K U : Set ℂ} (hK : IsCompact K) (hc : IsConnected K)
    (hcomp : IsConnected Kᶜ) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ H : ℂ ≃ₜ ℂ, K ⊆ jordanInterior H ∧ closure (jordanInterior H) ⊆ U := by
  obtain ⟨V,hV,hKV,hVU,hVc,hVunbounded⟩ :=
    exists_open_connected_exterior_neighborhood hK hcomp hU hKU
  obtain ⟨f,t,γ,H,s,_,hcover,hd,hinside,_⟩ :=
    exists_finite_smooth_jordan_cover hsard hsch hK (Subset.rfl)
      (by simp) hV hKV hVc.isPreconnected hVunbounded
  obtain ⟨i,hi,hKi⟩ := connected_subset_one_of_disjoint_open_cover hc s
    (fun i => jordanInterior (H i)) (fun i _ => jordanInterior_isOpen (H i))
    (fun i hi j hj hij => (hd hi hj hij).mono subset_closure subset_closure) hcover
  exact ⟨H i,hKi,(hinside i hi).trans hVU⟩
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.JordanDiskCompression
section
namespace OMA
open Set Metric Topology
noncomputable section
namespace S_arxiv_2603_15098
lemma exists_compression_in_jordan_disk (H : ℂ ≃ₜ ℂ)
    {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ jordanInterior H)
    {ε : ℝ} (hε : 0<ε) :
    ∃ F : ℂ ≃ₜ ℂ, (∀ z ∉ jordanInterior H, F z=z) ∧
      ∀ z ∈ K, dist (F z) (H 0)<ε := by
  classical
  by_cases hne : K.Nonempty
  · let A := H.symm '' K
    have hA : IsCompact A := hK.image H.symm.continuous
    have hAball : A ⊆ ball (0 : ℂ) 1 := by
      rintro _ ⟨z,hz,rfl⟩
      obtain ⟨w,hw,he⟩ := hKD hz
      simpa only [← he,H.symm_apply_apply] using hw
    obtain ⟨x,hx,hmax⟩ := hA.exists_isMaxOn (hne.image H.symm) continuous_norm.continuousOn
    have hR : ‖x‖<1 := mem_ball_zero_iff.mp (hAball hx)
    obtain ⟨δ,hδ,hδH⟩ := Metric.continuousAt_iff.mp H.continuous.continuousAt ε hε
    obtain ⟨a,ha,hshrink⟩ := exists_disk_compression (norm_nonneg x) hR hδ
    let F := H.symm.trans ((diskCompressionHomeomorph a ha).trans H)
    refine ⟨F,?_,?_⟩
    · intro z hz
      have hz1 : 1≤‖H.symm z‖ := by
        by_contra hn
        have hb : H.symm z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (lt_of_not_ge hn)
        exact hz ⟨H.symm z,hb,H.apply_symm_apply z⟩
      change H (diskCompression a (H.symm z))=z
      rw [diskCompression_eq_self hz1,H.apply_symm_apply]
    · intro z hz
      have hzmax : ‖H.symm z‖≤‖x‖ := hmax ⟨z,hz,rfl⟩
      have hs := hshrink (H.symm z) hzmax
      change dist (H (diskCompression a (H.symm z))) (H 0)<ε
      exact hδH (by simpa only [dist_zero_right] using hs)
  · refine ⟨Homeomorph.refl ℂ,fun _ _ => rfl,?_⟩
    intro z hz
    exact (hne ⟨z,hz⟩).elim
lemma exists_small_supported_continuum_compression
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    {K U : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K)
    (hcomp : IsConnected Kᶜ) (hU : IsOpen U) (hKU : K ⊆ U)
    {ε : ℝ} (hε : 0<ε) :
    ∃ F : ℂ ≃ₜ ℂ, (∀ z ∉ U, F z=z) ∧
      ∀ x ∈ K, ∀ y ∈ K, dist (F x) (F y)<ε := by
  obtain ⟨H,hKH,hHU⟩ :=
    exists_jordan_neighborhood_of_nonseparating_continuum hsard hsch hK hKc hcomp hU hKU
  obtain ⟨F,hF,hsmall⟩ := exists_compression_in_jordan_disk H hK hKH
    (half_pos hε)
  refine ⟨F,fun z hz => hF z (fun hd => hz (hHU (subset_closure hd))),?_⟩
  intro x hx y hy
  have hxy := dist_triangle (F x) (H 0) (F y)
  have h1 := hsmall x hx
  have h2 := hsmall y hy
  rw [dist_comm (F y) (H 0)] at h2
  linarith
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.FiniteSupportedHomeomorphs
section
namespace OMA
open Set Function
noncomputable section
namespace S_arxiv_2603_15098
lemma _root_.OMA.Homeomorph.mapsTo_of_fixes_compl
    {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) {D : Set X}
    (hf : ∀ x ∉ D, f x=x) : MapsTo f D D := by
  intro x hx
  by_contra hfx
  have he : f (f x)=f x := hf (f x) hfx
  have hx' : f x=x := f.injective he
  exact hfx (hx'.symm ▸ hx)
lemma finite_supported_homeomorphs
    {X I : Type*} [TopologicalSpace X] (s : Finset I)
    (D : I → Set X) (F : I → X ≃ₜ X)
    (hd : (s : Set I).Pairwise (fun i j => Disjoint (D i) (D j)))
    (hsupport : ∀ i ∈ s, ∀ x ∉ D i, F i x=x) :
    ∃ H : X ≃ₜ X,
      (∀ x ∉ ⋃ i ∈ s, D i, H x=x) ∧
      ∀ i ∈ s, ∀ x ∈ D i, H x=F i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Homeomorph.refl X,fun _ _ => rfl,by simp⟩
  | @insert i s his ih =>
    have hd' : (s : Set I).Pairwise (fun i j => Disjoint (D i) (D j)) :=
      hd.mono (by intro j hj; exact Finset.mem_insert_of_mem hj)
    obtain ⟨H,hHout,hH⟩ := ih hd' (fun j hj => hsupport j (Finset.mem_insert_of_mem hj))
    refine ⟨H.trans (F i),?_,?_⟩
    · intro x hx
      have hxi : x ∉ D i := fun h => hx (mem_iUnion₂.mpr ⟨i,Finset.mem_insert_self _ _,h⟩)
      have hxs : x ∉ ⋃ j ∈ s, D j := by
        intro h
        obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp h
        exact hx (mem_iUnion₂.mpr ⟨j,Finset.mem_insert_of_mem hj,hxj⟩)
      change F i (H x)=x
      rw [hHout x hxs,hsupport i (Finset.mem_insert_self _ _) x hxi]
    · intro j hj x hx
      rcases Finset.mem_insert.mp hj with he | hjs
      · subst j
        have hxs : x ∉ ⋃ j ∈ s, D j := by
          intro h
          obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp h
          exact Set.disjoint_left.mp (hd (Finset.mem_insert_self _ _)
            (Finset.mem_insert_of_mem hj) (fun he => his (he.symm ▸ hj))) hx hxj
        change F i (H x)=F i x
        rw [hHout x hxs]
      · have hHx : H x ∈ D j := by
          rw [hH j hjs x hx]
          exact _root_.OMA.Homeomorph.mapsTo_of_fixes_compl (F j)
            (hsupport j (Finset.mem_insert_of_mem hjs)) hx
        have hHxi : H x ∉ D i := by
          intro hi
          exact Set.disjoint_left.mp (hd (Finset.mem_insert_of_mem hjs)
            (Finset.mem_insert_self _ _) (fun he => his (he ▸ hjs))) hHx hi
        change F i (H x)=F j x
        rw [hsupport i (Finset.mem_insert_self _ _) (H x) hHxi,hH j hjs x hx]
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.FiniteJordanShrink
section
namespace OMA
open Set Metric Function
noncomputable section
namespace S_arxiv_2603_15098
lemma exists_finite_jordan_shrink
    {I : Type*} [Finite I] (H : I → ℂ ≃ₜ ℂ) {K : Set ℂ}
    (hK : IsCompact K)
    (hd : Pairwise (fun i j => Disjoint (closure (jordanInterior (H i)))
      (closure (jordanInterior (H j)))))
    (hcover : K ⊆ ⋃ i, jordanInterior (H i))
    (havoid : ∀ i, Disjoint K (frontier (jordanInterior (H i))))
    {ε : ℝ} (hε : 0<ε) :
    ∃ F : ℂ ≃ₜ ℂ,
      (∀ z ∉ ⋃ i, jordanInterior (H i), F z=z) ∧
      (∀ i, MapsTo F (jordanInterior (H i)) (jordanInterior (H i))) ∧
      ∀ x ∈ K, ∀ y ∈ connectedComponentIn K x,
        ∀ z ∈ connectedComponentIn K x, dist (F y) (F z)<ε := by
  classical
  let := Fintype.ofFinite I
  let A (i : I) := K ∩ closure (jordanInterior (H i))
  have hA (i : I) : IsCompact (A i) := hK.inter_right isClosed_closure
  have hAD (i : I) : A i ⊆ jordanInterior (H i) := by
    intro z hz
    by_contra hn
    have hf : z ∈ frontier (jordanInterior (H i)) := by
      rw [(jordanInterior_isOpen (H i)).frontier_eq]
      exact ⟨hz.2,hn⟩
    exact Set.disjoint_left.mp (havoid i) hz.1 hf
  choose f hfix hsmall using fun i => exists_compression_in_jordan_disk
    (H i) (hA i) (hAD i) (half_pos hε)
  have hdisj : Pairwise (fun i j => Disjoint (jordanInterior (H i))
      (jordanInterior (H j))) := fun i j hij =>
    (hd hij).mono subset_closure subset_closure
  obtain ⟨F,hFfix,hFon⟩ := finite_supported_homeomorphs Finset.univ
    (fun i => jordanInterior (H i)) f
    (fun i _ j _ hij => hdisj hij) (fun i _ => hfix i)
  have hF (i : I) (z : ℂ) (hz : z ∈ jordanInterior (H i)) : F z=f i z :=
    hFon i (Finset.mem_univ _) z hz
  refine ⟨F,?_,?_,?_⟩
  · intro z hz
    apply hFfix z
    simpa only [Finset.mem_univ, iUnion_true] using hz
  · intro i z hz
    rw [hF i z hz]
    exact _root_.OMA.Homeomorph.mapsTo_of_fixes_compl (f i) (hfix i) hz
  · intro x hx y hy z hz
    have hc : IsConnected (connectedComponentIn K x) :=
      isConnected_connectedComponentIn_iff.mpr hx
    obtain ⟨i,_,hi⟩ := connected_subset_one_of_disjoint_open_cover hc univ
      (fun i => jordanInterior (H i)) (fun i _ => jordanInterior_isOpen (H i))
      (fun i _ j _ hij => hdisj hij) (by
        simpa only [mem_univ, iUnion_true] using
          (connectedComponentIn_subset K x).trans hcover)
    have hyD := hi hy
    have hzD := hi hz
    rw [hF i y hyD,hF i z hzD]
    have hyA : y ∈ A i := ⟨connectedComponentIn_subset _ _ hy,subset_closure hyD⟩
    have hzA : z ∈ A i := ⟨connectedComponentIn_subset _ _ hz,subset_closure hzD⟩
    have h1 := hsmall i y hyA
    have h2 := hsmall i z hzA
    have ht := dist_triangle (f i y) (H i 0) (f i z)
    rw [dist_comm (f i z) (H i 0)] at h2
    linarith
lemma supported_displacement_bound
    {X Y I : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (F : X ≃ₜ X) (p : X → Y) (D : I → Set X) {δ : ℝ} (hδ : 0<δ)
    (hfix : ∀ x ∉ ⋃ i, D i, F x=x)
    (hmaps : ∀ i, MapsTo F (D i) (D i))
    (hosc : ∀ i, ∀ x ∈ D i, ∀ y ∈ D i, dist (p x) (p y)<δ) :
    ∀ x, dist (p (F x)) (p x)<δ := by
  intro x
  by_cases hx : x ∈ ⋃ i, D i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact hosc i (F x) (hmaps i hi) x hi
  · rw [hfix x hx,dist_self]
    exact hδ
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Selection.FiniteMappedShrink
section
namespace OMA
open Set Metric Function
noncomputable section
namespace S_arxiv_2603_15098
lemma exists_finite_jordan_mapped_shrink
    {I Y : Type*} [Finite I] [PseudoMetricSpace Y]
    (H : I → ℂ ≃ₜ ℂ) {K : Set ℂ} (hK : IsCompact K)
    (hd : Pairwise (fun i j => Disjoint (closure (jordanInterior (H i)))
      (closure (jordanInterior (H j)))))
    (hcover : K ⊆ ⋃ i, jordanInterior (H i))
    (havoid : ∀ i, Disjoint K (frontier (jordanInterior (H i))))
    (p : ℂ → Y) (hp : Continuous p) {ε : ℝ} (hε : 0<ε) :
    ∃ F : ℂ ≃ₜ ℂ,
      (∀ z ∉ ⋃ i, jordanInterior (H i), F z=z) ∧
      (∀ i, MapsTo F (jordanInterior (H i)) (jordanInterior (H i))) ∧
      ∀ x ∈ K, ∀ y ∈ connectedComponentIn K x,
        ∀ z ∈ connectedComponentIn K x, dist (p (F y)) (p (F z))<ε := by
  let B := ⋃ i, closure (jordanInterior (H i))
  have hB : IsCompact B := isCompact_iUnion (fun i => isCompact_closure_jordanInterior (H i))
  obtain ⟨δ,hδ,hpδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hB.uniformContinuousOn_of_continuous hp.continuousOn) ε hε
  obtain ⟨F,hfix,hmaps,hsmall⟩ := exists_finite_jordan_shrink H hK hd hcover havoid hδ
  have hFB : ∀ z ∈ K, F z ∈ B := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hz)
    exact mem_iUnion.mpr ⟨i,subset_closure (hmaps i hi)⟩
  refine ⟨F,hfix,hmaps,?_⟩
  intro x hx y hy z hz
  exact hpδ (F y) (hFB y (connectedComponentIn_subset _ _ hy))
    (F z) (hFB z (connectedComponentIn_subset _ _ hz)) (hsmall x hx y hy z hz)
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.ControlledComponentShrink
section
namespace OMA
open Set Metric Function
noncomputable section
namespace S_arxiv_2603_15098
lemma exists_controlled_component_shrink
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    {Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {F : Set ℂ} (hF : IsCompact F) (hFc : IsConnected Fᶜ)
    (p : ℂ → Y) (q : ℂ → Z) (hp : Continuous p) (hq : Continuous q)
    {δ η ε : ℝ} (hδ : 0<δ) (hη : 0<η) (hε : 0<ε)
    (hsmall : ∀ x ∈ F, ∀ y ∈ connectedComponentIn F x,
      dist (p y) (p x)<δ/2)
    (hconstant : ∀ x ∈ F, ∀ y ∈ connectedComponentIn F x, q y=q x) :
    ∃ (T : ℂ ≃ₜ ℂ) (B : Set ℂ), IsCompact B ∧
      (∀ x ∉ B, T x=x) ∧
      (∀ x, dist (p (T x)) (p x)<δ) ∧
      (∀ x, dist (q (T.symm x)) (q x)<η) ∧
      ∀ x ∈ F, ∀ y ∈ connectedComponentIn F x,
        ∀ z ∈ connectedComponentIn F x, dist (p (T y)) (p (T z))<ε := by
  let O (x : F) : Set ℂ := {z | dist (p z) (p x.val)<δ/2 ∧ dist (q z) (q x.val)<η/2}
  have hO (x : F) : IsOpen (O x) :=
    (isOpen_lt (hp.dist continuous_const) continuous_const).inter
      (isOpen_lt (hq.dist continuous_const) continuous_const)
  have hcomp (x : F) : connectedComponentIn F x.val ⊆ O x := by
    intro y hy
    refine ⟨hsmall x.val x.property y hy,?_⟩
    rw [hconstant x.val x.property y hy,dist_self]
    exact half_pos hη
  obtain ⟨n,H,hcover,hd,hcurves⟩ :=
    exists_componentwise_jordan_cover hsard hsch hF hFc O hO hcomp
  have hdiam (i : Fin n) : ∀ x ∈ jordanInterior (H i), ∀ y ∈ jordanInterior (H i),
      dist (p x) (p y)<δ ∧ dist (q x) (q y)<η := by
    obtain ⟨c,hc⟩ := (hcurves i).2
    intro x hx y hy
    have hxc := hc (subset_closure hx)
    have hyc := hc (subset_closure hy)
    change dist (p x) (p c.val)<δ/2 ∧ dist (q x) (q c.val)<η/2 at hxc
    change dist (p y) (p c.val)<δ/2 ∧ dist (q y) (q c.val)<η/2 at hyc
    constructor
    · have ht := dist_triangle (p x) (p c.val) (p y)
      rw [dist_comm (p c.val) (p y)] at ht
      linarith [hxc.1,hyc.1]
    · have ht := dist_triangle (q x) (q c.val) (q y)
      rw [dist_comm (q c.val) (q y)] at ht
      linarith [hxc.2,hyc.2]
  obtain ⟨T,hfix,hmaps,hnew⟩ := exists_finite_jordan_mapped_shrink H hF hd hcover
    (fun i => (hcurves i).1.symm) p hp hε
  have hpbound : ∀ x, dist (p (T x)) (p x)<δ :=
    supported_displacement_bound T p (fun i => jordanInterior (H i)) hδ hfix hmaps
      (fun i x hx y hy => (hdiam i x hx y hy).1)
  have hqbound : ∀ x, dist (q (T x)) (q x)<η :=
    supported_displacement_bound T q (fun i => jordanInterior (H i)) hη hfix hmaps
      (fun i x hx y hy => (hdiam i x hx y hy).2)
  let B := ⋃ i, closure (jordanInterior (H i))
  refine ⟨T,B,isCompact_iUnion (fun i => isCompact_closure_jordanInterior (H i)),?_,
    hpbound,?_,hnew⟩
  · intro x hx
    apply hfix x
    intro hi
    obtain ⟨i,hi⟩ := mem_iUnion.mp hi
    exact hx (mem_iUnion.mpr ⟨i,subset_closure hi⟩)
  · intro x
    have h := hqbound (T.symm x)
    rw [T.apply_symm_apply,dist_comm] at h
    exact h
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.HomeomorphComponentTransport
section
namespace OMA
open Set Function
noncomputable section
namespace S_arxiv_2603_15098
lemma embedding_image_componentIn
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Topology.IsEmbedding f) {F : Set X} {x : X} (hx : x ∈ F) :
    f '' connectedComponentIn F x = connectedComponentIn (f '' F) (f x) := by
  apply Subset.antisymm (hf.continuous.continuousOn.image_connectedComponentIn_subset hx)
  have hr : connectedComponentIn (f '' F) (f x) ⊆ range f :=
    (connectedComponentIn_subset _ _).trans (image_subset_range _ _)
  have hp : IsPreconnected (f ⁻¹' connectedComponentIn (f '' F) (f x)) := by
    apply hf.isInducing.isPreconnected_image.mp
    rw [image_preimage_eq_of_subset hr]
    exact isPreconnected_connectedComponentIn
  have hsub : f ⁻¹' connectedComponentIn (f '' F) (f x) ⊆ F := by
    intro y hy
    obtain ⟨z,hz,he⟩ := connectedComponentIn_subset _ _ hy
    exact hf.injective he ▸ hz
  have hc := hp.subset_connectedComponentIn
    (mem_connectedComponentIn (mem_image_of_mem f hx)) hsub
  intro y hy
  obtain ⟨z,rfl⟩ := hr hy
  exact ⟨z,hc hy,rfl⟩
lemma homeomorph_image_componentIn
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H : X ≃ₜ Y) {F : Set X} {x : X} (hx : x ∈ F) :
    H '' connectedComponentIn F x = connectedComponentIn (H '' F) (H x) := by
  apply Subset.antisymm (H.continuous.continuousOn.image_connectedComponentIn_subset hx)
  intro y hy
  have hs := H.symm.continuous.continuousOn.mapsTo_connectedComponentIn
    (mem_image_of_mem H hx) hy
  have he : H.symm '' (H '' F)=F := H.toEquiv.symm_image_image F
  rw [he,H.symm_apply_apply] at hs
  exact ⟨H.symm y,hs,H.apply_symm_apply y⟩
lemma component_constant_transport
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H : X ≃ₜ Y) {F : Set X} (q : X → Z)
    (hq : ∀ x ∈ F, ∀ y ∈ connectedComponentIn F x, q y=q x) :
    ∀ x ∈ H '' F, ∀ y ∈ connectedComponentIn (H '' F) x,
      q (H.symm y)=q (H.symm x) := by
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := hx
  rw [← homeomorph_image_componentIn H ha] at hy
  obtain ⟨b,hb,rfl⟩ := hy
  simpa only [H.symm_apply_apply] using hq a ha b hb
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.NextComponentShrink
section
namespace OMA
open Set Function
noncomputable section
namespace S_arxiv_2603_15098
def ComponentImageSmall {Y : Type*} [PseudoMetricSpace Y]
    (F : Set ℂ) (p : ℂ → Y) (H : ℂ ≃ₜ ℂ) (r : ℝ) : Prop :=
  ∀ x ∈ H '' F, ∀ y ∈ connectedComponentIn (H '' F) x, dist (p y) (p x)<r
lemma componentImageSmall_of_shrink {Y : Type*} [PseudoMetricSpace Y]
    {F : Set ℂ} (p : ℂ → Y) (H : ℂ ≃ₜ ℂ) {r : ℝ}
    (h : ∀ x ∈ F, ∀ y ∈ connectedComponentIn F x,
      ∀ z ∈ connectedComponentIn F x, dist (p (H y)) (p (H z))<r) :
    ComponentImageSmall F p H r := by
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := hx
  rw [← homeomorph_image_componentIn H ha] at hy
  obtain ⟨b,hb,rfl⟩ := hy
  exact h a ha b hb a (mem_connectedComponentIn ha)
lemma exists_initial_component_shrinker
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    {Y : Type*} [PseudoMetricSpace Y]
    {F : Set ℂ} (hF : IsCompact F) (hFc : IsConnected Fᶜ)
    (p : ℂ → Y) (hp : Continuous p) {r : ℝ} (hr : 0<r) :
    ∃ H : ℂ ≃ₜ ℂ, ComponentImageSmall F p H r := by
  obtain ⟨n,H,hcover,hd,hcurves⟩ := exists_componentwise_jordan_cover hsard hsch hF hFc
    (fun _ => univ) (fun _ => isOpen_univ) (fun _ => subset_univ _)
  obtain ⟨T,_,_,hsmall⟩ := exists_finite_jordan_mapped_shrink H hF hd hcover
    (fun i => (hcurves i).1.symm) p hp hr
  exact ⟨T,componentImageSmall_of_shrink p T hsmall⟩
lemma exists_next_component_shrinker
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    {Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {F : Set ℂ} (hF : IsCompact F) (hFc : IsConnected Fᶜ)
    (p : ℂ → Y) (q : ℂ → Z) (hp : Continuous p) (hq : Continuous q)
    (hconstant : ∀ x ∈ F, ∀ y ∈ connectedComponentIn F x, q y=q x)
    (H : ℂ ≃ₜ ℂ) {δ η ε : ℝ} (hδ : 0<δ) (hη : 0<η) (hε : 0<ε)
    (hsmall : ComponentImageSmall F p H (δ/2)) :
    ∃ K : ℂ ≃ₜ ℂ, ComponentImageSmall F p K ε ∧
      (∀ x, dist (p (K x)) (p (H x))<δ) ∧
      ∀ x, dist (q (K.symm x)) (q (H.symm x))<η := by
  have hHF : IsCompact (H '' F) := hF.image H.continuous
  have hHFc : IsConnected (H '' F)ᶜ := by
    rw [← H.image_compl]
    exact hFc.image H H.continuous.continuousOn
  obtain ⟨T,_B,_hB,_hfix,hpbound,hqbound,hnew⟩ := exists_controlled_component_shrink
    hsard hsch hHF hHFc p (q ∘ H.symm) hp (hq.comp H.symm.continuous)
    hδ hη hε hsmall (component_constant_transport H q hconstant)
  refine ⟨H.trans T,?_,?_,?_⟩
  · have he : (H.trans T) '' F = T '' (H '' F) := by
      rw [image_image]
      rfl
    change ∀ x ∈ (H.trans T) '' F,
      ∀ y ∈ connectedComponentIn ((H.trans T) '' F) x, dist (p y) (p x)<ε
    rw [he]
    exact componentImageSmall_of_shrink p T hnew
  · intro x
    exact hpbound (H x)
  · intro x
    exact hqbound x
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.RecursiveComponentShrink
section
namespace OMA
open Set Function
noncomputable section
namespace S_arxiv_2603_15098
def componentShrinkRadius (n : ℕ) : ℝ := (1/2)^n
lemma componentShrinkRadius_pos (n : ℕ) : 0<componentShrinkRadius n := by
  unfold componentShrinkRadius
  positivity
lemma exists_recursive_component_shrink
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    {Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {F : Set ℂ} (hF : IsCompact F) (hFc : IsConnected Fᶜ)
    (p : ℂ → Y) (q : ℂ → Z) (hp : Continuous p) (hq : Continuous q)
    (hconstant : ∀ x ∈ F, ∀ y ∈ connectedComponentIn F x, q y=q x) :
    ∃ H : ℕ → (ℂ ≃ₜ ℂ),
      (∀ n, ComponentImageSmall F p (H n) (componentShrinkRadius n)) ∧
      (∀ n x, dist (p (H (n+1) x)) (p (H n x))<2*componentShrinkRadius n) ∧
      ∀ n x, dist (q ((H (n+1)).symm x)) (q ((H n).symm x))<componentShrinkRadius n := by
  let Stage (n : ℕ) := {H : ℂ ≃ₜ ℂ // ComponentImageSmall F p H (componentShrinkRadius n)}
  have hstep (n : ℕ) (H : Stage n) : ∃ K : Stage (n+1),
      (∀ x, dist (p (K.val x)) (p (H.val x))<2*componentShrinkRadius n) ∧
      ∀ x, dist (q (K.val.symm x)) (q (H.val.symm x))<componentShrinkRadius n := by
    have hsmall : ComponentImageSmall F p H.val ((2*componentShrinkRadius n)/2) := by
      have he : (2*componentShrinkRadius n)/2=componentShrinkRadius n := by ring
      rw [he]
      exact H.property
    obtain ⟨K,hK,hpK,hqK⟩ := exists_next_component_shrinker hsard hsch hF hFc p q hp hq
      hconstant H.val (mul_pos (by norm_num) (componentShrinkRadius_pos n))
      (componentShrinkRadius_pos n) (componentShrinkRadius_pos (n+1)) hsmall
    exact ⟨⟨K,hK⟩,hpK,hqK⟩
  choose next hnext using hstep
  obtain ⟨H0,h0⟩ := exists_initial_component_shrinker hsard hsch hF hFc p hp
    (componentShrinkRadius_pos 0)
  let stage : (n : ℕ) → Stage n := Nat.rec ⟨H0,h0⟩ (fun n H => next n H)
  refine ⟨fun n => (stage n).val,fun n => (stage n).property,?_,?_⟩
  · intro n x
    exact (hnext n (stage n)).1 x
  · intro n x
    exact (hnext n (stage n)).2 x
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.ClosedRelationQuotient
section
namespace OMA
open Set Topology
noncomputable section
namespace S_arxiv_2603_15098
lemma quotientMk_isClosedMap_of_closed_relation
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (r : Setoid X) (hr : IsClosed {p : X × X | r p.1 p.2}) :
    IsClosedMap (Quotient.mk' : X → Quotient r) := by
  intro C hC
  apply isQuotientMap_quotient_mk'.isClosed_preimage.mp
  have hs : IsClosed {p : X × X | r p.1 p.2 ∧ p.2 ∈ C} :=
    hr.inter (hC.preimage continuous_snd)
  have hi := continuous_fst.isClosedMap _ hs
  convert hi using 1
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    exact ⟨(x,y), ⟨r.symm (Quotient.exact he), hy⟩, rfl⟩
  · rintro ⟨⟨a,b⟩, ⟨hab,hb⟩, rfl⟩
    exact ⟨b, hb, Quotient.sound (r.symm hab)⟩
lemma quotientMk_fiber_isClosed_of_closed_relation
    {X : Type*} [TopologicalSpace X]
    (r : Setoid X) (hr : IsClosed {p : X × X | r p.1 p.2})
    (a : Quotient r) : IsClosed ((Quotient.mk' : X → Quotient r) ⁻¹' {a}) := by
  induction a using Quotient.inductionOn with
  | h x =>
    convert hr.preimage (continuous_id.prodMk (continuous_const (y := x))) using 1
    ext y
    change (Quotient.mk' y = Quotient.mk' x) ↔ r y x
    exact Quotient.eq'
lemma quotient_t2Space_of_closed_relation
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (r : Setoid X) (hr : IsClosed {p : X × X | r p.1 p.2}) :
    T2Space (Quotient r) := by
  let q : X → Quotient r := Quotient.mk'
  have hq : IsClosedMap q := quotientMk_isClosedMap_of_closed_relation r hr
  refine ⟨fun a b hab => ?_⟩
  have hd : Disjoint (q ⁻¹' {a}) (q ⁻¹' {b}) := by
    apply Set.disjoint_left.mpr
    intro x ha hb
    exact hab (ha.symm.trans hb)
  obtain ⟨U,V,hU,hV,haU,hbV,hUV⟩ := normal_separation
    (quotientMk_fiber_isClosed_of_closed_relation r hr a)
    (quotientMk_fiber_isClosed_of_closed_relation r hr b) hd
  refine ⟨(q '' Uᶜ)ᶜ, (q '' Vᶜ)ᶜ, (hq _ hU.isClosed_compl).isOpen_compl,
    (hq _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨x,hx,he⟩
    exact hx (haU he)
  · rintro ⟨x,hx,he⟩
    exact hx (hbV he)
  · apply Set.disjoint_left.mpr
    intro z hzU hzV
    obtain ⟨x,rfl⟩ := Quotient.mk'_surjective z
    have hxU : x ∈ U := by
      by_contra hx
      exact hzU ⟨x,hx,rfl⟩
    have hxV : x ∈ V := by
      by_contra hx
      exact hzV ⟨x,hx,rfl⟩
    exact Set.disjoint_left.mp hUV hxU hxV
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.ClosedMapSecondCountable
section
namespace OMA
open Set Topology TopologicalSpace
noncomputable section
namespace S_arxiv_2603_15098
lemma secondCountable_of_closed_surjection_compact_fibers
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology X] (f : X → Y) (hc : Continuous f)
    (hclosed : IsClosedMap f) (hsurj : Function.Surjective f)
    (hfib : ∀ y, IsCompact (f ⁻¹' {y})) : SecondCountableTopology Y := by
  classical
  let B := countableBasis X
  let J := {b : Set X // b ∈ B}
  have : Countable J := (countable_countableBasis X).to_subtype
  let V (t : Finset J) : Set X := ⋃ b ∈ t, (b : Set X)
  have hV (t : Finset J) : IsOpen (V t) :=
    isOpen_biUnion fun b _ => (isBasis_countableBasis X).isOpen b.property
  let W (t : Finset J) : Set Y := (f '' (V t)ᶜ)ᶜ
  have hW (t : Finset J) : IsOpen (W t) := (hclosed _ (hV t).isClosed_compl).isOpen_compl
  have hbase : IsTopologicalBasis (range W) := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro U ⟨t,rfl⟩
      exact hW t
    · intro y U hy hU
      let C (b : J) : Set X := if (b : Set X) ⊆ f ⁻¹' U then b else ∅
      have hC (b : J) : IsOpen (C b) := by
        dsimp only [C]
        split_ifs
        · exact (isBasis_countableBasis X).isOpen b.property
        · exact isOpen_empty
      have hcover : f ⁻¹' {y} ⊆ ⋃ b, C b := by
        intro x hx
        have hxU : x ∈ f ⁻¹' U := by
          change f x = y at hx
          change f x ∈ U
          rw [hx]
          exact hy
        obtain ⟨b,hb,hxb,hbU⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
          hxU (hU.preimage hc)
        exact mem_iUnion.mpr ⟨⟨b,hb⟩, by simpa only [C, if_pos hbU] using hxb⟩
      obtain ⟨t,ht⟩ := (hfib y).elim_finite_subcover C hC hcover
      let t' := t.filter (fun b : J => (b : Set X) ⊆ f ⁻¹' U)
      have hCV : f ⁻¹' {y} ⊆ V t' := by
        intro x hx
        obtain ⟨b,hbt,hxb⟩ := mem_iUnion₂.mp (ht hx)
        have hbU : (b : Set X) ⊆ f ⁻¹' U := by
          by_contra hn
          simp only [C, if_neg hn, mem_empty_iff_false] at hxb
        apply mem_iUnion₂.mpr
        exact ⟨b, Finset.mem_filter.mpr ⟨hbt,hbU⟩, by simpa only [C, if_pos hbU] using hxb⟩
      have hVU : V t' ⊆ f ⁻¹' U := by
        intro x hx
        obtain ⟨b,hbt,hxb⟩ := mem_iUnion₂.mp hx
        exact (Finset.mem_filter.mp hbt).2 hxb
      refine ⟨W t', mem_range_self _, ?_, ?_⟩
      · rintro ⟨x,hx,hxy⟩
        exact hx (hCV hxy)
      · intro z hz
        obtain ⟨x,rfl⟩ := hsurj z
        apply hVU
        by_contra hx
        exact hz ⟨x,hx,rfl⟩
  exact hbase.secondCountableTopology (countable_range W)
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.ComponentQuotientModel
section
namespace OMA
open Set Topology TopologicalSpace
noncomputable section
namespace S_arxiv_2603_15098
abbrev ComponentQuotient (G : Set Sphere) := Quotient (componentSetoid G)
def componentProjection (G : Set Sphere) : Sphere → ComponentQuotient G := @Quotient.mk' Sphere (componentSetoid G)
lemma componentProjection_continuous (G : Set Sphere) : Continuous (componentProjection G) :=
  continuous_quotient_mk' (s := componentSetoid G)
lemma componentProjection_surjective (G : Set Sphere) : Function.Surjective (componentProjection G) :=
  @Quotient.mk'_surjective Sphere (componentSetoid G)
lemma componentProjection_eq (G : Set Sphere) (x y : Sphere) :
    componentProjection G x = componentProjection G y ↔
      x=y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x) := Quotient.eq'
lemma componentProjection_closed {G : Set Sphere} (hG : IsOpen G) :
    IsClosedMap (componentProjection G) :=
  quotientMk_isClosedMap_of_closed_relation (componentSetoid G)
    (isClosed_componentCollapseRelation hG.isClosed_compl)
lemma componentQuotient_t2 {G : Set Sphere} (hG : IsOpen G) : T2Space (ComponentQuotient G) :=
  quotient_t2Space_of_closed_relation (componentSetoid G)
    (isClosed_componentCollapseRelation hG.isClosed_compl)
lemma componentQuotient_secondCountable {G : Set Sphere} (hG : IsOpen G) :
    SecondCountableTopology (ComponentQuotient G) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let e : Sphere ≃ₜ S := onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) (by simp)
  let : SecondCountableTopology Sphere := e.isEmbedding.secondCountableTopology
  apply secondCountable_of_closed_surjection_compact_fibers (componentProjection G)
    (componentProjection_continuous G) (componentProjection_closed hG) (componentProjection_surjective G)
  intro y
  exact (quotientMk_fiber_isClosed_of_closed_relation (componentSetoid G)
    (isClosed_componentCollapseRelation hG.isClosed_compl) y).isCompact
lemma componentQuotient_metrizable {G : Set Sphere} (hG : IsOpen G) :
    MetrizableSpace (ComponentQuotient G) := by
  let := componentQuotient_t2 hG
  let := componentQuotient_secondCountable hG
  infer_instance
lemma componentQuotient_locallyConnected (G : Set Sphere) :
    LocallyConnectedSpace (ComponentQuotient G) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let : LocallyConnectedSpace S :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  let e : Sphere ≃ₜ S := onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) (by simp)
  let : LocallyConnectedSpace Sphere := e.locallyConnectedSpace
  exact isQuotientMap_quotient_mk'.isCoinducing.locallyConnectedSpace
lemma componentQuotient_domain_model {G : Set Sphere} (hG : IsOpen G) :
    IsOpen (componentProjection G '' G) ∧
    (∃ e : G ≃ₜ (componentProjection G '' G),
      ∀ x, (e x).val=componentProjection G x.val) ∧
    IsTotallyDisconnected (componentProjection G '' G)ᶜ := by
  obtain ⟨ho,he⟩ := homeomorph_of_component_collapse G hG (componentProjection G)
    (componentProjection_continuous G) (componentProjection_closed hG)
    (componentProjection_surjective G) (componentProjection_eq G)
  exact ⟨ho, he, totallyDisconnected_of_component_collapse G hG (componentProjection G)
    (componentProjection_continuous G) (componentProjection_closed hG)
    (componentProjection_surjective G) (componentProjection_eq G)⟩
lemma componentQuotient_connected_fibers (G : Set Sphere) :
    ∀ y, IsConnected (componentProjection G ⁻¹' {y}) :=
  connected_fibers_of_component_collapse G (componentProjection G)
    (componentProjection_surjective G) (componentProjection_eq G)
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.FiniteComponentProjection
section
namespace OMA
open Set Function
open scoped Topology OnePoint
noncomputable section
namespace S_arxiv_2603_15098
lemma finite_complement_image {G : Set Sphere} (hi : ∞ ∈ G) :
    ((↑) : ℂ → Sphere) '' (((↑) : ℂ → Sphere) ⁻¹' Gᶜ) = Gᶜ := by
  apply image_preimage_eq_of_subset
  intro x hx
  cases x using OnePoint.rec with
  | infty => exact (hx hi).elim
  | coe z => exact ⟨z,rfl⟩
lemma finite_complement_connected {G : Set Sphere}
    (hG : IsOpen G) (hc : IsConnected G) (hi : ∞ ∈ G) :
    IsConnected ((((↑) : ℂ → Sphere) ⁻¹' Gᶜ)ᶜ) := by
  obtain ⟨hp,hu⟩ := finite_part_connected_unbounded hc.isPreconnected
    (hG.interior_eq.symm ▸ hi)
  have hn : (((↑) : ℂ → Sphere) ⁻¹' G).Nonempty := by
    by_contra h
    exact hu (Set.not_nonempty_iff_eq_empty.mp h ▸ Bornology.isBounded_empty)
  simpa only [preimage_compl,compl_compl] using (show IsConnected (((↑) : ℂ → Sphere) ⁻¹' G) from ⟨hn,hp⟩)
lemma finite_componentProjection_constant {G : Set Sphere}
    (x : ℂ) (hx : (x : Sphere) ∈ Gᶜ) {y : ℂ}
    (hy : y ∈ connectedComponentIn (((↑) : ℂ → Sphere) ⁻¹' Gᶜ) x) :
    componentProjection G (y : Sphere)=componentProjection G (x : Sphere) := by
  apply Eq.symm
  apply (componentProjection_eq G _ _).mpr
  refine Or.inr ⟨hx,?_⟩
  exact connectedComponentIn_mono _ (image_preimage_subset _ _)
    ((OnePoint.continuous_coe (X := ℂ)).continuousOn.image_connectedComponentIn_subset
      (s := ((↑) : ℂ → Sphere) ⁻¹' Gᶜ) hx
      (mem_image_of_mem _ hy))
lemma finite_component_membership {G : Set Sphere} (hi : ∞ ∈ G)
    {x y : ℂ} (hx : (x : Sphere) ∈ Gᶜ)
    (hy : (y : Sphere) ∈ connectedComponentIn Gᶜ (x : Sphere)) :
    y ∈ connectedComponentIn (((↑) : ℂ → Sphere) ⁻¹' Gᶜ) x := by
  have he := embedding_image_componentIn (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding
    (F := ((↑) : ℂ → Sphere) ⁻¹' Gᶜ) hx
  rw [finite_complement_image hi] at he
  rw [← he] at hy
  obtain ⟨z,hz,hzy⟩ := hy
  exact OnePoint.coe_injective hzy ▸ hz
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.SphereLevels
section
namespace OMA
open Set Metric MeasureTheory
open scoped ENNReal
namespace S_arxiv_2603_15098
noncomputable def roundSphereEquiv :
    Sphere ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) (by simp)
noncomputable abbrev sphereMetric : MetricSpace Sphere :=
  roundSphereEquiv.isEmbedding.comapMetricSpace roundSphereEquiv
end S_arxiv_2603_15098
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.ComponentShrinkingSequence
section
namespace OMA
open Set Function
open scoped Topology OnePoint
noncomputable section
namespace S_arxiv_2603_15098
noncomputable local instance : MetricSpace Sphere := sphereMetric
lemma exists_sphere_component_shrink
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    {G : Set Sphere} (hG : IsOpen G) (hc : IsConnected G) (hi : ∞ ∈ G)
    {Z : Type*} [PseudoMetricSpace Z] (q : Sphere → Z) (hq : Continuous q)
    (hconstant : ∀ x ∈ Gᶜ, ∀ y ∈ connectedComponentIn Gᶜ x, q y=q x) :
    ∃ H : ℕ → (Sphere ≃ₜ Sphere),
      (∀ n, ∀ x ∈ Gᶜ, ∀ y ∈ connectedComponentIn Gᶜ x,
        dist (H n x) (H n y)<componentShrinkRadius n) ∧
      (∀ n x, dist (H (n+1) x) (H n x)<2*componentShrinkRadius n) ∧
      ∀ n x, dist (q ((H (n+1)).symm x)) (q ((H n).symm x))<componentShrinkRadius n := by
  let F := ((↑) : ℂ → Sphere) ⁻¹' Gᶜ
  have hF : IsCompact F := isCompact_finite_preimage hG.isClosed_compl (not_not.mpr hi)
  have hFc : IsConnected Fᶜ := finite_complement_connected hG hc hi
  have hconst : ∀ x ∈ F, ∀ y ∈ connectedComponentIn F x,
      q (y : Sphere)=q (x : Sphere) := by
    intro x hx y hy
    apply hconstant (x : Sphere) hx (y : Sphere)
    exact connectedComponentIn_mono _ (image_preimage_subset _ _)
      ((OnePoint.continuous_coe (X := ℂ)).continuousOn.image_connectedComponentIn_subset
        (s := F) hx (mem_image_of_mem _ hy))
  obtain ⟨H,hsmall,hforward,hinverse⟩ := exists_recursive_component_shrink
    hsard hsch hF hFc ((↑) : ℂ → Sphere) (fun z : ℂ => q (z : Sphere))
    OnePoint.continuous_coe (hq.comp OnePoint.continuous_coe) hconst
  refine ⟨fun n => (H n).onePointCongr,?_,?_,?_⟩
  · intro n x hx y hy
    have hyG := connectedComponentIn_subset _ _ hy
    cases x using OnePoint.rec with
    | infty => exact (hx hi).elim
    | coe a =>
      cases y using OnePoint.rec with
      | infty => exact (hyG hi).elim
      | coe b =>
        have hab := finite_component_membership hi hx hy
        have hm : H n b ∈ connectedComponentIn ((H n) '' F) (H n a) := by
          rw [← homeomorph_image_componentIn (H n) hx]
          exact mem_image_of_mem _ hab
        have hb := hsmall n (H n a) (mem_image_of_mem _ hx) (H n b) hm
        change dist ((H n a : ℂ) : Sphere) ((H n b : ℂ) : Sphere)<_
        rwa [dist_comm] at hb
  · intro n x
    cases x using OnePoint.rec with
    | infty => simpa using mul_pos (by norm_num : (0:ℝ)<2) (componentShrinkRadius_pos n)
    | coe a => exact hforward n a
  · intro n x
    cases x using OnePoint.rec with
    | infty => simpa using componentShrinkRadius_pos n
    | coe a => exact hinverse n a
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Uniformization.GeometricUniformLimit
section
namespace OMA
open Set Function Filter
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
lemma exists_uniformLimit_of_geometric_steps
    {X Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    (f : ℕ → X → Y) (C : ℝ)
    (hstep : ∀ n x, dist (f n x) (f (n+1) x) ≤ C*componentShrinkRadius n) :
    ∃ g : X → Y, TendstoUniformly f g atTop ∧
      ∀ n x, dist (f n x) (g x) ≤ 2*C*componentShrinkRadius n := by
  have hp (x : X) : ∃ y : Y, Tendsto (fun n => f n x) atTop (𝓝 y) := by
    apply cauchySeq_tendsto_of_complete
    exact cauchySeq_of_le_geometric (1/2 : ℝ) C (by norm_num) (fun n => hstep n x)
  choose g hg using hp
  have hbound (n : ℕ) (x : X) : dist (f n x) (g x) ≤ 2*C*componentShrinkRadius n := by
    have h := dist_le_of_le_geometric_of_tendsto (1/2 : ℝ) C (by norm_num)
      (fun n => hstep n x) (hg x) n
    convert h using 1
    dsimp only [componentShrinkRadius]
    ring
  have ht : Tendsto (fun n => 2*C*componentShrinkRadius n) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ)≤1/2) (by norm_num : (1/2 : ℝ)<1)).const_mul (2*C)
    simpa only [mul_zero,componentShrinkRadius] using h
  refine ⟨g,?_,hbound⟩
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  intro x
  rw [dist_comm]
  exact (hbound n x).trans_lt hn
lemma exists_continuous_uniformLimit_of_geometric_steps
    {X Y : Type*} [TopologicalSpace X] [MetricSpace Y] [CompleteSpace Y]
    (f : ℕ → X → Y) (hf : ∀ n, Continuous (f n)) (C : ℝ)
    (hstep : ∀ n x, dist (f n x) (f (n+1) x) ≤ C*componentShrinkRadius n) :
    ∃ g : C(X,Y), TendstoUniformly f g atTop ∧
      ∀ n x, dist (f n x) (g x) ≤ 2*C*componentShrinkRadius n := by
  obtain ⟨g,hg,hbound⟩ := exists_uniformLimit_of_geometric_steps f C hstep
  exact ⟨⟨g,hg.continuous (Eventually.of_forall hf).frequently⟩,hg,hbound⟩
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Uniformization.UniformLimitFibers
section
namespace OMA
open Set Function Filter
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
lemma surjective_uniform_limit {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [MetricSpace Y]
    {f : X → Y} (hf : Continuous f) (F : ℕ → X → Y)
    (hF : ∀ n, Surjective (F n)) (hlim : TendstoUniformly F f atTop) :
    Surjective f := by
  intro y
  have hy : y ∈ closure (range f) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨n,hn⟩ := (Metric.tendstoUniformly_iff.mp hlim ε hε).exists
    obtain ⟨x,hx⟩ := hF n y
    exact ⟨f x,mem_range_self x,by simpa only [hx,dist_comm] using hn x⟩
  rw [(isCompact_range hf).isClosed.closure_eq] at hy
  exact hy
lemma uniform_limit_inverse_observation {X Y Z : Type*}
    [TopologicalSpace X] [MetricSpace Y] [MetricSpace Z]
    (H : ℕ → (X ≃ₜ Y)) (q : X → Z)
    {f : X → Y} {g : Y → Z}
    (hg : Continuous g)
    (hf : TendstoUniformly (fun n => H n) f atTop)
    (hginv : TendstoUniformly (fun n y => q ((H n).symm y)) g atTop) :
    ∀ x, g (f x)=q x := by
  intro x
  have h := hginv.tendsto_comp hg.continuousAt (hf.tendsto_at x)
  simp only [Homeomorph.symm_apply_apply] at h
  exact tendsto_nhds_unique h tendsto_const_nhds
lemma uniform_limit_eq_of_shrinking_distance {X Y : Type*} [MetricSpace Y]
    {F : ℕ → X → Y} {f : X → Y} (hf : TendstoUniformly F f atTop)
    {x y : X} (hsmall : ∀ n, dist (F n x) (F n y)≤componentShrinkRadius n) :
    f x=f y := by
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  apply le_of_tendsto_of_tendsto ((hf.tendsto_at x).dist (hf.tendsto_at y))
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1/2:ℝ)<1))
  exact Eventually.of_forall hsmall
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.ComponentSphereRealization
section
namespace OMA
open Set Function Filter TopologicalSpace
open scoped Topology OnePoint
noncomputable section
namespace S_arxiv_2603_15098
noncomputable local instance : MetricSpace Sphere := sphereMetric
lemma componentSphereQuotient_of_shrinking
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    {G : Set Sphere} (hG : IsOpen G) (hc : IsConnected G) (hi : ∞ ∈ G) :
    ∃ π : Sphere → Sphere, Continuous π ∧ IsClosedMap π ∧ Surjective π ∧
      (∀ x y, π x=π y ↔ x=y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x)) ∧
      IsTotallyDisconnected (π '' G)ᶜ := by
  let : MetrizableSpace (ComponentQuotient G) := componentQuotient_metrizable hG
  let : MetricSpace (ComponentQuotient G) := metrizableSpaceMetric (ComponentQuotient G)
  let q := componentProjection G
  have hq : Continuous q := componentProjection_continuous G
  have hconstant : ∀ x ∈ Gᶜ, ∀ y ∈ connectedComponentIn Gᶜ x, q y=q x := by
    intro x hx y hy
    exact ((componentProjection_eq G x y).mpr (Or.inr ⟨hx,hy⟩)).symm
  obtain ⟨H,hsmall,hforward,hinverse⟩ :=
    exists_sphere_component_shrink hsard hsch hG hc hi q hq hconstant
  obtain ⟨f,hf,_⟩ := exists_continuous_uniformLimit_of_geometric_steps
    (fun n => (H n : Sphere → Sphere)) (fun n => (H n).continuous) 2 (by
      intro n x
      rw [dist_comm]
      exact (hforward n x).le)
  obtain ⟨g,hg,_⟩ := exists_continuous_uniformLimit_of_geometric_steps
    (fun n x => q ((H n).symm x)) (fun n => hq.comp (H n).symm.continuous) 1 (by
      intro n x
      rw [dist_comm,one_mul]
      exact (hinverse n x).le)
  have hgf : ∀ x, g (f x)=q x :=
    uniform_limit_inverse_observation H q g.continuous hf hg
  have hsurj : Surjective f := surjective_uniform_limit f.continuous
    (fun n => (H n : Sphere → Sphere)) (fun n => (H n).surjective) hf
  have hr : ∀ x y, f x=f y ↔ x=y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x) := by
    intro x y
    constructor
    · intro h
      apply (componentProjection_eq G x y).mp
      change q x=q y
      rw [← hgf x,← hgf y,h]
    · rintro (rfl | ⟨hx,hy⟩)
      · rfl
      · exact uniform_limit_eq_of_shrinking_distance hf (fun n => (hsmall n x hx y hy).le)
  exact ⟨f,f.continuous,f.continuous.isClosedMap,hsurj,hr,
    totallyDisconnected_of_component_collapse G hG f f.continuous
      f.continuous.isClosedMap hsurj hr⟩
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Uniformization.Conformal
section
namespace OMA
noncomputable section
open Set
open scoped OnePoint
namespace S_arxiv_2603_15098
theorem sphereInv_involutive : Function.Involutive sphereInv := by
  intro p
  cases p using OnePoint.rec with
  | infty => simp [sphereInv]
  | coe z =>
    by_cases hz : z = 0
    · subst z
      simp [sphereInv]
    · simp [sphereInv, hz, inv_ne_zero hz]
@[simp] theorem sphereInv_sphereInv (p : Sphere) : sphereInv (sphereInv p) = p :=
  sphereInv_involutive p
theorem chart_chartSymm (p : Sphere) (z : ℂ) :
    chart p (chartSymm p z) = z := by
  by_cases hp : p = ∞
  · simp [chart, chartSymm, hp, finiteCoord]
  · simp [chart, chartSymm, hp, finiteCoord]
theorem isConformalAt_id (p : Sphere) : IsConformalAt id p := by
  refine ⟨continuousAt_id, 1, one_ne_zero, ?_⟩
  have he : (fun z => chart (id p) (id (chartSymm p z))) = id := funext (chart_chartSymm p)
  rw [he]
  exact hasDerivAt_id _
theorem isConformalEquivalence_id (U : Set Sphere) :
    IsConformalEquivalence id U U := by
  refine ⟨fun p _ => isConformalAt_id p, fun _ h => h, id,
    fun p _ => isConformalAt_id p, fun _ h => h, ?_, ?_⟩
  · intro z _
    rfl
  · intro z _
    rfl
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Geometry.Cannon.Conformal.Sphere
section
namespace OMA
noncomputable section
open Set Filter Topology
open scoped OnePoint
namespace CannonMobius
open S_arxiv_2603_15098
@[simp] lemma inv_infty : sphereInv ∞=((0:ℂ):Sphere) := rfl
@[simp] lemma inv_zero : sphereInv ((0:ℂ):Sphere)=∞ := by simp [sphereInv]
lemma inv_coe {z : ℂ} (hz : z ≠ 0) : sphereInv (z:Sphere)=(z⁻¹:ℂ) := by simp [sphereInv,hz]
lemma inv_involutive : Function.Involutive sphereInv := by
  intro p
  induction p using OnePoint.rec with
  | infty => simp
  | coe z =>
    by_cases hz : z=0
    · simp [hz]
    · rw [inv_coe hz,inv_coe (inv_ne_zero hz),inv_inv]
lemma continuous_inv : Continuous sphereInv := by
  rw [OnePoint.continuous_iff]
  constructor
  · have ht : Tendsto (fun z : ℂ => ((z⁻¹:ℂ):Sphere)) (coclosedCompact ℂ)
        (𝓝 ((0:ℂ):Sphere)) := by
      apply OnePoint.continuous_coe.continuousAt.tendsto.comp
      simpa only [coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact] using
        (tendsto_inv₀_cobounded : Tendsto Inv.inv (Bornology.cobounded ℂ) (𝓝 (0:ℂ)))
    apply ht.congr'
    have hn : ∀ᶠ z : ℂ in coclosedCompact ℂ, z ≠ 0 := by
      rw [coclosedCompact_eq_cocompact]
      exact isCompact_singleton.compl_mem_cocompact
    filter_upwards [hn] with z hz
    exact (inv_coe hz).symm
  · apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z=0
    · subst z
      have ht : Tendsto (fun z : ℂ => ((z⁻¹:ℂ):Sphere)) (𝓝[≠] (0:ℂ)) (𝓝 ∞) := by
        apply OnePoint.tendsto_coe_infty.comp
        simpa only [coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact] using
          (tendsto_inv₀_nhdsNE_zero : Tendsto Inv.inv (𝓝[≠] (0:ℂ)) (Bornology.cobounded ℂ))
      have hcon : Tendsto (fun z : ℂ => sphereInv (z:Sphere)) (𝓝[≠] (0:ℂ)) (𝓝 ∞) := ht.congr'
        (Filter.Eventually.mono self_mem_nhdsWithin (fun z hz => (inv_coe hz).symm))
      have hw : ContinuousWithinAt (fun z : ℂ => sphereInv (z:Sphere)) (univ \ {0}) 0 := by
        simpa only [ContinuousWithinAt,compl_eq_univ_sdiff,inv_zero] using hcon
      exact (continuousWithinAt_univ _ _).mp (continuousWithinAt_sdiff_self.mp hw)
    · apply (OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)).congr_of_eventuallyEq
      filter_upwards [eventually_ne_nhds hz] with w hw
      exact inv_coe hw
def inversion : Sphere ≃ₜ Sphere where
  toFun := sphereInv
  invFun := sphereInv
  left_inv := inv_involutive
  right_inv := inv_involutive
  continuous_toFun := continuous_inv
  continuous_invFun := continuous_inv
@[simp] lemma coordinate_coe (z : ℂ) : finiteCoord (z:Sphere)=z := rfl
@[simp] lemma coordinate_infty : finiteCoord ∞=0 := rfl
lemma coe_coordinate {p : Sphere} (hp : p ≠ ∞) : (finiteCoord p:Sphere)=p := by
  induction p using OnePoint.rec with
  | infty => exact (hp rfl).elim
  | coe z => rfl
@[simp] lemma coordinate_inv_coe (z : ℂ) : finiteCoord (sphereInv (z:Sphere))=z⁻¹ := by
  by_cases hz : z=0
  · simp [hz]
  · rw [inv_coe hz,coordinate_coe]
end CannonMobius
end
end OMA
end

-- OAI.Analysis.CircleDomains.Uniformization.ConformalComposition
section
namespace OMA
open Set Filter Classical
open scoped Topology OnePoint
noncomputable section
namespace S_arxiv_2603_15098
def chartTransform (p : Sphere) : Sphere ≃ₜ Sphere :=
  if p = ∞ then CannonMobius.inversion else Homeomorph.refl _
theorem chartTransform_involutive (p : Sphere) : Function.Involutive (chartTransform p) := by
  by_cases hp : p = ∞
  · rw [chartTransform, if_pos hp]
    change Function.Involutive sphereInv
    exact CannonMobius.inv_involutive
  · simp only [chartTransform, if_neg hp, Homeomorph.refl_apply]
    exact fun _ => rfl
theorem chart_eq_coordinate_transform (p q : Sphere) :
    chart p q = finiteCoord (chartTransform p q) := by
  unfold chart chartTransform
  split_ifs <;> rfl
theorem chartSymm_eq_transform (p : Sphere) (z : ℂ) :
    chartSymm p z = chartTransform p (z : Sphere) := by
  unfold chartSymm chartTransform
  split_ifs <;> rfl
theorem chartTransform_center_ne_infty (p : Sphere) : chartTransform p p ≠ ∞ := by
  by_cases hp : p = ∞
  · subst p
    rw [chartTransform, if_pos rfl]
    change sphereInv ∞ ≠ ∞
    exact OnePoint.coe_ne_infty 0
  · rw [chartTransform, if_neg hp]
    exact hp
theorem chartSymm_chart_of_ne (p q : Sphere) (hq : chartTransform p q ≠ ∞) :
    chartSymm p (chart p q) = q := by
  rw [chartSymm_eq_transform, chart_eq_coordinate_transform, CannonMobius.coe_coordinate hq]
  exact chartTransform_involutive p q
theorem chartSymm_chart_self (p : Sphere) : chartSymm p (chart p p) = p :=
  chartSymm_chart_of_ne p p (chartTransform_center_ne_infty p)
theorem continuous_chartSymm (p : Sphere) : Continuous (chartSymm p) := by
  have heq : chartSymm p = fun z : ℂ => chartTransform p (z : Sphere) :=
    funext (chartSymm_eq_transform p)
  rw [heq]
  exact (chartTransform p).continuous.comp OnePoint.continuous_coe
theorem eventually_chartSymm_chart (p : Sphere) :
    ∀ᶠ q in 𝓝 p, chartSymm p (chart p q) = q := by
  have hn : ∀ᶠ q in 𝓝 p, chartTransform p q ≠ ∞ :=
    ((chartTransform p).continuous.continuousAt).eventually
      (isOpen_compl_singleton.mem_nhds (chartTransform_center_ne_infty p))
  exact hn.mono (fun q hq => chartSymm_chart_of_ne p q hq)
theorem IsConformalAt.comp {f g : Sphere → Sphere} {p : Sphere}
    (hg : IsConformalAt g (f p)) (hf : IsConformalAt f p) : IsConformalAt (g ∘ f) p := by
  obtain ⟨hfc, df, hdf, hfder⟩ := hf
  obtain ⟨hgc, dg, hdg, hgder⟩ := hg
  refine ⟨hgc.comp hfc, dg * df, mul_ne_zero hdg hdf, ?_⟩
  have hx : chart (f p) (f (chartSymm p (chart p p))) = chart (f p) (f p) := by
    rw [chartSymm_chart_self]
  have hgder' : HasDerivAt
      (fun z => chart (g (f p)) (g (chartSymm (f p) z))) dg
      (chart (f p) (f (chartSymm p (chart p p)))) := hx.symm ▸ hgder
  have hd := hgder'.comp (chart p p) hfder
  have hcont : Tendsto (fun z => f (chartSymm p z)) (𝓝 (chart p p)) (𝓝 (f p)) := by
    have hfc' : ContinuousAt f (chartSymm p (chart p p)) := by
      rw [chartSymm_chart_self]
      exact hfc
    have hc := hfc'.comp (continuous_chartSymm p).continuousAt
    simpa only [Function.comp_def, chartSymm_chart_self] using hc.tendsto
  have he := hcont.eventually (eventually_chartSymm_chart (f p))
  apply hd.congr_of_eventuallyEq
  filter_upwards [he] with z hz
  change chart (g (f p)) (g (f (chartSymm p z))) =
    chart (g (f p)) (g (chartSymm (f p) (chart (f p) (f (chartSymm p z)))))
  rw [hz]
theorem IsConformalOn.comp {f g : Sphere → Sphere} {U V : Set Sphere}
    (hg : IsConformalOn g V) (hf : IsConformalOn f U) (hUV : MapsTo f U V) :
    IsConformalOn (g ∘ f) U :=
  fun p hp => (hg (f p) (hUV hp)).comp (hf p hp)
theorem IsConformalEquivalence.trans
    {f g : Sphere → Sphere} {U V W : Set Sphere}
    (hf : IsConformalEquivalence f U V) (hg : IsConformalEquivalence g V W) :
    IsConformalEquivalence (g ∘ f) U W := by
  obtain ⟨hfc, hfUV, fi, hfic, hfiVU, hfleft, hfright⟩ := hf
  obtain ⟨hgc, hgVW, gi, hgic, hgiWV, hgleft, hgright⟩ := hg
  refine ⟨hgc.comp hfc hfUV, hgVW.comp hfUV, fi ∘ gi,
    hfic.comp hgic hgiWV, hfiVU.comp hgiWV, ?_, ?_⟩
  · intro z hz
    simp only [Function.comp_apply, hgleft (f z) (hfUV hz), hfleft z hz]
  · intro w hw
    simp only [Function.comp_apply, hfright (gi w) (hgiWV hw), hgright w hw]
theorem IsConformalEquivalence.symm_exists
    {f : Sphere → Sphere} {U V : Set Sphere} (hf : IsConformalEquivalence f U V) :
    ∃ g : Sphere → Sphere, IsConformalEquivalence g V U := by
  obtain ⟨hfc, hfUV, g, hgc, hgVU, hleft, hright⟩ := hf
  exact ⟨g, hgc, hgVU, f, hfc, hfUV, hright, hleft⟩
theorem IsConformalEquivalence.bijOn
    {f : Sphere → Sphere} {U V : Set Sphere} (hf : IsConformalEquivalence f U V) :
    BijOn f U V := by
  obtain ⟨_, hmap, g, _, hgmap, hleft, hright⟩ := hf
  refine ⟨hmap, ?_, ?_⟩
  · intro x hx y hy hxy
    calc
      x = g (f x) := (hleft x hx).symm
      _ = g (f y) := congrArg g hxy
      _ = y := hleft y hy
  · intro y hy
    exact ⟨g y, hgmap hy, hright y hy⟩
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Modulus.MobiusNormalization
section
namespace OMA
open Set Filter Function
open scoped Topology OnePoint
noncomputable section
namespace S_arxiv_2603_15098
def affineHomeomorph (a b : ℂ) (ha : a ≠ 0) : ℂ ≃ₜ ℂ where
  toFun z := a * z + b
  invFun z := (z - b) / a
  left_inv z := by dsimp; field_simp; ring
  right_inv z := by dsimp; field_simp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
def affineSphere (a b : ℂ) (ha : a ≠ 0) : Sphere ≃ₜ Sphere :=
  (affineHomeomorph a b ha).onePointCongr
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Topology.CircleMobiusImage
section
namespace OMA
open Set Function
open scoped Topology OnePoint
noncomputable section
namespace S_arxiv_2603_15098
def pointToInfinity (p : Sphere) : Sphere ≃ₜ Sphere :=
  p.elim (Homeomorph.refl _) (fun z =>
    (affineSphere 1 (-z) one_ne_zero).trans CannonMobius.inversion)
theorem pointToInfinity_apply_self (p : Sphere) : pointToInfinity p p = OnePoint.infty := by
  cases p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change sphereInv (affineSphere 1 (-z) one_ne_zero (z : Sphere)) = OnePoint.infty
    have heq : affineSphere 1 (-z) one_ne_zero (z : Sphere) = ((0 : ℂ) : Sphere) := by
      simp [affineSphere, affineHomeomorph]
    rw [heq]
    exact CannonMobius.inv_zero
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Uniformization.MobiusConformal
section
namespace OMA
open Set Filter Function
open scoped Topology OnePoint
noncomputable section
namespace S_arxiv_2603_15098
@[simp] theorem finiteCoord_coe (z : ℂ) : finiteCoord (z : Sphere) = z := rfl
theorem finiteCoord_sphereInv_coe (z : ℂ) : finiteCoord (sphereInv (z : Sphere)) = z⁻¹ := by
  exact CannonMobius.coordinate_inv_coe z
@[simp] theorem chart_coe_apply (p : ℂ) (q : Sphere) :
    chart (p : Sphere) q = finiteCoord q := by
  simp [chart]
@[simp] theorem chart_coe_self (p : ℂ) : chart (p : Sphere) (p : Sphere) = p := by
  simp [finiteCoord]
@[simp] theorem chart_infty_apply (q : Sphere) :
    chart OnePoint.infty q = finiteCoord (sphereInv q) := by simp [chart]
@[simp] theorem sphereInv_infty : sphereInv OnePoint.infty = ((0 : ℂ) : Sphere) := rfl
@[simp] theorem sphereInv_zero : sphereInv ((0 : ℂ) : Sphere) = OnePoint.infty := by
  simp [sphereInv]
@[simp] theorem chart_infty_self : chart OnePoint.infty OnePoint.infty = 0 := by
  simp [finiteCoord]
@[simp] theorem chartSymm_coe_apply (p z : ℂ) : chartSymm (p : Sphere) z = (z : Sphere) := by
  simp [chartSymm]
@[simp] theorem affineSphere_coe (a b : ℂ) (ha : a ≠ 0) (z : ℂ) :
    affineSphere a b ha (z : Sphere) = ((a * z + b : ℂ) : Sphere) := rfl
@[simp] theorem affineSphere_infty (a b : ℂ) (ha : a ≠ 0) :
    affineSphere a b ha OnePoint.infty = OnePoint.infty := rfl
theorem isConformalAt_inversion (p : Sphere) : IsConformalAt CannonMobius.inversion p := by
  refine ⟨CannonMobius.inversion.continuous.continuousAt, ?_⟩
  cases p using OnePoint.rec with
  | infty =>
    refine ⟨1, one_ne_zero, ?_⟩
    have heq : (fun z => chart (sphereInv OnePoint.infty)
        (sphereInv (chartSymm OnePoint.infty z))) = id := by
      funext z
      simp only [sphereInv_infty, chart_coe_apply, chartSymm, ite_true,
        sphereInv_sphereInv, finiteCoord, OnePoint.elim_some, id_eq]
    change HasDerivAt (fun z => chart (sphereInv OnePoint.infty)
      (sphereInv (chartSymm OnePoint.infty z))) 1 (chart OnePoint.infty OnePoint.infty)
    rw [heq, chart_infty_self]
    exact hasDerivAt_id 0
  | coe z =>
    by_cases hz : z = 0
    · subst z
      refine ⟨1, one_ne_zero, ?_⟩
      have heq : (fun w => chart (sphereInv ((0 : ℂ) : Sphere))
          (sphereInv (chartSymm ((0 : ℂ) : Sphere) w))) = id := by
        funext w
        simp only [sphereInv_zero, chart_infty_apply, chartSymm_coe_apply,
          sphereInv_sphereInv, finiteCoord, OnePoint.elim_some, id_eq]
      change HasDerivAt (fun w => chart (sphereInv ((0 : ℂ) : Sphere))
        (sphereInv (chartSymm ((0 : ℂ) : Sphere) w))) 1 (chart ((0 : ℂ) : Sphere) ((0 : ℂ) : Sphere))
      rw [heq, chart_coe_self]
      exact hasDerivAt_id 0
    · refine ⟨-(z ^ 2)⁻¹, neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hz)), ?_⟩
      have hfp : sphereInv (z : Sphere) = ((z⁻¹ : ℂ) : Sphere) := by simp [sphereInv, hz]
      change HasDerivAt (fun w => chart (sphereInv (z : Sphere))
        (sphereInv (chartSymm (z : Sphere) w))) _ (chart (z : Sphere) (z : Sphere))
      simpa only [hfp, chart_coe_apply, chartSymm_coe_apply,
        finiteCoord_sphereInv_coe, finiteCoord_coe] using hasDerivAt_inv hz
theorem affine_chart_at_infinity (a b : ℂ) (ha : a ≠ 0) (z : ℂ) :
    chart OnePoint.infty (affineSphere a b ha (chartSymm OnePoint.infty z)) = z / (a + b * z) := by
  by_cases hz : z = 0
  · simp [hz, chart, chartSymm, sphereInv, affineSphere, finiteCoord]
  · have hden : a * z⁻¹ + b = (a + b * z) / z := by field_simp
    have hs : chartSymm OnePoint.infty z = ((z⁻¹ : ℂ) : Sphere) := by
      simp [chartSymm, sphereInv, hz]
    rw [hs, affineSphere_coe]
    rw [chart_infty_apply, finiteCoord_sphereInv_coe, hden, inv_div]
theorem isConformalAt_affineSphere (a b : ℂ) (ha : a ≠ 0) (p : Sphere) :
    IsConformalAt (affineSphere a b ha) p := by
  refine ⟨(affineSphere a b ha).continuous.continuousAt, ?_⟩
  cases p using OnePoint.rec with
  | infty =>
    refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
    have hd := (hasDerivAt_id (0 : ℂ)).div
      ((hasDerivAt_const (0 : ℂ) a).add ((hasDerivAt_id (0 : ℂ)).const_mul b))
      (by simpa using ha)
    have heq : (fun z => chart (affineSphere a b ha OnePoint.infty)
        (affineSphere a b ha (chartSymm OnePoint.infty z))) = fun z => z / (a + b * z) := by
      funext z
      exact affine_chart_at_infinity a b ha z
    rw [heq, chart_infty_self]
    have hscalar : (1 * (a + b * 0) - 0 * (0 + b * 1)) / (a + b * 0) ^ 2 = a⁻¹ := by
      simp only [mul_zero, add_zero, zero_mul, sub_zero, one_mul]
      field_simp
    rw [← hscalar]
    exact hd
  | coe z =>
    refine ⟨a, ha, ?_⟩
    simpa only [affineSphere_coe, chart_coe_apply, chartSymm_coe_apply,
      finiteCoord, OnePoint.elim_some, id_eq, mul_one] using
        ((hasDerivAt_id z).const_mul a).add_const b
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Modulus.ConformalNormalization
section
namespace OMA
open Set Function
open scoped OnePoint
noncomputable section
namespace S_arxiv_2603_15098
theorem affineSphere_symm_eq (a b : ℂ) (ha : a ≠ 0) :
    (affineSphere a b ha).symm = affineSphere a⁻¹ (-b / a) (inv_ne_zero ha) := by
  apply Homeomorph.ext
  intro p
  cases p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change (((z - b) / a : ℂ) : Sphere) = ((a⁻¹ * z + -b / a : ℂ) : Sphere)
    congr 1
    ring
theorem isConformalAt_affineSphere_symm (a b : ℂ) (ha : a ≠ 0) (p : Sphere) :
    IsConformalAt (affineSphere a b ha).symm p := by
  rw [affineSphere_symm_eq]
  exact isConformalAt_affineSphere _ _ _ p
theorem isConformalAt_pointToInfinity (p q : Sphere) :
    IsConformalAt (pointToInfinity p) q := by
  cases p using OnePoint.rec with
  | infty => exact isConformalAt_id q
  | coe z =>
    change IsConformalAt (CannonMobius.inversion ∘ affineSphere 1 (-z) one_ne_zero) q
    exact (isConformalAt_inversion _).comp (isConformalAt_affineSphere _ _ _ q)
theorem isConformalAt_pointToInfinity_symm (p q : Sphere) :
    IsConformalAt (pointToInfinity p).symm q := by
  cases p using OnePoint.rec with
  | infty => exact isConformalAt_id q
  | coe z =>
    change IsConformalAt ((affineSphere 1 (-z) one_ne_zero).symm ∘ CannonMobius.inversion) q
    exact (isConformalAt_affineSphere_symm _ _ _ _).comp (isConformalAt_inversion q)
theorem isConformalEquivalence_of_homeomorph (e : Sphere ≃ₜ Sphere) (U : Set Sphere)
    (he : IsConformalOn e U) (hi : IsConformalOn e.symm (e '' U)) :
    IsConformalEquivalence e U (e '' U) := by
  refine ⟨he, mapsTo_image _ _, e.symm, hi, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    simpa only [e.symm_apply_apply] using hp
  · intro p _
    exact e.symm_apply_apply p
  · intro p _
    exact e.apply_symm_apply p
theorem isConformalEquivalence_pointToInfinity (p : Sphere) (U : Set Sphere) :
    IsConformalEquivalence (pointToInfinity p) U (pointToInfinity p '' U) :=
  isConformalEquivalence_of_homeomorph _ U (fun q _ => isConformalAt_pointToInfinity p q)
    (fun q _ => isConformalAt_pointToInfinity_symm p q)
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Analysis.CircleDomains.Modulus.NormalizedComponentShrinking
section
namespace OMA
open Set Function
open scoped Topology
noncomputable section
namespace S_arxiv_2603_15098
theorem normalized_component_quotient_of_shrinking
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) {G : Set Sphere}
    (hG : IsOpen G) (hconn : IsConnected G) (hinf : OnePoint.infty ∈ G) :
    ∃ π : Sphere → Sphere, Continuous π ∧ IsClosedMap π ∧ Surjective π ∧
      (∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x)) ∧
      π OnePoint.infty = OnePoint.infty ∧
      OnePoint.infty ∈ π '' G ∧ IsOpen (π '' G) ∧
      (∃ e : G ≃ₜ (π '' G), ∀ x, (e x).val = π x.val) ∧
      IsTotallyDisconnected (π '' G)ᶜ := by
  obtain ⟨q, hq, hqclosed, hqsurj, hqr, _⟩ := componentSphereQuotient_of_shrinking hsard hsch hG hconn hinf
  let N := pointToInfinity (q OnePoint.infty)
  let π := N ∘ q
  have hπ : Continuous π := N.continuous.comp hq
  have hclosed : IsClosedMap π := N.isClosedMap.comp hqclosed
  have hsurj : Surjective π := N.surjective.comp hqsurj
  have hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x) := by
    intro x y
    change N (q x) = N (q y) ↔ _
    rw [N.injective.eq_iff, hqr]
  have hfix : π OnePoint.infty = OnePoint.infty := pointToInfinity_apply_self _
  obtain ⟨hopen, he⟩ := homeomorph_of_component_collapse G hG π hπ hclosed hsurj hr
  exact ⟨π, hπ, hclosed, hsurj, hr, hfix, ⟨_, hinf, hfix⟩, hopen, he,
    totallyDisconnected_of_component_collapse G hG π hπ hclosed hsurj hr⟩
end S_arxiv_2603_15098
end
end OMA
end

-- OAI.Geometry.StableBernstein.Estimates.PuncturedSard
section
namespace OMA
noncomputable section
namespace StableBernstein.W30
open Set
open scoped ContDiff BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem iteratedDeriv_affine_line {f : E → ℝ} (hf : ContDiff ℝ 7 f)
    (x v : E) (t : ℝ) (k : ℕ) (hk : k ≤ 7) :
    iteratedDeriv k (fun s : ℝ => f (x + s • v)) t =
      iteratedFDeriv ℝ k f (x + t • v) (fun _ => v) := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hs : ContDiff ℝ 7 (fun z : E => f (x + z)) :=
    hf.comp (contDiff_const.add contDiff_id)
  have h := L.iteratedFDeriv_comp_right hs t (i := k) (by exact_mod_cast hk)
  rw [iteratedDeriv_eq_iteratedFDeriv]
  simpa [Function.comp_def, L, iteratedFDeriv_comp_add_left,
    ContinuousMultilinearMap.compContinuousLinearMap_apply] using
    congrArg (fun T => T (fun _ : Fin k => (1 : ℝ))) h
theorem taylorWithinEval_eq_of_flat (g : ℝ → ℝ) (s : Set ℝ) (a b : ℝ)
    (n : ℕ) (hflat : ∀ k : ℕ, 1 ≤ k → k ≤ n → iteratedDerivWithin k g s a = 0) :
    taylorWithinEval g n s a b = g a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [taylorWithinEval_succ, ih (fun k hk hkn => hflat k hk (by omega)),
      hflat (n + 1) (by omega) le_rfl]
    simp
theorem flat_taylor_bound_segment {f : E → ℝ} (hf : ContDiff ℝ 7 f)
    (x y : E) (C : ℝ)
    (hflat : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → iteratedFDeriv ℝ k f x = 0)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 7 f (x + t • (y - x))‖ ≤ C) :
    |f y - f x| ≤ C * ‖y - x‖ ^ 7 / 720 := by
  let g : ℝ → ℝ := fun t => f (x + t • (y - x))
  have hg : ContDiff ℝ 7 g :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hd (k : ℕ) (hk : k ≤ 7) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin k g (Icc (0 : ℝ) 1) t =
        iteratedFDeriv ℝ k f (x + t • (y - x)) (fun _ => y - x) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((hg.of_le (by exact_mod_cast hk)).contDiffAt) ht]
    exact iteratedDeriv_affine_line hf x (y - x) t k hk
  have hp : taylorWithinEval g 6 (Icc (0 : ℝ) 1) 0 1 = g 0 := by
    apply taylorWithinEval_eq_of_flat
    intro k hk hk6
    rw [hd k (by omega) 0 (by simp)]
    simpa using congrArg (fun T => T (fun _ : Fin k => y - x)) (hflat k hk hk6)
  have hC : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin 7 g (Icc (0 : ℝ) 1) t‖ ≤ C * ‖y - x‖ ^ 7 := by
    intro t ht
    rw [hd 7 le_rfl t ht]
    calc
      _ ≤ ‖iteratedFDeriv ℝ 7 f (x + t • (y - x))‖ * ‖y - x‖ ^ 7 := by
        simpa using (iteratedFDeriv ℝ 7 f (x + t • (y - x))).le_opNorm
          (fun _ : Fin 7 => y - x)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hbound t ht) (pow_nonneg (norm_nonneg _) _)
  have h := taylor_mean_remainder_bound (f := g) (n := 6)
    (a := 0) (b := 1) (x := 1) (C := C * ‖y - x‖ ^ 7)
    zero_le_one hg.contDiffOn (by simp) hC
  rw [hp] at h
  simpa [g, Real.norm_eq_abs, Nat.factorial] using h
theorem flat_taylor_bound_convex {f : E → ℝ} (hf : ContDiff ℝ 7 f)
    {s : Set E} (hs : Convex ℝ s) {x y : E} (hx : x ∈ s) (hy : y ∈ s)
    (C : ℝ) (hflat : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → iteratedFDeriv ℝ k f x = 0)
    (hbound : ∀ z ∈ s, ‖iteratedFDeriv ℝ 7 f z‖ ≤ C) :
    |f y - f x| ≤ C * ‖y - x‖ ^ 7 / 720 :=
  flat_taylor_bound_segment hf x y C hflat fun _parameter ht =>
    hbound _ (hs.add_smul_sub_mem hx hy ht)
theorem flat_taylor_bound_ball
    {f : EuclideanSpace ℝ (Fin 6) → ℝ} (hf : ContDiff ℝ 7 f)
    (x : EuclideanSpace ℝ (Fin 6)) {r : ℝ} (hr : 0 < r)
    {y : EuclideanSpace ℝ (Fin 6)} (hy : y ∈ Metric.ball x r) (C : ℝ)
    (hflat : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → iteratedFDeriv ℝ k f x = 0)
    (hbound : ∀ z ∈ Metric.ball x r, ‖iteratedFDeriv ℝ 7 f z‖ ≤ C) :
    |f y - f x| ≤ C * ‖y - x‖ ^ 7 / 720 :=
  flat_taylor_bound_convex hf (convex_ball x r) (Metric.mem_ball_self hr) hy C hflat hbound
end StableBernstein.W30
namespace StableBernstein.W30
open Set
open scoped ContDiff BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem iteratedDeriv_affine_line_local {f : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 7 f U)
    (x v : E) (t : ℝ) (ht : x + t • v ∈ U) (k : ℕ) (hk : k ≤ 7) :
    iteratedDeriv k (fun s : ℝ => f (x + s • v)) t =
      iteratedFDeriv ℝ k f (x + t • v) (fun _ => v) := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let S : Set E := (fun z : E => x + z) ⁻¹' U
  have hS : IsOpen S := hU.preimage (continuous_const.add continuous_id)
  have hLS : IsOpen (L ⁻¹' S) := hS.preimage L.continuous
  have hs : ContDiffOn ℝ 7 (fun z : E => f (x + z)) S :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hz => hz)
  have htS : L t ∈ S := ht
  have h := L.iteratedFDerivWithin_comp_right hs hS.uniqueDiffOn
    hLS.uniqueDiffOn htS (i := k) (by exact_mod_cast hk)
  rw [(iteratedFDerivWithin_of_isOpen k hLS) htS,
    (iteratedFDerivWithin_of_isOpen k hS) htS] at h
  rw [iteratedDeriv_eq_iteratedFDeriv]
  simpa [Function.comp_def, L, iteratedFDeriv_comp_add_left,
    ContinuousMultilinearMap.compContinuousLinearMap_apply] using
    congrArg (fun T => T (fun _ : Fin k => (1 : ℝ))) h
theorem flat_taylor_bound_segment_local {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 7 f U)
    (x y : E) (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ U) (C : ℝ)
    (hflat : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → iteratedFDeriv ℝ k f x = 0)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 7 f (x + t • (y - x))‖ ≤ C) :
    |f y - f x| ≤ C * ‖y - x‖ ^ 7 / 720 := by
  let g : ℝ → ℝ := fun t => f (x + t • (y - x))
  have hga (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ 7 g t :=
    (hf.contDiffAt (hU.mem_nhds (hseg t ht))).comp t
      ((contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt)
  have hg : ContDiffOn ℝ 7 g (Icc (0 : ℝ) 1) :=
    fun t ht => (hga t ht).contDiffWithinAt
  have hd (k : ℕ) (hk : k ≤ 7) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin k g (Icc (0 : ℝ) 1) t =
        iteratedFDeriv ℝ k f (x + t • (y - x)) (fun _ => y - x) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((hga t ht).of_le (by exact_mod_cast hk)) ht]
    exact iteratedDeriv_affine_line_local hU hf x (y - x) t (hseg t ht) k hk
  have hp : taylorWithinEval g 6 (Icc (0 : ℝ) 1) 0 1 = g 0 := by
    apply taylorWithinEval_eq_of_flat
    intro k hk hk6
    rw [hd k (by omega) 0 (by simp)]
    simpa using congrArg (fun T => T (fun _ : Fin k => y - x)) (hflat k hk hk6)
  have hC : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin 7 g (Icc (0 : ℝ) 1) t‖ ≤ C * ‖y - x‖ ^ 7 := by
    intro t ht
    rw [hd 7 le_rfl t ht]
    calc
      _ ≤ ‖iteratedFDeriv ℝ 7 f (x + t • (y - x))‖ * ‖y - x‖ ^ 7 := by
        simpa using (iteratedFDeriv ℝ 7 f (x + t • (y - x))).le_opNorm
          (fun _ : Fin 7 => y - x)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hbound t ht) (pow_nonneg (norm_nonneg _) _)
  have h := taylor_mean_remainder_bound (f := g) (n := 6)
    (a := 0) (b := 1) (x := 1) (C := C * ‖y - x‖ ^ 7)
    zero_le_one hg (by simp) hC
  rw [hp] at h
  simpa [g, Real.norm_eq_abs, Nat.factorial] using h
theorem flat_taylor_bound_convex_local {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 7 f U)
    {s : Set E} (hs : Convex ℝ s) (hsU : s ⊆ U) {x y : E} (hx : x ∈ s) (hy : y ∈ s)
    (C : ℝ) (hflat : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → iteratedFDeriv ℝ k f x = 0)
    (hbound : ∀ z ∈ s, ‖iteratedFDeriv ℝ 7 f z‖ ≤ C) :
    |f y - f x| ≤ C * ‖y - x‖ ^ 7 / 720 :=
  flat_taylor_bound_segment_local hU hf x y
    (fun _parameter ht => hsU (hs.add_smul_sub_mem hx hy ht)) C hflat fun _parameter ht =>
      hbound _ (hs.add_smul_sub_mem hx hy ht)
end StableBernstein.W30
namespace Bernstein.Sard
open Set Filter MeasureTheory
open scoped ContDiff
theorem scalar_sard_one_dimensional (U : Set ℝ) (hU : IsOpen U)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f U) :
    volume (f '' {x | x ∈ U ∧ fderiv ℝ f x = 0}) = 0 := by
  apply MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
    (f' := fderiv ℝ f) volume
  · intro x hx
    exact ((hf.differentiableOn_one.differentiableAt
      (hU.mem_nhds hx.1)).hasFDerivAt).hasFDerivWithinAt
  · intro x hx
    rw [hx.2]
    simp
theorem scalar_sard_one_dimensional_deriv (U : Set ℝ) (hU : IsOpen U)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f U) :
    volume (f '' {x | x ∈ U ∧ deriv f x = 0}) = 0 := by
  have heq : {x | x ∈ U ∧ deriv f x = 0} =
      {x | x ∈ U ∧ fderiv ℝ f x = 0} := by
    ext x
    constructor
    · rintro ⟨hx, hd⟩
      refine ⟨hx, ?_⟩
      apply ContinuousLinearMap.ext
      intro v
      rw [fderiv_eq_smul_deriv, hd]
      simp
    · rintro ⟨hx, hd⟩
      refine ⟨hx, ?_⟩
      rw [← fderiv_apply_one_eq_deriv, hd]
      rfl
  rw [heq]
  exact scalar_sard_one_dimensional U hU f hf
end Bernstein.Sard
namespace StableBernstein.W30
open Set MeasureTheory
open scoped ContDiff NNReal ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem sixFlat_holderOn_local {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 7 f U)
    {s K : Set E} (hs : Convex ℝ s) (hsU : s ⊆ U) (hKs : K ⊆ s)
    (hflat : ∀ x ∈ K, ∀ k : ℕ, 1 ≤ k → k ≤ 6 → iteratedFDeriv ℝ k f x = 0) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z ∈ s, ‖iteratedFDeriv ℝ 7 f z‖ ≤ C) :
    HolderOnWith ⟨C / 720, div_nonneg hC (by norm_num)⟩ 7 f K := by
  intro x hx y hy
  have h := flat_taylor_bound_convex_local hU hf hs hsU (hKs hx) (hKs hy) C (hflat x hx) hbound
  have hd : dist (f x) (f y) ≤ (C / 720) * dist x y ^ 7 := by
    simpa [Real.dist_eq, dist_eq_norm, abs_sub_comm, norm_sub_rev,
      div_mul_eq_mul_div] using h
  have he := ENNReal.ofReal_le_ofReal hd
  have hc720 : 0 ≤ C / 720 := div_nonneg hC (by norm_num)
  rw [ENNReal.ofReal_mul hc720, ENNReal.ofReal_pow dist_nonneg,
    ENNReal.ofReal_eq_coe_nnreal hc720] at he
  simpa only [edist_dist, NNReal.coe_ofNat, ENNReal.rpow_natCast, ENNReal.rpow_ofNat,
    NNReal.mk] using he
theorem volume_image_sixFlat_local_eq_zero [FiniteDimensional ℝ E]
    (hdim : (Module.finrank ℝ E : ℝ) < 7) {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 7 f U)
    {s K : Set E} (hs : Convex ℝ s) (hsU : s ⊆ U) (hKs : K ⊆ s)
    (hflat : ∀ x ∈ K, ∀ k : ℕ, 1 ≤ k → k ≤ 6 → iteratedFDeriv ℝ k f x = 0) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z ∈ s, ‖iteratedFDeriv ℝ 7 f z‖ ≤ C) :
    volume (f '' K) = 0 := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hH := (sixFlat_holderOn_local hU hf hs hsU hKs hflat C hC hbound).hausdorffMeasure_image_le
    (by norm_num : (0 : ℝ≥0) < 7) (d := 1) (by norm_num)
  have hzero : (Measure.hausdorffMeasure 7 : Measure E) = 0 :=
    Real.hausdorffMeasure_of_finrank_lt (E := E) (d := 7)
      hdim
  have hz : volume (f '' K) ≤ 0 := by
    simpa [MeasureTheory.hausdorffMeasure_real, hzero] using hH
  exact le_antisymm hz zero_le
theorem exists_ball_sixFlat_image_null [FiniteDimensional ℝ E]
    (hdim : (Module.finrank ℝ E : ℝ) < 7)
    {f : E → ℝ} {U K : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 7 f U)
    (hKU : K ⊆ U)
    (hflat : ∀ x ∈ K, ∀ k : ℕ, 1 ≤ k → k ≤ 6 → iteratedFDeriv ℝ k f x = 0)
    {x : E} (hx : x ∈ K) :
    ∃ r : ℝ, 0 < r ∧ volume (f '' (K ∩ Metric.ball x r)) = 0 := by
  let C : ℝ := ‖iteratedFDeriv ℝ 7 f x‖ + 1
  have hC : 0 ≤ C := add_nonneg (norm_nonneg _) zero_le_one
  have hc : ContinuousAt (fun z => ‖iteratedFDeriv ℝ 7 f z‖) x :=
    ((hf.contDiffAt (hU.mem_nhds (hKU hx))).continuousAt_iteratedFDeriv
      (by norm_num)).norm
  have he : {z : E | ‖iteratedFDeriv ℝ 7 f z‖ < C} ∈ 𝓝 x :=
    hc.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hU.mem_nhds (hKU hx)) he)
  refine ⟨r, hr, ?_⟩
  apply volume_image_sixFlat_local_eq_zero hdim hU hf (convex_ball x r)
    (fun _ hz => (hball hz).1) inter_subset_right
    (fun z hz => hflat z hz.1) C hC
  intro z hz
  exact (hball hz).2.le
end StableBernstein.W30
namespace Bernstein.Sard
section
open Set Filter MeasureTheory
open scoped Topology ContDiff
section FiniteDimensional
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem regular_scalar_range [FiniteDimensional ℝ E] [CompleteSpace E]
    (L : E →L[ℝ] ℝ) (hL : L ≠ 0) : L.range = ⊤ := by
  apply LinearMap.range_eq_top.mpr
  exact L.toLinearMap.surjective (fun h => hL (ContinuousLinearMap.coe_injective h))
theorem regular_scalar_kernel_dimension (L : E →L[ℝ] ℝ) (hL : L ≠ 0) :
    Module.finrank ℝ L.ker + 1 = Module.finrank ℝ E := by
  have hd := L.toLinearMap.finrank_range_add_finrank_ker
  have hr := regular_scalar_range L hL
  change L.toLinearMap.range = ⊤ at hr
  rw [hr] at hd
  simpa only [finrank_top, Module.finrank_self, Nat.add_comm] using hd
theorem exists_smooth_regular_stratum_chart (U : Set E) (hU : IsOpen U)
    (h : E → ℝ) (hh : ContDiffOn ℝ ∞ h U) (a : E) (ha : a ∈ U)
    (_ha0 : h a = 0) (hreg : fderiv ℝ h a ≠ 0) :
    ∃ (V : Set E) (W : Set (fderiv ℝ h a).ker)
      (ψ : (fderiv ℝ h a).ker → E) (q : E → (fderiv ℝ h a).ker),
      IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ IsOpen W ∧
      ContDiffOn ℝ ∞ ψ W ∧ MapsTo ψ W U ∧
      (∀ t ∈ W, h (ψ t) = 0 ∧ q (ψ t) = t) ∧
      (∀ x ∈ V, h x = 0 → q x ∈ W ∧ ψ (q x) = x) := by
  let L := fderiv ℝ h a
  have hr : L.range = ⊤ := regular_scalar_range L hreg
  have hs : HasStrictFDerivAt h L a :=
    (hh.contDiffAt (hU.mem_nhds ha)).hasStrictFDerivAt (by simp)
  let hker := L.ker_closedComplemented_of_finiteDimensional_range
  let P : E →L[ℝ] L.ker := Classical.choose hker
  let φ := hs.implicitFunctionDataOfComplemented h L hr hker
  let e := φ.toOpenPartialHomeomorph
  have hae : a ∈ e.source := φ.pt_mem_toOpenPartialHomeomorph_source
  have hg : ContDiffOn ℝ ∞ φ.prodFun U := by
    change ContDiffOn ℝ ∞ (fun x => (h x, P (x - a))) U
    exact hh.prodMk
      ((P.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn)
  have hcg : ContinuousAt (fderiv ℝ φ.prodFun) a :=
    (hg.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds ha)
  obtain ⟨e₀, he₀⟩ := φ.isInvertible_fderiv_prodFun
  have hpoint : φ.pt = a := rfl
  have hnear : {x : E | ∃ A : E ≃L[ℝ] (ℝ × L.ker),
      (A : E →L[ℝ] (ℝ × L.ker)) = fderiv ℝ φ.prodFun x} ∈ 𝓝 a := by
    have H : Set.range ((↑) : (E ≃L[ℝ] (ℝ × L.ker)) →
        E →L[ℝ] (ℝ × L.ker)) ∈ 𝓝 (fderiv ℝ φ.prodFun a) := by
      simpa only [he₀, hpoint] using e₀.nhds
    exact hcg.preimage_mem_nhds H
  have hnbhd : {x : E | x ∈ U ∧ x ∈ e.source ∧
      ∃ A : E ≃L[ℝ] (ℝ × L.ker),
        (A : E →L[ℝ] (ℝ × L.ker)) = fderiv ℝ φ.prodFun x} ∈ 𝓝 a :=
    inter_mem (hU.mem_nhds ha) (inter_mem (e.open_source.mem_nhds hae) hnear)
  obtain ⟨V, hVs, hV, haV⟩ := mem_nhds_iff.mp hnbhd
  have hVU : V ⊆ U := fun x hx => (hVs hx).1
  have hVe : V ⊆ e.source := fun x hx => (hVs hx).2.1
  let T := e.target ∩ e.symm ⁻¹' V
  have hT : IsOpen T := e.isOpen_inter_preimage_symm hV
  have hTsm : ContDiffOn ℝ ∞ e.symm T := by
    intro p hp
    obtain ⟨A, hA⟩ := (hVs hp.2).2.2
    have hd : HasFDerivAt e (A : E →L[ℝ] (ℝ × L.ker)) (e.symm p) := by
      rw [hA]
      exact ((hg.differentiableOn (by simp)).differentiableAt
        (hU.mem_nhds (hVU hp.2))).hasFDerivAt
    have hc : ContDiffAt ℝ ∞ e (e.symm p) :=
      hg.contDiffAt (hU.mem_nhds (hVU hp.2))
    exact (e.contDiffAt_symm hp.1 hd hc).contDiffWithinAt
  let W : Set L.ker := (fun t : L.ker => ((0 : ℝ), t)) ⁻¹' T
  let ψ : L.ker → E := fun t => e.symm (0, t)
  let q : E → L.ker := fun x => (e x).2
  have hW : IsOpen W := hT.preimage (continuous_const.prodMk continuous_id)
  have hψ : ContDiffOn ℝ ∞ ψ W :=
    hTsm.comp ((contDiff_const.prodMk contDiff_id).contDiffOn) (fun _ ht => ht)
  refine ⟨V, W, ψ, q, hV, haV, hVU, hW, hψ, ?_, ?_, ?_⟩
  · intro t ht
    exact hVU ht.2
  · intro t ht
    have hi := e.right_inv ht.1
    constructor
    · have hfirst := congrArg Prod.fst hi
      change h (ψ t) = 0 at hfirst
      exact hfirst
    · change (e (e.symm (0, t))).2 = t
      rw [hi]
  · intro x hx hx0
    have hcoords : e x = (0, (e x).2) := by
      apply Prod.ext
      · change h x = 0
        exact hx0
      · rfl
    have ht : (0, (e x).2) ∈ T := by
      rw [← hcoords]
      refine ⟨e.map_source (hVe hx), ?_⟩
      change e.symm (e x) ∈ V
      rw [e.left_inv (hVe hx)]
      exact hx
    refine ⟨ht, ?_⟩
    change e.symm (0, (e x).2) = x
    rw [← hcoords, e.left_inv (hVe hx)]
end FiniteDimensional
theorem restricted_fderiv_zero {E K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (U : Set E) (hU : IsOpen U) (W : Set K) (hW : IsOpen W)
    (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (ψ : K → E) (hψ : ContDiffOn ℝ ∞ ψ W) (hmap : MapsTo ψ W U)
    {t : K} (ht : t ∈ W) (hzero : fderiv ℝ f (ψ t) = 0) :
    fderiv ℝ (f ∘ ψ) t = 0 := by
  have hdf := (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hmap ht))
  have hdψ := (hψ.differentiableOn (by simp)).differentiableAt (hW.mem_nhds ht)
  rw [fderiv_comp t hdf hdψ, hzero, ContinuousLinearMap.zero_comp]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
theorem regular_stratum_local_image_null
    (U : Set E) (hU : IsOpen U) (f h : E → ℝ)
    (hf : ContDiffOn ℝ ∞ f U) (hh : ContDiffOn ℝ ∞ h U)
    (S : Set E) (hcrit : ∀ x ∈ S, fderiv ℝ f x = 0)
    (hlevel : ∀ x ∈ S, h x = 0) (a : E) (haU : a ∈ U) (haS : a ∈ S)
    (hreg : fderiv ℝ h a ≠ 0)
    (lowerSard : ∀ W : Set (fderiv ℝ h a).ker, IsOpen W →
      ∀ g : (fderiv ℝ h a).ker → ℝ, ContDiffOn ℝ ∞ g W →
        volume (g '' {t | t ∈ W ∧ fderiv ℝ g t = 0}) = 0) :
    ∃ V : Set E, IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ volume (f '' (S ∩ V)) = 0 := by
  obtain ⟨V, W, ψ, q, hV, haV, hVU, hW, hψ, hmap, _, hrep⟩ :=
    exists_smooth_regular_stratum_chart U hU h hh a haU (hlevel a haS) hreg
  refine ⟨V, hV, haV, hVU, ?_⟩
  have hsm : ContDiffOn ℝ ∞ (f ∘ ψ) W := hf.comp hψ hmap
  have hnull := lowerSard W hW (f ∘ ψ) hsm
  apply measure_mono_null _ hnull
  rintro r ⟨x, ⟨hxS, hxV⟩, hxr⟩
  obtain ⟨hqx, hψqx⟩ := hrep x hxV (hlevel x hxS)
  refine ⟨q x, ⟨hqx, ?_⟩, ?_⟩
  · apply restricted_fderiv_zero U hU W hW f hf ψ hψ hmap hqx
    simpa only [hψqx] using hcrit x hxS
  · simpa only [Function.comp_apply, hψqx] using hxr
omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem contDiffOn_iteratedFDeriv_component [FiniteDimensional ℝ E] [CompleteSpace E]
    (U : Set E) (hU : IsOpen U) (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (k : ℕ) (v : Fin k → E) :
    ContDiffOn ℝ ∞ (fun x => iteratedFDeriv ℝ k f x v) U := by
  let ev : (E [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ v
  intro x hx
  have hd : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ k f) x :=
    (hf.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right
      (WithTop.coe_le_coe.mpr (show (⊤ : ℕ∞) + (k : ℕ∞) ≤ ⊤ from le_top))
  exact (ev.contDiff.contDiffAt.comp x hd).contDiffWithinAt
theorem derivative_component_stratum_local_image_null
    (U : Set E) (hU : IsOpen U) (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (k : ℕ) (v : Fin k → E) (S : Set E)
    (hcrit : ∀ x ∈ S, fderiv ℝ f x = 0)
    (hflat : ∀ x ∈ S, iteratedFDeriv ℝ k f x = 0)
    (a : E) (haU : a ∈ U) (haS : a ∈ S)
    (hreg : fderiv ℝ (fun x => iteratedFDeriv ℝ k f x v) a ≠ 0)
    (lowerSard : ∀ W : Set (fderiv ℝ (fun x => iteratedFDeriv ℝ k f x v) a).ker,
      IsOpen W → ∀ g : (fderiv ℝ (fun x => iteratedFDeriv ℝ k f x v) a).ker → ℝ,
      ContDiffOn ℝ ∞ g W → volume (g '' {t | t ∈ W ∧ fderiv ℝ g t = 0}) = 0) :
    ∃ V : Set E, IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ volume (f '' (S ∩ V)) = 0 := by
  apply regular_stratum_local_image_null U hU f
    (fun x => iteratedFDeriv ℝ k f x v) hf
    (contDiffOn_iteratedFDeriv_component U hU f hf k v) S hcrit
    (fun x hx => by rw [hflat x hx]; rfl) a haU haS hreg lowerSard
end
section
open Set MeasureTheory
open scoped ContDiff
theorem scalar_sard_finrank_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 1) (U : Set E) (hU : IsOpen U)
    (f : E → ℝ) (hf : ContDiffOn ℝ 1 f U) :
    volume (f '' {x | x ∈ U ∧ fderiv ℝ f x = 0}) = 0 := by
  let e : E ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim)
  let W : Set ℝ := e.symm ⁻¹' U
  have hW : IsOpen W := hU.preimage e.symm.continuous
  have hsm : ContDiffOn ℝ 1 (f ∘ e.symm) W :=
    hf.comp e.symm.contDiff.contDiffOn (fun _ ht => ht)
  have hnull := scalar_sard_one_dimensional W hW (f ∘ e.symm) hsm
  apply measure_mono_null _ hnull
  rintro r ⟨x, ⟨hx, hdx⟩, hxr⟩
  refine ⟨e x, ⟨?_, ?_⟩, ?_⟩
  · change e.symm (e x) ∈ U
    simpa only [e.symm_apply_apply] using hx
  · have hdf := hf.differentiableOn_one.differentiableAt (hU.mem_nhds hx)
    have hdf' : DifferentiableAt ℝ f (e.symm (e x)) := by
      simpa only [e.symm_apply_apply] using hdf
    rw [fderiv_comp (e x) hdf' e.symm.differentiableAt,
      e.symm_apply_apply, hdx, ContinuousLinearMap.zero_comp]
  · simpa only [Function.comp_apply, e.symm_apply_apply] using hxr
theorem exists_regular_iteratedFDeriv_component
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (hU : IsOpen U) (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (a : E) (ha : a ∈ U) (k : ℕ)
    (hne : iteratedFDeriv ℝ (k + 1) f a ≠ 0) :
    ∃ v : Fin k → E, fderiv ℝ (fun x => iteratedFDeriv ℝ k f x v) a ≠ 0 := by
  by_contra hnone
  push Not at hnone
  apply hne
  have hD : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) a :=
    ((hf.contDiffAt (hU.mem_nhds ha)).iteratedFDeriv_right
      (m := ∞)
      (WithTop.coe_le_coe.mpr (show (⊤ : ℕ∞) + (k : ℕ∞) ≤ ⊤ from le_top))).differentiableAt (by simp)
  apply ContinuousMultilinearMap.ext
  intro m
  rw [iteratedFDeriv_succ_apply_left]
  let ev : (E [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ (Fin.tail m)
  have heval : fderiv ℝ (fun x => iteratedFDeriv ℝ k f x (Fin.tail m)) a =
      ev.comp (fderiv ℝ (iteratedFDeriv ℝ k f) a) :=
    (ev.hasFDerivAt.comp a hD.hasFDerivAt).fderiv
  have hz := congrArg (fun L : E →L[ℝ] ℝ => L (m 0)) (hnone (Fin.tail m))
  rw [heval] at hz
  exact hz
theorem image_null_of_locally_image_null
    {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    (f : E → ℝ) (S : Set E)
    (hlocal : ∀ a ∈ S, ∃ V : Set E, IsOpen V ∧ a ∈ V ∧
      volume (f '' (S ∩ V)) = 0) : volume (f '' S) = 0 := by
  choose V hV haV hnull using fun a : S => hlocal a a.property
  obtain ⟨C, hC, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable V hV
  have hsub : f '' S ⊆ ⋃ a ∈ C, f '' (S ∩ V a) := by
    rintro r ⟨x, hx, hxr⟩
    have hxV : x ∈ ⋃ a : S, V a := mem_iUnion.mpr ⟨⟨x, hx⟩, haV ⟨x, hx⟩⟩
    rw [← hcover] at hxV
    obtain ⟨a, ha⟩ := mem_iUnion.mp hxV
    obtain ⟨haC, hxa⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨haC, ⟨x, ⟨hx, hxa⟩, hxr⟩⟩⟩
  exact measure_mono_null hsub ((measure_biUnion_null_iff hC).mpr (fun a _ => hnull a))
theorem nonflat_stratum_image_null
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    (U : Set E) (hU : IsOpen U) (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (k : ℕ) (S : Set E) (hSU : S ⊆ U)
    (hcrit : ∀ x ∈ S, fderiv ℝ f x = 0)
    (hflat : ∀ x ∈ S, iteratedFDeriv ℝ k f x = 0)
    (hnext : ∀ x ∈ S, iteratedFDeriv ℝ (k + 1) f x ≠ 0)
    (lowerSard : ∀ L : E →L[ℝ] ℝ, L ≠ 0 →
      ∀ W : Set L.ker, IsOpen W → ∀ g : L.ker → ℝ,
      ContDiffOn ℝ ∞ g W → volume (g '' {t | t ∈ W ∧ fderiv ℝ g t = 0}) = 0) :
    volume (f '' S) = 0 := by
  apply image_null_of_locally_image_null f S
  intro a ha
  obtain ⟨v, hv⟩ := exists_regular_iteratedFDeriv_component U hU f hf a (hSU ha) k
    (hnext a ha)
  obtain ⟨V, hV, haV, _, hnull⟩ := derivative_component_stratum_local_image_null
    U hU f hf k v S hcrit hflat a (hSU ha) ha hv (lowerSard _ hv)
  exact ⟨V, hV, haV, hnull⟩
end
open Set MeasureTheory Manifold
open scoped ContDiff Topology
universe u
section Strata
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
def sixFlatSet (U : Set E) (f : E → ℝ) : Set E :=
  {x | x ∈ U ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 6 → iteratedFDeriv ℝ k f x = 0}
def nonflatCriticalStratum (U : Set E) (f : E → ℝ) (k : ℕ) : Set E :=
  {x | x ∈ U ∧ fderiv ℝ f x = 0 ∧ iteratedFDeriv ℝ k f x = 0 ∧
    iteratedFDeriv ℝ (k + 1) f x ≠ 0}
theorem criticalSet_subset_sixFlat_union_strata (U : Set E) (f : E → ℝ) :
    {x | x ∈ U ∧ fderiv ℝ f x = 0} ⊆
      sixFlatSet U f ∪ ⋃ i : Fin 5, nonflatCriticalStratum U f (i.val + 1) := by
  intro x hx
  have h1 : iteratedFDeriv ℝ 1 f x = 0 := by
    apply ContinuousMultilinearMap.ext
    intro v
    rw [iteratedFDeriv_one_apply, hx.2]
    rfl
  by_cases h2 : iteratedFDeriv ℝ 2 f x = 0
  · by_cases h3 : iteratedFDeriv ℝ 3 f x = 0
    · by_cases h4 : iteratedFDeriv ℝ 4 f x = 0
      · by_cases h5 : iteratedFDeriv ℝ 5 f x = 0
        · by_cases h6 : iteratedFDeriv ℝ 6 f x = 0
          · left
            refine ⟨hx.1, ?_⟩
            intro k hk1 hk6
            interval_cases k <;> assumption
          · right
            exact mem_iUnion.mpr ⟨⟨4, by decide⟩, hx.1, hx.2, h5, h6⟩
        · right
          exact mem_iUnion.mpr ⟨⟨3, by decide⟩, hx.1, hx.2, h4, h5⟩
      · right
        exact mem_iUnion.mpr ⟨⟨2, by decide⟩, hx.1, hx.2, h3, h4⟩
    · right
      exact mem_iUnion.mpr ⟨⟨1, by decide⟩, hx.1, hx.2, h2, h3⟩
  · right
    exact mem_iUnion.mpr ⟨⟨0, by decide⟩, hx.1, hx.2, h1, h2⟩
theorem sixFlatSet_image_null [FiniteDimensional ℝ E] [SecondCountableTopology E]
    (hdim : (Module.finrank ℝ E : ℝ) < 7)
    (U : Set E) (hU : IsOpen U) (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U) :
    volume (f '' sixFlatSet U f) = 0 := by
  apply image_null_of_locally_image_null f (sixFlatSet U f)
  intro x hx
  have hf7 : ContDiffOn ℝ 7 f U := hf.of_le
    (WithTop.coe_le_coe.mpr (show (7 : ℕ∞) ≤ ⊤ from le_top))
  obtain ⟨r, hr, hnull⟩ := StableBernstein.W30.exists_ball_sixFlat_image_null
    hdim hU hf7 (fun _ hz => hz.1) (fun z hz => hz.2) hx
  exact ⟨Metric.ball x r, Metric.isOpen_ball, Metric.mem_ball_self hr, hnull⟩
end Strata
theorem scalar_sard_finrank_eq (n : ℕ) :
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [CompleteSpace E] [SecondCountableTopology E],
      Module.finrank ℝ E = n → n ≤ 6 →
      ∀ (U : Set E), IsOpen U → ∀ (f : E → ℝ), ContDiffOn ℝ ∞ f U →
        volume (f '' {x | x ∈ U ∧ fderiv ℝ f x = 0}) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E instN instS instF instC inst2 hdim hn U hU f hf
    by_cases hn0 : n = 0
    · have : Subsingleton E := Module.finrank_zero_iff.mp (hdim.trans hn0)
      have hz : volume ({f 0} : Set ℝ) = 0 := measure_singleton _
      apply measure_mono_null _ hz
      rintro t ⟨x, _, hxt⟩
      simpa only [mem_singleton_iff, Subsingleton.elim x 0] using hxt.symm
    · have hlower : ∀ L : E →L[ℝ] ℝ, L ≠ 0 →
          ∀ W : Set L.ker, IsOpen W → ∀ g : L.ker → ℝ,
          ContDiffOn ℝ ∞ g W → volume (g '' {t | t ∈ W ∧ fderiv ℝ g t = 0}) = 0 := by
        intro L hL W hW g hg
        have hk := regular_scalar_kernel_dimension L hL
        rw [hdim] at hk
        have hkn : Module.finrank ℝ L.ker < n := by omega
        have hk6 : Module.finrank ℝ L.ker ≤ 6 := by omega
        exact ih (Module.finrank ℝ L.ker) hkn L.ker rfl hk6 W hW g hg
      have hflat : volume (f '' sixFlatSet U f) = 0 := by
        apply sixFlatSet_image_null _ U hU f hf
        have : Module.finrank ℝ E ≤ 6 := by simpa only [hdim] using hn
        exact lt_of_le_of_lt (Nat.cast_le.mpr this) (by norm_num)
      have hstrata : ∀ i : Fin 5,
          volume (f '' nonflatCriticalStratum U f (i.val + 1)) = 0 := by
        intro i
        apply nonflat_stratum_image_null U hU f hf (i.val + 1)
          (nonflatCriticalStratum U f (i.val + 1))
          (fun _ hx => hx.1) (fun _ hx => hx.2.1)
          (fun _ hx => hx.2.2.1) (fun _ hx => hx.2.2.2) hlower
      have hnull : volume (f '' sixFlatSet U f ∪
          ⋃ i : Fin 5, f '' nonflatCriticalStratum U f (i.val + 1)) = 0 :=
        measure_union_null hflat (measure_iUnion_null_iff.mpr hstrata)
      apply measure_mono_null _ hnull
      rintro t ⟨x, hx, hxt⟩
      rcases criticalSet_subset_sixFlat_union_strata U f hx with hxf | hxs
      · exact Or.inl ⟨x, hxf, hxt⟩
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp hxs
        exact Or.inr (mem_iUnion.mpr ⟨i, x, hxi, hxt⟩)
theorem scalar_sard_finrank_le_six
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    (hdim : Module.finrank ℝ E ≤ 6)
    (U : Set E) (hU : IsOpen U) (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U) :
    volume (f '' {x | x ∈ U ∧ fderiv ℝ f x = 0}) = 0 :=
  scalar_sard_finrank_eq (Module.finrank ℝ E) E rfl hdim U hU f hf
end Bernstein.Sard
end
end OMA
end

-- OAI.Analysis.CircleDomains.Sobolev.SardProof
section
namespace OMA
open Set MeasureTheory
open scoped ContDiff
namespace S_arxiv_2603_15098
theorem smoothPlanarSard : SmoothPlanarSard := by
  intro f hf _
  have h := Bernstein.Sard.scalar_sard_finrank_le_six (E := ℂ)
    (by rw [Complex.finrank_real_complex]; norm_num) univ isOpen_univ f hf.contDiffOn
  simpa only [mem_univ, true_and] using h
end S_arxiv_2603_15098
end OMA
end

open OMA.S_arxiv_2603_15098 Set
open scoped OnePoint

theorem OMA.solution : OMA.R_arxiv_2603_15098_R2.H2 := by
  intro hsch U hU hc
  obtain ⟨x, hx⟩ := hc.nonempty
  let N := pointToInfinity x
  let G := N '' U
  have ho : IsOpen G := N.isOpenMap U hU
  have hconn : IsConnected G := hc.image _ N.continuous.continuousOn
  have hi : ∞ ∈ G := ⟨x, hx, pointToInfinity_apply_self x⟩
  obtain ⟨π, hπ⟩ := normalized_component_quotient_of_shrinking smoothPlanarSard hsch ho hconn hi
  refine ⟨G, N, π, rfl, ho, hconn, hi, ?_, hπ⟩
  intro V f hf
  exact (isConformalEquivalence_pointToInfinity x U).trans hf
