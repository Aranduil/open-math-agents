import OMAReductions.R_mo_196071_R1
import Mathlib

-- Credit: @GusEllerm

-- Credit: @bigdegenenergy

open OMA.S_mo_196071
open Set Filter
open scoped Topology Manifold ContDiff

namespace OMA.P_mo_196071_R1_H2

def HasPunctureBasis {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  ∀ p ∈ S, ∀ V ∈ 𝓝 p, ∃ U ∈ 𝓝 p, U ⊆ V ∧ IsPreconnected (U \ S)

private theorem preconnected_in_one {X : Type*} [TopologicalSpace X]
    {ι : Type*} {U : ι → Set X} {K : Set X} (hK : IsPreconnected K) (hne : K.Nonempty)
    (hopen : ∀ i, IsOpen (U i)) (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hcover : K ⊆ ⋃ i, U i) : ∃ i, K ⊆ U i := by
  classical
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover hx)
  let W := ⋃ j : {j // j ≠ i}, U j
  have hWopen : IsOpen W := isOpen_iUnion (fun j => hopen j)
  have hWdisj : Disjoint (U i) W := by
    refine Set.disjoint_left.mpr ?_
    intro y hy hyW
    obtain ⟨j, hyj⟩ := mem_iUnion.mp hyW
    exact Set.disjoint_left.mp (hdisj (Ne.symm j.property)) hy hyj
  have hKW : K ⊆ U i ∪ W := by
    intro y hy
    obtain ⟨j, hyj⟩ := mem_iUnion.mp (hcover hy)
    by_cases hji : j = i
    · subst j
      exact Or.inl hyj
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, hji⟩, hyj⟩)
  exact ⟨i, (hK.subset_or_subset (hopen i) hWopen hWdisj hKW).resolve_right
    (fun h => Set.disjoint_left.mp hWdisj hxi (h hx))⟩

theorem continuous_fill {X : Type*} [MetricSpace X] [CompactSpace X]
    {S T : Set X} (hS : S.Finite) (hd : Dense Sᶜ) (hb : HasPunctureBasis S)
    (hT : T.Finite) (h : ↥(Sᶜ) ≃ₜ ↥(Tᶜ)) :
    Continuous (hd.extend (fun x => (h x : X))) := by
  classical
  let f : ↥(Sᶜ) → X := fun x => h x
  have hf : Continuous f := continuous_subtype_val.comp h.continuous
  apply hd.continuous_extend
  intro p
  by_cases hp : p ∈ S
  · have hne : NeBot (comap (Subtype.val : ↥(Sᶜ) → X) (𝓝 p)) :=
      hd.isDenseInducing_val.comap_nhds_neBot p
    have hc : Cauchy (map f (comap (Subtype.val : ↥(Sᶜ) → X) (𝓝 p))) := by
      refine Metric.cauchy_iff.mpr ⟨hne.map _, ?_⟩
      intro ε hε
      obtain ⟨V, hV, hdisj⟩ := hT.t2_separation
      let U : T → Set X := fun q => V q ∩ Metric.ball q (ε / 2)
      have hUopen (q : T) : IsOpen (U q) := (hV q).2.inter Metric.isOpen_ball
      have hUcover : T ⊆ ⋃ q : T, U q := by
        intro q hq
        exact mem_iUnion.mpr ⟨⟨q, hq⟩, (hV q).1, Metric.mem_ball_self (by positivity)⟩
      let K := (⋃ q : T, U q)ᶜ
      have hK : IsCompact K := (isOpen_iUnion hUopen).isClosed_compl.isCompact
      have hKsub : K ⊆ range (Subtype.val : ↥(Tᶜ) → X) := by
        rw [Subtype.range_coe]
        exact compl_subset_compl.mpr hUcover
      let L := (fun y : ↥(Tᶜ) => (h.symm y : X)) '' ((Subtype.val : ↥(Tᶜ) → X) ⁻¹' K)
      have hL : IsClosed L :=
        ((Topology.IsInducing.subtypeVal.isCompact_preimage' hK hKsub).image
          (continuous_subtype_val.comp h.symm.continuous)).isClosed
      have hpL : p ∈ Lᶜ := by
        rintro ⟨y, _, hy⟩
        change (h.symm y : X) = p at hy
        exact (h.symm y).property (hy ▸ hp)
      obtain ⟨W, hWp, hWL, hWconn⟩ := hb p hp Lᶜ (hL.isOpen_compl.mem_nhds hpL)
      let A := (Subtype.val : ↥(Sᶜ) → X) ⁻¹' W
      have hA : A ∈ comap (Subtype.val : ↥(Sᶜ) → X) (𝓝 p) := preimage_mem_comap hWp
      have hAc : IsPreconnected A := by
        have heq : A = (Subtype.val : ↥(Sᶜ) → X) ⁻¹' (W \ S) := by
          ext z
          exact ⟨fun hz => ⟨hz, z.property⟩, fun hz => hz.1⟩
        rw [heq]
        refine hWconn.preimage_of_isOpenMap Subtype.val_injective
          hS.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap ?_
        rw [Subtype.range_coe]
        exact fun _ hx => hx.2
      have hAim : IsPreconnected (f '' A) := hAc.image f hf.continuousOn
      have hAcover : f '' A ⊆ ⋃ q : T, U q := by
        rintro _ ⟨x, hx, rfl⟩
        by_contra hxK
        exact hWL hx ⟨h x, hxK, by simp⟩
      have hUdisj : Pairwise (fun i j => Disjoint (U i) (U j)) := by
        intro i j hij
        exact (hdisj i.property j.property (Subtype.coe_injective.ne hij)).mono
          inter_subset_left inter_subset_left
      obtain ⟨q, hq⟩ := preconnected_in_one hAim ((Filter.nonempty_of_mem hA).image f)
        hUopen hUdisj hAcover
      refine ⟨f '' A, Filter.image_mem_map hA, ?_⟩
      intro x hx y hy
      have hx' := Metric.mem_ball.mp (hq hx).2
      have hy' := Metric.mem_ball.mp (hq hy).2
      calc
        dist x y ≤ dist x q + dist y q := dist_triangle_right _ _ _
        _ < ε := by linarith
    exact cauchy_iff_exists_le_nhds.mp hc
  · refine ⟨f ⟨p, hp⟩, ?_⟩
    rw [← Topology.IsInducing.subtypeVal.nhds_eq_comap (⟨p, hp⟩ : ↥(Sᶜ))]
    exact hf.continuousAt.tendsto

end OMA.P_mo_196071_R1_H2

namespace OMA.P_mo_196071_R1_H2

abbrev Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem sphere_punctureBasis (S : Set Sph) (hS : S.Finite) :
    Dense Sᶜ ∧ HasPunctureBasis S := by
  classical
  have basis (p : Sph) (V : Set Sph) (hV : V ∈ 𝓝 p) :
      ∃ U ∈ 𝓝 p, U ⊆ V ∧ IsConnected (U \ (S ∪ {p})) := by
    let e : OpenPartialHomeomorph Sph Plane := chartAt Plane p
    have hep : p ∈ e.source := mem_chart_source _ _
    have hclosed : IsClosed (S \ {p}) := (hS.subset sdiff_subset).isClosed
    have hneigh : (S \ {p})ᶜ ∈ 𝓝 p :=
      hclosed.isOpen_compl.mem_nhds (by simp)
    obtain ⟨O, hO, hOo, hpO⟩ := mem_nhds_iff.mp (inter_mem hV hneigh)
    let B := e '' (e.source ∩ O)
    have hBo : IsOpen B := e.isOpen_image_source_inter hOo
    have hBp : e p ∈ B := ⟨p, ⟨hep, hpO⟩, rfl⟩
    obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.mp hBo (e p) hBp
    have hrT : Metric.ball (e p) r ⊆ e.target :=
      hrB.trans (image_subset_iff.mpr (fun _ hz => e.map_source hz.1))
    let U := e.symm '' Metric.ball (e p) r
    have hUp : p ∈ U := ⟨e p, Metric.mem_ball_self hr, e.left_inv hep⟩
    refine ⟨U, (e.isOpen_image_symm_of_subset_target Metric.isOpen_ball hrT).mem_nhds hUp, ?_, ?_⟩
    · rintro x ⟨y, hy, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hrB hy
      rw [e.left_inv hz.1]
      exact (hO hz.2).1
    have rankPlane : 1 < Module.rank ℝ Plane :=
      Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; decide)
    let b : OpenPartialHomeomorph Plane Plane := OpenPartialHomeomorph.univBall (e p) r
    have hbsource : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
    have hbtarget : b.target = Metric.ball (e p) r := OpenPartialHomeomorph.univBall_target _ hr
    have hbzero : b 0 = e p := OpenPartialHomeomorph.univBall_apply_zero _ _
    have heq : U \ (S ∪ {p}) = (e.symm ∘ b) '' ({0}ᶜ : Set Plane) := by
      ext x
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hx⟩
        have hby : y ∈ b.target := hbtarget.symm ▸ hy
        refine ⟨b.symm y, ?_, congrArg e.symm (b.right_inv hby)⟩
        intro hzero
        have hzy : b.symm y = 0 := hzero
        have hpy : e p = y := by simpa only [hzy, hbzero] using b.right_inv hby
        exact hx (Or.inr (by simpa only [← hpy, e.left_inv hep] using mem_singleton p))
      · rintro ⟨z, hz, rfl⟩
        have hzs : z ∈ b.source := by simp [hbsource]
        have hbz : b z ∈ Metric.ball (e p) r := hbtarget ▸ b.map_source hzs
        have hxp : e.symm (b z) ≠ p := by
          intro h
          have hh : b z = e p := by rw [← h, e.right_inv (hrT hbz)]
          have h0s : (0 : Plane) ∈ b.source := by simp [hbsource]
          exact hz (b.injOn hzs h0s (hh.trans hbzero.symm))
        obtain ⟨w, hw, hwz⟩ := hrB hbz
        have hxe : e.symm (b z) = w := by rw [← hwz, e.left_inv hw.1]
        refine ⟨⟨b z, hbz, rfl⟩, ?_⟩
        intro hx
        rcases hx with hxs | hxp'
        · apply (hO hw.2).2
          exact ⟨hxe ▸ hxs, hxe ▸ hxp⟩
        · exact hxp hxp'
    rw [heq]
    exact (isConnected_compl_singleton_of_one_lt_rank rankPlane 0).image _
      (e.continuousOn_symm.comp (by
        have h := b.continuousOn
        rw [hbsource] at h
        exact h.mono (subset_univ _)) (fun z _ => hrT (hbtarget ▸
          b.map_source (by simp [hbsource]))))
  constructor
  · rw [dense_iff_inter_open]
    intro O hOo hOne
    obtain ⟨p, hp⟩ := hOne
    obtain ⟨U, _, hUO, hUc⟩ := basis p O (hOo.mem_nhds hp)
    obtain ⟨x, hxU, hxS⟩ := hUc.nonempty
    exact ⟨x, hUO hxU, hxS ∘ Or.inl⟩
  · intro p hp V hV
    obtain ⟨U, hUp, hUV, hUc⟩ := basis p V hV
    rw [union_singleton, insert_eq_of_mem hp] at hUc
    exact ⟨U, hUp, hUV, hUc.isPreconnected⟩

end OMA.P_mo_196071_R1_H2

namespace OMA.P_mo_196071_R1_H2

theorem sphere_fill {S T : Set Sph} (hS : S.Finite) (hT : T.Finite)
    (h : ↥(Sᶜ) ≃ₜ ↥(Tᶜ)) :
    ∃ H : Sph ≃ₜ Sph, ∀ x : ↥(Sᶜ), H x = (h x : Sph) := by
  obtain ⟨hdS, hbS⟩ := sphere_punctureBasis S hS
  obtain ⟨hdT, hbT⟩ := sphere_punctureBasis T hT
  let f : Sph → Sph := hdS.extend (fun x => (h x : Sph))
  let g : Sph → Sph := hdT.extend (fun y => (h.symm y : Sph))
  have hf : Continuous f := continuous_fill hS hdS hbS hT h
  have hg : Continuous g := continuous_fill hT hdT hbT hS h.symm
  have hfval (x : ↥(Sᶜ)) : f x = (h x : Sph) :=
    hdS.extend_eq (continuous_subtype_val.comp h.continuous) x
  have hgval (y : ↥(Tᶜ)) : g y = (h.symm y : Sph) :=
    hdT.extend_eq (continuous_subtype_val.comp h.symm.continuous) y
  have hgf : closure (Sᶜ) ⊆ {x | (g ∘ f) x = id x} := by
    apply closure_minimal _ (isClosed_eq (hg.comp hf) continuous_id)
    intro x hx
    change g (f (⟨x, hx⟩ : ↥(Sᶜ))) = x
    rw [hfval, hgval, h.symm_apply_apply]
  have hfg : closure (Tᶜ) ⊆ {y | (f ∘ g) y = id y} := by
    apply closure_minimal _ (isClosed_eq (hf.comp hg) continuous_id)
    intro y hy
    change f (g (⟨y, hy⟩ : ↥(Tᶜ))) = y
    rw [hgval, hfval, h.apply_symm_apply]
  rw [hdS.closure_eq] at hgf
  rw [hdT.closure_eq] at hfg
  exact ⟨⟨⟨f, g, fun x => hgf (mem_univ x), fun y => hfg (mem_univ y)⟩, hf, hg⟩, hfval⟩

end OMA.P_mo_196071_R1_H2

theorem OMA.solution : OMA.R_mo_196071_R1.H2 := by
  intro S T hS hT e
  exact OMA.P_mo_196071_R1_H2.sphere_fill hS hT e
