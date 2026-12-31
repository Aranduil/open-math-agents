import OMAReductions.R_mo_318788_R1_H2_R1_H1_R1

-- Credit: @bigdegenenergy
/-!
Decompose the surface branch mo-318788.R1.H2.R1.H1.R1.H1 into four steps, closing H1, H2, and H3
in Lean and isolating one strictly simpler pure local complex-analysis step H4 in C^2 x C^2:
- H1 (proved): Graph-closure fibers of HolomorphicOffAnalyticSet maps on compact complex manifolds
  are preconnected.
- H2 (proved): Multi-variable bounded Riemann removable singularity across LocalZeros and
  isolated-point Hartogs plus Baire analytic extension across closed countable sets in C^2.
- H3 (proved): Manifold assembly from countable multi-valued fiber loci and TorsionCanonical via
  the global canonical Jacobian cocycle, connected-component maximum modulus constancy, inverse
  function theorem local injectivity, Urysohn elimination of multi-valued fibers, and singular
  homology Betti equality.
- H4 (open, strictly easier than target): Pure local complex-analysis slice-accumulation
  countability on open subsets U_X, U_Y of C^2, with all manifold carriers, finite chart atlases,
  Kahler potentials and Levi positivity, torsion canonical cocycles, and singular homology Betti
  numbers completely eliminated.
-/

namespace OMA.R_mo_318788_R1_H2_R1_H1_R1_H1_R1

open OMA.S_mo_318788 Set Filter Topology
open scoped ContDiff

def H1 : Prop :=
  ∀ {n m l : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y]
    (e : Charts X n m) (g : Charts Y n l) (f : OpenPartialHomeomorph X Y),
    ComplexAtlas e → HolomorphicOffAnalyticSet e g f →
    ∀ x : X, IsPreconnected {y : Y | (x, y) ∈ closure {q : X × Y | q.1 ∈ f.source ∧ f q.1 = q.2}}

def H2 : Prop :=
  (∀ {n r : ℕ} {W : Set (Cn n)}, IsOpen W → ∀ {z₀ : Cn n}, z₀ ∈ W →
    ∀ {Ψ : Cn n → Cn r}, ContDiffOn ℂ ω Ψ W → (¬ ∀ᶠ w in 𝓝 z₀, Ψ w = 0) →
    ∀ {F : Cn n → ℂ}, (∀ w ∈ W, Ψ w ≠ 0 → AnalyticAt ℂ F w) →
    ∀ {M : ℝ}, (∀ w ∈ W, Ψ w ≠ 0 → ‖F w‖ ≤ M) →
    ∃ Φ : Cn n → ℂ, AnalyticAt ℂ Φ z₀ ∧ ∀ᶠ w in 𝓝 z₀, Ψ w ≠ 0 → Φ w = F w) ∧
  (∀ {U S : Set (Cn 2)}, IsOpen U → IsOpen (U \ S) → S.Countable →
    ∀ {h : Cn 2 → ℂ}, AnalyticOnNhd ℂ h (U \ S) →
    ∃ H : Cn 2 → ℂ, AnalyticOnNhd ℂ H U ∧ EqOn H h (U \ S))

def H3 : Prop :=
  ((∀ {n r : ℕ} {W : Set (Cn n)}, IsOpen W → ∀ {z₀ : Cn n}, z₀ ∈ W →
    ∀ {Ψ : Cn n → Cn r}, ContDiffOn ℂ ω Ψ W → (¬ ∀ᶠ w in 𝓝 z₀, Ψ w = 0) →
    ∀ {F : Cn n → ℂ}, (∀ w ∈ W, Ψ w ≠ 0 → AnalyticAt ℂ F w) →
    ∀ {M : ℝ}, (∀ w ∈ W, Ψ w ≠ 0 → ‖F w‖ ≤ M) →
    ∃ Φ : Cn n → ℂ, AnalyticAt ℂ Φ z₀ ∧ ∀ᶠ w in 𝓝 z₀, Ψ w ≠ 0 → Φ w = F w) ∧
  (∀ {U S : Set (Cn 2)}, IsOpen U → IsOpen (U \ S) → S.Countable →
    ∀ {h : Cn 2 → ℂ}, AnalyticOnNhd ℂ h (U \ S) →
    ∃ H : Cn 2 → ℂ, AnalyticOnNhd ℂ H U ∧ EqOn H h (U \ S))) →
  ∀ {m l : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]
    (e : Charts X 2 m) (g : Charts Y 2 l) (f : OpenPartialHomeomorph X Y),
    ComplexAtlas e → ComplexAtlas g →
    TorsionCanonical e → TorsionCanonical g →
    HolomorphicOffAnalyticSet e g f → HolomorphicOffAnalyticSet g e f.symm →
    (∀ x : X, IsPreconnected {y : Y | (x, y) ∈ closure {q : X × Y | q.1 ∈ f.source ∧ f q.1 = q.2}}) →
    (∀ y : Y, IsPreconnected {x : X | (y, x) ∈ closure {q : Y × X | q.1 ∈ f.symm.source ∧ f.symm q.1 = q.2}}) →
    {x : X | ∃ y₁ y₂ : Y, y₁ ≠ y₂ ∧
      (x, y₁) ∈ closure {q : X × Y | q.1 ∈ f.source ∧ f q.1 = q.2} ∧
      (x, y₂) ∈ closure {q : X × Y | q.1 ∈ f.source ∧ f q.1 = q.2}}.Countable →
    {y : Y | ∃ x₁ x₂ : X, x₁ ≠ x₂ ∧
      (y, x₁) ∈ closure {q : Y × X | q.1 ∈ f.symm.source ∧ f.symm q.1 = q.2} ∧
      (y, x₂) ∈ closure {q : Y × X | q.1 ∈ f.symm.source ∧ f.symm q.1 = q.2}}.Countable →
    ∀ k : ℕ, betti X k = betti Y k

def H4 : Prop :=
  ∀ (U_X U_Y Z_X D : Set (Cn 2)) (φ : Cn 2 → Cn 2),
    IsOpen U_X → IsOpen U_Y → IsOpen D → D ⊆ U_X \ Z_X →
    LocalZeros U_X Z_X → U_X ⊆ closure (U_X \ Z_X) →
    ContDiffOn ℂ ω φ D →
    let G_loc : Set (Cn 2 × Cn 2) :=
      (U_X ×ˢ U_Y) ∩ closure {p : Cn 2 × Cn 2 | p.1 ∈ D ∧ φ p.1 = p.2}
    LocalZeros (U_X ×ˢ U_Y) G_loc →
    (∀ z ∈ U_X \ Z_X, ({w : Cn 2 | w ∈ U_Y ∧ (z, w) ∈ G_loc}).Subsingleton) →
    {z : Cn 2 | z ∈ U_X ∧
      ∃ w ∈ U_Y, AccPt w (𝓟 {w' : Cn 2 | w' ∈ U_Y ∧ (z, w') ∈ G_loc})}.Countable

section Combination

private theorem graph_swap_aux {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : OpenPartialHomeomorph X Y) (x : X) (y : Y) :
    (y, x) ∈ closure {q : Y × X | q.1 ∈ f.symm.source ∧ f.symm q.1 = q.2} ↔
      (x, y) ∈ closure {q : X × Y | q.1 ∈ f.source ∧ f q.1 = q.2} := by
  have h : (Homeomorph.prodComm X Y) '' {q : X × Y | q.1 ∈ f.source ∧ f q.1 = q.2} =
      {q : Y × X | q.1 ∈ f.symm.source ∧ f.symm q.1 = q.2} := by
    ext ⟨b, a⟩
    constructor
    · rintro ⟨⟨a', b'⟩, ⟨ha', hab⟩, h⟩
      change (b', a') = (b, a) at h
      cases h
      change f a = b at hab
      change b ∈ f.target ∧ f.symm b = a
      rw [← hab]
      exact ⟨f.map_source ha', f.left_inv ha'⟩
    · rintro ⟨hb, hba⟩
      change f.symm b = a at hba
      subst a
      exact ⟨(f.symm b, b), ⟨f.map_target hb, f.right_inv hb⟩, rfl⟩
  rw [← h, ← (Homeomorph.prodComm X Y).image_closure]
  constructor
  · rintro ⟨⟨a, b⟩, hm, he⟩
    change (b, a) = (y, x) at he
    cases he
    exact hm
  · intro hm
    exact ⟨(x, y), hm, rfl⟩

private theorem graph_on_source_aux {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] (f : OpenPartialHomeomorph X Y) {x : X} {y : Y}
    (hx : x ∈ f.source)
    (h : (x, y) ∈ closure {q : X × Y | q.1 ∈ f.source ∧ f q.1 = q.2}) : f x = y := by
  by_contra hne
  obtain ⟨U, V, hU, hV, hxU, hyV, hd⟩ := t2_separation hne
  have hf := f.continuousOn.continuousAt (f.open_source.mem_nhds hx)
  obtain ⟨W, hWsub, hW, hxW⟩ := mem_nhds_iff.mp
    (inter_mem (f.open_source.mem_nhds hx) (hf.preimage_mem_nhds (hU.mem_nhds hxU)))
  obtain ⟨⟨a, b⟩, hab, ⟨ha, he⟩⟩ := mem_closure_iff.mp h (W ×ˢ V) (hW.prod hV) ⟨hxW, hyV⟩
  exact (disjoint_left.mp hd) (hWsub hab.1).2 (he.symm ▸ hab.2)

private theorem countable_multi_of_h4 (h1 : H1) (h4 : H4)
    {m l : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]
    (e : Charts X 2 m) (g : Charts Y 2 l) (f : OpenPartialHomeomorph X Y)
    (he : ComplexAtlas e) (hg : ComplexAtlas g)
    (hf : HolomorphicOffAnalyticSet e g f)
    (hgraph : ∀ i j, LocalZeros ((e i).target ×ˢ (g j).target)
      {p | ((e i).symm p.1, (g j).symm p.2) ∈
        closure {q : X × Y | q.1 ∈ f.source ∧ f q.1 = q.2}}) :
    {x : X | ∃ y₁ y₂ : Y, y₁ ≠ y₂ ∧
      (x, y₁) ∈ closure {q : X × Y | q.1 ∈ f.source ∧ f q.1 = q.2} ∧
      (x, y₂) ∈ closure {q : X × Y | q.1 ∈ f.source ∧ f q.1 = q.2}}.Countable := by
  let G : Set (X × Y) := closure {q : X × Y | q.1 ∈ f.source ∧ f q.1 = q.2}
  let AccIJ (i : Fin m) (j : Fin l) : Set (Cn 2) :=
    let U_X := (e i).target
    let U_Y := (g j).target
    let Z_X := U_X ∩ (e i).symm ⁻¹' f.sourceᶜ
    let D := U_X ∩ (e i).symm ⁻¹' (f.source ∩ f ⁻¹' (g j).source)
    let φ := g j ∘ f ∘ (e i).symm
    let G_loc := (U_X ×ˢ U_Y) ∩ closure {p : Cn 2 × Cn 2 | p.1 ∈ D ∧ φ p.1 = p.2}
    {z : Cn 2 | z ∈ U_X ∧ ∃ w ∈ U_Y, AccPt w (𝓟 {w' : Cn 2 | w' ∈ U_Y ∧ (z, w') ∈ G_loc})}
  have hGloc_eq : ∀ (i : Fin m) (j : Fin l),
      ((e i).target ×ˢ (g j).target) ∩
        closure {p : Cn 2 × Cn 2 |
          p.1 ∈ ((e i).target ∩ (e i).symm ⁻¹' (f.source ∩ f ⁻¹' (g j).source)) ∧
          (g j ∘ f ∘ (e i).symm) p.1 = p.2} =
      {p : Cn 2 × Cn 2 | p ∈ (e i).target ×ˢ (g j).target ∧
        ((e i).symm p.1, (g j).symm p.2) ∈ G} := by
    intro i j
    ext ⟨z, w⟩
    simp only [mem_inter_iff, mem_prod]
    change (z ∈ (e i).target ∧ w ∈ (g j).target) ∧ _ ↔
      (z ∈ (e i).target ∧ w ∈ (g j).target) ∧ ((e i).symm z, (g j).symm w) ∈ G
    constructor
    · rintro ⟨⟨hzt, hwt⟩, hcl⟩
      refine ⟨⟨hzt, hwt⟩, ?_⟩
      rw [mem_closure_iff]
      intro N hNo hxyN
      obtain ⟨O_X, O_Y, hOX, hOY, hxOX, hyOY, hprod⟩ :=
        isOpen_prod_iff.1 hNo ((e i).symm z) ((g j).symm w) hxyN
      let A := (e i).target ∩ (e i).symm ⁻¹' O_X
      let B := (g j).target ∩ (g j).symm ⁻¹' O_Y
      have hAo : IsOpen A := (e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target hOX
      have hBo : IsOpen B := (g j).symm.continuousOn.isOpen_inter_preimage (g j).open_target hOY
      obtain ⟨⟨z', w'⟩, ⟨hz'A, hw'B⟩, ⟨⟨hz't, hz'f, hfz'g⟩, hφ_eq⟩⟩ :=
        mem_closure_iff.1 hcl (A ×ˢ B) (hAo.prod hBo) ⟨⟨hzt, hxOX⟩, ⟨hwt, hyOY⟩⟩
      dsimp only at hz't hz'f hfz'g hφ_eq
      have hfa_eq : (g j).symm w' = f ((e i).symm z') := by
        rw [← hφ_eq]; exact (g j).left_inv hfz'g
      have hfa_OY : f ((e i).symm z') ∈ O_Y := hfa_eq ▸ hw'B.2
      exact ⟨((e i).symm z', f ((e i).symm z')), hprod ⟨hz'A.2, hfa_OY⟩, hz'f, rfl⟩
    · rintro ⟨⟨hzt, hwt⟩, hxyG⟩
      refine ⟨⟨hzt, hwt⟩, ?_⟩
      rw [mem_closure_iff]
      intro N hNo hzwN
      obtain ⟨A₀, B₀, hA₀, hB₀, hzA₀, hwB₀, hprod⟩ := isOpen_prod_iff.1 hNo z w hzwN
      let A := A₀ ∩ (e i).target
      let B := B₀ ∩ (g j).target
      have hOX : IsOpen ((e i).symm '' A) :=
        (e i).symm.isOpen_image_of_subset_source (hA₀.inter (e i).open_target) inter_subset_right
      have hOY : IsOpen ((g j).symm '' B) :=
        (g j).symm.isOpen_image_of_subset_source (hB₀.inter (g j).open_target) inter_subset_right
      have hxOX : (e i).symm z ∈ (e i).symm '' A := ⟨z, ⟨hzA₀, hzt⟩, rfl⟩
      have hyOY : (g j).symm w ∈ (g j).symm '' B := ⟨w, ⟨hwB₀, hwt⟩, rfl⟩
      obtain ⟨⟨a, b⟩, ⟨⟨z', hz'A, rfl⟩, ⟨w', hw'B, rfl⟩⟩, ⟨haf, hfab⟩⟩ :=
        mem_closure_iff.1 hxyG (((e i).symm '' A) ×ˢ ((g j).symm '' B)) (hOX.prod hOY) ⟨hxOX, hyOY⟩
      dsimp only at haf hfab
      have hfg_src : f ((e i).symm z') ∈ (g j).source := by
        rw [hfab]; exact (g j).map_target hw'B.2
      have hφ_eq : (g j ∘ f ∘ (e i).symm) z' = w' := by
        simp only [Function.comp_apply, hfab, (g j).right_inv hw'B.2]
      exact ⟨(z', w'), hprod ⟨hz'A.1, hw'B.1⟩, ⟨hz'A.2, haf, hfg_src⟩, hφ_eq⟩
  have hAcc_cnt : ∀ (i : Fin m) (j : Fin l), (AccIJ i j).Countable := by
    intro i j
    let U_X := (e i).target
    let U_Y := (g j).target
    let Z_X := U_X ∩ (e i).symm ⁻¹' f.sourceᶜ
    let D := U_X ∩ (e i).symm ⁻¹' (f.source ∩ f ⁻¹' (g j).source)
    let φ := g j ∘ f ∘ (e i).symm
    have hDo : IsOpen D :=
      (e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target
        (f.continuousOn.isOpen_inter_preimage f.open_source (g j).open_source)
    have hD_sub : D ⊆ U_X \ Z_X := fun z hz => ⟨hz.1, fun h => h.2 hz.2.1⟩
    have hZX_lz : LocalZeros U_X Z_X := by
      intro z hz
      obtain ⟨W, r, F, hWo, hzW, hWt, hF, hzero⟩ := (hf.2 i).1 z hz
      refine ⟨W, r, F, hWo, hzW, hWt, hF, fun w hw => ?_⟩
      exact ⟨fun h => (hzero w hw).1 h.2, fun h => ⟨hWt hw, (hzero w hw).2 h⟩⟩
    have hUX_dense : U_X ⊆ closure (U_X \ Z_X) := by
      intro z hz
      rw [mem_closure_iff]
      intro B hBo hzB
      let B' := B ∩ U_X
      have hO : IsOpen ((e i).symm '' B') :=
        (e i).symm.isOpen_image_of_subset_source (hBo.inter (e i).open_target) inter_subset_right
      obtain ⟨a, ⟨w, hwB', rfl⟩, haf⟩ :=
        hf.1.inter_open_nonempty _ hO ⟨(e i).symm z, z, ⟨hzB, hz⟩, rfl⟩
      exact ⟨w, hwB'.1, hwB'.2, fun h => h.2 haf⟩
    have hGloc_lz : LocalZeros (U_X ×ˢ U_Y)
        ((U_X ×ˢ U_Y) ∩ closure {p : Cn 2 × Cn 2 | p.1 ∈ D ∧ φ p.1 = p.2}) := by
      rw [hGloc_eq i j]
      intro p hp
      obtain ⟨W, r, F, hWo, hpW, hWt, hF, hzero⟩ := hgraph i j p hp
      refine ⟨W, r, F, hWo, hpW, hWt, hF, fun q hq => ?_⟩
      exact ⟨fun h => (hzero q hq).1 h.2, fun h => ⟨hWt hq, (hzero q hq).2 h⟩⟩
    have hGloc_sub : ∀ z ∈ U_X \ Z_X,
        ({w : Cn 2 | w ∈ U_Y ∧ (z, w) ∈
          ((U_X ×ˢ U_Y) ∩ closure {p : Cn 2 × Cn 2 | p.1 ∈ D ∧ φ p.1 = p.2})}).Subsingleton := by
      rw [hGloc_eq i j]
      rintro z ⟨hzt, hzZ⟩ w₁ ⟨hw₁t, _, hw₁G⟩ w₂ ⟨hw₂t, _, hw₂G⟩
      have haf : (e i).symm z ∈ f.source := by
        by_contra hnf; exact hzZ ⟨hzt, hnf⟩
      have h1 := graph_on_source_aux f haf hw₁G
      have h2 := graph_on_source_aux f haf hw₂G
      exact (g j).symm.injOn hw₁t hw₂t (h1.symm.trans h2)
    exact h4 U_X U_Y Z_X D φ (e i).open_target (g j).open_target hDo hD_sub
      hZX_lz hUX_dense ((hf.2 i).2 j) hGloc_lz hGloc_sub
  have hsub_union : {x : X | ∃ y₁ y₂ : Y, y₁ ≠ y₂ ∧ (x, y₁) ∈ G ∧ (x, y₂) ∈ G} ⊆
      ⋃ (i : Fin m) (j : Fin l), (e i).symm '' AccIJ i j := by
    rintro x ⟨y₁, y₂, hne12, hy₁, hy₂⟩
    obtain ⟨i, hxi⟩ := he.1 x
    obtain ⟨j, hy₁j⟩ := hg.1 y₁
    refine mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, e i x, ?_, (e i).left_inv hxi⟩⟩
    dsimp only [AccIJ]
    rw [hGloc_eq i j]
    refine ⟨(e i).map_source hxi, g j y₁, (g j).map_source hy₁j, ?_⟩
    rw [accPt_iff_nhds]
    intro B hB_nhds
    obtain ⟨B₀, hB₀_sub, hB₀_o, hwB₀⟩ := mem_nhds_iff.1 hB_nhds
    let O_Y : Set Y := (g j).source ∩ g j ⁻¹' B₀
    have hOYo : IsOpen O_Y := (g j).continuousOn.isOpen_inter_preimage (g j).open_source hB₀_o
    have hy₁O : y₁ ∈ O_Y := ⟨hy₁j, hwB₀⟩
    let Gx : Set Y := {y : Y | (x, y) ∈ G}
    have hGx_pre : IsPreconnected Gx := h1 e g f he hf x
    have hex_y' : ∃ y' ∈ Gx, y' ∈ O_Y ∧ y' ≠ y₁ := by
      by_contra hno
      push Not at hno
      have hcov : Gx ⊆ O_Y ∪ ({y₁}ᶜ : Set Y) := fun y _ => by
        by_cases h : y ∈ O_Y
        · exact Or.inl h
        · exact Or.inr fun hy => h (hy.symm ▸ hy₁O)
      have hne1 : (Gx ∩ O_Y).Nonempty := ⟨y₁, hy₁, hy₁O⟩
      have hne2 : (Gx ∩ {y₁}ᶜ).Nonempty := ⟨y₂, hy₂, hne12.symm⟩
      obtain ⟨y', hy'G, hy'O, hy'ne⟩ :=
        hGx_pre O_Y ({y₁}ᶜ) hOYo isClosed_singleton.isOpen_compl hcov hne1 hne2
      exact hy'ne (hno y' hy'G hy'O)
    obtain ⟨y', hy'G, hy'O, hy'ne⟩ := hex_y'
    refine ⟨g j y', ⟨hB₀_sub hy'O.2, (g j).map_source hy'O.1, ⟨(e i).map_source hxi, (g j).map_source hy'O.1⟩, ?_⟩, ?_⟩
    · simpa [Gx, (e i).left_inv hxi, (g j).left_inv hy'O.1] using hy'G
    · intro heq
      exact hy'ne ((g j).injOn hy'O.1 hy₁j heq)
  exact (( countable_iUnion fun i => countable_iUnion fun j => (hAcc_cnt i j).image _ ).mono hsub_union)

end Combination

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_318788_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 m l _ X Y _ _ _ _ _ _ e g he hg _ _ ce cg hb k
  obtain ⟨f, hf, hfs, hgraph⟩ := hb
  have hgraph' : ∀ j i, LocalZeros ((g j).target ×ˢ (e i).target)
      {p | ((g j).symm p.1, (e i).symm p.2) ∈
        closure {q : Y × X | q.1 ∈ f.symm.source ∧ f.symm q.1 = q.2}} := by
    intro j i p hp
    obtain ⟨W, r, F, hWo, hpW, hWt, hF, hz⟩ := hgraph i j p.swap ⟨hp.2, hp.1⟩
    have hd : ContDiff ℂ ω (Prod.swap : Cn 2 × Cn 2 → Cn 2 × Cn 2) :=
      contDiff_snd.prodMk contDiff_fst
    refine ⟨Prod.swap ⁻¹' W, r, F ∘ Prod.swap, hWo.preimage hd.continuous, hpW,
      fun _ hw => ⟨(hWt hw).2, (hWt hw).1⟩, hF.comp hd.contDiffOn (fun _ hw => hw), ?_⟩
    intro w hw
    exact (graph_swap_aux f _ _).trans (hz w.swap hw)
  exact h3 h2 e g f he hg ce cg hf hfs (h1 e g f he hf) (h1 g e f.symm hg hfs)
    (countable_multi_of_h4 h1 h4 e g f he hg hf hgraph)
    (countable_multi_of_h4 h1 h4 g e f.symm hg he hfs hgraph') k

end OMA.R_mo_318788_R1_H2_R1_H1_R1_H1_R1
