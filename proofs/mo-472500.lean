import OMAStatements.S_mo_472500
import Mathlib

-- Credit: @bigdegenenergy

namespace BrutePL

open OMA.S_mo_472500 CategoryTheory TopologicalSpace

section Geometry

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

lemma polyhedron_univ : Polyhedron (Set.univ : Set E) :=
  ⟨0, Fin.elim0, fun _ => by simp⟩

lemma polyhedron_inter {s t : Set E} (hs : Polyhedron s) (ht : Polyhedron t) :
    Polyhedron (s ∩ t) := by
  obtain ⟨k₁, l₁, h₁⟩ := hs
  obtain ⟨k₂, l₂, h₂⟩ := ht
  refine ⟨k₁ + k₂, Fin.addCases l₁ l₂, fun x => ?_⟩
  rw [Set.mem_inter_iff, h₁, h₂, Fin.forall_fin_add]
  simp

lemma polyhedron_preimage
    {s : Set F} (hs : Polyhedron s) (a : E →ᵃ[ℝ] F) :
    Polyhedron (a ⁻¹' s) := by
  obtain ⟨k, l, h⟩ := hs
  exact ⟨k, fun j => (l j).comp a, fun x => h (a x)⟩

lemma locallyPL_const_affine {D : Type} [TopologicalSpace D] (s : Set D) (e : D → E)
    (a : E →ᵃ[ℝ] F) : LocallyPL s e (fun y => a (e y)) := by
  intro x _
  exact ⟨Set.univ, isOpen_univ, trivial, 1, fun _ => Set.univ, fun _ => a,
    fun _ => polyhedron_univ, fun _ _ => ⟨0, trivial⟩, fun _ _ _ _ => rfl⟩

lemma locallyPL_comp {D₁ D₂ E₁ E₂ E₃ : Type} [TopologicalSpace D₁] [TopologicalSpace D₂]
    [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂] [AddCommGroup E₃] [Module ℝ E₃]
    {s₁ : Set D₁} {s₂ : Set D₂} {e₁ : D₁ → E₁} {e₂ : D₂ → E₂}
    {f : D₁ → D₂} {g : D₂ → E₃}
    (hs₁o : IsOpen s₁) (hfc : ContinuousOn f s₁) (hfmem : ∀ x ∈ s₁, f x ∈ s₂)
    (hf : LocallyPL s₁ e₁ (e₂ ∘ f)) (hg : LocallyPL s₂ e₂ g) :
    LocallyPL s₁ e₁ (g ∘ f) := by
  intro x hx
  obtain ⟨U₁, hU₁o, hxU₁, k₁, P₁, a₁, hP₁, hcov₁, haff₁⟩ := hf x hx
  obtain ⟨U₂, hU₂o, hfxU₂, k₂, P₂, a₂, hP₂, hcov₂, haff₂⟩ := hg (f x) (hfmem x hx)
  refine ⟨U₁ ∩ (s₁ ∩ f ⁻¹' U₂), hU₁o.inter (hfc.isOpen_inter_preimage hs₁o hU₂o), ⟨hxU₁, hx, hfxU₂⟩, ?_⟩
  refine ⟨k₁ * k₂, fun p => P₁ (finProdFinEquiv.symm p).1 ∩
      (a₁ (finProdFinEquiv.symm p).1) ⁻¹' P₂ (finProdFinEquiv.symm p).2,
    fun p => (a₂ (finProdFinEquiv.symm p).2).comp (a₁ (finProdFinEquiv.symm p).1),
    fun p => polyhedron_inter (hP₁ (finProdFinEquiv.symm p).1)
      (polyhedron_preimage (hP₂ (finProdFinEquiv.symm p).2) (a₁ (finProdFinEquiv.symm p).1)), ?_, ?_⟩
  · intro y ⟨⟨hyU₁, _, hyU₂⟩, hys₁⟩
    obtain ⟨i, hi⟩ := hcov₁ y ⟨hyU₁, hys₁⟩
    obtain ⟨j, hj⟩ := hcov₂ (f y) ⟨hyU₂, hfmem y hys₁⟩
    refine ⟨finProdFinEquiv (i, j), ?_⟩
    dsimp only
    rw [Equiv.symm_apply_apply]
    refine ⟨hi, ?_⟩
    change a₁ i (e₁ y) ∈ P₂ j
    rw [← haff₁ i y ⟨hyU₁, hys₁⟩ hi]
    exact hj
  · intro p y ⟨⟨hyU₁, _, hyU₂⟩, hys₁⟩ hp
    have heq : (e₂ ∘ f) y = a₁ (finProdFinEquiv.symm p).1 (e₁ y) :=
      haff₁ _ y ⟨hyU₁, hys₁⟩ hp.1
    change g (f y) = a₂ (finProdFinEquiv.symm p).2 (a₁ (finProdFinEquiv.symm p).1 (e₁ y))
    rw [← heq]
    refine haff₂ _ (f y) ⟨hyU₂, ?_⟩ ?_
    · exact hfmem y hys₁
    · change e₂ (f y) ∈ P₂ (finProdFinEquiv.symm p).2
      dsimp only [Function.comp_apply] at heq
      rw [heq]
      exact hp.2

lemma plMap_comp {A : Charts X} {B : Charts Y} {C : Charts Z}
    (hB : PLManifold B) {f : X → Y} {g : Y → Z}
    (hf : PLMap A B f) (hg : PLMap B C g) : PLMap A C (g ∘ f) := by
  refine ⟨hg.1.comp hf.1, fun φ hφ χ hχ z hz => ?_⟩
  obtain ⟨ψ, hψ, hfzψ⟩ := hB.2.2.1 (f (φ.symm z))
  let s₀ := φ.target ∩ (f ∘ φ.symm) ⁻¹' ψ.source
  have hs₀_open : IsOpen s₀ := by
    have hcont : ContinuousOn (f ∘ φ.symm) φ.target :=
      hf.1.continuousOn.comp φ.continuousOn_symm (fun _ h => φ.map_target h)
    exact hcont.isOpen_inter_preimage φ.open_target ψ.open_source
  have hmem : z ∈ s₀ ∩ (g ∘ f ∘ φ.symm) ⁻¹' χ.source := ⟨⟨hz.1, hfzψ⟩, hz.2⟩
  have hloc₁ : LocallyPL s₀ Subtype.val (fun w => (ψ (f (φ.symm w))).val) :=
    hf.2 φ hφ ψ hψ
  have hloc₂ : LocallyPL (ψ.target ∩ (g ∘ ψ.symm) ⁻¹' χ.source) Subtype.val
      (fun w => (χ (g (ψ.symm w))).val) :=
    hg.2 ψ hψ χ hχ
  have hcont_map : ContinuousOn (fun w : HalfSpace A.dim => ψ (f (φ.symm w)))
      (s₀ ∩ (g ∘ f ∘ φ.symm) ⁻¹' χ.source) := by
    refine ContinuousOn.mono ?_ Set.inter_subset_left
    exact ψ.continuousOn.comp (hf.1.continuousOn.comp (φ.continuousOn_symm.mono Set.inter_subset_left)
      (fun _ h => φ.map_target h.1)) (fun _ h => h.2)
  have hmap_mem : ∀ w ∈ s₀ ∩ (g ∘ f ∘ φ.symm) ⁻¹' χ.source,
      ψ (f (φ.symm w)) ∈ ψ.target ∩ (g ∘ ψ.symm) ⁻¹' χ.source := by
    intro w ⟨⟨_, hwψ⟩, hwχ⟩
    refine ⟨ψ.map_source hwψ, ?_⟩
    change g (ψ.symm (ψ (f (φ.symm w)))) ∈ χ.source
    erw [ψ.left_inv hwψ]
    exact hwχ
  have hloc₁' : LocallyPL (s₀ ∩ (g ∘ f ∘ φ.symm) ⁻¹' χ.source) Subtype.val
      (Subtype.val ∘ fun w => ψ (f (φ.symm w))) := by
    intro w hw
    obtain ⟨U, hUo, hwU, k, P, a, hP, hcov, haff⟩ := hloc₁ w hw.1
    exact ⟨U, hUo, hwU, k, P, a, hP, fun y hy => hcov y ⟨hy.1, hy.2.1⟩,
      fun i y hy hi => haff i y ⟨hy.1, hy.2.1⟩ hi⟩
  have hcomp := locallyPL_comp (hs₁o := by
    have hcont : ContinuousOn (g ∘ f ∘ φ.symm) s₀ :=
      (hg.1.comp hf.1).continuousOn.comp (φ.continuousOn_symm.mono Set.inter_subset_left)
        (fun _ h => φ.map_target h.1)
    exact hcont.isOpen_inter_preimage hs₀_open χ.open_source) hcont_map hmap_mem hloc₁' hloc₂
  obtain ⟨U, hUo, hzU, k, P, a, hP, hcov, haff⟩ := hcomp z hmem
  refine ⟨U ∩ s₀, hUo.inter hs₀_open, ⟨hzU, hz.1, hfzψ⟩, k, P, a, hP, ?_, ?_⟩
  · intro y ⟨⟨hyU, hys₀⟩, hy⟩
    exact hcov y ⟨hyU, hys₀, hy.2⟩
  · intro i y ⟨⟨hyU, hys₀⟩, hy⟩ hyP
    have hval := haff i y ⟨hyU, hys₀, hy.2⟩ hyP
    dsimp only [Function.comp_apply] at hval ⊢
    erw [ψ.left_inv hys₀.2] at hval
    exact hval

end Geometry

section Presentation

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev transportCharts (h : X ≃ₜ Y) (B : Charts X) : Charts Y where
  dim := B.dim
  charts := (fun φ => h.symm.toOpenPartialHomeomorph.trans φ) '' B.charts

lemma plMap_transport_fwd (h : X ≃ₜ Y) (B : Charts X) (hBid : PLMap B B id) :
    PLMap B (transportCharts h B) h := by
  refine ⟨h.continuous, ?_⟩
  rintro φ hφ _ ⟨ψ, hψ, rfl⟩
  dsimp only
  have h1 : φ.target ∩ (h ∘ φ.symm) ⁻¹' (h.symm.toOpenPartialHomeomorph.trans ψ).source =
      φ.target ∩ (id ∘ φ.symm) ⁻¹' ψ.source := by
    ext w
    simp [OpenPartialHomeomorph.trans_source]
  rw [h1]
  have h2 : (fun z => ((h.symm.toOpenPartialHomeomorph.trans ψ) (h (φ.symm z))).val) =
      (fun z => (ψ (id (φ.symm z))).val) := by
    ext z i
    simp
  rw [h2]
  exact hBid.2 φ hφ ψ hψ

lemma plMap_transport_bwd (h : X ≃ₜ Y) (B : Charts X) (hBid : PLMap B B id) :
    PLMap (transportCharts h B) B h.symm := by
  refine ⟨h.symm.continuous, ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩ ψ hψ
  dsimp only
  have h1 : (h.symm.toOpenPartialHomeomorph.trans φ).target ∩
      (h.symm ∘ (h.symm.toOpenPartialHomeomorph.trans φ).symm) ⁻¹' ψ.source =
      φ.target ∩ (id ∘ φ.symm) ⁻¹' ψ.source := by
    ext w
    simp [OpenPartialHomeomorph.trans_target]
  rw [h1]
  have h2 : (fun z => (ψ (h.symm ((h.symm.toOpenPartialHomeomorph.trans φ).symm z))).val) =
      (fun z => (ψ (id (φ.symm z))).val) := by
    ext z i
    simp
  rw [h2]
  exact hBid.2 φ hφ ψ hψ

lemma plManifold_transport (h : X ≃ₜ Y) (B : Charts X) (hB : PLManifold B) :
    PLManifold (transportCharts h B) := by
  haveI : T2Space X := hB.1
  haveI : SecondCountableTopology X := hB.2.1
  refine ⟨h.symm.isEmbedding.t2Space, h.symm.isEmbedding.secondCountableTopology, fun y => ?_, ?_⟩
  · obtain ⟨φ, hφ, hx⟩ := hB.2.2.1 (h.symm y)
    exact ⟨h.symm.toOpenPartialHomeomorph.trans φ, ⟨φ, hφ, rfl⟩, by simpa⟩
  · refine ⟨continuous_id, ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩
    dsimp only
    have h1 : (h.symm.toOpenPartialHomeomorph.trans φ).target ∩
        (id ∘ (h.symm.toOpenPartialHomeomorph.trans φ).symm) ⁻¹'
          (h.symm.toOpenPartialHomeomorph.trans ψ).source =
        φ.target ∩ (id ∘ φ.symm) ⁻¹' ψ.source := by
      ext w
      simp [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.trans_source]
    rw [h1]
    have h2 : (fun z => ((h.symm.toOpenPartialHomeomorph.trans ψ)
        (id ((h.symm.toOpenPartialHomeomorph.trans φ).symm z))).val) =
        (fun z => (ψ (id (φ.symm z))).val) := by
      ext z i
      simp
    rw [h2]
    exact hB.2.2.2.2 φ hφ ψ hψ

lemma exists_inj_set_nat (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] :
    ∃ e : X → Set ℕ, Function.Injective e := by
  obtain ⟨b, hb_count, _, hb_basis⟩ := TopologicalSpace.exists_countable_basis X
  haveI : Countable b := hb_count.to_subtype
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat b
  refine ⟨fun x => {n | ∃ s : b, f s = n ∧ x ∈ s.1}, fun x y hxy => ?_⟩
  by_contra hne
  obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := t2_separation hne
  obtain ⟨s, hsb, hxs, hsU⟩ := hb_basis.isOpen_iff.mp hUo x hxU
  have hmem : f ⟨s, hsb⟩ ∈ (fun z => {n | ∃ s : b, f s = n ∧ z ∈ s.1}) x := ⟨⟨s, hsb⟩, rfl, hxs⟩
  rw [hxy] at hmem
  obtain ⟨t, htf, hyt⟩ := hmem
  have hts : t = ⟨s, hsb⟩ := hf htf
  subst hts
  exact hUV.le_bot ⟨hsU hyt, hyV⟩

structure PLObj : Type where
  carrier : Set (Set ℕ)
  top : TopologicalSpace carrier
  charts : @Charts carrier top
  isManifold : @PLManifold carrier top charts

def PLHom (c d : PLObj) : Type :=
  { f : c.carrier → d.carrier // @PLMap c.carrier d.carrier c.top d.top c.charts d.charts f }

instance : SmallCategory PLObj where
  Hom := PLHom
  id c := ⟨id, c.isManifold.2.2.2⟩
  comp {c d e} f g :=
    ⟨g.1 ∘ f.1, @plMap_comp c.carrier d.carrier e.carrier c.top d.top e.top
      c.charts d.charts e.charts d.isManifold f.1 g.1 f.2 g.2⟩

instance (c : PLObj) : TopologicalSpace c.carrier := c.top

def plForget : PLObj ⥤ TopCat.{0} where
  obj c := @TopCat.of c.carrier c.top
  map {c d} f := @TopCat.ofHom c.carrier d.carrier c.top d.top ⟨f.1, f.2.1⟩

lemma plForget_presents : PresentsPL plForget (fun c => c.charts) := by
  refine ⟨fun c => c.isManifold, ?_, ?_, ?_⟩
  · refine ⟨fun {c d} f g hfg => ?_⟩
    apply Subtype.ext
    funext x
    have h := ConcreteCategory.congr_hom hfg x
    dsimp [plForget] at h
    exact h
  · intro c d f
    constructor
    · intro hf
      refine ⟨⟨f, hf⟩, fun x => ?_⟩
      dsimp [plForget]
      rfl
    · rintro ⟨g, hg⟩
      have hfeq : f = g.1 := funext (fun x => by
        have h := (hg x).symm
        dsimp [plForget] at h
        exact h)
      rw [hfeq]
      exact g.2
  · intro M B hB
    haveI : T2Space M := hB.1
    haveI : SecondCountableTopology M := hB.2.1
    obtain ⟨e, he⟩ := exists_inj_set_nat M
    let S : Set (Set ℕ) := Set.range e
    let eqv : M ≃ S := Equiv.ofInjective e he
    let τS : TopologicalSpace S := TopologicalSpace.coinduced eqv inferInstance
    let h : M ≃ₜ S :=
      { toEquiv := eqv
        continuous_toFun := continuous_coinduced_rng
        continuous_invFun := continuous_def.mpr (fun s hs => by
          change IsOpen (eqv ⁻¹' (eqv.symm ⁻¹' s))
          rw [← Set.preimage_comp]
          have hcomp : eqv.symm ∘ eqv = id := funext eqv.symm_apply_apply
          simpa [hcomp] using hs) }
    let A : Charts S := @transportCharts M S inferInstance τS h B
    have hA : @PLManifold S τS A := @plManifold_transport M S inferInstance τS h B hB
    let c : PLObj := ⟨S, τS, A, hA⟩
    refine ⟨c, h, ?_, ?_⟩
    · exact @plMap_transport_fwd M S inferInstance τS h B hB.2.2.2
    · exact @plMap_transport_bwd M S inferInstance τS h B hB.2.2.2

end Presentation

section Interval

private abbrev I01 := ↥(Set.Icc (0 : ℝ) 1)

private noncomputable def chartLeft : OpenPartialHomeomorph I01 (HalfSpace 1) where
  toFun t := ⟨fun _ => t.1, fun _ _ => t.2.1⟩
  invFun v := ⟨max 0 (min 1 (v.1 0)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  source := {t : I01 | t.1 < 1}
  target := {v : HalfSpace 1 | v.1 0 < 1}
  map_source' t ht := ht
  map_target' v hv := by
    change max 0 (min 1 (v.1 0)) < 1
    rw [max_lt_iff]
    exact ⟨zero_lt_one, min_lt_iff.mpr (Or.inr hv)⟩
  left_inv' t ht := by
    ext
    dsimp
    rw [min_eq_right t.2.2, max_eq_right t.2.1]
  right_inv' v hv := by
    ext i
    fin_cases i
    dsimp
    have hv0 : 0 ≤ v.1 0 := v.2 0 rfl
    have hv1 : v.1 0 ≤ 1 := le_of_lt hv
    rw [min_eq_right hv1, max_eq_right hv0]
  open_source := isOpen_lt continuous_subtype_val continuous_const
  open_target := isOpen_lt ((continuous_apply 0).comp continuous_subtype_val) continuous_const
  continuousOn_toFun := ((continuous_pi fun _ => continuous_subtype_val).subtype_mk _).continuousOn
  continuousOn_invFun := ((continuous_const.max (continuous_const.min
    ((continuous_apply 0).comp continuous_subtype_val))).subtype_mk _).continuousOn

private noncomputable def chartRight : OpenPartialHomeomorph I01 (HalfSpace 1) where
  toFun t := ⟨fun _ => 1 - t.1, fun _ _ => sub_nonneg.mpr t.2.2⟩
  invFun v := ⟨max 0 (min 1 (1 - v.1 0)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  source := {t : I01 | 0 < t.1}
  target := {v : HalfSpace 1 | v.1 0 < 1}
  map_source' t ht := by
    change 1 - t.1 < 1
    linarith [show (0 : ℝ) < t.1 from ht]
  map_target' v hv := by
    change 0 < max 0 (min 1 (1 - v.1 0))
    rw [lt_max_iff]
    right
    exact lt_min zero_lt_one (sub_pos.mpr hv)
  left_inv' t ht := by
    ext
    dsimp
    have h1 : 1 - (1 - t.1) = t.1 := by ring
    rw [h1, min_eq_right t.2.2, max_eq_right t.2.1]
  right_inv' v hv := by
    ext i
    fin_cases i
    dsimp
    have hv0 : 0 ≤ v.1 0 := v.2 0 rfl
    have hle : 1 - v.1 0 ≤ 1 := by linarith
    have hge : 0 ≤ 1 - v.1 0 := by linarith [show v.1 0 ≤ 1 from le_of_lt hv]
    rw [min_eq_right hle, max_eq_right hge]
    ring
  open_source := isOpen_lt continuous_const continuous_subtype_val
  open_target := isOpen_lt ((continuous_apply 0).comp continuous_subtype_val) continuous_const
  continuousOn_toFun := ((continuous_pi fun _ => continuous_const.sub continuous_subtype_val).subtype_mk _).continuousOn
  continuousOn_invFun := ((continuous_const.max (continuous_const.min
    (continuous_const.sub ((continuous_apply 0).comp continuous_subtype_val)))).subtype_mk _).continuousOn

private noncomputable abbrev intervalCharts : Charts I01 where
  dim := 1
  charts := {chartLeft, chartRight}

private noncomputable def flipAffine : (Fin 1 → ℝ) →ᵃ[ℝ] (Fin 1 → ℝ) :=
  AffineMap.const ℝ (Fin 1 → ℝ) (fun _ : Fin 1 => (1 : ℝ)) - AffineMap.id ℝ (Fin 1 → ℝ)

private lemma locallyPL_on_of_affine {D E F : Type} [TopologicalSpace D]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {s : Set D} {e : D → E} {f : D → F} (a : E →ᵃ[ℝ] F)
    (h : ∀ y ∈ s, f y = a (e y)) : LocallyPL s e f := by
  intro x _
  exact ⟨Set.univ, isOpen_univ, trivial, 1, fun _ => Set.univ, fun _ => a,
    fun _ => polyhedron_univ, fun _ _ => ⟨0, trivial⟩, fun _ y hy _ => h y hy.2⟩

private lemma intervalCharts_manifold : PLManifold intervalCharts := by
  refine ⟨inferInstance, inferInstance, fun t => ?_, continuous_id, ?_⟩
  · by_cases ht : t.1 < 1
    · exact ⟨chartLeft, Set.mem_insert _ _, ht⟩
    · refine ⟨chartRight, Set.mem_insert_of_mem _ rfl, ?_⟩
      change 0 < t.1
      have := t.2.1
      linarith
  · intro φ hφ ψ hψ
    rcases hφ with rfl | rfl <;> rcases hψ with rfl | rfl
    · refine locallyPL_on_of_affine (AffineMap.id ℝ (Fin 1 → ℝ)) (fun y hy => ?_)
      ext i
      fin_cases i
      change max 0 (min 1 (y.1 0)) = y.1 0
      have hy0 : 0 ≤ y.1 0 := y.2 0 rfl
      have hy1 : y.1 0 ≤ 1 := le_of_lt hy.1
      rw [min_eq_right hy1, max_eq_right hy0]
    · refine locallyPL_on_of_affine flipAffine (fun y hy => ?_)
      ext i
      fin_cases i
      dsimp [chartLeft, chartRight, flipAffine]
      have hy0 : 0 ≤ y.1 0 := y.2 0 rfl
      have hy1 : y.1 0 ≤ 1 := le_of_lt hy.1
      rw [min_eq_right hy1, max_eq_right hy0]
    · refine locallyPL_on_of_affine flipAffine (fun y hy => ?_)
      ext i
      fin_cases i
      dsimp [chartLeft, chartRight, flipAffine]
      have hy0 : 0 ≤ y.1 0 := y.2 0 rfl
      have hy1 : y.1 0 ≤ 1 := le_of_lt hy.1
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    · refine locallyPL_on_of_affine (AffineMap.id ℝ (Fin 1 → ℝ)) (fun y hy => ?_)
      ext i
      fin_cases i
      change 1 - max 0 (min 1 (1 - y.1 0)) = y.1 0
      have hy0 : 0 ≤ y.1 0 := y.2 0 rfl
      have hy1 : y.1 0 ≤ 1 := le_of_lt hy.1
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      ring

private lemma intervalCharts_standard : StandardInterval intervalCharts := by
  refine ⟨Homeomorph.refl I01, fun φ hφ => ?_⟩
  rcases hφ with rfl | rfl
  · constructor
    · refine locallyPL_on_of_affine
          ((LinearMap.proj (R := ℝ) (0 : Fin 1) : (Fin 1 → ℝ) →ₗ[ℝ] ℝ).toAffineMap)
          (fun y hy => ?_)
      change max 0 (min 1 (y.1 0)) = y.1 0
      have hy0 : 0 ≤ y.1 0 := y.2 0 rfl
      have hy1 : y.1 0 ≤ 1 := le_of_lt hy
      rw [min_eq_right hy1, max_eq_right hy0]
    · refine locallyPL_on_of_affine
          ((LinearMap.toSpanSingleton ℝ (Fin 1 → ℝ) (fun _ : Fin 1 => (1 : ℝ))).toAffineMap)
          (fun t _ => ?_)
      ext i
      fin_cases i
      simp [chartLeft, smul_eq_mul]
  · constructor
    · refine locallyPL_on_of_affine
          (AffineMap.const ℝ (Fin 1 → ℝ) 1 -
            (LinearMap.proj (R := ℝ) (0 : Fin 1) : (Fin 1 → ℝ) →ₗ[ℝ] ℝ).toAffineMap)
          (fun y hy => ?_)
      change max 0 (min 1 (1 - y.1 0)) = 1 - y.1 0
      have hy0 : 0 ≤ y.1 0 := y.2 0 rfl
      have hy1 : y.1 0 ≤ 1 := le_of_lt hy
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    · refine locallyPL_on_of_affine
          (AffineMap.const ℝ ℝ (fun _ : Fin 1 => (1 : ℝ)) -
            (LinearMap.toSpanSingleton ℝ (Fin 1 → ℝ) (fun _ : Fin 1 => (1 : ℝ))).toAffineMap)
          (fun t _ => ?_)
      ext i
      fin_cases i
      simp [chartRight, smul_eq_mul]

private lemma standardInterval_of_plEquiv {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {B : Charts M} {A : Charts N} (hB : PLManifold B) (hstd : StandardInterval B)
    (h : M ≃ₜ N) (hfwd : PLMap B A h) (hbwd : PLMap A B h.symm) : StandardInterval A := by
  obtain ⟨h0, hh0⟩ := hstd
  refine ⟨h.symm.trans h0, fun φ hφ => ⟨fun z hz => ?_, fun t ht => ?_⟩⟩
  · obtain ⟨ψ, hψ, hzψ⟩ := hB.2.2.1 (h.symm (φ.symm z))
    let s₁ := φ.target ∩ (h.symm ∘ φ.symm) ⁻¹' ψ.source
    have hs₁_open : IsOpen s₁ := by
      have hcont : ContinuousOn (h.symm ∘ φ.symm) φ.target :=
        h.symm.continuous.continuousOn.comp φ.continuousOn_symm (fun _ hx => φ.map_target hx)
      exact hcont.isOpen_inter_preimage φ.open_target ψ.open_source
    have hcont_map : ContinuousOn (fun w : HalfSpace A.dim => ψ (h.symm (φ.symm w))) s₁ :=
      ψ.continuousOn.comp (h.symm.continuous.continuousOn.comp
        (φ.continuousOn_symm.mono Set.inter_subset_left) (fun _ hx => φ.map_target hx.1))
        (fun _ hx => hx.2)
    have hcomp := locallyPL_comp hs₁_open hcont_map (fun w hw => ψ.map_source hw.2)
      (hbwd.2 φ hφ ψ hψ) (hh0 ψ hψ).1
    obtain ⟨U, hUo, hzU, k, P, a, hP, hcov, haff⟩ := hcomp z ⟨hz, hzψ⟩
    refine ⟨U ∩ s₁, hUo.inter hs₁_open, ⟨hzU, hz, hzψ⟩, k, P, a, hP,
      fun y ⟨⟨hyU, hys₁⟩, _⟩ => hcov y ⟨hyU, hys₁⟩, fun i y ⟨⟨hyU, hys₁⟩, _⟩ hi => ?_⟩
    have hval := haff i y ⟨hyU, hys₁⟩ hi
    dsimp only [Function.comp_apply] at hval ⊢
    erw [ψ.left_inv hys₁.2] at hval
    exact hval
  · obtain ⟨ψ, hψ, htψ⟩ := hB.2.2.1 (h0.symm t)
    let s₁ := h0.symm ⁻¹' ψ.source ∩ (h.symm.trans h0).symm ⁻¹' φ.source
    have hs₁_open : IsOpen s₁ :=
      (ψ.open_source.preimage h0.symm.continuous).inter
        (φ.open_source.preimage (h.symm.trans h0).symm.continuous)
    have hcont_map : ContinuousOn (fun w : ↥(Set.Icc (0 : ℝ) 1) => ψ (h0.symm w)) s₁ :=
      ψ.continuousOn.comp h0.symm.continuous.continuousOn (fun _ hx => hx.1)
    have hmap_mem : ∀ w ∈ s₁, ψ (h0.symm w) ∈ ψ.target ∩ (h ∘ ψ.symm) ⁻¹' φ.source := by
      intro w ⟨hwψ, hwφ⟩
      refine ⟨ψ.map_source hwψ, ?_⟩
      change h (ψ.symm (ψ (h0.symm w))) ∈ φ.source
      rw [ψ.left_inv hwψ]
      exact hwφ
    have hloc₁ : LocallyPL s₁ Subtype.val (Subtype.val ∘ fun w => ψ (h0.symm w)) := by
      intro w hw
      obtain ⟨U, hUo, hwU, k, P, a, hP, hcov, haff⟩ := (hh0 ψ hψ).2 w hw.1
      exact ⟨U, hUo, hwU, k, P, a, hP, fun y hy => hcov y ⟨hy.1, hy.2.1⟩,
        fun i y hy hi => haff i y ⟨hy.1, hy.2.1⟩ hi⟩
    have hcomp := locallyPL_comp hs₁_open hcont_map hmap_mem hloc₁ (hfwd.2 ψ hψ φ hφ)
    obtain ⟨U, hUo, htU, k, P, a, hP, hcov, haff⟩ := hcomp t ⟨htψ, ht⟩
    refine ⟨U ∩ s₁, hUo.inter hs₁_open, ⟨htU, htψ, ht⟩, k, P, a, hP,
      fun y ⟨⟨hyU, hys₁⟩, _⟩ => hcov y ⟨hyU, hys₁⟩, fun i y ⟨⟨hyU, hys₁⟩, _⟩ hi => ?_⟩
    have hval := haff i y ⟨hyU, hys₁⟩ hi
    dsimp only [Function.comp_apply] at hval ⊢
    erw [ψ.left_inv hys₁.1] at hval
    exact hval

theorem exists_pl_presentation :
    ∃ (C : Type) (_ : SmallCategory C) (U : C ⥤ TopCat.{0}) (A : ∀ c, Charts (U.obj c)) (I : C),
      PresentsPL U A ∧ StandardInterval (A I) := by
  obtain ⟨I, h, hfwd, hbwd⟩ := plForget_presents.2.2.2 (TopCat.of I01) intervalCharts intervalCharts_manifold
  exact ⟨PLObj, inferInstance, plForget, fun c => c.charts, I, plForget_presents,
    standardInterval_of_plEquiv intervalCharts_manifold intervalCharts_standard h hfwd hbwd⟩

end Interval


end BrutePL

namespace BruteKQ

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty Opposite Simplicial
open CartesianMonoidalCategory MonoidalCategory
open scoped SSet.modelCategoryQuillen

local instance : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0.{0}
noncomputable local instance : OrderBot Cardinal.aleph0.{0}.ord.ToType := Cardinal.orderBotAleph0OrdToType.{0}

section SmallObjI

open SSet

instance : MorphismProperty.IsSmall.{0} modelCategoryQuillen.I.{0} :=
  isSmall_ofHoms ..

instance : IsCardinalForSmallObjectArgument modelCategoryQuillen.I.{0} Cardinal.aleph0.{0} where
  preservesColimit {A B X Y} i hi f hf := by
    have : IsFinitelyPresentable.{0} A := by
      rcases hi with ⟨n⟩
      infer_instance
    infer_instance

instance : HasSmallObjectArgument.{0} modelCategoryQuillen.I.{0} :=
  ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

end SmallObjI

section HomotopyTheory

open SSet

noncomputable def prodStdZeroIso (X : SSet.{0}) : X ⊗ (Δ[0] : SSet.{0}) ≅ X where
  hom := fst X Δ[0]
  inv := lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by simp

@[simp]
lemma prodStdZeroIso_inv_naturality {X Y : SSet.{0}} (f : X ⟶ Y) :
    f ≫ (prodStdZeroIso Y).inv = (prodStdZeroIso X).inv ≫ (f ▷ (Δ[0] : SSet.{0})) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [prodStdZeroIso]

@[simp]
lemma prodStdZeroIso_inv_naturality_assoc {X Y Z : SSet.{0}} (f : X ⟶ Y)
    (g : Y ⊗ (Δ[0] : SSet.{0}) ⟶ Z) :
    f ≫ (prodStdZeroIso Y).inv ≫ g = (prodStdZeroIso X).inv ≫ (f ▷ (Δ[0] : SSet.{0})) ≫ g := by
  rw [← Category.assoc, prodStdZeroIso_inv_naturality, Category.assoc]

@[simp]
lemma prodStdZeroIso_hom_naturality {X Y : SSet.{0}} (f : X ⟶ Y) :
    (f ▷ (Δ[0] : SSet.{0})) ≫ (prodStdZeroIso Y).hom = (prodStdZeroIso X).hom ≫ f := by
  simp [prodStdZeroIso]

@[simp]
lemma prodStdZeroIso_hom_naturality_assoc {X Y Z : SSet.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ▷ (Δ[0] : SSet.{0})) ≫ (prodStdZeroIso Y).hom ≫ g = (prodStdZeroIso X).hom ≫ f ≫ g := by
  rw [← Category.assoc, prodStdZeroIso_hom_naturality, Category.assoc]

lemma whiskerLeft_δ_one_eq_ι₀ (X : SSet.{0}) :
    (prodStdZeroIso X).inv ≫ X ◁ stdSimplex.δ (1 : Fin 2) = ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [prodStdZeroIso, ι₀_fst]
  · ext m x
    simp [prodStdZeroIso, ι₀_snd, stdSimplex.δ_one_eq_const]

lemma whiskerLeft_δ_one_eq_ι₀_assoc {Z : SSet.{0}} (X : SSet.{0}) (g : X ⊗ Δ[1] ⟶ Z) :
    (prodStdZeroIso X).inv ≫ (X ◁ stdSimplex.δ (1 : Fin 2)) ≫ g = ι₀ ≫ g := by
  rw [← Category.assoc, whiskerLeft_δ_one_eq_ι₀]

lemma whiskerLeft_δ_zero_eq_ι₁ (X : SSet.{0}) :
    (prodStdZeroIso X).inv ≫ X ◁ stdSimplex.δ (0 : Fin 2) = ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [prodStdZeroIso, ι₁_fst]
  · ext m x
    simp [prodStdZeroIso, ι₁_snd, stdSimplex.δ_zero_eq_const]

lemma whiskerLeft_δ_zero_eq_ι₁_assoc {Z : SSet.{0}} (X : SSet.{0}) (g : X ⊗ Δ[1] ⟶ Z) :
    (prodStdZeroIso X).inv ≫ (X ◁ stdSimplex.δ (0 : Fin 2)) ≫ g = ι₁ ≫ g := by
  rw [← Category.assoc, whiskerLeft_δ_zero_eq_ι₁]

lemma boundary1_eq_sup :
    (boundary.{0} 1 : (Δ[1] : SSet.{0}).Subcomplex) =
      stdSimplex.face {0} ⊔ stdSimplex.face {1} := by
  rw [boundary_eq_iSup]
  ext ⟨⟨d⟩⟩ x
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion, Subfunctor.max_obj, Set.mem_union,
    stdSimplex.mem_face_iff, Finset.mem_compl, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inr (fun a => Fin.eq_one_of_ne_zero (x a) (hi a))
    · exact Or.inl (fun a => by
        have h := hi a
        by_cases hxa : x a = 0
        · exact hxa
        · exact False.elim (h (Fin.eq_one_of_ne_zero (x a) hxa)))
  · rintro (h | h)
    · exact ⟨1, fun a => by simp [h a]⟩
    · exact ⟨0, fun a => by simp [h a]⟩

lemma boundary1_sq :
    Subcomplex.BicartSq.{0} (⊥ : (Δ[1] : SSet.{0}).Subcomplex)
      (stdSimplex.face {0}) (stdSimplex.face {1}) (boundary 1) where
  sup_eq := boundary1_eq_sup.symm
  inf_eq := by
    simp [stdSimplex.face_inter_face]

lemma anodyne_of_δ_zero : anodyneExtensions.{0} (stdSimplex.δ (0 : Fin 2)) := by
  have heq : (horn.{0} 1 1 : (Δ[1] : SSet.{0}).Subcomplex) = stdSimplex.face {(1 : Fin 2)} := by
    ext ⟨⟨d⟩⟩ x
    simp only [mem_horn_iff_notMem_range, stdSimplex.mem_face_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨j, hj, hjr⟩ a
      have hj0 : j = 0 := by fin_cases j <;> simp_all
      subst hj0
      exact Fin.eq_one_of_ne_zero (x a) (fun h => hjr ⟨a, h⟩)
    · intro h
      refine ⟨0, by simp, ?_⟩
      rintro ⟨a, ha⟩
      have h1 : x a = 1 := h a
      rw [h1] at ha
      simp at ha
  have h : CategoryTheory.Arrow.mk (stdSimplex.δ (0 : Fin 2)) ≅
      CategoryTheory.Arrow.mk (horn.{0} 1 1).ι := by
    refine CategoryTheory.Arrow.isoMk
      ((stdSimplex.faceSingletonIso (1 : Fin 2)) ≪≫
        ⟨Subcomplex.homOfLE heq.ge, Subcomplex.homOfLE heq.le, rfl, rfl⟩)
      (Iso.refl _) ?_
    simp only [CategoryTheory.Arrow.mk_left, CategoryTheory.Arrow.mk_right,
      CategoryTheory.Arrow.mk_hom, Iso.trans_hom, Iso.refl_hom, Category.comp_id,
      Category.assoc]
    change (stdSimplex.faceSingletonIso.{0} 1).hom ≫
      Subcomplex.homOfLE heq.ge ≫ (horn.{0} 1 1).ι = stdSimplex.δ 0
    rw [Subcomplex.homOfLE_ι, stdSimplex.faceSingletonIso_one_hom_comp_ι_eq_δ]
  exact (anodyneExtensions.arrow_mk_iso_iff h).2 (anodyneExtensions.horn_ι (n := 1) 1)

lemma anodyne_of_δ_one : anodyneExtensions.{0} (stdSimplex.δ (1 : Fin 2)) := by
  have heq : (horn.{0} 1 0 : (Δ[1] : SSet.{0}).Subcomplex) = stdSimplex.face {(0 : Fin 2)} := by
    ext ⟨⟨d⟩⟩ x
    simp only [mem_horn_iff_notMem_range, stdSimplex.mem_face_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨j, hj, hjr⟩ a
      have hj1 : j = 1 := Fin.eq_one_of_ne_zero j hj
      subst hj1
      by_cases hxa : x a = 0
      · exact hxa
      · exact False.elim (hjr ⟨a, Fin.eq_one_of_ne_zero (x a) hxa⟩)
    · intro h
      refine ⟨1, by simp, ?_⟩
      rintro ⟨a, ha⟩
      have h0 : x a = 0 := h a
      rw [h0] at ha
      simp at ha
  have h : CategoryTheory.Arrow.mk (stdSimplex.δ (1 : Fin 2)) ≅
      CategoryTheory.Arrow.mk (horn.{0} 1 0).ι := by
    refine CategoryTheory.Arrow.isoMk
      ((stdSimplex.faceSingletonIso (0 : Fin 2)) ≪≫
        ⟨Subcomplex.homOfLE heq.ge, Subcomplex.homOfLE heq.le, rfl, rfl⟩)
      (Iso.refl _) ?_
    simp only [CategoryTheory.Arrow.mk_left, CategoryTheory.Arrow.mk_right,
      CategoryTheory.Arrow.mk_hom, Iso.trans_hom, Iso.refl_hom, Category.comp_id,
      Category.assoc]
    change (stdSimplex.faceSingletonIso.{0} 0).hom ≫
      Subcomplex.homOfLE heq.ge ≫ (horn.{0} 1 0).ι = stdSimplex.δ 1
    rw [Subcomplex.homOfLE_ι, stdSimplex.faceSingletonIso_zero_hom_comp_ι_eq_δ]
  exact (anodyneExtensions.arrow_mk_iso_iff h).2 (anodyneExtensions.horn_ι (n := 1) 0)

lemma anodyne_ι₀ (X : SSet.{0}) : anodyneExtensions.{0} (ι₀ (X := X)) := by
  rw [← whiskerLeft_δ_one_eq_ι₀]
  exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _)
    (anodyneExtensions.whiskerLeft anodyne_of_δ_one X)

lemma anodyne_ι₁ (X : SSet.{0}) : anodyneExtensions.{0} (ι₁ (X := X)) := by
  rw [← whiskerLeft_δ_zero_eq_ι₁]
  exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _)
    (anodyneExtensions.whiskerLeft anodyne_of_δ_zero X)

lemma lift_of_anodyne {A B E D : SSet.{0}} (i : A ⟶ B) (hi : anodyneExtensions.{0} i)
    (p : E ⟶ D) [Fibration p] (u : A ⟶ E) (v : B ⟶ D) (w : u ≫ p = i ≫ v) :
    ∃ l : B ⟶ E, i ≫ l = u ∧ l ≫ p = v := by
  have : HasLiftingProperty i p := hi p (by rwa [← HomotopicalAlgebra.fibration_iff])
  have sq : CommSq u i p v := ⟨w⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

lemma lift_of_mono_trivialFib {A B E D : SSet.{0}} (i : A ⟶ B) [Mono i]
    (p : E ⟶ D) (hp : modelCategoryQuillen.I.{0}.rlp p)
    (u : A ⟶ E) (v : B ⟶ D) (w : u ≫ p = i ≫ v) :
    ∃ l : B ⟶ E, i ≫ l = u ∧ l ≫ p = v := by
  have hp' : (monomorphisms SSet.{0}).rlp p := rlp_monomorphisms.symm ▸ hp
  have : HasLiftingProperty i p := hp' i (monomorphisms.infer_property i)
  have sq : CommSq u i p v := ⟨w⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

lemma mono_of_anodyne {A B : SSet.{0}} (i : A ⟶ B) (hi : anodyneExtensions.{0} i) : Mono i := by
  rw [anodyneExtensions_eq_llp_rlp,
    SmallObject.llp_rlp_of_isCardinalForSmallObjectArgument_aleph0] at hi
  obtain ⟨_, _, g, hr, ⟨c⟩⟩ := hi
  have hm : monomorphisms SSet.{0} i := MorphismProperty.of_retract hr
    (MorphismProperty.transfiniteCompositionsOfShape_le _ ℕ _ ⟨c.ofLE (by
      rw [MorphismProperty.pushouts_le_iff, MorphismProperty.coproducts_le_iff]
      exact modelCategoryQuillen.J_le_monomorphisms)⟩)
  exact (monomorphisms.iff _).mp hm

noncomputable def mkHomotopy {X Q : SSet.{0}} {f g : X ⟶ Q}
    (h : X ⊗ Δ[1] ⟶ Q) (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g) :
    SSet.Homotopy f g where
  h := h
  h₀ := h₀
  h₁ := h₁
  rel := by ext m ⟨⟨x, hx⟩, _⟩; exact False.elim hx

def HomotopyRel (X Q : SSet.{0}) (f g : X ⟶ Q) : Prop :=
  Nonempty (SSet.Homotopy f g)

lemma homotopy_of_left {X Q : SSet.{0}} [KanComplex Q] {f g h : X ⟶ Q}
    (H₁ : SSet.Homotopy f g) (H₂ : SSet.Homotopy f h) :
    Nonempty (SSet.Homotopy g h) := by
  have po := horn₂₀.isPushout.{0}.map (MonoidalCategory.tensorLeft X)
  let e₀ : X ⊗ Δ[0] ⟶ X ⊗ Δ[1] := (MonoidalCategory.tensorLeft X).map (stdSimplex.δ (1 : Fin 2))
  have he₀ : e₀ = (prodStdZeroIso X).hom ≫ ι₀ := by
    rw [← whiskerLeft_δ_one_eq_ι₀, Iso.hom_inv_id_assoc]
    rfl
  have hw : e₀ ≫ H₁.h = e₀ ≫ H₂.h := by
    rw [he₀, Category.assoc, Category.assoc, H₁.h₀, H₂.h₀]
  let u : X ⊗ (Λ[2, 0] : SSet.{0}) ⟶ Q := po.desc H₁.h H₂.h hw
  obtain ⟨Φ, hΦ, _⟩ := lift_of_anodyne (X ◁ Λ[2, 0].ι)
    (anodyneExtensions.whiskerLeft (anodyneExtensions.horn_ι (n := 2) 0) X)
    (terminal.from Q) u (terminal.from _) (by simp)
  refine ⟨mkHomotopy ((X ◁ stdSimplex.δ (0 : Fin 3)) ≫ Φ) ?_ ?_⟩
  · have hd : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) :=
      (stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)).symm
    calc ι₀ ≫ (X ◁ stdSimplex.δ (0 : Fin 3)) ≫ Φ
        = ((prodStdZeroIso X).inv ≫ X ◁ (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3))) ≫ Φ := by
          rw [← whiskerLeft_δ_one_eq_ι₀]
          simp [Category.assoc, whiskerLeft_comp]
      _ = ((prodStdZeroIso X).inv ≫ X ◁ (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3))) ≫ Φ := by
          rw [hd]
      _ = ((prodStdZeroIso X).inv ≫ (X ◁ stdSimplex.δ (0 : Fin 2))) ≫
            (X ◁ (horn₂₀.ι₀₁ ≫ Λ[2, 0].ι)) ≫ Φ := by
          dsimp [horn₂₀.ι₀₁]
          rw [horn.ι_ι]
          simp only [whiskerLeft_comp, Category.assoc]
      _ = ι₁ ≫ (X ◁ horn₂₀.ι₀₁) ≫ (X ◁ Λ[2, 0].ι) ≫ Φ := by
          rw [← whiskerLeft_δ_zero_eq_ι₁]
          simp only [whiskerLeft_comp, Category.assoc]
      _ = ι₁ ≫ (X ◁ horn₂₀.ι₀₁) ≫ u := by rw [hΦ]
      _ = ι₁ ≫ H₁.h := by
          congr 1
          exact po.inl_desc H₁.h H₂.h hw
      _ = g := H₁.h₁
  · have hd : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :=
      (stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2)) (by decide)).symm
    calc ι₁ ≫ (X ◁ stdSimplex.δ (0 : Fin 3)) ≫ Φ
        = ((prodStdZeroIso X).inv ≫ X ◁ (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3))) ≫ Φ := by
          rw [← whiskerLeft_δ_zero_eq_ι₁]
          simp [Category.assoc, whiskerLeft_comp]
      _ = ((prodStdZeroIso X).inv ≫ X ◁ (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3))) ≫ Φ := by
          rw [hd]
      _ = ((prodStdZeroIso X).inv ≫ (X ◁ stdSimplex.δ (0 : Fin 2))) ≫
            (X ◁ (horn₂₀.ι₀₂ ≫ Λ[2, 0].ι)) ≫ Φ := by
          dsimp [horn₂₀.ι₀₂]
          rw [horn.ι_ι]
          simp only [whiskerLeft_comp, Category.assoc]
      _ = ι₁ ≫ (X ◁ horn₂₀.ι₀₂) ≫ (X ◁ Λ[2, 0].ι) ≫ Φ := by
          rw [← whiskerLeft_δ_zero_eq_ι₁]
          simp only [whiskerLeft_comp, Category.assoc]
      _ = ι₁ ≫ (X ◁ horn₂₀.ι₀₂) ≫ u := by rw [hΦ]
      _ = ι₁ ≫ H₂.h := by
          congr 1
          exact po.inr_desc H₁.h H₂.h hw
      _ = h := H₂.h₁

lemma homotopyRel_equivalence (X Q : SSet.{0}) [KanComplex Q] :
    Equivalence (HomotopyRel X Q) where
  refl f := ⟨RelativeMorphism.Homotopy.refl _⟩
  symm {f g} hfg := homotopy_of_left hfg.some (RelativeMorphism.Homotopy.refl _)
  trans {f g h} hfg hgh := by
    obtain ⟨hgf⟩ := homotopy_of_left hfg.some (RelativeMorphism.Homotopy.refl _)
    exact homotopy_of_left hgf hgh.some

def HClass (X Q : SSet.{0}) : Type := Quot (HomotopyRel X Q)

def HClass.precomp {X Y : SSet.{0}} (f : X ⟶ Y) (Q : SSet.{0}) : HClass Y Q → HClass X Q :=
  Quot.lift (fun g => Quot.mk _ (f ≫ g)) (fun g₁ g₂ ⟨H⟩ => Quot.sound ⟨mkHomotopy
    ((f ▷ Δ[1]) ≫ H.h) (by simp [ι₀_comp_assoc]) (by simp [ι₁_comp_assoc])⟩)

def InH : MorphismProperty SSet.{0} :=
  fun _ _ f => ∀ Q : SSet.{0}, KanComplex Q → Function.Bijective (HClass.precomp f Q)

noncomputable def boundary1IsPushout :
    IsPushout ((Subcomplex.isInitialBot (X := (Δ[1] : SSet.{0}))).to (Δ[0] : SSet.{0}))
      ((Subcomplex.isInitialBot (X := (Δ[1] : SSet.{0}))).to (Δ[0] : SSet.{0}))
      (boundary.ι.{0} (1 : Fin 2)) (boundary.ι.{0} (0 : Fin 2)) := by
  refine boundary1_sq.isPushout.of_iso' (Iso.refl _)
    (stdSimplex.faceSingletonIso (0 : Fin 2)) (stdSimplex.faceSingletonIso (1 : Fin 2))
    (Iso.refl _) ?_ ?_ ?_ ?_
  · ext m ⟨x, hx⟩; exact False.elim hx
  · ext m ⟨x, hx⟩; exact False.elim hx
  · rw [← cancel_mono (boundary.{0} 1).ι, Category.assoc, Subcomplex.homOfLE_ι,
      Iso.refl_hom, Category.comp_id, boundary.ι_ι,
      stdSimplex.faceSingletonIso_zero_hom_comp_ι_eq_δ]
  · rw [← cancel_mono (boundary.{0} 1).ι, Category.assoc, Subcomplex.homOfLE_ι,
      Iso.refl_hom, Category.comp_id, boundary.ι_ι,
      stdSimplex.faceSingletonIso_one_hom_comp_ι_eq_δ]

noncomputable def boundary1Desc {X Q : SSet.{0}} (g₀ g₁ : X ⟶ Q) :
    X ⊗ (boundary.{0} 1 : SSet.{0}) ⟶ Q :=
  (boundary1IsPushout.map (MonoidalCategory.tensorLeft X)).desc
    ((prodStdZeroIso X).hom ≫ g₀) ((prodStdZeroIso X).hom ≫ g₁) (by
      ext m p
      exact False.elim p.2.2)

@[simp]
lemma boundary1Desc_zero {X Q : SSet.{0}} (g₀ g₁ : X ⟶ Q) :
    (prodStdZeroIso X).inv ≫ (X ◁ boundary.ι.{0} (1 : Fin 2)) ≫ boundary1Desc g₀ g₁ = g₀ := by
  have h := (boundary1IsPushout.map (MonoidalCategory.tensorLeft X)).inl_desc
    ((prodStdZeroIso X).hom ≫ g₀) ((prodStdZeroIso X).hom ≫ g₁) (by ext m p; exact False.elim p.2.2)
  dsimp [boundary1Desc] at h ⊢
  rw [h, Iso.inv_hom_id_assoc]

@[simp]
lemma boundary1Desc_zero_assoc {X Q R : SSet.{0}} (g₀ g₁ : X ⟶ Q) (h : Q ⟶ R) :
    (prodStdZeroIso X).inv ≫ (X ◁ boundary.ι.{0} (1 : Fin 2)) ≫ boundary1Desc g₀ g₁ ≫ h = g₀ ≫ h :=
  by simpa only [Category.assoc] using congrArg (· ≫ h) (boundary1Desc_zero g₀ g₁)

@[simp]
lemma boundary1Desc_one {X Q : SSet.{0}} (g₀ g₁ : X ⟶ Q) :
    (prodStdZeroIso X).inv ≫ (X ◁ boundary.ι.{0} (0 : Fin 2)) ≫ boundary1Desc g₀ g₁ = g₁ := by
  have h := (boundary1IsPushout.map (MonoidalCategory.tensorLeft X)).inr_desc
    ((prodStdZeroIso X).hom ≫ g₀) ((prodStdZeroIso X).hom ≫ g₁) (by ext m p; exact False.elim p.2.2)
  dsimp [boundary1Desc] at h ⊢
  rw [h, Iso.inv_hom_id_assoc]

@[simp]
lemma boundary1Desc_one_assoc {X Q R : SSet.{0}} (g₀ g₁ : X ⟶ Q) (h : Q ⟶ R) :
    (prodStdZeroIso X).inv ≫ (X ◁ boundary.ι.{0} (0 : Fin 2)) ≫ boundary1Desc g₀ g₁ ≫ h = g₁ ≫ h :=
  by simpa only [Category.assoc] using congrArg (· ≫ h) (boundary1Desc_one g₀ g₁)

lemma boundary1_hom_ext {X Q : SSet.{0}} {f g : X ⊗ (boundary.{0} 1 : SSet.{0}) ⟶ Q}
    (h0 : (X ◁ boundary.ι.{0} (1 : Fin 2)) ≫ f = (X ◁ boundary.ι.{0} (1 : Fin 2)) ≫ g)
    (h1 : (X ◁ boundary.ι.{0} (0 : Fin 2)) ≫ f = (X ◁ boundary.ι.{0} (0 : Fin 2)) ≫ g) :
    f = g :=
  (boundary1IsPushout.map (MonoidalCategory.tensorLeft X)).hom_ext h0 h1

lemma anodyne_le_InH : anodyneExtensions.{0} ≤ InH := by
  intro X Y i hi Q hQ
  constructor
  · intro c₁ c₂ heq
    obtain ⟨g₁, rfl⟩ := Quot.mk_surjective c₁
    obtain ⟨g₂, rfl⟩ := Quot.mk_surjective c₂
    change Quot.mk _ (i ≫ g₁) = Quot.mk _ (i ≫ g₂) at heq
    have hrel : HomotopyRel X Q (i ≫ g₁) (i ≫ g₂) := by
      letI : Setoid (X ⟶ Q) := ⟨HomotopyRel X Q, homotopyRel_equivalence X Q⟩
      exact Quotient.exact (α := X ⟶ Q) heq
    obtain ⟨H⟩ := hrel
    haveI : Mono i := mono_of_anodyne i hi
    let A : Y.Subcomplex := Subcomplex.range i
    have hA_anod : anodyneExtensions.{0} A.ι := by
      have iso : CategoryTheory.Arrow.mk i ≅ CategoryTheory.Arrow.mk A.ι :=
        CategoryTheory.Arrow.isoMk (asIso (Subcomplex.toRange i)) (Iso.refl _) (by
          dsimp
          rw [Category.comp_id, Subcomplex.toRange_ι])
      exact (anodyneExtensions.arrow_mk_iso_iff iso).1 hi
    let eA : (A : SSet.{0}) ≅ X := (asIso (Subcomplex.toRange i)).symm
    let uB : Y ⊗ (boundary.{0} 1 : SSet.{0}) ⟶ Q := boundary1Desc g₁ g₂
    let uA : (A : SSet.{0}) ⊗ Δ[1] ⟶ Q := (eA.hom ▷ Δ[1]) ≫ H.h
    have hw : (A.ι ▷ (boundary.{0} 1 : SSet.{0})) ≫ uB =
        ((A : SSet.{0}) ◁ (boundary.{0} 1).ι) ≫ uA := by
      apply boundary1_hom_ext
      · rw [← cancel_epi (prodStdZeroIso (A : SSet.{0})).inv]
        have heAi : eA.hom ≫ i = A.ι := by
          rw [← Subcomplex.toRange_ι (f := i), ← Category.assoc]
          change ((asIso (Subcomplex.toRange i)).inv ≫ (asIso (Subcomplex.toRange i)).hom) ≫ A.ι = A.ι
          simp
        calc (prodStdZeroIso (A : SSet.{0})).inv ≫ ((A : SSet.{0}) ◁ boundary.ι.{0} 1) ≫ (A.ι ▷ _) ≫ uB
            = A.ι ≫ (prodStdZeroIso Y).inv ≫ (Y ◁ boundary.ι.{0} 1) ≫ uB := by
              simp [whisker_exchange_assoc, Category.assoc]
          _ = A.ι ≫ g₁ := by simp [uB]
          _ = eA.hom ≫ i ≫ g₁ := by simp [← Category.assoc, heAi]
          _ = eA.hom ≫ ι₀ ≫ H.h := by rw [H.h₀]
          _ = ι₀ ≫ uA := by simp [ι₀_comp_assoc, uA]
          _ = (prodStdZeroIso (A : SSet.{0})).inv ≫ ((A : SSet.{0}) ◁ boundary.ι.{0} 1) ≫
                ((A : SSet.{0}) ◁ (boundary.{0} 1).ι) ≫ uA := by
              rw [← whiskerLeft_δ_one_eq_ι₀]
              simp [← whiskerLeft_comp_assoc]
      · rw [← cancel_epi (prodStdZeroIso (A : SSet.{0})).inv]
        have heAi : eA.hom ≫ i = A.ι := by
          rw [← Subcomplex.toRange_ι (f := i), ← Category.assoc]
          change ((asIso (Subcomplex.toRange i)).inv ≫ (asIso (Subcomplex.toRange i)).hom) ≫ A.ι = A.ι
          simp
        calc (prodStdZeroIso (A : SSet.{0})).inv ≫ ((A : SSet.{0}) ◁ boundary.ι.{0} 0) ≫ (A.ι ▷ _) ≫ uB
            = A.ι ≫ (prodStdZeroIso Y).inv ≫ (Y ◁ boundary.ι.{0} 0) ≫ uB := by
              simp [whisker_exchange_assoc, Category.assoc]
          _ = A.ι ≫ g₂ := by simp [uB]
          _ = eA.hom ≫ i ≫ g₂ := by simp [← Category.assoc, heAi]
          _ = eA.hom ≫ ι₁ ≫ H.h := by rw [H.h₁]
          _ = ι₁ ≫ uA := by simp [ι₁_comp_assoc, uA]
          _ = (prodStdZeroIso (A : SSet.{0})).inv ≫ ((A : SSet.{0}) ◁ boundary.ι.{0} 0) ≫
                ((A : SSet.{0}) ◁ (boundary.{0} 1).ι) ≫ uA := by
              rw [← whiskerLeft_δ_zero_eq_ι₁]
              simp [← whiskerLeft_comp_assoc]
    let u : (A.unionProd (boundary.{0} 1) : SSet.{0}) ⟶ Q :=
      (Subcomplex.unionProd.isPushout A (boundary 1)).desc uB uA hw
    obtain ⟨K, hK, _⟩ := lift_of_anodyne (A.unionProd (boundary 1)).ι
      (anodyneExtensions_unionProd_ι' A (boundary 1) hA_anod) (terminal.from Q) u
      (terminal.from _) (by simp)
    have hKuB : (Y ◁ (boundary 1).ι) ≫ K = uB := by
      calc (Y ◁ (boundary 1).ι) ≫ K
          = Subcomplex.unionProd.ι₁ A (boundary 1) ≫
              (A.unionProd (boundary 1)).ι ≫ K := by simp
        _ = Subcomplex.unionProd.ι₁ A (boundary 1) ≫ u := by rw [hK]
        _ = uB := (Subcomplex.unionProd.isPushout A (boundary 1)).inl_desc uB uA hw
    refine Quot.sound ⟨mkHomotopy K ?_ ?_⟩
    · calc ι₀ ≫ K
          = (prodStdZeroIso Y).inv ≫ (Y ◁ boundary.ι 1) ≫ (Y ◁ (boundary 1).ι) ≫ K := by
            rw [← whiskerLeft_δ_one_eq_ι₀]
            simp [← whiskerLeft_comp_assoc]
        _ = (prodStdZeroIso Y).inv ≫ (Y ◁ boundary.ι 1) ≫ uB := by rw [hKuB]
        _ = g₁ := by simp [uB]
    · calc ι₁ ≫ K
          = (prodStdZeroIso Y).inv ≫ (Y ◁ boundary.ι 0) ≫ (Y ◁ (boundary 1).ι) ≫ K := by
            rw [← whiskerLeft_δ_zero_eq_ι₁]
            simp [← whiskerLeft_comp_assoc]
        _ = (prodStdZeroIso Y).inv ≫ (Y ◁ boundary.ι 0) ≫ uB := by rw [hKuB]
        _ = g₂ := by simp [uB]
  · intro c
    obtain ⟨g, rfl⟩ := Quot.mk_surjective c
    obtain ⟨g', hg', _⟩ := lift_of_anodyne i hi (terminal.from Q) g (terminal.from Y) (by simp)
    exact ⟨Quot.mk _ g', Quot.sound ⟨mkHomotopy (fst _ _ ≫ (i ≫ g'))
      (by simp [hg']) (by simp [hg'])⟩⟩

lemma I_rlp_le_InH : modelCategoryQuillen.I.{0}.rlp ≤ InH := by
  intro X Y p hp Q hQ
  obtain ⟨s, _, hsp⟩ := lift_of_mono_trivialFib (initial.to Y) p hp
    (initial.to X) (𝟙 Y) (initialIsInitial.hom_ext _ _)
  letI : Mono (X ◁ (boundary.{0} 1).ι) := by
    haveI : ∀ m, Mono ((X ◁ (boundary.{0} 1).ι).app m) := fun m => by
      rw [mono_iff_injective]
      intro ⟨x, t₁⟩ ⟨x', t₂⟩ h
      have h1 := congr_arg Prod.fst h
      have h2 := congr_arg Prod.snd h
      exact Prod.ext h1 (Subtype.ext h2)
    exact NatTrans.mono_of_mono_app _
  obtain ⟨H, hH₀, _⟩ := lift_of_mono_trivialFib (X ◁ (boundary.{0} 1).ι) p hp
    (boundary1Desc (𝟙 X) (p ≫ s)) (fst X Δ[1] ≫ p) (by
    apply boundary1_hom_ext
    · rw [← cancel_epi (prodStdZeroIso X).inv]
      calc (prodStdZeroIso X).inv ≫ (X ◁ boundary.ι 1) ≫ (boundary1Desc (𝟙 X) (p ≫ s)) ≫ p
          = (((prodStdZeroIso X).inv ≫ (X ◁ boundary.ι 1) ≫ boundary1Desc (𝟙 X) (p ≫ s))) ≫ p := by
            simp only [Category.assoc]
        _ = 𝟙 X ≫ p := by rw [boundary1Desc_zero]
        _ = p := Category.id_comp p
        _ = ι₀ ≫ fst X Δ[1] ≫ p := by simp [ι₀_fst_assoc]
        _ = (prodStdZeroIso X).inv ≫ (X ◁ stdSimplex.δ (1 : Fin 2)) ≫ fst X Δ[1] ≫ p := by
            rw [← whiskerLeft_δ_one_eq_ι₀, Category.assoc]
        _ = (prodStdZeroIso X).inv ≫ (X ◁ (boundary.ι.{0} 1 ≫ (boundary.{0} 1).ι)) ≫ fst X Δ[1] ≫ p := rfl
        _ = (prodStdZeroIso X).inv ≫ (X ◁ boundary.ι 1) ≫ (X ◁ (boundary 1).ι) ≫ fst X Δ[1] ≫ p := by
            rw [whiskerLeft_comp_assoc]
    · rw [← cancel_epi (prodStdZeroIso X).inv]
      calc (prodStdZeroIso X).inv ≫ (X ◁ boundary.ι 0) ≫ (boundary1Desc (𝟙 X) (p ≫ s)) ≫ p
          = (((prodStdZeroIso X).inv ≫ (X ◁ boundary.ι 0) ≫ boundary1Desc (𝟙 X) (p ≫ s))) ≫ p := by
            simp only [Category.assoc]
        _ = (p ≫ s) ≫ p := by rw [boundary1Desc_one]
        _ = p := by simp [Category.assoc, hsp]
        _ = ι₁ ≫ fst X Δ[1] ≫ p := by simp [ι₁_fst_assoc]
        _ = (prodStdZeroIso X).inv ≫ (X ◁ stdSimplex.δ (0 : Fin 2)) ≫ fst X Δ[1] ≫ p := by
            rw [← whiskerLeft_δ_zero_eq_ι₁, Category.assoc]
        _ = (prodStdZeroIso X).inv ≫ (X ◁ (boundary.ι.{0} 0 ≫ (boundary.{0} 1).ι)) ≫ fst X Δ[1] ≫ p := rfl
        _ = (prodStdZeroIso X).inv ≫ (X ◁ boundary.ι 0) ≫ (X ◁ (boundary 1).ι) ≫ fst X Δ[1] ≫ p := by
            rw [whiskerLeft_comp_assoc])
  refine ⟨fun c₁ c₂ heq => ?_, fun c => ?_⟩
  · obtain ⟨g₁, rfl⟩ := Quot.mk_surjective c₁
    obtain ⟨g₂, rfl⟩ := Quot.mk_surjective c₂
    have hcomp := congr_arg (HClass.precomp s Q) heq
    dsimp [HClass.precomp] at hcomp
    simpa only [← Category.assoc, hsp, Category.id_comp] using hcomp
  · obtain ⟨g, rfl⟩ := Quot.mk_surjective c
    refine ⟨Quot.mk _ (s ≫ g), Quot.sound ((homotopyRel_equivalence X Q).symm ⟨mkHomotopy (H ≫ g) ?_ ?_⟩)⟩
    · calc ι₀ ≫ H ≫ g
          = (prodStdZeroIso X).inv ≫ (X ◁ stdSimplex.δ (1 : Fin 2)) ≫ H ≫ g := by
            rw [← whiskerLeft_δ_one_eq_ι₀, Category.assoc]
        _ = (prodStdZeroIso X).inv ≫ (X ◁ (boundary.ι.{0} 1 ≫ (boundary.{0} 1).ι)) ≫ H ≫ g := by
            rw [boundary.ι_ι.{0} (n := 0) 1]
        _ = (prodStdZeroIso X).inv ≫ (X ◁ boundary.ι.{0} 1) ≫ (X ◁ (boundary.{0} 1).ι) ≫ H ≫ g := by
            rw [whiskerLeft_comp_assoc]
        _ = (prodStdZeroIso X).inv ≫ (X ◁ boundary.ι.{0} 1) ≫ boundary1Desc (𝟙 X) (p ≫ s) ≫ g := by
            rw [reassoc_of% hH₀]
        _ = g := by simp
    · calc ι₁ ≫ H ≫ g
          = (prodStdZeroIso X).inv ≫ (X ◁ stdSimplex.δ (0 : Fin 2)) ≫ H ≫ g := by
            rw [← whiskerLeft_δ_zero_eq_ι₁, Category.assoc]
        _ = (prodStdZeroIso X).inv ≫ (X ◁ (boundary.ι.{0} 0 ≫ (boundary.{0} 1).ι)) ≫ H ≫ g := by
            rw [boundary.ι_ι.{0} (n := 0) 0]
        _ = (prodStdZeroIso X).inv ≫ (X ◁ boundary.ι.{0} 0) ≫ (X ◁ (boundary.{0} 1).ι) ≫ H ≫ g := by
            rw [whiskerLeft_comp_assoc]
        _ = (prodStdZeroIso X).inv ≫ (X ◁ boundary.ι.{0} 0) ≫ boundary1Desc (𝟙 X) (p ≫ s) ≫ g := by
            rw [reassoc_of% hH₀]
        _ = p ≫ s ≫ g := by simp

lemma InH_twoOutOfThree : InH.HasTwoOutOfThreeProperty where
  comp_mem f g hf hg Q hQ := by
    have heq : HClass.precomp (f ≫ g) Q = HClass.precomp f Q ∘ HClass.precomp g Q := by
      ext c
      obtain ⟨k, rfl⟩ := Quot.mk_surjective c
      change Quot.mk _ ((f ≫ g) ≫ k) = Quot.mk _ (f ≫ g ≫ k)
      rw [Category.assoc]
    rw [heq]
    exact (hf Q hQ).comp (hg Q hQ)
  of_postcomp f g hg hfg Q hQ := by
    have heq : HClass.precomp (f ≫ g) Q = HClass.precomp f Q ∘ HClass.precomp g Q := by
      ext c
      obtain ⟨k, rfl⟩ := Quot.mk_surjective c
      change Quot.mk _ ((f ≫ g) ≫ k) = Quot.mk _ (f ≫ g ≫ k)
      rw [Category.assoc]
    have hcomp := hfg Q hQ
    rw [heq] at hcomp
    have hgb := hg Q hQ
    refine ⟨fun y₁ y₂ hy => ?_, fun x => ?_⟩
    · obtain ⟨z₁, rfl⟩ := hgb.2 y₁
      obtain ⟨z₂, rfl⟩ := hgb.2 y₂
      exact congr_arg (HClass.precomp g Q) (hcomp.1 hy)
    · obtain ⟨z, hz⟩ := hcomp.2 x
      exact ⟨HClass.precomp g Q z, hz⟩
  of_precomp f g hf hfg Q hQ := by
    have heq : HClass.precomp (f ≫ g) Q = HClass.precomp f Q ∘ HClass.precomp g Q := by
      ext c
      obtain ⟨k, rfl⟩ := Quot.mk_surjective c
      change Quot.mk _ ((f ≫ g) ≫ k) = Quot.mk _ (f ≫ g ≫ k)
      rw [Category.assoc]
    have hcomp := hfg Q hQ
    rw [heq] at hcomp
    have hfb := hf Q hQ
    refine ⟨fun z₁ z₂ hz => ?_, fun y => ?_⟩
    · exact hcomp.1 (congr_arg (HClass.precomp f Q) hz)
    · obtain ⟨z, hz⟩ := hcomp.2 (HClass.precomp f Q y)
      exact ⟨z, hfb.1 hz⟩

def W_kan : MorphismProperty SSet.{0} :=
  anodyneExtensions.{0}.comp modelCategoryQuillen.I.{0}.rlp

lemma W_kan_le_InH : W_kan ≤ InH := by
  intro X Y f ⟨fac⟩
  rw [← fac.fac]
  exact InH_twoOutOfThree.comp_mem _ _ (anodyne_le_InH _ fac.hi) (I_rlp_le_InH _ fac.hp)

lemma fibrant_trivialFib_of_inH {Z Y : SSet.{0}} (p : Z ⟶ Y) [Fibration p]
    [KanComplex Y] (hp : InH p) : modelCategoryQuillen.I.{0}.rlp p := by
  haveI : KanComplex Z := isFibrant_of_fibration p
  obtain ⟨cs, hcs⟩ := (hp Z this).2 (Quot.mk _ (𝟙 Z))
  obtain ⟨s, rfl⟩ := Quot.mk_surjective cs
  have hps : HomotopyRel Z Z (p ≫ s) (𝟙 Z) := by
    letI : Setoid (Z ⟶ Z) := ⟨HomotopyRel Z Z, homotopyRel_equivalence Z Z⟩
    exact Quotient.exact (α := Z ⟶ Z) hcs
  have hsp : HomotopyRel Y Y (s ≫ p) (𝟙 Y) := by
    have h1 : HClass.precomp p Y (Quot.mk _ (s ≫ p)) =
        HClass.precomp p Y (Quot.mk _ (𝟙 Y)) := by
      change Quot.mk _ (p ≫ s ≫ p) = Quot.mk _ (p ≫ 𝟙 Y)
      rw [Category.comp_id, ← Category.assoc]
      exact congr_arg (fun c => Quot.lift (fun f => Quot.mk _ (f ≫ p))
        (fun _ _ ⟨H⟩ => Quot.sound ⟨mkHomotopy (H.h ≫ p)
          (by simp [H.h₀]) (by simp [H.h₁])⟩) c) hcs
    have h2 := (hp Y inferInstance).1 h1
    letI : Setoid (Y ⟶ Y) := ⟨HomotopyRel Y Y, homotopyRel_equivalence Y Y⟩
    exact Quotient.exact (α := Y ⟶ Y) h2
  obtain ⟨HY⟩ := hsp
  obtain ⟨K, hK₀, hKp⟩ := lift_of_anodyne (ι₀ (X := Y)) (anodyne_ι₀ Y) p s HY.h
    (by rw [HY.h₀])
  let s' : Y ⟶ Z := ι₁ ≫ K
  have hs'p : s' ≫ p = 𝟙 Y := by
    dsimp [s']
    rw [Category.assoc, hKp, HY.h₁]
  have hs's : HomotopyRel Y Z s s' := ⟨mkHomotopy K hK₀ rfl⟩
  have hps' : HomotopyRel Z Z (𝟙 Z) (p ≫ s') := by
    letI := homotopyRel_equivalence Z Z
    have h1 : HomotopyRel Z Z (p ≫ s) (p ≫ s') :=
      ⟨mkHomotopy ((p ▷ Δ[1]) ≫ K) (by simp [ι₀_comp_assoc, hK₀])
        (by simp [ι₁_comp_assoc]; rfl)⟩
    exact (homotopyRel_equivalence Z Z).trans ((homotopyRel_equivalence Z Z).symm hps) h1
  obtain ⟨H₀⟩ := hps'
  -- Fiberwise homotopy H' : Z ⊗ Δ[1] ⟶ Z over Y from 𝟙 Z to p ≫ s'
  let po22 := horn₂₂.isPushout.{0}.map (MonoidalCategory.tensorLeft Z)
  have hw22 : (Z ◁ stdSimplex.δ (0 : Fin 2)) ≫ H₀.h =
      (Z ◁ stdSimplex.δ (0 : Fin 2)) ≫ (H₀.h ≫ p ≫ s') := by
    rw [← cancel_epi (prodStdZeroIso Z).inv, whiskerLeft_δ_zero_eq_ι₁_assoc, whiskerLeft_δ_zero_eq_ι₁_assoc]
    conv_rhs =>
      rw [← Category.assoc, H₀.h₁, Category.assoc, ← Category.assoc s' p s', hs'p, Category.id_comp]
    rw [H₀.h₁]
  let u22 : Z ⊗ (Λ[2, 2] : SSet.{0}) ⟶ Z := po22.desc H₀.h (H₀.h ≫ p ≫ s') hw22
  let σ0 : Δ[2] ⟶ (Δ[1] : SSet.{0}) := SSet.stdSimplex.σ (0 : Fin 2)
  have hσ0_1 : SSet.stdSimplex.δ (1 : Fin 3) ≫ σ0 = 𝟙 Δ[1] :=
    SSet.stdSimplex.δ_comp_σ_succ (i := (0 : Fin 2))
  have hσ0_0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ σ0 = 𝟙 Δ[1] :=
    SSet.stdSimplex.δ_comp_σ_self (i := (0 : Fin 2))
  have hσ0_2 : SSet.stdSimplex.δ (2 : Fin 3) ≫ σ0 =
      (SSet.stdSimplex : CosimplicialObject SSet.{0}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ (0 : Fin 1)) ≫
        SSet.stdSimplex.δ (1 : Fin 2) := by
    have hsim : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
        SimplexCategory.const ⦋1⦌ ⦋0⦌ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) := by
      ext k; fin_cases k <;> rfl
    exact congr_arg (fun f => (SSet.stdSimplex : CosimplicialObject SSet.{0}).map f) hsim
  obtain ⟨Φ, hΦ, hΦp⟩ := lift_of_anodyne (Z ◁ Λ[2, 2].ι)
    (anodyneExtensions.whiskerLeft (anodyneExtensions.horn_ι (n := 2) 2) Z) p
    u22 ((Z ◁ σ0) ≫ H₀.h ≫ p) (by
      apply po22.hom_ext
      · calc (Z ◁ horn₂₂.ι₀₂) ≫ u22 ≫ p
            = H₀.h ≫ p := by
                dsimp [u22]
                change (MonoidalCategory.tensorLeft Z).map horn₂₂.ι₀₂ ≫
                  po22.desc H₀.h (H₀.h ≫ p ≫ s') hw22 ≫ p = H₀.h ≫ p
                rw [po22.inl_desc_assoc]
          _ = (Z ◁ (stdSimplex.δ (1 : Fin 3) ≫ σ0)) ≫ H₀.h ≫ p := by
              rw [hσ0_1, whiskerLeft_id, Category.id_comp]
          _ = (Z ◁ horn₂₂.ι₀₂) ≫ (Z ◁ Λ[2, 2].ι) ≫ (Z ◁ σ0) ≫ H₀.h ≫ p := by
              dsimp [horn₂₂.ι₀₂]
              rw [← whiskerLeft_comp_assoc, horn.ι_ι, whiskerLeft_comp_assoc]
      · calc (Z ◁ horn₂₂.ι₁₂) ≫ u22 ≫ p
            = H₀.h ≫ p ≫ s' ≫ p := by
                dsimp [u22]
                change (MonoidalCategory.tensorLeft Z).map horn₂₂.ι₁₂ ≫
                  po22.desc H₀.h (H₀.h ≫ p ≫ s') hw22 ≫ p = H₀.h ≫ p ≫ s' ≫ p
                rw [po22.inr_desc_assoc]; simp only [Category.assoc]
          _ = H₀.h ≫ p := by rw [hs'p, Category.comp_id]
          _ = (Z ◁ (stdSimplex.δ (0 : Fin 3) ≫ σ0)) ≫ H₀.h ≫ p := by
              rw [hσ0_0, whiskerLeft_id, Category.id_comp]
          _ = (Z ◁ horn₂₂.ι₁₂) ≫ (Z ◁ Λ[2, 2].ι) ≫ (Z ◁ σ0) ≫ H₀.h ≫ p := by
              dsimp [horn₂₂.ι₁₂]
              rw [← whiskerLeft_comp_assoc, horn.ι_ι, whiskerLeft_comp_assoc])
  let H' : Z ⊗ Δ[1] ⟶ Z := (Z ◁ stdSimplex.δ (2 : Fin 3)) ≫ Φ
  have hH'0 : ι₀ ≫ H' = 𝟙 Z := by
    have hd : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :=
      stdSimplex.δ_comp_δ (i := (1 : Fin 2)) (j := (1 : Fin 2)) (by decide)
    calc ι₀ ≫ H'
        = ((prodStdZeroIso Z).inv ≫ (Z ◁ (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)))) ≫ Φ := by
          rw [← whiskerLeft_δ_one_eq_ι₀]; dsimp [H']; simp only [whiskerLeft_comp, Category.assoc]
      _ = ((prodStdZeroIso Z).inv ≫ (Z ◁ (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3)))) ≫ Φ := by
          rw [hd]
      _ = ((prodStdZeroIso Z).inv ≫ (Z ◁ stdSimplex.δ (1 : Fin 2))) ≫
            (Z ◁ (horn₂₂.ι₀₂ ≫ Λ[2, 2].ι)) ≫ Φ := by
          dsimp [horn₂₂.ι₀₂]
          rw [horn.ι_ι]
          simp only [whiskerLeft_comp, Category.assoc]
      _ = ι₀ ≫ (Z ◁ horn₂₂.ι₀₂) ≫ (Z ◁ Λ[2, 2].ι) ≫ Φ := by
          rw [← whiskerLeft_δ_one_eq_ι₀]
          simp only [whiskerLeft_comp, Category.assoc]
      _ = ι₀ ≫ H₀.h := by
          rw [hΦ]
          congr 1
          exact po22.inl_desc H₀.h (H₀.h ≫ p ≫ s') hw22
      _ = 𝟙 Z := H₀.h₀
  have hH'1 : ι₁ ≫ H' = p ≫ s' := by
    have hd : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :=
      stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
    calc ι₁ ≫ H'
        = ((prodStdZeroIso Z).inv ≫ (Z ◁ (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)))) ≫ Φ := by
          rw [← whiskerLeft_δ_zero_eq_ι₁]; dsimp [H']; simp only [whiskerLeft_comp, Category.assoc]
      _ = ((prodStdZeroIso Z).inv ≫ (Z ◁ (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3)))) ≫ Φ := by
          rw [hd]
      _ = ((prodStdZeroIso Z).inv ≫ (Z ◁ stdSimplex.δ (1 : Fin 2))) ≫
            (Z ◁ (horn₂₂.ι₁₂ ≫ Λ[2, 2].ι)) ≫ Φ := by
          dsimp [horn₂₂.ι₁₂]
          rw [horn.ι_ι]
          simp only [whiskerLeft_comp, Category.assoc]
      _ = ι₀ ≫ (Z ◁ horn₂₂.ι₁₂) ≫ (Z ◁ Λ[2, 2].ι) ≫ Φ := by
          rw [← whiskerLeft_δ_one_eq_ι₀]
          simp only [whiskerLeft_comp, Category.assoc]
      _ = ι₀ ≫ (H₀.h ≫ p ≫ s') := by
          rw [hΦ]
          congr 1
          exact po22.inr_desc H₀.h (H₀.h ≫ p ≫ s') hw22
      _ = p ≫ s' := by rw [← Category.assoc, H₀.h₀, Category.id_comp]
  have hH'p : H' ≫ p = fst Z Δ[1] ≫ p := by
    calc H' ≫ p
        = (Z ◁ (stdSimplex.δ (2 : Fin 3) ≫ σ0)) ≫ H₀.h ≫ p := by
          dsimp [H']
          rw [Category.assoc, hΦp, ← whiskerLeft_comp_assoc]
      _ = (Z ◁ (SSet.stdSimplex : CosimplicialObject SSet.{0}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) ≫
            (Z ◁ stdSimplex.δ (1 : Fin 2)) ≫ H₀.h ≫ p := by
          rw [hσ0_2, whiskerLeft_comp_assoc]
      _ = fst Z Δ[1] ≫ ι₀ ≫ H₀.h ≫ p := by
          have hfst : (Z ◁ (SSet.stdSimplex : CosimplicialObject SSet.{0}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) ≫
              (Z ◁ stdSimplex.δ (1 : Fin 2)) = fst Z Δ[1] ≫ ι₀ := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [ι₀_fst]
            · ext m x; simp [ι₀_snd, stdSimplex.δ_one_eq_const]
          rw [reassoc_of% hfst]
      _ = fst Z Δ[1] ≫ p := by rw [reassoc_of% H₀.h₀]
  -- Now lift any ∂Δ[n] ⟶ Δ[n] against p
  intro A B i hi
  rcases hi with ⟨n⟩
  constructor
  intro u v sq
  let F1 : (Δ[1] : SSet.{0}).Subcomplex := stdSimplex.face {(1 : Fin 2)}
  have hF1_anod : anodyneExtensions.{0} F1.ι := by
    have iso : CategoryTheory.Arrow.mk (stdSimplex.δ (0 : Fin 2)) ≅ CategoryTheory.Arrow.mk F1.ι :=
      CategoryTheory.Arrow.isoMk (stdSimplex.faceSingletonIso (1 : Fin 2)) (Iso.refl _) (by
        simp [F1, stdSimplex.faceSingletonIso_one_hom_comp_ι_eq_δ])
    exact (anodyneExtensions.arrow_mk_iso_iff iso).1 anodyne_of_δ_zero
  let e1 : (F1 : SSet.{0}) ≅ Δ[0] := (stdSimplex.faceSingletonIso (1 : Fin 2)).symm
  have he1_ι : e1.inv ≫ F1.ι = stdSimplex.δ (0 : Fin 2) :=
    stdSimplex.faceSingletonIso_one_hom_comp_ι_eq_δ
  let g_side : (∂Δ[n] : SSet.{0}) ⊗ Δ[1] ⟶ Z := (u ▷ Δ[1]) ≫ H'
  let g_end : Δ[n] ⊗ (F1 : SSet.{0}) ⟶ Z :=
    (Δ[n] ◁ e1.hom) ≫ (prodStdZeroIso Δ[n]).hom ≫ v ≫ s'
  have hcompat : (∂Δ[n].ι ▷ (F1 : SSet.{0})) ≫ g_end =
      ((∂Δ[n] : SSet.{0}) ◁ F1.ι) ≫ g_side := by
    rw [← cancel_epi ((prodStdZeroIso (∂Δ[n] : SSet.{0})).inv ≫ ((∂Δ[n] : SSet.{0}) ◁ e1.inv))]
    calc (prodStdZeroIso _).inv ≫ (_ ◁ e1.inv) ≫ (∂Δ[n].ι ▷ _) ≫ g_end
        = (prodStdZeroIso _).inv ≫ (∂Δ[n].ι ▷ Δ[0]) ≫ (prodStdZeroIso Δ[n]).hom ≫ v ≫ s' := by
          simp only [g_end, whisker_exchange_assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
            whiskerLeft_id, Category.id_comp]
      _ = ((prodStdZeroIso _).inv ≫ (prodStdZeroIso _).hom) ≫ ∂Δ[n].ι ≫ v ≫ s' := by
          simp
      _ = ∂Δ[n].ι ≫ v ≫ s' := by simp
      _ = u ≫ p ≫ s' := by rw [← reassoc_of% sq.w]
      _ = u ≫ ι₁ ≫ H' := by rw [hH'1]
      _ = ι₁ ≫ g_side := by simp [g_side, ι₁_comp_assoc]
      _ = (prodStdZeroIso _).inv ≫ (_ ◁ stdSimplex.δ (0 : Fin 2)) ≫ g_side := by
          rw [← whiskerLeft_δ_zero_eq_ι₁]; simp only [Category.assoc]
      _ = (prodStdZeroIso _).inv ≫ (_ ◁ e1.inv) ≫ (_ ◁ F1.ι) ≫ g_side := by
          rw [← he1_ι, whiskerLeft_comp_assoc]
  let g_union : (∂Δ[n].unionProd F1 : SSet.{0}) ⟶ Z :=
    (Subcomplex.unionProd.isPushout ∂Δ[n] F1).desc g_end g_side hcompat
  obtain ⟨W, hW, hWp⟩ := lift_of_anodyne (∂Δ[n].unionProd F1).ι
    (anodyneExtensions_unionProd_ι ∂Δ[n] F1 hF1_anod) p g_union (fst Δ[n] Δ[1] ≫ v) (by
      apply (Subcomplex.unionProd.isPushout ∂Δ[n] F1).hom_ext
      · calc Subcomplex.unionProd.ι₁ ∂Δ[n] F1 ≫ g_union ≫ p
            = g_end ≫ p := (Subcomplex.unionProd.isPushout ∂Δ[n] F1).inl_desc_assoc _ _ _ _
          _ = (Δ[n] ◁ e1.hom) ≫ (prodStdZeroIso Δ[n]).hom ≫ v ≫ s' ≫ p := by simp [g_end, Category.assoc]
          _ = (Δ[n] ◁ e1.hom) ≫ (prodStdZeroIso Δ[n]).hom ≫ v := by rw [hs'p, Category.comp_id]
          _ = (Δ[n] ◁ F1.ι) ≫ fst Δ[n] Δ[1] ≫ v := by
              simp [prodStdZeroIso, ← Category.assoc, whiskerLeft_fst]
          _ = Subcomplex.unionProd.ι₁ ∂Δ[n] F1 ≫ (∂Δ[n].unionProd F1).ι ≫
                fst Δ[n] Δ[1] ≫ v := by simp
      · calc Subcomplex.unionProd.ι₂ ∂Δ[n] F1 ≫ g_union ≫ p
            = g_side ≫ p := (Subcomplex.unionProd.isPushout ∂Δ[n] F1).inr_desc_assoc _ _ _ _
          _ = (u ▷ Δ[1]) ≫ fst Z Δ[1] ≫ p := by simp [g_side, hH'p, Category.assoc]
          _ = fst (∂Δ[n] : SSet.{0}) Δ[1] ≫ u ≫ p := by simp
          _ = fst (∂Δ[n] : SSet.{0}) Δ[1] ≫ ∂Δ[n].ι ≫ v := by rw [sq.w]
          _ = (∂Δ[n].ι ▷ Δ[1]) ≫ fst Δ[n] Δ[1] ≫ v := by simp
          _ = Subcomplex.unionProd.ι₂ ∂Δ[n] F1 ≫ (∂Δ[n].unionProd F1).ι ≫
                fst Δ[n] Δ[1] ≫ v := by simp)
  refine ⟨⟨{
    l := ι₀ ≫ W
    fac_left := by
      calc ∂Δ[n].ι ≫ ι₀ ≫ W
          = ι₀ ≫ (∂Δ[n].ι ▷ Δ[1]) ≫ W := by simp [ι₀_comp_assoc]
        _ = ι₀ ≫ Subcomplex.unionProd.ι₂ ∂Δ[n] F1 ≫ (∂Δ[n].unionProd F1).ι ≫ W := by simp
        _ = ι₀ ≫ Subcomplex.unionProd.ι₂ ∂Δ[n] F1 ≫ g_union := by rw [hW]
        _ = ι₀ ≫ g_side := by
            congr 1
            exact (Subcomplex.unionProd.isPushout ∂Δ[n] F1).inr_desc _ _ _
        _ = u ≫ ι₀ ≫ H' := by simp [g_side, ι₀_comp_assoc]
        _ = u := by rw [hH'0, Category.comp_id]
    fac_right := by
      calc (ι₀ ≫ W) ≫ p
          = ι₀ ≫ fst Δ[n] Δ[1] ≫ v := by rw [Category.assoc, hWp]
        _ = v := by simp [ι₀_fst_assoc] }⟩⟩

end HomotopyTheory


section MinimalFibrations

open SSet Classical

private lemma mem_face_obj_iff {n : ℕ} (S : Finset (Fin (n + 1))) {d : SimplexCategoryᵒᵖ}
    (x : (Δ[n] : SSet.{0}).obj d) :
    x ∈ (stdSimplex.face S).obj d ↔ ∀ i : Fin (d.unop.len + 1), (stdSimplex.objEquiv x).toOrderHom i ∈ S := by
  rcases d with ⟨⟨d⟩⟩
  exact stdSimplex.mem_face_iff S x

lemma degenerate_eq_of_face_eq {E : SSet.{0}} {n : ℕ} {x y : E _⦋n + 1⦌}
    (hx : x ∈ E.degenerate (n + 1)) (hy : y ∈ E.degenerate (n + 1))
    (h : ∀ i : Fin (n + 2), E.δ i x = E.δ i y) : x = y := by
  rw [E.degenerate_eq_iUnion_range_σ] at hx hy
  obtain ⟨j, z, rfl⟩ := Set.mem_iUnion.mp hx
  obtain ⟨k, w, rfl⟩ := Set.mem_iUnion.mp hy
  suffices aux : ∀ {j k : Fin (n + 1)} {z w : E _⦋n⦌}, j ≤ k →
      (∀ i : Fin (n + 2), E.δ i (E.σ j z) = E.δ i (E.σ k w)) → E.σ j z = E.σ k w by
    rcases le_total j k with hjk | hkj
    · exact aux hjk h
    · exact (aux hkj (fun i => (h i).symm)).symm
  intro j k z w hjk h
  rcases eq_or_lt_of_le hjk with rfl | hjk
  · have hzw : z = w := by
      have hi := h j.castSucc
      simpa [← ConcreteCategory.comp_apply, SimplicialObject.δ_comp_σ_self] using hi
    subst hzw
    rfl
  · obtain _ | n := n
    · have : j = k := Fin.ext (by omega)
      exact absurd this (ne_of_lt hjk)
    · obtain ⟨k', rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hjk)
      have hle : j ≤ k'.castSucc := Fin.le_def.mpr (Nat.le_of_lt_succ (Fin.lt_def.mp hjk))
      rcases eq_or_lt_of_le hle with rfl | hlt
      · have hzw : z = w := by
          have hi := h (k'.castSucc).succ
          have h1 : E.δ (k'.castSucc).succ (E.σ k'.castSucc z) = z := by
            simpa using ConcreteCategory.congr_hom (E.δ_comp_σ_succ (i := k'.castSucc)) z
          have h2 : E.δ (k'.castSucc).succ (E.σ k'.succ w) = w := by
            rw [← Fin.castSucc_succ]
            simpa using ConcreteCategory.congr_hom (E.δ_comp_σ_self (i := k'.succ)) w
          rw [h1, h2] at hi
          exact hi
        subst hzw
        have hz : E.σ k' (E.δ k'.succ z) = z := by
          have hi := h (k'.succ).succ
          have h1 : E.δ (k'.succ).succ (E.σ k'.castSucc z) = E.σ k' (E.δ k'.succ z) := by
            have := ConcreteCategory.congr_hom
              (E.δ_comp_σ_of_gt (i := k'.succ) (j := k') (by simp)) z
            simpa using this
          have h2 : E.δ (k'.succ).succ (E.σ k'.succ z) = z := by
            simpa using ConcreteCategory.congr_hom (E.δ_comp_σ_succ (i := k'.succ)) z
          rw [h1, h2] at hi
          exact hi
        calc E.σ k'.castSucc z
            = E.σ k'.castSucc (E.σ k' (E.δ k'.succ z)) := by rw [hz]
          _ = (E.σ k' ≫ E.σ k'.castSucc) (E.δ k'.succ z) := rfl
          _ = (E.σ k' ≫ E.σ k'.succ) (E.δ k'.succ z) := by
              rw [E.σ_comp_σ (le_refl k')]
          _ = E.σ k'.succ (E.σ k' (E.δ k'.succ z)) := rfl
          _ = E.σ k'.succ z := by rw [hz]
      · obtain ⟨i₀, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hlt)
        have hi₀k : i₀ < k' := Fin.castSucc_lt_castSucc_iff.mp hlt
        have hz : z = E.σ k' (E.δ i₀.castSucc w) := by
          have hi := h (i₀.castSucc).castSucc
          have h1 : E.δ (i₀.castSucc).castSucc (E.σ i₀.castSucc z) = z := by
            simpa using ConcreteCategory.congr_hom (E.δ_comp_σ_self (i := i₀.castSucc)) z
          have h2 : E.δ (i₀.castSucc).castSucc (E.σ k'.succ w) = E.σ k' (E.δ i₀.castSucc w) := by
            simpa using ConcreteCategory.congr_hom
              (E.δ_comp_σ_of_le (i := i₀.castSucc) (j := k') hle) w
          rw [h1, h2] at hi
          exact hi
        have hw : w = E.σ i₀ (E.δ k'.castSucc z) := by
          have hi := h (k'.castSucc).succ
          have h1 : E.δ (k'.castSucc).succ (E.σ i₀.castSucc z) = E.σ i₀ (E.δ k'.castSucc z) := by
            simpa using ConcreteCategory.congr_hom
              (E.δ_comp_σ_of_gt (i := k'.castSucc) (j := i₀) hlt) z
          have h2 : E.δ (k'.castSucc).succ (E.σ k'.succ w) = w := by
            rw [← Fin.castSucc_succ]
            simpa using ConcreteCategory.congr_hom (E.δ_comp_σ_self (i := k'.succ)) w
          rw [h1, h2] at hi
          exact hi.symm
        have hw' : w = E.σ i₀ (E.δ i₀.castSucc w) := by
          rw [hw, hz]
          congr 1
          simpa using ConcreteCategory.congr_hom (E.δ_comp_σ_self (i := k')) (E.δ i₀.castSucc w)
        calc E.σ i₀.castSucc z
            = E.σ i₀.castSucc (E.σ k' (E.δ i₀.castSucc w)) := by rw [hz]
          _ = (E.σ k' ≫ E.σ i₀.castSucc) (E.δ i₀.castSucc w) := rfl
          _ = (E.σ i₀ ≫ E.σ k'.succ) (E.δ i₀.castSucc w) := by
              rw [E.σ_comp_σ (le_of_lt hi₀k)]
          _ = E.σ k'.succ (E.σ i₀ (E.δ i₀.castSucc w)) := rfl
          _ = E.σ k'.succ w := by rw [← hw']

def FiberRel {E B : SSet.{0}} (p : E ⟶ B) (n : ℕ) (x y : E _⦋n⦌) : Prop :=
  let σ : Δ[n] ⟶ E := SSet.yonedaEquiv.symm x
  let τ : Δ[n] ⟶ E := SSet.yonedaEquiv.symm y
  σ ≫ p = τ ≫ p ∧ (boundary.{0} n).ι ≫ σ = (boundary.{0} n).ι ≫ τ ∧
  ∃ H : Δ[n] ⊗ Δ[1] ⟶ E,
    ι₀ ≫ H = σ ∧ ι₁ ≫ H = τ ∧
    ((boundary.{0} n).ι ▷ Δ[1]) ≫ H = fst _ _ ≫ (boundary.{0} n).ι ≫ σ ∧
    H ≫ p = fst _ _ ≫ (σ ≫ p)

lemma fiberRel_face_eq {E B : SSet.{0}} {p : E ⟶ B} {n : ℕ} {x y : E _⦋n + 1⦌}
    (h : FiberRel p (n + 1) x y) (i : Fin (n + 2)) : E.δ i x = E.δ i y := by
  have hbd := congr_arg (fun f => boundary.ι.{0} i ≫ f) h.2.1
  simp only [← Category.assoc, boundary.ι_ι] at hbd
  apply SSet.yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← stdSimplex.δ_comp_yonedaEquiv_symm]
  exact hbd

lemma fiberRel_of_left {E B : SSet.{0}} (p : E ⟶ B) [Fibration p] (n : ℕ) {x y z : E _⦋n⦌}
    (hxy : FiberRel p n x y) (hxz : FiberRel p n x z) : FiberRel p n y z := by
  rcases hxy with ⟨hpxy, hbdxy, H₁, hH₁0, hH₁1, hH₁bd, hH₁p⟩
  rcases hxz with ⟨hpxz, hbdxz, H₂, hH₂0, hH₂1, hH₂bd, hH₂p⟩
  let po20 := horn₂₀.isPushout.{0}.map (MonoidalCategory.tensorLeft (Δ[n] : SSet.{0}))
  let e0 : Δ[n] ⊗ Δ[0] ⟶ Δ[n] ⊗ Δ[1] :=
    (MonoidalCategory.tensorLeft (Δ[n] : SSet.{0})).map (stdSimplex.δ (1 : Fin 2))
  have he0 : e0 = (prodStdZeroIso (Δ[n] : SSet.{0})).hom ≫ ι₀ := by
    rw [← whiskerLeft_δ_one_eq_ι₀, Iso.hom_inv_id_assoc]; rfl
  have hw : e0 ≫ H₁ = e0 ≫ H₂ := by
    rw [he0, Category.assoc, Category.assoc, hH₁0, hH₂0]
  let u20 : Δ[n] ⊗ (Λ[2, 0] : SSet.{0}) ⟶ E := po20.desc H₁ H₂ hw
  let u_bd : (boundary.{0} n : SSet.{0}) ⊗ Δ[2] ⟶ E :=
    fst _ _ ≫ (boundary.{0} n).ι ≫ SSet.yonedaEquiv.symm x
  have hcompat : ((boundary.{0} n).ι ▷ (Λ[2, 0] : SSet.{0})) ≫ u20 =
      ((boundary.{0} n : SSet.{0}) ◁ Λ[2, 0].ι) ≫ u_bd := by
    apply (horn₂₀.isPushout.{0}.map (MonoidalCategory.tensorLeft (boundary.{0} n : SSet.{0}))).hom_ext
    · calc (_ ◁ horn₂₀.ι₀₁) ≫ ((boundary n).ι ▷ _) ≫ u20
          = ((boundary n).ι ▷ _) ≫ (_ ◁ horn₂₀.ι₀₁) ≫ u20 := by
            rw [← whisker_exchange_assoc]
        _ = ((boundary n).ι ▷ _) ≫ H₁ := by
            congr 1; exact po20.inl_desc H₁ H₂ hw
        _ = fst _ _ ≫ (boundary n).ι ≫ SSet.yonedaEquiv.symm x := hH₁bd
        _ = (_ ◁ horn₂₀.ι₀₁) ≫ (_ ◁ Λ[2, 0].ι) ≫ u_bd := by simp [u_bd]
    · calc (_ ◁ horn₂₀.ι₀₂) ≫ ((boundary n).ι ▷ _) ≫ u20
          = ((boundary n).ι ▷ _) ≫ (_ ◁ horn₂₀.ι₀₂) ≫ u20 := by
            rw [← whisker_exchange_assoc]
        _ = ((boundary n).ι ▷ _) ≫ H₂ := by
            congr 1; exact po20.inr_desc H₁ H₂ hw
        _ = fst _ _ ≫ (boundary n).ι ≫ SSet.yonedaEquiv.symm x := hH₂bd
        _ = (_ ◁ horn₂₀.ι₀₂) ≫ (_ ◁ Λ[2, 0].ι) ≫ u_bd := by simp [u_bd]
  let u_union : ((boundary.{0} n).unionProd (horn.{0} 2 0) : SSet.{0}) ⟶ E :=
    (Subcomplex.unionProd.isPushout (boundary n) (horn 2 0)).desc u20 u_bd hcompat
  obtain ⟨Φ, hΦ, hΦp⟩ := lift_of_anodyne ((boundary.{0} n).unionProd (horn.{0} 2 0)).ι
    (anodyneExtensions_unionProd_ι (boundary n) (horn 2 0) (anodyneExtensions.horn_ι (n := 2) 0))
    p u_union (fst _ _ ≫ (SSet.yonedaEquiv.symm x ≫ p)) (by
      apply (Subcomplex.unionProd.isPushout (boundary n) (horn 2 0)).hom_ext
      · rw [(Subcomplex.unionProd.isPushout (boundary n) (horn 2 0)).inl_desc_assoc]
        apply po20.hom_ext
        · change (MonoidalCategory.tensorLeft (Δ[n] : SSet.{0})).map horn₂₀.ι₀₁ ≫
            po20.desc H₁ H₂ hw ≫ p = _
          rw [po20.inl_desc_assoc, hH₁p]; simp
        · change (MonoidalCategory.tensorLeft (Δ[n] : SSet.{0})).map horn₂₀.ι₀₂ ≫
            po20.desc H₁ H₂ hw ≫ p = _
          rw [po20.inr_desc_assoc, hH₂p]; simp
      · rw [(Subcomplex.unionProd.isPushout (boundary n) (horn 2 0)).inr_desc_assoc]
        simp [u_bd])
  refine ⟨hpxy.symm.trans hpxz, hbdxy.symm.trans hbdxz,
    (Δ[n] ◁ stdSimplex.δ (0 : Fin 3)) ≫ Φ, ?_, ?_, ?_, ?_⟩
  · have hd : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) :=
      (stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)).symm
    calc ι₀ ≫ (Δ[n] ◁ stdSimplex.δ 0) ≫ Φ
        = (prodStdZeroIso _).inv ≫ (_ ◁ (stdSimplex.δ 1 ≫ stdSimplex.δ 0)) ≫ Φ := by
          rw [← whiskerLeft_δ_one_eq_ι₀]; simp [whiskerLeft_comp_assoc]
      _ = (prodStdZeroIso _).inv ≫ (_ ◁ (stdSimplex.δ 0 ≫ stdSimplex.δ 2)) ≫ Φ := by rw [hd]
      _ = ι₁ ≫ (_ ◁ horn₂₀.ι₀₁) ≫ (_ ◁ Λ[2, 0].ι) ≫ Φ := by
          have h01 : horn₂₀.ι₀₁ ≫ Λ[2, 0].ι = stdSimplex.δ (2 : Fin 3) := horn.ι_ι _ _ _
          rw [← whiskerLeft_δ_zero_eq_ι₁, ← h01]; simp only [whiskerLeft_comp, Category.assoc]
      _ = ι₁ ≫ H₁ := by
          have h1 : (_ ◁ Λ[2, 0].ι) ≫ Φ = u20 := by
            calc (_ ◁ Λ[2, 0].ι) ≫ Φ
                = Subcomplex.unionProd.ι₁ (boundary n) (horn 2 0) ≫
                    ((boundary n).unionProd (horn 2 0)).ι ≫ Φ := by simp
              _ = Subcomplex.unionProd.ι₁ (boundary n) (horn 2 0) ≫ u_union := by rw [hΦ]
              _ = u20 := (Subcomplex.unionProd.isPushout _ _).inl_desc _ _ _
          rw [h1]
          congr 1
          exact po20.inl_desc H₁ H₂ hw
      _ = SSet.yonedaEquiv.symm y := hH₁1
  · have hd : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :=
      (stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2)) (by decide)).symm
    calc ι₁ ≫ (Δ[n] ◁ stdSimplex.δ 0) ≫ Φ
        = (prodStdZeroIso _).inv ≫ (_ ◁ (stdSimplex.δ 0 ≫ stdSimplex.δ 0)) ≫ Φ := by
          rw [← whiskerLeft_δ_zero_eq_ι₁]; simp [whiskerLeft_comp_assoc]
      _ = (prodStdZeroIso _).inv ≫ (_ ◁ (stdSimplex.δ 0 ≫ stdSimplex.δ 1)) ≫ Φ := by rw [hd]
      _ = ι₁ ≫ (_ ◁ horn₂₀.ι₀₂) ≫ (_ ◁ Λ[2, 0].ι) ≫ Φ := by
          have h02 : horn₂₀.ι₀₂ ≫ Λ[2, 0].ι = stdSimplex.δ (1 : Fin 3) := horn.ι_ι _ _ _
          rw [← whiskerLeft_δ_zero_eq_ι₁, ← h02]; simp only [whiskerLeft_comp, Category.assoc]
      _ = ι₁ ≫ H₂ := by
          have h1 : (_ ◁ Λ[2, 0].ι) ≫ Φ = u20 := by
            calc (_ ◁ Λ[2, 0].ι) ≫ Φ
                = Subcomplex.unionProd.ι₁ (boundary n) (horn 2 0) ≫
                    ((boundary n).unionProd (horn 2 0)).ι ≫ Φ := by simp
              _ = Subcomplex.unionProd.ι₁ (boundary n) (horn 2 0) ≫ u_union := by rw [hΦ]
              _ = u20 := (Subcomplex.unionProd.isPushout _ _).inl_desc _ _ _
          rw [h1]
          congr 1
          exact po20.inr_desc H₁ H₂ hw
      _ = SSet.yonedaEquiv.symm z := hH₂1
  · have h2 : ((boundary n).ι ▷ Δ[2]) ≫ Φ = u_bd := by
      calc ((boundary n).ι ▷ Δ[2]) ≫ Φ
          = Subcomplex.unionProd.ι₂ (boundary n) (horn 2 0) ≫
              ((boundary n).unionProd (horn 2 0)).ι ≫ Φ := by simp
        _ = Subcomplex.unionProd.ι₂ (boundary n) (horn 2 0) ≫ u_union := by rw [hΦ]
        _ = u_bd := (Subcomplex.unionProd.isPushout _ _).inr_desc _ _ _
    calc ((boundary n).ι ▷ Δ[1]) ≫ (Δ[n] ◁ stdSimplex.δ 0) ≫ Φ
        = ((boundary n : SSet.{0}) ◁ stdSimplex.δ 0) ≫ ((boundary n).ι ▷ Δ[2]) ≫ Φ := by
          simp [whisker_exchange_assoc]
      _ = ((boundary n : SSet.{0}) ◁ stdSimplex.δ 0) ≫ u_bd := by rw [h2]
      _ = fst _ _ ≫ (boundary n).ι ≫ SSet.yonedaEquiv.symm y := by simp [u_bd, hbdxy]
  · simp [Category.assoc, hΦp, hpxy]

lemma fiberRel_equivalence {E B : SSet.{0}} (p : E ⟶ B) [Fibration p] (n : ℕ) :
    Equivalence (FiberRel p n) where
  refl x := ⟨rfl, rfl, fst _ _ ≫ SSet.yonedaEquiv.symm x, by simp, by simp, by simp, by simp⟩
  symm := fun {x _} hxy =>
    fiberRel_of_left p n hxy ⟨rfl, rfl, fst _ _ ≫ SSet.yonedaEquiv.symm x, by simp, by simp, by simp, by simp⟩
  trans := fun {x _ _} hxy hyz => fiberRel_of_left p n
    (fiberRel_of_left p n hxy ⟨rfl, rfl, fst _ _ ≫ SSet.yonedaEquiv.symm x, by simp, by simp, by simp, by simp⟩) hyz

noncomputable def minimalSetAux {E B : SSet.{0}} (p : E ⟶ B) [Fibration p]
    (n : ℕ) : Set (E _⦋n⦌) :=
  match n with
  | 0 =>
      letI s : Setoid (E _⦋0⦌) := ⟨FiberRel p 0, fiberRel_equivalence p 0⟩
      { x : E _⦋0⦌ | x = Quotient.out (Quotient.mk s x) }
  | n + 1 =>
      let S_prev := minimalSetAux p n
      let Sub := { x : E _⦋n + 1⦌ // ∀ i : Fin (n + 2), E.δ i x ∈ S_prev }
      letI s : Setoid Sub := ⟨fun a b => FiberRel p (n + 1) a.1 b.1,
        (fiberRel_equivalence p (n + 1)).comap Subtype.val⟩
      let chooseRep : Quotient s → Sub := fun c =>
        if h : ∃ y : Sub, Quotient.mk s y = c ∧ y.1 ∈ E.degenerate (n + 1) then h.choose
        else Quotient.out c
      { x : E _⦋n + 1⦌ | ∃ hx : ∀ i : Fin (n + 2), E.δ i x ∈ S_prev,
          x = (chooseRep (Quotient.mk s ⟨x, hx⟩)).1 }

lemma minimalSetAux_faces {E B : SSet.{0}} (p : E ⟶ B) [Fibration p] {n : ℕ}
    {x : E _⦋n + 1⦌} (hx : x ∈ minimalSetAux p (n + 1)) (i : Fin (n + 2)) :
    E.δ i x ∈ minimalSetAux p n := by
  obtain ⟨h, _⟩ := hx
  exact h i

lemma minimalSetAux_deg {E B : SSet.{0}} (p : E ⟶ B) [Fibration p] {n : ℕ}
    {x : E _⦋n + 1⦌} (hxdeg : x ∈ E.degenerate (n + 1))
    (hxbd : ∀ i : Fin (n + 2), E.δ i x ∈ minimalSetAux p n) :
    x ∈ minimalSetAux p (n + 1) := by
  dsimp [minimalSetAux]
  refine ⟨hxbd, ?_⟩
  let S_prev := minimalSetAux p n
  let Sub := { x : E _⦋n + 1⦌ // ∀ i : Fin (n + 2), E.δ i x ∈ S_prev }
  letI s : Setoid Sub := ⟨fun a b => FiberRel p (n + 1) a.1 b.1,
    (fiberRel_equivalence p (n + 1)).comap Subtype.val⟩
  have hex : ∃ y : Sub, Quotient.mk s y = Quotient.mk s ⟨x, hxbd⟩ ∧ y.1 ∈ E.degenerate (n + 1) :=
    ⟨⟨x, hxbd⟩, rfl, hxdeg⟩
  change x = (if h : ∃ y : Sub, Quotient.mk s y = Quotient.mk s ⟨x, hxbd⟩ ∧ y.1 ∈ E.degenerate (n + 1)
    then h.choose else (Quotient.mk s ⟨x, hxbd⟩).out).1
  rw [dif_pos hex]
  have hyrel : FiberRel p (n + 1) hex.choose.1 x := Quotient.exact (α := Sub) hex.choose_spec.1
  exact (degenerate_eq_of_face_eq hex.choose_spec.2 hxdeg (fun i => fiberRel_face_eq hyrel i)).symm

lemma minimalSetAux_map {E B : SSet.{0}} (p : E ⟶ B) [Fibration p] :
    ∀ n m : ℕ, ∀ (f : ⦋m⦌ ⟶ ⦋n⦌) (x : E _⦋n⦌),
      x ∈ minimalSetAux p n → E.map f.op x ∈ minimalSetAux p m := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ihn =>
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
      intro f x hx
      by_cases hinj : Function.Injective f.toOrderHom
      · have hle : m ≤ n := by
          have hcard := Fintype.card_le_of_injective f.toOrderHom hinj
          simpa using hcard
        rcases eq_or_lt_of_le hle with rfl | hlt
        · have hsurj : Function.Surjective f.toOrderHom :=
            (Fintype.bijective_iff_injective_and_card f.toOrderHom).mpr ⟨hinj, rfl⟩ |>.2
          haveI : Epi f := SimplexCategory.epi_iff_surjective.mpr hsurj
          rw [SimplexCategory.eq_id_of_epi f, op_id, E.map_id]
          exact hx
        · obtain _ | n' := n
          · exact absurd hlt (Nat.not_lt_zero _)
          · have hnsurj : ¬ Function.Surjective f.toOrderHom := by
              intro hsurj
              have hcard := Fintype.card_le_of_surjective f.toOrderHom hsurj
              simp only [Fintype.card_fin] at hcard
              lia
            obtain ⟨i, g, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective f hnsurj
            rw [op_comp, FunctorToTypes.map_comp_apply]
            exact ihn n' (Nat.lt_succ_self n') m g _ (minimalSetAux_faces p hx i)
      · obtain _ | m' := m
        · exfalso
          apply hinj
          intro a b _
          exact Fin.ext (by have ha := a.isLt; have hb := b.isLt; dsimp at ha hb; omega)
        · obtain ⟨j, g, rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective f hinj
          apply minimalSetAux_deg p
          · rw [op_comp, FunctorToTypes.map_comp_apply]
            exact E.σ_mem_degenerate j (E.map g.op x)
          · intro i
            have hface : E.δ i (E.map (SimplexCategory.σ j ≫ g).op x) =
                E.map (SimplexCategory.δ i ≫ SimplexCategory.σ j ≫ g).op x := by
              simp [SimplicialObject.δ, E.map_comp]
            rw [hface]
            exact ihm m' (Nat.lt_succ_self m') _ x hx

noncomputable def minimalSubcomplex {E B : SSet.{0}} (p : E ⟶ B) [Fibration p] : E.Subcomplex where
  obj n := minimalSetAux p n.unop.len
  map {n m} f x hx := minimalSetAux_map p n.unop.len m.unop.len f.unop x hx

lemma minimalSubcomplex_minimal {E B : SSet.{0}} (p : E ⟶ B) [Fibration p] {n : ℕ}
    {x y : E _⦋n⦌} (hx : x ∈ (minimalSubcomplex p).obj (op ⦋n⦌))
    (hy : y ∈ (minimalSubcomplex p).obj (op ⦋n⦌)) (hxy : FiberRel p n x y) : x = y := by
  obtain _ | n := n
  · dsimp [minimalSubcomplex, minimalSetAux] at hx hy
    letI s : Setoid (E _⦋0⦌) := ⟨FiberRel p 0, fiberRel_equivalence p 0⟩
    have heq : Quotient.mk s x = Quotient.mk s y := Quotient.sound hxy
    rw [hx, hy, heq]
  · dsimp [minimalSubcomplex, minimalSetAux] at hx hy
    obtain ⟨hxbd, hxeq⟩ := hx
    obtain ⟨hybd, hyeq⟩ := hy
    let S_prev := minimalSetAux p n
    let Sub := { z : E _⦋n + 1⦌ // ∀ i : Fin (n + 2), E.δ i z ∈ S_prev }
    letI s : Setoid Sub := ⟨fun a b => FiberRel p (n + 1) a.1 b.1,
      (fiberRel_equivalence p (n + 1)).comap Subtype.val⟩
    have heq : Quotient.mk s ⟨x, hxbd⟩ = Quotient.mk s ⟨y, hybd⟩ := Quotient.sound hxy
    rw [hxeq, hyeq, heq]

lemma minimalSubcomplex_exists {E B : SSet.{0}} (p : E ⟶ B) [Fibration p] {n : ℕ}
    (x : E _⦋n⦌)
    (hxbd : Subcomplex.range ((boundary.{0} n).ι ≫ SSet.yonedaEquiv.symm x) ≤ minimalSubcomplex p) :
    ∃ y ∈ (minimalSubcomplex p).obj (op ⦋n⦌), FiberRel p n x y := by
  obtain _ | n := n
  · letI s : Setoid (E _⦋0⦌) := ⟨FiberRel p 0, fiberRel_equivalence p 0⟩
    let y : E _⦋0⦌ := Quotient.out (Quotient.mk s x)
    refine ⟨y, ?_, ?_⟩
    · dsimp [minimalSubcomplex, minimalSetAux]
      have : Quotient.mk s y = Quotient.mk s x := Quotient.out_eq (Quotient.mk s x)
      rw [this]
    · exact Quotient.exact (Quotient.out_eq (Quotient.mk s x)).symm
  · have hfaces : ∀ i : Fin (n + 2), E.δ i x ∈ minimalSetAux p n := by
      intro i
      have hmem : ((boundary.ι.{0} i ≫ (boundary (n + 1)).ι ≫ SSet.yonedaEquiv.symm x)).app (op ⦋n⦌)
          (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) ∈ (minimalSubcomplex p).obj (op ⦋n⦌) := by
        apply hxbd (op ⦋n⦌)
        exact ⟨((boundary.ι.{0} i).app (op ⦋n⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))), rfl⟩
      have hval : ((boundary.ι.{0} i ≫ (boundary (n + 1)).ι ≫ SSet.yonedaEquiv.symm x)).app (op ⦋n⦌)
          (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) = E.δ i x := by
        rw [← Category.assoc, boundary.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm]
        simp
      rw [hval] at hmem
      exact hmem
    let S_prev := minimalSetAux p n
    let Sub := { z : E _⦋n + 1⦌ // ∀ i : Fin (n + 2), E.δ i z ∈ S_prev }
    letI s : Setoid Sub := ⟨fun a b => FiberRel p (n + 1) a.1 b.1,
      (fiberRel_equivalence p (n + 1)).comap Subtype.val⟩
    let chooseRep : Quotient s → Sub := fun c =>
      if h : ∃ y : Sub, Quotient.mk s y = c ∧ y.1 ∈ E.degenerate (n + 1) then h.choose
      else Quotient.out c
    let y : Sub := chooseRep (Quotient.mk s ⟨x, hfaces⟩)
    refine ⟨y.1, ?_, ?_⟩
    · by_cases h : ∃ z : Sub, Quotient.mk s z = Quotient.mk s ⟨x, hfaces⟩ ∧ z.1 ∈ E.degenerate (n + 1)
      · have hy_eq : y = h.choose := by dsimp [y, chooseRep]; rw [dif_pos h]
        exact minimalSetAux_deg p (hy_eq ▸ h.choose_spec.2) y.2
      · have hy_eq : y = Quotient.out (Quotient.mk s ⟨x, hfaces⟩) := by
          dsimp [y, chooseRep]; rw [dif_neg h]
        have hq : Quotient.mk s ⟨y.1, y.2⟩ = Quotient.mk s ⟨x, hfaces⟩ := by
          change Quotient.mk s y = Quotient.mk s ⟨x, hfaces⟩
          rw [hy_eq]; exact Quotient.out_eq _
        dsimp [minimalSubcomplex, minimalSetAux]
        refine ⟨y.2, ?_⟩
        rw [dif_neg (by rw [hq]; exact h), hq]
        exact congrArg Subtype.val hy_eq
    · dsimp [y, chooseRep]
      split_ifs with h
      · exact (fiberRel_equivalence p (n + 1)).symm (Quotient.exact (α := Sub) h.choose_spec.1)
      · exact (fiberRel_equivalence p (n + 1)).symm (Quotient.exact (α := Sub) (Quotient.out_eq _))

section DeformRetract

open SSet.relativeCellComplexOfMono

noncomputable def skelHomotopyStep {Z Y : SSet.{0}} (p : Z ⟶ Y) [Fibration p]
    {d : ℕ} (H_d : (skeletonOfMono (minimalSubcomplex p).ι d : SSet.{0}) ⊗ Δ[1] ⟶ Z)
    (h0 : ι₀ ≫ H_d = Subcomplex.ι _)
    (h1 : Subcomplex.range (ι₁ ≫ H_d) ≤ minimalSubcomplex p)
    (hp : H_d ≫ p = fst _ _ ≫ Subcomplex.ι _ ≫ p) :
    { H_next : (skeletonOfMono (minimalSubcomplex p).ι (d + 1) : SSet.{0}) ⊗ Δ[1] ⟶ Z //
      (r (minimalSubcomplex p).ι d ▷ Δ[1]) ≫ H_next = H_d ∧
      ι₀ ≫ H_next = Subcomplex.ι _ ∧
      Subcomplex.range (ι₁ ≫ H_next) ≤ minimalSubcomplex p ∧
      H_next ≫ p = fst _ _ ≫ Subcomplex.ι _ ≫ p } := by
  let M := minimalSubcomplex p
  let I_d := skeletonOfMono M.ι d
  have cellH_ex (c : Cell M.ι d) : ∃ H_c : Δ[d] ⊗ Δ[1] ⟶ Z,
      (∂Δ[d].ι ▷ Δ[1]) ≫ H_c =
        ((Subcomplex.lift (∂Δ[d].ι ≫ c.map) (by
          intro m _ ⟨y, hy⟩
          rw [← hy]
          change y.1 ∈ (I_d.preimage c.map).obj m
          rw [c.preimage_map]
          exact y.2)) ▷ Δ[1]) ≫ H_d ∧
      ι₀ ≫ H_c = c.map ∧
      Subcomplex.range (ι₁ ≫ H_c) ≤ M ∧
      H_c ≫ p = fst _ _ ≫ c.map ≫ p := by
    let incl_bd : (∂Δ[d] : SSet.{0}) ⟶ (I_d : SSet.{0}) :=
      Subcomplex.lift (∂Δ[d].ι ≫ c.map) (by
        intro m _ ⟨y, hy⟩
        rw [← hy]
        change y.1 ∈ (I_d.preimage c.map).obj m
        rw [c.preimage_map]
        exact y.2)
    have hincl_bd : incl_bd ≫ I_d.ι = ∂Δ[d].ι ≫ c.map := Subcomplex.lift_ι _ _
    let h_bd : (∂Δ[d] : SSet.{0}) ⊗ Δ[1] ⟶ Z := (incl_bd ▷ Δ[1]) ≫ H_d
    have h_bd0 : ι₀ ≫ h_bd = ∂Δ[d].ι ≫ c.map := by
      dsimp [h_bd]
      rw [ι₀_comp_assoc, h0, hincl_bd]
    have h_bdp : h_bd ≫ p = fst _ _ ≫ ∂Δ[d].ι ≫ c.map ≫ p := by
      dsimp [h_bd]
      rw [Category.assoc, hp, ← Category.assoc _ (fst _ _), whiskerRight_fst,
        Category.assoc, reassoc_of% hincl_bd]
    let F0 : (Δ[1] : SSet.{0}).Subcomplex := stdSimplex.face {(0 : Fin 2)}
    have hF0_anod : anodyneExtensions.{0} F0.ι := by
      have iso : CategoryTheory.Arrow.mk (stdSimplex.δ (1 : Fin 2)) ≅ CategoryTheory.Arrow.mk F0.ι :=
        CategoryTheory.Arrow.isoMk (stdSimplex.faceSingletonIso (0 : Fin 2)) (Iso.refl _) (by
          simp [F0, stdSimplex.faceSingletonIso_zero_hom_comp_ι_eq_δ])
      exact (anodyneExtensions.arrow_mk_iso_iff iso).1 anodyne_of_δ_one
    let e0 : (F0 : SSet.{0}) ≅ Δ[0] := (stdSimplex.faceSingletonIso (0 : Fin 2)).symm
    have he0_ι : e0.inv ≫ F0.ι = stdSimplex.δ (1 : Fin 2) :=
      stdSimplex.faceSingletonIso_zero_hom_comp_ι_eq_δ
    let g_end : Δ[d] ⊗ (F0 : SSet.{0}) ⟶ Z := (Δ[d] ◁ e0.hom) ≫ (prodStdZeroIso Δ[d]).hom ≫ c.map
    have hcompat1 : (∂Δ[d].ι ▷ (F0 : SSet.{0})) ≫ g_end =
        ((∂Δ[d] : SSet.{0}) ◁ F0.ι) ≫ h_bd := by
      rw [← cancel_epi ((prodStdZeroIso (∂Δ[d] : SSet.{0})).inv ≫ ((∂Δ[d] : SSet.{0}) ◁ e0.inv))]
      calc (prodStdZeroIso _).inv ≫ (_ ◁ e0.inv) ≫ (∂Δ[d].ι ▷ _) ≫ g_end
          = (prodStdZeroIso _).inv ≫ (∂Δ[d].ι ▷ Δ[0]) ≫ (prodStdZeroIso Δ[d]).hom ≫ c.map := by
            simp only [g_end, whisker_exchange_assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
              whiskerLeft_id, Category.id_comp]
        _ = ∂Δ[d].ι ≫ c.map := by simp [prodStdZeroIso]
        _ = ι₀ ≫ h_bd := h_bd0.symm
        _ = (prodStdZeroIso _).inv ≫ (_ ◁ stdSimplex.δ (1 : Fin 2)) ≫ h_bd := by
            rw [← whiskerLeft_δ_one_eq_ι₀]; simp only [Category.assoc]
        _ = (prodStdZeroIso _).inv ≫ (_ ◁ e0.inv) ≫ (_ ◁ F0.ι) ≫ h_bd := by
            rw [← he0_ι, whiskerLeft_comp_assoc]
    let u_union1 : ((∂Δ[d]).unionProd F0 : SSet.{0}) ⟶ Z :=
      (Subcomplex.unionProd.isPushout ∂Δ[d] F0).desc g_end h_bd hcompat1
    obtain ⟨K, hK, hKp⟩ := lift_of_anodyne ((∂Δ[d]).unionProd F0).ι
      (anodyneExtensions_unionProd_ι ∂Δ[d] F0 hF0_anod) p u_union1
      (fst _ _ ≫ c.map ≫ p) (by
        apply (Subcomplex.unionProd.isPushout ∂Δ[d] F0).hom_ext
        · calc Subcomplex.unionProd.ι₁ ∂Δ[d] F0 ≫ u_union1 ≫ p
              = g_end ≫ p := (Subcomplex.unionProd.isPushout _ _).inl_desc_assoc _ _ _ _
            _ = (Δ[d] ◁ F0.ι) ≫ fst Δ[d] Δ[1] ≫ c.map ≫ p := by
                simp only [g_end, prodStdZeroIso, ← Category.assoc, whiskerLeft_fst]
            _ = Subcomplex.unionProd.ι₁ ∂Δ[d] F0 ≫ ((∂Δ[d]).unionProd F0).ι ≫
                  fst Δ[d] Δ[1] ≫ c.map ≫ p := by simp
        · calc Subcomplex.unionProd.ι₂ ∂Δ[d] F0 ≫ u_union1 ≫ p
              = h_bd ≫ p := (Subcomplex.unionProd.isPushout _ _).inr_desc_assoc _ _ _ _
            _ = fst _ _ ≫ ∂Δ[d].ι ≫ c.map ≫ p := h_bdp
            _ = Subcomplex.unionProd.ι₂ ∂Δ[d] F0 ≫ ((∂Δ[d]).unionProd F0).ι ≫
                  fst Δ[d] Δ[1] ≫ c.map ≫ p := by simp)
    have hK_bd : (∂Δ[d].ι ▷ Δ[1]) ≫ K = h_bd := by
      calc (∂Δ[d].ι ▷ Δ[1]) ≫ K
          = Subcomplex.unionProd.ι₂ ∂Δ[d] F0 ≫ ((∂Δ[d]).unionProd F0).ι ≫ K := by simp
        _ = Subcomplex.unionProd.ι₂ ∂Δ[d] F0 ≫ u_union1 := by rw [hK]
        _ = h_bd := (Subcomplex.unionProd.isPushout _ _).inr_desc _ _ _
    have hK_0 : ι₀ ≫ K = c.map := by
      calc ι₀ ≫ K
          = (prodStdZeroIso _).inv ≫ (_ ◁ e0.inv) ≫ (_ ◁ F0.ι) ≫ K := by
            rw [← whiskerLeft_δ_one_eq_ι₀]; simp only [Category.assoc]; rw [← he0_ι, whiskerLeft_comp_assoc]
        _ = (prodStdZeroIso _).inv ≫ (_ ◁ e0.inv) ≫ Subcomplex.unionProd.ι₁ ∂Δ[d] F0 ≫
              ((∂Δ[d]).unionProd F0).ι ≫ K := by simp
        _ = (prodStdZeroIso _).inv ≫ (_ ◁ e0.inv) ≫ g_end := by
            rw [hK]
            congr 2
            exact (Subcomplex.unionProd.isPushout _ _).inl_desc _ _ _
        _ = c.map := by simp [g_end, prodStdZeroIso, ← whiskerLeft_comp_assoc]
    let x1 : Z _⦋d⦌ := SSet.yonedaEquiv (ι₁ ≫ K)
    have hx1_bd : Subcomplex.range ((boundary.{0} d).ι ≫ SSet.yonedaEquiv.symm x1) ≤ M := by
      have heq : (boundary.{0} d).ι ≫ SSet.yonedaEquiv.symm x1 = incl_bd ≫ ι₁ ≫ H_d := by
        dsimp [x1]
        rw [Equiv.symm_apply_apply, ← ι₁_comp_assoc, hK_bd]
        dsimp [h_bd]
        rw [← ι₁_comp_assoc]
      rw [heq]
      calc Subcomplex.range (incl_bd ≫ ι₁ ≫ H_d)
          ≤ Subcomplex.range (ι₁ ≫ H_d) := by
            intro m _ ⟨a, ha⟩; rw [← ha]; exact ⟨incl_bd.app m a, rfl⟩
        _ ≤ M := h1
    obtain ⟨y, hyM, hrel⟩ := minimalSubcomplex_exists p x1 hx1_bd
    rcases hrel with ⟨hpy, hbdy, L, hL0, hL1, hLbd, hLp⟩
    -- Glue K and L on Λ[2, 1] using σ 1 : Δ[2] ⟶ Δ[1] on ∂Δ[d] ⊗ Δ[2]
    let po21 := horn₂₁.isPushout.{0}.map (MonoidalCategory.tensorLeft (Δ[d] : SSet.{0}))
    let e1_mid : Δ[d] ⊗ Δ[0] ⟶ Δ[d] ⊗ Δ[1] :=
      (MonoidalCategory.tensorLeft (Δ[d] : SSet.{0})).map (stdSimplex.δ (0 : Fin 2))
    let e0_mid : Δ[d] ⊗ Δ[0] ⟶ Δ[d] ⊗ Δ[1] :=
      (MonoidalCategory.tensorLeft (Δ[d] : SSet.{0})).map (stdSimplex.δ (1 : Fin 2))
    have hw21 : e1_mid ≫ K = e0_mid ≫ L := by
      have he1 : e1_mid = (prodStdZeroIso Δ[d]).hom ≫ ι₁ := by
        rw [← whiskerLeft_δ_zero_eq_ι₁, Iso.hom_inv_id_assoc]; rfl
      have he0' : e0_mid = (prodStdZeroIso Δ[d]).hom ≫ ι₀ := by
        rw [← whiskerLeft_δ_one_eq_ι₀, Iso.hom_inv_id_assoc]; rfl
      rw [he1, he0', Category.assoc, Category.assoc, hL0]
      dsimp [x1]
      rw [Equiv.symm_apply_apply]
    let u21 : Δ[d] ⊗ (Λ[2, 1] : SSet.{0}) ⟶ Z := po21.desc K L hw21
    let σ1 : Δ[2] ⟶ (Δ[1] : SSet.{0}) := SSet.stdSimplex.σ (1 : Fin 2)
    have hσ1_2 : SSet.stdSimplex.δ (2 : Fin 3) ≫ σ1 = 𝟙 Δ[1] :=
      SSet.stdSimplex.δ_comp_σ_succ (i := (1 : Fin 2))
    have hσ1_1 : SSet.stdSimplex.δ (1 : Fin 3) ≫ σ1 = 𝟙 Δ[1] :=
      SSet.stdSimplex.δ_comp_σ_self (i := (1 : Fin 2))
    have hσ1_0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ σ1 =
        (SSet.stdSimplex : CosimplicialObject SSet.{0}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫
          SSet.stdSimplex.δ (0 : Fin 2) := by
      have hsim : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
          SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (0 : Fin 2) := by
        ext k; fin_cases k <;> rfl
      exact congr_arg (fun f => (SSet.stdSimplex : CosimplicialObject SSet.{0}).map f) hsim
    let u_bd : (∂Δ[d] : SSet.{0}) ⊗ Δ[2] ⟶ Z := ((∂Δ[d] : SSet.{0}) ◁ σ1) ≫ h_bd
    have hcompat2 : (∂Δ[d].ι ▷ (Λ[2, 1] : SSet.{0})) ≫ u21 =
        ((∂Δ[d] : SSet.{0}) ◁ Λ[2, 1].ι) ≫ u_bd := by
      apply (horn₂₁.isPushout.{0}.map (MonoidalCategory.tensorLeft (∂Δ[d] : SSet.{0}))).hom_ext
      · calc (_ ◁ horn₂₁.ι₀₁) ≫ (∂Δ[d].ι ▷ _) ≫ u21
            = (∂Δ[d].ι ▷ _) ≫ (_ ◁ horn₂₁.ι₀₁) ≫ u21 := by rw [← whisker_exchange_assoc]
          _ = (∂Δ[d].ι ▷ _) ≫ K := by congr 1; exact po21.inl_desc K L hw21
          _ = h_bd := hK_bd
          _ = (_ ◁ ((horn₂₁.ι₀₁ ≫ Λ[2, 1].ι) ≫ σ1)) ≫ h_bd := by
              have : (horn₂₁.ι₀₁ ≫ Λ[2, 1].ι) ≫ σ1 = 𝟙 Δ[1] := by
                rw [horn.ι_ι]
                exact hσ1_2
              rw [this, whiskerLeft_id, Category.id_comp]
          _ = (_ ◁ horn₂₁.ι₀₁) ≫ (_ ◁ Λ[2, 1].ι) ≫ u_bd := by
              dsimp [u_bd]; rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
      · calc (_ ◁ horn₂₁.ι₁₂) ≫ (∂Δ[d].ι ▷ _) ≫ u21
            = (∂Δ[d].ι ▷ _) ≫ (_ ◁ horn₂₁.ι₁₂) ≫ u21 := by rw [← whisker_exchange_assoc]
          _ = (∂Δ[d].ι ▷ _) ≫ L := by congr 1; exact po21.inr_desc K L hw21
          _ = fst _ _ ≫ ∂Δ[d].ι ≫ SSet.yonedaEquiv.symm x1 := hLbd
          _ = fst _ _ ≫ ι₁ ≫ h_bd := by
              rw [show ∂Δ[d].ι ≫ SSet.yonedaEquiv.symm x1 = ι₁ ≫ h_bd from by
                dsimp [x1]; rw [Equiv.symm_apply_apply, ← ι₁_comp_assoc, hK_bd]]
          _ = (_ ◁ (SSet.stdSimplex : CosimplicialObject SSet.{0}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) ≫
                (_ ◁ stdSimplex.δ (0 : Fin 2)) ≫ h_bd := by
              have hfst : ((∂Δ[d] : SSet.{0}) ◁ (SSet.stdSimplex : CosimplicialObject SSet.{0}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) ≫
                  ((∂Δ[d] : SSet.{0}) ◁ stdSimplex.δ (0 : Fin 2)) = fst _ _ ≫ ι₁ := by
                apply CartesianMonoidalCategory.hom_ext
                · simp [ι₁_fst]
                · ext m x; simp [ι₁_snd, stdSimplex.δ_zero_eq_const]
              rw [reassoc_of% hfst]
          _ = (_ ◁ ((horn₂₁.ι₁₂ ≫ Λ[2, 1].ι) ≫ σ1)) ≫ h_bd := by
              have : (horn₂₁.ι₁₂ ≫ Λ[2, 1].ι) ≫ σ1 =
                  (SSet.stdSimplex : CosimplicialObject SSet.{0}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫
                    stdSimplex.δ (0 : Fin 2) := by
                rw [horn.ι_ι]
                exact hσ1_0
              rw [this, whiskerLeft_comp_assoc]
          _ = (_ ◁ horn₂₁.ι₁₂) ≫ (_ ◁ Λ[2, 1].ι) ≫ u_bd := by
              dsimp [u_bd]; rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
    let u_union2 : ((∂Δ[d]).unionProd (horn.{0} 2 1) : SSet.{0}) ⟶ Z :=
      (Subcomplex.unionProd.isPushout ∂Δ[d] (horn 2 1)).desc u21 u_bd hcompat2
    obtain ⟨Φ, hΦ, hΦp⟩ := lift_of_anodyne ((∂Δ[d]).unionProd (horn.{0} 2 1)).ι
      (anodyneExtensions_unionProd_ι ∂Δ[d] (horn 2 1) (anodyneExtensions.horn_ι (n := 2) 1))
      p u_union2 (fst _ _ ≫ c.map ≫ p) (by
        apply (Subcomplex.unionProd.isPushout ∂Δ[d] (horn 2 1)).hom_ext
        · rw [(Subcomplex.unionProd.isPushout _ _).inl_desc_assoc]
          apply po21.hom_ext
          · change (MonoidalCategory.tensorLeft (Δ[d] : SSet.{0})).map horn₂₁.ι₀₁ ≫
              po21.desc K L hw21 ≫ p = _
            rw [po21.inl_desc_assoc, hKp]; simp
          · change (MonoidalCategory.tensorLeft (Δ[d] : SSet.{0})).map horn₂₁.ι₁₂ ≫
              po21.desc K L hw21 ≫ p = _
            calc ((MonoidalCategory.tensorLeft (Δ[d] : SSet.{0})).map horn₂₁.ι₁₂ ≫
                  po21.desc K L hw21) ≫ p
                = L ≫ p := by rw [po21.inr_desc]
              _ = fst _ _ ≫ SSet.yonedaEquiv.symm x1 ≫ p := hLp
              _ = fst _ _ ≫ ι₁ ≫ K ≫ p := by
                  dsimp [x1]; rw [Equiv.symm_apply_apply, Category.assoc]
              _ = fst _ _ ≫ ι₁ ≫ fst _ _ ≫ c.map ≫ p := by rw [hKp]
              _ = fst _ _ ≫ c.map ≫ p := by simp [ι₁_fst_assoc]
              _ = ((MonoidalCategory.tensorLeft (Δ[d] : SSet.{0})).map horn₂₁.ι₁₂) ≫
                    (Δ[d] ◁ Λ[2, 1].ι) ≫ fst _ _ ≫ c.map ≫ p := by simp
        · rw [(Subcomplex.unionProd.isPushout _ _).inr_desc_assoc]
          simp [u_bd, h_bdp, Category.assoc])
    let H_c : Δ[d] ⊗ Δ[1] ⟶ Z := (Δ[d] ◁ stdSimplex.δ (1 : Fin 3)) ≫ Φ
    refine ⟨H_c, ?_, ?_, ?_, ?_⟩
    · have h2 : (∂Δ[d].ι ▷ Δ[2]) ≫ Φ = u_bd := by
        calc (∂Δ[d].ι ▷ Δ[2]) ≫ Φ
            = Subcomplex.unionProd.ι₂ ∂Δ[d] (horn 2 1) ≫
                ((∂Δ[d]).unionProd (horn 2 1)).ι ≫ Φ := by simp
          _ = Subcomplex.unionProd.ι₂ ∂Δ[d] (horn 2 1) ≫ u_union2 := by rw [hΦ]
          _ = u_bd := (Subcomplex.unionProd.isPushout _ _).inr_desc _ _ _
      calc (∂Δ[d].ι ▷ Δ[1]) ≫ H_c
          = ((∂Δ[d] : SSet.{0}) ◁ stdSimplex.δ (1 : Fin 3)) ≫ (∂Δ[d].ι ▷ Δ[2]) ≫ Φ := by
            simp [H_c, whisker_exchange_assoc]
        _ = ((∂Δ[d] : SSet.{0}) ◁ (stdSimplex.δ (1 : Fin 3) ≫ σ1)) ≫ h_bd := by
            rw [h2]; dsimp [u_bd]; rw [← whiskerLeft_comp_assoc]
        _ = h_bd := by rw [hσ1_1, whiskerLeft_id, Category.id_comp]
    · have hd : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) :=
        (stdSimplex.δ_comp_δ (i := (1 : Fin 2)) (j := (1 : Fin 2)) (by decide)).symm
      calc ι₀ ≫ H_c
          = (prodStdZeroIso _).inv ≫ (_ ◁ (stdSimplex.δ 1 ≫ stdSimplex.δ 1)) ≫ Φ := by
            rw [← whiskerLeft_δ_one_eq_ι₀]; simp [H_c, whiskerLeft_comp_assoc]
        _ = (prodStdZeroIso _).inv ≫ (_ ◁ (stdSimplex.δ 1 ≫ stdSimplex.δ 2)) ≫ Φ := by rw [hd]
        _ = ι₀ ≫ (_ ◁ horn₂₁.ι₀₁) ≫ (_ ◁ Λ[2, 1].ι) ≫ Φ := by
            have h01 : horn₂₁.ι₀₁ ≫ Λ[2, 1].ι = stdSimplex.δ (2 : Fin 3) := horn.ι_ι _ _ _
            rw [← whiskerLeft_δ_one_eq_ι₀, ← h01]; simp only [whiskerLeft_comp, Category.assoc]
        _ = ι₀ ≫ K := by
            have h1' : (_ ◁ Λ[2, 1].ι) ≫ Φ = u21 := by
              calc (_ ◁ Λ[2, 1].ι) ≫ Φ
                  = Subcomplex.unionProd.ι₁ ∂Δ[d] (horn 2 1) ≫
                      ((∂Δ[d]).unionProd (horn 2 1)).ι ≫ Φ := by simp
                _ = Subcomplex.unionProd.ι₁ ∂Δ[d] (horn 2 1) ≫ u_union2 := by rw [hΦ]
                _ = u21 := (Subcomplex.unionProd.isPushout _ _).inl_desc _ _ _
            rw [h1']
            change ι₀ ≫ (MonoidalCategory.tensorLeft (Δ[d] : SSet.{0})).map horn₂₁.ι₀₁ ≫
              po21.desc K L hw21 = ι₀ ≫ K
            rw [po21.inl_desc]
        _ = c.map := hK_0
    · have hd : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
          stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :=
        stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2)) (by decide)
      have hL1' : ι₁ ≫ H_c = SSet.yonedaEquiv.symm y := by
        calc ι₁ ≫ H_c
            = (prodStdZeroIso _).inv ≫ (_ ◁ (stdSimplex.δ 0 ≫ stdSimplex.δ 1)) ≫ Φ := by
              rw [← whiskerLeft_δ_zero_eq_ι₁]; simp [H_c, whiskerLeft_comp_assoc]
          _ = (prodStdZeroIso _).inv ≫ (_ ◁ (stdSimplex.δ 0 ≫ stdSimplex.δ 0)) ≫ Φ := by rw [hd]
          _ = ι₁ ≫ (_ ◁ horn₂₁.ι₁₂) ≫ (_ ◁ Λ[2, 1].ι) ≫ Φ := by
              have h12 : horn₂₁.ι₁₂ ≫ Λ[2, 1].ι = stdSimplex.δ (0 : Fin 3) := horn.ι_ι _ _ _
              rw [← whiskerLeft_δ_zero_eq_ι₁, ← h12]; simp only [whiskerLeft_comp, Category.assoc]
          _ = ι₁ ≫ L := by
              have h1' : (_ ◁ Λ[2, 1].ι) ≫ Φ = u21 := by
                calc (_ ◁ Λ[2, 1].ι) ≫ Φ
                    = Subcomplex.unionProd.ι₁ ∂Δ[d] (horn 2 1) ≫
                        ((∂Δ[d]).unionProd (horn 2 1)).ι ≫ Φ := by simp
                  _ = Subcomplex.unionProd.ι₁ ∂Δ[d] (horn 2 1) ≫ u_union2 := by rw [hΦ]
                  _ = u21 := (Subcomplex.unionProd.isPushout _ _).inl_desc _ _ _
              rw [h1']
              change ι₁ ≫ (MonoidalCategory.tensorLeft (Δ[d] : SSet.{0})).map horn₂₁.ι₁₂ ≫
                po21.desc K L hw21 = ι₁ ≫ L
              rw [po21.inr_desc]
          _ = SSet.yonedaEquiv.symm y := hL1
      rw [hL1']
      simpa [Subcomplex.range_eq_ofSimplex] using (Subcomplex.ofSimplex_le_iff y M).mpr hyM
    · simp [H_c, Category.assoc, hΦp]
  let cellH (c : Cell M.ι d) : { H_c : Δ[d] ⊗ Δ[1] ⟶ Z //
      (∂Δ[d].ι ▷ Δ[1]) ≫ H_c =
        ((Subcomplex.lift (∂Δ[d].ι ≫ c.map) (by
          intro m _ ⟨y, hy⟩
          rw [← hy]
          change y.1 ∈ (I_d.preimage c.map).obj m
          rw [c.preimage_map]
          exact y.2)) ▷ Δ[1]) ≫ H_d ∧
      ι₀ ≫ H_c = c.map ∧
      Subcomplex.range (ι₁ ≫ H_c) ≤ M ∧
      H_c ≫ p = fst _ _ ≫ c.map ≫ p } :=
    ⟨(cellH_ex c).choose, (cellH_ex c).choose_spec⟩
  let po := (isPushout M.ι d).map (MonoidalCategory.tensorRight Δ[1])
  let coconeSig := (isColimitOfPreserves (MonoidalCategory.tensorRight Δ[1])
    (coproductIsCoproduct (fun (_ : Cell M.ι d) => Δ[d])))
  let H_sig : (sigmaStdSimplex M.ι d) ⊗ Δ[1] ⟶ Z :=
    coconeSig.desc (Cofan.mk Z (fun c => (cellH c).1))
  have hw_po : (t M.ι d ▷ Δ[1]) ≫ H_d = (l M.ι d ▷ Δ[1]) ≫ H_sig := by
    let coconeSigB := (isColimitOfPreserves (MonoidalCategory.tensorRight Δ[1])
      (coproductIsCoproduct (fun (_ : Cell M.ι d) => (∂Δ[d] : SSet.{0}))))
    apply coconeSigB.hom_ext
    intro c
    have hL : (Sigma.ι (fun (_ : Cell M.ι d) => (∂Δ[d] : SSet.{0})) c.as ▷ Δ[1]) ≫ (l M.ι d ▷ Δ[1]) =
        (∂Δ[d].ι ▷ Δ[1]) ≫ (Sigma.ι (fun (_ : Cell M.ι d) => Δ[d]) c.as ▷ Δ[1]) := by
      change (c.as.ιSigmaBoundary ▷ Δ[1]) ≫ (l M.ι d ▷ Δ[1]) =
          (∂Δ[d].ι ▷ Δ[1]) ≫ (c.as.ιSigmaStdSimplex ▷ Δ[1])
      simp [← comp_whiskerRight]
    have hT : (Sigma.ι (fun (_ : Cell M.ι d) => (∂Δ[d] : SSet.{0})) c.as ▷ Δ[1]) ≫ (t M.ι d ▷ Δ[1]) =
        ((Subcomplex.lift (∂Δ[d].ι ≫ c.as.map) (by
          intro m _ ⟨y, hy⟩
          rw [← hy]
          change y.1 ∈ (I_d.preimage c.as.map).obj m
          rw [c.as.preimage_map]
          exact y.2)) ▷ Δ[1]) := by
      change (c.as.ιSigmaBoundary ▷ Δ[1]) ≫ (t M.ι d ▷ Δ[1]) = _
      simp [← comp_whiskerRight]
    change (Sigma.ι (fun (_ : Cell M.ι d) => (∂Δ[d] : SSet.{0})) c.as ▷ Δ[1]) ≫ (t M.ι d ▷ Δ[1]) ≫ H_d =
      (Sigma.ι (fun (_ : Cell M.ι d) => (∂Δ[d] : SSet.{0})) c.as ▷ Δ[1]) ≫ (l M.ι d ▷ Δ[1]) ≫ H_sig
    rw [reassoc_of% hT, reassoc_of% hL]
    have hdesc : (Sigma.ι (fun (_ : Cell M.ι d) => Δ[d]) c.as ▷ Δ[1]) ≫ H_sig = (cellH c.as).1 :=
      coconeSig.fac (Cofan.mk Z (fun c => (cellH c).1)) c
    rw [hdesc]
    exact (cellH c.as).2.1.symm
  let H_next : (skeletonOfMono M.ι (d + 1) : SSet.{0}) ⊗ Δ[1] ⟶ Z := po.desc H_d H_sig hw_po
  refine ⟨H_next, po.inl_desc H_d H_sig hw_po, ?_, ?_, ?_⟩
  · apply (isPushout M.ι d).hom_ext
    · calc r M.ι d ≫ ι₀ ≫ H_next
          = ι₀ ≫ (r M.ι d ▷ Δ[1]) ≫ H_next := by simp [ι₀_comp_assoc]
        _ = ι₀ ≫ H_d := by
            change ι₀ ≫ (MonoidalCategory.tensorRight Δ[1]).map (r M.ι d) ≫ po.desc H_d H_sig hw_po = _
            rw [po.inl_desc]
        _ = Subcomplex.ι _ := h0
        _ = r M.ι d ≫ Subcomplex.ι _ := (Subcomplex.homOfLE_ι _).symm
    · calc b M.ι d ≫ ι₀ ≫ H_next
          = ι₀ ≫ (b M.ι d ▷ Δ[1]) ≫ H_next := by simp [ι₀_comp_assoc]
        _ = ι₀ ≫ H_sig := by
            change ι₀ ≫ (MonoidalCategory.tensorRight Δ[1]).map (b M.ι d) ≫ po.desc H_d H_sig hw_po = _
            rw [po.inr_desc]
        _ = b M.ι d ≫ Subcomplex.ι _ := by
            apply Sigma.hom_ext
            intro c
            change c.ιSigmaStdSimplex ≫ ι₀ ≫ H_sig = c.ιSigmaStdSimplex ≫ b M.ι d ≫ Subcomplex.ι _
            have hc1 : c.ιSigmaStdSimplex ≫ ι₀ ≫ H_sig =
                ι₀ ≫ (c.ιSigmaStdSimplex ▷ Δ[1]) ≫ H_sig := by simp [ι₀_comp_assoc]
            rw [hc1]
            have hfac : (c.ιSigmaStdSimplex ▷ Δ[1]) ≫ H_sig = (cellH c).1 :=
              coconeSig.fac (Cofan.mk Z (fun c => (cellH c).1)) ⟨c⟩
            rw [hfac, (cellH c).2.2.1, c.ι_b_ι]
  · intro m _ ⟨z, hz⟩
    rw [← hz]
    have hmem := range_r_app_union_range_b_app M.ι d m
    have hz : z ∈ Set.range ((r M.ι d).app m) ∪ Set.range ((b M.ι d).app m) := by
      rw [hmem]; trivial
    rcases hz with ⟨z0, rfl⟩ | ⟨z1, rfl⟩
    · have hval : (ι₁ ≫ H_next).app m ((r M.ι d).app m z0) = (ι₁ ≫ H_d).app m z0 := by
        have heq : r M.ι d ≫ ι₁ ≫ H_next = ι₁ ≫ H_d := by
          rw [← ι₁_comp_assoc]
          change ι₁ ≫ (MonoidalCategory.tensorRight Δ[1]).map (r M.ι d) ≫ po.desc H_d H_sig hw_po = _
          rw [po.inl_desc]
        exact ConcreteCategory.congr_hom (congr_app heq m) z0
      rw [hval]
      exact h1 m ⟨z0, rfl⟩
    · obtain ⟨c, x, rfl⟩ := ιSigmaStdSimplex_jointly_surjective z1
      have hval : (ι₁ ≫ H_next).app m ((b M.ι d).app m (c.ιSigmaStdSimplex.app m x)) =
          (ι₁ ≫ (cellH c).1).app m x := by
        have heq : c.ιSigmaStdSimplex ≫ b M.ι d ≫ ι₁ ≫ H_next = ι₁ ≫ (cellH c).1 := by
          calc c.ιSigmaStdSimplex ≫ b M.ι d ≫ ι₁ ≫ H_next
              = ι₁ ≫ (c.ιSigmaStdSimplex ▷ Δ[1]) ≫ (b M.ι d ▷ Δ[1]) ≫ H_next := by
                simp [ι₁_comp_assoc]
            _ = ι₁ ≫ (c.ιSigmaStdSimplex ▷ Δ[1]) ≫ H_sig := by
                change _ = ι₁ ≫ (c.ιSigmaStdSimplex ▷ Δ[1]) ≫ H_sig
                congr 2
                exact po.inr_desc H_d H_sig hw_po
            _ = ι₁ ≫ (cellH c).1 := by
                congr 1
                exact coconeSig.fac (Cofan.mk Z (fun c => (cellH c).1)) ⟨c⟩
        exact ConcreteCategory.congr_hom (congr_app heq m) x
      rw [hval]
      exact (cellH c).2.2.2.1 m ⟨x, rfl⟩
  · apply po.hom_ext
    · have hinl := po.inl_desc H_d H_sig hw_po
      rw [← Category.assoc, hinl, hp]
      change fst (I_d : SSet.{0}) Δ[1] ≫ I_d.ι ≫ p =
        (r M.ι d ▷ Δ[1]) ≫ fst ((skeletonOfMono M.ι (d + 1) : SSet.{0})) Δ[1] ≫
          (skeletonOfMono M.ι (d + 1)).ι ≫ p
      rw [whiskerRight_fst_assoc, Subcomplex.homOfLE_ι_assoc]
    · have hinr := po.inr_desc H_d H_sig hw_po
      rw [← Category.assoc, hinr]
      apply coconeSig.hom_ext
      intro c
      change (c.as.ιSigmaStdSimplex ▷ Δ[1]) ≫ H_sig ≫ p = _
      rw [← Category.assoc]
      have hfac : (c.as.ιSigmaStdSimplex ▷ Δ[1]) ≫ H_sig = (cellH c.as).1 :=
        coconeSig.fac (Cofan.mk Z (fun c => (cellH c).1)) c
      rw [hfac, (cellH c.as).2.2.2.2]
      change fst _ _ ≫ c.as.map ≫ p =
        (c.as.ιSigmaStdSimplex ▷ Δ[1]) ≫ (b M.ι d ▷ Δ[1]) ≫ fst _ _ ≫ Subcomplex.ι _ ≫ p
      have hwf : ((c.as.ιSigmaStdSimplex ≫ b M.ι d) ▷ Δ[1]) ≫ fst _ _ =
          fst _ _ ≫ (c.as.ιSigmaStdSimplex ≫ b M.ι d) := whiskerRight_fst _ _
      rw [← comp_whiskerRight_assoc, reassoc_of% hwf, reassoc_of% c.as.ι_b_ι]

noncomputable def skelHomotopySeq {Z Y : SSet.{0}} (p : Z ⟶ Y) [Fibration p]
    (d : ℕ) : { H_d : (skeletonOfMono (minimalSubcomplex p).ι d : SSet.{0}) ⊗ Δ[1] ⟶ Z //
      ι₀ ≫ H_d = Subcomplex.ι _ ∧
      Subcomplex.range (ι₁ ≫ H_d) ≤ minimalSubcomplex p ∧
      H_d ≫ p = fst _ _ ≫ Subcomplex.ι _ ≫ p } :=
  match d with
  | 0 =>
      ⟨fst _ _ ≫ Subcomplex.ι _, by simp, by
        rw [ι₁_fst_assoc]
        change Subcomplex.range (skeletonOfMono (minimalSubcomplex p).ι 0).ι ≤ minimalSubcomplex p
        rw [skeletonOfMono_zero]
        intro m _ ⟨z, hz⟩
        rw [← hz]
        obtain ⟨w, hw⟩ := z.2
        change z.1 ∈ (minimalSubcomplex p).obj m
        rw [← hw]
        exact w.2, by simp⟩
  | d + 1 =>
      let prev := skelHomotopySeq p d
      let step := skelHomotopyStep p prev.1 prev.2.1 prev.2.2.1 prev.2.2.2
      ⟨step.1, step.2.2.1, step.2.2.2.1, step.2.2.2.2⟩

lemma skelHomotopySeq_succ {Z Y : SSet.{0}} (p : Z ⟶ Y) [Fibration p] (d : ℕ) :
    (r (minimalSubcomplex p).ι d ▷ Δ[1]) ≫ (skelHomotopySeq p (d + 1)).1 =
      (skelHomotopySeq p d).1 :=
  (skelHomotopyStep p (skelHomotopySeq p d).1 (skelHomotopySeq p d).2.1
    (skelHomotopySeq p d).2.2.1 (skelHomotopySeq p d).2.2.2).2.1

lemma skelHomotopySeq_mono {Z Y : SSet.{0}} (p : Z ⟶ Y) [Fibration p] (d₁ d₂ : ℕ) (h : d₁ ≤ d₂) :
    (Subcomplex.homOfLE ((skeletonOfMono (minimalSubcomplex p).ι).monotone h) ▷ Δ[1]) ≫
      (skelHomotopySeq p d₂).1 = (skelHomotopySeq p d₁).1 := by
  induction h with
  | refl => simp
  | @step m hm ih =>
      have heq : Subcomplex.homOfLE ((skeletonOfMono (minimalSubcomplex p).ι).monotone
            (Nat.le_succ_of_le hm)) =
          Subcomplex.homOfLE ((skeletonOfMono (minimalSubcomplex p).ι).monotone hm) ≫
            r (minimalSubcomplex p).ι m := rfl
      rw [heq, comp_whiskerRight_assoc, skelHomotopySeq_succ, ih]

def Minimal {M B : SSet.{0}} (q : M ⟶ B) : Prop :=
  ∀ (n : ℕ) (x y : M _⦋n⦌), FiberRel q n x y → x = y

lemma minimal_retract_homotopy {Z Y : SSet.{0}} (p : Z ⟶ Y) [Fibration p] :
    ∃ (M : SSet.{0}) (i : M ⟶ Z) (r : Z ⟶ M),
      i ≫ r = 𝟙 M ∧ Fibration (i ≫ p) ∧ Minimal (i ≫ p) ∧
      (modelCategoryQuillen.I.{0}.rlp (i ≫ p) → modelCategoryQuillen.I.{0}.rlp p) ∧
      (∃ H : Z ⊗ Δ[1] ⟶ Z, ι₀ ≫ H = 𝟙 Z ∧ ι₁ ≫ H = r ≫ i) := by
  let M := minimalSubcomplex p
  let rc := relativeCellComplexOfMono M.ι
  let colimZ := isColimitOfPreserves (MonoidalCategory.tensorRight Δ[1]) rc.isColimit
  let cocone : Cocone (rc.F ⋙ MonoidalCategory.tensorRight Δ[1]) :=
    { pt := Z
      ι :=
        { app := fun d => (skelHomotopySeq p d).1
          naturality := fun {d₁ d₂} h => by
            dsimp
            exact (skelHomotopySeq_mono p d₁ d₂ h.le).trans (Category.comp_id _).symm } }
  let H_ret : Z ⊗ Δ[1] ⟶ Z := colimZ.desc cocone
  have hH_0 : ι₀ ≫ H_ret = 𝟙 Z := by
    apply rc.isColimit.hom_ext
    intro d
    have hfac : (rc.incl.app d ▷ Δ[1]) ≫ H_ret = (skelHomotopySeq p d).1 := colimZ.fac cocone d
    have h1 : rc.incl.app d ≫ ι₀ ≫ H_ret = ι₀ ≫ (skelHomotopySeq p d).1 := by
      rw [← ι₀_comp_assoc]
      exact congrArg (ι₀ ≫ ·) hfac
    rw [h1, (skelHomotopySeq p d).2.1, Category.comp_id]
    rfl
  have hH_1_range : Subcomplex.range (ι₁ ≫ H_ret) ≤ M := by
    intro m _ ⟨z, hz⟩
    rw [← hz]
    have hsup : ⨆ d : ℕ, skeletonOfMono M.ι d = ⊤ := iSup_skeletonOfMono M.ι
    have hz : z ∈ (⨆ d : ℕ, skeletonOfMono M.ι d).obj m := by
      rw [hsup]; trivial
    rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hz
    obtain ⟨d, hd⟩ := hz
    have hval : (ι₁ ≫ H_ret).app m z =
        (ι₁ ≫ (skelHomotopySeq p d).1).app m ⟨z, hd⟩ := by
      have heq : (skeletonOfMono M.ι d).ι ≫ ι₁ ≫ H_ret = ι₁ ≫ (skelHomotopySeq p d).1 := by
        have hfac : ((skeletonOfMono M.ι d).ι ▷ Δ[1]) ≫ H_ret = (skelHomotopySeq p d).1 :=
          colimZ.fac cocone d
        rw [← ι₁_comp_assoc, hfac]
      exact ConcreteCategory.congr_hom (congr_app heq m) ⟨z, hd⟩
    rw [hval]
    exact (skelHomotopySeq p d).2.2.1 m ⟨⟨z, hd⟩, rfl⟩
  let r_map : Z ⟶ (M : SSet.{0}) := Subcomplex.lift (ι₁ ≫ H_ret) hH_1_range
  have hr_ι : r_map ≫ M.ι = ι₁ ≫ H_ret := Subcomplex.lift_ι _ _
  have hM_ret : M.ι ≫ r_map = 𝟙 (M : SSet.{0}) := by
    rw [← cancel_mono M.ι, Category.assoc, hr_ι, Category.id_comp]
    let e0 : (M : SSet.{0}) ⟶ (skeletonOfMono M.ι 0 : SSet.{0}) :=
      (skeletonOfMono M.ι 0).lift M.ι (by rw [skeletonOfMono_zero])
    have he0_ι : e0 ≫ (skeletonOfMono M.ι 0).ι = M.ι := Subcomplex.lift_ι _ _
    have hfac0 : ((skeletonOfMono M.ι 0).ι ▷ Δ[1]) ≫ H_ret = (skelHomotopySeq p 0).1 :=
      colimZ.fac cocone 0
    have heq : (M.ι ▷ Δ[1]) ≫ H_ret = fst _ _ ≫ M.ι := by
      calc (M.ι ▷ Δ[1]) ≫ H_ret
          = (e0 ▷ Δ[1]) ≫ ((skeletonOfMono M.ι 0).ι ▷ Δ[1]) ≫ H_ret := by
            rw [← comp_whiskerRight_assoc, he0_ι]
        _ = (e0 ▷ Δ[1]) ≫ (skelHomotopySeq p 0).1 := by rw [hfac0]
        _ = (e0 ▷ Δ[1]) ≫ fst _ _ ≫ (skeletonOfMono M.ι 0).ι := rfl
        _ = fst _ _ ≫ M.ι := by rw [whiskerRight_fst_assoc, he0_ι]
    calc M.ι ≫ ι₁ ≫ H_ret
        = ι₁ ≫ (M.ι ▷ Δ[1]) ≫ H_ret := by simp [ι₁_comp_assoc]
      _ = ι₁ ≫ fst _ _ ≫ M.ι := by rw [heq]
      _ = M.ι := by simp [ι₁_fst_assoc]
  have hH_p : H_ret ≫ p = fst _ _ ≫ p := by
    apply colimZ.hom_ext
    intro d
    have hfac : cocone.ι.app d = (skelHomotopySeq p d).1 := rfl
    rw [colimZ.fac_assoc cocone d]
    change (skelHomotopySeq p d).1 ≫ p = (rc.incl.app d ▷ Δ[1]) ≫ fst _ _ ≫ p
    rw [(skelHomotopySeq p d).2.2.2, whiskerRight_fst_assoc]
    rfl
  have hq_fib : Fibration (M.ι ≫ p) := by
    rw [HomotopicalAlgebra.fibration_iff]
    let ret : RetractArrow (M.ι ≫ p) p :=
      { i := Arrow.homMk M.ι (𝟙 Y) (by simp)
        r := Arrow.homMk r_map (𝟙 Y) (by
          simp only [Category.comp_id, CategoryTheory.Arrow.mk_left, CategoryTheory.Arrow.mk_right, CategoryTheory.Arrow.mk_hom]
          calc r_map ≫ M.ι ≫ p
              = (ι₁ ≫ H_ret) ≫ p := by rw [reassoc_of% hr_ι, Category.assoc]
            _ = ι₁ ≫ fst Z Δ[1] ≫ p := by rw [Category.assoc, hH_p]
            _ = p := by simp [ι₁_fst_assoc])
        retract := by ext <;> simp [hM_ret] }
    exact MorphismProperty.of_retract ret (by rwa [← HomotopicalAlgebra.fibration_iff])
  have hq_min : Minimal (M.ι ≫ p) := by
    intro n x y hxy
    rcases hxy with ⟨hp', hbd', L, hL0, hL1, hLbd, hLp⟩
    have hrel : FiberRel p n (M.ι.app _ x) (M.ι.app _ y) := by
      have hx_eq : SSet.yonedaEquiv.symm (M.ι.app _ x) = SSet.yonedaEquiv.symm x ≫ M.ι := by
        simp [yonedaEquiv_symm_comp]
      have hy_eq : SSet.yonedaEquiv.symm (M.ι.app _ y) = SSet.yonedaEquiv.symm y ≫ M.ι := by
        simp [yonedaEquiv_symm_comp]
      refine ⟨by rw [hx_eq, hy_eq, Category.assoc, Category.assoc]; exact hp',
        by rw [hx_eq, hy_eq, ← Category.assoc, ← Category.assoc, hbd'],
        L ≫ M.ι, by simp [hx_eq, reassoc_of% hL0], by simp [hy_eq, reassoc_of% hL1],
        by rw [hx_eq, ← reassoc_of% hLbd],
        by rw [hx_eq, Category.assoc, hLp]; simp only [Category.assoc]⟩
    have hxy' := minimalSubcomplex_minimal p x.2 y.2 hrel
    exact Subtype.ext hxy'
  refine ⟨(M : SSet.{0}), M.ι, r_map, hM_ret, hq_fib, hq_min, ?_, ⟨H_ret, hH_0, hr_ι.symm⟩⟩
  intro hq_triv A B i hi
  refine ⟨fun {u v} sq => ?_⟩
  rcases hi with ⟨n⟩
  let F1 : (Δ[1] : SSet.{0}).Subcomplex := stdSimplex.face {(1 : Fin 2)}
  have hF1_anod : anodyneExtensions.{0} F1.ι := by
    have iso : CategoryTheory.Arrow.mk (stdSimplex.δ (0 : Fin 2)) ≅ CategoryTheory.Arrow.mk F1.ι :=
      CategoryTheory.Arrow.isoMk (stdSimplex.faceSingletonIso (1 : Fin 2)) (Iso.refl _) (by
        simp [F1, stdSimplex.faceSingletonIso_one_hom_comp_ι_eq_δ])
    exact (anodyneExtensions.arrow_mk_iso_iff iso).1 anodyne_of_δ_zero
  let e1 : (F1 : SSet.{0}) ≅ Δ[0] := (stdSimplex.faceSingletonIso (1 : Fin 2)).symm
  have he1_ι : e1.inv ≫ F1.ι = stdSimplex.δ (0 : Fin 2) :=
    stdSimplex.faceSingletonIso_one_hom_comp_ι_eq_δ
  have hur : (u ≫ r_map) ≫ (M.ι ≫ p) = ∂Δ[n].ι ≫ v := by
    calc (u ≫ r_map) ≫ (M.ι ≫ p)
        = u ≫ (ι₁ ≫ H_ret) ≫ p := by simp [Category.assoc, reassoc_of% hr_ι]
      _ = u ≫ ι₁ ≫ fst Z Δ[1] ≫ p := by rw [Category.assoc, hH_p]
      _ = u ≫ p := by simp [ι₁_fst_assoc]
      _ = ∂Δ[n].ι ≫ v := sq.w
  obtain ⟨w1, hw1_l, hw1_r⟩ := lift_of_mono_trivialFib ∂Δ[n].ι (M.ι ≫ p) hq_triv
    (u ≫ r_map) v hur
  let g_side : (∂Δ[n] : SSet.{0}) ⊗ Δ[1] ⟶ Z := (u ▷ Δ[1]) ≫ H_ret
  let g_end : Δ[n] ⊗ (F1 : SSet.{0}) ⟶ Z :=
    (Δ[n] ◁ e1.hom) ≫ (prodStdZeroIso Δ[n]).hom ≫ w1 ≫ M.ι
  have hcompat : (∂Δ[n].ι ▷ (F1 : SSet.{0})) ≫ g_end =
      ((∂Δ[n] : SSet.{0}) ◁ F1.ι) ≫ g_side := by
    rw [← cancel_epi ((prodStdZeroIso (∂Δ[n] : SSet.{0})).inv ≫ ((∂Δ[n] : SSet.{0}) ◁ e1.inv))]
    calc (prodStdZeroIso _).inv ≫ (_ ◁ e1.inv) ≫ (∂Δ[n].ι ▷ _) ≫ g_end
        = ∂Δ[n].ι ≫ w1 ≫ M.ι := by
          simp [g_end, prodStdZeroIso, whisker_exchange_assoc, ← whiskerLeft_comp_assoc]
      _ = u ≫ r_map ≫ M.ι := by rw [reassoc_of% hw1_l]
      _ = u ≫ ι₁ ≫ H_ret := by rw [hr_ι]
      _ = ι₁ ≫ g_side := by simp [g_side, ι₁_comp_assoc]
      _ = (prodStdZeroIso _).inv ≫ (_ ◁ e1.inv) ≫ (_ ◁ F1.ι) ≫ g_side := by
          rw [← whiskerLeft_δ_zero_eq_ι₁]; simp only [Category.assoc]; rw [← he1_ι, whiskerLeft_comp_assoc]
  let g_union : (∂Δ[n].unionProd F1 : SSet.{0}) ⟶ Z :=
    (Subcomplex.unionProd.isPushout ∂Δ[n] F1).desc g_end g_side hcompat
  obtain ⟨W, hW, hWp⟩ := lift_of_anodyne (∂Δ[n].unionProd F1).ι
    (anodyneExtensions_unionProd_ι ∂Δ[n] F1 hF1_anod) p g_union (fst Δ[n] Δ[1] ≫ v) (by
      apply (Subcomplex.unionProd.isPushout ∂Δ[n] F1).hom_ext
      · rw [(Subcomplex.unionProd.isPushout _ _).inl_desc_assoc]
        calc g_end ≫ p
            = (Δ[n] ◁ e1.hom) ≫ (prodStdZeroIso Δ[n]).hom ≫ w1 ≫ (M.ι ≫ p) := by simp [g_end, Category.assoc]
          _ = (Δ[n] ◁ e1.hom) ≫ (prodStdZeroIso Δ[n]).hom ≫ v := by rw [hw1_r]
          _ = (Δ[n] ◁ F1.ι) ≫ fst Δ[n] Δ[1] ≫ v := by simp [prodStdZeroIso, ← Category.assoc, whiskerLeft_fst]
          _ = Subcomplex.unionProd.ι₁ ∂Δ[n] F1 ≫ (∂Δ[n].unionProd F1).ι ≫
                fst Δ[n] Δ[1] ≫ v := by simp
      · rw [(Subcomplex.unionProd.isPushout _ _).inr_desc_assoc]
        calc g_side ≫ p
            = (u ▷ Δ[1]) ≫ fst Z Δ[1] ≫ p := by simp [g_side, hH_p, Category.assoc]
          _ = fst (∂Δ[n] : SSet.{0}) Δ[1] ≫ u ≫ p := by simp
          _ = fst (∂Δ[n] : SSet.{0}) Δ[1] ≫ ∂Δ[n].ι ≫ v := by rw [sq.w]
          _ = Subcomplex.unionProd.ι₂ ∂Δ[n] F1 ≫ (∂Δ[n].unionProd F1).ι ≫
                fst Δ[n] Δ[1] ≫ v := by simp)
  refine ⟨⟨{
    l := ι₀ ≫ W
    fac_left := by
      calc ∂Δ[n].ι ≫ ι₀ ≫ W
          = ι₀ ≫ (∂Δ[n].ι ▷ Δ[1]) ≫ W := by simp [ι₀_comp_assoc]
        _ = ι₀ ≫ Subcomplex.unionProd.ι₂ ∂Δ[n] F1 ≫ (∂Δ[n].unionProd F1).ι ≫ W := by simp
        _ = ι₀ ≫ g_side := by
            rw [hW]
            congr 1
            exact (Subcomplex.unionProd.isPushout _ _).inr_desc _ _ _
        _ = u ≫ ι₀ ≫ H_ret := by simp [g_side, ι₀_comp_assoc]
        _ = u := by rw [hH_0, Category.comp_id]
    fac_right := by
      rw [Category.assoc, hWp]
      simp [ι₀_fst_assoc] }⟩⟩

end DeformRetract

section MinimalLocalTrivial

open SSet

noncomputable def subPreimageIso {X Y : SSet.{0}} {A₁ A₃ : X.Subcomplex} (hle : A₁ ≤ A₃)
    (e : Y ≅ (A₃ : SSet.{0})) :
    (A₁.preimage (e.hom ≫ A₃.ι) : SSet.{0}) ≅ (A₁ : SSet.{0}) where
  hom := Subcomplex.lift ((A₁.preimage (e.hom ≫ A₃.ι)).ι ≫ e.hom ≫ A₃.ι) (by
    intro m _ ⟨x, hx⟩; rw [← hx]; exact x.2)
  inv := (A₁.preimage (e.hom ≫ A₃.ι)).lift (Subcomplex.homOfLE hle ≫ e.inv) (by
    intro m _ ⟨x, hx⟩
    rw [← hx]
    change ((e.inv ≫ e.hom).app m ⟨x.1, hle m x.2⟩).1 ∈ A₁.obj m
    rw [e.inv_hom_id]
    exact x.2)
  hom_inv_id := by
    rw [← cancel_mono (A₁.preimage (e.hom ≫ A₃.ι)).ι, ← cancel_mono e.hom, ← cancel_mono A₃.ι]
    ext m ⟨x, hx⟩
    have hpt := ConcreteCategory.congr_hom (congr_app e.hom_inv_id m) x
    have hmk : (⟨(e.hom.app m x).1, hle m hx⟩ : A₃.obj m) = e.hom.app m x := Subtype.ext rfl
    change (e.hom.app m (e.inv.app m ⟨(e.hom.app m x).1, hle m hx⟩)).1 = (e.hom.app m x).1
    rw [hmk]
    exact congrArg (fun z => (e.hom.app m z).1) hpt
  inv_hom_id := by
    ext m ⟨x, hx⟩
    apply Subtype.ext
    have hpt := ConcreteCategory.congr_hom (congr_app e.inv_hom_id m) ⟨x, hle m hx⟩
    change ((e.inv ≫ e.hom).app m ⟨x, hle m hx⟩).1 = x
    rw [hpt]; rfl

noncomputable def faceUnion (m : ℕ) (S : Finset (Fin (m + 1))) : (Δ[m] : SSet.{0}).Subcomplex :=
  ⨆ (i : Fin (m + 1)) (_ : i ∈ S), stdSimplex.face ({i}ᶜ : Finset (Fin (m + 1)))

lemma faceUnion_eq_horn {m : ℕ} (b : Fin (m + 1)) :
    faceUnion m ({b}ᶜ : Finset (Fin (m + 1))) = horn.{0} m b := by
  rw [horn_eq_iSup]
  ext d x
  simp [faceUnion, stdSimplex.face_obj]

lemma faceUnion_anodyne_aux : ∀ (m : ℕ) (S : Finset (Fin (m + 1))),
    S.Nonempty → S ≠ Finset.univ → anodyneExtensions.{0} (faceUnion m S).ι := by
  intro m
  induction m with
  | zero =>
      intro S hS hSne
      exfalso
      obtain ⟨a, ha⟩ := hS
      apply hSne
      ext x
      have hxa : x = 0 := Fin.ext (by omega)
      have ha0 : a = 0 := Fin.ext (by omega)
      simp [hxa, ← ha0, ha]
  | succ m ihm =>
      have insert_anod : ∀ (S : Finset (Fin (m + 2))) (c b : Fin (m + 2)),
          S.Nonempty → c ∉ S → b ∉ insert c S →
          anodyneExtensions.{0} (Subcomplex.homOfLE (by
            intro d x hx
            simp only [faceUnion, Subfunctor.iSup_obj, Set.mem_iUnion] at hx ⊢
            obtain ⟨i, hi, hxi⟩ := hx
            exact ⟨i, Finset.mem_insert_of_mem hi, hxi⟩ :
            faceUnion (m + 1) S ≤ faceUnion (m + 1) (insert c S))) := by
        intro S c b hS hc hb
        let A₁ : (Δ[m + 1] : SSet.{0}).Subcomplex :=
          faceUnion (m + 1) S ⊓ stdSimplex.face ({c}ᶜ : Finset (Fin (m + 2)))
        let A₂ := faceUnion (m + 1) S
        let A₃ : (Δ[m + 1] : SSet.{0}).Subcomplex := stdSimplex.face ({c}ᶜ : Finset (Fin (m + 2)))
        let A₄ := faceUnion (m + 1) (insert c S)
        have sq : Subcomplex.BicartSq A₁ A₂ A₃ A₄ :=
          { sup_eq := by
              ext d x
              simp only [Subfunctor.max_obj, Set.mem_union, A₂, A₃, A₄, faceUnion,
                Subfunctor.iSup_obj, Set.mem_iUnion, Finset.mem_insert]
              constructor
              · rintro (⟨i, hi, hxi⟩ | hxc)
                · exact ⟨i, Or.inr hi, hxi⟩
                · exact ⟨c, Or.inl rfl, hxc⟩
              · rintro ⟨i, rfl | hi, hxi⟩
                · exact Or.inr hxi
                · exact Or.inl ⟨i, hi, hxi⟩
            inf_eq := rfl }
        let S' : Finset (Fin (m + 1)) := S.preimage c.succAbove (c.succAbove_right_injective.injOn)
        have hS'ne : S'.Nonempty := by
          obtain ⟨i, hi⟩ := hS
          have hic : i ≠ c := fun h => hc (h ▸ hi)
          obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hic
          exact ⟨i', by simpa [S'] using hi⟩
        have hS'nu : S' ≠ Finset.univ := by
          have hbc : b ≠ c := fun h => hb (Finset.mem_insert.mpr (Or.inl h))
          obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq hbc
          intro h
          have : b' ∈ S' := h ▸ Finset.mem_univ b'
          simp only [S', Finset.mem_preimage, hb'] at this
          exact hb (Finset.mem_insert_of_mem this)
        have hA1_iso : A₁.preimage ((stdSimplex.faceSingletonComplIso.{0} c).hom ≫ A₃.ι) = faceUnion m S' := by
          ext d x
          simp only [Subcomplex.preimage_obj, Set.mem_preimage, A₁, Subfunctor.min_obj,
            Set.mem_inter_iff, faceUnion, Subfunctor.iSup_obj, Set.mem_iUnion,
            mem_face_obj_iff, Finset.mem_compl, Finset.mem_singleton]
          have hmemA3 := ((stdSimplex.faceSingletonComplIso.{0} c).hom.app d x).2
          simp only [mem_face_obj_iff, Finset.mem_compl, Finset.mem_singleton] at hmemA3
          refine ⟨fun ⟨⟨i, hi, hxi⟩, _⟩ => ?_, fun ⟨i', hi', hxi'⟩ => ⟨⟨c.succAbove i', ?_, ?_⟩, hmemA3⟩⟩
          · have hic : i ≠ c := fun h => hc (h ▸ hi)
            obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hic
            refine ⟨i', by simpa [S'] using hi, fun k h => ?_⟩
            exact hxi k (congr_arg c.succAbove h)
          · simpa [S'] using hi'
          · intro k h
            exact hxi' k (Fin.succAbove_right_injective h)
        have hA1_anod : anodyneExtensions.{0} (Subcomplex.homOfLE sq.le₁₃) := by
          have hiso : CategoryTheory.Arrow.mk (faceUnion m S').ι ≅ CategoryTheory.Arrow.mk (Subcomplex.homOfLE sq.le₁₃) := by
            refine CategoryTheory.Arrow.isoMk
              ((Subcomplex.eqToIso hA1_iso).symm ≪≫
                subPreimageIso sq.le₁₃ (stdSimplex.faceSingletonComplIso.{0} c))
              (stdSimplex.faceSingletonComplIso.{0} c) ?_
            rw [← cancel_mono A₃.ι]
            ext d ⟨x, hx⟩ a
            rfl
          exact (anodyneExtensions.arrow_mk_iso_iff hiso).1 (ihm S' hS'ne hS'nu)
        exact MorphismProperty.of_isPushout sq.isPushout hA1_anod
      -- Reverse induction on `m + 1 - S.card`
      intro S hS hSne
      have hcard : S.card ≤ m + 1 := by
        have hlt : S.card < (Finset.univ : Finset (Fin (m + 2))).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hSne⟩)
        rw [Finset.card_univ, Fintype.card_fin] at hlt; omega
      have aux : ∀ k : ℕ, ∀ (S : Finset (Fin (m + 2))),
          S.Nonempty → S ≠ Finset.univ → m + 1 - S.card = k →
          anodyneExtensions.{0} (faceUnion (m + 1) S).ι := by
        intro k
        induction k with
        | zero =>
            intro S hS hSne hk
            have hScard : S.card = m + 1 := by
              have hlt : S.card < m + 2 := by
                have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                  ⟨Finset.subset_univ S, hSne⟩)
                rwa [Finset.card_univ, Fintype.card_fin] at this
              omega
            have hcomp : Sᶜ.card = 1 := by
              rw [Finset.card_compl, Fintype.card_fin, hScard]; omega
            obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcomp
            have hSeq : S = {b}ᶜ := by
              ext x
              have := Finset.mem_compl (s := S) (a := x)
              rw [hb, Finset.mem_singleton] at this
              simp only [Finset.mem_compl, Finset.mem_singleton]
              tauto
            subst hSeq
            rw [faceUnion_eq_horn]
            exact anodyneExtensions.horn_ι (n := m + 1) b
        | succ k ihk =>
            intro S hS hSne hk
            have hScard : S.card < m + 1 := by
              have : S.card ≤ m + 1 := by
                have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                  ⟨Finset.subset_univ S, hSne⟩)
                rw [Finset.card_univ, Fintype.card_fin] at this; omega
              omega
            have hcompl : 2 ≤ Sᶜ.card := by
              rw [Finset.card_compl, Fintype.card_fin]; lia
            obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp hcompl
            have hcS : c ∉ S := Finset.mem_compl.mp hc
            have hbS : b ∉ insert c S := by
              simp [Finset.mem_insert, hbc, Finset.mem_compl.mp hb]
            have h1 := insert_anod S c b hS hcS hbS
            have h2 := ihk (insert c S) ⟨c, Finset.mem_insert_self c S⟩
              (fun h => hbS (h ▸ Finset.mem_univ b)) (by
                rw [Finset.card_insert_of_notMem hcS]; lia)
            exact MorphismProperty.comp_mem _ _ _ h1 h2
      exact aux (m + 1 - S.card) S hS hSne rfl

lemma faceUnion_inter_compl_anodyne {m : ℕ} (S : Finset (Fin (m + 2))) (c b : Fin (m + 2))
    (hS : S.Nonempty) (hc : c ∉ S) (hb : b ∉ insert c S) :
    anodyneExtensions.{0} (Subcomplex.homOfLE (inf_le_right :
      faceUnion (m + 1) S ⊓ stdSimplex.face ({c}ᶜ : Finset (Fin (m + 2))) ≤
        stdSimplex.face ({c}ᶜ : Finset (Fin (m + 2))))) := by
  let A₁ : (Δ[m + 1] : SSet.{0}).Subcomplex :=
    faceUnion (m + 1) S ⊓ stdSimplex.face ({c}ᶜ : Finset (Fin (m + 2)))
  let A₃ : (Δ[m + 1] : SSet.{0}).Subcomplex := stdSimplex.face ({c}ᶜ : Finset (Fin (m + 2)))
  let S' : Finset (Fin (m + 1)) := S.preimage c.succAbove (c.succAbove_right_injective.injOn)
  have hS'ne : S'.Nonempty := by
    obtain ⟨i, hi⟩ := hS
    have hic : i ≠ c := fun h => hc (h ▸ hi)
    obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hic
    exact ⟨i', by simpa [S'] using hi⟩
  have hS'nu : S' ≠ Finset.univ := by
    have hbc : b ≠ c := fun h => hb (Finset.mem_insert.mpr (Or.inl h))
    obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq hbc
    intro h
    have : b' ∈ S' := h ▸ Finset.mem_univ b'
    simp only [S', Finset.mem_preimage, hb'] at this
    exact hb (Finset.mem_insert_of_mem this)
  have hA1_iso : A₁.preimage ((stdSimplex.faceSingletonComplIso.{0} c).hom ≫ A₃.ι) = faceUnion m S' := by
    ext d x
    simp only [Subcomplex.preimage_obj, Set.mem_preimage, A₁, Subfunctor.min_obj,
      Set.mem_inter_iff, faceUnion, Subfunctor.iSup_obj, Set.mem_iUnion,
      mem_face_obj_iff, Finset.mem_compl, Finset.mem_singleton]
    have hmemA3 := ((stdSimplex.faceSingletonComplIso.{0} c).hom.app d x).2
    simp only [mem_face_obj_iff, Finset.mem_compl, Finset.mem_singleton] at hmemA3
    refine ⟨fun ⟨⟨i, hi, hxi⟩, _⟩ => ?_, fun ⟨i', hi', hxi'⟩ => ⟨⟨c.succAbove i', ?_, ?_⟩, hmemA3⟩⟩
    · have hic : i ≠ c := fun h => hc (h ▸ hi)
      obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hic
      refine ⟨i', by simpa [S'] using hi, fun k h => ?_⟩
      exact hxi k (congr_arg c.succAbove h)
    · simpa [S'] using hi'
    · intro k h
      exact hxi' k (Fin.succAbove_right_injective h)
  have hiso : CategoryTheory.Arrow.mk (faceUnion m S').ι ≅ CategoryTheory.Arrow.mk (Subcomplex.homOfLE (inf_le_right : A₁ ≤ A₃)) := by
    refine CategoryTheory.Arrow.isoMk
      ((Subcomplex.eqToIso hA1_iso).symm ≪≫
        subPreimageIso (inf_le_right : A₁ ≤ A₃) (stdSimplex.faceSingletonComplIso.{0} c))
      (stdSimplex.faceSingletonComplIso.{0} c) ?_
    rw [← cancel_mono A₃.ι]
    ext d ⟨x, hx⟩ a
    rfl
  exact (anodyneExtensions.arrow_mk_iso_iff hiso).1 (faceUnion_anodyne_aux m S' hS'ne hS'nu)

lemma faceSingleton_anodyne : ∀ (m : ℕ) (v : Fin (m + 1)),
    anodyneExtensions.{0} (stdSimplex.face ({v} : Finset (Fin (m + 1))) : (Δ[m] : SSet.{0}).Subcomplex).ι := by
  intro m
  induction m with
  | zero =>
      intro v
      have htop : (stdSimplex.face ({v} : Finset (Fin 1)) : (Δ[0] : SSet.{0}).Subcomplex) = ⊤ := by
        ext d x
        simp only [mem_face_obj_iff, Finset.mem_singleton,
          Subfunctor.top_obj, Set.top_eq_univ, Set.mem_univ, iff_true]
        intro a; exact (Fin.eq_zero _).trans (Fin.eq_zero v).symm
      have iso : CategoryTheory.Arrow.mk (stdSimplex.face ({v} : Finset (Fin 1)) : (Δ[0] : SSet.{0}).Subcomplex).ι ≅
          CategoryTheory.Arrow.mk (𝟙 (Δ[0] : SSet.{0})) :=
        CategoryTheory.Arrow.isoMk (Subcomplex.eqToIso htop ≪≫ Subcomplex.topIso _) (Iso.refl _) (by
          ext; rfl)
      exact (anodyneExtensions.arrow_mk_iso_iff iso).2 (anodyneExtensions.of_isIso _)
  | succ m ihm =>
      intro v
      obtain ⟨c, hcv⟩ : ∃ c : Fin (m + 2), c ≠ v := exists_ne v
      obtain ⟨v', hv'⟩ := Fin.exists_succAbove_eq hcv.symm
      have hle : stdSimplex.face ({v} : Finset (Fin (m + 2))) ≤
          stdSimplex.face ({c}ᶜ : Finset (Fin (m + 2))) := by
        intro d x hx
        rw [mem_face_obj_iff] at hx ⊢
        intro k
        simp only [Finset.mem_compl, Finset.mem_singleton]
        intro hc
        exact hcv (hc.symm.trans (Finset.mem_singleton.mp (hx k)))
      have hsub : (stdSimplex.face ({v} : Finset (Fin (m + 2))) : (Δ[m + 1] : SSet.{0}).Subcomplex).ι =
          Subcomplex.homOfLE hle ≫ (stdSimplex.face ({c}ᶜ : Finset (Fin (m + 2)))).ι := rfl
      rw [hsub]
      refine MorphismProperty.comp_mem _ _ _ ?_ ?_
      · have hpre : (stdSimplex.face ({v} : Finset (Fin (m + 2)))).preimage
            ((stdSimplex.faceSingletonComplIso.{0} c).hom ≫ (stdSimplex.face ({c}ᶜ : Finset (Fin (m + 2)))).ι) =
            stdSimplex.face ({v'} : Finset (Fin (m + 1))) := by
          ext d x
          simp only [Subcomplex.preimage_obj, Set.mem_preimage, mem_face_obj_iff,
            Finset.mem_singleton]
          constructor
          · intro h k
            apply Fin.succAbove_right_injective
            rw [hv']
            exact h k
          · intro h k
            rw [← hv']
            exact congr_arg c.succAbove (h k)
        have iso : CategoryTheory.Arrow.mk (stdSimplex.face ({v'} : Finset (Fin (m + 1))) : (Δ[m] : SSet.{0}).Subcomplex).ι ≅
            CategoryTheory.Arrow.mk (Subcomplex.homOfLE hle) := by
          refine CategoryTheory.Arrow.isoMk
            ((Subcomplex.eqToIso hpre).symm ≪≫ subPreimageIso hle (stdSimplex.faceSingletonComplIso.{0} c))
            (stdSimplex.faceSingletonComplIso.{0} c) ?_
          rw [← cancel_mono (stdSimplex.face ({c}ᶜ : Finset (Fin (m + 2)))).ι]
          ext d ⟨x, hx⟩ a
          rfl
        exact (anodyneExtensions.arrow_mk_iso_iff iso).1 (ihm v')
      · have heq : stdSimplex.face ({c}ᶜ : Finset (Fin (m + 2))) = faceUnion (m + 1) {c} := by
          ext d x
          simp [faceUnion, stdSimplex.face_obj]
        rw [heq]
        exact faceUnion_anodyne_aux (m + 1) {c} ⟨c, Finset.mem_singleton_self c⟩ (by
          intro h
          have hcard := congr_arg Finset.card h
          simp at hcard)

noncomputable def preimageIsoOfIso {X Y : SSet.{0}} (e : X ≅ Y) (A : Y.Subcomplex) :
    (A.preimage e.hom : SSet.{0}) ≅ (A : SSet.{0}) where
  hom := A.fromPreimage e.hom
  inv := (A.preimage e.hom).lift (A.ι ≫ e.inv) (by
    intro d _ ⟨x, hx⟩
    rw [← hx]
    change e.hom.app d (e.inv.app d (A.ι.app d x)) ∈ A.obj d
    have hpt := ConcreteCategory.congr_hom (congr_app e.inv_hom_id d) (A.ι.app d x)
    have hpt := ConcreteCategory.congr_hom (congr_app e.inv_hom_id d) (A.ι.app d x)
    change (e.inv ≫ e.hom).app d (A.ι.app d x) ∈ A.obj d
    rw [hpt]
    exact x.2)
  hom_inv_id := by
    ext m ⟨x, hx⟩
    apply Subtype.ext
    change e.inv.app m (e.hom.app m x) = x
    exact ConcreteCategory.congr_hom (congr_app e.hom_inv_id m) x
  inv_hom_id := by
    ext m ⟨y, hy⟩
    apply Subtype.ext
    change e.hom.app m (e.inv.app m y) = y
    exact ConcreteCategory.congr_hom (congr_app e.inv_hom_id m) y

lemma preimage_isPullback {X Y : SSet.{0}} (A : X.Subcomplex) (p : Y ⟶ X) :
    IsPullback (A.preimage p).ι (A.fromPreimage p) p A.ι :=
  IsPullback.of_isLimit (PullbackCone.IsLimit.mk (A.fromPreimage_ι p).symm
    (fun s => (A.preimage p).lift s.fst (by
      intro m _ ⟨z, hz⟩
      rw [← hz]
      change p.app m (s.fst.app m z) ∈ A.obj m
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, s.condition]
      exact (s.snd.app m z).2))
    (fun _ => rfl)
    (fun s => by
      rw [← cancel_mono A.ι, Category.assoc, A.fromPreimage_ι]
      exact s.condition)
    (fun _ _ hm _ => by rw [← cancel_mono (A.preimage p).ι, hm]; rfl))

lemma yonedaEquiv_symm_comp' {X Y : SSet.{0}} {n : ℕ} (x : X _⦋n⦌) (t : X ⟶ Y) :
    SSet.yonedaEquiv.symm (t.app _ x) = SSet.yonedaEquiv.symm x ≫ t := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

lemma minimal_endomorphism_iso {M B : SSet.{0}} (q : M ⟶ B) [Fibration q] (hq : Minimal q)
    (φ : M ⟶ M) (hφq : φ ≫ q = q) (H : M ⊗ Δ[1] ⟶ M) (hH0 : ι₀ ≫ H = 𝟙 M)
    (hH1 : ι₁ ≫ H = φ) (hHp : H ≫ q = fst M Δ[1] ≫ q) : IsIso φ := by
  have hbij : ∀ k : ℕ, Function.Bijective (φ.app (op ⦋k⦌)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have hinj : Function.Injective (φ.app (op ⦋k⦌)) := by
        intro x₁ x₂ hfx
        let σ₁ : Δ[k] ⟶ M := SSet.yonedaEquiv.symm x₁
        let σ₂ : Δ[k] ⟶ M := SSet.yonedaEquiv.symm x₂
        have hbd : (boundary.{0} k).ι ≫ σ₁ = (boundary.{0} k).ι ≫ σ₂ := by
          obtain _ | k' := k
          · exact boundary.hom_ext₀
          · apply boundary.hom_ext
            intro i
            have hi : φ.app (op ⦋k'⦌) (M.δ i x₁) = φ.app (op ⦋k'⦌) (M.δ i x₂) := by
              have hn₁ : φ.app (op ⦋k'⦌) (M.δ i x₁) = M.δ i (φ.app (op ⦋k' + 1⦌) x₁) :=
                ConcreteCategory.congr_hom (φ.naturality (SimplexCategory.δ i).op) x₁
              have hn₂ : φ.app (op ⦋k'⦌) (M.δ i x₂) = M.δ i (φ.app (op ⦋k' + 1⦌) x₂) :=
                ConcreteCategory.congr_hom (φ.naturality (SimplexCategory.δ i).op) x₂
              rw [hn₁, hn₂, hfx]
            have hdeq : M.δ i x₁ = M.δ i x₂ := (ih k' (Nat.lt_succ_self k')).1 hi
            rw [← Category.assoc, boundary.ι_ι, ← Category.assoc, boundary.ι_ι]
            simp only [σ₁, σ₂, stdSimplex.δ_comp_yonedaEquiv_symm, hdeq]
        have hqeq : σ₁ ≫ q = σ₂ ≫ q := by
          calc σ₁ ≫ q
              = σ₁ ≫ φ ≫ q := by rw [hφq]
            _ = (SSet.yonedaEquiv.symm (φ.app (op ⦋k⦌) x₁)) ≫ q := by
                rw [yonedaEquiv_symm_comp', Category.assoc]
            _ = (SSet.yonedaEquiv.symm (φ.app (op ⦋k⦌) x₂)) ≫ q := by rw [hfx]
            _ = σ₂ ≫ φ ≫ q := by rw [yonedaEquiv_symm_comp', Category.assoc]
            _ = σ₂ ≫ q := by rw [hφq]
        have hφeq : σ₁ ≫ φ = σ₂ ≫ φ := by
          calc σ₁ ≫ φ = SSet.yonedaEquiv.symm (φ.app (op ⦋k⦌) x₁) := (yonedaEquiv_symm_comp' x₁ φ).symm
            _ = SSet.yonedaEquiv.symm (φ.app (op ⦋k⦌) x₂) := by rw [hfx]
            _ = σ₂ ≫ φ := yonedaEquiv_symm_comp' x₂ φ
        let H₁ : Δ[k] ⊗ Δ[1] ⟶ M := (σ₁ ▷ Δ[1]) ≫ H
        let H₂ : Δ[k] ⊗ Δ[1] ⟶ M := (σ₂ ▷ Δ[1]) ≫ H
        let po22 := horn₂₂.isPushout.{0}.map (MonoidalCategory.tensorLeft (Δ[k] : SSet.{0}))
        let e0 : Δ[k] ⊗ Δ[0] ⟶ Δ[k] ⊗ Δ[1] :=
          (MonoidalCategory.tensorLeft (Δ[k] : SSet.{0})).map (stdSimplex.δ (0 : Fin 2))
        have he0 : e0 = (prodStdZeroIso (Δ[k] : SSet.{0})).hom ≫ ι₁ := by
          rw [← whiskerLeft_δ_zero_eq_ι₁, Iso.hom_inv_id_assoc]; rfl
        have hw22 : e0 ≫ H₁ = e0 ≫ H₂ := by
          rw [he0, Category.assoc, Category.assoc]
          simp only [H₁, H₂, ι₁_comp_assoc, hH1, hφeq]
        let u22 : Δ[k] ⊗ (Λ[2, 2] : SSet.{0}) ⟶ M := po22.desc H₁ H₂ hw22
        let σ0 : Δ[2] ⟶ (Δ[1] : SSet.{0}) := SSet.stdSimplex.σ (0 : Fin 2)
        have hσ0_1 : SSet.stdSimplex.δ (1 : Fin 3) ≫ σ0 = 𝟙 Δ[1] :=
          SSet.stdSimplex.δ_comp_σ_succ (i := (0 : Fin 2))
        have hσ0_0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ σ0 = 𝟙 Δ[1] :=
          SSet.stdSimplex.δ_comp_σ_self (i := (0 : Fin 2))
        have hσ0_2 : SSet.stdSimplex.δ (2 : Fin 3) ≫ σ0 =
            (SSet.stdSimplex : CosimplicialObject SSet.{0}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ (0 : Fin 1)) ≫
              SSet.stdSimplex.δ (1 : Fin 2) := by
          have hsim : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
              SimplexCategory.const ⦋1⦌ ⦋0⦌ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) := by
            ext a; fin_cases a <;> rfl
          exact congr_arg (fun f => (SSet.stdSimplex : CosimplicialObject SSet.{0}).map f) hsim
        let u_bd : (∂Δ[k] : SSet.{0}) ⊗ Δ[2] ⟶ M :=
          ((∂Δ[k] : SSet.{0}) ◁ σ0) ≫ (((∂Δ[k].ι ≫ σ₁) ▷ Δ[1]) ≫ H)
        have hcompat : (∂Δ[k].ι ▷ (Λ[2, 2] : SSet.{0})) ≫ u22 =
            ((∂Δ[k] : SSet.{0}) ◁ Λ[2, 2].ι) ≫ u_bd := by
          apply (horn₂₂.isPushout.{0}.map (MonoidalCategory.tensorLeft (∂Δ[k] : SSet.{0}))).hom_ext
          · calc (_ ◁ horn₂₂.ι₀₂) ≫ (∂Δ[k].ι ▷ _) ≫ u22
                = (∂Δ[k].ι ▷ _) ≫ (_ ◁ horn₂₂.ι₀₂) ≫ u22 := by rw [← whisker_exchange_assoc]
              _ = (∂Δ[k].ι ▷ _) ≫ H₁ := by congr 1; exact po22.inl_desc H₁ H₂ hw22
              _ = ((∂Δ[k].ι ≫ σ₁) ▷ Δ[1]) ≫ H := by simp [H₁, comp_whiskerRight]
              _ = (_ ◁ ((horn₂₂.ι₀₂ ≫ Λ[2, 2].ι) ≫ σ0)) ≫ ((∂Δ[k].ι ≫ σ₁) ▷ Δ[1]) ≫ H := by
                  have h1 : (horn₂₂.ι₀₂ ≫ Λ[2, 2].ι) ≫ σ0 = 𝟙 Δ[1] := by
                    change stdSimplex.δ (1 : Fin 3) ≫ σ0 = 𝟙 Δ[1]; exact hσ0_1
                  rw [h1, whiskerLeft_id, Category.id_comp]
              _ = (_ ◁ horn₂₂.ι₀₂) ≫ (_ ◁ Λ[2, 2].ι) ≫ u_bd := by
                  dsimp [u_bd]
                  rw [whiskerLeft_comp_assoc, whiskerLeft_comp_assoc]
          · calc (_ ◁ horn₂₂.ι₁₂) ≫ (∂Δ[k].ι ▷ _) ≫ u22
                = (∂Δ[k].ι ▷ _) ≫ (_ ◁ horn₂₂.ι₁₂) ≫ u22 := by rw [← whisker_exchange_assoc]
              _ = (∂Δ[k].ι ▷ _) ≫ H₂ := by congr 1; exact po22.inr_desc H₁ H₂ hw22
              _ = ((∂Δ[k].ι ≫ σ₂) ▷ Δ[1]) ≫ H := by simp [H₂, comp_whiskerRight]
              _ = ((∂Δ[k].ι ≫ σ₁) ▷ Δ[1]) ≫ H := by rw [hbd]
              _ = (_ ◁ ((horn₂₂.ι₁₂ ≫ Λ[2, 2].ι) ≫ σ0)) ≫ ((∂Δ[k].ι ≫ σ₁) ▷ Δ[1]) ≫ H := by
                  have h1 : (horn₂₂.ι₁₂ ≫ Λ[2, 2].ι) ≫ σ0 = 𝟙 Δ[1] := by
                    change stdSimplex.δ (0 : Fin 3) ≫ σ0 = 𝟙 Δ[1]; exact hσ0_0
                  rw [h1, whiskerLeft_id, Category.id_comp]
              _ = (_ ◁ horn₂₂.ι₁₂) ≫ (_ ◁ Λ[2, 2].ι) ≫ u_bd := by
                  dsimp [u_bd]
                  rw [whiskerLeft_comp_assoc, whiskerLeft_comp_assoc]
        let u_union : ((∂Δ[k]).unionProd (horn.{0} 2 2) : SSet.{0}) ⟶ M :=
          (Subcomplex.unionProd.isPushout ∂Δ[k] (horn 2 2)).desc u22 u_bd hcompat
        obtain ⟨Φ, hΦ, hΦq⟩ := lift_of_anodyne ((∂Δ[k]).unionProd (horn.{0} 2 2)).ι
          (anodyneExtensions_unionProd_ι ∂Δ[k] (horn 2 2) (anodyneExtensions.horn_ι (n := 2) 2))
          q u_union (fst _ _ ≫ (σ₁ ≫ q)) (by
            apply (Subcomplex.unionProd.isPushout ∂Δ[k] (horn 2 2)).hom_ext
            · rw [(Subcomplex.unionProd.isPushout _ _).inl_desc_assoc]
              apply po22.hom_ext
              · change (MonoidalCategory.tensorLeft (Δ[k] : SSet.{0})).map horn₂₂.ι₀₂ ≫
                  po22.desc H₁ H₂ hw22 ≫ q = _
                rw [po22.inl_desc_assoc]; simp [H₁, hHp]
              · change (MonoidalCategory.tensorLeft (Δ[k] : SSet.{0})).map horn₂₂.ι₁₂ ≫
                  po22.desc H₁ H₂ hw22 ≫ q = _
                rw [po22.inr_desc_assoc]; simp [H₂, hHp, hqeq]
            · rw [(Subcomplex.unionProd.isPushout _ _).inr_desc_assoc]
              simp [u_bd, hHp, Category.assoc])
        have hrel : FiberRel q k x₁ x₂ := by
          refine ⟨hqeq, hbd, (Δ[k] ◁ stdSimplex.δ (2 : Fin 3)) ≫ Φ, ?_, ?_, ?_, ?_⟩
          · have hd : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
                stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :=
              stdSimplex.δ_comp_δ (i := (1 : Fin 2)) (j := (1 : Fin 2)) (by decide)
            calc ι₀ ≫ (Δ[k] ◁ stdSimplex.δ 2) ≫ Φ
                = (prodStdZeroIso _).inv ≫ (_ ◁ (stdSimplex.δ 1 ≫ stdSimplex.δ 2)) ≫ Φ := by
                  rw [← whiskerLeft_δ_one_eq_ι₀, whiskerLeft_comp_assoc, Category.assoc]
              _ = (prodStdZeroIso _).inv ≫ (_ ◁ (stdSimplex.δ 1 ≫ stdSimplex.δ 1)) ≫ Φ := by rw [hd]
              _ = ι₀ ≫ (_ ◁ horn₂₂.ι₀₂) ≫ (_ ◁ Λ[2, 2].ι) ≫ Φ := by
                  have h02 : horn₂₂.ι₀₂ ≫ Λ[2, 2].ι = stdSimplex.δ (1 : Fin 3) := horn.ι_ι _ _ _
                  rw [← whiskerLeft_δ_one_eq_ι₀, ← h02]; simp only [whiskerLeft_comp, Category.assoc]
              _ = ι₀ ≫ H₁ := by
                  have h1' : (_ ◁ Λ[2, 2].ι) ≫ Φ = u22 := by
                    calc (_ ◁ Λ[2, 2].ι) ≫ Φ
                        = Subcomplex.unionProd.ι₁ ∂Δ[k] (horn 2 2) ≫
                            ((∂Δ[k]).unionProd (horn 2 2)).ι ≫ Φ := by simp
                      _ = Subcomplex.unionProd.ι₁ ∂Δ[k] (horn 2 2) ≫ u_union := by rw [hΦ]
                      _ = u22 := (Subcomplex.unionProd.isPushout _ _).inl_desc _ _ _
                  rw [h1']
                  have hin := po22.inl_desc H₁ H₂ hw22
                  change (Δ[k] ◁ horn₂₂.ι₀₂) ≫ u22 = H₁ at hin
                  rw [hin]
              _ = σ₁ := by simp [H₁, hH0]
          · have hd : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
                stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :=
              stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
            calc ι₁ ≫ (Δ[k] ◁ stdSimplex.δ 2) ≫ Φ
                = (prodStdZeroIso _).inv ≫ (_ ◁ (stdSimplex.δ 0 ≫ stdSimplex.δ 2)) ≫ Φ := by
                  rw [← whiskerLeft_δ_zero_eq_ι₁, whiskerLeft_comp_assoc, Category.assoc]
              _ = (prodStdZeroIso _).inv ≫ (_ ◁ (stdSimplex.δ 1 ≫ stdSimplex.δ 0)) ≫ Φ := by rw [hd]
              _ = ι₀ ≫ (_ ◁ horn₂₂.ι₁₂) ≫ (_ ◁ Λ[2, 2].ι) ≫ Φ := by
                  have h12 : horn₂₂.ι₁₂ ≫ Λ[2, 2].ι = stdSimplex.δ (0 : Fin 3) := horn.ι_ι _ _ _
                  rw [← whiskerLeft_δ_one_eq_ι₀, ← h12]; simp only [whiskerLeft_comp, Category.assoc]
              _ = ι₀ ≫ H₂ := by
                  have h1' : (_ ◁ Λ[2, 2].ι) ≫ Φ = u22 := by
                    calc (_ ◁ Λ[2, 2].ι) ≫ Φ
                        = Subcomplex.unionProd.ι₁ ∂Δ[k] (horn 2 2) ≫
                            ((∂Δ[k]).unionProd (horn 2 2)).ι ≫ Φ := by simp
                      _ = Subcomplex.unionProd.ι₁ ∂Δ[k] (horn 2 2) ≫ u_union := by rw [hΦ]
                      _ = u22 := (Subcomplex.unionProd.isPushout _ _).inl_desc _ _ _
                  rw [h1']
                  have hin := po22.inr_desc H₁ H₂ hw22
                  change (Δ[k] ◁ horn₂₂.ι₁₂) ≫ u22 = H₂ at hin
                  rw [hin]
              _ = σ₂ := by simp [H₂, hH0]
          · have h2 : (∂Δ[k].ι ▷ Δ[2]) ≫ Φ = u_bd := by
              calc (∂Δ[k].ι ▷ Δ[2]) ≫ Φ
                  = Subcomplex.unionProd.ι₂ ∂Δ[k] (horn 2 2) ≫
                      ((∂Δ[k]).unionProd (horn 2 2)).ι ≫ Φ := by simp
                _ = Subcomplex.unionProd.ι₂ ∂Δ[k] (horn 2 2) ≫ u_union := by rw [hΦ]
                _ = u_bd := (Subcomplex.unionProd.isPushout _ _).inr_desc _ _ _
            calc (∂Δ[k].ι ▷ Δ[1]) ≫ (Δ[k] ◁ stdSimplex.δ 2) ≫ Φ
                = ((∂Δ[k] : SSet.{0}) ◁ stdSimplex.δ 2) ≫ (∂Δ[k].ι ▷ Δ[2]) ≫ Φ := by
                  simp [whisker_exchange_assoc]
              _ = ((∂Δ[k] : SSet.{0}) ◁ (stdSimplex.δ 2 ≫ σ0)) ≫ ((∂Δ[k].ι ≫ σ₁) ▷ Δ[1]) ≫ H := by
                  rw [h2]; dsimp [u_bd]; rw [← whiskerLeft_comp_assoc]
              _ = ((∂Δ[k] : SSet.{0}) ◁ (SSet.stdSimplex : CosimplicialObject SSet.{0}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) ≫
                    ((∂Δ[k] : SSet.{0}) ◁ stdSimplex.δ (1 : Fin 2)) ≫ ((∂Δ[k].ι ≫ σ₁) ▷ Δ[1]) ≫ H := by
                  rw [hσ0_2, whiskerLeft_comp_assoc]
              _ = fst _ _ ≫ ι₀ ≫ ((∂Δ[k].ι ≫ σ₁) ▷ Δ[1]) ≫ H := by
                  have hfst : ((∂Δ[k] : SSet.{0}) ◁ (SSet.stdSimplex : CosimplicialObject SSet.{0}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) ≫
                      ((∂Δ[k] : SSet.{0}) ◁ stdSimplex.δ (1 : Fin 2)) = fst _ _ ≫ ι₀ := by
                    apply CartesianMonoidalCategory.hom_ext
                    · simp [ι₀_fst]
                    · ext m x; simp [ι₀_snd, stdSimplex.δ_one_eq_const]
                  rw [reassoc_of% hfst]
              _ = fst _ _ ≫ ∂Δ[k].ι ≫ σ₁ := by simp [ι₀_comp_assoc, hH0]
          · rw [Category.assoc, hΦq, ← Category.assoc, whiskerLeft_fst]
        exact hq k x₁ x₂ hrel
      refine ⟨hinj, ?_⟩
      intro z
      let ζ : Δ[k] ⟶ M := SSet.yonedaEquiv.symm z
      -- Construct `ψ : (∂Δ[k] : SSet.{0}) ⟶ M` with `ψ ≫ φ = ∂Δ[k].ι ≫ ζ`
      have hψ : ∃ ψ : (∂Δ[k] : SSet.{0}) ⟶ M, ψ ≫ φ = ∂Δ[k].ι ≫ ζ := by
        obtain _ | k' := k
        · refine ⟨(Subcomplex.eqToIso (boundary_zero.{0})).hom ≫ Subcomplex.isInitialBot.to M, ?_⟩
          exact boundary.hom_ext₀
        · let E : SSet.{0} := (∂Δ[k' + 1] : SSet.{0})
          have hdim : HasDimensionLT E (k' + 1) :=
            stdSimplex.subcomplex_hasDimensionLT_of_neq_top _ (ne_of_lt (boundary_lt_top (k' + 1)))
          let decomp (m : ℕ) (s : E _⦋m⦌) :
              Σ' (d : ℕ) (_ : d < k' + 1) (p : ⦋m⦌ ⟶ ⦋d⦌) (_ : Epi p),
                { y : E.nonDegenerate d // s = E.map p.op y.1 } :=
            let h := E.exists_nonDegenerate s
            let d := Classical.choose h
            let h1 := Classical.choose_spec h
            let p := Classical.choose h1
            let h2 := Classical.choose_spec h1
            let hp : Epi p := Classical.choose h2
            let h3 := Classical.choose_spec h2
            let y := Classical.choose h3
            let hy := Classical.choose_spec h3
            have hd : d < k' + 1 := by
              by_contra hge
              have hle : k' + 1 ≤ d := Nat.le_of_not_lt hge
              have hempty : E.nonDegenerate d = ∅ :=
                nonDegenerate_eq_empty_of_hasDimensionLT (X := E) (d := k' + 1) (n := d) hle
              have hmem : y.1 ∈ E.nonDegenerate d := y.2
              exact (Set.eq_empty_iff_forall_notMem.mp hempty) y.1 hmem
            ⟨d, hd, p, hp, y, hy⟩
          let preim (d : ℕ) (hd : d < k' + 1) (y : E _⦋d⦌) :
              { w : M _⦋d⦌ // φ.app (op ⦋d⦌) w = (∂Δ[k' + 1].ι ≫ ζ).app (op ⦋d⦌) y } :=
            ⟨Classical.choose ((ih d hd).2 ((∂Δ[k' + 1].ι ≫ ζ).app (op ⦋d⦌) y)),
             Classical.choose_spec ((ih d hd).2 ((∂Δ[k' + 1].ι ≫ ζ).app (op ⦋d⦌) y))⟩
          let ψApp (m : SimplexCategoryᵒᵖ) (s : E.obj m) : M.obj m :=
            let D := decomp m.unop.len s
            M.map D.2.2.1.op (preim D.1 D.2.1 D.2.2.2.2.1.1).1
          have hψ_comp : ∀ (m : SimplexCategoryᵒᵖ) (s : E.obj m),
              φ.app m (ψApp m s) = (∂Δ[k' + 1].ι ≫ ζ).app m s := by
            intro ⟨⟨m⟩⟩ s
            dsimp [ψApp]
            let D := decomp m s
            have heq : s = E.map D.2.2.1.op D.2.2.2.2.1.1 := D.2.2.2.2.2
            have hn1 : φ.app (op ⦋m⦌) (M.map D.2.2.1.op (preim D.1 D.2.1 D.2.2.2.2.1.1).1) =
                M.map D.2.2.1.op (φ.app (op ⦋D.1⦌) (preim D.1 D.2.1 D.2.2.2.2.1.1).1) := by
              rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, φ.naturality]
            have hn2 : M.map D.2.2.1.op ((∂Δ[k' + 1].ι ≫ ζ).app (op ⦋D.1⦌) D.2.2.2.2.1.1) =
                (∂Δ[k' + 1].ι ≫ ζ).app (op ⦋m⦌) (E.map D.2.2.1.op D.2.2.2.2.1.1) := by
              rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
                (∂Δ[k' + 1].ι ≫ ζ).naturality]
            calc φ.app (op ⦋m⦌) (M.map D.2.2.1.op (preim D.1 D.2.1 D.2.2.2.2.1.1).1)
                = M.map D.2.2.1.op (φ.app (op ⦋D.1⦌) (preim D.1 D.2.1 D.2.2.2.2.1.1).1) := hn1
              _ = M.map D.2.2.1.op ((∂Δ[k' + 1].ι ≫ ζ).app (op ⦋D.1⦌) D.2.2.2.2.1.1) := by
                  rw [(preim D.1 D.2.1 D.2.2.2.2.1.1).2]
              _ = (∂Δ[k' + 1].ι ≫ ζ).app (op ⦋m⦌) (E.map D.2.2.1.op D.2.2.2.2.1.1) := hn2
              _ = (∂Δ[k' + 1].ι ≫ ζ).app (op ⦋m⦌) s := by rw [← heq]
          have hψ_nat : ∀ {m m' : SimplexCategoryᵒᵖ} (f : m ⟶ m') (s : E.obj m),
              M.map f (ψApp m s) = ψApp m' (E.map f s) := by
            intro ⟨⟨m⟩⟩ ⟨⟨m'⟩⟩ f s
            let D := decomp m s
            let g : ⦋m'⦌ ⟶ ⦋D.1⦌ := f.unop ≫ D.2.2.1
            let q' := factorThruImage g
            let ι' := image.ι g
            have hd' : (image g).len ≤ D.1 := SimplexCategory.len_le_of_mono ι'
            have hd'lt : (image g).len < k' + 1 := Nat.lt_of_le_of_lt hd' D.2.1
            let y'_sub : E _⦋(image g).len⦌ := E.map ι'.op D.2.2.2.2.1.1
            let D' := decomp (image g).len y'_sub
            have hφ_d' : φ.app (op ⦋(image g).len⦌) (M.map ι'.op (preim D.1 D.2.1 D.2.2.2.2.1.1).1) =
                φ.app (op ⦋(image g).len⦌) (ψApp (op ⦋(image g).len⦌) y'_sub) := by
              rw [hψ_comp]
              have hn1 : φ.app (op ⦋(image g).len⦌) (M.map ι'.op (preim D.1 D.2.1 D.2.2.2.2.1.1).1) =
                  M.map ι'.op (φ.app (op ⦋D.1⦌) (preim D.1 D.2.1 D.2.2.2.2.1.1).1) := by
                rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, φ.naturality]
              have hn2 : M.map ι'.op ((∂Δ[k' + 1].ι ≫ ζ).app (op ⦋D.1⦌) D.2.2.2.2.1.1) =
                  (∂Δ[k' + 1].ι ≫ ζ).app (op ⦋(image g).len⦌) (E.map ι'.op D.2.2.2.2.1.1) := by
                rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
                  (∂Δ[k' + 1].ι ≫ ζ).naturality]
              exact hn1.trans ((congrArg (M.map ι'.op) (preim D.1 D.2.1 D.2.2.2.2.1.1).2).trans hn2)
            have heq_d' : M.map ι'.op (preim D.1 D.2.1 D.2.2.2.2.1.1).1 =
                ψApp (op ⦋(image g).len⦌) y'_sub := (ih (image g).len hd'lt).1 hφ_d'
            have hfac_op : g.op = ι'.op ≫ q'.op := by
              calc g.op = (q' ≫ ι').op := congrArg Quiver.Hom.op (image.fac g).symm
                _ = ι'.op ≫ q'.op := rfl
            have hs' : E.map f s = E.map (q' ≫ D'.2.2.1).op D'.2.2.2.2.1.1 := by
              calc E.map f s
                  = E.map f (E.map D.2.2.1.op D.2.2.2.2.1.1) := congrArg (E.map f) D.2.2.2.2.2
                _ = E.map g.op D.2.2.2.2.1.1 := by
                    rw [← ConcreteCategory.comp_apply, ← E.map_comp]; rfl
                _ = E.map q'.op y'_sub := by
                    rw [hfac_op, E.map_comp]; rfl
                _ = E.map q'.op (E.map D'.2.2.1.op D'.2.2.2.2.1.1) := congrArg (E.map q'.op) D'.2.2.2.2.2
                _ = E.map (q' ≫ D'.2.2.1).op D'.2.2.2.2.1.1 := by
                    rw [← ConcreteCategory.comp_apply, ← E.map_comp, ← op_comp]
            haveI : Epi D.2.2.1 := D.2.2.2.1
            haveI : Epi D'.2.2.1 := D'.2.2.2.1
            haveI : Epi q' := inferInstanceAs (Epi (factorThruImage g))
            let D2 := decomp m' (E.map f s)
            haveI : Epi D2.2.2.1 := D2.2.2.2.1
            have huniq : ∀ {d₁ d₂ : ℕ} (hd₁ : d₁ < k' + 1) (hd₂ : d₂ < k' + 1)
                (p₁ : ⦋m'⦌ ⟶ ⦋d₁⦌) [Epi p₁] (y₁ : E.nonDegenerate d₁)
                (p₂ : ⦋m'⦌ ⟶ ⦋d₂⦌) [Epi p₂] (y₂ : E.nonDegenerate d₂),
                E.map p₁.op y₁.1 = E.map p₂.op y₂.1 →
                M.map p₁.op (preim d₁ hd₁ y₁.1).1 = M.map p₂.op (preim d₂ hd₂ y₂.1).1 := by
              intro d₁ d₂ hd₁ hd₂ p₁ _ y₁ p₂ _ y₂ hpeq
              let s0 := E.map p₁.op y₁.1
              have hdim := E.unique_nonDegenerate_dim s0 p₁ y₁ rfl p₂ y₂ hpeq
              subst hdim
              have hsim := E.unique_nonDegenerate_simplex s0 p₁ y₁ rfl p₂ y₂ hpeq
              have hmap := E.unique_nonDegenerate_map s0 p₁ y₁ rfl p₂ y₂ hpeq
              rw [hmap, hsim]
            calc M.map f (ψApp (op ⦋m⦌) s)
                = M.map g.op (preim D.1 D.2.1 D.2.2.2.2.1.1).1 := by
                  dsimp [ψApp]; rw [← ConcreteCategory.comp_apply, ← M.map_comp]; rfl
              _ = M.map q'.op (M.map ι'.op (preim D.1 D.2.1 D.2.2.2.2.1.1).1) := by
                  rw [hfac_op, M.map_comp]; rfl
              _ = M.map q'.op (ψApp (op ⦋(image g).len⦌) y'_sub) := by rw [heq_d']
              _ = M.map q'.op (M.map D'.2.2.1.op (preim D'.1 D'.2.1 D'.2.2.2.2.1.1).1) := rfl
              _ = M.map (q' ≫ D'.2.2.1).op (preim D'.1 D'.2.1 D'.2.2.2.2.1.1).1 := by
                  have hmap_w : ∀ (w : M _⦋D'.1⦌),
                      M.map q'.op (M.map D'.2.2.1.op w) = M.map (q' ≫ D'.2.2.1).op w := fun w => by
                    have hcomp : D'.2.2.1.op ≫ q'.op = (q' ≫ D'.2.2.1).op := rfl
                    calc M.map q'.op (M.map D'.2.2.1.op w)
                        = (M.map D'.2.2.1.op ≫ M.map q'.op) w := rfl
                      _ = M.map (D'.2.2.1.op ≫ q'.op) w := by rw [← M.map_comp]
                      _ = M.map (q' ≫ D'.2.2.1).op w := by rw [hcomp]
                  exact hmap_w (preim D'.1 D'.2.1 D'.2.2.2.2.1.1).1
              _ = M.map D2.2.2.1.op (preim D2.1 D2.2.1 D2.2.2.2.2.1.1).1 :=
                  huniq D'.2.1 D2.2.1 (q' ≫ D'.2.2.1) D'.2.2.2.2.1 D2.2.2.1 D2.2.2.2.2.1
                    (hs'.symm.trans D2.2.2.2.2.2)
              _ = ψApp (op ⦋m'⦌) (E.map f s) := rfl
          let ψ : (∂Δ[k' + 1] : SSet.{0}) ⟶ M :=
            { app := fun m => TypeCat.ofHom (ψApp m)
              naturality := fun {m m'} f => by
                ext s
                exact (hψ_nat f s).symm }
          refine ⟨ψ, ?_⟩
          ext m s
          exact hψ_comp m s
      obtain ⟨ψ, hψ⟩ := hψ
      let F1 : (Δ[1] : SSet.{0}).Subcomplex := stdSimplex.face {(1 : Fin 2)}
      have hF1_anod : anodyneExtensions.{0} F1.ι := by
        have iso : CategoryTheory.Arrow.mk (stdSimplex.δ (0 : Fin 2)) ≅ CategoryTheory.Arrow.mk F1.ι :=
          CategoryTheory.Arrow.isoMk (stdSimplex.faceSingletonIso (1 : Fin 2)) (Iso.refl _) (by
            simp [F1, stdSimplex.faceSingletonIso_one_hom_comp_ι_eq_δ])
        exact (anodyneExtensions.arrow_mk_iso_iff iso).1 anodyne_of_δ_zero
      let e1 : (F1 : SSet.{0}) ≅ Δ[0] := (stdSimplex.faceSingletonIso (1 : Fin 2)).symm
      have he1_ι : e1.inv ≫ F1.ι = stdSimplex.δ (0 : Fin 2) :=
        stdSimplex.faceSingletonIso_one_hom_comp_ι_eq_δ
      let g_side : (∂Δ[k] : SSet.{0}) ⊗ Δ[1] ⟶ M := (ψ ▷ Δ[1]) ≫ H
      let g_end : Δ[k] ⊗ (F1 : SSet.{0}) ⟶ M := (Δ[k] ◁ e1.hom) ≫ (prodStdZeroIso Δ[k]).hom ≫ ζ
      have hcompat : (∂Δ[k].ι ▷ (F1 : SSet.{0})) ≫ g_end =
          ((∂Δ[k] : SSet.{0}) ◁ F1.ι) ≫ g_side := by
        rw [← cancel_epi ((prodStdZeroIso (∂Δ[k] : SSet.{0})).inv ≫ ((∂Δ[k] : SSet.{0}) ◁ e1.inv))]
        calc (prodStdZeroIso _).inv ≫ (_ ◁ e1.inv) ≫ (∂Δ[k].ι ▷ _) ≫ g_end
            = ∂Δ[k].ι ≫ ζ := by
              simp [g_end, prodStdZeroIso, whisker_exchange_assoc, ← whiskerLeft_comp_assoc]
          _ = ψ ≫ φ := hψ.symm
          _ = ι₁ ≫ g_side := by simp [g_side, ι₁_comp_assoc, hH1]
          _ = (prodStdZeroIso _).inv ≫ (_ ◁ e1.inv) ≫ (_ ◁ F1.ι) ≫ g_side := by
              rw [← whiskerLeft_δ_zero_eq_ι₁]; simp only [Category.assoc]; rw [← he1_ι, whiskerLeft_comp_assoc]
      let g_union : (∂Δ[k].unionProd F1 : SSet.{0}) ⟶ M :=
        (Subcomplex.unionProd.isPushout ∂Δ[k] F1).desc g_end g_side hcompat
      obtain ⟨K, hK, hKq⟩ := lift_of_anodyne (∂Δ[k].unionProd F1).ι
        (anodyneExtensions_unionProd_ι ∂Δ[k] F1 hF1_anod) q g_union (fst _ _ ≫ ζ ≫ q) (by
          apply (Subcomplex.unionProd.isPushout ∂Δ[k] F1).hom_ext
          · rw [(Subcomplex.unionProd.isPushout _ _).inl_desc_assoc]
            simp [g_end, prodStdZeroIso, ← Category.assoc, whiskerLeft_fst]
          · rw [(Subcomplex.unionProd.isPushout _ _).inr_desc_assoc]
            calc ((ψ ▷ Δ[1]) ≫ H) ≫ q
                = (ψ ▷ Δ[1]) ≫ fst M Δ[1] ≫ q := by rw [Category.assoc, hHp]
              _ = fst _ _ ≫ ψ ≫ q := by simp
              _ = fst _ _ ≫ ψ ≫ φ ≫ q := by rw [hφq]
              _ = fst _ _ ≫ ∂Δ[k].ι ≫ ζ ≫ q := by rw [reassoc_of% hψ]
              _ = Subcomplex.unionProd.ι₂ ∂Δ[k] F1 ≫ (∂Δ[k].unionProd F1).ι ≫
                    fst _ _ ≫ ζ ≫ q := by simp)
      have hK_bd : (∂Δ[k].ι ▷ Δ[1]) ≫ K = g_side := by
        calc (∂Δ[k].ι ▷ Δ[1]) ≫ K
            = Subcomplex.unionProd.ι₂ ∂Δ[k] F1 ≫ (∂Δ[k].unionProd F1).ι ≫ K := by simp
          _ = Subcomplex.unionProd.ι₂ ∂Δ[k] F1 ≫ g_union := by rw [hK]
          _ = g_side := (Subcomplex.unionProd.isPushout _ _).inr_desc _ _ _
      have hK_1 : ι₁ ≫ K = ζ := by
        calc ι₁ ≫ K
            = (prodStdZeroIso _).inv ≫ (_ ◁ e1.inv) ≫ (_ ◁ F1.ι) ≫ K := by
              rw [← whiskerLeft_δ_zero_eq_ι₁]; simp only [Category.assoc]; rw [← he1_ι, whiskerLeft_comp_assoc]
          _ = (prodStdZeroIso _).inv ≫ (_ ◁ e1.inv) ≫ Subcomplex.unionProd.ι₁ ∂Δ[k] F1 ≫
                (∂Δ[k].unionProd F1).ι ≫ K := by simp
          _ = (prodStdZeroIso _).inv ≫ (_ ◁ e1.inv) ≫ g_end := by
              rw [hK]; congr 2; exact (Subcomplex.unionProd.isPushout _ _).inl_desc _ _ _
          _ = ζ := by simp [g_end, prodStdZeroIso, ← whiskerLeft_comp_assoc]
      let x : M _⦋k⦌ := SSet.yonedaEquiv (ι₀ ≫ K)
      let σ : Δ[k] ⟶ M := ι₀ ≫ K
      have hbd_σ : ∂Δ[k].ι ≫ σ = ψ := by
        calc ∂Δ[k].ι ≫ σ = ι₀ ≫ (∂Δ[k].ι ▷ Δ[1]) ≫ K := by simp [σ, ι₀_comp_assoc]
          _ = ι₀ ≫ (ψ ▷ Δ[1]) ≫ H := by rw [hK_bd]
          _ = ψ := by simp [ι₀_comp_assoc, hH0]
      have hσ_q : σ ≫ q = ζ ≫ q := by
        calc σ ≫ q = ι₀ ≫ K ≫ q := rfl
          _ = ι₀ ≫ fst _ _ ≫ ζ ≫ q := by rw [hKq]
          _ = ζ ≫ q := by simp [ι₀_fst_assoc]
      -- Glue (σ ▷ Δ[1]) ≫ H and K on Λ[2, 0]
      let H₁ : Δ[k] ⊗ Δ[1] ⟶ M := (σ ▷ Δ[1]) ≫ H
      let po20 := horn₂₀.isPushout.{0}.map (MonoidalCategory.tensorLeft (Δ[k] : SSet.{0}))
      let e0' : Δ[k] ⊗ Δ[0] ⟶ Δ[k] ⊗ Δ[1] :=
        (MonoidalCategory.tensorLeft (Δ[k] : SSet.{0})).map (stdSimplex.δ (1 : Fin 2))
      have he0' : e0' = (prodStdZeroIso (Δ[k] : SSet.{0})).hom ≫ ι₀ := by
        rw [← whiskerLeft_δ_one_eq_ι₀, Iso.hom_inv_id_assoc]; rfl
      have hw20 : e0' ≫ H₁ = e0' ≫ K := by
        rw [he0', Category.assoc, Category.assoc]
        simp [H₁, ι₀_comp_assoc, hH0, σ]
      let u20 : Δ[k] ⊗ (Λ[2, 0] : SSet.{0}) ⟶ M := po20.desc H₁ K hw20
      let σ1 : Δ[2] ⟶ (Δ[1] : SSet.{0}) := SSet.stdSimplex.σ (1 : Fin 2)
      have hσ1_2 : SSet.stdSimplex.δ (2 : Fin 3) ≫ σ1 = 𝟙 Δ[1] :=
        SSet.stdSimplex.δ_comp_σ_succ (i := (1 : Fin 2))
      have hσ1_1 : SSet.stdSimplex.δ (1 : Fin 3) ≫ σ1 = 𝟙 Δ[1] :=
        SSet.stdSimplex.δ_comp_σ_self (i := (1 : Fin 2))
      have hσ1_0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ σ1 =
          (SSet.stdSimplex : CosimplicialObject SSet.{0}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫
            SSet.stdSimplex.δ (0 : Fin 2) := by
        have hsim : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
            SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (0 : Fin 2) := by
          ext a; fin_cases a <;> rfl
        exact congr_arg (fun f => (SSet.stdSimplex : CosimplicialObject SSet.{0}).map f) hsim
      let u_bd : (∂Δ[k] : SSet.{0}) ⊗ Δ[2] ⟶ M := ((∂Δ[k] : SSet.{0}) ◁ σ1) ≫ g_side
      have hcompat2 : (∂Δ[k].ι ▷ (Λ[2, 0] : SSet.{0})) ≫ u20 =
          ((∂Δ[k] : SSet.{0}) ◁ Λ[2, 0].ι) ≫ u_bd := by
        apply (horn₂₀.isPushout.{0}.map (MonoidalCategory.tensorLeft (∂Δ[k] : SSet.{0}))).hom_ext
        · calc (_ ◁ horn₂₀.ι₀₁) ≫ (∂Δ[k].ι ▷ _) ≫ u20
              = (∂Δ[k].ι ▷ _) ≫ (_ ◁ horn₂₀.ι₀₁) ≫ u20 := by rw [← whisker_exchange_assoc]
            _ = (∂Δ[k].ι ▷ _) ≫ H₁ := by congr 1; exact po20.inl_desc H₁ K hw20
            _ = g_side := by dsimp [H₁, g_side]; rw [← comp_whiskerRight_assoc, hbd_σ]
            _ = (_ ◁ ((horn₂₀.ι₀₁ ≫ Λ[2, 0].ι) ≫ σ1)) ≫ g_side := by
                have h1 : (horn₂₀.ι₀₁ ≫ Λ[2, 0].ι) ≫ σ1 = 𝟙 Δ[1] := by
                  rw [horn.ι_ι]
                  exact hσ1_2
                rw [h1, whiskerLeft_id, Category.id_comp]
            _ = (_ ◁ horn₂₀.ι₀₁) ≫ (_ ◁ Λ[2, 0].ι) ≫ u_bd := by
                dsimp [u_bd]
                rw [whiskerLeft_comp_assoc, whiskerLeft_comp_assoc]
        · calc (_ ◁ horn₂₀.ι₀₂) ≫ (∂Δ[k].ι ▷ _) ≫ u20
              = (∂Δ[k].ι ▷ _) ≫ (_ ◁ horn₂₀.ι₀₂) ≫ u20 := by rw [← whisker_exchange_assoc]
            _ = (∂Δ[k].ι ▷ _) ≫ K := by congr 1; exact po20.inr_desc H₁ K hw20
            _ = g_side := hK_bd
            _ = (_ ◁ ((horn₂₀.ι₀₂ ≫ Λ[2, 0].ι) ≫ σ1)) ≫ g_side := by
                have h1 : (horn₂₀.ι₀₂ ≫ Λ[2, 0].ι) ≫ σ1 = 𝟙 Δ[1] := by
                  rw [horn.ι_ι]
                  exact hσ1_1
                rw [h1, whiskerLeft_id, Category.id_comp]
            _ = (_ ◁ horn₂₀.ι₀₂) ≫ (_ ◁ Λ[2, 0].ι) ≫ u_bd := by
                dsimp [u_bd]
                rw [whiskerLeft_comp_assoc, whiskerLeft_comp_assoc]
      let u_union2 : ((∂Δ[k]).unionProd (horn.{0} 2 0) : SSet.{0}) ⟶ M :=
        (Subcomplex.unionProd.isPushout ∂Δ[k] (horn 2 0)).desc u20 u_bd hcompat2
      obtain ⟨Φ, hΦ, hΦq⟩ := lift_of_anodyne ((∂Δ[k]).unionProd (horn.{0} 2 0)).ι
        (anodyneExtensions_unionProd_ι ∂Δ[k] (horn 2 0) (anodyneExtensions.horn_ι (n := 2) 0))
        q u_union2 (fst _ _ ≫ ζ ≫ q) (by
          apply (Subcomplex.unionProd.isPushout ∂Δ[k] (horn 2 0)).hom_ext
          · rw [(Subcomplex.unionProd.isPushout _ _).inl_desc_assoc]
            apply po20.hom_ext
            · change (MonoidalCategory.tensorLeft (Δ[k] : SSet.{0})).map horn₂₀.ι₀₁ ≫
                po20.desc H₁ K hw20 ≫ q = _
              rw [po20.inl_desc_assoc]; simp [H₁, hHp, hσ_q]
            · change (MonoidalCategory.tensorLeft (Δ[k] : SSet.{0})).map horn₂₀.ι₀₂ ≫
                po20.desc H₁ K hw20 ≫ q = _
              rw [po20.inr_desc_assoc]; simp [hKq]
          · rw [(Subcomplex.unionProd.isPushout _ _).inr_desc_assoc]
            calc u_bd ≫ q
                = ((∂Δ[k] : SSet.{0}) ◁ σ1) ≫ (ψ ▷ Δ[1]) ≫ fst M Δ[1] ≫ q := by
                  simp [u_bd, g_side, hHp, Category.assoc]
              _ = fst _ _ ≫ ψ ≫ q := by simp
              _ = fst _ _ ≫ ψ ≫ φ ≫ q := by rw [hφq]
              _ = fst _ _ ≫ ∂Δ[k].ι ≫ ζ ≫ q := by rw [reassoc_of% hψ]
              _ = Subcomplex.unionProd.ι₂ ∂Δ[k] (horn 2 0) ≫
                    ((∂Δ[k]).unionProd (horn 2 0)).ι ≫ fst _ _ ≫ ζ ≫ q := by simp)
      have hrel : FiberRel q k (φ.app (op ⦋k⦌) x) z := by
        have hσφ : SSet.yonedaEquiv.symm (φ.app (op ⦋k⦌) x) = σ ≫ φ := by
          rw [yonedaEquiv_symm_comp']; dsimp [x]; rw [Equiv.symm_apply_apply]
        have hbd_eq : ∂Δ[k].ι ≫ (σ ≫ φ) = ∂Δ[k].ι ≫ ζ := by
          rw [← Category.assoc, hbd_σ, hψ]
        have hq_eq : (σ ≫ φ) ≫ q = ζ ≫ q := by
          rw [Category.assoc, hφq, hσ_q]
        refine ⟨hσφ ▸ hq_eq, hσφ ▸ hbd_eq,
          (Δ[k] ◁ stdSimplex.δ (0 : Fin 3)) ≫ Φ, ?_, ?_, ?_, ?_⟩
        · have hd : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
              stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) :=
            (stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)).symm
          calc ι₀ ≫ (Δ[k] ◁ stdSimplex.δ 0) ≫ Φ
              = (prodStdZeroIso _).inv ≫ (_ ◁ (stdSimplex.δ 1 ≫ stdSimplex.δ 0)) ≫ Φ := by
                rw [← whiskerLeft_δ_one_eq_ι₀, whiskerLeft_comp_assoc, Category.assoc]
            _ = (prodStdZeroIso _).inv ≫ (_ ◁ (stdSimplex.δ 0 ≫ stdSimplex.δ 2)) ≫ Φ := by rw [hd]
            _ = ι₁ ≫ (_ ◁ horn₂₀.ι₀₁) ≫ (_ ◁ Λ[2, 0].ι) ≫ Φ := by
                have h01 : horn₂₀.ι₀₁ ≫ Λ[2, 0].ι = stdSimplex.δ (2 : Fin 3) := horn.ι_ι _ _ _
                rw [← whiskerLeft_δ_zero_eq_ι₁, ← h01]; simp only [whiskerLeft_comp, Category.assoc]
            _ = ι₁ ≫ H₁ := by
                have h1' : (_ ◁ Λ[2, 0].ι) ≫ Φ = u20 := by
                  calc (_ ◁ Λ[2, 0].ι) ≫ Φ
                      = Subcomplex.unionProd.ι₁ ∂Δ[k] (horn 2 0) ≫
                          ((∂Δ[k]).unionProd (horn 2 0)).ι ≫ Φ := by simp
                    _ = Subcomplex.unionProd.ι₁ ∂Δ[k] (horn 2 0) ≫ u_union2 := by rw [hΦ]
                    _ = u20 := (Subcomplex.unionProd.isPushout _ _).inl_desc _ _ _
                rw [h1']
                have hin := po20.inl_desc H₁ K hw20
                change (Δ[k] ◁ horn₂₀.ι₀₁) ≫ u20 = H₁ at hin
                rw [hin]
            _ = SSet.yonedaEquiv.symm (φ.app (op ⦋k⦌) x) := by
                calc ι₁ ≫ H₁ = σ ≫ ι₁ ≫ H := by dsimp [H₁]; rw [ι₁_comp_assoc]
                  _ = σ ≫ φ := by rw [hH1]
                  _ = SSet.yonedaEquiv.symm (φ.app (op ⦋k⦌) x) := hσφ.symm
        · have hd : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
              stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :=
            (stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2)) (by decide)).symm
          calc ι₁ ≫ (Δ[k] ◁ stdSimplex.δ 0) ≫ Φ
              = (prodStdZeroIso _).inv ≫ (_ ◁ (stdSimplex.δ 0 ≫ stdSimplex.δ 0)) ≫ Φ := by
                rw [← whiskerLeft_δ_zero_eq_ι₁, whiskerLeft_comp_assoc, Category.assoc]
            _ = (prodStdZeroIso _).inv ≫ (_ ◁ (stdSimplex.δ 0 ≫ stdSimplex.δ 1)) ≫ Φ := by rw [hd]
            _ = ι₁ ≫ (_ ◁ horn₂₀.ι₀₂) ≫ (_ ◁ Λ[2, 0].ι) ≫ Φ := by
                have h02 : horn₂₀.ι₀₂ ≫ Λ[2, 0].ι = stdSimplex.δ (1 : Fin 3) := horn.ι_ι _ _ _
                rw [← whiskerLeft_δ_zero_eq_ι₁, ← h02]; simp only [whiskerLeft_comp, Category.assoc]
            _ = ι₁ ≫ K := by
                have h1' : (_ ◁ Λ[2, 0].ι) ≫ Φ = u20 := by
                  calc (_ ◁ Λ[2, 0].ι) ≫ Φ
                      = Subcomplex.unionProd.ι₁ ∂Δ[k] (horn 2 0) ≫
                          ((∂Δ[k]).unionProd (horn 2 0)).ι ≫ Φ := by simp
                    _ = Subcomplex.unionProd.ι₁ ∂Δ[k] (horn 2 0) ≫ u_union2 := by rw [hΦ]
                    _ = u20 := (Subcomplex.unionProd.isPushout _ _).inl_desc _ _ _
                rw [h1']
                have hin := po20.inr_desc H₁ K hw20
                change (Δ[k] ◁ horn₂₀.ι₀₂) ≫ u20 = K at hin
                rw [hin]
            _ = ζ := hK_1
        · have h2 : (∂Δ[k].ι ▷ Δ[2]) ≫ Φ = u_bd := by
            calc (∂Δ[k].ι ▷ Δ[2]) ≫ Φ
                = Subcomplex.unionProd.ι₂ ∂Δ[k] (horn 2 0) ≫
                    ((∂Δ[k]).unionProd (horn 2 0)).ι ≫ Φ := by simp
              _ = Subcomplex.unionProd.ι₂ ∂Δ[k] (horn 2 0) ≫ u_union2 := by rw [hΦ]
              _ = u_bd := (Subcomplex.unionProd.isPushout _ _).inr_desc _ _ _
          calc (∂Δ[k].ι ▷ Δ[1]) ≫ (Δ[k] ◁ stdSimplex.δ 0) ≫ Φ
              = ((∂Δ[k] : SSet.{0}) ◁ stdSimplex.δ 0) ≫ (∂Δ[k].ι ▷ Δ[2]) ≫ Φ := by
                simp [whisker_exchange_assoc]
            _ = ((∂Δ[k] : SSet.{0}) ◁ (stdSimplex.δ 0 ≫ σ1)) ≫ g_side := by
                rw [h2]; dsimp [u_bd]; rw [← whiskerLeft_comp_assoc]
            _ = ((∂Δ[k] : SSet.{0}) ◁ (SSet.stdSimplex : CosimplicialObject SSet.{0}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) ≫
                  ((∂Δ[k] : SSet.{0}) ◁ stdSimplex.δ (0 : Fin 2)) ≫ g_side := by
                rw [hσ1_0, whiskerLeft_comp_assoc]
            _ = fst _ _ ≫ ι₁ ≫ g_side := by
                have hfst : ((∂Δ[k] : SSet.{0}) ◁ (SSet.stdSimplex : CosimplicialObject SSet.{0}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) ≫
                    ((∂Δ[k] : SSet.{0}) ◁ stdSimplex.δ (0 : Fin 2)) = fst _ _ ≫ ι₁ := by
                  apply CartesianMonoidalCategory.hom_ext
                  · simp [ι₁_fst]
                  · ext m x; simp [ι₁_snd, stdSimplex.δ_zero_eq_const]
                rw [reassoc_of% hfst]
            _ = fst _ _ ≫ ∂Δ[k].ι ≫ SSet.yonedaEquiv.symm (φ.app (op ⦋k⦌) x) := by
                calc fst _ _ ≫ ι₁ ≫ g_side
                    = fst _ _ ≫ (ι₁ ≫ ψ ▷ Δ[1]) ≫ H := rfl
                  _ = fst _ _ ≫ (ψ ≫ ι₁) ≫ H := by rw [ι₁_comp]
                  _ = fst _ _ ≫ ψ ≫ ι₁ ≫ H := by rw [Category.assoc]
                  _ = fst _ _ ≫ ψ ≫ φ := by rw [hH1]
                  _ = fst _ _ ≫ ∂Δ[k].ι ≫ σ ≫ φ := by rw [← hbd_σ, Category.assoc]
                  _ = fst _ _ ≫ ∂Δ[k].ι ≫ SSet.yonedaEquiv.symm (φ.app (op ⦋k⦌) x) := by rw [hσφ]
        · rw [hσφ]; rw [Category.assoc, hΦq, ← Category.assoc, whiskerLeft_fst, hq_eq]
      exact ⟨x, hq k _ _ hrel⟩
  rw [NatTrans.isIso_iff_isIso_app]
  intro ⟨⟨k⟩⟩
  rw [isIso_iff_bijective]
  exact hbij k

lemma minimal_isPullback {M' M B' B : SSet.{0}} {t : M' ⟶ M} {l : M' ⟶ B'}
    {q : M ⟶ B} {f : B' ⟶ B} (sq : IsPullback t l q f) (hq : Minimal q) : Minimal l := by
  intro n x y hxy
  rcases hxy with ⟨hl, hbd, H, hH0, hH1, hHbd, hHp⟩
  have hx_eq : SSet.yonedaEquiv.symm (t.app _ x) = SSet.yonedaEquiv.symm x ≫ t :=
    yonedaEquiv_symm_comp' x t
  have hy_eq : SSet.yonedaEquiv.symm (t.app _ y) = SSet.yonedaEquiv.symm y ≫ t :=
    yonedaEquiv_symm_comp' y t
  have hrel : FiberRel q n (t.app _ x) (t.app _ y) := by
    refine ⟨?_, ?_, H ≫ t, ?_, ?_, ?_, ?_⟩
    · calc SSet.yonedaEquiv.symm (t.app _ x) ≫ q
          = SSet.yonedaEquiv.symm x ≫ l ≫ f := by rw [hx_eq, Category.assoc, sq.w]
        _ = SSet.yonedaEquiv.symm y ≫ l ≫ f := by rw [reassoc_of% hl]
        _ = SSet.yonedaEquiv.symm (t.app _ y) ≫ q := by rw [hy_eq, Category.assoc, sq.w]
    · rw [hx_eq, hy_eq, ← Category.assoc, ← Category.assoc]
      exact congr_arg (· ≫ t) hbd
    · rw [← Category.assoc, hH0, hx_eq]
    · rw [← Category.assoc, hH1, hy_eq]
    · rw [← Category.assoc (∂Δ[n].ι ▷ Δ[1]), hHbd, Category.assoc, Category.assoc, hx_eq]
    · calc (H ≫ t) ≫ q = H ≫ l ≫ f := by rw [Category.assoc, sq.w]
        _ = (H ≫ l) ≫ f := (Category.assoc _ _ _).symm
        _ = (fst _ _ ≫ SSet.yonedaEquiv.symm x ≫ l) ≫ f := by rw [hHp]
        _ = fst _ _ ≫ SSet.yonedaEquiv.symm x ≫ (l ≫ f) := by simp only [Category.assoc]
        _ = fst _ _ ≫ SSet.yonedaEquiv.symm x ≫ (t ≫ q) := by rw [sq.w]
        _ = fst _ _ ≫ SSet.yonedaEquiv.symm (t.app _ x) ≫ q := by rw [hx_eq, Category.assoc]
  have hteq : t.app _ x = t.app _ y := hq n _ _ hrel
  apply SSet.yonedaEquiv.symm.injective
  apply sq.hom_ext
  · calc SSet.yonedaEquiv.symm x ≫ t = SSet.yonedaEquiv.symm (t.app _ x) := hx_eq.symm
      _ = SSet.yonedaEquiv.symm (t.app _ y) := by rw [hteq]
      _ = SSet.yonedaEquiv.symm y ≫ t := hy_eq
  · exact hl

lemma fibration_of_preimage {X Y : SSet.{0}} (A : X.Subcomplex) (p : Y ⟶ X) [Fibration p] :
    Fibration (A.fromPreimage p) := by
  rw [HomotopicalAlgebra.fibration_iff]
  intro A' B' i hi
  exact ⟨fun {u v} sq => by
    obtain ⟨l, hl1, hl2⟩ := lift_of_anodyne i (le_llp_rlp _ _ hi) p (u ≫ (A.preimage p).ι) (v ≫ A.ι) (by
      rw [Category.assoc, ← A.fromPreimage_ι p, ← Category.assoc u, sq.w, Category.assoc])
    exact ⟨⟨{
      l := (A.preimage p).lift l (by
        intro m _ ⟨b, hb⟩
        rw [← hb]
        change p.app m (l.app m b) ∈ A.obj m
        rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hl2]
        exact (v.app m b).2)
      fac_left := by rw [← cancel_mono (A.preimage p).ι, Category.assoc]; exact hl1
      fac_right := by
        rw [← cancel_mono A.ι, Category.assoc, A.fromPreimage_ι, ← Category.assoc]
        exact hl2 }⟩⟩⟩

noncomputable def simplexContract0 (n : ℕ) : (Δ[n] : SSet.{0}) ⊗ Δ[1] ⟶ Δ[n] where
  app m := TypeCat.ofHom (fun x => stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk ⟨fun a => if (stdSimplex.objEquiv x.2).toOrderHom a = 0 then 0
      else (stdSimplex.objEquiv x.1).toOrderHom a, by
        intro a b hab
        have hβ := (stdSimplex.objEquiv x.2).toOrderHom.monotone hab
        have hα := (stdSimplex.objEquiv x.1).toOrderHom.monotone hab
        by_cases hb : (stdSimplex.objEquiv x.2).toOrderHom b = 0
        · have ha : (stdSimplex.objEquiv x.2).toOrderHom a = 0 := by
            have := hβ; rw [hb] at this; exact Fin.le_zero_iff.mp this
          simp [ha, hb]
        · by_cases ha : (stdSimplex.objEquiv x.2).toOrderHom a = 0
          · simp [ha, hb]
          · simp [ha, hb, hα]⟩))
  naturality {m m'} f := by
    ext x
    apply stdSimplex.objEquiv.injective
    ext a
    rfl

lemma simplexContract0_ι₀ {n : ℕ} :
    Subcomplex.range (ι₀ ≫ simplexContract0 n) ≤ stdSimplex.face ({0} : Finset (Fin (n + 1))) := by
  intro m _ ⟨x, hx⟩
  rw [← hx, mem_face_obj_iff]
  intro a
  simp only [Finset.mem_singleton]
  have h0 : (stdSimplex.objEquiv ((ι₀.app m x).2)).toOrderHom a = 0 := rfl
  change (stdSimplex.objEquiv ((simplexContract0 n).app m (ι₀.app m x))).toOrderHom a = 0
  have h1 : (stdSimplex.objEquiv ((simplexContract0 n).app m (ι₀.app m x))).toOrderHom a =
      if (stdSimplex.objEquiv (ι₀.app m x).2).toOrderHom a = 0 then (0 : Fin (n + 1))
      else (stdSimplex.objEquiv (ι₀.app m x).1).toOrderHom a := rfl
  rw [h1, if_pos h0]

lemma simplexContract0_ι₁ {n : ℕ} : ι₁ ≫ simplexContract0 n = 𝟙 Δ[n] := by
  ext m x
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext a
  have h1 : (stdSimplex.objEquiv ((ι₁.app m x).2)).toOrderHom a = 1 := rfl
  have h2 : (ι₁.app m x).1 = x := rfl
  have h3 : (stdSimplex.objEquiv ((simplexContract0 n).app m (ι₁.app m x))).toOrderHom a =
      if (stdSimplex.objEquiv (ι₁.app m x).2).toOrderHom a = 0 then (0 : Fin (n + 1))
      else (stdSimplex.objEquiv (ι₁.app m x).1).toOrderHom a := rfl
  calc (stdSimplex.objEquiv ((ι₁ ≫ simplexContract0 n).app m x)).toOrderHom a
      = (stdSimplex.objEquiv ((simplexContract0 n).app m (ι₁.app m x))).toOrderHom a := rfl
    _ = (stdSimplex.objEquiv x).toOrderHom a := by
        rw [h3, if_neg (by rw [h1]; decide), h2]

lemma simplexContract0_on_face0 {n : ℕ} :
    ((stdSimplex.face ({0} : Finset (Fin (n + 1)))).ι ▷ Δ[1]) ≫ simplexContract0 n =
      fst _ _ ≫ (stdSimplex.face ({0} : Finset (Fin (n + 1)))).ι := by
  ext m ⟨⟨x, hx⟩, β⟩
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext a
  have hx' : ∀ i, (stdSimplex.objEquiv x).toOrderHom i ∈ ({0} : Finset (Fin (n + 1))) :=
    (mem_face_obj_iff {0} x).mp hx
  have h3 : (stdSimplex.objEquiv ((simplexContract0 n).app m (x, β))).toOrderHom a =
      if (stdSimplex.objEquiv β).toOrderHom a = 0 then (0 : Fin (n + 1))
      else (stdSimplex.objEquiv x).toOrderHom a := rfl
  calc (stdSimplex.objEquiv
        ((((stdSimplex.face ({0} : Finset (Fin (n + 1)))).ι ▷ Δ[1]) ≫
          simplexContract0 n).app m (⟨x, hx⟩, β))).toOrderHom a
      = (stdSimplex.objEquiv ((simplexContract0 n).app m (x, β))).toOrderHom a := rfl
    _ = if (stdSimplex.objEquiv β).toOrderHom a = 0 then (0 : Fin (n + 1))
        else (stdSimplex.objEquiv x).toOrderHom a := h3
    _ = (stdSimplex.objEquiv x).toOrderHom a := by
        split_ifs
        · exact (Finset.mem_singleton.mp (hx' a)).symm
        · rfl

private lemma hom_Δ0_eq {X : SSet.{0}} (f g : X ⟶ Δ[0]) : f = g := by
  ext

private noncomputable def toΔ0 (X : SSet.{0}) : X ⟶ Δ[0] where
  app m := TypeCat.ofHom (fun _ => stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋0⦌ 0))
  naturality {X' Y'} f := by ext x; apply stdSimplex.objEquiv.injective; ext a; rfl

private lemma minimal_trivial_over_zero {n : ℕ} {M : SSet.{0}} (q : M ⟶ Δ[n])
    [Fibration q] (hq : Minimal q) :
    let F0_sub : M.Subcomplex := (stdSimplex.face ({0} : Finset (Fin (n + 1)))).preimage q
    let F0 : SSet.{0} := (F0_sub : SSet.{0})
    ∃ (iso : F0 ⊗ Δ[n] ≅ M), iso.hom ≫ q = snd F0 Δ[n] ∧
      (F0 ◁ (stdSimplex.face ({0} : Finset (Fin (n + 1)))).ι) ≫ iso.hom = fst F0 _ ≫ F0_sub.ι := by
  let S0 : (Δ[n] : SSet.{0}).Subcomplex := stdSimplex.face ({0} : Finset (Fin (n + 1)))
  let F0_sub : M.Subcomplex := S0.preimage q
  let F0 : SSet.{0} := (F0_sub : SSet.{0})
  haveI : Fibration (S0.fromPreimage q) := fibration_of_preimage S0 q
  have hmin_F0_sub : Minimal (S0.fromPreimage q) := minimal_isPullback (preimage_isPullback S0 q) hq
  let eS0 : (S0 : SSet.{0}) ≅ Δ[0] := (stdSimplex.faceSingletonIso (0 : Fin (n + 1))).symm
  have hF0_fib : Fibration (terminal.from F0) := by
    rw [HomotopicalAlgebra.fibration_iff]
    intro A B i hi
    exact ⟨fun {u v} sq => by
      obtain ⟨l, hl1, _⟩ := lift_of_anodyne i (le_llp_rlp _ _ hi) (S0.fromPreimage q)
        u (toΔ0 B ≫ eS0.inv) (by
          rw [← Category.assoc, ← cancel_mono eS0.hom, Category.assoc, Category.assoc,
            Iso.inv_hom_id, Category.comp_id]
          exact hom_Δ0_eq _ _)
      exact ⟨⟨{ l := l, fac_left := hl1, fac_right := terminalIsTerminal.hom_ext _ _ }⟩⟩⟩
  have hF0_kan : KanComplex F0 := ⟨hF0_fib.mem⟩
  have hF0_min : Minimal (terminal.from F0) := by
    intro m x y hxy
    apply hmin_F0_sub m x y
    rcases hxy with ⟨_, hbd, H, hH0, hH1, hHbd, _⟩
    exact ⟨by rw [← cancel_mono eS0.hom]; exact hom_Δ0_eq _ _, hbd, H, hH0, hH1, hHbd, by
      rw [← cancel_mono eS0.hom]
      exact hom_Δ0_eq _ _⟩
  obtain ⟨H, hH1, hHq⟩ := lift_of_anodyne (ι₁ (X := M)) (anodyne_ι₁ M) q (𝟙 M)
    ((q ▷ Δ[1]) ≫ simplexContract0 n) (by
      rw [Category.id_comp, ι₁_comp_assoc, simplexContract0_ι₁, Category.comp_id])
  let r : M ⟶ M := ι₀ ≫ H
  have hr_range : Subcomplex.range r ≤ F0_sub := by
    intro m _ ⟨x, hx⟩
    rw [← hx]
    change q.app m (r.app m x) ∈ S0.obj m
    have heq : r ≫ q = q ≫ ι₀ ≫ simplexContract0 n := by
      dsimp [r]
      rw [Category.assoc, hHq, ι₀_comp_assoc]
    have hpt := ConcreteCategory.congr_hom (congr_app heq m) x
    change (r ≫ q).app m x ∈ S0.obj m
    rw [hpt]
    exact simplexContract0_ι₀ m ⟨q.app m x, rfl⟩
  let rF : M ⟶ F0 := F0_sub.lift r hr_range
  let πM : M ⟶ F0 ⊗ Δ[n] := lift rF q
  let g_dom_anod : anodyneExtensions.{0} (F0 ◁ S0.ι) :=
    anodyneExtensions.whiskerLeft (faceSingleton_anodyne n 0) F0
  have hg_sq : (fst F0 (S0 : SSet.{0}) ≫ F0_sub.ι) ≫ q = (F0 ◁ S0.ι) ≫ snd F0 Δ[n] := by
    rw [whiskerLeft_snd]
    ext m ⟨x, t⟩
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext a
    have hx : q.app m (F0_sub.ι.app m x) ∈ S0.obj m := x.2
    have ht : t.1 ∈ S0.obj m := t.2
    simp only [S0, mem_face_obj_iff, Finset.mem_singleton] at hx ht
    calc (stdSimplex.objEquiv (((fst F0 (S0 : SSet.{0}) ≫ F0_sub.ι) ≫ q).app m (x, t))).toOrderHom a
        = (stdSimplex.objEquiv (q.app m x.1)).toOrderHom a := rfl
      _ = (stdSimplex.objEquiv t.1).toOrderHom a := (hx a).trans (ht a).symm
      _ = (stdSimplex.objEquiv ((snd F0 Δ[n]).app m (x, t))).toOrderHom a := rfl
  obtain ⟨g, hg_S0, hg_q⟩ := lift_of_anodyne (F0 ◁ S0.ι) g_dom_anod q
    (fst F0 (S0 : SSet.{0}) ≫ F0_sub.ι) (snd F0 Δ[n]) hg_sq
  -- Lift H restricted to F0 into F0
  have hHF0_range : Subcomplex.range ((F0_sub.ι ▷ Δ[1]) ≫ H) ≤ F0_sub := by
    intro m _ ⟨p, hp_eq⟩
    rw [← hp_eq]
    change q.app m (((F0_sub.ι ▷ Δ[1]) ≫ H).app m p) ∈ S0.obj m
    have heq : ((F0_sub.ι ▷ Δ[1]) ≫ H) ≫ q = fst F0 Δ[1] ≫ F0_sub.ι ≫ q := by
      calc ((F0_sub.ι ▷ Δ[1]) ≫ H) ≫ q
          = (F0_sub.ι ▷ Δ[1]) ≫ (q ▷ Δ[1]) ≫ simplexContract0 n := by rw [Category.assoc, hHq]
        _ = ((F0_sub.ι ≫ q) ▷ Δ[1]) ≫ simplexContract0 n := by rw [comp_whiskerRight_assoc]
        _ = (S0.fromPreimage q ▷ Δ[1]) ≫ (S0.ι ▷ Δ[1]) ≫ simplexContract0 n := by
            rw [← S0.fromPreimage_ι q, comp_whiskerRight_assoc]
        _ = fst F0 Δ[1] ≫ S0.fromPreimage q ≫ S0.ι := by
            rw [simplexContract0_on_face0, ← Category.assoc, whiskerRight_fst, Category.assoc]
        _ = fst F0 Δ[1] ≫ F0_sub.ι ≫ q := by rw [S0.fromPreimage_ι]
    have hpt := ConcreteCategory.congr_hom (congr_app heq m) p
    change (((F0_sub.ι ▷ Δ[1]) ≫ H) ≫ q).app m p ∈ S0.obj m
    rw [hpt]
    exact (p.1).2
  let HF : F0 ⊗ Δ[1] ⟶ F0 := F0_sub.lift ((F0_sub.ι ▷ Δ[1]) ≫ H) hHF0_range
  let φF : F0 ⟶ F0 := F0_sub.ι ≫ rF
  have hHF0 : ι₀ ≫ HF = φF := by
    rw [← cancel_mono F0_sub.ι, Category.assoc, Subcomplex.lift_ι, ι₀_comp_assoc]
    dsimp [φF, rF, r]
    rw [Category.assoc, Subcomplex.lift_ι]
  have hHF1 : ι₁ ≫ HF = 𝟙 F0 := by
    rw [← cancel_mono F0_sub.ι, Category.assoc, Subcomplex.lift_ι, ι₁_comp_assoc, hH1]
    simp
  haveI : IsIso φF := by
    obtain ⟨HF'⟩ := (homotopyRel_equivalence F0 F0).symm ⟨mkHomotopy HF hHF0 hHF1⟩
    exact minimal_endomorphism_iso (terminal.from F0) hF0_min φF
      (terminalIsTerminal.hom_ext _ _) HF'.h HF'.h₀ HF'.h₁ (terminalIsTerminal.hom_ext _ _)
  let g0 : F0 ⊗ Δ[n] ⟶ M := (inv φF ▷ Δ[n]) ≫ g
  have hg0_q : g0 ≫ q = snd F0 Δ[n] := by
    simp [g0, Category.assoc, hg_q]
  have hg0_S0 : (F0 ◁ S0.ι) ≫ g0 = fst F0 (S0 : SSet.{0}) ≫ inv φF ≫ F0_sub.ι := by
    calc (F0 ◁ S0.ι) ≫ (inv φF ▷ Δ[n]) ≫ g
        = (inv φF ▷ (S0 : SSet.{0})) ≫ (F0 ◁ S0.ι) ≫ g := by simp [whisker_exchange_assoc]
      _ = (inv φF ▷ (S0 : SSet.{0})) ≫ fst F0 (S0 : SSet.{0}) ≫ F0_sub.ι := by rw [hg_S0]
      _ = fst F0 (S0 : SSet.{0}) ≫ inv φF ≫ F0_sub.ι := by simp
  let ψ : F0 ⊗ Δ[n] ⟶ F0 ⊗ Δ[n] := g0 ≫ πM
  have hψ_snd : ψ ≫ snd F0 Δ[n] = snd F0 Δ[n] := by
    simp [ψ, πM, Category.assoc, hg0_q]
  haveI : Fibration (snd F0 Δ[n]) := by
    rw [HomotopicalAlgebra.fibration_iff]
    intro A B i hi
    exact ⟨fun {u v} sq => by
      have hl_kan : HasLiftingProperty i (terminal.from F0) :=
        (HomotopicalAlgebra.fibration_iff _).1 hF0_fib i hi
      let sqF : CommSq (u ≫ fst F0 Δ[n]) i (terminal.from F0) (terminal.from B) :=
        ⟨terminalIsTerminal.hom_ext _ _⟩
      exact ⟨⟨{
        l := lift sqF.lift v
        fac_left := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [sqF.fac_left]
          · simp [sq.w]
        fac_right := by simp }⟩⟩⟩
  have hmin_prod : Minimal (snd F0 Δ[n]) := by
    intro m x y hxy
    rcases hxy with ⟨hsnd, hbd, H_p, hH0_p, hH1_p, hHbd_p, hHp_p⟩
    have hfst_eq : (fst F0 Δ[n]).app _ x = (fst F0 Δ[n]).app _ y := by
      apply hF0_min m
      have hxF : SSet.yonedaEquiv.symm ((fst F0 Δ[n]).app _ x) = SSet.yonedaEquiv.symm x ≫ fst F0 Δ[n] :=
        yonedaEquiv_symm_comp' x (fst F0 Δ[n])
      have hyF : SSet.yonedaEquiv.symm ((fst F0 Δ[n]).app _ y) = SSet.yonedaEquiv.symm y ≫ fst F0 Δ[n] :=
        yonedaEquiv_symm_comp' y (fst F0 Δ[n])
      refine ⟨terminalIsTerminal.hom_ext _ _, ?_, H_p ≫ fst F0 Δ[n], ?_, ?_, ?_,
        terminalIsTerminal.hom_ext _ _⟩
      · rw [hxF, hyF, ← Category.assoc, ← Category.assoc, hbd]
      · rw [← Category.assoc, hH0_p, hxF]
      · rw [← Category.assoc, hH1_p, hyF]
      · rw [← Category.assoc (∂Δ[m].ι ▷ Δ[1]), hHbd_p, Category.assoc, Category.assoc, hxF]
    apply SSet.yonedaEquiv.symm.injective
    apply CartesianMonoidalCategory.hom_ext
    · calc SSet.yonedaEquiv.symm x ≫ fst F0 Δ[n] = SSet.yonedaEquiv.symm ((fst F0 Δ[n]).app _ x) :=
            (yonedaEquiv_symm_comp' x (fst F0 Δ[n])).symm
        _ = SSet.yonedaEquiv.symm ((fst F0 Δ[n]).app _ y) := by rw [hfst_eq]
        _ = SSet.yonedaEquiv.symm y ≫ fst F0 Δ[n] := yonedaEquiv_symm_comp' y (fst F0 Δ[n])
    · exact hsnd
  let A_prod : (F0 ⊗ Δ[n]).Subcomplex := Subcomplex.range (F0 ◁ S0.ι)
  have hA_prod_anod : anodyneExtensions.{0} A_prod.ι := by
    haveI : Mono (F0 ◁ S0.ι) := by
      haveI : ∀ m, Mono ((F0 ◁ S0.ι).app m) := fun m => by
        rw [mono_iff_injective]
        intro ⟨a1, b1⟩ ⟨a2, b2⟩ h
        exact Prod.ext (congrArg (Prod.fst : F0.obj m × Δ[n].obj m → F0.obj m) h)
          (Subtype.ext (congrArg (Prod.snd : F0.obj m × Δ[n].obj m → Δ[n].obj m) h))
      exact NatTrans.mono_of_mono_app _
    have iso : CategoryTheory.Arrow.mk (F0 ◁ S0.ι) ≅ CategoryTheory.Arrow.mk A_prod.ι :=
      CategoryTheory.Arrow.isoMk (asIso (Subcomplex.toRange (F0 ◁ S0.ι))) (Iso.refl _) (by
        dsimp; rw [Category.comp_id, Subcomplex.toRange_ι])
    exact (anodyneExtensions.arrow_mk_iso_iff iso).1 g_dom_anod
  haveI : Mono (F0 ◁ S0.ι) := by
    haveI : ∀ m, Mono ((F0 ◁ S0.ι).app m) := fun m => by
      rw [mono_iff_injective]
      intro ⟨a1, b1⟩ ⟨a2, b2⟩ h
      exact Prod.ext (congrArg (Prod.fst : F0.obj m × Δ[n].obj m → F0.obj m) h)
        (Subtype.ext (congrArg (Prod.snd : F0.obj m × Δ[n].obj m → Δ[n].obj m) h))
    exact NatTrans.mono_of_mono_app _
  let eA_prod : (A_prod : SSet.{0}) ≅ F0 ⊗ (S0 : SSet.{0}) :=
    (asIso (Subcomplex.toRange (F0 ◁ S0.ι))).symm
  have heA_prod_ι : eA_prod.hom ≫ (F0 ◁ S0.ι) = A_prod.ι := by
    rw [← cancel_epi eA_prod.inv, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    exact (Subcomplex.toRange_ι (F0 ◁ S0.ι)).symm
  have hψ_A : A_prod.ι ≫ ψ = A_prod.ι := by
    have hψ_S0' : (F0 ◁ S0.ι) ≫ ψ = F0 ◁ S0.ι := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [ψ, πM, Category.assoc, reassoc_of% hg0_S0]
        change fst F0 (S0 : SSet.{0}) ≫ (inv φF ≫ φF) = fst F0 (S0 : SSet.{0})
        simp
      · rw [Category.assoc, hψ_snd]
    rw [← heA_prod_ι, Category.assoc, hψ_S0', heA_prod_ι]
  have hprod_nat_prod : ∀ {X Y : SSet.{0}} (f : X ⟶ Y),
      (prodStdZeroIso X).inv ≫ (f ▷ Δ[0]) = f ≫ (prodStdZeroIso Y).inv := by
    intro X Y f
    apply CartesianMonoidalCategory.hom_ext
    · simp [prodStdZeroIso]
    · exact hom_Δ0_eq _ _
  let u_bd_prod : (F0 ⊗ Δ[n]) ⊗ (boundary.{0} 1 : SSet.{0}) ⟶ F0 ⊗ Δ[n] :=
    boundary1Desc (𝟙 (F0 ⊗ Δ[n])) ψ
  let u_A_prod : (A_prod : SSet.{0}) ⊗ Δ[1] ⟶ F0 ⊗ Δ[n] := fst _ _ ≫ A_prod.ι
  have hw_prod : (A_prod.ι ▷ (boundary.{0} 1 : SSet.{0})) ≫ u_bd_prod =
      ((A_prod : SSet.{0}) ◁ (boundary.{0} 1).ι) ≫ u_A_prod := by
    apply boundary1_hom_ext
    · rw [← cancel_epi (prodStdZeroIso (A_prod : SSet.{0})).inv]
      have hw1 : ((A_prod : SSet.{0}) ◁ boundary.ι.{0} 1) ≫ (A_prod.ι ▷ (boundary.{0} 1 : SSet.{0})) =
          (A_prod.ι ▷ Δ[0]) ≫ ((F0 ⊗ Δ[n]) ◁ boundary.ι.{0} 1) := whisker_exchange _ _
      calc (prodStdZeroIso (A_prod : SSet.{0})).inv ≫ ((A_prod : SSet.{0}) ◁ boundary.ι.{0} 1) ≫
            (A_prod.ι ▷ _) ≫ u_bd_prod
          = (prodStdZeroIso (A_prod : SSet.{0})).inv ≫
              (((A_prod : SSet.{0}) ◁ boundary.ι.{0} 1) ≫ (A_prod.ι ▷ _)) ≫ u_bd_prod := by
            simp only [Category.assoc]
        _ = ((prodStdZeroIso (A_prod : SSet.{0})).inv ≫ (A_prod.ι ▷ Δ[0])) ≫
              ((F0 ⊗ Δ[n]) ◁ boundary.ι.{0} 1) ≫ u_bd_prod := by
            rw [hw1, Category.assoc, Category.assoc]
        _ = A_prod.ι ≫ (prodStdZeroIso (F0 ⊗ Δ[n])).inv ≫
              ((F0 ⊗ Δ[n]) ◁ boundary.ι.{0} 1) ≫ u_bd_prod := by
            rw [hprod_nat_prod A_prod.ι, Category.assoc]
        _ = A_prod.ι := by dsimp [u_bd_prod]; rw [boundary1Desc_zero, Category.comp_id]
        _ = (prodStdZeroIso (A_prod : SSet.{0})).inv ≫ ((A_prod : SSet.{0}) ◁ stdSimplex.δ 1) ≫ u_A_prod := by
            dsimp [u_A_prod]; rw [whiskerLeft_δ_one_eq_ι₀_assoc, ι₀_fst_assoc]
        _ = (prodStdZeroIso (A_prod : SSet.{0})).inv ≫
              (((A_prod : SSet.{0}) ◁ boundary.ι.{0} 1) ≫ ((A_prod : SSet.{0}) ◁ (boundary.{0} 1).ι)) ≫
              u_A_prod := by
            rw [← whiskerLeft_comp, boundary.ι_ι]
        _ = (prodStdZeroIso (A_prod : SSet.{0})).inv ≫ ((A_prod : SSet.{0}) ◁ boundary.ι.{0} 1) ≫
              ((A_prod : SSet.{0}) ◁ (boundary.{0} 1).ι) ≫ u_A_prod := by
            rw [Category.assoc]
    · rw [← cancel_epi (prodStdZeroIso (A_prod : SSet.{0})).inv]
      have hw0 : ((A_prod : SSet.{0}) ◁ boundary.ι.{0} 0) ≫ (A_prod.ι ▷ (boundary.{0} 1 : SSet.{0})) =
          (A_prod.ι ▷ Δ[0]) ≫ ((F0 ⊗ Δ[n]) ◁ boundary.ι.{0} 0) := whisker_exchange _ _
      calc (prodStdZeroIso (A_prod : SSet.{0})).inv ≫ ((A_prod : SSet.{0}) ◁ boundary.ι.{0} 0) ≫
            (A_prod.ι ▷ _) ≫ u_bd_prod
          = (prodStdZeroIso (A_prod : SSet.{0})).inv ≫
              (((A_prod : SSet.{0}) ◁ boundary.ι.{0} 0) ≫ (A_prod.ι ▷ _)) ≫ u_bd_prod := by
            simp only [Category.assoc]
        _ = ((prodStdZeroIso (A_prod : SSet.{0})).inv ≫ (A_prod.ι ▷ Δ[0])) ≫
              ((F0 ⊗ Δ[n]) ◁ boundary.ι.{0} 0) ≫ u_bd_prod := by
            rw [hw0, Category.assoc, Category.assoc]
        _ = A_prod.ι ≫ (prodStdZeroIso (F0 ⊗ Δ[n])).inv ≫
              ((F0 ⊗ Δ[n]) ◁ boundary.ι.{0} 0) ≫ u_bd_prod := by
            rw [hprod_nat_prod A_prod.ι, Category.assoc]
        _ = A_prod.ι ≫ ψ := by dsimp [u_bd_prod]; rw [boundary1Desc_one]
        _ = A_prod.ι := hψ_A
        _ = (prodStdZeroIso (A_prod : SSet.{0})).inv ≫ ((A_prod : SSet.{0}) ◁ stdSimplex.δ 0) ≫ u_A_prod := by
            dsimp [u_A_prod]; rw [whiskerLeft_δ_zero_eq_ι₁_assoc, ι₁_fst_assoc]
        _ = (prodStdZeroIso (A_prod : SSet.{0})).inv ≫
              (((A_prod : SSet.{0}) ◁ boundary.ι.{0} 0) ≫ ((A_prod : SSet.{0}) ◁ (boundary.{0} 1).ι)) ≫
              u_A_prod := by
            rw [← whiskerLeft_comp, boundary.ι_ι]
        _ = (prodStdZeroIso (A_prod : SSet.{0})).inv ≫ ((A_prod : SSet.{0}) ◁ boundary.ι.{0} 0) ≫
              ((A_prod : SSet.{0}) ◁ (boundary.{0} 1).ι) ≫ u_A_prod := by
            rw [Category.assoc]
  let u_prod_union : (A_prod.unionProd (boundary.{0} 1) : SSet.{0}) ⟶ F0 ⊗ Δ[n] :=
    (Subcomplex.unionProd.isPushout A_prod (boundary 1)).desc u_bd_prod u_A_prod hw_prod
  obtain ⟨H_ψ, hH_ψ_union, hH_ψ_snd⟩ := lift_of_anodyne (A_prod.unionProd (boundary 1)).ι
    (anodyneExtensions_unionProd_ι' A_prod (boundary 1) hA_prod_anod) (snd F0 Δ[n]) u_prod_union
    (fst _ _ ≫ snd F0 Δ[n]) (by
      apply (Subcomplex.unionProd.isPushout A_prod (boundary 1)).hom_ext
      · rw [(Subcomplex.unionProd.isPushout _ _).inl_desc_assoc]
        apply boundary1_hom_ext
        · rw [← cancel_epi (prodStdZeroIso (F0 ⊗ Δ[n])).inv]
          calc (prodStdZeroIso (F0 ⊗ Δ[n])).inv ≫ ((F0 ⊗ Δ[n]) ◁ boundary.ι.{0} 1) ≫ u_bd_prod ≫ snd F0 Δ[n]
              = ((prodStdZeroIso (F0 ⊗ Δ[n])).inv ≫ ((F0 ⊗ Δ[n]) ◁ boundary.ι.{0} 1) ≫ u_bd_prod) ≫ snd F0 Δ[n] := by
                simp only [Category.assoc]
            _ = 𝟙 (F0 ⊗ Δ[n]) ≫ snd F0 Δ[n] := by
                dsimp [u_bd_prod]; rw [boundary1Desc_zero]
            _ = snd F0 Δ[n] := Category.id_comp _
            _ = (prodStdZeroIso (F0 ⊗ Δ[n])).inv ≫ ((F0 ⊗ Δ[n]) ◁ stdSimplex.δ 1) ≫ fst _ _ ≫ snd F0 Δ[n] := by
                rw [whiskerLeft_δ_one_eq_ι₀_assoc]; simp [ι₀_fst_assoc]
            _ = (prodStdZeroIso (F0 ⊗ Δ[n])).inv ≫ ((F0 ⊗ Δ[n]) ◁ boundary.ι.{0} 1) ≫
                  ((F0 ⊗ Δ[n]) ◁ (boundary 1).ι) ≫ fst _ _ ≫ snd F0 Δ[n] := by
                rw [← boundary.ι_ι, whiskerLeft_comp_assoc]
        · rw [← cancel_epi (prodStdZeroIso (F0 ⊗ Δ[n])).inv]
          calc (prodStdZeroIso (F0 ⊗ Δ[n])).inv ≫ ((F0 ⊗ Δ[n]) ◁ boundary.ι.{0} 0) ≫ u_bd_prod ≫ snd F0 Δ[n]
              = ((prodStdZeroIso (F0 ⊗ Δ[n])).inv ≫ ((F0 ⊗ Δ[n]) ◁ boundary.ι.{0} 0) ≫ u_bd_prod) ≫ snd F0 Δ[n] := by
                simp only [Category.assoc]
            _ = ψ ≫ snd F0 Δ[n] := by
                dsimp [u_bd_prod]; rw [boundary1Desc_one]
            _ = snd F0 Δ[n] := hψ_snd
            _ = (prodStdZeroIso (F0 ⊗ Δ[n])).inv ≫ ((F0 ⊗ Δ[n]) ◁ stdSimplex.δ 0) ≫ fst _ _ ≫ snd F0 Δ[n] := by
                rw [whiskerLeft_δ_zero_eq_ι₁_assoc]; simp [ι₁_fst_assoc]
            _ = (prodStdZeroIso (F0 ⊗ Δ[n])).inv ≫ ((F0 ⊗ Δ[n]) ◁ boundary.ι.{0} 0) ≫
                  ((F0 ⊗ Δ[n]) ◁ (boundary 1).ι) ≫ fst _ _ ≫ snd F0 Δ[n] := by
                rw [← boundary.ι_ι, whiskerLeft_comp_assoc]
      · rw [(Subcomplex.unionProd.isPushout _ _).inr_desc_assoc]
        simp [u_A_prod])
  have hH_ψ_bd : ((F0 ⊗ Δ[n]) ◁ (boundary 1).ι) ≫ H_ψ = u_bd_prod := by
    calc ((F0 ⊗ Δ[n]) ◁ (boundary 1).ι) ≫ H_ψ
        = Subcomplex.unionProd.ι₁ A_prod (boundary 1) ≫ (A_prod.unionProd (boundary 1)).ι ≫ H_ψ := by simp
      _ = Subcomplex.unionProd.ι₁ A_prod (boundary 1) ≫ u_prod_union := by rw [hH_ψ_union]
      _ = u_bd_prod := (Subcomplex.unionProd.isPushout _ _).inl_desc _ _ _
  have hH_ψ_0 : ι₀ ≫ H_ψ = 𝟙 (F0 ⊗ Δ[n]) := by
    calc ι₀ ≫ H_ψ
        = (prodStdZeroIso _).inv ≫ (_ ◁ stdSimplex.δ 1) ≫ H_ψ := by
          rw [← whiskerLeft_δ_one_eq_ι₀_assoc]
      _ = (prodStdZeroIso _).inv ≫ (_ ◁ boundary.ι.{0} 1) ≫ (_ ◁ (boundary 1).ι) ≫ H_ψ := by
          rw [← boundary.ι_ι, whiskerLeft_comp_assoc]
      _ = (prodStdZeroIso _).inv ≫ (_ ◁ boundary.ι.{0} 1) ≫ u_bd_prod := by rw [hH_ψ_bd]
      _ = 𝟙 (F0 ⊗ Δ[n]) := by dsimp [u_bd_prod]; rw [boundary1Desc_zero]
  have hH_ψ_1 : ι₁ ≫ H_ψ = ψ := by
    calc ι₁ ≫ H_ψ
        = (prodStdZeroIso _).inv ≫ (_ ◁ stdSimplex.δ 0) ≫ H_ψ := by
          rw [← whiskerLeft_δ_zero_eq_ι₁_assoc]
      _ = (prodStdZeroIso _).inv ≫ (_ ◁ boundary.ι.{0} 0) ≫ (_ ◁ (boundary 1).ι) ≫ H_ψ := by
          rw [← boundary.ι_ι, whiskerLeft_comp_assoc]
      _ = (prodStdZeroIso _).inv ≫ (_ ◁ boundary.ι.{0} 0) ≫ u_bd_prod := by rw [hH_ψ_bd]
      _ = ψ := by dsimp [u_bd_prod]; rw [boundary1Desc_one]
  haveI : IsIso ψ := minimal_endomorphism_iso (snd F0 Δ[n]) hmin_prod ψ hψ_snd H_ψ hH_ψ_0 hH_ψ_1 hH_ψ_snd
  let sM : M ⟶ F0 ⊗ Δ[n] := πM ≫ inv ψ
  have hg0_sM : g0 ≫ sM = 𝟙 (F0 ⊗ Δ[n]) := by
    dsimp [sM]
    rw [← Category.assoc]
    change ψ ≫ inv ψ = 𝟙 _
    simp
  let uM : M ⟶ M := sM ≫ g0
  have huM_q : uM ≫ q = q := by
    calc uM ≫ q = sM ≫ g0 ≫ q := Category.assoc _ _ _
      _ = πM ≫ inv ψ ≫ snd F0 Δ[n] := by simp [sM, hg0_q]
      _ = πM ≫ snd F0 Δ[n] := by
          congr 1; rw [IsIso.inv_comp_eq]; exact hψ_snd.symm
      _ = q := by simp [πM]
  have huM_π : uM ≫ πM = πM := by
    calc uM ≫ πM = πM ≫ inv ψ ≫ g0 ≫ πM := by simp [uM, sM, Category.assoc]
      _ = πM ≫ inv ψ ≫ ψ := rfl
      _ = πM := by simp
  have huM_r : uM ≫ r = r := by
    have huM_rF : uM ≫ rF = rF := by
      have h := congr_arg (· ≫ fst F0 Δ[n]) huM_π
      simpa [πM, Category.assoc] using h
    calc uM ≫ r = (uM ≫ rF) ≫ F0_sub.ι := (Category.assoc _ _ _).symm
      _ = rF ≫ F0_sub.ι := by rw [huM_rF]
      _ = r := rfl
  -- Build fiberwise homotopy 𝟙 M ~ uM over Δ[n] using horn₂₀
  let po20 := horn₂₀.isPushout.{0}.map (MonoidalCategory.tensorLeft M)
  let e0M : M ⊗ Δ[0] ⟶ M ⊗ Δ[1] :=
    (MonoidalCategory.tensorLeft M).map (stdSimplex.δ (1 : Fin 2))
  have he0M : e0M = (prodStdZeroIso M).hom ≫ ι₀ := by
    rw [← whiskerLeft_δ_one_eq_ι₀, Iso.hom_inv_id_assoc]; rfl
  let H₂ : M ⊗ Δ[1] ⟶ M := (uM ▷ Δ[1]) ≫ H
  have hw20M : e0M ≫ H = e0M ≫ H₂ := by
    rw [he0M, Category.assoc, Category.assoc]
    congr 1
    change ι₀ ≫ H = ι₀ ≫ (uM ▷ Δ[1]) ≫ H
    rw [ι₀_comp_assoc]
    exact huM_r.symm
  let u20M : M ⊗ (Λ[2, 0] : SSet.{0}) ⟶ M := po20.desc H H₂ hw20M
  let σ1 : Δ[2] ⟶ (Δ[1] : SSet.{0}) := SSet.stdSimplex.σ (1 : Fin 2)
  have hσ1_2 : SSet.stdSimplex.δ (2 : Fin 3) ≫ σ1 = 𝟙 Δ[1] :=
    SSet.stdSimplex.δ_comp_σ_succ (i := (1 : Fin 2))
  have hσ1_1 : SSet.stdSimplex.δ (1 : Fin 3) ≫ σ1 = 𝟙 Δ[1] :=
    SSet.stdSimplex.δ_comp_σ_self (i := (1 : Fin 2))
  have hσ1_0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ σ1 =
      (SSet.stdSimplex : CosimplicialObject SSet.{0}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫
        SSet.stdSimplex.δ (0 : Fin 2) := by
    have hsim : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
        SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (0 : Fin 2) := by
      ext k; fin_cases k <;> rfl
    exact congr_arg (fun f => (SSet.stdSimplex : CosimplicialObject SSet.{0}).map f) hsim
  obtain ⟨ΦM, hΦM, hΦMq⟩ := lift_of_anodyne (M ◁ Λ[2, 0].ι)
    (anodyneExtensions.whiskerLeft (anodyneExtensions.horn_ι (n := 2) 0) M) q u20M
    ((M ◁ σ1) ≫ (q ▷ Δ[1]) ≫ simplexContract0 n) (by
      apply po20.hom_ext
      · calc (M ◁ horn₂₀.ι₀₁) ≫ u20M ≫ q
            = H ≫ q := by
                dsimp [u20M]
                change (MonoidalCategory.tensorLeft M).map horn₂₀.ι₀₁ ≫
                  po20.desc H H₂ hw20M ≫ q = H ≫ q
                rw [po20.inl_desc_assoc]
          _ = (q ▷ Δ[1]) ≫ simplexContract0 n := hHq
          _ = (M ◁ (stdSimplex.δ 2 ≫ σ1)) ≫ (q ▷ Δ[1]) ≫ simplexContract0 n := by
              rw [hσ1_2, whiskerLeft_id, Category.id_comp]
          _ = (M ◁ horn₂₀.ι₀₁) ≫ (M ◁ Λ[2, 0].ι) ≫ (M ◁ σ1) ≫ (q ▷ Δ[1]) ≫ simplexContract0 n := by
              have h01 : horn₂₀.ι₀₁ ≫ Λ[2, 0].ι = stdSimplex.δ (2 : Fin 3) := horn.ι_ι _ _ _
              rw [← h01]; simp only [whiskerLeft_comp, Category.assoc]
      · calc (M ◁ horn₂₀.ι₀₂) ≫ u20M ≫ q
            = H₂ ≫ q := by
                dsimp [u20M]
                change (MonoidalCategory.tensorLeft M).map horn₂₀.ι₀₂ ≫
                  po20.desc H H₂ hw20M ≫ q = H₂ ≫ q
                rw [po20.inr_desc_assoc]
          _ = (uM ▷ Δ[1]) ≫ (q ▷ Δ[1]) ≫ simplexContract0 n := by
              dsimp [H₂]; rw [Category.assoc, hHq]
          _ = (q ▷ Δ[1]) ≫ simplexContract0 n := by
              rw [← comp_whiskerRight_assoc, huM_q]
          _ = (M ◁ (stdSimplex.δ 1 ≫ σ1)) ≫ (q ▷ Δ[1]) ≫ simplexContract0 n := by
              rw [hσ1_1, whiskerLeft_id, Category.id_comp]
          _ = (M ◁ horn₂₀.ι₀₂) ≫ (M ◁ Λ[2, 0].ι) ≫ (M ◁ σ1) ≫ (q ▷ Δ[1]) ≫ simplexContract0 n := by
              have h02 : horn₂₀.ι₀₂ ≫ Λ[2, 0].ι = stdSimplex.δ (1 : Fin 3) := horn.ι_ι _ _ _
              rw [← h02]; simp only [whiskerLeft_comp, Category.assoc])
  let KM : M ⊗ Δ[1] ⟶ M := (M ◁ stdSimplex.δ (0 : Fin 3)) ≫ ΦM
  have hKM0 : ι₀ ≫ KM = 𝟙 M := by
    have hd : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) :=
      (stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)).symm
    calc ι₀ ≫ KM
        = ((prodStdZeroIso M).inv ≫ (M ◁ (stdSimplex.δ 1 ≫ stdSimplex.δ 0))) ≫ ΦM := by
          rw [← whiskerLeft_δ_one_eq_ι₀]; dsimp [KM]; simp only [whiskerLeft_comp, Category.assoc]
      _ = ((prodStdZeroIso M).inv ≫ (M ◁ (stdSimplex.δ 0 ≫ stdSimplex.δ 2))) ≫ ΦM := by rw [hd]
      _ = ((prodStdZeroIso M).inv ≫ (M ◁ stdSimplex.δ 0)) ≫ (M ◁ (horn₂₀.ι₀₁ ≫ Λ[2, 0].ι)) ≫ ΦM := by
          have h01 : horn₂₀.ι₀₁ ≫ Λ[2, 0].ι = stdSimplex.δ (2 : Fin 3) := horn.ι_ι _ _ _
          rw [← h01]; simp only [whiskerLeft_comp, Category.assoc]
      _ = ι₁ ≫ (M ◁ horn₂₀.ι₀₁) ≫ (M ◁ Λ[2, 0].ι) ≫ ΦM := by
          rw [← whiskerLeft_δ_zero_eq_ι₁]; simp only [whiskerLeft_comp, Category.assoc]
      _ = ι₁ ≫ H := by
          rw [hΦM]; dsimp [u20M]
          change ι₁ ≫ (MonoidalCategory.tensorLeft M).map horn₂₀.ι₀₁ ≫
            po20.desc H H₂ hw20M = ι₁ ≫ H
          rw [po20.inl_desc]
      _ = 𝟙 M := hH1
  have hKM1 : ι₁ ≫ KM = uM := by
    have hd : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :=
      (stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2)) (by decide)).symm
    calc ι₁ ≫ KM
        = ((prodStdZeroIso M).inv ≫ (M ◁ (stdSimplex.δ 0 ≫ stdSimplex.δ 0))) ≫ ΦM := by
          rw [← whiskerLeft_δ_zero_eq_ι₁]; dsimp [KM]; simp only [whiskerLeft_comp, Category.assoc]
      _ = ((prodStdZeroIso M).inv ≫ (M ◁ (stdSimplex.δ 0 ≫ stdSimplex.δ 1))) ≫ ΦM := by rw [hd]
      _ = ((prodStdZeroIso M).inv ≫ (M ◁ stdSimplex.δ 0)) ≫ (M ◁ (horn₂₀.ι₀₂ ≫ Λ[2, 0].ι)) ≫ ΦM := by
          have h02 : horn₂₀.ι₀₂ ≫ Λ[2, 0].ι = stdSimplex.δ (1 : Fin 3) := horn.ι_ι _ _ _
          rw [← h02]; simp only [whiskerLeft_comp, Category.assoc]
      _ = ι₁ ≫ (M ◁ horn₂₀.ι₀₂) ≫ (M ◁ Λ[2, 0].ι) ≫ ΦM := by
          rw [← whiskerLeft_δ_zero_eq_ι₁]; simp only [whiskerLeft_comp, Category.assoc]
      _ = ι₁ ≫ H₂ := by
          rw [hΦM]; dsimp [u20M]
          change ι₁ ≫ (MonoidalCategory.tensorLeft M).map horn₂₀.ι₀₂ ≫
            po20.desc H H₂ hw20M = ι₁ ≫ H₂
          rw [po20.inr_desc]
      _ = uM := by simp [H₂, ι₁_comp_assoc, hH1]
  have hKMq : KM ≫ q = fst M Δ[1] ≫ q := by
    calc KM ≫ q = (M ◁ (stdSimplex.δ 0 ≫ σ1)) ≫ (q ▷ Δ[1]) ≫ simplexContract0 n := by
          dsimp [KM]; rw [Category.assoc, hΦMq, ← whiskerLeft_comp_assoc]
      _ = (M ◁ (SSet.stdSimplex : CosimplicialObject SSet.{0}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) ≫
            (M ◁ stdSimplex.δ 0) ≫ (q ▷ Δ[1]) ≫ simplexContract0 n := by
          rw [hσ1_0, whiskerLeft_comp_assoc]
      _ = fst M Δ[1] ≫ ι₁ ≫ (q ▷ Δ[1]) ≫ simplexContract0 n := by
          have hfst : (M ◁ (SSet.stdSimplex : CosimplicialObject SSet.{0}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) ≫
              (M ◁ stdSimplex.δ 0) = fst M Δ[1] ≫ ι₁ := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [ι₁_fst]
            · ext m ⟨a, t⟩
              apply stdSimplex.objEquiv.injective
              apply SimplexCategory.Hom.ext
              apply OrderHom.ext
              funext k
              rfl
          rw [reassoc_of% hfst]
      _ = fst M Δ[1] ≫ q := by simp [ι₁_comp_assoc, simplexContract0_ι₁]
  haveI : IsIso uM := minimal_endomorphism_iso q hq uM huM_q KM hKM0 hKM1 hKMq
  have hg0_left : (inv uM ≫ sM) ≫ g0 = 𝟙 M := by
    calc (inv uM ≫ sM) ≫ g0 = inv uM ≫ uM := by rw [Category.assoc]
      _ = 𝟙 M := IsIso.inv_hom_id uM
  have hg0_right : g0 ≫ (inv uM ≫ sM) = 𝟙 (F0 ⊗ Δ[n]) := by
    have hinv_sM : inv uM ≫ sM = sM := by
      calc inv uM ≫ sM = inv uM ≫ sM ≫ (g0 ≫ sM) := by rw [hg0_sM, Category.comp_id]
        _ = (inv uM ≫ (sM ≫ g0)) ≫ sM := by simp only [Category.assoc]
        _ = (inv uM ≫ uM) ≫ sM := rfl
        _ = sM := by simp
    rw [hinv_sM, hg0_sM]
  let g0_iso : F0 ⊗ Δ[n] ≅ M := ⟨g0, inv uM ≫ sM, hg0_right, hg0_left⟩
  let iso0 : F0 ⊗ Δ[n] ≅ M := (tensorIso (asIso φF) (Iso.refl Δ[n])) ≪≫ g0_iso
  have hiso0_q_prf : iso0.hom ≫ q = snd F0 Δ[n] := by
    dsimp [iso0, g0_iso]
    simp [Category.assoc, hg0_q]
  have hiso0_Sb_prf :
      (F0 ◁ (stdSimplex.face ({0} : Finset (Fin (n + 1)))).ι) ≫ iso0.hom =
      fst F0 _ ≫ F0_sub.ι := by
    dsimp [iso0, g0_iso]
    calc (F0 ◁ S0.ι) ≫ (φF ▷ Δ[n]) ≫ g0
        = (φF ▷ (S0 : SSet.{0})) ≫ (F0 ◁ S0.ι) ≫ g0 := by rw [← whisker_exchange_assoc]
      _ = (φF ▷ (S0 : SSet.{0})) ≫ fst F0 (S0 : SSet.{0}) ≫ inv φF ≫ F0_sub.ι := by rw [hg0_S0]
      _ = fst F0 (S0 : SSet.{0}) ≫ (φF ≫ inv φF) ≫ F0_sub.ι := by simp [Category.assoc]
      _ = fst F0 (S0 : SSet.{0}) ≫ F0_sub.ι := by simp
  exact ⟨iso0, hiso0_q_prf, hiso0_Sb_prf⟩

lemma minimal_trivial_over_simplex {n : ℕ} {M : SSet.{0}} (q : M ⟶ Δ[n])
    [Fibration q] (hq : Minimal q) (v : Fin (n + 1)) :
    let Fv_sub : M.Subcomplex := (stdSimplex.face ({v} : Finset (Fin (n + 1)))).preimage q
    let Fv : SSet.{0} := (Fv_sub : SSet.{0})
    ∃ (iso : Fv ⊗ Δ[n] ≅ M), iso.hom ≫ q = snd Fv Δ[n] ∧
      (Fv ◁ (stdSimplex.face ({v} : Finset (Fin (n + 1)))).ι) ≫ iso.hom = fst Fv _ ≫ Fv_sub.ι := by
  let S0 : (Δ[n] : SSet.{0}).Subcomplex := stdSimplex.face ({0} : Finset (Fin (n + 1)))
  let F0_sub : M.Subcomplex := S0.preimage q
  let F0 : SSet.{0} := (F0_sub : SSet.{0})
  obtain ⟨iso0_raw, hiso0_q_raw, _⟩ := minimal_trivial_over_zero q hq
  let iso0 : F0 ⊗ Δ[n] ≅ M := iso0_raw
  have hiso0_q : iso0.hom ≫ q = snd F0 Δ[n] := hiso0_q_raw
  have hpb_snd : iso0.inv ≫ snd F0 Δ[n] = q := by
    rw [← hiso0_q, Iso.inv_hom_id_assoc]
  let Sv : (Δ[n] : SSet.{0}).Subcomplex := stdSimplex.face ({v} : Finset (Fin (n + 1)))
  let Fv_sub : M.Subcomplex := Sv.preimage q
  let Fv : SSet.{0} := (Fv_sub : SSet.{0})
  let constV : (m : SimplexCategoryᵒᵖ) → Δ[n].obj m := fun _ => stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk ⟨fun _ => v, fun _ _ _ => le_rfl⟩)
  have hconstV_nat : ∀ {m m' : SimplexCategoryᵒᵖ} (f : m ⟶ m'), Δ[n].map f (constV m) = constV m' := by
    intro m m' f
    apply stdSimplex.objEquiv.injective
    ext a
    rfl
  let ev : F0 ≅ Fv :=
    { hom :=
        { app := fun m => TypeCat.ofHom (fun (x0 : F0.obj m) =>
            ⟨iso0.hom.app m ((x0, constV m) : (F0 ⊗ Δ[n]).obj m), by
            change q.app m (iso0.hom.app m ((x0, constV m) : (F0 ⊗ Δ[n]).obj m)) ∈ Sv.obj m
            have hpt := ConcreteCategory.congr_hom (congr_app hiso0_q m) ((x0, constV m) : (F0 ⊗ Δ[n]).obj m)
            change (iso0.hom ≫ q).app m ((x0, constV m) : (F0 ⊗ Δ[n]).obj m) ∈ Sv.obj m
            rw [hpt]
            rw [mem_face_obj_iff]
            intro a
            exact Finset.mem_singleton_self v⟩)
          naturality := fun {m m'} f => by
            ext x0
            apply Subtype.ext
            have hn := ConcreteCategory.congr_hom (iso0.hom.naturality f) ((x0, constV m) : (F0 ⊗ Δ[n]).obj m)
            change iso0.hom.app m' ((F0.map f x0, Δ[n].map f (constV m)) : (F0 ⊗ Δ[n]).obj m') =
              M.map f (iso0.hom.app m ((x0, constV m) : (F0 ⊗ Δ[n]).obj m)) at hn
            rw [hconstV_nat f] at hn
            exact hn }
      inv :=
        { app := fun m => TypeCat.ofHom (fun (yv : Fv.obj m) => (iso0.inv.app m yv.1).1)
          naturality := fun {m m'} f => by
            ext yv
            have hn := ConcreteCategory.congr_hom (iso0.inv.naturality f) yv.1
            exact congr_arg Prod.fst hn }
      hom_inv_id := by
        ext m x0
        have heq := ConcreteCategory.congr_hom (congr_app iso0.hom_inv_id m) ((x0, constV m) : (F0 ⊗ Δ[n]).obj m)
        exact congr_arg Prod.fst heq
      inv_hom_id := by
        ext m yv
        apply Subtype.ext
        have hqinv : (iso0.inv.app m yv.1).2 = constV m := by
          have hsnd := ConcreteCategory.congr_hom (congr_app hpb_snd m) yv.1
          change (iso0.inv.app m yv.1).2 = q.app m yv.1 at hsnd
          have hy_mem : q.app m yv.1 ∈ Sv.obj m := yv.2
          rw [mem_face_obj_iff] at hy_mem
          rw [hsnd]
          apply stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext
          apply OrderHom.ext
          funext a
          exact Finset.mem_singleton.mp (hy_mem a)
        have heq := ConcreteCategory.congr_hom (congr_app iso0.inv_hom_id m) yv.1
        calc iso0.hom.app m (((iso0.inv.app m yv.1).1, constV m) : (F0 ⊗ Δ[n]).obj m)
            = iso0.hom.app m (iso0.inv.app m yv.1) := by rw [← hqinv]; rfl
          _ = yv.1 := heq }
  refine ⟨(tensorIso ev.symm (Iso.refl Δ[n])) ≪≫ iso0, by simp [Category.assoc, hiso0_q], ?_⟩
  ext m ⟨yv, t⟩
  have ht : t.1 = constV m := by
    have hmem := t.2
    rw [mem_face_obj_iff] at hmem
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext a
    exact Finset.mem_singleton.mp (hmem a)
  change iso0.hom.app m (((iso0.inv.app m yv.1).1, t.1) : (F0 ⊗ Δ[n]).obj m) = yv.1
  have hqinv : (iso0.inv.app m yv.1).2 = constV m := by
    have hsnd := ConcreteCategory.congr_hom (congr_app hpb_snd m) yv.1
    change (iso0.inv.app m yv.1).2 = q.app m yv.1 at hsnd
    have hy_mem : q.app m yv.1 ∈ Sv.obj m := yv.2
    rw [mem_face_obj_iff] at hy_mem
    rw [hsnd]
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext a
    exact Finset.mem_singleton.mp (hy_mem a)
  calc iso0.hom.app m (((iso0.inv.app m yv.1).1, t.1) : (F0 ⊗ Δ[n]).obj m)
      = iso0.hom.app m (iso0.inv.app m yv.1) := by rw [ht, ← hqinv]; rfl
    _ = yv.1 := ConcreteCategory.congr_hom (congr_app iso0.inv_hom_id m) yv.1

lemma endomorphism_iso_of_eq_on_anodyne {M B : SSet.{0}} (q : M ⟶ B) [Fibration q] (hq : Minimal q)
    {A : M.Subcomplex} (hA : anodyneExtensions.{0} A.ι) (θ : M ⟶ M)
    (hθq : θ ≫ q = q) (hθA : A.ι ≫ θ = A.ι) : IsIso θ := by
  let u_bd : M ⊗ (boundary.{0} 1 : SSet.{0}) ⟶ M := boundary1Desc (𝟙 M) θ
  let u_A : (A : SSet.{0}) ⊗ Δ[1] ⟶ M := fst _ _ ≫ A.ι
  have hprod_nat : ∀ {X Y : SSet.{0}} (f : X ⟶ Y),
      (prodStdZeroIso X).inv ≫ (f ▷ Δ[0]) = f ≫ (prodStdZeroIso Y).inv := by
    intro X Y f
    apply CartesianMonoidalCategory.hom_ext
    · simp [prodStdZeroIso]
    · exact hom_Δ0_eq _ _
  have hw : (A.ι ▷ (boundary.{0} 1 : SSet.{0})) ≫ u_bd =
      ((A : SSet.{0}) ◁ (boundary.{0} 1).ι) ≫ u_A := by
    apply boundary1_hom_ext
    · rw [← cancel_epi (prodStdZeroIso (A : SSet.{0})).inv]
      calc (prodStdZeroIso (A : SSet.{0})).inv ≫ ((A : SSet.{0}) ◁ boundary.ι.{0} 1) ≫
            (A.ι ▷ _) ≫ u_bd
          = (prodStdZeroIso (A : SSet.{0})).inv ≫
              (((A : SSet.{0}) ◁ boundary.ι.{0} 1) ≫ (A.ι ▷ _)) ≫ u_bd := by
            simp only [Category.assoc]
        _ = ((prodStdZeroIso (A : SSet.{0})).inv ≫ (A.ι ▷ Δ[0])) ≫
              (M ◁ boundary.ι.{0} 1) ≫ u_bd := by
            rw [whisker_exchange, Category.assoc, Category.assoc]
        _ = A.ι ≫ (prodStdZeroIso M).inv ≫ (M ◁ boundary.ι.{0} 1) ≫ u_bd := by
            rw [hprod_nat A.ι, Category.assoc]
        _ = A.ι := by dsimp [u_bd]; rw [boundary1Desc_zero, Category.comp_id]
        _ = (prodStdZeroIso (A : SSet.{0})).inv ≫ ((A : SSet.{0}) ◁ stdSimplex.δ 1) ≫ u_A := by
            dsimp [u_A]; rw [whiskerLeft_δ_one_eq_ι₀_assoc, ι₀_fst_assoc]
        _ = (prodStdZeroIso (A : SSet.{0})).inv ≫
              (((A : SSet.{0}) ◁ boundary.ι.{0} 1) ≫ ((A : SSet.{0}) ◁ (boundary.{0} 1).ι)) ≫
              u_A := by
            rw [← whiskerLeft_comp, boundary.ι_ι]
        _ = (prodStdZeroIso (A : SSet.{0})).inv ≫ ((A : SSet.{0}) ◁ boundary.ι.{0} 1) ≫
              ((A : SSet.{0}) ◁ (boundary.{0} 1).ι) ≫ u_A := by
            rw [Category.assoc]
    · rw [← cancel_epi (prodStdZeroIso (A : SSet.{0})).inv]
      calc (prodStdZeroIso (A : SSet.{0})).inv ≫ ((A : SSet.{0}) ◁ boundary.ι.{0} 0) ≫
            (A.ι ▷ _) ≫ u_bd
          = (prodStdZeroIso (A : SSet.{0})).inv ≫
              (((A : SSet.{0}) ◁ boundary.ι.{0} 0) ≫ (A.ι ▷ _)) ≫ u_bd := by
            simp only [Category.assoc]
        _ = ((prodStdZeroIso (A : SSet.{0})).inv ≫ (A.ι ▷ Δ[0])) ≫
              (M ◁ boundary.ι.{0} 0) ≫ u_bd := by
            rw [whisker_exchange, Category.assoc, Category.assoc]
        _ = A.ι ≫ (prodStdZeroIso M).inv ≫ (M ◁ boundary.ι.{0} 0) ≫ u_bd := by
            rw [hprod_nat A.ι, Category.assoc]
        _ = A.ι ≫ θ := by dsimp [u_bd]; rw [boundary1Desc_one]
        _ = A.ι := hθA
        _ = (prodStdZeroIso (A : SSet.{0})).inv ≫ ((A : SSet.{0}) ◁ stdSimplex.δ 0) ≫ u_A := by
            dsimp [u_A]; rw [whiskerLeft_δ_zero_eq_ι₁_assoc, ι₁_fst_assoc]
        _ = (prodStdZeroIso (A : SSet.{0})).inv ≫
              (((A : SSet.{0}) ◁ boundary.ι.{0} 0) ≫ ((A : SSet.{0}) ◁ (boundary.{0} 1).ι)) ≫
              u_A := by
            rw [← whiskerLeft_comp, boundary.ι_ι]
        _ = (prodStdZeroIso (A : SSet.{0})).inv ≫ ((A : SSet.{0}) ◁ boundary.ι.{0} 0) ≫
              ((A : SSet.{0}) ◁ (boundary.{0} 1).ι) ≫ u_A := by
            rw [Category.assoc]
  let u_union : (A.unionProd (boundary.{0} 1) : SSet.{0}) ⟶ M :=
    (Subcomplex.unionProd.isPushout A (boundary 1)).desc u_bd u_A hw
  obtain ⟨H, hH_union, hHq⟩ := lift_of_anodyne (A.unionProd (boundary 1)).ι
    (anodyneExtensions_unionProd_ι' A (boundary 1) hA) q u_union (fst _ _ ≫ q) (by
      apply (Subcomplex.unionProd.isPushout A (boundary 1)).hom_ext
      · rw [(Subcomplex.unionProd.isPushout _ _).inl_desc_assoc]
        apply boundary1_hom_ext
        · rw [← cancel_epi (prodStdZeroIso M).inv]
          calc (prodStdZeroIso M).inv ≫ (M ◁ boundary.ι.{0} 1) ≫ u_bd ≫ q
              = ((prodStdZeroIso M).inv ≫ (M ◁ boundary.ι.{0} 1) ≫ u_bd) ≫ q := by
                simp only [Category.assoc]
            _ = q := by dsimp [u_bd]; rw [boundary1Desc_zero, Category.id_comp]
            _ = (prodStdZeroIso M).inv ≫ (M ◁ stdSimplex.δ 1) ≫ fst _ _ ≫ q := by
                rw [whiskerLeft_δ_one_eq_ι₀_assoc, ι₀_fst_assoc]
            _ = (prodStdZeroIso M).inv ≫
                  ((M ◁ boundary.ι.{0} 1) ≫ (M ◁ (boundary.{0} 1).ι)) ≫ fst _ _ ≫ q := by
                rw [← whiskerLeft_comp, boundary.ι_ι]
            _ = (prodStdZeroIso M).inv ≫ (M ◁ boundary.ι.{0} 1) ≫
                  (M ◁ (boundary 1).ι) ≫ fst _ _ ≫ q := by
                rw [Category.assoc]
        · rw [← cancel_epi (prodStdZeroIso M).inv]
          calc (prodStdZeroIso M).inv ≫ (M ◁ boundary.ι.{0} 0) ≫ u_bd ≫ q
              = ((prodStdZeroIso M).inv ≫ (M ◁ boundary.ι.{0} 0) ≫ u_bd) ≫ q := by
                simp only [Category.assoc]
            _ = θ ≫ q := by dsimp [u_bd]; rw [boundary1Desc_one]
            _ = q := hθq
            _ = (prodStdZeroIso M).inv ≫ (M ◁ stdSimplex.δ 0) ≫ fst _ _ ≫ q := by
                rw [whiskerLeft_δ_zero_eq_ι₁_assoc, ι₁_fst_assoc]
            _ = (prodStdZeroIso M).inv ≫
                  ((M ◁ boundary.ι.{0} 0) ≫ (M ◁ (boundary.{0} 1).ι)) ≫ fst _ _ ≫ q := by
                rw [← whiskerLeft_comp, boundary.ι_ι]
            _ = (prodStdZeroIso M).inv ≫ (M ◁ boundary.ι.{0} 0) ≫
                  (M ◁ (boundary 1).ι) ≫ fst _ _ ≫ q := by
                rw [Category.assoc]
      · rw [(Subcomplex.unionProd.isPushout _ _).inr_desc_assoc]
        calc u_A ≫ q = ((A.ι ▷ Δ[1]) ≫ fst M Δ[1]) ≫ q := by
              dsimp [u_A]; rw [whiskerRight_fst, Category.assoc]
          _ = Subcomplex.unionProd.ι₂ A (boundary 1) ≫ (A.unionProd (boundary 1)).ι ≫ fst M Δ[1] ≫ q := by
              simp [Category.assoc])
  have hH_bd : (M ◁ (boundary 1).ι) ≫ H = u_bd := by
    calc (M ◁ (boundary 1).ι) ≫ H
        = Subcomplex.unionProd.ι₁ A (boundary 1) ≫ (A.unionProd (boundary 1)).ι ≫ H := by simp
      _ = Subcomplex.unionProd.ι₁ A (boundary 1) ≫ u_union := by rw [hH_union]
      _ = u_bd := (Subcomplex.unionProd.isPushout _ _).inl_desc _ _ _
  have hH0 : ι₀ ≫ H = 𝟙 M := by
    calc ι₀ ≫ H
        = (prodStdZeroIso M).inv ≫ (M ◁ boundary.ι.{0} 1) ≫ (M ◁ (boundary 1).ι) ≫ H := by
          rw [← whiskerLeft_δ_one_eq_ι₀]; simp only [whiskerLeft_comp, Category.assoc]; rfl
      _ = (prodStdZeroIso M).inv ≫ (M ◁ boundary.ι.{0} 1) ≫ u_bd := by rw [hH_bd]
      _ = 𝟙 M := by dsimp [u_bd]; exact boundary1Desc_zero _ _
  have hH1 : ι₁ ≫ H = θ := by
    calc ι₁ ≫ H
        = (prodStdZeroIso M).inv ≫ (M ◁ boundary.ι.{0} 0) ≫ (M ◁ (boundary 1).ι) ≫ H := by
          rw [← whiskerLeft_δ_zero_eq_ι₁]; simp only [whiskerLeft_comp, Category.assoc]; rfl
      _ = (prodStdZeroIso M).inv ≫ (M ◁ boundary.ι.{0} 0) ≫ u_bd := by rw [hH_bd]
      _ = θ := by dsimp [u_bd]; exact boundary1Desc_one _ _
  exact minimal_endomorphism_iso q hq θ hθq H hH0 hH1 hHq

lemma minimal_trivial_over_horn {n : ℕ} (b : Fin (n + 2)) {M : SSet.{0}}
    (q : M ⟶ (horn.{0} (n + 1) b : SSet.{0})) [Fibration q] (hq : Minimal q) :
    ∃ (F : SSet.{0}) (iso : F ⊗ (horn.{0} (n + 1) b : SSet.{0}) ≅ M),
      iso.hom ≫ q = snd F _ ∧ KanComplex F ∧ Minimal (terminal.from F) := by
  let H : (Δ[n + 1] : SSet.{0}).Subcomplex := horn.{0} (n + 1) b
  let Sb : (Δ[n + 1] : SSet.{0}).Subcomplex := stdSimplex.face ({b} : Finset (Fin (n + 2)))
  have hSb_le_face : ∀ c : Fin (n + 2), c ≠ b →
      Sb ≤ stdSimplex.face ({c}ᶜ : Finset (Fin (n + 2))) := by
    intro c hcb d x hx
    dsimp [Sb] at hx
    rw [mem_face_obj_iff] at hx ⊢
    intro a
    simp only [Finset.mem_compl, Finset.mem_singleton]
    intro hc
    exact hcb (hc.symm.trans (Finset.mem_singleton.mp (hx a)))
  have hface_le_H : ∀ c : Fin (n + 2), c ≠ b →
      stdSimplex.face ({c}ᶜ : Finset (Fin (n + 2))) ≤ H := by
    intro c hcb d x hx
    dsimp [H]
    rw [← faceUnion_eq_horn b]
    simp only [faceUnion, Subfunctor.iSup_obj, Set.mem_iUnion, Finset.mem_compl, Finset.mem_singleton]
    exact ⟨c, hcb, hx⟩
  have hSb_le_H : Sb ≤ H := by
    obtain ⟨c, hcb⟩ := exists_ne b
    exact le_trans (hSb_le_face c hcb) (hface_le_H c hcb)
  let Sb_in_H : (H : SSet.{0}).Subcomplex := Sb.preimage H.ι
  let F_sub : M.Subcomplex := Sb_in_H.preimage q
  let F : SSet.{0} := (F_sub : SSet.{0})
  have hSb_iso : (Sb_in_H : SSet.{0}) ≅ (Sb : SSet.{0}) :=
    { hom := Subcomplex.lift (Sb_in_H.ι ≫ H.ι) (by intro d _ ⟨x, hx⟩; rw [← hx]; exact x.2)
      inv := Sb_in_H.lift (Subcomplex.homOfLE hSb_le_H) (by
        intro d _ ⟨x, hx⟩; rw [← hx]; exact x.2)
      hom_inv_id := by rw [← cancel_mono Sb_in_H.ι, ← cancel_mono H.ι]; rfl
      inv_hom_id := by rw [← cancel_mono Sb.ι]; rfl }
  let eSb : (Sb_in_H : SSet.{0}) ≅ Δ[0] := hSb_iso ≪≫ (stdSimplex.faceSingletonIso b).symm
  haveI : Fibration (Sb_in_H.fromPreimage q) := fibration_of_preimage Sb_in_H q
  have hmin_F_sub : Minimal (Sb_in_H.fromPreimage q) := minimal_isPullback (preimage_isPullback Sb_in_H q) hq
  have hF_kan : KanComplex F := by
    have hF_fib : Fibration (terminal.from F) := by
      rw [HomotopicalAlgebra.fibration_iff]
      intro A B i hi
      exact ⟨fun {u v} sq => by
        obtain ⟨l, hl1, _⟩ := lift_of_anodyne i (le_llp_rlp _ _ hi) (Sb_in_H.fromPreimage q)
          u (toΔ0 B ≫ eSb.inv) (by
            rw [← Category.assoc, ← cancel_mono eSb.hom, Category.assoc, Category.assoc,
              Iso.inv_hom_id, Category.comp_id]
            exact hom_Δ0_eq _ _)
        exact ⟨⟨{ l := l, fac_left := hl1, fac_right := terminalIsTerminal.hom_ext _ _ }⟩⟩⟩
    exact ⟨hF_fib.mem⟩
  have hF_min : Minimal (terminal.from F) := by
    intro m x y hxy
    apply hmin_F_sub m x y
    rcases hxy with ⟨_, hbd, K, hK0, hK1, hKbd, _⟩
    exact ⟨by rw [← cancel_mono eSb.hom]; exact hom_Δ0_eq _ _, hbd, K, hK0, hK1, hKbd, by
      rw [← cancel_mono eSb.hom]; exact hom_Δ0_eq _ _⟩
  let MU (U : (Δ[n + 1] : SSet.{0}).Subcomplex) : M.Subcomplex := (U.preimage H.ι).preimage q
  let qU (U : (Δ[n + 1] : SSet.{0}).Subcomplex) : (MU U : SSet.{0}) ⟶ (U : SSet.{0}) :=
    U.lift ((MU U).ι ≫ q ≫ H.ι) (fun _ _ ⟨x, hx⟩ => hx ▸ x.2)
  have hqU_ι : ∀ U, qU U ≫ U.ι = (MU U).ι ≫ q ≫ H.ι := fun U => Subcomplex.lift_ι _ _
  have hMU_mono : ∀ {U₁ U₂ : (Δ[n + 1] : SSet.{0}).Subcomplex}, U₁ ≤ U₂ → MU U₁ ≤ MU U₂ :=
    fun hU _ _ hx => hU _ hx
  have hqU_nat : ∀ {U₁ U₂ : (Δ[n + 1] : SSet.{0}).Subcomplex} (hU : U₁ ≤ U₂),
      Subcomplex.homOfLE (hMU_mono hU) ≫ qU U₂ = qU U₁ ≫ Subcomplex.homOfLE hU := by
    intro U₁ U₂ hU
    rw [← cancel_mono U₂.ι, Category.assoc, hqU_ι, Category.assoc, Subcomplex.homOfLE_ι,
      hqU_ι, Subcomplex.homOfLE_ι_assoc]
  have hpb_U : ∀ {U₁ U₂ : (Δ[n + 1] : SSet.{0}).Subcomplex} (hU : U₁ ≤ U₂),
      IsPullback (Subcomplex.homOfLE (hMU_mono hU)) (qU U₁) (qU U₂) (Subcomplex.homOfLE hU) := by
    intro U₁ U₂ hU
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (hqU_nat hU)
      (fun s => (MU U₁).lift (s.fst ≫ (MU U₂).ι) (fun m _ ⟨z, hz⟩ => by
        rw [← hz]
        change ((MU U₂).ι ≫ q ≫ H.ι).app m (s.fst.app m z) ∈ U₁.obj m
        rw [← hqU_ι U₂, NatTrans.comp_app, ConcreteCategory.comp_apply,
          ← ConcreteCategory.comp_apply (s.fst.app m) _, ← NatTrans.comp_app, s.condition]
        exact (s.snd.app m z).2))
      (fun s => by rw [← cancel_mono (MU U₂).ι, Category.assoc]; rfl)
      (fun s => by
        rw [← cancel_mono U₁.ι, Category.assoc, hqU_ι U₁]
        calc ((MU U₁).lift (s.fst ≫ (MU U₂).ι) (fun m _ ⟨z, hz⟩ => by
              rw [← hz]
              change ((MU U₂).ι ≫ q ≫ H.ι).app m (s.fst.app m z) ∈ U₁.obj m
              rw [← hqU_ι U₂, NatTrans.comp_app, ConcreteCategory.comp_apply,
                ← ConcreteCategory.comp_apply (s.fst.app m) _, ← NatTrans.comp_app, s.condition]
              exact (s.snd.app m z).2) ≫ (MU U₁).ι) ≫ q ≫ H.ι
            = s.fst ≫ (MU U₂).ι ≫ q ≫ H.ι := rfl
          _ = s.fst ≫ qU U₂ ≫ U₂.ι := by rw [hqU_ι U₂]
          _ = s.snd ≫ Subcomplex.homOfLE hU ≫ U₂.ι := by rw [reassoc_of% s.condition]
          _ = s.snd ≫ U₁.ι := rfl)
      (fun s m hm _ => by
        rw [← cancel_mono (MU U₁).ι]
        calc m ≫ (MU U₁).ι
            = (m ≫ Subcomplex.homOfLE (hMU_mono hU)) ≫ (MU U₂).ι := rfl
          _ = s.fst ≫ (MU U₂).ι := by rw [hm]
          _ = (MU U₁).lift (s.fst ≫ (MU U₂).ι) _ ≫ (MU U₁).ι := rfl))
  have hfib_U : ∀ {U : (Δ[n + 1] : SSet.{0}).Subcomplex} (hU : U ≤ H),
      Fibration (qU U) := by
    intro U hU
    rw [HomotopicalAlgebra.fibration_iff]
    intro A' B' i hi
    exact ⟨fun {u v} sq => by
      let vH : B' ⟶ (H : SSet.{0}) := v ≫ Subcomplex.homOfLE hU
      have hsq_H : u ≫ (MU U).ι ≫ q = i ≫ vH := by
        rw [← cancel_mono H.ι, Category.assoc, Category.assoc, Category.assoc, ← hqU_ι, reassoc_of% sq.w]
        dsimp [vH]; rw [Category.assoc, Subcomplex.homOfLE_ι]
      obtain ⟨l, hl1, hl2⟩ := lift_of_anodyne i (le_llp_rlp _ _ hi) q (u ≫ (MU U).ι) vH hsq_H
      exact ⟨⟨{
        l := (MU U).lift l (fun m _ ⟨x, hx⟩ => by
          rw [← hx]
          change H.ι.app m (q.app m (l.app m x)) ∈ U.obj m
          rw [← ConcreteCategory.comp_apply (l.app m) (q.app m), ← NatTrans.comp_app, hl2]
          exact (v.app m x).2)
        fac_left := by rw [← cancel_mono (MU U).ι, Category.assoc]; exact hl1
        fac_right := by
          rw [← cancel_mono U.ι, Category.assoc, hqU_ι, ← Category.assoc]
          change (l ≫ q) ≫ H.ι = (v ≫ U.ι)
          rw [hl2]
          dsimp [vH]; rw [Category.assoc, Subcomplex.homOfLE_ι] }⟩⟩⟩
  have hmin_U : ∀ {U : (Δ[n + 1] : SSet.{0}).Subcomplex} (hU : U ≤ H),
      Minimal (qU U) := by
    intro U hU m x y hxy
    rcases hxy with ⟨hq_eq, hbd, L, hL0, hL1, hLbd, hLp⟩
    have hx_eq : SSet.yonedaEquiv.symm ((MU U).ι.app _ x) = SSet.yonedaEquiv.symm x ≫ (MU U).ι :=
      yonedaEquiv_symm_comp' x (MU U).ι
    have hy_eq : SSet.yonedaEquiv.symm ((MU U).ι.app _ y) = SSet.yonedaEquiv.symm y ≫ (MU U).ι :=
      yonedaEquiv_symm_comp' y (MU U).ι
    have hq_M : SSet.yonedaEquiv.symm ((MU U).ι.app _ x) ≫ q = SSet.yonedaEquiv.symm ((MU U).ι.app _ y) ≫ q := by
      rw [← cancel_mono H.ι]
      calc (SSet.yonedaEquiv.symm ((MU U).ι.app _ x) ≫ q) ≫ H.ι
          = SSet.yonedaEquiv.symm x ≫ qU U ≫ U.ι := by
            rw [hx_eq, Category.assoc, Category.assoc, hqU_ι]
        _ = (SSet.yonedaEquiv.symm y ≫ qU U) ≫ U.ι := by
            rw [← Category.assoc _ _ U.ι, hq_eq, Category.assoc]
        _ = SSet.yonedaEquiv.symm y ≫ (MU U).ι ≫ q ≫ H.ι := by
            rw [Category.assoc, hqU_ι]
        _ = (SSet.yonedaEquiv.symm ((MU U).ι.app _ y) ≫ q) ≫ H.ι := by
            rw [hy_eq, Category.assoc, Category.assoc]
    have hLp_M : (L ≫ (MU U).ι) ≫ q = fst _ _ ≫ SSet.yonedaEquiv.symm ((MU U).ι.app _ x) ≫ q := by
      rw [← cancel_mono H.ι]
      calc ((L ≫ (MU U).ι) ≫ q) ≫ H.ι
          = (L ≫ qU U) ≫ U.ι := by
            rw [Category.assoc, Category.assoc, Category.assoc, ← hqU_ι, ← Category.assoc]
        _ = (fst _ _ ≫ SSet.yonedaEquiv.symm x ≫ qU U) ≫ U.ι := by rw [hLp]
        _ = fst _ _ ≫ SSet.yonedaEquiv.symm x ≫ (MU U).ι ≫ q ≫ H.ι := by
            simp only [Category.assoc, hqU_ι]
        _ = (fst _ _ ≫ SSet.yonedaEquiv.symm ((MU U).ι.app _ x) ≫ q) ≫ H.ι := by
            rw [hx_eq]; simp only [Category.assoc]
    have hxy_M := hq m ((MU U).ι.app _ x) ((MU U).ι.app _ y) ⟨hq_M,
      by rw [hx_eq, hy_eq, ← Category.assoc, ← Category.assoc]; exact congr_arg (· ≫ (MU U).ι) hbd,
      L ≫ (MU U).ι,
      by rw [← Category.assoc, hL0, hx_eq],
      by rw [← Category.assoc, hL1, hy_eq],
      by rw [← Category.assoc (∂Δ[m].ι ▷ Δ[1]), hLbd, Category.assoc, Category.assoc, hx_eq],
      hLp_M⟩
    exact Subtype.ext hxy_M
  have hclaim : ∀ k : ℕ, ∀ (S : Finset (Fin (n + 2))), S.card = k →
      (hS : S.Nonempty) → (hbS : b ∉ S) →
      ∃ (iso : F ⊗ (faceUnion (n + 1) S : SSet.{0}) ≅ (MU (faceUnion (n + 1) S) : SSet.{0})),
        iso.hom ≫ qU (faceUnion (n + 1) S) = snd F _ ∧
        (F ◁ Subcomplex.homOfLE (by
          obtain ⟨i, hi⟩ := hS
          have hib : i ≠ b := fun h => hbS (h ▸ hi)
          intro d x hx
          simp only [faceUnion, Subfunctor.iSup_obj, Set.mem_iUnion]
          exact ⟨i, hi, hSb_le_face i hib d hx⟩ : Sb ≤ faceUnion (n + 1) S)) ≫ iso.hom =
          fst F (Sb : SSet.{0}) ≫ Subcomplex.homOfLE (fun d x hx => by
            obtain ⟨i, hi⟩ := hS
            have hib : i ≠ b := fun h => hbS (h ▸ hi)
            dsimp [F_sub, Sb_in_H, MU] at hx ⊢
            change H.ι.app d (q.app d x) ∈ (faceUnion (n + 1) S).obj d
            change H.ι.app d (q.app d x) ∈ Sb.obj d at hx
            simp only [faceUnion, Subfunctor.iSup_obj, Set.mem_iUnion]
            exact ⟨i, hi, hSb_le_face i hib d hx⟩) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro S hk hS hbS
      have hcard_pos : 0 < S.card := Finset.card_pos.mpr hS
      by_cases hk1 : S.card = 1
      · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hk1
        have hcb : c ≠ b := fun h => hbS (h ▸ Finset.mem_singleton_self c)
        let A3 : (Δ[n + 1] : SSet.{0}).Subcomplex := stdSimplex.face ({c}ᶜ : Finset (Fin (n + 2)))
        have hA3_eq : faceUnion (n + 1) {c} = A3 := by
          ext d x; simp [faceUnion, A3, stdSimplex.face_obj]
        let eC : Δ[n] ≅ (A3 : SSet.{0}) := stdSimplex.faceSingletonComplIso.{0} c
        obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq hcb.symm
        let q3 : (MU A3 : SSet.{0}) ⟶ Δ[n] := qU A3 ≫ eC.inv
        haveI : Fibration (qU A3) := hfib_U (hface_le_H c hcb)
        haveI : Fibration q3 := by dsimp [q3]; infer_instance
        have hmin_A3 : Minimal (qU A3) := hmin_U (hface_le_H c hcb)
        have hmin3 : Minimal q3 := by
          intro m x y hxy
          apply hmin_A3 m x y
          rcases hxy with ⟨hq3, hbd, L, hL0, hL1, hLbd, hLp⟩
          exact ⟨by dsimp [q3] at hq3; rw [← cancel_mono eC.inv, Category.assoc, Category.assoc]; exact hq3,
            hbd, L, hL0, hL1, hLbd, by
            have := congr_arg (· ≫ eC.hom) hLp
            simpa [q3, Category.assoc] using this⟩
        obtain ⟨iso_simp, hiso_q, hiso_Sb⟩ := minimal_trivial_over_simplex q3 hmin3 b'
        let Sb' : (Δ[n] : SSet.{0}).Subcomplex := stdSimplex.face ({b'} : Finset (Fin (n + 1)))
        have hSb_pre : Sb.preimage (eC.hom ≫ A3.ι) = Sb' := by
          ext d x
          simp only [Subcomplex.preimage_obj, Set.mem_preimage, Sb, Sb', mem_face_obj_iff,
            Finset.mem_singleton]
          constructor
          · intro h a; apply Fin.succAbove_right_injective; rw [hb']; exact h a
          · intro h a; rw [← hb']; exact congr_arg c.succAbove (h a)
        let Fb' : SSet.{0} := ((Sb'.preimage q3 : (MU A3 : SSet.{0}).Subcomplex) : SSet.{0})
        let hF_iso_Fb' : F ≅ Fb' :=
          { hom := (Sb'.preimage q3).lift (Subcomplex.homOfLE (hMU_mono (hSb_le_face c hcb))) (by
              intro d _ ⟨x, hx⟩
              rw [← hx]
              have hx2 : H.ι.app d (q.app d x.1) ∈ Sb.obj d := x.2
              have hxA3 : x.1 ∈ (MU A3).obj d := hMU_mono (hSb_le_face c hcb) d hx2
              have hq_pt := ConcreteCategory.congr_hom (congr_app (hqU_ι A3) d) ⟨x.1, hxA3⟩
              have heq : A3.ι.app d (eC.hom.app d (q3.app d ⟨x.1, hxA3⟩)) = H.ι.app d (q.app d x.1) := by
                have := ConcreteCategory.congr_hom (congr_app eC.inv_hom_id d) ((qU A3).app d ⟨x.1, hxA3⟩)
                calc A3.ι.app d (eC.hom.app d (eC.inv.app d ((qU A3).app d ⟨x.1, hxA3⟩)))
                    = A3.ι.app d ((qU A3).app d ⟨x.1, hxA3⟩) := congr_arg (A3.ι.app d) this
                  _ = H.ι.app d (q.app d x.1) := hq_pt
              have hy : q3.app d ⟨x.1, hxA3⟩ ∈ (Sb.preimage (eC.hom ≫ A3.ι)).obj d := by
                change A3.ι.app d (eC.hom.app d (q3.app d ⟨x.1, hxA3⟩)) ∈ Sb.obj d
                rw [heq]
                exact hx2
              exact hSb_pre ▸ hy)
            inv := F_sub.lift ((Sb'.preimage q3).ι ≫ (MU A3).ι) (by
              intro d _ ⟨y, hy⟩
              rw [← hy]
              have hy2 : q3.app d y.1 ∈ Sb'.obj d := y.2
              have hy3 : q3.app d y.1 ∈ (Sb.preimage (eC.hom ≫ A3.ι)).obj d := hSb_pre.symm ▸ hy2
              have heq : A3.ι.app d (eC.hom.app d (q3.app d y.1)) = H.ι.app d (q.app d ((MU A3).ι.app d y.1)) := by
                have := ConcreteCategory.congr_hom (congr_app eC.inv_hom_id d) ((qU A3).app d y.1)
                calc A3.ι.app d (eC.hom.app d (eC.inv.app d ((qU A3).app d y.1)))
                    = A3.ι.app d ((qU A3).app d y.1) := congr_arg (A3.ι.app d) this
                  _ = H.ι.app d (q.app d ((MU A3).ι.app d y.1)) :=
                      ConcreteCategory.congr_hom (congr_app (hqU_ι A3) d) y.1
              change (H.ι.app d (q.app d ((MU A3).ι.app d y.1))) ∈ Sb.obj d
              rw [← heq]
              exact hy3)
            hom_inv_id := by rw [← cancel_mono F_sub.ι]; rfl
            inv_hom_id := by rw [← cancel_mono (Sb'.preimage q3).ι, ← cancel_mono (MU A3).ι]; rfl }
        let eU : (faceUnion (n + 1) {c} : SSet.{0}) ≅ (A3 : SSet.{0}) := Subcomplex.eqToIso hA3_eq
        let eMU : (MU A3 : SSet.{0}) ≅ (MU (faceUnion (n + 1) {c}) : SSet.{0}) :=
          Subcomplex.eqToIso (by rw [hA3_eq])
        let isoU : F ⊗ (faceUnion (n + 1) {c} : SSet.{0}) ≅ (MU (faceUnion (n + 1) {c}) : SSet.{0}) :=
          ((tensorIso hF_iso_Fb' (eU ≪≫ eC.symm)) ≪≫ iso_simp) ≪≫ eMU
        refine ⟨isoU, ?_, ?_⟩
        · have heq_q : eMU.hom ≫ qU (faceUnion (n + 1) {c}) = q3 ≫ eC.hom ≫ eU.inv := by
            rw [← cancel_mono (faceUnion (n + 1) {c}).ι, Category.assoc, Category.assoc, hqU_ι,
              Category.assoc, Category.assoc]
            simp [eU, eMU, q3, hqU_ι, ← Category.assoc]
          calc isoU.hom ≫ qU (faceUnion (n + 1) {c})
              = (hF_iso_Fb'.hom ⊗ₘ (eU.hom ≫ eC.inv)) ≫ (iso_simp.hom ≫ q3) ≫ eC.hom ≫ eU.inv := by
                dsimp [isoU]; simp only [Category.assoc, heq_q]; rfl
            _ = (hF_iso_Fb'.hom ⊗ₘ (eU.hom ≫ eC.inv)) ≫ snd Fb' Δ[n] ≫ eC.hom ≫ eU.inv := by
                rw [hiso_q]
            _ = snd F _ := by simp [Category.assoc]
        · let eSb : (Sb : SSet.{0}) ≅ (Sb' : SSet.{0}) :=
            ((Subcomplex.eqToIso hSb_pre).symm ≪≫ subPreimageIso (hSb_le_face c hcb) eC).symm
          have hSb_le_c : Sb ≤ faceUnion (n + 1) {c} := fun d x hx => by
            obtain ⟨i, hi⟩ := hS
            have hib : i ≠ b := fun h => hbS (h ▸ hi)
            simp only [faceUnion, Subfunctor.iSup_obj, Set.mem_iUnion]
            exact ⟨i, hi, hSb_le_face i hib d hx⟩
          have he_Sb : Subcomplex.homOfLE hSb_le_c ≫ eU.hom ≫ eC.inv = eSb.hom ≫ Sb'.ι := by
            rw [← cancel_mono eC.hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
              ← cancel_mono A3.ι, Category.assoc, Category.assoc]
            dsimp [eSb]
            simp only [Iso.symm_hom, Iso.trans_hom, Category.assoc, Subcomplex.eqToIso_hom,
              Subcomplex.homOfLE_ι]
            calc (Subcomplex.homOfLE hSb_le_c ≫ eU.hom) ≫ A3.ι
                = Subcomplex.homOfLE (hSb_le_face c hcb) ≫ A3.ι := rfl
              _ = Subcomplex.homOfLE (hSb_le_face c hcb) ≫ (eC.inv ≫ eC.hom) ≫ A3.ι := by
                  rw [Iso.inv_hom_id, Category.id_comp]
              _ = ((Sb.preimage (eC.hom ≫ A3.ι)).lift (Subcomplex.homOfLE (hSb_le_face c hcb) ≫ eC.inv)
                    (fun d _ ⟨x, hx⟩ => by
                      rw [← hx]
                      change (A3.ι.app d (eC.hom.app d (eC.inv.app d ⟨x.1, hSb_le_face c hcb d x.2⟩))) ∈ Sb.obj d
                      have hpt := ConcreteCategory.congr_hom (congr_app eC.inv_hom_id d) ⟨x.1, hSb_le_face c hcb d x.2⟩
                      change A3.ι.app d ((eC.inv ≫ eC.hom).app d ⟨x.1, hSb_le_face c hcb d x.2⟩) ∈ Sb.obj d
                      rw [hpt]
                      exact x.2) ≫
                    (Sb.preimage (eC.hom ≫ A3.ι)).ι) ≫ eC.hom ≫ A3.ι := rfl
              _ = (Sb.preimage (eC.hom ≫ A3.ι)).lift (Subcomplex.homOfLE (hSb_le_face c hcb) ≫ eC.inv) _ ≫
                    (Sb.preimage (eC.hom ≫ A3.ι)).ι ≫ eC.hom ≫ A3.ι := Category.assoc _ _ _
          rw [← cancel_mono (MU (faceUnion (n + 1) {c})).ι]
          have hf_eq : hF_iso_Fb'.hom ≫ (Sb'.preimage q3).ι ≫ (MU A3).ι = F_sub.ι := rfl
          have htens : (hF_iso_Fb'.hom ⊗ₘ (eSb.hom ≫ Sb'.ι)) =
              (hF_iso_Fb'.hom ⊗ₘ eSb.hom) ≫ (Fb' ◁ Sb'.ι) := by
            calc (hF_iso_Fb'.hom ⊗ₘ (eSb.hom ≫ Sb'.ι))
                = ((hF_iso_Fb'.hom ≫ 𝟙 Fb') ⊗ₘ (eSb.hom ≫ Sb'.ι)) := by rw [Category.comp_id]
              _ = (hF_iso_Fb'.hom ⊗ₘ eSb.hom) ≫ (𝟙 Fb' ⊗ₘ Sb'.ι) := (tensorHom_comp_tensorHom _ _ _ _).symm
              _ = (hF_iso_Fb'.hom ⊗ₘ eSb.hom) ≫ (Fb' ◁ Sb'.ι) := by rw [id_tensorHom]
          calc (F ◁ Subcomplex.homOfLE hSb_le_c) ≫ isoU.hom ≫ (MU (faceUnion (n + 1) {c})).ι
              = ((𝟙 F ⊗ₘ Subcomplex.homOfLE hSb_le_c) ≫ (hF_iso_Fb'.hom ⊗ₘ (eU.hom ≫ eC.inv))) ≫
                  iso_simp.hom ≫ (eMU.hom ≫ (MU (faceUnion (n + 1) {c})).ι) := by
                dsimp [isoU]
                simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, id_tensorHom, Category.assoc]
            _ = (hF_iso_Fb'.hom ⊗ₘ (Subcomplex.homOfLE hSb_le_c ≫ eU.hom ≫ eC.inv)) ≫
                  iso_simp.hom ≫ (MU A3).ι := by
                rw [tensorHom_comp_tensorHom, Category.id_comp]
                rfl
            _ = (hF_iso_Fb'.hom ⊗ₘ (eSb.hom ≫ Sb'.ι)) ≫ iso_simp.hom ≫ (MU A3).ι := by
                rw [he_Sb]
            _ = (hF_iso_Fb'.hom ⊗ₘ eSb.hom) ≫ (Fb' ◁ Sb'.ι) ≫ iso_simp.hom ≫ (MU A3).ι := by
                rw [htens, Category.assoc]
            _ = (hF_iso_Fb'.hom ⊗ₘ eSb.hom) ≫ (fst Fb' (Sb' : SSet.{0}) ≫ (Sb'.preimage q3).ι) ≫ (MU A3).ι := by
                rw [reassoc_of% hiso_Sb]; rfl
            _ = fst F (Sb : SSet.{0}) ≫ hF_iso_Fb'.hom ≫ (Sb'.preimage q3).ι ≫ (MU A3).ι := by
                simp only [Category.assoc, tensorHom_fst_assoc]
            _ = fst F (Sb : SSet.{0}) ≫ F_sub.ι := by rw [hf_eq]
            _ = (fst F (Sb : SSet.{0}) ≫ Subcomplex.homOfLE (hMU_mono hSb_le_c)) ≫
                  (MU (faceUnion (n + 1) {c})).ι := by
                rw [Category.assoc]; rfl
      · -- Inductive step: S.card ≥ 2
        have hk2 : 2 ≤ S.card := by omega
        obtain ⟨c, hcS⟩ := id hS
        let S' : Finset (Fin (n + 2)) := S.erase c
        have hS'ne : S'.Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hcS]
          omega
        have hcS' : c ∉ S' := Finset.notMem_erase c S
        have hbS' : b ∉ S' := fun h => hbS (Finset.mem_of_mem_erase h)
        have hS'_card : S'.card < k := by
          rw [← hk, Finset.card_erase_of_mem hcS]
          omega
        have hS_ins : insert c S' = S := Finset.insert_erase hcS
        have hcb : c ≠ b := fun h => hbS (h ▸ hcS)
        let A₂ := faceUnion (n + 1) S'
        let A₃ : (Δ[n + 1] : SSet.{0}).Subcomplex := stdSimplex.face ({c}ᶜ : Finset (Fin (n + 2)))
        let A₁ := A₂ ⊓ A₃
        let A₄ := faceUnion (n + 1) S
        have sqA : Subcomplex.BicartSq A₁ A₂ A₃ A₄ :=
          { sup_eq := by
              dsimp only [A₁, A₂, A₃, A₄]
              rw [← hS_ins]
              ext d x
              simp only [Subfunctor.max_obj, Set.mem_union, A₂, A₃, faceUnion,
                Subfunctor.iSup_obj, Set.mem_iUnion, Finset.mem_insert]
              constructor
              · rintro (⟨i, hi, hxi⟩ | hxc)
                · exact ⟨i, Or.inr hi, hxi⟩
                · exact ⟨c, Or.inl rfl, hxc⟩
              · rintro ⟨i, rfl | hi, hxi⟩
                · exact Or.inr hxi
                · exact Or.inl ⟨i, hi, hxi⟩
            inf_eq := rfl }
        have sqM : Subcomplex.BicartSq (MU A₁) (MU A₂) (MU A₃) (MU A₄) :=
          { sup_eq := by
              dsimp [MU]
              rw [← sqA.sup_eq]
              ext d x
              simp [Subcomplex.preimage_obj, Subfunctor.max_obj]
            inf_eq := by
              dsimp [MU]
              rw [← sqA.inf_eq]
              ext d x
              simp [Subcomplex.preimage_obj, Subfunctor.min_obj] }
        obtain ⟨iso₂, hiso₂_q, hiso₂_Sb⟩ := ih S'.card hS'_card S' rfl hS'ne hbS'
        have h3_card : ({c} : Finset (Fin (n + 2))).card = 1 := Finset.card_singleton c
        have hA3_eq : faceUnion (n + 1) {c} = A₃ := by
          ext d x; simp [faceUnion, A₃, stdSimplex.face_obj]
        obtain ⟨iso₃', hiso₃'_q, hiso₃'_Sb⟩ := ih 1 (by omega) {c} h3_card ⟨c, Finset.mem_singleton_self c⟩
          (fun h => hcb (Finset.mem_singleton.mp h).symm)
        let iso₃ : F ⊗ (A₃ : SSet.{0}) ≅ (MU A₃ : SSet.{0}) :=
          ((tensorIso (Iso.refl F) (Subcomplex.eqToIso hA3_eq).symm) ≪≫ iso₃') ≪≫
            Subcomplex.eqToIso (by rw [hA3_eq])
        have hiso₃_q : iso₃.hom ≫ qU A₃ = snd F _ := by
          have heq : (Subcomplex.eqToIso (by rw [hA3_eq] : MU (faceUnion (n + 1) {c}) = MU A₃)).hom ≫ qU A₃ =
              qU (faceUnion (n + 1) {c}) ≫ (Subcomplex.eqToIso hA3_eq).hom := by
            rw [← cancel_mono A₃.ι, Category.assoc, hqU_ι A₃]
            calc (Subcomplex.eqToIso _).hom ≫ (MU A₃).ι ≫ q ≫ H.ι
                = (MU (faceUnion (n + 1) {c})).ι ≫ q ≫ H.ι := by
                  rw [Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι_assoc]
              _ = qU (faceUnion (n + 1) {c}) ≫ (faceUnion (n + 1) {c}).ι := (hqU_ι _).symm
              _ = (qU (faceUnion (n + 1) {c}) ≫ (Subcomplex.eqToIso hA3_eq).hom) ≫ A₃.ι := by
                  rw [Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι]
          calc iso₃.hom ≫ qU A₃
              = (F ◁ (Subcomplex.eqToIso hA3_eq).inv) ≫ (iso₃'.hom ≫ qU (faceUnion (n + 1) {c})) ≫
                  (Subcomplex.eqToIso hA3_eq).hom := by
                dsimp [iso₃]; simp only [Category.assoc, heq]; rfl
            _ = (F ◁ (Subcomplex.eqToIso hA3_eq).inv) ≫ snd F _ ≫ (Subcomplex.eqToIso hA3_eq).hom := by
                rw [hiso₃'_q]
            _ = snd F _ := by rw [whiskerLeft_snd_assoc, Iso.inv_hom_id, Category.comp_id]
        have hA13_anod : anodyneExtensions.{0} (Subcomplex.homOfLE sqA.le₁₃) :=
          faceUnion_inter_compl_anodyne S' c b hS'ne hcS' (fun h => hbS (hS_ins ▸ h))
        -- Restrict iso₂ to F ⊗ A₁ and lift into MU A₃
        let m12 : F ⊗ (A₁ : SSet.{0}) ⟶ (MU A₂ : SSet.{0}) :=
          (F ◁ Subcomplex.homOfLE sqA.le₁₂) ≫ iso₂.hom
        have hm12_in_A1 : Subcomplex.range (m12 ≫ (MU A₂).ι) ≤ MU A₁ := by
          intro d _ ⟨p, hp⟩
          rw [← hp]
          change H.ι.app d (q.app d ((MU A₂).ι.app d (m12.app d p))) ∈ A₁.obj d
          have hq2 := ConcreteCategory.congr_hom (congr_app (hqU_ι A₂) d) (m12.app d p)
          have hq_cond : m12 ≫ qU A₂ = (F ◁ Subcomplex.homOfLE sqA.le₁₂) ≫ snd F A₂ := by
            dsimp [m12]; rw [Category.assoc, hiso₂_q]
          have hq_pt := ConcreteCategory.congr_hom (congr_app hq_cond d) p
          have heq : H.ι.app d (q.app d ((MU A₂).ι.app d (m12.app d p))) =
              A₂.ι.app d ((Subcomplex.homOfLE sqA.le₁₂).app d p.2) := by
            calc H.ι.app d (q.app d ((MU A₂).ι.app d (m12.app d p)))
                = A₂.ι.app d ((qU A₂).app d (m12.app d p)) := hq2.symm
              _ = A₂.ι.app d ((m12 ≫ qU A₂).app d p) := rfl
              _ = A₂.ι.app d ((Subcomplex.homOfLE sqA.le₁₂).app d p.2) := by rw [hq_pt]; rfl
          rw [heq]
          exact p.2.2
        let m13 : F ⊗ (A₁ : SSet.{0}) ⟶ (MU A₃ : SSet.{0}) :=
          (MU A₃).lift (m12 ≫ (MU A₂).ι) (le_trans hm12_in_A1 (hMU_mono sqA.le₁₃))
        have hm13_q : m13 ≫ qU A₃ = (F ◁ Subcomplex.homOfLE sqA.le₁₃) ≫ snd F A₃ := by
          rw [← cancel_mono A₃.ι, Category.assoc, hqU_ι, Subcomplex.lift_ι_assoc]
          have h12q : m12 ≫ qU A₂ = (F ◁ Subcomplex.homOfLE sqA.le₁₂) ≫ snd F A₂ := by
            dsimp [m12]; rw [Category.assoc, hiso₂_q]
          calc m12 ≫ (MU A₂).ι ≫ q ≫ H.ι
              = m12 ≫ qU A₂ ≫ A₂.ι := by rw [hqU_ι A₂]
            _ = (m12 ≫ qU A₂) ≫ A₂.ι := (Category.assoc _ _ _).symm
            _ = ((F ◁ Subcomplex.homOfLE sqA.le₁₂) ≫ snd F A₂) ≫ A₂.ι := by rw [h12q]
            _ = ((F ◁ Subcomplex.homOfLE sqA.le₁₃) ≫ snd F A₃) ≫ A₃.ι := by
                ext d ⟨_, _⟩ a; rfl
        haveI : Fibration (qU A₃) := hfib_U (hface_le_H c hcb)
        obtain ⟨ψ, hψ_13, hψ_q⟩ := lift_of_anodyne (F ◁ Subcomplex.homOfLE sqA.le₁₃)
          (anodyneExtensions.whiskerLeft hA13_anod F) (qU A₃) m13 (snd F A₃) hm13_q
        have hSb_le_A1 : Sb ≤ A₁ := by
          refine le_inf ?_ (hSb_le_face c hcb)
          obtain ⟨i, hi⟩ := hS'ne
          have hib : i ≠ b := fun h => hbS' (h ▸ hi)
          intro d x hx
          simp only [A₂, faceUnion, Subfunctor.iSup_obj, Set.mem_iUnion]
          exact ⟨i, hi, hSb_le_face i hib d hx⟩
        have hSb_le_A3 : Sb ≤ A₃ := hSb_le_face c hcb
        have hSb_anod : anodyneExtensions.{0} (F ◁ Subcomplex.homOfLE hSb_le_A3) := by
          let eC := stdSimplex.faceSingletonComplIso.{0} c
          obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq hcb.symm
          let Sb' : (Δ[n] : SSet.{0}).Subcomplex := stdSimplex.face ({b'} : Finset (Fin (n + 1)))
          have hSb_pre : Sb.preimage (eC.hom ≫ A₃.ι) = Sb' := by
            ext d x
            simp only [Subcomplex.preimage_obj, Set.mem_preimage, Sb, Sb', mem_face_obj_iff,
              Finset.mem_singleton]
            have hce' : eC.hom ≫ A₃.ι = stdSimplex.δ c :=
              stdSimplex.faceSingletonComplIso_hom_ι c
            have hce : ∀ a, (stdSimplex.objEquiv ((eC.hom ≫ A₃.ι).app d x)).toOrderHom a =
                c.succAbove ((stdSimplex.objEquiv x).toOrderHom a) := fun a => by
              have hpt := ConcreteCategory.congr_hom (congr_app hce' d) x
              rw [hpt]; rfl
            simp only [hce]
            constructor
            · intro h a; apply Fin.succAbove_right_injective; rw [hb']; exact h a
            · intro h a; rw [← hb']; exact congr_arg c.succAbove (h a)
          have hiso : CategoryTheory.Arrow.mk (Sb' : (Δ[n] : SSet.{0}).Subcomplex).ι ≅
              CategoryTheory.Arrow.mk (Subcomplex.homOfLE hSb_le_A3) := by
            refine CategoryTheory.Arrow.isoMk
              ((Subcomplex.eqToIso hSb_pre).symm ≪≫ subPreimageIso hSb_le_A3 eC) eC ?_
            dsimp
            rw [← cancel_mono A₃.ι, Category.assoc, Category.assoc]
            have hsub : (subPreimageIso hSb_le_A3 eC).hom ≫ Subcomplex.homOfLE hSb_le_A3 ≫ A₃.ι =
                (Sb.preimage (eC.hom ≫ A₃.ι)).ι ≫ eC.hom ≫ A₃.ι := rfl
            rw [hsub, Subcomplex.eqToIso_inv, Subcomplex.homOfLE_ι_assoc]
            rfl
          exact anodyneExtensions.whiskerLeft
            ((anodyneExtensions.arrow_mk_iso_iff hiso).1 (faceSingleton_anodyne n b')) F
        let θ : F ⊗ (A₃ : SSet.{0}) ⟶ F ⊗ (A₃ : SSet.{0}) := ψ ≫ iso₃.inv
        have hθ_q : θ ≫ snd F (A₃ : SSet.{0}) = snd F (A₃ : SSet.{0}) := by
          calc ψ ≫ iso₃.inv ≫ snd F A₃ = ψ ≫ qU A₃ := by
                congr 1; rw [Iso.inv_comp_eq]; exact hiso₃_q.symm
            _ = snd F A₃ := hψ_q
        have hθ_Sb : (F ◁ Subcomplex.homOfLE hSb_le_A3) ≫ θ = F ◁ Subcomplex.homOfLE hSb_le_A3 := by
          rw [← cancel_mono iso₃.hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
          have h1 : (F ◁ Subcomplex.homOfLE hSb_le_A3) ≫ ψ =
              (F ◁ Subcomplex.homOfLE hSb_le_A1) ≫ (F ◁ Subcomplex.homOfLE sqA.le₁₃) ≫ ψ := by
            rw [← whiskerLeft_comp_assoc]; rfl
          rw [h1, hψ_13, ← cancel_mono (MU A₃).ι, Category.assoc, Category.assoc]
          have h2 : ((F ◁ Subcomplex.homOfLE hSb_le_A1) ≫ m13) ≫ (MU A₃).ι =
              ((F ◁ Subcomplex.homOfLE hSb_le_A1) ≫ (F ◁ Subcomplex.homOfLE sqA.le₁₂) ≫ iso₂.hom) ≫
                (MU A₂).ι := by
            simp [m13, m12, Category.assoc]
          rw [← Category.assoc _ _ (MU A₃).ι, h2]
          have h3 : (F ◁ Subcomplex.homOfLE hSb_le_A1) ≫ (F ◁ Subcomplex.homOfLE sqA.le₁₂) =
              F ◁ Subcomplex.homOfLE (by
                obtain ⟨i, hi⟩ := hS'ne
                have hib : i ≠ b := fun h => hbS' (h ▸ hi)
                intro d x hx
                simp only [A₂, faceUnion, Subfunctor.iSup_obj, Set.mem_iUnion]
                exact ⟨i, hi, hSb_le_face i hib d hx⟩ : Sb ≤ A₂) := by
            rw [← whiskerLeft_comp]; rfl
          rw [← Category.assoc, h3, Category.assoc, reassoc_of% hiso₂_Sb]
          have h3_rhs : (F ◁ Subcomplex.homOfLE hSb_le_A3) ≫ iso₃.hom ≫ (MU A₃).ι =
              fst F (Sb : SSet.{0}) ≫ F_sub.ι := by
            have hSb_le_c : Sb ≤ faceUnion (n + 1) {c} := fun d x hx => by
              simp only [faceUnion, Subfunctor.iSup_obj, Set.mem_iUnion]
              exact ⟨c, Finset.mem_singleton_self c, hSb_le_face c hcb d hx⟩
            have hiso_sub : iso₃.hom ≫ (MU A₃).ι =
                (F ◁ (Subcomplex.eqToIso hA3_eq).inv) ≫ iso₃'.hom ≫ (MU (faceUnion (n + 1) {c})).ι := by
              dsimp [iso₃]
              simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Category.assoc,
                Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι]
              rfl
            rw [hiso_sub, ← whiskerLeft_comp_assoc]
            have hsub_eq : Subcomplex.homOfLE hSb_le_A3 ≫ (Subcomplex.eqToIso hA3_eq).inv =
                Subcomplex.homOfLE hSb_le_c := rfl
            rw [hsub_eq, reassoc_of% hiso₃'_Sb]
            rfl
          rw [h3_rhs]
          rfl
        have hmin_prod3 : Minimal (snd F (A₃ : SSet.{0})) := by
          intro m x y hxy
          rcases hxy with ⟨hsnd, hbd, L, hL0, hL1, hLbd, hLp⟩
          have hfst_eq : (fst F (A₃ : SSet.{0})).app _ x = (fst F (A₃ : SSet.{0})).app _ y := by
            apply hF_min m
            have hxF : SSet.yonedaEquiv.symm ((fst F _).app _ x) = SSet.yonedaEquiv.symm x ≫ fst F _ :=
              yonedaEquiv_symm_comp' x (fst F _)
            have hyF : SSet.yonedaEquiv.symm ((fst F _).app _ y) = SSet.yonedaEquiv.symm y ≫ fst F _ :=
              yonedaEquiv_symm_comp' y (fst F _)
            refine ⟨terminalIsTerminal.hom_ext _ _, ?_, L ≫ fst F _, ?_, ?_, ?_,
              terminalIsTerminal.hom_ext _ _⟩
            · rw [hxF, hyF, ← Category.assoc, ← Category.assoc, hbd]
            · rw [← Category.assoc, hL0, hxF]
            · rw [← Category.assoc, hL1, hyF]
            · rw [← Category.assoc (∂Δ[m].ι ▷ Δ[1]), hLbd, Category.assoc, Category.assoc, hxF]
          apply SSet.yonedaEquiv.symm.injective
          apply CartesianMonoidalCategory.hom_ext
          · calc SSet.yonedaEquiv.symm x ≫ fst F _ = SSet.yonedaEquiv.symm ((fst F _).app _ x) :=
                  (yonedaEquiv_symm_comp' x (fst F _)).symm
              _ = SSet.yonedaEquiv.symm ((fst F _).app _ y) := by rw [hfst_eq]
              _ = SSet.yonedaEquiv.symm y ≫ fst F _ := yonedaEquiv_symm_comp' y (fst F _)
          · exact hsnd
        haveI : Fibration (snd F (A₃ : SSet.{0})) := by
          rw [HomotopicalAlgebra.fibration_iff]
          intro A' B' i hi
          exact ⟨fun {u v} sq' => by
            have hl : HasLiftingProperty i (terminal.from F) :=
              (HomotopicalAlgebra.fibration_iff _).1 hF_kan i hi
            let sqF : CommSq (u ≫ fst F _) i (terminal.from F) (terminal.from B') :=
              ⟨terminalIsTerminal.hom_ext _ _⟩
            exact ⟨⟨{
              l := lift sqF.lift v
              fac_left := by apply CartesianMonoidalCategory.hom_ext <;> simp [sqF.fac_left, sq'.w]
              fac_right := by simp }⟩⟩⟩
        let A_Sb3 : (F ⊗ (A₃ : SSet.{0})).Subcomplex := Subcomplex.range (F ◁ Subcomplex.homOfLE hSb_le_A3)
        haveI : Mono (F ◁ Subcomplex.homOfLE hSb_le_A3) := by
          haveI : ∀ m, Mono ((F ◁ Subcomplex.homOfLE hSb_le_A3).app m) := fun m => by
            rw [mono_iff_injective]
            intro ⟨a1, b1⟩ ⟨a2, b2⟩ h
            have hfst : a1 = a2 := congrArg (Prod.fst : F.obj m × (A₃ : SSet.{0}).obj m → F.obj m) h
            have hsnd : b1.1 = b2.1 :=
              congrArg (fun p : F.obj m × (A₃ : SSet.{0}).obj m => p.2.1) h
            exact Prod.ext hfst (Subtype.ext hsnd)
          exact NatTrans.mono_of_mono_app _
        have hA_Sb3_anod : anodyneExtensions.{0} A_Sb3.ι := by
          have iso : CategoryTheory.Arrow.mk (F ◁ Subcomplex.homOfLE hSb_le_A3) ≅
              CategoryTheory.Arrow.mk A_Sb3.ι :=
            CategoryTheory.Arrow.isoMk (asIso (Subcomplex.toRange (F ◁ Subcomplex.homOfLE hSb_le_A3)))
              (Iso.refl _) (by
                change (Subcomplex.toRange (F ◁ Subcomplex.homOfLE hSb_le_A3)) ≫ A_Sb3.ι =
                  (F ◁ Subcomplex.homOfLE hSb_le_A3) ≫ 𝟙 _
                rw [Category.comp_id, Subcomplex.toRange_ι])
          exact (anodyneExtensions.arrow_mk_iso_iff iso).1 hSb_anod
        haveI : IsIso θ := endomorphism_iso_of_eq_on_anodyne (snd F A₃) hmin_prod3 hA_Sb3_anod θ hθ_q (by
          let eA : (A_Sb3 : SSet.{0}) ≅ F ⊗ (Sb : SSet.{0}) :=
            (asIso (Subcomplex.toRange (F ◁ Subcomplex.homOfLE hSb_le_A3))).symm
          have heA : eA.hom ≫ (F ◁ Subcomplex.homOfLE hSb_le_A3) = A_Sb3.ι := by
            dsimp [eA]; rw [IsIso.inv_comp_eq, Subcomplex.toRange_ι]
          rw [← heA, Category.assoc, hθ_Sb])
        haveI : IsIso ψ := by
          have : ψ = θ ≫ iso₃.hom := by dsimp [θ]; simp
          rw [this]; infer_instance
        let ψ_iso : F ⊗ (A₃ : SSet.{0}) ≅ (MU A₃ : SSet.{0}) := asIso ψ
        have hw_gluing : (F ◁ Subcomplex.homOfLE sqA.le₁₂) ≫ iso₂.hom ≫ Subcomplex.homOfLE sqM.le₂₄ =
            (F ◁ Subcomplex.homOfLE sqA.le₁₃) ≫ ψ_iso.hom ≫ Subcomplex.homOfLE sqM.le₃₄ := by
          rw [← cancel_mono (MU A₄).ι]
          calc (F ◁ Subcomplex.homOfLE sqA.le₁₂) ≫ iso₂.hom ≫ Subcomplex.homOfLE sqM.le₂₄ ≫ (MU A₄).ι
              = ((F ◁ Subcomplex.homOfLE sqA.le₁₂) ≫ iso₂.hom) ≫ (MU A₂).ι := by
                rw [Subcomplex.homOfLE_ι, Category.assoc]
            _ = m13 ≫ (MU A₃).ι := (Subcomplex.lift_ι _ _).symm
            _ = ((F ◁ Subcomplex.homOfLE sqA.le₁₃) ≫ ψ) ≫ (MU A₃).ι := by rw [hψ_13]
            _ = (F ◁ Subcomplex.homOfLE sqA.le₁₃) ≫ ψ_iso.hom ≫ Subcomplex.homOfLE sqM.le₃₄ ≫ (MU A₄).ι := by
                rw [Subcomplex.homOfLE_ι, Category.assoc]; rfl
        have hw_inv : Subcomplex.homOfLE sqM.le₁₂ ≫ iso₂.inv ≫ (F ◁ Subcomplex.homOfLE sqA.le₂₄) =
            Subcomplex.homOfLE sqM.le₁₃ ≫ ψ_iso.inv ≫ (F ◁ Subcomplex.homOfLE sqA.le₃₄) := by
          let m1 : F ⊗ (A₁ : SSet.{0}) ⟶ (MU A₁ : SSet.{0}) := (MU A₁).lift (m12 ≫ (MU A₂).ι) hm12_in_A1
          have hm1_12 : m1 ≫ Subcomplex.homOfLE sqM.le₁₂ = (F ◁ Subcomplex.homOfLE sqA.le₁₂) ≫ iso₂.hom := by
            rw [← cancel_mono (MU A₂).ι]; simp [m1, m12]
          have hm1_13 : m1 ≫ Subcomplex.homOfLE sqM.le₁₃ = (F ◁ Subcomplex.homOfLE sqA.le₁₃) ≫ ψ_iso.hom := by
            rw [← cancel_mono (MU A₃).ι]; simp [m1, m13, ψ_iso, hψ_13]
          have hm1_surj : ∀ m (y : (MU A₁).obj m), ∃ z : (F ⊗ (A₁ : SSet.{0})).obj m, m1.app m z = y := by
            intro m y
            let fa := iso₂.inv.app m ((Subcomplex.homOfLE sqM.le₁₂).app m y)
            have hfa : iso₂.hom.app m fa = (Subcomplex.homOfLE sqM.le₁₂).app m y := by
              change (iso₂.inv ≫ iso₂.hom).app m _ = _
              rw [Iso.inv_hom_id]; rfl
            have ha1 : fa.2.1 ∈ A₁.obj m := by
              have hq1 : (qU A₂).app m (iso₂.hom.app m fa) = (snd F (A₂ : SSet.{0})).app m fa :=
                congr_arg (fun f => f.app m fa) hiso₂_q
              have hq2 : A₂.ι.app m ((qU A₂).app m ((Subcomplex.homOfLE sqM.le₁₂).app m y)) = q.app m y.1 := by
                have hι := congr_arg (fun f => f.app m ((Subcomplex.homOfLE sqM.le₁₂).app m y)) (hqU_ι A₂)
                exact hι
              have hq3 : A₂.ι.app m ((snd F (A₂ : SSet.{0})).app m fa) = fa.2.1 := rfl
              rw [← hq3, ← hq1, hfa, hq2]
              exact y.2
            refine ⟨(fa.1, ⟨fa.2.1, ha1⟩), Subtype.ext ?_⟩
            have hz : (F ◁ Subcomplex.homOfLE sqA.le₁₂).app m (fa.1, ⟨fa.2.1, ha1⟩) = fa := rfl
            have h12 := congr_arg (fun f => f.app m (fa.1, ⟨fa.2.1, ha1⟩)) hm1_12
            have h12' : (Subcomplex.homOfLE sqM.le₁₂).app m (m1.app m (fa.1, ⟨fa.2.1, ha1⟩)) =
                (Subcomplex.homOfLE sqM.le₁₂).app m y := by
              calc (Subcomplex.homOfLE sqM.le₁₂).app m (m1.app m (fa.1, ⟨fa.2.1, ha1⟩))
                  = iso₂.hom.app m ((F ◁ Subcomplex.homOfLE sqA.le₁₂).app m (fa.1, ⟨fa.2.1, ha1⟩)) := h12
                _ = iso₂.hom.app m fa := by rw [hz]
                _ = (Subcomplex.homOfLE sqM.le₁₂).app m y := hfa
            exact congr_arg (fun t : (MU A₂).obj m => t.1) h12'
          apply NatTrans.ext
          funext m
          apply ConcreteCategory.hom_ext
          intro y
          obtain ⟨z, rfl⟩ := hm1_surj m y
          calc (Subcomplex.homOfLE sqM.le₁₂ ≫ iso₂.inv ≫ (F ◁ Subcomplex.homOfLE sqA.le₂₄)).app m (m1.app m z)
              = ((m1 ≫ Subcomplex.homOfLE sqM.le₁₂) ≫ iso₂.inv ≫ (F ◁ Subcomplex.homOfLE sqA.le₂₄)).app m z := rfl
            _ = ((F ◁ Subcomplex.homOfLE sqA.le₁₂) ≫ (iso₂.hom ≫ iso₂.inv) ≫ (F ◁ Subcomplex.homOfLE sqA.le₂₄)).app m z := by
                rw [hm1_12]; simp only [Category.assoc]
            _ = (F ◁ (Subcomplex.homOfLE sqA.le₁₂ ≫ Subcomplex.homOfLE sqA.le₂₄)).app m z := by
                rw [Iso.hom_inv_id, Category.id_comp, ← whiskerLeft_comp]
            _ = (F ◁ (Subcomplex.homOfLE sqA.le₁₃ ≫ Subcomplex.homOfLE sqA.le₃₄)).app m z := rfl
            _ = ((F ◁ Subcomplex.homOfLE sqA.le₁₃) ≫ (ψ_iso.hom ≫ ψ_iso.inv) ≫ (F ◁ Subcomplex.homOfLE sqA.le₃₄)).app m z := by
                rw [Iso.hom_inv_id, Category.id_comp, ← whiskerLeft_comp]
            _ = ((m1 ≫ Subcomplex.homOfLE sqM.le₁₃) ≫ ψ_iso.inv ≫ (F ◁ Subcomplex.homOfLE sqA.le₃₄)).app m z := by
                rw [hm1_13]; simp only [Category.assoc]
            _ = (Subcomplex.homOfLE sqM.le₁₃ ≫ ψ_iso.inv ≫ (F ◁ Subcomplex.homOfLE sqA.le₃₄)).app m (m1.app m z) := rfl
        let poF := sqA.isPushout.map (MonoidalCategory.tensorLeft F)
        let hom4 := poF.desc (iso₂.hom ≫ Subcomplex.homOfLE sqM.le₂₄) (ψ_iso.hom ≫ Subcomplex.homOfLE sqM.le₃₄) hw_gluing
        let inv4 := sqM.isPushout.desc (iso₂.inv ≫ (F ◁ Subcomplex.homOfLE sqA.le₂₄))
          (ψ_iso.inv ≫ (F ◁ Subcomplex.homOfLE sqA.le₃₄)) hw_inv
        have hinl := poF.inl_desc (iso₂.hom ≫ Subcomplex.homOfLE sqM.le₂₄)
          (ψ_iso.hom ≫ Subcomplex.homOfLE sqM.le₃₄) hw_gluing
        change (F ◁ Subcomplex.homOfLE sqA.le₂₄) ≫ hom4 = _ at hinl
        have hinr := poF.inr_desc (iso₂.hom ≫ Subcomplex.homOfLE sqM.le₂₄)
          (ψ_iso.hom ≫ Subcomplex.homOfLE sqM.le₃₄) hw_gluing
        change (F ◁ Subcomplex.homOfLE sqA.le₃₄) ≫ hom4 = _ at hinr
        refine ⟨⟨hom4, inv4, ?_, ?_⟩, ?_, ?_⟩
        · apply poF.hom_ext
          · rw [poF.inl_desc_assoc, Category.assoc, sqM.isPushout.inl_desc, Iso.hom_inv_id_assoc]
            exact (Category.comp_id _).symm
          · rw [poF.inr_desc_assoc, Category.assoc, sqM.isPushout.inr_desc, Iso.hom_inv_id_assoc]
            exact (Category.comp_id _).symm
        · apply sqM.isPushout.hom_ext
          · rw [sqM.isPushout.inl_desc_assoc, Category.assoc, hinl, Iso.inv_hom_id_assoc]
            exact (Category.comp_id _).symm
          · rw [sqM.isPushout.inr_desc_assoc, Category.assoc, hinr, Iso.inv_hom_id_assoc]
            exact (Category.comp_id _).symm
        · apply poF.hom_ext
          · rw [poF.inl_desc_assoc, Category.assoc, hqU_nat, ← Category.assoc, hiso₂_q]
            exact (whiskerLeft_snd F (Subcomplex.homOfLE sqA.le₂₄)).symm
          · rw [poF.inr_desc_assoc, Category.assoc, hqU_nat, ← Category.assoc, show ψ_iso.hom ≫ qU A₃ = snd F _ from hψ_q]
            exact (whiskerLeft_snd F (Subcomplex.homOfLE sqA.le₃₄)).symm
        · have hSb_le_S : Sb ≤ faceUnion (n + 1) S := fun d x hx => by
            simp only [faceUnion, Subfunctor.iSup_obj, Set.mem_iUnion]
            exact Exists.elim hS (fun i hi => ⟨i, hi, hSb_le_face i (fun h => hbS (h ▸ hi)) d hx⟩)
          have hSb_le_A2 : Sb ≤ A₂ := fun d x hx => by
            simp only [A₂, faceUnion, Subfunctor.iSup_obj, Set.mem_iUnion]
            exact Exists.elim hS'ne (fun i hi => ⟨i, hi, hSb_le_face i (fun h => hbS' (h ▸ hi)) d hx⟩)
          have hSb_eq : Subcomplex.homOfLE hSb_le_S =
              Subcomplex.homOfLE hSb_le_A2 ≫ Subcomplex.homOfLE sqA.le₂₄ := rfl
          rw [hSb_eq, whiskerLeft_comp_assoc, hinl, ← Category.assoc, hiso₂_Sb, Category.assoc]
          rfl
  obtain ⟨iso_all, hiso_q, _⟩ := hclaim ({b}ᶜ : Finset (Fin (n + 2))).card {b}ᶜ rfl
    (by
      obtain ⟨c, hcb⟩ := exists_ne b
      exact ⟨c, Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr hcb)⟩)
    (by simp)
  have hH_eq : faceUnion (n + 1) ({b}ᶜ : Finset (Fin (n + 2))) = H := faceUnion_eq_horn b
  have hMU_top : MU H = ⊤ := by
    ext d x
    simp [MU, H]
  let eM : (MU (faceUnion (n + 1) {b}ᶜ) : SSet.{0}) ≅ M :=
    Subcomplex.eqToIso (by rw [hH_eq, hMU_top]) ≪≫ Subcomplex.topIso M
  let iso_final : F ⊗ (H : SSet.{0}) ≅ M :=
    ((tensorIso (Iso.refl F) (Subcomplex.eqToIso hH_eq).symm) ≪≫ iso_all) ≪≫ eM
  refine ⟨F, iso_final, ?_, hF_kan, hF_min⟩
  have hq_eq : eM.hom ≫ q = qU (faceUnion (n + 1) {b}ᶜ) ≫ (Subcomplex.eqToIso hH_eq).hom := by
    rw [← cancel_mono H.ι, Category.assoc, Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι,
      hqU_ι]
    rfl
  calc iso_final.hom ≫ q
      = (F ◁ (Subcomplex.eqToIso hH_eq).inv) ≫ (iso_all.hom ≫ qU (faceUnion (n + 1) {b}ᶜ)) ≫
          (Subcomplex.eqToIso hH_eq).hom := by
        dsimp [iso_final]; simp only [Category.assoc, hq_eq]; rfl
    _ = (F ◁ (Subcomplex.eqToIso hH_eq).inv) ≫ snd F _ ≫ (Subcomplex.eqToIso hH_eq).hom := by
        rw [hiso_q]
    _ = snd F _ := by rw [whiskerLeft_snd_assoc, Iso.inv_hom_id, Category.comp_id]

end MinimalLocalTrivial

end MinimalFibrations

section KanQuillenModel

private lemma functor_map_homOfLE_eqToHom {α : Type*} [Preorder α] {C : Type*} [Category C]
    (F : α ⥤ C) {a b₁ b₂ : α} (h₁ : a ≤ b₁) (heq : b₁ = b₂) (h₂ : a ≤ b₂) :
    F.map (homOfLE h₁) ≫ eqToHom (congrArg F.obj heq) = F.map (homOfLE h₂) := by
  subst heq
  simp

open SSet HomotopicalAlgebra

private lemma types_coproduct_surj {ι : Type 0} {F : Discrete ι ⥤ Type 0} (c : Cocone F)
    (hc : IsColimit c) (y : c.pt) : ∃ i, ∃ x : F.obj ⟨i⟩, c.ι.app ⟨i⟩ x = y := by
  classical
  have heq : (TypeCat.ofHom (fun z : c.pt => decide (∃ i, ∃ x : F.obj ⟨i⟩, c.ι.app ⟨i⟩ x = z))) =
      TypeCat.ofHom (fun _ => true) := by
    apply hc.hom_ext
    rintro ⟨i⟩
    ext x
    exact decide_eq_true ⟨i, x, rfl⟩
  have hpt := congr_arg (fun f : c.pt ⟶ Bool => f y) heq
  exact of_decide_eq_true hpt

private lemma types_coproduct_inj_tag {ι : Type 0} {F : Discrete ι ⥤ Type 0} (c : Cocone F)
    (hc : IsColimit c) {i j : ι} {x₁ : F.obj ⟨i⟩} {x₂ : F.obj ⟨j⟩}
    (h : c.ι.app ⟨i⟩ x₁ = c.ι.app ⟨j⟩ x₂) : i = j := by
  let tagCone : Cocone F :=
    { pt := ι
      ι := Discrete.natTrans (fun ⟨k⟩ => TypeCat.ofHom (fun _ => k)) }
  let tag : c.pt ⟶ ι := hc.desc tagCone
  have h1 : tag (c.ι.app ⟨i⟩ x₁) = i :=
    congr_arg (fun f : F.obj ⟨i⟩ ⟶ ι => f x₁) (hc.fac tagCone ⟨i⟩)
  have h2 : tag (c.ι.app ⟨j⟩ x₂) = j :=
    congr_arg (fun f : F.obj ⟨j⟩ ⟶ ι => f x₂) (hc.fac tagCone ⟨j⟩)
  calc i = tag (c.ι.app ⟨i⟩ x₁) := h1.symm
    _ = tag (c.ι.app ⟨j⟩ x₂) := by rw [h]
    _ = j := h2

private lemma types_coproduct_inj_same {ι : Type 0} {F : Discrete ι ⥤ Type 0} (c : Cocone F)
    (hc : IsColimit c) {i : ι} {x₁ x₂ : F.obj ⟨i⟩}
    (h : c.ι.app ⟨i⟩ x₁ = c.ι.app ⟨i⟩ x₂) : x₁ = x₂ := by
  classical
  let projCone : Cocone F :=
    { pt := Option (F.obj ⟨i⟩)
      ι := Discrete.natTrans (fun ⟨k⟩ => TypeCat.ofHom (fun x =>
        if hk : k = i then some (congrArg (fun r => F.obj ⟨r⟩) hk ▸ x) else none)) }
  let proj : c.pt ⟶ Option (F.obj ⟨i⟩) := hc.desc projCone
  have h1 : proj (c.ι.app ⟨i⟩ x₁) = some x₁ := by
    have hfac := congr_arg (fun f : F.obj ⟨i⟩ ⟶ Option (F.obj ⟨i⟩) => f x₁) (hc.fac projCone ⟨i⟩)
    change (ConcreteCategory.hom proj) ((ConcreteCategory.hom (c.ι.app ⟨i⟩)) x₁) =
        if hk : i = i then some (congrArg (fun r => F.obj ⟨r⟩) hk ▸ x₁) else none at hfac
    rw [dif_pos rfl] at hfac
    exact hfac
  have h2 : proj (c.ι.app ⟨i⟩ x₂) = some x₂ := by
    have hfac := congr_arg (fun f : F.obj ⟨i⟩ ⟶ Option (F.obj ⟨i⟩) => f x₂) (hc.fac projCone ⟨i⟩)
    change (ConcreteCategory.hom proj) ((ConcreteCategory.hom (c.ι.app ⟨i⟩)) x₂) =
        if hk : i = i then some (congrArg (fun r => F.obj ⟨r⟩) hk ▸ x₂) else none at hfac
    rw [dif_pos rfl] at hfac
    exact hfac
  have hsome : some x₁ = some x₂ := by
    calc some x₁ = proj (c.ι.app ⟨i⟩ x₁) := h1.symm
      _ = proj (c.ι.app ⟨i⟩ x₂) := by rw [h]
      _ = some x₂ := h2
  exact Option.some.inj hsome

private lemma sset_isPullback_of_existsUnique {W X Y Z : SSet.{0}}
    (fst : W ⟶ X) (snd : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) (w : fst ≫ f = snd ≫ g)
    (hpt : ∀ (d : SimplexCategoryᵒᵖ) (x₂ : X.obj d) (x₃ : Y.obj d),
      f.app d x₂ = g.app d x₃ → ∃! x₁ : W.obj d, fst.app d x₁ = x₂ ∧ snd.app d x₁ = x₃) :
    IsPullback fst snd f g := by
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk fst snd w) (fun s => ?_))
  have hex : ∀ (d : SimplexCategoryᵒᵖ) (a : s.pt.obj d),
      ∃! x₁ : W.obj d, fst.app d x₁ = s.fst.app d a ∧ snd.app d x₁ = s.snd.app d a :=
    fun d a => hpt d (s.fst.app d a) (s.snd.app d a)
      (ConcreteCategory.congr_hom (congr_app s.condition d) a)
  let liftHom : s.pt ⟶ W :=
    { app := fun d => TypeCat.ofHom (fun a => Classical.choose (hex d a).exists)
      naturality := fun {d d'} α => by
        ext a
        apply (hex d' (s.pt.map α a)).unique (Classical.choose_spec (hex d' (s.pt.map α a)).exists)
        refine ⟨?_, ?_⟩
        · have hnat := ConcreteCategory.congr_hom (fst.naturality α) (Classical.choose (hex d a).exists)
          have hs := ConcreteCategory.congr_hom (s.fst.naturality α) a
          have hspec := (Classical.choose_spec (hex d a).exists).1
          dsimp at hnat hs ⊢
          rw [hnat, hspec, ← hs]
        · have hnat := ConcreteCategory.congr_hom (snd.naturality α) (Classical.choose (hex d a).exists)
          have hs := ConcreteCategory.congr_hom (s.snd.naturality α) a
          have hspec := (Classical.choose_spec (hex d a).exists).2
          dsimp at hnat hs ⊢
          rw [hnat, hspec, ← hs] }
  refine ⟨liftHom, ?_, ?_, ?_⟩
  · ext d a; exact (Classical.choose_spec (hex d a).exists).1
  · ext d a; exact (Classical.choose_spec (hex d a).exists).2
  · intro m hm1 hm2
    ext d a
    exact (hex d a).unique ⟨ConcreteCategory.congr_hom (congr_app hm1 d) a,
      ConcreteCategory.congr_hom (congr_app hm2 d) a⟩ (Classical.choose_spec (hex d a).exists)

private lemma sset_coproduct_isPullback_map {ι : Type 0}
    {X Y P Q : ι → SSet.{0}} (c₁ : Cofan X) (hc₁ : IsColimit c₁)
    (c₂ : Cofan Y) (hc₂ : IsColimit c₂)
    (f : ∀ i, X i ⟶ Y i) (m : c₁.pt ⟶ c₂.pt)
    (hm : ∀ i, c₁.inj i ≫ m = f i ≫ c₂.inj i)
    (g : ∀ i, P i ⟶ Q i) (p : ∀ i, P i ⟶ X i) (q : ∀ i, Q i ⟶ Y i)
    (hp : ∀ i, IsPullback (p i) (g i) (f i) (q i)) :
    IsPullback (Limits.Sigma.desc (fun i => p i ≫ c₁.inj i)) (Limits.Sigma.map g) m
      (Limits.Sigma.desc (fun i => q i ≫ c₂.inj i)) := by
  have hw : Limits.Sigma.desc (fun i => p i ≫ c₁.inj i) ≫ m =
      Limits.Sigma.map g ≫ Limits.Sigma.desc (fun i => q i ≫ c₂.inj i) := by
    apply Limits.Sigma.hom_ext
    intro i
    simp [hm i, (hp i).w_assoc]
  refine sset_isPullback_of_existsUnique _ _ _ _ hw (fun d x₁ zq heq => ?_)
  let evd := (evaluation SimplexCategoryᵒᵖ (Type 0)).obj d
  let hc₁d : IsColimit (evd.mapCocone c₁) := isColimitOfPreserves evd hc₁
  let hc₂d : IsColimit (evd.mapCocone c₂) := isColimitOfPreserves evd hc₂
  let hQd : IsColimit (evd.mapCocone (colimit.cocone (Discrete.functor Q))) :=
    isColimitOfPreserves evd (colimit.isColimit (Discrete.functor Q))
  let hPd : IsColimit (evd.mapCocone (colimit.cocone (Discrete.functor P))) :=
    isColimitOfPreserves evd (colimit.isColimit (Discrete.functor P))
  obtain ⟨i, xi, rfl⟩ := types_coproduct_surj _ hc₁d x₁
  obtain ⟨j, yj, rfl⟩ := types_coproduct_surj _ hQd zq
  have hm_eq : (c₂.inj i).app d ((f i).app d xi) = (c₂.inj j).app d ((q j).app d yj) := by
    have hfst := ConcreteCategory.congr_hom (congr_app (hm i) d) xi
    have hsnd := ConcreteCategory.congr_hom (congr_app (Limits.Sigma.ι_desc (fun k => q k ≫ c₂.inj k) j) d) yj
    exact hfst.symm.trans (heq.trans hsnd)
  obtain rfl : i = j := types_coproduct_inj_tag _ hc₂d hm_eq
  have hfq : (f i).app d xi = (q i).app d yj := types_coproduct_inj_same _ hc₂d hm_eq
  have hpi_d : IsPullback ((p i).app d) ((g i).app d) ((f i).app d) ((q i).app d) :=
    (hp i).map evd
  obtain ⟨zi, hzi1, hzi2⟩ := Types.exists_of_isPullback hpi_d xi yj hfq
  refine ⟨(Limits.Sigma.ι P i).app d zi, ⟨?_, ?_⟩, ?_⟩
  · have h1 := ConcreteCategory.congr_hom (congr_app (Limits.Sigma.ι_desc (fun k => p k ≫ c₁.inj k) i) d) zi
    exact h1.trans (congrArg ((c₁.inj i).app d) hzi1)
  · have h2 := ConcreteCategory.congr_hom (congr_app (Limits.Sigma.ι_map g i) d) zi
    exact h2.trans (congrArg ((Limits.Sigma.ι Q i).app d) hzi2)
  · intro z' ⟨hz1, hz2⟩
    obtain ⟨k, zk, rfl⟩ := types_coproduct_surj _ hPd z'
    have hz1' : (c₁.inj k).app d ((p k).app d zk) = (c₁.inj i).app d xi := by
      have h1 := ConcreteCategory.congr_hom (congr_app (Limits.Sigma.ι_desc (fun r => p r ≫ c₁.inj r) k) d) zk
      exact h1.symm.trans hz1
    obtain rfl : k = i := types_coproduct_inj_tag _ hc₁d hz1'
    have hp_eq : (p k).app d zk = xi := types_coproduct_inj_same _ hc₁d hz1'
    have hz2' : (Limits.Sigma.ι Q k).app d ((g k).app d zk) = (Limits.Sigma.ι Q k).app d yj := by
      have h2 := ConcreteCategory.congr_hom (congr_app (Limits.Sigma.ι_map g k) d) zk
      exact h2.symm.trans hz2
    have hg_eq : (g k).app d zk = yj := types_coproduct_inj_same _ hQd hz2'
    congr 1
    exact Types.ext_of_isPullback hpi_d (hp_eq.trans hzi1.symm) (hg_eq.trans hzi2.symm)

private lemma sset_coproduct_isPullback_desc {ι : Type 0}
    {X P : ι → SSet.{0}} (c₁ : Cofan X) (hc₁ : IsColimit c₁)
    {Z₁ Y₁ : SSet.{0}} (g₁ : c₁.pt ⟶ Y₁) (p₁ : Z₁ ⟶ Y₁)
    (t : ∀ i, P i ⟶ Z₁) (p : ∀ i, P i ⟶ X i)
    (hp : ∀ i, IsPullback (t i) (p i) p₁ (c₁.inj i ≫ g₁)) :
    IsPullback (Limits.Sigma.desc t) (Limits.Sigma.desc (fun i => p i ≫ c₁.inj i)) p₁ g₁ := by
  have hw : Limits.Sigma.desc t ≫ p₁ = Limits.Sigma.desc (fun i => p i ≫ c₁.inj i) ≫ g₁ := by
    apply Limits.Sigma.hom_ext
    intro i
    simp [(hp i).w]
  refine sset_isPullback_of_existsUnique _ _ _ _ hw (fun d z₁ x₁ heq => ?_)
  let evd := (evaluation SimplexCategoryᵒᵖ (Type 0)).obj d
  let hc₁d : IsColimit (evd.mapCocone c₁) := isColimitOfPreserves evd hc₁
  let hPd : IsColimit (evd.mapCocone (colimit.cocone (Discrete.functor P))) :=
    isColimitOfPreserves evd (colimit.isColimit (Discrete.functor P))
  obtain ⟨i, xi, rfl⟩ := types_coproduct_surj _ hc₁d x₁
  have hpi_d : IsPullback ((t i).app d) ((p i).app d) (p₁.app d) ((c₁.inj i ≫ g₁).app d) :=
    (hp i).map evd
  obtain ⟨zi, hzi1, hzi2⟩ := Types.exists_of_isPullback hpi_d z₁ xi heq
  refine ⟨(Limits.Sigma.ι P i).app d zi, ⟨?_, ?_⟩, ?_⟩
  · have h1 := ConcreteCategory.congr_hom (congr_app (Limits.Sigma.ι_desc t i) d) zi
    exact h1.trans hzi1
  · have h2 := ConcreteCategory.congr_hom (congr_app (Limits.Sigma.ι_desc (fun k => p k ≫ c₁.inj k) i) d) zi
    exact h2.trans (congrArg ((c₁.inj i).app d) hzi2)
  · intro z' ⟨hz1, hz2⟩
    obtain ⟨k, zk, rfl⟩ := types_coproduct_surj _ hPd z'
    have hz2' : (c₁.inj k).app d ((p k).app d zk) = (c₁.inj i).app d xi := by
      have h2 := ConcreteCategory.congr_hom (congr_app (Limits.Sigma.ι_desc (fun r => p r ≫ c₁.inj r) k) d) zk
      exact h2.symm.trans hz2
    obtain rfl : k = i := types_coproduct_inj_tag _ hc₁d hz2'
    have hp_eq : (p k).app d zk = xi := types_coproduct_inj_same _ hc₁d hz2'
    have ht_eq : (t k).app d zk = z₁ := by
      have h1 := ConcreteCategory.congr_hom (congr_app (Limits.Sigma.ι_desc t k) d) zk
      exact h1.symm.trans hz1
    congr 1
    exact Types.ext_of_isPullback hpi_d (ht_eq.trans hzi1.symm) (hp_eq.trans hzi2.symm)

private lemma sset_coproduct_isPullback_inj {ι : Type 0}
    {Y Q : ι → SSet.{0}} (c₂ : Cofan Y) (hc₂ : IsColimit c₂)
    (q : ∀ i, Q i ⟶ Y i) (i : ι) :
    IsPullback (Limits.Sigma.ι Q i) (q i) (Limits.Sigma.desc (fun k => q k ≫ c₂.inj k)) (c₂.inj i) := by
  have hw : Limits.Sigma.ι Q i ≫ Limits.Sigma.desc (fun k => q k ≫ c₂.inj k) = q i ≫ c₂.inj i :=
    Limits.Sigma.ι_desc _ i
  refine sset_isPullback_of_existsUnique _ _ _ _ hw (fun d zq yi heq => ?_)
  let evd := (evaluation SimplexCategoryᵒᵖ (Type 0)).obj d
  let hc₂d : IsColimit (evd.mapCocone c₂) := isColimitOfPreserves evd hc₂
  let hQd : IsColimit (evd.mapCocone (colimit.cocone (Discrete.functor Q))) :=
    isColimitOfPreserves evd (colimit.isColimit (Discrete.functor Q))
  obtain ⟨k, zk, rfl⟩ := types_coproduct_surj _ hQd zq
  have hk_eq : (c₂.inj k).app d ((q k).app d zk) = (c₂.inj i).app d yi := by
    have h1 := ConcreteCategory.congr_hom (congr_app (Limits.Sigma.ι_desc (fun r => q r ≫ c₂.inj r) k) d) zk
    exact h1.symm.trans heq
  obtain rfl : k = i := types_coproduct_inj_tag _ hc₂d hk_eq
  have hq_eq : (q k).app d zk = yi := types_coproduct_inj_same _ hc₂d hk_eq
  refine ⟨zk, ⟨rfl, hq_eq⟩, ?_⟩
  intro z' ⟨hz1, _⟩
  exact types_coproduct_inj_same _ hQd hz1

private lemma sset_fiberProd_isPullback (F A B : SSet.{0}) (i : A ⟶ B) :
    IsPullback (snd F A) (F ◁ i) i (snd F B) := by
  refine sset_isPullback_of_existsUnique _ _ _ _ (whiskerLeft_snd F i).symm (fun d a ⟨f, b⟩ heq => ?_)
  refine ⟨(f, a), ⟨rfl, ?_⟩, ?_⟩
  · change (f, i.app d a) = (f, b); rw [heq]; rfl
  · rintro ⟨f', a'⟩ ⟨ha, hfa⟩
    exact Prod.ext (congrArg (Prod.fst : F.obj d × B.obj d → F.obj d) hfa) ha

private lemma extend_minimal_step {Z₁ Y₁ Y₂ : SSet.{0}} (p₁ : Z₁ ⟶ Y₁)
    [Fibration p₁] (hp₁ : Minimal p₁) {h : Y₁ ⟶ Y₂}
    (c : HomotopicalAlgebra.AttachCells.{0} SSet.modelCategoryQuillen.J.{0}.homFamily h) :
    ∃ (Z₂ : SSet.{0}) (p₂ : Z₂ ⟶ Y₂) (j : Z₁ ⟶ Z₂) (_ : Fibration p₂),
      Minimal p₂ ∧ IsPullback j p₁ p₂ h ∧ anodyneExtensions.{0} j := by
  classical
  have h_horn : ∀ {X Y : SSet.{0}} {f : X ⟶ Y}, SSet.modelCategoryQuillen.J.{0} f →
      ∃ (n : ℕ) (b : Fin (n + 2)) (e₁ : X ≅ (Λ[n + 1, b] : SSet.{0})) (e₂ : Y ≅ Δ[n + 1]),
        e₁.inv ≫ f ≫ e₂.hom = Λ[n + 1, b].ι := by
    intro X Y f hf
    simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hf
    obtain ⟨n, hnb⟩ := hf
    rcases hnb with ⟨b⟩
    exact ⟨n, b, Iso.refl _, Iso.refl _, by simp⟩
  let n : c.ι → ℕ := fun i => Classical.choose (h_horn (c.π i).2)
  let b : (i : c.ι) → Fin (n i + 2) := fun i => Classical.choose (Classical.choose_spec (h_horn (c.π i).2))
  let e₁ : (i : c.ι) → (c.π i).1.left ≅ (Λ[n i + 1, b i] : SSet.{0}) :=
    fun i => Classical.choose (Classical.choose_spec (Classical.choose_spec (h_horn (c.π i).2)))
  let e₂ : (i : c.ι) → (c.π i).1.right ≅ Δ[n i + 1] :=
    fun i => Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h_horn (c.π i).2))))
  have he : ∀ i, (e₁ i).inv ≫ (c.π i).1.hom ≫ (e₂ i).hom = Λ[n i + 1, b i].ι :=
    fun i => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h_horn (c.π i).2))))
  let pb : c.ι → SSet.{0} := fun i => pullback p₁ ((e₁ i).inv ≫ c.cofan₁.inj i ≫ c.g₁)
  let pb_fst : (i : c.ι) → pb i ⟶ Z₁ := fun i => pullback.fst p₁ ((e₁ i).inv ≫ c.cofan₁.inj i ≫ c.g₁)
  let pb_snd : (i : c.ι) → pb i ⟶ (Λ[n i + 1, b i] : SSet.{0}) :=
    fun i => pullback.snd p₁ ((e₁ i).inv ≫ c.cofan₁.inj i ≫ c.g₁)
  have hpb_sq : ∀ i, IsPullback (pb_fst i) (pb_snd i) p₁ ((e₁ i).inv ≫ c.cofan₁.inj i ≫ c.g₁) :=
    fun i => IsPullback.of_hasPullback p₁ ((e₁ i).inv ≫ c.cofan₁.inj i ≫ c.g₁)
  have hpb_fib : ∀ i, Fibration (pb_snd i) := fun i => by
    have hp₁' : SSet.modelCategoryQuillen.J.{0}.rlp p₁ := by
      rw [← SSet.modelCategoryQuillen.fibrations_eq]
      exact (inferInstance : Fibration p₁).mem
    exact ⟨by
      rw [SSet.modelCategoryQuillen.fibrations_eq]
      exact MorphismProperty.of_isPullback (hpb_sq i) hp₁'⟩
  have hpb_min : ∀ i, Minimal (pb_snd i) := fun i =>
    minimal_isPullback (hpb_sq i) hp₁
  let triv := fun i => @minimal_trivial_over_horn (n i) (b i) (pb i) (pb_snd i) (hpb_fib i) (hpb_min i)
  let F : c.ι → SSet.{0} := fun i => Classical.choose (triv i)
  let iso : (i : c.ι) → F i ⊗ (Λ[n i + 1, b i] : SSet.{0}) ≅ pb i :=
    fun i => Classical.choose (Classical.choose_spec (triv i))
  have hiso_q : ∀ i, (iso i).hom ≫ pb_snd i = snd (F i) (Λ[n i + 1, b i] : SSet.{0}) :=
    fun i => (Classical.choose_spec (Classical.choose_spec (triv i))).1
  have hF_kan : ∀ i, KanComplex (F i) :=
    fun i => (Classical.choose_spec (Classical.choose_spec (triv i))).2.1
  have hF_min : ∀ i, Minimal (terminal.from (F i)) :=
    fun i => (Classical.choose_spec (Classical.choose_spec (triv i))).2.2
  let C_obj : c.ι → SSet.{0} := fun i => F i ⊗ (Λ[n i + 1, b i] : SSet.{0})
  let D_obj : c.ι → SSet.{0} := fun i => F i ⊗ Δ[n i + 1]
  let ZC : SSet.{0} := ∐ C_obj
  let ZD : SSet.{0} := ∐ D_obj
  let m' : ZC ⟶ ZD := Limits.Sigma.map (fun i => F i ◁ Λ[n i + 1, b i].ι)
  let g₁' : ZC ⟶ Z₁ := Limits.Sigma.desc (fun i => (iso i).hom ≫ pb_fst i)
  let pC : ZC ⟶ c.cofan₁.pt := Limits.Sigma.desc (fun i => (snd (F i) _ ≫ (e₁ i).inv) ≫ c.cofan₁.inj i)
  let pD : ZD ⟶ c.cofan₂.pt := Limits.Sigma.desc (fun i => (snd (F i) Δ[n i + 1] ≫ (e₂ i).inv) ≫ c.cofan₂.inj i)
  let Z₂ : SSet.{0} := pushout g₁' m'
  let j : Z₁ ⟶ Z₂ := pushout.inl g₁' m'
  let g₂' : ZD ⟶ Z₂ := pushout.inr g₁' m'
  have poZ : IsPushout g₁' m' j g₂' := IsPushout.of_hasPushout g₁' m'
  have hsqC_pb : IsPullback pC m' c.m pD := by
    refine sset_coproduct_isPullback_map c.cofan₁ c.isColimit₁ c.cofan₂ c.isColimit₂
      (fun i => (c.π i).1.hom) c.m c.hm
      (fun i => F i ◁ Λ[n i + 1, b i].ι)
      (fun i => snd (F i) _ ≫ (e₁ i).inv)
      (fun i => snd (F i) Δ[n i + 1] ≫ (e₂ i).inv)
      (fun i => ?_)
    have hpb_iso : IsPullback (snd (F i) _ ≫ (e₁ i).inv) (F i ◁ Λ[n i + 1, b i].ι)
        (c.π i).1.hom (snd (F i) Δ[n i + 1] ≫ (e₂ i).inv) := by
      have hw : (snd (F i) _ ≫ (e₁ i).inv) ≫ (c.π i).1.hom =
          (F i ◁ Λ[n i + 1, b i].ι) ≫ snd (F i) Δ[n i + 1] ≫ (e₂ i).inv := by
        calc snd (F i) _ ≫ (e₁ i).inv ≫ (c.π i).1.hom
            = snd (F i) _ ≫ Λ[n i + 1, b i].ι ≫ (e₂ i).inv := by
              rw [← he i, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
          _ = (F i ◁ Λ[n i + 1, b i].ι) ≫ snd (F i) Δ[n i + 1] ≫ (e₂ i).inv := by
              rw [whiskerLeft_snd_assoc]
      refine (sset_fiberProd_isPullback (F i) (Λ[n i + 1, b i] : SSet.{0}) Δ[n i + 1] Λ[n i + 1, b i].ι).of_iso
        (Iso.refl _) (e₁ i).symm (Iso.refl _) (e₂ i).symm (by simp) (by simp) (by
          dsimp
          calc Λ[n i + 1, b i].ι ≫ (e₂ i).inv
              = ((e₁ i).inv ≫ (c.π i).1.hom ≫ (e₂ i).hom) ≫ (e₂ i).inv := by rw [he i]
            _ = (e₁ i).inv ≫ (c.π i).1.hom := by simp [Category.assoc]) (by simp)
    exact hpb_iso
  have hsqg_pb : IsPullback g₁' pC p₁ c.g₁ := by
    refine sset_coproduct_isPullback_desc c.cofan₁ c.isColimit₁ c.g₁ p₁
      (fun i => (iso i).hom ≫ pb_fst i)
      (fun i => snd (F i) _ ≫ (e₁ i).inv) (fun i => ?_)
    have heq_pb : IsPullback ((iso i).hom ≫ pb_fst i) ((iso i).hom ≫ pb_snd i) p₁
        ((e₁ i).inv ≫ c.cofan₁.inj i ≫ c.g₁) :=
      (hpb_sq i).of_iso (iso i).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp) (by simp) (by simp) (by simp)
    refine heq_pb.of_iso (Iso.refl _) (Iso.refl _) (e₁ i).symm (Iso.refl _)
      (by simp) (by simp [hiso_q i]) (by simp) (by simp [Category.assoc])
  let p₂ : Z₂ ⟶ Y₂ := poZ.desc (p₁ ≫ h) (pD ≫ c.g₂) (by
    calc g₁' ≫ p₁ ≫ h = (g₁' ≫ p₁) ≫ h := (Category.assoc _ _ _).symm
      _ = (pC ≫ c.g₁) ≫ h := by rw [hsqg_pb.w]
      _ = pC ≫ c.m ≫ c.g₂ := by rw [Category.assoc, c.isPushout.w]
      _ = (pC ≫ c.m) ≫ c.g₂ := (Category.assoc _ _ _).symm
      _ = (m' ≫ pD) ≫ c.g₂ := by rw [hsqC_pb.w]
      _ = m' ≫ pD ≫ c.g₂ := Category.assoc _ _ _)
  have hp₂l : j ≫ p₂ = p₁ ≫ h := poZ.inl_desc _ _ _
  have hp₂r : g₂' ≫ p₂ = pD ≫ c.g₂ := poZ.inr_desc _ _ _
  have hm_mono : Mono c.m := by
    have : ∀ d, Mono (c.m.app d) := fun d => by
      rw [mono_iff_injective]
      intro x₁ x₂ hx
      let evd := (evaluation SimplexCategoryᵒᵖ (Type 0)).obj d
      let hc₁d : IsColimit (evd.mapCocone c.cofan₁) :=
        isColimitOfPreserves evd c.isColimit₁
      let hc₂d : IsColimit (evd.mapCocone c.cofan₂) :=
        isColimitOfPreserves evd c.isColimit₂
      obtain ⟨i, y₁, rfl⟩ := types_coproduct_surj _ hc₁d x₁
      obtain ⟨j, y₂, rfl⟩ := types_coproduct_surj _ hc₁d x₂
      have heq2 : (c.cofan₂.inj i).app d ((c.π i).1.hom.app d y₁) =
          (c.cofan₂.inj j).app d ((c.π j).1.hom.app d y₂) := by
        have h1 := ConcreteCategory.congr_hom (congr_app (c.hm i) d) y₁
        have h2 := ConcreteCategory.congr_hom (congr_app (c.hm j) d) y₂
        exact h1.symm.trans (hx.trans h2)
      obtain rfl : i = j := types_coproduct_inj_tag _ hc₂d heq2
      have hhom : (c.π i).1.hom.app d y₁ = (c.π i).1.hom.app d y₂ :=
        types_coproduct_inj_same _ hc₂d heq2
      have hi_mono : Mono (c.π i).1.hom := by
        have hι : (c.π i).1.hom = (e₁ i).hom ≫ Λ[n i + 1, b i].ι ≫ (e₂ i).inv := by
          rw [← he i]
          simp [Category.assoc]
        rw [hι]
        infer_instance
      haveI : Mono ((c.π i).1.hom.app d) := inferInstance
      have hy : y₁ = y₂ := (mono_iff_injective ((c.π i).1.hom.app d)).1 inferInstance hhom
      subst hy
      rfl
    exact @NatTrans.mono_of_mono_app _ _ _ _ _ _ c.m this
  have hm'_anod : anodyneExtensions.{0} m' := by
    let nt : Discrete.functor C_obj ⟶ Discrete.functor D_obj :=
      Discrete.natTrans (fun ⟨i⟩ => F i ◁ Λ[n i + 1, b i].ι)
    have hm'_eq : m' = Limits.colimMap nt := rfl
    rw [hm'_eq]
    exact MorphismProperty.colimMap _ (fun ⟨i⟩ =>
      anodyneExtensions.whiskerLeft (anodyneExtensions.horn_ι (n := n i + 1) (b i)) (F i))
  have hj_anod : anodyneExtensions.{0} j :=
    MorphismProperty.of_isPushout poZ hm'_anod
  haveI : Mono m' := by
    have hmono : ∀ i, Mono (F i ◁ Λ[n i + 1, b i].ι) := fun i => by
      have : ∀ d, Mono ((F i ◁ Λ[n i + 1, b i].ι).app d) := fun d => by
        rw [mono_iff_injective]
        rintro ⟨a₁, t₁⟩ ⟨a₂, t₂⟩ ht
        change (a₁, Λ[n i + 1, b i].ι.app d t₁) = (a₂, Λ[n i + 1, b i].ι.app d t₂) at ht
        rcases Prod.ext_iff.1 ht with ⟨rfl, ht2⟩
        exact Prod.ext rfl (Subtype.ext ht2)
      exact @NatTrans.mono_of_mono_app _ _ _ _ _ _ (F i ◁ Λ[n i + 1, b i].ι) this
    have : ∀ d, Mono (m'.app d) := fun d => by
      rw [mono_iff_injective]
      intro x₁ x₂ hx
      let evd := (evaluation SimplexCategoryᵒᵖ (Type 0)).obj d
      let hCd : IsColimit (evd.mapCocone (colimit.cocone (Discrete.functor C_obj))) :=
        isColimitOfPreserves evd (colimit.isColimit (Discrete.functor C_obj))
      let hDd : IsColimit (evd.mapCocone (colimit.cocone (Discrete.functor D_obj))) :=
        isColimitOfPreserves evd (colimit.isColimit (Discrete.functor D_obj))
      obtain ⟨i, y₁, rfl⟩ := types_coproduct_surj _ hCd x₁
      obtain ⟨j, y₂, rfl⟩ := types_coproduct_surj _ hCd x₂
      have heq2 : (Limits.Sigma.ι D_obj i).app d ((F i ◁ Λ[n i + 1, b i].ι).app d y₁) =
          (Limits.Sigma.ι D_obj j).app d ((F j ◁ Λ[n j + 1, b j].ι).app d y₂) := by
        have h1 := ConcreteCategory.congr_hom (congr_app (Limits.Sigma.ι_map (fun k => F k ◁ Λ[n k + 1, b k].ι) i) d) y₁
        have h2 := ConcreteCategory.congr_hom (congr_app (Limits.Sigma.ι_map (fun k => F k ◁ Λ[n k + 1, b k].ι) j) d) y₂
        exact h1.symm.trans (hx.trans h2)
      obtain rfl : i = j := types_coproduct_inj_tag _ hDd heq2
      have hy_hom := types_coproduct_inj_same _ hDd heq2
      haveI : Mono (F i ◁ Λ[n i + 1, b i].ι) := hmono i
      haveI : Mono ((F i ◁ Λ[n i + 1, b i].ι).app d) := inferInstance
      have hy : y₁ = y₂ := (mono_iff_injective _).1 inferInstance hy_hom
      subst hy
      rfl
    exact @NatTrans.mono_of_mono_app _ _ _ _ _ _ m' this
  have hj_mono : Mono j := by
    have : (MorphismProperty.monomorphisms SSet.{0}) j :=
      MorphismProperty.of_isPushout poZ (inferInstanceAs (Mono m'))
    exact this
  have hvk := (Adhesive.van_kampen c.isPushout.flip m' g₁' g₂' j pC pD p₁ p₂
    hsqC_pb.flip hsqg_pb ⟨hp₂r⟩ ⟨hp₂l⟩ poZ.flip.toCommSq).mp poZ.flip
  have hpb_right : IsPullback g₂' pD p₂ c.g₂ := hvk.1
  have hpb_left : IsPullback j p₁ p₂ h := hvk.2
  have hpb_cell : ∀ i, IsPullback (Limits.Sigma.ι D_obj i ≫ g₂') (snd (F i) Δ[n i + 1]) p₂
      ((e₂ i).inv ≫ c.cell i) := fun i => by
    have h1 : IsPullback (Limits.Sigma.ι D_obj i) (snd (F i) Δ[n i + 1] ≫ (e₂ i).inv) pD (c.cofan₂.inj i) :=
      sset_coproduct_isPullback_inj c.cofan₂ c.isColimit₂
        (fun k => snd (F k) Δ[n k + 1] ≫ (e₂ k).inv) i
    have h2 : IsPullback (Limits.Sigma.ι D_obj i ≫ g₂') (snd (F i) Δ[n i + 1] ≫ (e₂ i).inv) p₂
        (c.cofan₂.inj i ≫ c.g₂) :=
      h1.paste_horiz hpb_right
    refine h2.of_iso (Iso.refl _) (Iso.refl _) (e₂ i) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp [c.cell_def i])
  have hbase_dich : ∀ {m : ℕ} (v : Δ[m] ⟶ Y₂),
      (∃ v₁ : Δ[m] ⟶ Y₁, v₁ ≫ h = v) ∨
      (∃ (i : c.ι) (vᵢ : Δ[m] ⟶ Δ[n i + 1]), vᵢ ≫ (e₂ i).inv ≫ c.cell i = v) := by
    intro m v
    let y : Y₂.obj (op ⦋m⦌) := SSet.yonedaEquiv v
    let evm := (evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋m⦌)
    let hc₂d : IsColimit (evm.mapCocone c.cofan₂) :=
      isColimitOfPreserves evm c.isColimit₂
    let poYd : IsPushout (c.g₁.app (op ⦋m⦌)) (c.m.app (op ⦋m⦌))
        (h.app (op ⦋m⦌)) (c.g₂.app (op ⦋m⦌)) :=
      c.isPushout.map evm
    have hsurj : (y ∈ Set.range (h.app (op ⦋m⦌))) ∨ (y ∈ Set.range (c.g₂.app (op ⦋m⦌))) := by
      have heq : TypeCat.ofHom (fun z : Y₂.obj (op ⦋m⦌) =>
            decide (z ∈ Set.range (h.app (op ⦋m⦌)) ∨ z ∈ Set.range (c.g₂.app (op ⦋m⦌)))) =
          TypeCat.ofHom (fun _ => true) := by
        apply poYd.hom_ext
        · ext y₁; exact decide_eq_true (Or.inl ⟨y₁, rfl⟩)
        · ext yD; exact decide_eq_true (Or.inr ⟨yD, rfl⟩)
      exact of_decide_eq_true (congr_arg (fun f : Y₂.obj (op ⦋m⦌) ⟶ Bool => f y) heq)
    rcases hsurj with ⟨y₁, hy₁⟩ | ⟨yD, hyD⟩
    · refine Or.inl ⟨SSet.yonedaEquiv.symm y₁, ?_⟩
      apply SSet.yonedaEquiv.injective
      change SSet.yonedaEquiv (SSet.yonedaEquiv.symm y₁ ≫ h) = y
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hy₁]
    · obtain ⟨i, y_raw, rfl⟩ := types_coproduct_surj _ hc₂d yD
      let vᵢ : Δ[m] ⟶ Δ[n i + 1] := SSet.yonedaEquiv.symm ((e₂ i).hom.app (op ⦋m⦌) y_raw)
      refine Or.inr ⟨i, vᵢ, ?_⟩
      apply SSet.yonedaEquiv.injective
      change SSet.yonedaEquiv (vᵢ ≫ (e₂ i).inv ≫ c.cell i) = y
      rw [SSet.yonedaEquiv_comp]
      dsimp [vᵢ]
      rw [Equiv.apply_symm_apply]
      have hcell : ((e₂ i).inv ≫ c.cell i).app (op ⦋m⦌) ((e₂ i).hom.app (op ⦋m⦌) y_raw) =
          (c.g₂.app (op ⦋m⦌)) ((c.cofan₂.inj i).app (op ⦋m⦌) y_raw) := by
        have h1 := ConcreteCategory.congr_hom (congr_app (e₂ i).hom_inv_id (op ⦋m⦌)) y_raw
        change (e₂ i).inv.app (op ⦋m⦌) ((e₂ i).hom.app (op ⦋m⦌) y_raw) = y_raw at h1
        calc ((e₂ i).inv ≫ c.cell i).app (op ⦋m⦌) ((e₂ i).hom.app (op ⦋m⦌) y_raw)
            = (c.cell i).app (op ⦋m⦌) ((e₂ i).inv.app (op ⦋m⦌) ((e₂ i).hom.app (op ⦋m⦌) y_raw)) := rfl
          _ = (c.cell i).app (op ⦋m⦌) y_raw := by rw [h1]
          _ = (c.g₂.app (op ⦋m⦌)) ((c.cofan₂.inj i).app (op ⦋m⦌) y_raw) :=
              ConcreteCategory.congr_hom (congr_app (c.cell_def i) (op ⦋m⦌)) y_raw
      exact hcell.trans hyD
  have hp₂_fib : Fibration p₂ := by
    rw [HomotopicalAlgebra.fibration_iff]
    intro A B k hk
    simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hk
    obtain ⟨m, hmb⟩ := hk
    rcases hmb with ⟨r⟩
    refine ⟨fun {u v} sq => ?_⟩
    rcases hbase_dich v with ⟨v₁, rfl⟩ | ⟨i, vᵢ, rfl⟩
    · let u₁ : (Λ[m + 1, r] : SSet.{0}) ⟶ Z₁ :=
        hpb_left.lift u (Λ[m + 1, r].ι ≫ v₁) (by rw [sq.w, Category.assoc])
      have hl_prop : HasLiftingProperty Λ[m + 1, r].ι p₁ :=
        (HomotopicalAlgebra.fibration_iff p₁).1 inferInstance _ (SSet.modelCategoryQuillen.horn_ι_mem_J _ _)
      let sq₁ : CommSq u₁ Λ[m + 1, r].ι p₁ v₁ := ⟨by simp [u₁]⟩
      refine ⟨⟨{
        l := sq₁.lift ≫ j
        fac_left := by rw [← Category.assoc, sq₁.fac_left]; simp [u₁]
        fac_right := by rw [Category.assoc, hp₂l, ← Category.assoc, sq₁.fac_right] }⟩⟩
    · let uᵢ : (Λ[m + 1, r] : SSet.{0}) ⟶ F i ⊗ Δ[n i + 1] :=
        (hpb_cell i).lift u (Λ[m + 1, r].ι ≫ vᵢ) (by rw [sq.w, Category.assoc])
      have hfib_prod : Fibration (snd (F i) Δ[n i + 1]) := by
        rw [HomotopicalAlgebra.fibration_iff]
        intro A' B' k' hk'
        exact ⟨fun {u' v'} sq' => by
          have hl : HasLiftingProperty k' (terminal.from (F i)) :=
            (HomotopicalAlgebra.fibration_iff _).1 (hF_kan i) k' hk'
          let sqF : CommSq (u' ≫ fst (F i) _) k' (terminal.from (F i)) (terminal.from B') :=
            ⟨terminalIsTerminal.hom_ext _ _⟩
          exact ⟨⟨{
            l := CartesianMonoidalCategory.lift sqF.lift v'
            fac_left := by apply CartesianMonoidalCategory.hom_ext <;> simp [sqF.fac_left, sq'.w]
            fac_right := by simp }⟩⟩⟩
      have hl_prop : HasLiftingProperty Λ[m + 1, r].ι (snd (F i) Δ[n i + 1]) :=
        (HomotopicalAlgebra.fibration_iff _).1 hfib_prod _ (SSet.modelCategoryQuillen.horn_ι_mem_J _ _)
      let sqᵢ : CommSq uᵢ Λ[m + 1, r].ι (snd (F i) Δ[n i + 1]) vᵢ := ⟨by simp [uᵢ]⟩
      refine ⟨⟨{
        l := sqᵢ.lift ≫ Limits.Sigma.ι D_obj i ≫ g₂'
        fac_left := by rw [← Category.assoc, sqᵢ.fac_left]; simp [uᵢ]
        fac_right := by
          calc (sqᵢ.lift ≫ Limits.Sigma.ι D_obj i ≫ g₂') ≫ p₂
              = sqᵢ.lift ≫ (Limits.Sigma.ι D_obj i ≫ g₂') ≫ p₂ := by simp only [Category.assoc]
            _ = sqᵢ.lift ≫ snd (F i) Δ[n i + 1] ≫ (e₂ i).inv ≫ c.cell i := by
                rw [(hpb_cell i).w]
            _ = vᵢ ≫ (e₂ i).inv ≫ c.cell i := by rw [← Category.assoc, sqᵢ.fac_right] }⟩⟩
  have hp₂_min : Minimal p₂ := by
    intro m x y hxy
    rcases hxy with ⟨hp_eq, hbd_eq, H, hH0, hH1, hHbd, hHp⟩
    let vx : Δ[m] ⟶ Y₂ := SSet.yonedaEquiv.symm x ≫ p₂
    have hvy : SSet.yonedaEquiv.symm y ≫ p₂ = vx := hp_eq.symm
    rcases hbase_dich vx with ⟨v₁, hv₁⟩ | ⟨i, vᵢ, hvᵢ⟩
    · let x₁_hom : Δ[m] ⟶ Z₁ := hpb_left.lift (SSet.yonedaEquiv.symm x) v₁ hv₁.symm
      let y₁_hom : Δ[m] ⟶ Z₁ := hpb_left.lift (SSet.yonedaEquiv.symm y) v₁ (hvy.trans hv₁.symm)
      let H₁ : Δ[m] ⊗ Δ[1] ⟶ Z₁ := hpb_left.lift H (fst Δ[m] Δ[1] ≫ v₁) (by
        rw [hHp, Category.assoc, hv₁])
      have hx₁_j : x₁_hom ≫ j = SSet.yonedaEquiv.symm x := hpb_left.lift_fst _ _ _
      have hy₁_j : y₁_hom ≫ j = SSet.yonedaEquiv.symm y := hpb_left.lift_fst _ _ _
      have hH₁_j : H₁ ≫ j = H := hpb_left.lift_fst _ _ _
      have hx₁ : SSet.yonedaEquiv.symm (SSet.yonedaEquiv x₁_hom) = x₁_hom := Equiv.symm_apply_apply _ _
      have hy₁ : SSet.yonedaEquiv.symm (SSet.yonedaEquiv y₁_hom) = y₁_hom := Equiv.symm_apply_apply _ _
      have hmin₁ := hp₁ m (SSet.yonedaEquiv x₁_hom) (SSet.yonedaEquiv y₁_hom) ⟨by
        have h1 := hpb_left.lift_snd (SSet.yonedaEquiv.symm x) v₁ hv₁.symm
        have h2 := hpb_left.lift_snd (SSet.yonedaEquiv.symm y) v₁ (hvy.trans hv₁.symm)
        rw [hx₁, hy₁, h1, h2], ?_, H₁, ?_, ?_, ?_, ?_⟩
      · apply SSet.yonedaEquiv.symm.injective
        rw [← hx₁_j, ← hy₁_j, ← hx₁, ← hy₁, hmin₁]
      · rw [← cancel_mono j, Category.assoc, Category.assoc, hx₁, hy₁, hx₁_j, hy₁_j]; exact hbd_eq
      · rw [← cancel_mono j, Category.assoc, hH₁_j, hx₁, hx₁_j]; exact hH0
      · rw [← cancel_mono j, Category.assoc, hH₁_j, hy₁, hy₁_j]; exact hH1
      · rw [← cancel_mono j, Category.assoc, Category.assoc, Category.assoc, hH₁_j, hx₁, hx₁_j]; exact hHbd
      · rw [hx₁, hpb_left.lift_snd, hpb_left.lift_snd]
    · let sqi := hpb_cell i
      let xᵢ_hom : Δ[m] ⟶ F i ⊗ Δ[n i + 1] := sqi.lift (SSet.yonedaEquiv.symm x) vᵢ hvᵢ.symm
      let yᵢ_hom : Δ[m] ⟶ F i ⊗ Δ[n i + 1] := sqi.lift (SSet.yonedaEquiv.symm y) vᵢ (hvy.trans hvᵢ.symm)
      let Hᵢ : Δ[m] ⊗ Δ[1] ⟶ F i ⊗ Δ[n i + 1] := sqi.lift H (fst Δ[m] Δ[1] ≫ vᵢ) (by
        rw [hHp, Category.assoc, hvᵢ])
      have hxᵢ_q : xᵢ_hom ≫ Limits.Sigma.ι D_obj i ≫ g₂' = SSet.yonedaEquiv.symm x := sqi.lift_fst _ _ _
      have hyᵢ_q : yᵢ_hom ≫ Limits.Sigma.ι D_obj i ≫ g₂' = SSet.yonedaEquiv.symm y := sqi.lift_fst _ _ _
      have hHᵢ_q : Hᵢ ≫ Limits.Sigma.ι D_obj i ≫ g₂' = H := sqi.lift_fst _ _ _
      have hxᵢ_s : xᵢ_hom ≫ snd (F i) Δ[n i + 1] = vᵢ := sqi.lift_snd _ _ _
      have hyᵢ_s : yᵢ_hom ≫ snd (F i) Δ[n i + 1] = vᵢ := sqi.lift_snd _ _ _
      have hHᵢ_s : Hᵢ ≫ snd (F i) Δ[n i + 1] = fst Δ[m] Δ[1] ≫ vᵢ := sqi.lift_snd _ _ _
      have hmin_prod : Minimal (snd (F i) Δ[n i + 1]) := by
        intro d a₁ a₂ ⟨hs, hbd, L, hL0, hL1, hLbd, hLp⟩
        have hfst_eq : (fst (F i) Δ[n i + 1]).app _ a₁ = (fst (F i) Δ[n i + 1]).app _ a₂ := by
          apply (hF_min i) d
          have ha₁ : SSet.yonedaEquiv.symm ((fst (F i) Δ[n i + 1]).app _ a₁) =
              SSet.yonedaEquiv.symm a₁ ≫ fst (F i) Δ[n i + 1] := yonedaEquiv_symm_comp' _ _
          have ha₂ : SSet.yonedaEquiv.symm ((fst (F i) Δ[n i + 1]).app _ a₂) =
              SSet.yonedaEquiv.symm a₂ ≫ fst (F i) Δ[n i + 1] := yonedaEquiv_symm_comp' _ _
          refine ⟨terminalIsTerminal.hom_ext _ _, ?_, L ≫ fst (F i) Δ[n i + 1], ?_, ?_, ?_,
            terminalIsTerminal.hom_ext _ _⟩
          · rw [ha₁, ha₂, ← Category.assoc, ← Category.assoc, hbd]
          · rw [← Category.assoc, hL0, ha₁]
          · rw [← Category.assoc, hL1, ha₂]
          · rw [← Category.assoc (∂Δ[d].ι ▷ Δ[1]), hLbd, Category.assoc, Category.assoc, ha₁]
        apply SSet.yonedaEquiv.symm.injective
        apply CartesianMonoidalCategory.hom_ext
        · calc SSet.yonedaEquiv.symm a₁ ≫ fst (F i) Δ[n i + 1]
              = SSet.yonedaEquiv.symm ((fst (F i) Δ[n i + 1]).app _ a₁) := (yonedaEquiv_symm_comp' _ _).symm
            _ = SSet.yonedaEquiv.symm ((fst (F i) Δ[n i + 1]).app _ a₂) := by rw [hfst_eq]
            _ = SSet.yonedaEquiv.symm a₂ ≫ fst (F i) Δ[n i + 1] := yonedaEquiv_symm_comp' _ _
        · exact hs
      have hminᵢ := hmin_prod m (SSet.yonedaEquiv xᵢ_hom) (SSet.yonedaEquiv yᵢ_hom) ⟨by
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hxᵢ_s, hyᵢ_s], ?_, Hᵢ, ?_, ?_, ?_, ?_⟩
      · apply SSet.yonedaEquiv.symm.injective
        rw [← hxᵢ_q, ← hyᵢ_q, ← Equiv.symm_apply_apply SSet.yonedaEquiv xᵢ_hom,
          ← Equiv.symm_apply_apply SSet.yonedaEquiv yᵢ_hom, hminᵢ]
      · apply sqi.hom_ext
        · simp only [Category.assoc, Equiv.symm_apply_apply, hxᵢ_q, hyᵢ_q, hbd_eq]
        · simp only [Category.assoc, Equiv.symm_apply_apply, hxᵢ_s, hyᵢ_s]
      · apply sqi.hom_ext
        · simp only [Category.assoc, hHᵢ_q, Equiv.symm_apply_apply, hxᵢ_q, hH0]
        · simp only [Category.assoc, hHᵢ_s, Equiv.symm_apply_apply, hxᵢ_s, ι₀_fst_assoc]
      · apply sqi.hom_ext
        · simp only [Category.assoc, hHᵢ_q, Equiv.symm_apply_apply, hyᵢ_q, hH1]
        · simp only [Category.assoc, hHᵢ_s, Equiv.symm_apply_apply, hyᵢ_s, ι₁_fst_assoc]
      · apply sqi.hom_ext
        · simp only [Category.assoc, hHᵢ_q, Equiv.symm_apply_apply, hxᵢ_q, hHbd]
        · simp only [Category.assoc, hHᵢ_s, Equiv.symm_apply_apply, hxᵢ_s, whiskerRight_fst_assoc]
      · simp only [hHᵢ_s, Equiv.symm_apply_apply, hxᵢ_s]
  exact ⟨Z₂, p₂, j, hp₂_fib, hp₂_min, hpb_left, hj_anod⟩

private lemma anodyneExtensions_le_monomorphisms :
    anodyneExtensions.{0} ≤ MorphismProperty.monomorphisms SSet.{0} := by
  rw [anodyneExtensions_eq_retracts_transfiniteCompositions,
    MorphismProperty.retracts_le_iff, MorphismProperty.transfiniteCompositions_le_iff,
    MorphismProperty.pushouts_le_iff, MorphismProperty.coproducts_le_iff]
  intro X Y i hi
  simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hi
  obtain ⟨n, ⟨b⟩⟩ := hi
  infer_instance

private lemma inH_of_homotopyEquiv {X Y : SSet.{0}} (f : X ⟶ Y) (g : Y ⟶ X)
    (hfg : f ≫ g = 𝟙 X) (H : Y ⊗ Δ[1] ⟶ Y)
    (hH0 : ι₀ ≫ H = 𝟙 Y) (hH1 : ι₁ ≫ H = g ≫ f) : InH f := by
  intro Q hQ
  have heqv : (HClass.precomp f Q) ∘ (HClass.precomp g Q) = id := by
    ext c
    obtain ⟨k, rfl⟩ := Quot.mk_surjective c
    change Quot.mk (HomotopyRel X Q) (f ≫ g ≫ k) = Quot.mk (HomotopyRel X Q) k
    rw [← Category.assoc, hfg, Category.id_comp]
  have heqv2 : (HClass.precomp g Q) ∘ (HClass.precomp f Q) = id := by
    ext c
    obtain ⟨k, rfl⟩ := Quot.mk_surjective c
    change Quot.mk (HomotopyRel Y Q) (g ≫ f ≫ k) = Quot.mk (HomotopyRel Y Q) k
    apply Quot.sound
    exact (homotopyRel_equivalence Y Q).symm ⟨mkHomotopy (H ≫ k)
      (by rw [← Category.assoc, hH0, Category.id_comp])
      (by rw [← Category.assoc, hH1, Category.assoc])⟩
  refine ⟨fun c₁ c₂ h => ?_, fun c => ⟨HClass.precomp g Q c, congr_fun heqv c⟩⟩
  calc c₁ = id c₁ := rfl
    _ = HClass.precomp g Q (HClass.precomp f Q c₁) := (congr_fun heqv2 c₁).symm
    _ = HClass.precomp g Q (HClass.precomp f Q c₂) := by rw [h]
    _ = c₂ := congr_fun heqv2 c₂

private structure MinChainNode (FY : ℕ ⥤ SSet.{0}) (n : ℕ) where
  Z : SSet.{0}
  p : Z ⟶ FY.obj n
  fib : Fibration p
  min : Minimal p

private lemma I_rlp_of_fibration_inH {Z Y : SSet.{0}} (p : Z ⟶ Y)
    [Fibration p] (hp : InH p) : SSet.modelCategoryQuillen.I.{0}.rlp p := by
  obtain ⟨M, i_sub, r_sub, hir, hfib_q, hmin_q, htriv_imp, ⟨H, hH0, hH1⟩⟩ :=
    minimal_retract_homotopy p
  let q : M ⟶ Y := i_sub ≫ p
  have hi_inH : InH i_sub := inH_of_homotopyEquiv i_sub r_sub hir H hH0 hH1
  have hq_inH : InH q := InH_twoOutOfThree.comp_mem _ _ hi_inH hp
  let tY := terminal.from Y
  let Y' := SmallObject.obj SSet.modelCategoryQuillen.J.{0} Cardinal.aleph0.{0} tY
  let jY : Y ⟶ Y' := SmallObject.ιObj SSet.modelCategoryQuillen.J.{0} Cardinal.aleph0.{0} tY
  let πY : Y' ⟶ ⊤_ SSet.{0} := SmallObject.πObj SSet.modelCategoryQuillen.J.{0} Cardinal.aleph0.{0} tY
  have hY'_kan : KanComplex Y' :=
    ⟨by
      rw [SSet.modelCategoryQuillen.fibrations_eq, Subsingleton.elim (terminal.from Y') πY]
      exact SmallObject.rlp_πObj SSet.modelCategoryQuillen.J.{0} Cardinal.aleph0.{0} tY⟩
  have hjY_anod : anodyneExtensions.{0} jY :=
    SmallObject.llp_rlp_ιObj SSet.modelCategoryQuillen.J.{0} Cardinal.aleph0.{0} tY
  let rc := SmallObject.relativeCellComplexιObj SSet.modelCategoryQuillen.J.{0} Cardinal.aleph0.{0} tY
  let e : ℕ ≃o Cardinal.aleph0.{0}.ord.ToType :=
    ULift.orderIso.{0}.symm.trans
      (OrderIso.ofRelIsoLT (Nonempty.some (by simp [← Ordinal.type_eq])))
  let FY : ℕ ⥤ SSet.{0} :=
    { obj := fun n => rc.F.obj (e n)
      map := fun {i j} h => rc.F.map (homOfLE (e.monotone (leOfHom h)))
      map_id := fun i => rc.F.map_id (e i)
      map_comp := fun _ _ => rc.F.map_comp _ _ }
  let eBot : Y ≅ FY.obj 0 := rc.isoBot.symm ≪≫ eqToIso (congrArg rc.F.obj e.map_bot.symm)
  let q₀ : M ⟶ FY.obj 0 := q ≫ eBot.hom
  have hfib_q0 : Fibration q₀ := inferInstance
  have hmin_q0 : Minimal q₀ := by
    have hsq_bot : IsPullback (𝟙 M) q₀ q eBot.inv :=
      IsPullback.of_horiz_isIso ⟨by simp [q₀]⟩
    exact minimal_isPullback hsq_bot hmin_q
  let buildStep : (n : ℕ) → (prev : MinChainNode FY n) →
      Σ' (next : MinChainNode FY (n + 1)) (step : prev.Z ⟶ next.Z),
        IsPullback step prev.p next.p (FY.map (homOfLE (Nat.le_succ n))) ∧ anodyneExtensions.{0} step :=
    fun n prev =>
      letI : Fibration prev.p := prev.fib
      let stepIso : CategoryTheory.Arrow.mk (rc.F.map (homOfLE (Order.le_succ (e n)))) ≅
          CategoryTheory.Arrow.mk (FY.map (homOfLE (Nat.le_succ n))) :=
        CategoryTheory.Arrow.isoMk (Iso.refl _) (eqToIso (congrArg rc.F.obj (e.map_succ n).symm)) (by
          dsimp [FY]
          rw [Category.id_comp]
          exact (functor_map_homOfLE_eqToHom rc.F (Order.le_succ (e n)) (e.map_succ n).symm
            (e.monotone (Nat.le_succ n))).symm)
      have hn_not_max : ¬ IsMax (e n) := fun hmax =>
        (e.strictMono (Nat.lt_succ_self n)).not_ge (hmax (e.monotone (Nat.le_succ n)))
      let cells := HomotopicalAlgebra.AttachCells.ofArrowIso
        (rc.attachCells (e n) hn_not_max) stepIso
      let ex := extend_minimal_step prev.p prev.min cells
      ⟨⟨Classical.choose ex,
        Classical.choose (Classical.choose_spec ex),
        Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec ex))),
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec ex)))).1⟩,
       Classical.choose (Classical.choose_spec (Classical.choose_spec ex)),
       (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec ex)))).2.1,
       (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec ex)))).2.2⟩
  let chain : (n : ℕ) → MinChainNode FY n :=
    Nat.rec ⟨M, q₀, hfib_q0, hmin_q0⟩ (fun n prev => (buildStep n prev).1)
  let stepHom (n : ℕ) : (chain n).Z ⟶ (chain (n + 1)).Z := (buildStep n (chain n)).2.1
  have hstep_pb (n : ℕ) : IsPullback (stepHom n) (chain n).p (chain (n + 1)).p
      (FY.map (homOfLE (Nat.le_succ n))) := (buildStep n (chain n)).2.2.1
  have hstep_anod (n : ℕ) : anodyneExtensions.{0} (stepHom n) := (buildStep n (chain n)).2.2.2
  let shiftHom (i : ℕ) : ∀ d : ℕ, (chain i).Z ⟶ (chain (i + d)).Z :=
    Nat.rec (𝟙 (chain i).Z) (fun d ih => ih ≫ stepHom (i + d))
  have hshift_comm : ∀ (i d : ℕ),
      shiftHom i d ≫ (chain (i + d)).p = (chain i).p ≫ FY.map (homOfLE (Nat.le_add_right i d)) := by
    intro i d
    induction d with
    | zero =>
      dsimp [shiftHom]
      rw [FY.map_id, Category.id_comp, Category.comp_id]
    | succ d ih =>
      calc (shiftHom i d ≫ stepHom (i + d)) ≫ (chain (i + d + 1)).p
          = shiftHom i d ≫ stepHom (i + d) ≫ (chain (i + d + 1)).p := Category.assoc _ _ _
        _ = shiftHom i d ≫ (chain (i + d)).p ≫ FY.map (homOfLE (Nat.le_succ (i + d))) := by
            rw [(hstep_pb (i + d)).w]
        _ = (chain i).p ≫ FY.map (homOfLE (Nat.le_add_right i d)) ≫
              FY.map (homOfLE (Nat.le_succ (i + d))) := by rw [← Category.assoc, ih, Category.assoc]
        _ = (chain i).p ≫ FY.map (homOfLE (Nat.le_add_right i (d + 1))) := by
            rw [← FY.map_comp]
  have hstep_eq : ∀ {a b : ℕ} (hab : a = b),
      stepHom a = eqToHom (congrArg (fun k => (chain k).Z) hab) ≫ stepHom b ≫
        eqToHom (congrArg (fun k => (chain k).Z) (congrArg (· + 1) hab.symm)) := fun hab => by
    subst hab; simp
  have hshift_add : ∀ (i d₁ d₂ : ℕ),
      shiftHom i (d₁ + d₂) =
        shiftHom i d₁ ≫ shiftHom (i + d₁) d₂ ≫ eqToHom (congrArg (fun k => (chain k).Z) (Nat.add_assoc i d₁ d₂)) := by
    intro i d₁ d₂
    induction d₂ with
    | zero =>
      dsimp [shiftHom]
      simp
    | succ d₂ ih =>
      change shiftHom i (d₁ + d₂) ≫ stepHom (i + (d₁ + d₂)) =
        shiftHom i d₁ ≫ (shiftHom (i + d₁) d₂ ≫ stepHom (i + d₁ + d₂)) ≫
          eqToHom (congrArg (fun k => (chain k).Z) (Nat.add_assoc i d₁ (d₂ + 1)))
      rw [ih]
      simp only [Category.assoc]
      congr 2
      rw [hstep_eq (Nat.add_assoc i d₁ d₂).symm]
      simp [Category.assoc]
  have hcomp_aux : ∀ {i j k : ℕ} (d₁ d₂ d₃ : ℕ) (hd₁ : i + d₁ = j) (hd₂ : j + d₂ = k) (hd₃ : i + d₃ = k),
      (shiftHom i d₁ ≫ eqToHom (congrArg (fun r => (chain r).Z) hd₁)) ≫
        (shiftHom j d₂ ≫ eqToHom (congrArg (fun r => (chain r).Z) hd₂)) =
      shiftHom i d₃ ≫ eqToHom (congrArg (fun r => (chain r).Z) hd₃) := by
    intro i j k d₁ d₂ d₃ hd₁ hd₂ hd₃
    subst hd₁ hd₂
    have h : d₃ = d₁ + d₂ := Nat.add_left_cancel (hd₃.trans (Nat.add_assoc i d₁ d₂))
    subst h
    rw [hshift_add i d₁ d₂]
    simp [Category.assoc]
  have hnat_aux : ∀ {i j : ℕ} (d : ℕ) (hd : i + d = j) (h : i ≤ j),
      (shiftHom i d ≫ eqToHom (congrArg (fun r => (chain r).Z) hd)) ≫ (chain j).p =
        (chain i).p ≫ FY.map (homOfLE h) := by
    intro i j d hd h
    subst hd
    rw [eqToHom_refl, Category.comp_id, hshift_comm i d]
  let Z_seq : ℕ ⥤ SSet.{0} :=
    { obj := fun n => (chain n).Z
      map := fun {i j} h =>
        shiftHom i (j - i) ≫ eqToHom (congrArg (fun k => (chain k).Z) (Nat.add_sub_of_le (leOfHom h)))
      map_id := fun i => by
        have h : ∀ (d : ℕ) (hd : d = 0) (he : i + d = i),
            shiftHom i d ≫ eqToHom (congrArg (fun k => (chain k).Z) he) = 𝟙 (chain i).Z := by
          intro d hd he; subst hd; rw [eqToHom_refl, Category.comp_id]; rfl
        exact h (i - i) (Nat.sub_self i) (Nat.add_sub_of_le (le_refl i))
      map_comp := fun {i j k} h₁ h₂ =>
        (hcomp_aux (j - i) (k - j) (k - i)
          (Nat.add_sub_of_le (leOfHom h₁)) (Nat.add_sub_of_le (leOfHom h₂))
          (Nat.add_sub_of_le (le_trans (leOfHom h₁) (leOfHom h₂)))).symm }
  let p_seq : Z_seq ⟶ FY :=
    { app := fun n => (chain n).p
      naturality := fun {i j} h => by
        dsimp [Z_seq]
        rw [hnat_aux (j - i) (Nat.add_sub_of_le (leOfHom h)) (leOfHom h),
          Subsingleton.elim (homOfLE (leOfHom h)) h] }
  have hzero_pb : ∀ n : ℕ, IsPullback (Z_seq.map (homOfLE (Nat.zero_le n))) (chain 0).p
      (chain n).p (FY.map (homOfLE (Nat.zero_le n))) := by
    intro n
    induction n with
    | zero =>
      rw [Subsingleton.elim (homOfLE (Nat.zero_le 0)) (𝟙 0), Z_seq.map_id, FY.map_id]
      exact IsPullback.of_horiz_isIso ⟨by simp⟩
    | succ n ih =>
      have hcomp_Z : Z_seq.map (homOfLE (Nat.zero_le (n + 1))) =
          Z_seq.map (homOfLE (Nat.zero_le n)) ≫ stepHom n := by
        calc Z_seq.map (homOfLE (Nat.zero_le (n + 1)))
            = Z_seq.map (homOfLE (Nat.zero_le n) ≫ homOfLE (Nat.le_succ n)) := rfl
          _ = Z_seq.map (homOfLE (Nat.zero_le n)) ≫ Z_seq.map (homOfLE (Nat.le_succ n)) := Z_seq.map_comp _ _
          _ = Z_seq.map (homOfLE (Nat.zero_le n)) ≫ stepHom n := by
              congr 1
              dsimp [Z_seq]
              have h : ∀ (d : ℕ) (hd : d = 1) (he : n + d = n + 1),
                  shiftHom n d ≫ eqToHom (congrArg (fun k => (chain k).Z) he) = stepHom n := by
                intro d hd he; subst hd; rw [eqToHom_refl, Category.comp_id]
                change 𝟙 _ ≫ stepHom n = stepHom n; simp
              exact h (n + 1 - n) (by omega) (Nat.add_sub_of_le (Nat.le_succ n))
      have hcomp_Y : FY.map (homOfLE (Nat.zero_le (n + 1))) =
          FY.map (homOfLE (Nat.zero_le n)) ≫ FY.map (homOfLE (Nat.le_succ n)) :=
        FY.map_comp (homOfLE (Nat.zero_le n)) (homOfLE (Nat.le_succ n))
      rw [hcomp_Z, hcomp_Y]
      exact ih.paste_horiz (hstep_pb n)
  let M' : SSet.{0} := colimit Z_seq
  have heq_cocone_app : ∀ {a b : Cardinal.aleph0.{0}.ord.ToType} (h : a = b) (c : Cocone rc.F),
      eqToHom (congrArg rc.F.obj h) ≫ c.ι.app b = c.ι.app a := fun h c => by subst h; simp
  have heq_map_eq : ∀ {a₁ a₂ b₁ b₂ : Cardinal.aleph0.{0}.ord.ToType}
      (f : a₁ ⟶ b₁) (g : a₂ ⟶ b₂) (ha : a₁ = a₂) (hb : b₁ = b₂),
      rc.F.map f ≫ eqToHom (congrArg rc.F.obj hb) = eqToHom (congrArg rc.F.obj ha) ≫ rc.F.map g :=
    fun f g ha hb => by subst ha hb; simp [Subsingleton.elim f g]
  let iY0 : FY.obj 0 ⟶ Y' := rc.incl.app (e 0)
  have hjY_eq : eBot.hom ≫ iY0 = jY := by
    dsimp [iY0, eBot]
    calc (rc.isoBot.inv ≫ eqToHom (congrArg rc.F.obj e.map_bot.symm)) ≫ rc.incl.app (e 0)
        = rc.isoBot.inv ≫ eqToHom (congrArg rc.F.obj e.map_bot.symm) ≫ rc.incl.app (e 0) :=
          Category.assoc _ _ _
      _ = rc.isoBot.inv ≫ rc.incl.app ⊥ := by
          congr 1
          exact heq_cocone_app e.map_bot.symm { pt := Y', ι := rc.incl }
      _ = jY := rc.fac
  let FY_cocone : Cocone FY :=
    { pt := Y'
      ι :=
        { app := fun n => rc.incl.app (e n)
          naturality := fun {i j} f => by
            dsimp [FY]
            exact rc.incl.naturality (homOfLE (e.monotone (leOfHom f))) } }
  have hFY_colim : IsColimit FY_cocone :=
    { desc := fun s => rc.isColimit.desc
        { pt := s.pt
          ι :=
            { app := fun a => eqToHom (congrArg rc.F.obj (e.apply_symm_apply a).symm) ≫ s.ι.app (e.symm a)
              naturality := fun {a b} f => by
                dsimp
                have hle : e.symm a ≤ e.symm b := e.symm.monotone (leOfHom f)
                have hnat := s.ι.naturality (homOfLE hle)
                dsimp [FY] at hnat
                rw [Category.comp_id] at hnat
                calc rc.F.map f ≫ eqToHom (congrArg rc.F.obj (e.apply_symm_apply b).symm) ≫ s.ι.app (e.symm b)
                    = (rc.F.map f ≫ eqToHom (congrArg rc.F.obj (e.apply_symm_apply b).symm)) ≫ s.ι.app (e.symm b) :=
                        (Category.assoc _ _ _).symm
                  _ = (eqToHom (congrArg rc.F.obj (e.apply_symm_apply a).symm) ≫
                        rc.F.map (homOfLE (e.monotone hle))) ≫ s.ι.app (e.symm b) := by
                        rw [heq_map_eq f (homOfLE (e.monotone hle))
                          (e.apply_symm_apply a).symm (e.apply_symm_apply b).symm]
                  _ = eqToHom (congrArg rc.F.obj (e.apply_symm_apply a).symm) ≫
                        rc.F.map (homOfLE (e.monotone hle)) ≫ s.ι.app (e.symm b) := Category.assoc _ _ _
                  _ = eqToHom (congrArg rc.F.obj (e.apply_symm_apply a).symm) ≫ s.ι.app (e.symm a) := by
                        rw [hnat] } }
      fac := fun s n => by
        dsimp [FY_cocone]
        rw [rc.isColimit.fac]
        dsimp
        have hfac_aux : ∀ {k : ℕ} (hk : k = n) (hobj : FY.obj n = FY.obj k),
            eqToHom hobj ≫ s.ι.app k = s.ι.app n := by
          intro k hk hobj; subst hk; simp
        exact hfac_aux (e.symm_apply_apply n) _
      uniq := fun s m hm => by
        apply rc.isColimit.hom_ext
        intro a
        rw [rc.isColimit.fac]
        dsimp
        have ha := hm (e.symm a)
        dsimp [FY_cocone] at ha
        calc rc.incl.app a ≫ m
            = (eqToHom (congrArg rc.F.obj (e.apply_symm_apply a).symm) ≫
                rc.incl.app (e (e.symm a))) ≫ m := by
                rw [heq_cocone_app (e.apply_symm_apply a).symm { pt := Y', ι := rc.incl }]
          _ = eqToHom (congrArg rc.F.obj (e.apply_symm_apply a).symm) ≫
                (rc.incl.app (e (e.symm a)) ≫ m) := Category.assoc _ _ _
          _ = eqToHom (congrArg rc.F.obj (e.apply_symm_apply a).symm) ≫ s.ι.app (e.symm a) :=
                congrArg (eqToHom (congrArg rc.F.obj (e.apply_symm_apply a).symm) ≫ ·) ha }
  let descY' : colimit FY ⟶ Y' := (colimit.isColimit FY).coconePointUniqueUpToIso hFY_colim |>.hom
  have hdescY'_ι : ∀ n, colimit.ι FY n ≫ descY' = rc.incl.app (e n) := fun n =>
    (colimit.isColimit FY).comp_coconePointUniqueUpToIso_hom hFY_colim n
  let q'_alt : M' ⟶ Y' := colimMap p_seq ≫ descY'
  have h_comm : colimit.ι Z_seq 0 ≫ q'_alt = q ≫ jY := by
    calc colimit.ι Z_seq 0 ≫ colimMap p_seq ≫ descY'
        = (colimit.ι Z_seq 0 ≫ colimMap p_seq) ≫ descY' := (Category.assoc _ _ _).symm
      _ = (p_seq.app 0 ≫ colimit.ι FY 0) ≫ descY' := by rw [ι_colimMap]
      _ = (chain 0).p ≫ colimit.ι FY 0 ≫ descY' := Category.assoc _ _ _
      _ = q₀ ≫ iY0 := by rw [hdescY'_ι 0]; rfl
      _ = q ≫ eBot.hom ≫ iY0 := Category.assoc _ _ _
      _ = q ≫ jY := by rw [hjY_eq]
  have hfib_q' : Fibration q'_alt := by
    rw [HomotopicalAlgebra.fibration_iff]
    intro A B k hk
    simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hk
    obtain ⟨m, hmb⟩ := hk
    rcases hmb with ⟨r_horn⟩
    refine ⟨fun {u v} sq => ?_⟩
    haveI : IsFinitelyPresentable.{0} (Λ[m + 1, r_horn] : SSet.{0}) := inferInstance
    haveI : IsFinitelyPresentable.{0} (Δ[m + 1] : SSet.{0}) := inferInstance
    obtain ⟨k₁, u₁, hu₁⟩ := IsFinitelyPresentable.exists_hom_of_isColimit (colimit.isColimit Z_seq) u
    change u₁ ≫ colimit.ι Z_seq k₁ = u at hu₁
    obtain ⟨k₂, v₂, hv₂⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hFY_colim v
    let k₀ := max k₁ k₂
    let u₀ : (Λ[m + 1, r_horn] : SSet.{0}) ⟶ Z_seq.obj k₀ :=
      u₁ ≫ Z_seq.map (homOfLE (le_max_left k₁ k₂))
    let v₀ : Δ[m + 1] ⟶ FY.obj k₀ :=
      v₂ ≫ FY.map (homOfLE (le_max_right k₁ k₂))
    have hu₀ : u₀ ≫ colimit.ι Z_seq k₀ = u := by
      dsimp [u₀]; rw [Category.assoc, colimit.w, hu₁]
    have hv₀ : v₀ ≫ FY_cocone.ι.app k₀ = v := by
      dsimp [v₀]; rw [Category.assoc, FY_cocone.w, hv₂]
    have heq_colim : (u₀ ≫ p_seq.app k₀) ≫ FY_cocone.ι.app k₀ =
        (Λ[m + 1, r_horn].ι ≫ v₀) ≫ FY_cocone.ι.app k₀ := by
      calc (u₀ ≫ p_seq.app k₀) ≫ FY_cocone.ι.app k₀
          = u₀ ≫ p_seq.app k₀ ≫ colimit.ι FY k₀ ≫ descY' := by
              rw [Category.assoc, hdescY'_ι k₀]
        _ = u₀ ≫ (colimit.ι Z_seq k₀ ≫ colimMap p_seq) ≫ descY' := by
            rw [Category.assoc (colimit.ι Z_seq k₀), ι_colimMap_assoc]
        _ = (u₀ ≫ colimit.ι Z_seq k₀) ≫ q'_alt := by simp only [q'_alt, Category.assoc]
        _ = u ≫ q'_alt := by rw [hu₀]
        _ = Λ[m + 1, r_horn].ι ≫ v := sq.w
        _ = (Λ[m + 1, r_horn].ι ≫ v₀) ≫ FY_cocone.ι.app k₀ := by rw [Category.assoc, hv₀]
    obtain ⟨k', f₁, f₂, heq_k'⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hFY_colim
      (u₀ ≫ p_seq.app k₀) (Λ[m + 1, r_horn].ι ≫ v₀) heq_colim
    let u' : (Λ[m + 1, r_horn] : SSet.{0}) ⟶ Z_seq.obj k' := u₀ ≫ Z_seq.map f₁
    let v' : Δ[m + 1] ⟶ FY.obj k' := v₀ ≫ FY.map f₂
    have hw' : u' ≫ (chain k').p = Λ[m + 1, r_horn].ι ≫ v' := by
      calc u' ≫ p_seq.app k'
          = u₀ ≫ Z_seq.map f₁ ≫ p_seq.app k' := Category.assoc _ _ _
        _ = (u₀ ≫ p_seq.app k₀) ≫ FY.map f₁ := by rw [p_seq.naturality]; simp only [Category.assoc]
        _ = (Λ[m + 1, r_horn].ι ≫ v₀) ≫ FY.map f₂ := heq_k'
        _ = Λ[m + 1, r_horn].ι ≫ v' := Category.assoc _ _ _
    haveI : Fibration (chain k').p := (chain k').fib
    have hl_prop : HasLiftingProperty Λ[m + 1, r_horn].ι (chain k').p :=
      (HomotopicalAlgebra.fibration_iff (chain k').p).1 inferInstance _
        (SSet.modelCategoryQuillen.horn_ι_mem_J _ _)
    let sq' : CommSq u' Λ[m + 1, r_horn].ι (chain k').p v' := ⟨hw'⟩
    refine ⟨⟨{
      l := sq'.lift ≫ colimit.ι Z_seq k'
      fac_left := by
        rw [← Category.assoc, sq'.fac_left]
        dsimp [u']
        rw [Category.assoc, colimit.w, hu₀]
      fac_right := by
        calc (sq'.lift ≫ colimit.ι Z_seq k') ≫ q'_alt
            = sq'.lift ≫ (colimit.ι Z_seq k' ≫ colimMap p_seq) ≫ descY' := by simp [q'_alt, Category.assoc]
          _ = sq'.lift ≫ (chain k').p ≫ FY_cocone.ι.app k' := by
              rw [ι_colimMap, Category.assoc, hdescY'_ι k']
          _ = v' ≫ FY_cocone.ι.app k' := by rw [← Category.assoc, sq'.fac_right]
          _ = v₀ ≫ FY.map f₂ ≫ FY_cocone.ι.app k' := by dsimp [v']; rw [Category.assoc]
          _ = v := by rw [FY_cocone.w, hv₀] }⟩⟩
  have hιZ_anod : anodyneExtensions.{0} (colimit.ι Z_seq 0) := by
    let tc : MorphismProperty.TransfiniteCompositionOfShape anodyneExtensions.{0} ℕ (colimit.ι Z_seq 0) :=
      { F := Z_seq
        isoBot := Iso.refl M
        incl := (colimit.cocone Z_seq).ι
        isColimit := colimit.isColimit Z_seq
        fac := Category.id_comp (colimit.ι Z_seq 0)
        map_mem := fun n _ => by
          have : Z_seq.map (homOfLE (Order.le_succ n)) = stepHom n := by
            dsimp [Z_seq]
            have h : ∀ (d : ℕ) (hd : d = 1) (he : n + d = n + 1),
                shiftHom n d ≫ eqToHom (congrArg (fun k => (chain k).Z) he) = stepHom n := by
              intro d hd he; subst hd; rw [eqToHom_refl, Category.comp_id]
              change 𝟙 _ ≫ stepHom n = stepHom n; simp
            exact h (n + 1 - n) (by omega) (Nat.add_sub_of_le (Nat.le_succ n))
          rw [this]
          exact hstep_anod n }
    exact MorphismProperty.transfiniteCompositionsOfShape_le anodyneExtensions.{0} ℕ _ ⟨tc⟩
  have hιZ_inH : InH (colimit.ι Z_seq 0) := anodyne_le_InH _ hιZ_anod
  have hjY_inH : InH jY := anodyne_le_InH _ hjY_anod
  have hq'_inH : InH q'_alt := by
    have hcomp : InH (q ≫ jY) := InH_twoOutOfThree.comp_mem _ _ hq_inH hjY_inH
    rw [← h_comm] at hcomp
    exact InH_twoOutOfThree.of_precomp _ _ hιZ_inH hcomp
  have hq'_triv : SSet.modelCategoryQuillen.I.{0}.rlp q'_alt :=
    fibrant_trivialFib_of_inH q'_alt hq'_inH
  have hpb_colim : IsPullback (colimit.ι Z_seq 0) q q'_alt jY := by
    refine sset_isPullback_of_existsUnique (colimit.ι Z_seq 0) q q'_alt jY h_comm (fun d z' y₀ heq => ?_)
    let evd := (evaluation SimplexCategoryᵒᵖ (Type 0)).obj d
    have hZd : IsColimit (evd.mapCocone (colimit.cocone Z_seq)) :=
      isColimitOfPreserves evd (colimit.isColimit Z_seq)
    have hYd : IsColimit (evd.mapCocone FY_cocone) := isColimitOfPreserves evd hFY_colim
    obtain ⟨n, zₙ, rfl⟩ := Types.jointly_surjective_of_isColimit hZd z'
    have heq_y : (FY_cocone.ι.app n).app d ((chain n).p.app d zₙ) =
        (FY_cocone.ι.app 0).app d (eBot.hom.app d y₀) := by
      have h1 : (q'_alt.app d ((colimit.ι Z_seq n).app d zₙ)) = (FY_cocone.ι.app n).app d ((chain n).p.app d zₙ) := by
        have hm : colimit.ι Z_seq n ≫ q'_alt = (chain n).p ≫ FY_cocone.ι.app n := by
          calc colimit.ι Z_seq n ≫ colimMap p_seq ≫ descY'
              = (colimit.ι Z_seq n ≫ colimMap p_seq) ≫ descY' := (Category.assoc _ _ _).symm
            _ = (chain n).p ≫ colimit.ι FY n ≫ descY' := by rw [Category.assoc, ι_colimMap_assoc]
            _ = (chain n).p ≫ FY_cocone.ι.app n := by rw [hdescY'_ι n]
        exact ConcreteCategory.congr_hom (congr_app hm d) zₙ
      have h2 : jY.app d y₀ = (FY_cocone.ι.app 0).app d (eBot.hom.app d y₀) :=
        (ConcreteCategory.congr_hom (congr_app hjY_eq d) y₀).symm
      exact h1.symm.trans (heq.trans h2)
    obtain ⟨k, u₁, u₂, hk_eq⟩ :=
      (Types.FilteredColimit.isColimit_eq_iff _ hYd).mp heq_y
    let zₖ : (chain k).Z.obj d := (Z_seq.map u₁).app d zₙ
    have hpb_k : IsPullback ((Z_seq.map (homOfLE (Nat.zero_le k))).app d) ((chain 0).p.app d)
        ((chain k).p.app d) ((FY.map (homOfLE (Nat.zero_le k))).app d) :=
      (hzero_pb k).map evd
    have hnat_eq : (chain k).p.app d zₖ =
        (FY.map (homOfLE (Nat.zero_le k))).app d (eBot.hom.app d y₀) := by
      have hp1 : (chain k).p.app d zₖ = (FY.map u₁).app d ((chain n).p.app d zₙ) :=
        ConcreteCategory.congr_hom (congr_app (p_seq.naturality u₁) d) zₙ
      have hu2 : u₂ = homOfLE (Nat.zero_le k) := Subsingleton.elim _ _
      change ((FY.map u₁).app d) ((chain n).p.app d zₙ) =
        ((FY.map u₂).app d) (eBot.hom.app d y₀) at hk_eq
      rw [hp1, hk_eq, hu2]
    obtain ⟨z₀, hz₀_1, hz₀_2⟩ := Types.exists_of_isPullback hpb_k zₖ (eBot.hom.app d y₀) hnat_eq
    have hz₀_q : q.app d z₀ = y₀ := by
      change eBot.hom.app d (q.app d z₀) = eBot.hom.app d y₀ at hz₀_2
      have hiso : Function.Injective (eBot.hom.app d) := by
        rw [← mono_iff_injective]; infer_instance
      exact hiso hz₀_2
    refine ⟨z₀, ⟨?_, hz₀_q⟩, ?_⟩
    · have hw1 : colimit.ι Z_seq 0 = Z_seq.map (homOfLE (Nat.zero_le k)) ≫ colimit.ι Z_seq k :=
        (colimit.w Z_seq (homOfLE (Nat.zero_le k))).symm
      have hw2 : colimit.ι Z_seq n = Z_seq.map u₁ ≫ colimit.ι Z_seq k := (colimit.w Z_seq u₁).symm
      calc (colimit.ι Z_seq 0).app d z₀
          = (colimit.ι Z_seq k).app d ((Z_seq.map (homOfLE (Nat.zero_le k))).app d z₀) :=
            ConcreteCategory.congr_hom (congr_app hw1 d) z₀
        _ = (colimit.ι Z_seq k).app d zₖ := by rw [hz₀_1]
        _ = (colimit.ι Z_seq n).app d zₙ := (ConcreteCategory.congr_hom (congr_app hw2 d) zₙ).symm
    · intro z₀' hz₀'
      have hz'_eq : (colimit.ι Z_seq 0).app d z₀' = (colimit.ι Z_seq 0).app d z₀ := by
        rw [hz₀'.1]
        have hw1 : colimit.ι Z_seq 0 = Z_seq.map (homOfLE (Nat.zero_le k)) ≫ colimit.ι Z_seq k :=
          (colimit.w Z_seq (homOfLE (Nat.zero_le k))).symm
        have hw2 : colimit.ι Z_seq n = Z_seq.map u₁ ≫ colimit.ι Z_seq k := (colimit.w Z_seq u₁).symm
        calc (colimit.ι Z_seq n).app d zₙ
            = (colimit.ι Z_seq k).app d zₖ := ConcreteCategory.congr_hom (congr_app hw2 d) zₙ
          _ = (colimit.ι Z_seq k).app d ((Z_seq.map (homOfLE (Nat.zero_le k))).app d z₀) := by rw [hz₀_1]
          _ = (colimit.ι Z_seq 0).app d z₀ := (ConcreteCategory.congr_hom (congr_app hw1 d) z₀).symm
      have hι_mono : Mono (colimit.ι Z_seq 0) :=
        anodyneExtensions_le_monomorphisms _ hιZ_anod
      haveI : Mono ((colimit.ι Z_seq 0).app d) := inferInstance
      exact (mono_iff_injective ((colimit.ι Z_seq 0).app d)).1 inferInstance hz'_eq
  have hq_triv : SSet.modelCategoryQuillen.I.{0}.rlp q :=
    MorphismProperty.of_isPullback hpb_colim hq'_triv
  exact htriv_imp hq_triv

private lemma W_kan_eq_InH : W_kan = InH := by
  refine le_antisymm W_kan_le_InH (fun X Y f hf => ?_)
  let data := SmallObject.functorialFactorizationData SSet.modelCategoryQuillen.J.{0} Cardinal.aleph0.{0}
  let j := (data.factorizationData f).i
  let p := (data.factorizationData f).p
  have hj : SSet.modelCategoryQuillen.J.{0}.rlp.llp j := (data.factorizationData f).hi
  have hp : SSet.modelCategoryQuillen.J.{0}.rlp p := (data.factorizationData f).hp
  have hj_inH : InH j := W_kan_le_InH _ ⟨{
    Z := _
    i := j
    p := 𝟙 _
    fac := Category.comp_id j
    hi := hj
    hp := MorphismProperty.id_mem _ _ }⟩
  haveI : Fibration p := ⟨hp⟩
  have hp_inH : InH p := by
    have hf_fac : j ≫ p = f := (data.factorizationData f).fac
    rw [← hf_fac] at hf
    exact InH_twoOutOfThree.of_precomp j p hj_inH hf
  have hp_triv : SSet.modelCategoryQuillen.I.{0}.rlp p := I_rlp_of_fibration_inH p hp_inH
  exact ⟨{ Z := _, i := j, p := p, fac := (data.factorizationData f).fac, hi := hj, hp := hp_triv }⟩

private lemma W_kan_twoOutOfThree : W_kan.HasTwoOutOfThreeProperty := by
  rw [W_kan_eq_InH]
  exact InH_twoOutOfThree

lemma exists_kan_quillen_raw :
    ∃ K : HomotopicalAlgebra.ModelCategory SSet.{0},
      @HomotopicalAlgebra.cofibrations SSet.{0} _ K.categoryWithCofibrations =
        MorphismProperty.monomorphisms SSet.{0} ∧
      @HomotopicalAlgebra.fibrations SSet.{0} _ K.categoryWithFibrations =
        SSet.modelCategoryQuillen.J.rlp ∧
      @HomotopicalAlgebra.weakEquivalences SSet.{0} _ K.categoryWithWeakEquivalences = W_kan := by
  letI : HomotopicalAlgebra.CategoryWithWeakEquivalences SSet.{0} := ⟨W_kan⟩
  have htwo : (HomotopicalAlgebra.weakEquivalences SSet.{0}).HasTwoOutOfThreeProperty :=
    W_kan_twoOutOfThree
  have hI_llp : SSet.modelCategoryQuillen.I.{0}.rlp.llp ≤ MorphismProperty.monomorphisms SSet.{0} := by
    rw [SmallObject.llp_rlp_of_isCardinalForSmallObjectArgument_aleph0 SSet.modelCategoryQuillen.I.{0},
      MorphismProperty.retracts_le_iff]
    intro A B f ⟨hf⟩
    refine (MorphismProperty.monomorphisms SSet.{0}).transfiniteCompositionsOfShape_le _ _
      ⟨hf.ofLE ?_⟩
    rw [MorphismProperty.pushouts_le_iff, MorphismProperty.coproducts_le_iff]
    intro X Y i hi
    rcases hi with ⟨n⟩
    infer_instance
  have hJ_llp_mono : SSet.modelCategoryQuillen.J.{0}.rlp.llp ≤ MorphismProperty.monomorphisms SSet.{0} :=
    anodyneExtensions_le_monomorphisms
  have htrivFib_eq : HomotopicalAlgebra.trivialFibrations SSet.{0} =
      SSet.modelCategoryQuillen.I.{0}.rlp := by
    apply le_antisymm
    · intro X Y p ⟨hp_fib, hp_weak⟩
      haveI : Fibration p := ⟨by simpa [SSet.modelCategoryQuillen.fibrations_eq] using hp_fib⟩
      exact I_rlp_of_fibration_inH p (W_kan_le_InH _ hp_weak)
    · intro X Y p hp
      refine ⟨?_, ⟨{
        Z := X
        i := 𝟙 X
        p := p
        fac := Category.id_comp p
        hi := MorphismProperty.id_mem _ X
        hp := hp }⟩⟩
      rw [← SSet.rlp_monomorphisms] at hp
      rw [SSet.modelCategoryQuillen.fibrations_eq]
      intro A B i hi
      exact hp _ (hJ_llp_mono _ (MorphismProperty.le_llp_rlp _ _ hi))
  have htrivCof_eq : HomotopicalAlgebra.trivialCofibrations SSet.{0} =
      SSet.modelCategoryQuillen.J.{0}.rlp.llp := by
    apply le_antisymm
    · intro X Y i ⟨hi_cof, hi_weak⟩
      have hi_mono : Mono i := by simpa [SSet.modelCategoryQuillen.cofibrations_eq] using hi_cof
      let dataJ := SmallObject.functorialFactorizationData SSet.modelCategoryQuillen.J.{0} Cardinal.aleph0.{0}
      let j := (dataJ.factorizationData i).i
      let p := (dataJ.factorizationData i).p
      have hj : SSet.modelCategoryQuillen.J.{0}.rlp.llp j := (dataJ.factorizationData i).hi
      have hp : SSet.modelCategoryQuillen.J.{0}.rlp p := (dataJ.factorizationData i).hp
      have hj_weak : W_kan j := ⟨{
        Z := _
        i := j
        p := 𝟙 _
        fac := Category.comp_id j
        hi := hj
        hp := by
          intro A B k _
          constructor; intro u v sq
          exact ⟨⟨{ l := v, fac_left := sq.w.symm.trans (Category.comp_id u), fac_right := Category.comp_id v }⟩⟩ }⟩
      have hp_weak : W_kan p := by
        have hfac : j ≫ p = i := (dataJ.factorizationData i).fac
        rw [← hfac] at hi_weak
        exact htwo.of_precomp j p hj_weak hi_weak
      have hp_triv : SSet.modelCategoryQuillen.I.{0}.rlp p := by
        apply htrivFib_eq.le
        refine ⟨?_, hp_weak⟩
        simpa [SSet.modelCategoryQuillen.fibrations_eq] using hp
      have hp_rlp_mono : (MorphismProperty.monomorphisms SSet.{0}).rlp p := by
        rwa [SSet.rlp_monomorphisms]
      haveI : HasLiftingProperty i p := hp_rlp_mono _ hi_mono
      have hfac : j ≫ p = i := (dataJ.factorizationData i).fac
      let sq : CommSq j i p (𝟙 Y) := ⟨by simp [hfac]⟩
      have hret : CategoryTheory.RetractArrow i j :=
        { i := Arrow.homMk (𝟙 X) sq.lift (by simp)
          r := Arrow.homMk (𝟙 X) p (by simp [hfac]) }
      exact MorphismProperty.of_retract hret hj
    · intro X Y i hi
      refine ⟨?_, ⟨{
        Z := Y
        i := i
        p := 𝟙 Y
        fac := Category.comp_id i
        hi := hi
        hp := by
          intro A B k _
          constructor; intro u v sq
          exact ⟨⟨{ l := v, fac_left := sq.w.symm.trans (Category.comp_id u), fac_right := Category.comp_id v }⟩⟩ }⟩⟩
      simpa [SSet.modelCategoryQuillen.cofibrations_eq] using hJ_llp_mono _ hi
  have hwfs1 : MorphismProperty.IsWeakFactorizationSystem
      (HomotopicalAlgebra.trivialCofibrations SSet.{0}) (HomotopicalAlgebra.fibrations SSet.{0}) := by
    rw [htrivCof_eq, SSet.modelCategoryQuillen.fibrations_eq]
    have hfac : MorphismProperty.HasFactorization
        SSet.modelCategoryQuillen.J.{0}.rlp.llp SSet.modelCategoryQuillen.J.{0}.rlp :=
      ⟨fun f => ⟨(SmallObject.functorialFactorizationData SSet.modelCategoryQuillen.J.{0} Cardinal.aleph0.{0}).factorizationData f⟩⟩
    exact MorphismProperty.IsWeakFactorizationSystem.mk' _ _ (fun {A B X Y} i p hi hp =>
      hi p hp)
  have hwfs2 : MorphismProperty.IsWeakFactorizationSystem
      (HomotopicalAlgebra.cofibrations SSet.{0}) (HomotopicalAlgebra.trivialFibrations SSet.{0}) := by
    rw [htrivFib_eq, SSet.modelCategoryQuillen.cofibrations_eq]
    have hfac : MorphismProperty.HasFactorization
        (MorphismProperty.monomorphisms SSet.{0}) SSet.modelCategoryQuillen.I.{0}.rlp := by
      let dataI := SmallObject.functorialFactorizationData SSet.modelCategoryQuillen.I.{0} Cardinal.aleph0.{0}
      exact ⟨fun f => ⟨(dataI.ofLE hI_llp (le_refl _)).factorizationData f⟩⟩
    exact MorphismProperty.IsWeakFactorizationSystem.mk' _ _ (fun {A B X Y} i p hi hp => by
      rw [← SSet.rlp_monomorphisms] at hp
      exact hp _ hi)
  refine ⟨@HomotopicalAlgebra.ModelCategory.mk' SSet.{0} _ _ _ _ _ _ htwo hwfs2 hwfs1,
    SSet.modelCategoryQuillen.cofibrations_eq, SSet.modelCategoryQuillen.fibrations_eq, rfl⟩

end KanQuillenModel


end BruteKQ

namespace BruteProj

open OMA.S_mo_472500 CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty Opposite

section Helpers

open SSet in
lemma boundary_isFinitelyPresentable (n : ℕ) :
    IsFinitelyPresentable.{0} (boundary.{0} n : SSet.{0}) :=
  inferInstance

lemma evalLeft_isFinitelyPresentable {C : Type} [SmallCategory C]
    (c : Cᵒᵖ) (A : SSet.{0}) [IsFinitelyPresentable.{0} A] :
    IsFinitelyPresentable.{0} ((evaluationLeftAdjoint SSet.{0} c).obj A) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  refine ⟨fun J _ _ => ⟨fun {F} => ?_⟩⟩
  let iso : ((evaluation Cᵒᵖ SSet.{0}).obj c ⋙ coyoneda.obj (op A)) ≅
      coyoneda.obj (op ((evaluationLeftAdjoint SSet.{0} c).obj A)) :=
    NatIso.ofComponents
      (fun G => ((evaluationAdjunctionRight SSet.{0} c).homEquiv A G).toIso.symm)
      (fun {G₁ G₂} f => by
        ext g
        exact (evaluationAdjunctionRight SSet.{0} c).homEquiv_naturality_right_symm g f)
  exact preservesColimit_of_natIso F iso

lemma sigma_map_eq_evalLeft_map {C : Type} [SmallCategory C]
    (c d : Cᵒᵖ) {X Y : SSet.{0}} (f : X ⟶ Y) :
    ((evaluationLeftAdjoint SSet.{0} c).map f).app d =
      Limits.Sigma.map (fun (_ : c ⟶ d) => f) := by
  dsimp [evaluationLeftAdjoint]
  ext g
  simp

lemma anodyne_of_evalLeft_horn {C : Type} [SmallCategory C]
    (c d : Cᵒᵖ) (n : ℕ) (i : Fin (n + 2)) :
    SSet.anodyneExtensions (((evaluationLeftAdjoint SSet.{0} c).map (SSet.horn (n + 1) i).ι).app d) := by
  rw [sigma_map_eq_evalLeft_map]
  dsimp [Limits.Sigma.map]
  apply MorphismProperty.colimMap
  intro ⟨_⟩
  exact SSet.anodyneExtensions.horn_ι i

end Helpers

section Build

local instance : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0.{0}
noncomputable local instance : OrderBot Cardinal.aleph0.{0}.ord.ToType := Cardinal.orderBotAleph0OrdToType.{0}

noncomputable def IProj (C : Type) [SmallCategory C] : MorphismProperty (SPre C) :=
  MorphismProperty.ofHoms (fun (p : Cᵒᵖ × ℕ) =>
    (evaluationLeftAdjoint SSet.{0} p.1).map (SSet.boundary.{0} p.2).ι)

noncomputable def JProj (C : Type) [SmallCategory C] : MorphismProperty (SPre C) :=
  ⨆ n : ℕ, MorphismProperty.ofHoms (fun (p : Cᵒᵖ × Fin (n + 2)) =>
    (evaluationLeftAdjoint SSet.{0} p.1).map (SSet.horn.{0} (n + 1) p.2).ι)

instance (C : Type) [SmallCategory C] :
    MorphismProperty.IsSmall.{0} (IProj C) :=
  MorphismProperty.isSmall_ofHoms _

instance (C : Type) [SmallCategory C] :
    MorphismProperty.IsSmall.{0} (JProj C) :=
  MorphismProperty.isSmall_iSup _

instance (C : Type) [SmallCategory C] :
    IsCardinalForSmallObjectArgument (IProj C) Cardinal.aleph0.{0} where
  preservesColimit {A B X Y} i hi f hf := by
    have : IsFinitelyPresentable.{0} A := by
      rcases hi with ⟨⟨c, n⟩⟩
      exact evalLeft_isFinitelyPresentable c _
    infer_instance

instance (C : Type) [SmallCategory C] :
    IsCardinalForSmallObjectArgument (JProj C) Cardinal.aleph0.{0} where
  preservesColimit {A B X Y} i hi f hf := by
    have : IsFinitelyPresentable.{0} A := by
      simp only [JProj, MorphismProperty.iSup_iff] at hi
      obtain ⟨n, ⟨⟨c, j⟩⟩⟩ := hi
      exact evalLeft_isFinitelyPresentable c _
    infer_instance

instance (C : Type) [SmallCategory C] :
    HasSmallObjectArgument.{0} (IProj C) :=
  ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

instance (C : Type) [SmallCategory C] :
    HasSmallObjectArgument.{0} (JProj C) :=
  ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

lemma IProj_rlp (C : Type) [SmallCategory C] :
    (IProj C).rlp = SSet.modelCategoryQuillen.I.{0}.rlp.functorCategory Cᵒᵖ := by
  ext X Y p
  constructor
  · intro hp c A B i hi
    rcases hi with ⟨n⟩
    exact ((evaluationAdjunctionRight SSet.{0} c).hasLiftingProperty_iff _ _).1
      (hp _ (MorphismProperty.ofHoms.mk (c, n)))
  · intro hp A B i hi
    rcases hi with ⟨⟨c, n⟩⟩
    exact ((evaluationAdjunctionRight SSet.{0} c).hasLiftingProperty_iff _ _).2
      (hp c _ ⟨n⟩)

lemma JProj_rlp (C : Type) [SmallCategory C] :
    (JProj C).rlp = SSet.modelCategoryQuillen.J.{0}.rlp.functorCategory Cᵒᵖ := by
  ext X Y p
  constructor
  · intro hp c A B i hi
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
    obtain ⟨n, hn⟩ := hi
    rcases hn with ⟨j⟩
    have hj : JProj C ((evaluationLeftAdjoint SSet.{0} c).map (SSet.horn.{0} (n + 1) j).ι) := by
      simp only [JProj, MorphismProperty.iSup_iff]
      exact ⟨n, MorphismProperty.ofHoms.mk (c, j)⟩
    exact ((evaluationAdjunctionRight SSet.{0} c).hasLiftingProperty_iff _ _).1 (hp _ hj)
  · intro hp A B i hi
    simp only [JProj, MorphismProperty.iSup_iff] at hi
    obtain ⟨n, ⟨⟨c, j⟩⟩⟩ := hi
    exact ((evaluationAdjunctionRight SSet.{0} c).hasLiftingProperty_iff _ _).2
      (hp c _ (SSet.modelCategoryQuillen.horn_ι_mem_J (n + 1) j))

lemma kan_fib_inf_weak_eq_I_rlp (K : ModelCategory SSet.{0}) (hK : KanQuillen K) :
    fib K ⊓ weak K = SSet.modelCategoryQuillen.I.{0}.rlp := by
  ext X Y p
  constructor
  · rintro ⟨hp_fib, hw⟩
    rw [hK.2.2] at hw
    obtain ⟨fac⟩ := hw
    rw [hK.2.1] at hp_fib
    have sq : CommSq (𝟙 X) fac.i p fac.p := ⟨by simp [fac.fac]⟩
    have : HasLiftingProperty fac.i p := fac.hi _ hp_fib
    let r : fac.Z ⟶ X := sq.lift
    have hr₁ : fac.i ≫ r = 𝟙 X := sq.fac_left
    have hr₂ : r ≫ p = fac.p := sq.fac_right
    intro A B i hi
    constructor
    intro u v sq'
    have sq'' : CommSq (u ≫ fac.i) i fac.p v := ⟨by simp [sq'.w, fac.fac]⟩
    have : HasLiftingProperty i fac.p := fac.hp _ hi
    exact ⟨⟨{
      l := sq''.lift ≫ r
      fac_left := by rw [← Category.assoc, sq''.fac_left, Category.assoc, hr₁, Category.comp_id]
      fac_right := by rw [Category.assoc, hr₂, sq''.fac_right] }⟩⟩
  · intro hp
    refine ⟨?_, ?_⟩
    · rw [hK.2.1]
      exact MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms
        _ (SSet.rlp_monomorphisms.symm ▸ hp)
    · rw [hK.2.2]
      refine ⟨?_⟩
      exact {
        Z := X
        i := 𝟙 X
        p := p
        hi := MorphismProperty.id_mem _ X
        hp := hp
        fac := Category.id_comp p }

lemma JProj_rlp_llp_le_weak (K : ModelCategory SSet.{0}) (hK : KanQuillen K)
    (C : Type) [SmallCategory C] :
    (JProj C).rlp.llp ≤ (weak K).functorCategory Cᵒᵖ := by
  rw [SmallObject.llp_rlp_of_isCardinalForSmallObjectArgument_aleph0]
  have h1 : JProj C ≤ SSet.anodyneExtensions.{0}.functorCategory Cᵒᵖ := by
    intro X Y f hf d
    simp only [JProj, MorphismProperty.iSup_iff] at hf
    obtain ⟨n, ⟨⟨c, i⟩⟩⟩ := hf
    exact anodyne_of_evalLeft_horn c d n i
  have h2 : (MorphismProperty.retracts
      (MorphismProperty.transfiniteCompositionsOfShape
        (MorphismProperty.pushouts (MorphismProperty.coproducts.{0} (JProj C))) ℕ)) ≤
      SSet.anodyneExtensions.{0}.functorCategory Cᵒᵖ := by
    intro X Y f hf
    obtain ⟨_, _, g, hr, hg⟩ := hf
    refine MorphismProperty.of_retract hr ?_
    obtain ⟨c⟩ := hg
    haveI : MorphismProperty.IsStableUnderCoproducts.{0}
        (SSet.anodyneExtensions.{0}.functorCategory Cᵒᵖ) := ⟨fun _ => inferInstance⟩
    refine MorphismProperty.transfiniteCompositionsOfShape_le _ ℕ _ ⟨c.ofLE ?_⟩
    rw [MorphismProperty.pushouts_le_iff, MorphismProperty.coproducts_le_iff]
    intro _ _ m hm
    exact h1 _ hm
  refine h2.trans (fun X Y f hf d => ?_)
  rw [hK.2.2]
  refine ⟨?_⟩
  exact {
    Z := Y.obj d
    i := f.app d
    p := 𝟙 (Y.obj d)
    hi := hf d
    hp := MorphismProperty.id_mem _ _
    fac := Category.comp_id _ }

lemma IProj_rlp_eq_trivialFib (K : ModelCategory SSet.{0}) (hK : KanQuillen K)
    (C : Type) [SmallCategory C] :
    (IProj C).rlp = (fib K).functorCategory Cᵒᵖ ⊓ (weak K).functorCategory Cᵒᵖ := by
  rw [IProj_rlp, ← kan_fib_inf_weak_eq_I_rlp K hK]
  ext X Y f
  simp only [MorphismProperty.functorCategory, MorphismProperty.inf_iff]
  exact ⟨fun h => ⟨fun d => (h d).1, fun d => (h d).2⟩, fun ⟨h1, h2⟩ d => ⟨h1 d, h2 d⟩⟩

lemma weak_functorCategory_twoOutOfThree (K : ModelCategory SSet.{0})
    (C : Type) [SmallCategory C] :
    ((weak K).functorCategory Cᵒᵖ).HasTwoOutOfThreeProperty := by
  letI : ModelCategory SSet.{0} := K
  have : (weak K).HasTwoOutOfThreeProperty := ModelCategory.cm2
  exact {
    comp_mem := fun f g hf hg d => this.comp_mem _ _ (hf d) (hg d)
    of_postcomp := fun f g hg hfg d => this.of_postcomp _ _ (hg d) (hfg d)
    of_precomp := fun f g hf hfg d => this.of_precomp _ _ (hf d) (hfg d) }

noncomputable def projectiveModel (K : ModelCategory SSet.{0}) (hK : KanQuillen K)
    (C : Type) [SmallCategory C] : ModelCategory (SPre C) := by
  letI : CategoryWithCofibrations (SPre C) := ⟨(IProj C).rlp.llp⟩
  letI : CategoryWithFibrations (SPre C) := ⟨(fib K).functorCategory Cᵒᵖ⟩
  letI : CategoryWithWeakEquivalences (SPre C) := ⟨(weak K).functorCategory Cᵒᵖ⟩
  letI : (weakEquivalences (SPre C)).HasTwoOutOfThreeProperty :=
    weak_functorCategory_twoOutOfThree K C
  have htf : trivialFibrations (SPre C) = (IProj C).rlp :=
    (IProj_rlp_eq_trivialFib K hK C).symm
  have htc : trivialCofibrations (SPre C) = (JProj C).rlp.llp := by
    apply le_antisymm
    · intro X Y f ⟨hc, hw⟩
      have hfac := MorphismProperty.factorizationData (JProj C).rlp.llp (JProj C).rlp f
      have hjw : (weak K).functorCategory Cᵒᵖ hfac.i :=
        JProj_rlp_llp_le_weak K hK C _ hfac.hi
      have hqw : (weak K).functorCategory Cᵒᵖ hfac.p := by
        refine (weak_functorCategory_twoOutOfThree K C).of_precomp hfac.i hfac.p hjw ?_
        rwa [hfac.fac]
      have hqp : (IProj C).rlp hfac.p := by
        rw [IProj_rlp_eq_trivialFib K hK C]
        refine ⟨?_, hqw⟩
        rw [hK.2.1, ← JProj_rlp]
        exact hfac.hp
      have sq : CommSq hfac.i f hfac.p (𝟙 Y) := ⟨by simp [hfac.fac]⟩
      have : HasLiftingProperty f hfac.p := hc _ hqp
      refine MorphismProperty.of_retract (f := f) (g := hfac.i) ?_ hfac.hi
      exact {
        i := Arrow.homMk (𝟙 X) sq.lift (by simp [sq.fac_left])
        r := Arrow.homMk (𝟙 X) hfac.p (by simp [hfac.fac])
        retract := by ext <;> simp [sq.fac_right] }
    · refine le_inf ?_ (JProj_rlp_llp_le_weak K hK C)
      have hle : (IProj C).rlp ≤ (JProj C).rlp := by
        rw [IProj_rlp_eq_trivialFib K hK C, JProj_rlp, ← hK.2.1]
        exact inf_le_left
      exact MorphismProperty.antitone_llp hle
  letI : IsWeakFactorizationSystem (cofibrations (SPre C)) (trivialFibrations (SPre C)) := by
    rw [htf]
    exact IsWeakFactorizationSystem.mk' (IProj C).rlp.llp (IProj C).rlp (fun _ _ hi hp => hi _ hp)
  letI : IsWeakFactorizationSystem (trivialCofibrations (SPre C)) (fibrations (SPre C)) := by
    rw [htc, show fibrations (SPre C) = (JProj C).rlp by
      change (fib K).functorCategory Cᵒᵖ = (JProj C).rlp
      rw [hK.2.1, JProj_rlp]]
    exact IsWeakFactorizationSystem.mk' (JProj C).rlp.llp (JProj C).rlp (fun _ _ hi hp => hi _ hp)
  exact ModelCategory.mk' (C := SPre C)

theorem exists_projective_model (K : ModelCategory SSet.{0}) (hK : KanQuillen K)
    (C : Type) [SmallCategory C] :
    ∃ P : ModelCategory (SPre C), Projective K P :=
  ⟨projectiveModel K hK C, rfl, rfl, by
    change (IProj C).rlp.llp = ((fib K).functorCategory Cᵒᵖ ⊓ (weak K).functorCategory Cᵒᵖ).llp
    rw [IProj_rlp_eq_trivialFib K hK C]⟩

end Build


end BruteProj

open OMA.S_mo_472500

namespace OMA.P_mo_472500

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty Opposite SSet Simplicial
open CartesianMonoidalCategory MonoidalCategory
open scoped SSet.modelCategoryQuillen

private lemma trivialFibrations_wfs {D : Type 1} [Category.{0} D] (P : ModelCategory D) :
    IsWeakFactorizationSystem (cof P) (fib P ⊓ weak P) := by
  letI : ModelCategory D := P
  change IsWeakFactorizationSystem (cofibrations D) (trivialFibrations D)
  infer_instance

noncomputable def trivialModel {C : Type} [SmallCategory C]
    (P : ModelCategory (SPre C)) : ModelCategory (SPre C) := by
  letI : CategoryWithCofibrations (SPre C) := P.categoryWithCofibrations
  letI : CategoryWithFibrations (SPre C) := ⟨fib P ⊓ weak P⟩
  letI : CategoryWithWeakEquivalences (SPre C) := ⟨⊤⟩
  letI : (weakEquivalences (SPre C)).HasTwoOutOfThreeProperty :=
    { comp_mem := fun _ _ _ _ => trivial
      of_postcomp := fun _ _ _ _ => trivial
      of_precomp := fun _ _ _ _ => trivial }
  letI : IsWeakFactorizationSystem (cofibrations (SPre C)) (trivialFibrations (SPre C)) := by
    change IsWeakFactorizationSystem (cof P) ((fib P ⊓ weak P) ⊓ ⊤)
    rw [inf_top_eq]
    exact trivialFibrations_wfs P
  letI : IsWeakFactorizationSystem (trivialCofibrations (SPre C)) (fibrations (SPre C)) := by
    change IsWeakFactorizationSystem (cof P ⊓ ⊤) (fib P ⊓ weak P)
    rw [inf_top_eq]
    exact trivialFibrations_wfs P
  exact ModelCategory.mk' (C := SPre C)

lemma top_topologyClass_eq_top {C : Type} [SmallCategory C] :
    topologyClass (⊤ : GrothendieckTopology C) = ⊤ := by
  ext X Y η
  simp only [MorphismProperty.top_apply, iff_true, topologyClass, GrothendieckTopology.W]
  intro Z hZ
  have huniq : ∀ c : Cᵒᵖ, Subsingleton (Z.obj c) ∧ Nonempty (Z.obj c) := fun c => by
    rcases c with ⟨c⟩
    have hsh := hZ PUnit.{1} (⊥ : Sieve c) (by simp [GrothendieckTopology.top_covering])
    let x : Presieve.FamilyOfElements (Z ⋙ coyoneda.obj (op PUnit.{1})) (⊥ : Presieve c) :=
      fun _ _ h => False.elim h
    have hcomp : x.Compatible := by
      intro Y₁ Y₂ Z' g₁ g₂ f₁ f₂ h₁ _ _
      exact False.elim h₁
    obtain ⟨t, _, ht2⟩ := hsh x hcomp
    let tHom : PUnit.{1} ⟶ Z.obj (op c) := t
    have hall : ∀ z : Z.obj (op c), z = tHom PUnit.unit := fun z => by
      let zHom : (Z ⋙ coyoneda.obj (op PUnit.{1})).obj (op c) :=
        TypeCat.ofHom (fun _ : PUnit.{1} => z)
      have hfam : x.IsAmalgamation zHom := by
        intro Y f h
        exact False.elim h
      exact ConcreteCategory.congr_hom (ht2 zHom hfam) PUnit.unit
    exact ⟨⟨fun a b => (hall a).trans (hall b).symm⟩, ⟨tHom PUnit.unit⟩⟩
  haveI : ∀ A : Cᵒᵖ ⥤ Type 0, Subsingleton (A ⟶ Z) := fun A =>
    ⟨fun f g => by ext c a; exact (huniq c).1.elim _ _⟩
  have hne : ∀ A : Cᵒᵖ ⥤ Type 0, Nonempty (A ⟶ Z) := fun A =>
    ⟨{ app := fun c => TypeCat.ofHom (fun _ => Classical.choice (huniq c).2)
       naturality := fun {_ _} _ => by ext _; exact (huniq _).1.elim _ _ }⟩
  refine ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨Classical.choice (hne _), Subsingleton.elim _ _⟩⟩

private lemma evalLeft_cofibrant {C : Type} [SmallCategory C]
    (K : ModelCategory SSet.{0}) (hK : KanQuillen K)
    (P : ModelCategory (SPre C)) (hP : Projective K P)
    (c : Cᵒᵖ) (A : SSet.{0}) :
    CofibrantIn P ((evaluationLeftAdjoint SSet.{0} c).obj A) := by
  intro O hO
  have hcof_eq : cof P = (BruteProj.IProj C).rlp.llp := by
    rw [hP.2.2, hP.1, hP.2.1, ← BruteProj.IProj_rlp_eq_trivialFib K hK C]
  rw [hcof_eq]
  intro X Y q hq
  rw [BruteProj.IProj_rlp] at hq
  have hq_c : (MorphismProperty.monomorphisms SSet.{0}).rlp (q.app c) := by
    rw [SSet.rlp_monomorphisms]
    exact hq c
  have hmono_app : ∀ d, Mono ((initial.to A).app d) := fun d => by
    rw [mono_iff_injective]
    intro x
    have hinit : IsInitial ((⊥_ SSet.{0}).obj d) :=
      initialIsInitial.isInitialObj ((evaluation SimplexCategoryᵒᵖ (Type 0)).obj d) _
    exact (hinit.to Empty x).elim
  have hmono : Mono (initial.to A) := @NatTrans.mono_of_mono_app _ _ _ _ _ _ (initial.to A) hmono_app
  have hl_app : HasLiftingProperty (initial.to A) (q.app c) := hq_c _ hmono
  refine ⟨fun {u v} sq => ?_⟩
  let adj := evaluationAdjunctionRight SSet.{0} c
  let v' : A ⟶ Y.obj c := adj.homEquiv A Y v
  let sq' : CommSq (initial.to (X.obj c)) (initial.to A) (q.app c) v' :=
    ⟨initialIsInitial.hom_ext _ _⟩
  let l : (evaluationLeftAdjoint SSet.{0} c).obj A ⟶ X :=
    (adj.homEquiv A X).symm sq'.lift
  refine ⟨⟨{
    l := l
    fac_left := hO.hom_ext _ _
    fac_right := by
      apply (adj.homEquiv A Y).injective
      dsimp [l, v']
      rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply]
      exact sq'.fac_right }⟩⟩

lemma leftBousfield_trivial {C : Type} [SmallCategory C]
    (K : ModelCategory SSet.{0}) (hK : KanQuillen K)
    (P : ModelCategory (SPre C)) (hP : Projective K P) :
    LeftBousfield P (trivialModel P) (topologyClass (⊤ : GrothendieckTopology C)) := by
  refine ⟨rfl, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, ?_⟩
  intro T _ Q L R adj hLQ hDI
  intro X Y f hf
  refine ⟨(hLQ f hf).1, fun _ => ?_⟩
  have hcof_eq : cof P = (BruteProj.IProj C).rlp.llp := by
    rw [hP.2.2, hP.1, hP.2.1, ← BruteProj.IProj_rlp_eq_trivialFib K hK C]
  letI : ModelCategory T := Q
  have hIProj_weak : ∀ ⦃A B : SPre C⦄ (i : A ⟶ B), BruteProj.IProj C i →
      trivialCofibrations T (L.map i) :=
    fun A B i hi => by
      have hi_cof : cof P i := hcof_eq.symm ▸ MorphismProperty.le_llp_rlp _ _ hi
      refine ⟨(hLQ i hi_cof).1, ?_⟩
      have hA : CofibrantIn P A ∧ CofibrantIn P B := by
        rcases hi with ⟨⟨c, n⟩⟩
        exact ⟨evalLeft_cofibrant K hK P hP c _, evalLeft_cofibrant K hK P hP c _⟩
      have htop : topologyClass (⊤ : GrothendieckTopology C) i := by
        rw [top_topologyClass_eq_top]; trivial
      letI : ModelCategory (SPre C) := P
      exact hDI i htop (𝟙 A) (𝟙 B) i hA.1 hA.2
        (MorphismProperty.id_mem _ A) (MorphismProperty.id_mem _ A)
        (MorphismProperty.id_mem _ B) (MorphismProperty.id_mem _ B)
        (by simp)
  have hR_fib : ∀ ⦃U V : T⦄ (r : U ⟶ V), fib Q r → (BruteProj.IProj C).rlp (R.map r) := by
    intro U V r hr A B i hi
    rw [← adj.hasLiftingProperty_iff]
    have ht : trivialCofibrations T (L.map i) := hIProj_weak i hi
    rw [← fibrations_llp] at ht
    exact ht r hr
  have hf_cof : (BruteProj.IProj C).rlp.llp f := hcof_eq ▸ hf
  have hL_llp : (fibrations T).llp (L.map f) := fun U V r hr =>
    (adj.hasLiftingProperty_iff f r).2 (hf_cof (R.map r) (hR_fib r hr))
  rw [fibrations_llp] at hL_llp
  exact hL_llp.2

lemma leftBousfield_interval_trivial {C : Type} [SmallCategory C]
    (P : ModelCategory (SPre C)) (I : C) :
    LeftBousfield (trivialModel P) (trivialModel P) (intervalClass (trivialModel P) I) :=
  ⟨rfl, le_refl _, fun _ _ _ _ => trivial, fun _ _ _ _ _ _ hLQ _ => hLQ⟩

noncomputable def Q_bool : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj Bool

private noncomputable def constBoolHom (X : SSet.{0}) (b : Bool) : X ⟶ Q_bool :=
  { app := fun _ => TypeCat.ofHom (fun _ => b)
    naturality := fun {_ _} _ => by ext _; rfl }

private lemma Q_bool_kan : SSet.KanComplex Q_bool := by
  have hfib : Fibration (terminal.from Q_bool) := by
    rw [HomotopicalAlgebra.fibration_iff]
    intro A B k hk
    simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hk
    obtain ⟨n, ⟨b⟩⟩ := hk
    refine ⟨fun {u v} sq => ?_⟩
    let b₀_raw : Δ[n + 1] _⦋0⦌ := stdSimplex.obj₀Equiv.symm b
    have hb₀_mem : b₀_raw ∈ (SSet.horn.{0} (n + 1) b).obj (op ⦋0⦌) := by
      rw [SSet.mem_horn_iff_notMem_range]
      have hne : ∃ j : Fin (n + 2), j ≠ b := by
        rcases eq_or_ne b 0 with rfl | hb
        · exact ⟨1, fun h => by
            have hv := congr_arg Fin.val h
            simp [Nat.mod_eq_of_lt (by omega : 1 < n + 2)] at hv⟩
        · exact ⟨0, hb.symm⟩
      obtain ⟨j, hj⟩ := hne
      refine ⟨j, hj, ?_⟩
      rintro ⟨a, ha⟩
      have ha' : a = 0 := Fin.ext (by omega)
      rw [ha'] at ha
      change stdSimplex.obj₀Equiv.{0} b₀_raw = j at ha
      dsimp only [b₀_raw] at ha
      rw [Equiv.apply_symm_apply] at ha
      exact hj ha.symm
    let b₀ : (SSet.horn.{0} (n + 1) b).obj (op ⦋0⦌) := ⟨b₀_raw, hb₀_mem⟩
    let val : Bool := u.app (op ⦋0⦌) b₀
    have hconst_0 : ∀ y' : (SSet.horn.{0} (n + 1) b).obj (op ⦋0⦌),
        u.app (op ⦋0⦌) y' = val := fun y' => by
      let v_fin : Fin (n + 2) := stdSimplex.obj₀Equiv y'.1
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hy_eq : y' = b₀ := by
          apply Subtype.ext
          apply stdSimplex.obj₀Equiv.injective
          have hy_mem := y'.2
          rw [SSet.mem_horn_iff_notMem_range] at hy_mem
          obtain ⟨j, hj_ne, hj_nmem⟩ := hy_mem
          have hv_ne_j : v_fin ≠ j := fun h => hj_nmem ⟨0, by change v_fin = j; exact h⟩
          have h1 : v_fin.val ≠ j.val := fun h => hv_ne_j (Fin.ext h)
          have h2 : j.val ≠ b.val := fun h => hj_ne (Fin.ext h)
          have hvlt : v_fin.val < 2 := v_fin.isLt
          have hjlt : j.val < 2 := j.isLt
          have hblt : b.val < 2 := b.isLt
          change v_fin = stdSimplex.obj₀Equiv.{0} b₀_raw
          dsimp only [b₀_raw]
          rw [Equiv.apply_symm_apply]
          exact Fin.ext (by omega)
        rw [hy_eq]
      · have h3 : 3 ≤ n + 2 := by omega
        have hcard : 0 < ((Finset.univ : Finset (Fin (n + 2))) \ {v_fin, b}).card := by
          have hs := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin (n + 2))) {v_fin, b}
          have hle : ({v_fin, b} : Finset (Fin (n + 2))).card ≤ 2 := Finset.card_le_two
          have hinter : (Finset.univ ∩ {v_fin, b}).card ≤ 2 :=
            (Finset.card_le_card Finset.inter_subset_right).trans hle
          have huniv : (Finset.univ : Finset (Fin (n + 2))).card = n + 2 := Finset.card_fin _
          omega
        obtain ⟨j, hj⟩ := Finset.card_pos.1 hcard
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hjv : j ≠ v_fin := hj.2.1
        have hjb : j ≠ b := hj.2.2
        let e_hom : Fin 2 →o Fin (n + 2) :=
          { toFun := fun t => if t = 0 then min v_fin b else max v_fin b
            monotone' := fun t₁ t₂ h => by
              by_cases h1 : t₁ = 0 <;> by_cases h2 : t₂ = 0
              · simp [h1, h2]
              · simp [h1, h2, min_le_max]
              · exfalso
                have ht1 : t₁.val = 1 := by omega
                have ht2 : t₂.val = 0 := Fin.ext_iff.1 h2
                have hle : t₁.val ≤ t₂.val := h
                omega
              · simp [h1, h2] }
        let e_simp : Δ[n + 1] _⦋1⦌ := stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk e_hom)
        have he_mem : e_simp ∈ (SSet.horn.{0} (n + 1) b).obj (op ⦋1⦌) := by
          rw [SSet.mem_horn_iff_notMem_range]
          refine ⟨j, hjb, ?_⟩
          rintro ⟨t, ht⟩
          change (if t = 0 then min v_fin b else max v_fin b) = j at ht
          by_cases ht0 : t = 0
          · rw [if_pos ht0] at ht
            rcases min_choice v_fin b with h | h <;> rw [h] at ht
            · exact hjv ht.symm
            · exact hjb ht.symm
          · rw [if_neg ht0] at ht
            rcases max_choice v_fin b with h | h <;> rw [h] at ht
            · exact hjv ht.symm
            · exact hjb ht.symm
        let e_horn : (SSet.horn.{0} (n + 1) b).obj (op ⦋1⦌) := ⟨e_simp, he_mem⟩
        let δ₀ : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ 0
        let δ₁ : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ 1
        have hnat0 := ConcreteCategory.congr_hom (u.naturality δ₀.op) e_horn
        have hnat1 := ConcreteCategory.congr_hom (u.naturality δ₁.op) e_horn
        have hu0 : u.app (op ⦋0⦌) ((SSet.horn.{0} (n + 1) b : SSet.{0}).map δ₀.op e_horn) =
            u.app (op ⦋1⦌) e_horn :=
          (CategoryTheory.comp_apply ((SSet.horn.{0} (n + 1) b : SSet.{0}).map δ₀.op) (u.app (op ⦋0⦌)) e_horn).symm.trans
            (hnat0.trans (CategoryTheory.comp_apply (u.app (op ⦋1⦌)) (Q_bool.map δ₀.op) e_horn))
        have hu1 : u.app (op ⦋0⦌) ((SSet.horn.{0} (n + 1) b : SSet.{0}).map δ₁.op e_horn) =
            u.app (op ⦋1⦌) e_horn :=
          (CategoryTheory.comp_apply ((SSet.horn.{0} (n + 1) b : SSet.{0}).map δ₁.op) (u.app (op ⦋0⦌)) e_horn).symm.trans
            (hnat1.trans (CategoryTheory.comp_apply (u.app (op ⦋1⦌)) (Q_bool.map δ₁.op) e_horn))
        let d₀ : Fin (n + 2) := max v_fin b
        let d₁ : Fin (n + 2) := min v_fin b
        have hmem0 : stdSimplex.obj₀Equiv.symm d₀ ∈ (SSet.horn.{0} (n + 1) b).obj (op ⦋0⦌) := by
          rw [SSet.mem_horn_iff_notMem_range]
          refine ⟨j, hjb, ?_⟩
          rintro ⟨w, ha⟩
          have hw : w = 0 := Fin.ext (by omega)
          rw [hw] at ha
          change stdSimplex.obj₀Equiv.{0} (stdSimplex.obj₀Equiv.{0}.symm d₀) = j at ha
          rw [Equiv.apply_symm_apply] at ha
          dsimp [d₀] at ha
          rcases max_choice v_fin b with h | h <;> rw [h] at ha
          · exact hjv ha.symm
          · exact hjb ha.symm
        have hmem1 : stdSimplex.obj₀Equiv.symm d₁ ∈ (SSet.horn.{0} (n + 1) b).obj (op ⦋0⦌) := by
          rw [SSet.mem_horn_iff_notMem_range]
          refine ⟨j, hjb, ?_⟩
          rintro ⟨w, ha⟩
          have hw : w = 0 := Fin.ext (by omega)
          rw [hw] at ha
          change stdSimplex.obj₀Equiv.{0} (stdSimplex.obj₀Equiv.{0}.symm d₁) = j at ha
          rw [Equiv.apply_symm_apply] at ha
          dsimp [d₁] at ha
          rcases min_choice v_fin b with h | h <;> rw [h] at ha
          · exact hjv ha.symm
          · exact hjb ha.symm
        have hmap0 : (SSet.horn.{0} (n + 1) b : SSet.{0}).map δ₀.op e_horn =
            ⟨stdSimplex.obj₀Equiv.symm d₀, hmem0⟩ := by
          apply Subtype.ext; apply stdSimplex.obj₀Equiv.injective
          rw [Equiv.apply_symm_apply]
          change e_hom ((0 : Fin 2).succAbove 0) = d₀
          have h01 : (0 : Fin 2).succAbove 0 = 1 := by decide
          rw [h01]
          change (if (1 : Fin 2) = 0 then min v_fin b else max v_fin b) = max v_fin b
          simp
        have hmap1 : (SSet.horn.{0} (n + 1) b : SSet.{0}).map δ₁.op e_horn =
            ⟨stdSimplex.obj₀Equiv.symm d₁, hmem1⟩ := by
          apply Subtype.ext; apply stdSimplex.obj₀Equiv.injective
          rw [Equiv.apply_symm_apply]
          change e_hom ((1 : Fin 2).succAbove 0) = d₁
          have h10 : (1 : Fin 2).succAbove 0 = 0 := by decide
          rw [h10]
          change (if (0 : Fin 2) = 0 then min v_fin b else max v_fin b) = min v_fin b
          simp
        have hmax_min : u.app (op ⦋0⦌) ((SSet.horn.{0} (n + 1) b : SSet.{0}).map δ₀.op e_horn) =
            u.app (op ⦋0⦌) ((SSet.horn.{0} (n + 1) b : SSet.{0}).map δ₁.op e_horn) := hu0.trans hu1.symm
        rcases le_total v_fin b with hvb | hbv
        · have hd1 : d₁ = v_fin := min_eq_left hvb
          have hd0 : d₀ = b := max_eq_right hvb
          have heq1 : (⟨stdSimplex.obj₀Equiv.symm d₁, hmem1⟩ : (SSet.horn.{0} (n + 1) b).obj (op ⦋0⦌)) = y' := by
            apply Subtype.ext; apply stdSimplex.obj₀Equiv.injective; rw [Equiv.apply_symm_apply, hd1]
          have heq0 : (⟨stdSimplex.obj₀Equiv.symm d₀, hmem0⟩ : (SSet.horn.{0} (n + 1) b).obj (op ⦋0⦌)) = b₀ := by
            apply Subtype.ext; apply stdSimplex.obj₀Equiv.{0}.injective
            rw [Equiv.apply_symm_apply, hd0]
            dsimp only [b₀, b₀_raw]
            rw [Equiv.apply_symm_apply]
          rw [hmap0, hmap1, heq0, heq1] at hmax_min
          exact hmax_min.symm
        · have hd0 : d₀ = v_fin := max_eq_left hbv
          have hd1 : d₁ = b := min_eq_right hbv
          have heq0 : (⟨stdSimplex.obj₀Equiv.symm d₀, hmem0⟩ : (SSet.horn.{0} (n + 1) b).obj (op ⦋0⦌)) = y' := by
            apply Subtype.ext; apply stdSimplex.obj₀Equiv.{0}.injective; rw [Equiv.apply_symm_apply, hd0]
          have heq1 : (⟨stdSimplex.obj₀Equiv.symm d₁, hmem1⟩ : (SSet.horn.{0} (n + 1) b).obj (op ⦋0⦌)) = b₀ := by
            apply Subtype.ext; apply stdSimplex.obj₀Equiv.{0}.injective
            rw [Equiv.apply_symm_apply, hd1]
            dsimp only [b₀, b₀_raw]
            rw [Equiv.apply_symm_apply]
          rw [hmap0, hmap1, heq0, heq1] at hmax_min
          exact hmax_min
    refine ⟨⟨{
      l := constBoolHom Δ[n + 1] val
      fac_left := by
        ext d y
        rcases d with ⟨d⟩
        let pt0 : ⦋0⦌ ⟶ d := SimplexCategory.Hom.mk (OrderHom.const (Fin 1) 0)
        have hnat := ConcreteCategory.congr_hom (u.naturality pt0.op) y
        simp only [CategoryTheory.comp_apply] at hnat
        have hq : Q_bool.map pt0.op (u.app (op d) y) = u.app (op d) y := rfl
        rw [hq] at hnat
        have hu : u.app (op d) y = u.app (op ⦋0⦌) ((SSet.horn.{0} (n + 1) b : SSet.{0}).map pt0.op y) := hnat.symm
        simp only [CategoryTheory.NatTrans.comp_app, CategoryTheory.comp_apply]
        change val = (u.app (op d)) y
        rw [hu]
        exact (hconst_0 ((SSet.horn.{0} (n + 1) b : SSet.{0}).map pt0.op y)).symm
      fac_right := terminalIsTerminal.hom_ext _ _ }⟩⟩
  exact ⟨hfib.mem⟩

private lemma not_homotopy_constTrue_constFalse :
    ¬ BruteKQ.HomotopyRel Δ[0] Q_bool (constBoolHom Δ[0] true) (constBoolHom Δ[0] false) := by
  rintro ⟨H⟩
  let f : Δ[1] ⟶ Δ[0] ⊗ Δ[1] := lift (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[1])
  let K : Δ[1] ⟶ Q_bool := f ≫ H.h
  have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ f = ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc, lift_snd, Category.comp_id, ι₀_snd]
      exact stdSimplex.δ_one_eq_const
  have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ f = ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc, lift_snd, Category.comp_id, ι₁_snd]
      exact stdSimplex.δ_zero_eq_const
  have hK1 : stdSimplex.δ (1 : Fin 2) ≫ K = constBoolHom Δ[0] true := by
    rw [← Category.assoc, hδ1]; exact H.h₀
  have hK0 : stdSimplex.δ (0 : Fin 2) ≫ K = constBoolHom Δ[0] false := by
    rw [← Category.assoc, hδ0]; exact H.h₁
  let id1 : Δ[1] _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  let δ0 : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ 0
  let δ1 : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ 1
  have hnat0 := ConcreteCategory.congr_hom (K.naturality δ0.op) id1
  have hnat1 := ConcreteCategory.congr_hom (K.naturality δ1.op) id1
  have h0_eq : (Δ[1].map δ0.op id1) = (stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
    apply stdSimplex.obj₀Equiv.injective
    simp only [id1, δ0, stdSimplex.obj₀Equiv, stdSimplex.objEquiv, SimplexCategory.δ,
      stdSimplex.δ_zero_eq_const, SSet.const_app, Equiv.apply_symm_apply, Equiv.coe_fn_symm_mk,
      Equiv.coe_fn_mk]
    change (Fin.succAboveOrderEmb (0 : Fin 2)).toOrderHom 0 = (1 : Fin 2)
    decide
  have h1_eq : (Δ[1].map δ1.op id1) = (stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
    apply stdSimplex.obj₀Equiv.injective
    simp only [id1, δ1, stdSimplex.obj₀Equiv, stdSimplex.objEquiv, SimplexCategory.δ,
      stdSimplex.δ_one_eq_const, SSet.const_app, Equiv.apply_symm_apply, Equiv.coe_fn_symm_mk,
      Equiv.coe_fn_mk]
    change (Fin.succAboveOrderEmb (1 : Fin 2)).toOrderHom 0 = (0 : Fin 2)
    decide
  have hv0 : K.app (op ⦋0⦌) (Δ[1].map δ0.op id1) = false := by
    rw [h0_eq]
    exact ConcreteCategory.congr_hom (congr_app hK0 (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
  have hv1 : K.app (op ⦋0⦌) (Δ[1].map δ1.op id1) = true := by
    rw [h1_eq]
    exact ConcreteCategory.congr_hom (congr_app hK1 (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
  have htf : true = false := hv1.symm.trans (hnat1.trans (hnat0.symm.trans hv0))
  exact Bool.noConfusion htf

private lemma not_inH_of_subsingleton_source {X : SSet.{0}} (hsub : ∀ g₁ g₂ : X ⟶ Q_bool, g₁ = g₂)
    (f : X ⟶ Δ[0]) : ¬ BruteKQ.InH f := by
  intro hf
  have hbij := hf Q_bool Q_bool_kan
  have hpre : BruteKQ.HClass.precomp f Q_bool (Quot.mk _ (constBoolHom Δ[0] true)) =
      BruteKQ.HClass.precomp f Q_bool (Quot.mk _ (constBoolHom Δ[0] false)) := by
    change Quot.mk _ (f ≫ constBoolHom Δ[0] true) = Quot.mk _ (f ≫ constBoolHom Δ[0] false)
    rw [hsub (f ≫ constBoolHom Δ[0] true) (f ≫ constBoolHom Δ[0] false)]
  have hq : (Quot.mk (BruteKQ.HomotopyRel Δ[0] Q_bool) (constBoolHom Δ[0] true) :
      BruteKQ.HClass Δ[0] Q_bool) =
      Quot.mk (BruteKQ.HomotopyRel Δ[0] Q_bool) (constBoolHom Δ[0] false) := hbij.1 hpre
  letI : Setoid (Δ[0] ⟶ Q_bool) := ⟨BruteKQ.HomotopyRel Δ[0] Q_bool, @BruteKQ.homotopyRel_equivalence Δ[0] Q_bool Q_bool_kan⟩
  exact not_homotopy_constTrue_constFalse (Quotient.exact (α := Δ[0] ⟶ Q_bool) hq)

private lemma not_inH_coprod_inl :
    ¬ BruteKQ.InH (coprod.inl : (Δ[0] : SSet.{0}) ⟶ Δ[0] ⨿ Δ[0]) := by
  intro hf
  have hbij := hf Q_bool Q_bool_kan
  let m₁ : (Δ[0] : SSet.{0}) ⨿ Δ[0] ⟶ Q_bool := coprod.desc (constBoolHom Δ[0] true) (constBoolHom Δ[0] true)
  let m₂ : (Δ[0] : SSet.{0}) ⨿ Δ[0] ⟶ Q_bool := coprod.desc (constBoolHom Δ[0] true) (constBoolHom Δ[0] false)
  have hpre : BruteKQ.HClass.precomp (coprod.inl : (Δ[0] : SSet.{0}) ⟶ Δ[0] ⨿ Δ[0]) Q_bool (Quot.mk _ m₁) =
      BruteKQ.HClass.precomp (coprod.inl : (Δ[0] : SSet.{0}) ⟶ Δ[0] ⨿ Δ[0]) Q_bool (Quot.mk _ m₂) := by
    change Quot.mk _ (coprod.inl ≫ m₁) = Quot.mk _ (coprod.inl ≫ m₂)
    simp only [m₁, m₂, coprod.inl_desc]
  have hm : (Quot.mk (BruteKQ.HomotopyRel _ Q_bool) m₁ : BruteKQ.HClass _ Q_bool) =
      Quot.mk (BruteKQ.HomotopyRel _ Q_bool) m₂ := hbij.1 hpre
  have hinr := congr_arg (BruteKQ.HClass.precomp (coprod.inr : (Δ[0] : SSet.{0}) ⟶ Δ[0] ⨿ Δ[0]) Q_bool) hm
  change Quot.mk _ (coprod.inr ≫ m₁) = Quot.mk _ (coprod.inr ≫ m₂) at hinr
  simp only [m₁, m₂, coprod.inr_desc] at hinr
  letI : Setoid (Δ[0] ⟶ Q_bool) := ⟨BruteKQ.HomotopyRel Δ[0] Q_bool, @BruteKQ.homotopyRel_equivalence Δ[0] Q_bool Q_bool_kan⟩
  exact not_homotopy_constTrue_constFalse (Quotient.exact (α := Δ[0] ⟶ Q_bool) hinr)

lemma not_quillenEquiv_trivial {C : Type} [SmallCategory C]
    (K : ModelCategory SSet.{0}) (hK : KanQuillen K)
    (P : ModelCategory (SPre C)) (hP : Projective K P) :
    ¬ (QuillenEquivalence (trivialModel P) K ∨ QuillenEquivalence K (trivialModel P)) := by
  rintro (⟨L, R, adj, hLQ, hEq⟩ | ⟨L, R, adj, hLQ, hEq⟩)
  · have hX_cof : CofibrantIn (trivialModel P) (⊥_ SPre C) := fun {O} hO => by
      letI : ModelCategory (SPre C) := trivialModel P
      exact @MorphismProperty.of_isIso (SPre C) _ (cofibrations (SPre C)) _ _ _ _ (hO.to (⊥_ SPre C))
        ⟨⟨initialIsInitial.to O, hO.hom_ext _ _, initialIsInitial.hom_ext _ _⟩⟩
    have hY_fib : FibrantIn K (Δ[0] : SSet.{0}) := fun {O} hO => by
      rw [hK.2.1]
      intro A B i _
      refine ⟨fun {u v} sq => ⟨⟨{
        l := v ≫ stdSimplex.isTerminalObj₀.from O
        fac_left := by
          have hw : i ≫ v ≫ stdSimplex.isTerminalObj₀.from O =
              u ≫ hO.from Δ[0] ≫ stdSimplex.isTerminalObj₀.from O := by
            rw [← Category.assoc, ← sq.w, Category.assoc]
          rw [hw, stdSimplex.isTerminalObj₀.hom_ext (hO.from Δ[0] ≫ stdSimplex.isTerminalObj₀.from O) (𝟙 Δ[0]),
            Category.comp_id]
        fac_right := by
          rw [Category.assoc, hO.hom_ext (stdSimplex.isTerminalObj₀.from O ≫ hO.from Δ[0]) (𝟙 O),
            Category.comp_id] }⟩⟩⟩
    let f : L.obj (⊥_ SPre C) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
    have hw_f : weak K f := (hEq (⊥_ SPre C) Δ[0] hX_cof hY_fib f).2 trivial
    have hinH_f : BruteKQ.InH f := by
      rw [hK.2.2, ← SSet.anodyneExtensions_eq_llp_rlp] at hw_f
      exact BruteKQ.W_kan_le_InH f hw_f
    exact not_inH_of_subsingleton_source (fun g₁ g₂ =>
      (adj.homEquiv _ Q_bool).injective (initialIsInitial.hom_ext _ _)) f hinH_f
  · have hK_cof : ∀ Z : SSet.{0}, CofibrantIn K Z := fun Z {O} hO => by
      rw [hK.1]
      have hmono_app : ∀ d, Mono ((hO.to Z).app d) := fun d => by
        rw [mono_iff_injective]
        intro x
        have hinit : IsInitial (O.obj d) :=
          hO.isInitialObj ((evaluation SimplexCategoryᵒᵖ (Type 0)).obj d) O
        exact (hinit.to Empty x).elim
      exact @NatTrans.mono_of_mono_app _ _ _ _ _ _ (hO.to Z) hmono_app
    have hY_fib : FibrantIn (trivialModel P) (⊤_ SPre C) := fun {O} hO => by
      letI : ModelCategory (SPre C) := trivialModel P
      exact @MorphismProperty.of_isIso (SPre C) _ (fibrations (SPre C)) _ _ _ _ (hO.from (⊤_ SPre C))
        ⟨⟨terminalIsTerminal.from O, terminalIsTerminal.hom_ext _ _, hO.hom_ext _ _⟩⟩
    let X₁ : SSet.{0} := Δ[0]
    let X₂ : SSet.{0} := Δ[0] ⨿ Δ[0]
    let Y : SPre C := ⊤_ SPre C
    let g₁ : L.obj X₁ ⟶ Y := terminal.from _
    let g₂ : L.obj X₂ ⟶ Y := terminal.from _
    have hw1 : weak K (adj.homEquiv X₁ Y g₁) := (hEq X₁ Y (hK_cof X₁) hY_fib g₁).1 trivial
    have hw2 : weak K (adj.homEquiv X₂ Y g₂) := (hEq X₂ Y (hK_cof X₂) hY_fib g₂).1 trivial
    have hcomp : (coprod.inl : X₁ ⟶ X₂) ≫ adj.homEquiv X₂ Y g₂ = adj.homEquiv X₁ Y g₁ := by
      apply (adj.homEquiv X₁ Y).symm.injective
      rw [Equiv.symm_apply_apply]
      exact terminalIsTerminal.hom_ext _ _
    have hw_inl : weak K (coprod.inl : X₁ ⟶ X₂) := by
      letI : ModelCategory SSet.{0} := K
      have htwo := ModelCategory.cm2 (C := SSet.{0})
      exact htwo.of_postcomp _ _ hw2 (hcomp.symm ▸ hw1)
    have hinH_inl : BruteKQ.InH (coprod.inl : X₁ ⟶ X₂) := by
      rw [hK.2.2, ← SSet.anodyneExtensions_eq_llp_rlp] at hw_inl
      exact BruteKQ.W_kan_le_InH _ hw_inl
    exact not_inH_coprod_inl hinH_inl

end OMA.P_mo_472500

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472500.main) := by
  intro hmain
  obtain ⟨C, _, U, A, I, hPL, hI⟩ := BrutePL.exists_pl_presentation
  obtain ⟨K, hcofK, hfibK, hweakK⟩ := BruteKQ.exists_kan_quillen_raw
  have hK : OMA.S_mo_472500.KanQuillen K := by
    refine ⟨hcofK, hfibK, ?_⟩
    exact hweakK.trans (by rw [BruteKQ.W_kan, SSet.anodyneExtensions_eq_llp_rlp])
  obtain ⟨P, hP⟩ := BruteProj.exists_projective_model K hK C
  have hLB1 := OMA.P_mo_472500.leftBousfield_trivial K hK P hP
  have hLB2 := OMA.P_mo_472500.leftBousfield_interval_trivial P I
  exact OMA.P_mo_472500.not_quillenEquiv_trivial K hK P hP
    (hmain C U A I hPL hI ⊤ K P (OMA.P_mo_472500.trivialModel P)
      (OMA.P_mo_472500.trivialModel P) hK hP hLB1 hLB2)
