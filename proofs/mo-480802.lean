import OMAStatements.S_mo_480802

open Manifold OMA.S_mo_480802 Set
open scoped ContDiff Manifold Topology

noncomputable section
namespace OMA.EmbeddedFilling

abbrev H := EuclideanHalfSpace 4
abbrev P := Space 4 × Space 2

def splitEquiv : P ≃L[ℝ] Ambient :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp [P, Space, Ambient, Module.finrank_prod])

def plane : Space 4 →L[ℝ] Ambient :=
  splitEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)

def proj : Ambient →L[ℝ] Space 4 :=
  (ContinuousLinearMap.fst ℝ _ _).comp splitEquiv.symm.toContinuousLinearMap

@[simp] theorem proj_plane (v : Space 4) : proj (plane v) = v := by
  change (splitEquiv.symm (splitEquiv (v, 0))).1 = v
  rw [splitEquiv.symm_apply_apply]

/-- A local straightening in six-space. The last two coordinates cut out
the four-plane, and the first coordinate supplies its inward direction. -/
structure Slice (S : Set Ambient) (x : S) where
  e : OpenPartialHomeomorph Ambient Ambient
  mem : x.val ∈ e.source
  smooth : ContDiffOn ℝ ∞ e e.source
  smoothInv : ContDiffOn ℝ ∞ e.symm e.target
  image : ∀ y ∈ e.source, y ∈ S ↔ ∃ z : H, e y = plane z.val

namespace Slice

variable {S : Set Ambient} {x : S} (a : Slice S x)

def coord (y : S) : H := (𝓡∂ 4).symm (proj (a.e y.val))

lemma coord_val {y : S} (hy : y.val ∈ a.e.source) :
    (a.coord y).val = proj (a.e y.val) ∧ plane (a.coord y).val = a.e y.val := by
  obtain ⟨z, hz⟩ := (a.image y.val hy).mp y.property
  unfold coord
  rw [hz, proj_plane]
  have eq : (𝓡∂ 4).symm z.val = z := (𝓡∂ 4).left_inv z
  rw [eq]
  exact ⟨rfl, rfl⟩

def liftPoint (z : H) : S :=
  letI : Nonempty S := ⟨x⟩
  Function.invFun (Subtype.val : S → Ambient) (a.e.symm (plane z.val))

lemma lift_val {z : H} (hz : plane z.val ∈ a.e.target) :
    (a.liftPoint z).val = a.e.symm (plane z.val) := by
  have h : a.e.symm (plane z.val) ∈ S :=
    (a.image _ (a.e.map_target hz)).mpr ⟨z, a.e.right_inv hz⟩
  let : Nonempty S := ⟨x⟩
  exact Function.invFun_eq (f := (Subtype.val : S → Ambient)) ⟨⟨_, h⟩, rfl⟩

lemma lift_mem {z : H} (hz : plane z.val ∈ a.e.target) :
    (a.liftPoint z).val ∈ a.e.source := by
  rw [a.lift_val hz]
  exact a.e.map_target hz

lemma coord_mem {y : S} (hy : y.val ∈ a.e.source) :
    plane (a.coord y).val ∈ a.e.target := by
  rw [(a.coord_val hy).2]
  exact a.e.map_source hy

def chart : OpenPartialHomeomorph S H where
  source := Subtype.val ⁻¹' a.e.source
  target := (fun z : H => plane z.val) ⁻¹' a.e.target
  toFun := a.coord
  invFun := a.liftPoint
  map_source' := fun _ hy => a.coord_mem hy
  map_target' := fun _ hz => a.lift_mem hz
  left_inv' y hy := by
    apply Subtype.ext
    rw [a.lift_val (a.coord_mem hy), (a.coord_val hy).2, a.e.left_inv hy]
  right_inv' z hz := by
    apply EuclideanHalfSpace.ext
    rw [(a.coord_val (a.lift_mem hz)).1, a.lift_val hz, a.e.right_inv hz, proj_plane]
  open_source := a.e.open_source.preimage continuous_subtype_val
  open_target := a.e.open_target.preimage (plane.continuous.comp continuous_subtype_val)
  continuousOn_toFun :=
    (𝓡∂ 4).continuous_symm.comp_continuousOn
      (proj.continuous.comp_continuousOn
        (a.e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h)))
  continuousOn_invFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    exact (a.e.continuousOn_symm.comp
      (plane.continuous.comp continuous_subtype_val).continuousOn
        (fun _ h => h)).congr (fun _ h => a.lift_val h)

abbrev charts (A : ∀ x : S, Slice S x) : ChartedSpace H S where
  atlas := range (fun x => (A x).chart)
  chartAt x := (A x).chart
  mem_chart_source x := (A x).mem
  chart_mem_atlas x := ⟨x, rfl⟩

def parametrization (z : Space 4) := a.e.symm (plane z)

lemma smoothParam : ContDiffOn ℝ ∞ a.parametrization (plane ⁻¹' a.e.target) :=
  a.smoothInv.comp plane.contDiff.contDiffOn (fun _ h => h)

theorem manifold (A : ∀ x : S, Slice S x) :
    letI := charts A
    IsManifold (𝓡∂ 4) ∞ S := by
  let := charts A
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  let a := A x
  let b := A y
  have tr := proj.contDiff.comp_contDiffOn
    (b.smooth.comp_inter a.smoothParam)
  refine (tr.mono ?_).congr ?_
  · rintro _ ⟨hz, z, rfl⟩
    change (𝓡∂ 4).symm ((𝓡∂ 4) z) ∈ (a.chart.symm.trans b.chart).source at hz
    rw [(𝓡∂ 4).left_inv] at hz
    have h1 : plane z.val ∈ a.e.target := hz.1
    have h2 : (a.liftPoint z).val ∈ b.e.source := hz.2
    rw [a.lift_val h1] at h2
    exact ⟨h1, h2⟩
  · rintro _ ⟨hz, z, rfl⟩
    change (𝓡∂ 4).symm ((𝓡∂ 4) z) ∈ (a.chart.symm.trans b.chart).source at hz
    rw [(𝓡∂ 4).left_inv] at hz
    change (b.coord (a.liftPoint ((𝓡∂ 4).symm ((𝓡∂ 4) z)))).val =
      proj (b.e (a.e.symm (plane z.val)))
    have h2 : (a.liftPoint z).val ∈ b.e.source := hz.2
    rw [(𝓡∂ 4).left_inv, (b.coord_val h2).1, a.lift_val hz.1]

theorem embedding (A : ∀ x : S, Slice S x) :
    letI := charts A
    IsSmoothEmbedding (𝓡∂ 4) (𝓡 6) ∞ (Subtype.val : S → Ambient) := by
  let := charts A
  let := manifold A
  refine ⟨⟨Space 2, inferInstance, inferInstance, ?_⟩, Topology.IsEmbedding.subtypeVal⟩
  intro x
  let a := A x
  have ha : a.e ∈ IsManifold.maximalAtlas (𝓡 6) ∞ Ambient := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · exact contMDiffOn_iff_contDiffOn.mpr a.smooth
    · exact contMDiffOn_iff_contDiffOn.mpr a.smoothInv
  refine IsImmersionAtOfComplement.mk_of_charts splitEquiv a.chart a.e a.mem a.mem
    (IsManifold.subset_maximalAtlas (I := 𝓡∂ 4) (n := ∞) (M := S)
      (chart_mem_atlas H x)) ha (fun _ h => h) ?_
  intro v hv
  have hr : v ∈ range (𝓡∂ 4) := by rw [← (𝓡∂ 4).target_eq]; exact hv.1
  have hz := hv.2
  obtain ⟨z, rfl⟩ := hr
  change (𝓡∂ 4).symm ((𝓡∂ 4) z) ∈ a.chart.target at hz
  rw [(𝓡∂ 4).left_inv] at hz
  change a.e (a.liftPoint ((𝓡∂ 4).symm ((𝓡∂ 4) z))).val = plane z.val
  rw [(𝓡∂ 4).left_inv, a.lift_val hz, a.e.right_inv hz]

def D : Space 4 →L[ℝ] Ambient := fderiv ℝ a.parametrization (proj (a.e x.val))

lemma diffParam : DifferentiableAt ℝ a.parametrization (proj (a.e x.val)) := by
  have hm := a.coord_mem a.mem
  rw [(a.coord_val a.mem).1] at hm
  exact (a.smoothParam.contDiffAt ((a.e.open_target.preimage plane.continuous).mem_nhds hm)
    ).differentiableAt (by simp)

theorem inclusion_derivative (A : ∀ x : S, Slice S x) (w : S) :
    letI := charts A
    mfderiv (𝓡∂ 4) (𝓡 6) (Subtype.val : S → Ambient) w = (A w).D := by
  let := charts A
  let a := A w
  let g : S → Ambient := Subtype.val
  let u := extChartAt (𝓡∂ 4) w w
  have hu : u = proj (a.e w.val) := (a.coord_val a.mem).1
  have hd : MDifferentiableAt (𝓡∂ 4) (𝓡 6) g w :=
    (embedding A).contMDiff.mdifferentiable (by simp) w
  have he : writtenInExtChartAt (𝓡∂ 4) (𝓡 6) w g =ᶠ[𝓝[range (𝓡∂ 4)] u] a.parametrization := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 4) w] with z hz
    obtain ⟨t, rfl⟩ := extChartAt_target_subset_range (I := 𝓡∂ 4) w hz
    have ht : (𝓡∂ 4).symm ((𝓡∂ 4) t) ∈ a.chart.target := hz.2
    rw [(𝓡∂ 4).left_inv] at ht
    change (a.liftPoint ((𝓡∂ 4).symm ((𝓡∂ 4) t))).val = a.e.symm (plane t.val)
    rw [(𝓡∂ 4).left_inv, a.lift_val ht]
  rw [hd.mfderiv]
  have hu' : u ∈ range (𝓡∂ 4) := Set.mem_range_self _
  rw [he.fderivWithin_eq (he.self_of_nhdsWithin hu'),
    hu, (a.diffParam).fderivWithin (by rw [← hu]; exact (𝓡∂ 4).uniqueDiffOn _ hu')]
  rfl

theorem boundary_iff (A : ∀ x : S, Slice S x) (w : S) :
    letI := charts A
    w ∈ (𝓡∂ 4).boundary S ↔ proj ((A w).e w.val) 0 = 0 := by
  let := charts A
  change extChartAt (𝓡∂ 4) w w ∈ frontier (range (𝓡∂ 4)) ↔ _
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0 = ((A w).coord w).val 0 ↔ _
  rw [((A w).coord_val (A w).mem).1, eq_comm]

end Slice

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Space 3) M]
    (f : M → Ambient) (formsM : M → AmbientForm 3)

def Fills : Prop :=
  ∃ (W : TopCat) (charts : ChartedSpace (EuclideanHalfSpace 4) W),
    letI := charts
    T2Space W ∧ CompactSpace W ∧ IsManifold (𝓡∂ 4) ∞ W ∧
      ∃ (g : W → Ambient) (formsW : W → AmbientForm 4),
        IsSmoothEmbedding (𝓡∂ 4) (𝓡 6) ∞ g ∧
        Orients (fun w => mfderiv (𝓡∂ 4) (𝓡 6) g w) formsW ∧
        g '' (𝓡∂ 4).boundary W = Set.range f ∧
        AgreesOnBoundary f g formsM formsW

theorem fill_of_slices {S : Set Ambient} (hS : IsCompact S)
    (A : ∀ w : S, Slice S w) (vol : S → AmbientForm 4)
    (hor : Orients (fun w => (A w).D) vol)
    (hs : range f ⊆ S)
    (hb : ∀ w : S, proj ((A w).e w.val) 0 = 0 ↔ w.val ∈ range f)
    (ha : ∀ (w : S) (x : M), w.val = f x →
      ∃ n : Space 4, n 0 < 0 ∧ ∀ v : Fin 3 → Space 3, LinearIndependent ℝ v →
        let t := fun i => mfderiv (𝓡 3) (𝓡 6) f x (v i)
        0 < formsM x t ↔ 0 < vol w (Fin.cons ((A w).D n) t)) :
    Fills f formsM := by
  let := Slice.charts A
  let := Slice.manifold A
  refine ⟨TopCat.of S, Slice.charts A, inferInstanceAs (T2Space S),
    isCompact_iff_compactSpace.mp hS, Slice.manifold A, Subtype.val, vol,
    Slice.embedding A, ?_, ?_, ?_⟩
  · change Orients (fun w : S => mfderiv (𝓡∂ 4) (𝓡 6) (Subtype.val : S → Ambient) w) vol
    simp_rw [Slice.inclusion_derivative A]
    exact hor
  · change (Subtype.val : S → Ambient) '' (𝓡∂ 4).boundary S = range f
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (hb w).mp ((Slice.boundary_iff A w).mp hw)
    · intro hy
      exact ⟨⟨y, hs hy⟩, (Slice.boundary_iff A _).mpr ((hb _).mpr hy), rfl⟩
  · change AgreesOnBoundary f (Subtype.val : S → Ambient) formsM vol
    intro w _ x he
    obtain ⟨n, hn, h⟩ := ha w x he
    refine ⟨n, ?_, ?_⟩
    · rw [mfderiv_extChartAt_self]
      exact hn
    · rw [Slice.inclusion_derivative A]
      exact h

def std (d : ℕ) : Module.Basis (Fin d) ℝ (Space d) := PiLp.basisFun 2 ℝ (Fin d)

lemma independent_det {d : ℕ} [NeZero d] {v : Fin d → Space d} (hv : LinearIndependent ℝ v) :
    (std d).det v ≠ 0 :=
  ((std d).is_basis_iff_det.mp
    ⟨hv, hv.span_eq_top_of_card_eq_finrank (by simp [Space])⟩).ne_zero

lemma eval_det {d : ℕ} (vol : AmbientForm d) (L : Space d →L[ℝ] Ambient)
    (v : Fin d → Space d) :
    vol (fun i => L (v i)) = vol (fun i => L (std d i)) * (std d).det v := by
  let p := vol.compLinearMap L.toLinearMap
  exact congrArg (fun g : AlternatingMap ℝ (Space d) ℝ (Fin d) => g v)
    (p.eq_smul_basis_det (std d))

lemma same_sign {a b : ℝ} (h : 0 < a * b) : 0 < a ↔ 0 < b := by
  rcases mul_pos_iff.mp h with h | h
  · exact iff_of_true h.1 h.2
  · exact iff_of_false (not_lt.mpr h.1.le) (not_lt.mpr h.2.le)

theorem agree_all_frames (vol : AmbientForm 3) (η : AmbientForm 4)
    (L : Space 3 →L[ℝ] Ambient) (n : Ambient)
    (h : 0 < vol (fun i => L (std 3 i)) * η (Fin.cons n (fun i => L (std 3 i))))
    (v : Fin 3 → Space 3) (hv : LinearIndependent ℝ v) :
    0 < vol (fun i => L (v i)) ↔ 0 < η (Fin.cons n (fun i => L (v i))) := by
  apply same_sign
  change 0 < vol (fun i => L (v i)) * (η.curryLeft n) (fun i => L (v i))
  rw [eval_det vol L, eval_det (η.curryLeft n) L, mul_mul_mul_comm]
  exact mul_pos h (mul_self_pos.mpr (independent_det hv))

def tangent (x : M) (i : Fin 3) : Ambient := mfderiv (𝓡 3) (𝓡 6) f x (std 3 i)

/-- Local equations expressed as six functions, including three free coordinates.
Only the derivative at the specified point has to be certified invertible. -/
structure Equations (S : Set Ambient) (x : S) where
  F : Ambient → Ambient
  L : Ambient ≃L[ℝ] Ambient
  deriv : HasFDerivAt F L.toContinuousLinearMap x.val
  smooth : ∀ᶠ y in 𝓝 x.val, ContDiffAt ℝ ∞ F y
  locus : ∀ᶠ y in 𝓝 x.val, y ∈ S ↔ ∃ z : H, F y = plane z.val

namespace Equations
variable {S : Set Ambient} {x : S} (q : Equations S x)

def frameMap : Space 4 →L[ℝ] Ambient := q.L.symm.toContinuousLinearMap.comp plane

theorem exists_slice :
    ∃ a : Slice S x, (a.e : Ambient → Ambient) = q.F ∧ a.D = q.frameMap := by
  have hd : ContDiffAt ℝ ∞ q.F x.val := q.smooth.self_of_nhds
  let e := hd.toOpenPartialHomeomorph q.F q.deriv (by simp)
  have he : x.val ∈ e.source := hd.mem_toOpenPartialHomeomorph_source q.deriv (by simp)
  have hn : ∀ᶠ y in 𝓝 x.val,
      ∃ B : Ambient ≃L[ℝ] Ambient, B.toContinuousLinearMap = fderiv ℝ q.F y := by
    have ht := hd.continuousAt_fderiv (by simp)
    have hm := q.L.nhds
    rw [← q.deriv.fderiv] at hm
    exact ht.preimage_mem_nhds hm
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp (q.smooth.and (hn.and q.locus))
  let b := e.restrOpen U ho
  have hm : x.val ∈ b.source := ⟨he, hx⟩
  have hs : ContDiffOn ℝ ∞ b b.source := by
    intro y hy
    exact (hU hy.2).1.contDiffWithinAt
  have hi : ContDiffOn ℝ ∞ b.symm b.target := by
    intro z hz
    have hy := hU (b.map_target hz).2
    obtain ⟨B,hB⟩ := hy.2.1
    have dh : HasFDerivAt b B.toContinuousLinearMap (b.symm z) := by
      rw [hB]
      exact (hy.1.differentiableAt (by simp)).hasFDerivAt
    exact (b.contDiffAt_symm hz dh hy.1).contDiffWithinAt
  let a : Slice S x := ⟨b, hm, hs, hi, fun _ hy => (hU hy.2).2.2⟩
  refine ⟨a, rfl, ?_⟩
  have hp : plane (proj (b x.val)) = b x.val := by
    have h := (a.coord_val a.mem).2
    rw [(a.coord_val a.mem).1] at h
    exact h
  have hi' : HasFDerivAt b.symm q.L.symm.toContinuousLinearMap (plane (proj (b x.val))) := by
    rw [hp]
    apply b.hasFDerivAt_symm (b.map_source hm)
    rw [b.left_inv hm]
    exact q.deriv
  exact (hi'.comp (proj (b x.val)) plane.hasFDerivAt).fderiv

end Equations

theorem fill_empty [IsEmpty M] : Fills f formsM := by
  let S : Set Ambient := ∅
  have he : IsEmpty S := by unfold S; infer_instance
  exact fill_of_slices f formsM isCompact_empty (fun w : S => isEmptyElim w) (fun _ => 0)
    ⟨continuous_const,fun w => isEmptyElim w⟩
    (by rintro _ ⟨x, _⟩; exact isEmptyElim x) (fun w => isEmptyElim w) (fun w => isEmptyElim w)

abbrev Normal := ℝ × Space 2
abbrev Model := Space 3 × Normal

def insertFirst : (Space 3 × ℝ) ≃L[ℝ] Space 4 :=
  (ContinuousLinearEquiv.prodComm ℝ (Space 3) ℝ).trans <|
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ))).trans <|
    (Fin.consLinearEquiv ℝ (fun _ : Fin 4 => ℝ)).toContinuousLinearEquiv.trans
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm

def pack : Model ≃L[ℝ] Ambient :=
  (ContinuousLinearEquiv.prodAssoc ℝ (Space 3) ℝ (Space 2)).symm.trans <|
    (insertFirst.prodCongr (ContinuousLinearEquiv.refl ℝ (Space 2))).trans splitEquiv

lemma pack_apply (u : Model) : pack u = splitEquiv (insertFirst (u.1, u.2.1), u.2.2) := rfl

lemma insertFirst_zero (p : Space 3 × ℝ) : insertFirst p 0 = p.2 := rfl

lemma proj_pack_zero (u : Model) : proj (pack u) 0 = u.2.1 := by
  change (splitEquiv.symm (splitEquiv (insertFirst (u.1, u.2.1), u.2.2))).1 0 = _
  rw [splitEquiv.symm_apply_apply]
  exact insertFirst_zero _

lemma pack_mem (p : Model) :
    (∃ z : H, pack p = plane z.val) ↔ 0 ≤ p.2.1 ∧ p.2.2 = 0 := by
  constructor
  · rintro ⟨z, hz⟩
    rw [pack_apply] at hz
    have h := splitEquiv.injective (show splitEquiv (insertFirst (p.1, p.2.1), p.2.2) =
      splitEquiv (z.val, 0) from hz)
    have h0 := congrArg (fun u : P => u.1 0) h
    change p.2.1 = z.val 0 at h0
    exact ⟨h0.symm ▸ z.property, congrArg Prod.snd h⟩
  · rintro ⟨ht, hv⟩
    refine ⟨⟨insertFirst (p.1, p.2.1), ht⟩, ?_⟩
    rw [pack_apply, hv]
    rfl

theorem normal_dimension (hf : IsSmoothEmbedding (𝓡 3) (𝓡 6) ∞ f) (x : M) :
    IsImmersionAtOfComplement Normal (𝓡 3) (𝓡 6) ∞ f x := by
  obtain ⟨V, gV, nV, h⟩ := hf.isImmersion.isImmersionAt x
  let := h.equiv.symm.toLinearEquiv.finiteDimensional
  let : FiniteDimensional ℝ V :=
    Module.Finite.of_surjective (LinearMap.snd ℝ (Space 3) V) (fun v => ⟨(0, v), rfl⟩)
  have hr := h.equiv.toLinearEquiv.finrank_eq
  apply h.trans_F (ContinuousLinearEquiv.ofFinrankEq ?_)
  simp [Module.finrank_prod, Space, Normal] at hr ⊢
  omega

/-- Straightening of the entire image in an ambient neighborhood, including
exclusion of other sheets via the inducing property of the embedding. -/
theorem local_model (hf : IsSmoothEmbedding (𝓡 3) (𝓡 6) ∞ f) (x : M) :
    ∃ (G : Ambient → Model) (B : Ambient ≃L[ℝ] Model),
      HasFDerivAt G B.toContinuousLinearMap (f x) ∧
      (∀ᶠ y in 𝓝 (f x), ContDiffAt ℝ ∞ G y) ∧
      (∀ᶠ y in 𝓝 (f x), y ∈ range f ↔ (G y).2 = 0) := by
  let h := normal_dimension f hf x
  let G : Ambient → Model := fun y => h.equiv.symm (h.codChart y)
  have he := contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas
  have hi := contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas
  have hd : h.codChart.MDifferentiable (𝓡 6) (𝓡 6) :=
    ⟨he.mdifferentiableOn (by simp), hi.mdifferentiableOn (by simp)⟩
  let D : Ambient ≃L[ℝ] Ambient := hd.mfderiv h.mem_codChart_source
  have hd' : HasFDerivAt h.codChart D.toContinuousLinearMap (f x) := by
    change HasFDerivAt h.codChart (mfderiv (𝓡 6) (𝓡 6) h.codChart (f x)) (f x)
    rw [mfderiv_eq_fderiv]
    exact ((he.contDiffOn.contDiffAt
      (h.codChart.open_source.mem_nhds h.mem_codChart_source)).differentiableAt
        (by simp)).hasFDerivAt
  refine ⟨G, D.trans h.equiv.symm, h.equiv.symm.hasFDerivAt.comp (f x) hd', ?_, ?_⟩
  · filter_upwards [h.codChart.open_source.mem_nhds h.mem_codChart_source] with y hy
    exact h.equiv.symm.contDiff.contDiffAt.comp y
      (he.contDiffOn.contDiffAt (h.codChart.open_source.mem_nhds hy))
  have hcoord : ∀ z ∈ h.domChart.target,
      h.codChart (f (h.domChart.symm z)) = h.equiv (z, 0) := by
    intro z hz
    exact h.writtenInCharts (show z ∈ (h.domChart.extend (𝓡 3)).target from
      ⟨(𝓡 3).map_source (by simp), hz⟩)
  have hpt : ∀ u ∈ h.domChart.source, G (f u) = (h.domChart u, 0) := by
    intro u hu
    have ht := hcoord _ (h.domChart.map_source hu)
    rw [h.domChart.left_inv hu] at ht
    unfold G
    rw [ht, h.equiv.symm_apply_apply]
  obtain ⟨U, ho, hU⟩ := hf.isEmbedding.isInducing.isOpen_iff.mp h.domChart.open_source
  have hx : f x ∈ U := by
    change x ∈ f ⁻¹' U
    rw [hU]
    exact h.mem_domChart_source
  have hg : ContinuousAt G (f x) :=
    h.equiv.symm.continuous.continuousAt.comp (h.codChart.continuousAt h.mem_codChart_source)
  have hxt : (G (f x)).1 ∈ h.domChart.target := by
    rw [hpt _ h.mem_domChart_source]
    exact h.domChart.map_source h.mem_domChart_source
  filter_upwards [ho.mem_nhds hx, h.codChart.open_source.mem_nhds h.mem_codChart_source,
    hg.fst.preimage_mem_nhds (h.domChart.open_target.mem_nhds hxt)] with y hy hc ht
  constructor
  · rintro ⟨u, rfl⟩
    have hu : u ∈ h.domChart.source := by rw [← hU]; exact hy
    rw [hpt u hu]
  · intro h0
    have h1 : (G y).1 ∈ h.domChart.target := ht
    refine ⟨h.domChart.symm (G y).1, h.codChart.injOn
      (h.source_subset_preimage_source (h.domChart.map_target h1)) hc ?_⟩
    rw [hcoord _ h1, ← h0, Prod.mk.eta]
    exact h.equiv.apply_symm_apply _

end OMA.EmbeddedFilling
namespace OMA.EmbeddedFilling

theorem dense_exterior {M : Type} [TopologicalSpace M] [ChartedSpace (Space 3) M]
    {f : M → Ambient} (hf : IsSmoothEmbedding (𝓡 3) (𝓡 6) ∞ f) :
    Dense (range f)ᶜ := by
  rw [← interior_eq_empty_iff_dense_compl, eq_empty_iff_forall_notMem]
  intro y hy
  obtain ⟨x,rfl⟩ := interior_subset hy
  obtain ⟨G,B,hB,-,h⟩ := local_model f hf x
  let L := ContinuousLinearMap.snd ℝ (Space 3) Normal
  have he : (fun z => (G z).2) =ᶠ[𝓝 (f x)] fun _ => (0 : Normal) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hy,h] with z hz h'
    exact h'.mp hz
  have hzero := (L.hasFDerivAt.comp (f x) hB).unique
    ((hasFDerivAt_const (0 : Normal) (f x) (𝕜 := ℝ)).congr_of_eventuallyEq he)
  obtain ⟨v,hv⟩ := exists_ne (0 : Normal)
  apply hv
  have t := DFunLike.congr_fun hzero (B.symm (0,v))
  change (B (B.symm (0,v))).2 = 0 at t
  rwa [B.apply_symm_apply] at t

end OMA.EmbeddedFilling
end

open OMA.S_mo_480802 Filter Set Topology
open scoped ContDiff Manifold

noncomputable section
namespace OMA.Descent

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Subdivide a compact convex set by finitely many separating hyperplanes. -/
theorem subdivide {K : Set E} (hk : IsCompact K) (hc : Convex ℝ K)
    (p : Set E → Prop) (he : p ∅)
    (hl : ∀ x ∈ K, ∃ u ∈ 𝓝 x, ∀ s ⊆ u, p s)
    (hg : ∀ s t : Set E, s ⊆ K → t ⊆ K → IsCompact s → IsCompact t →
      Convex ℝ s → Convex ℝ t → p s → p t → p (s ∪ t)) : p K := by
  classical
  let U := {u : Set E | IsOpen u ∧ ∀ s ⊆ u, p s}
  have hu : K ⊆ ⋃₀ U := by
    intro x hx
    obtain ⟨u, hm, hp⟩ := hl x hx
    exact mem_sUnion.mpr ⟨interior u, ⟨isOpen_interior,
      fun s hs => hp s (hs.trans interior_subset)⟩, mem_interior_iff_mem_nhds.mpr hm⟩
  obtain ⟨δ, hd, hδ⟩ := lebesgue_number_lemma_of_metric_sUnion hk (fun _ h => h.1) hu
  let W : (E →L[ℝ] ℝ) × ℝ → Set (E × E) :=
    fun b => {z | b.1 z.1 < b.2 ∧ b.2 < b.1 z.2}
  have hw : ∀ b, IsOpen (W b) := fun b =>
    (isOpen_lt (b.1.continuous.comp continuous_fst) continuous_const).inter
      (isOpen_lt continuous_const (b.1.continuous.comp continuous_snd))
  let D := (K ×ˢ K) ∩ {z : E × E | δ ≤ dist z.1 z.2}
  have hdK : IsCompact D := (hk.prod hk).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have hcover : D ⊆ ⋃ b, W b := by
    rintro ⟨x,y⟩ ⟨_, h⟩
    change δ ≤ dist x y at h
    obtain ⟨b, _, hb⟩ := exists_dual_vector'' ℝ (y - x)
    rw [map_sub, ← dist_eq_norm, dist_comm] at hb
    change b y - b x = dist x y at hb
    exact mem_iUnion.mpr ⟨(b,(b x + b y)/2), show b x < (b x + b y)/2 ∧
      (b x + b y)/2 < b y by constructor <;> linarith⟩
  obtain ⟨T, ht⟩ := hdK.elim_finite_subcover W hw hcover
  have aux : ∀ t : Finset ((E →L[ℝ] ℝ) × ℝ), ∀ s ⊆ K, IsCompact s → Convex ℝ s →
      (∀ x ∈ s, ∀ y ∈ s, δ ≤ dist x y → ∃ b ∈ t, (x,y) ∈ W b) → p s := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro s hs _ _ h
      rcases s.eq_empty_or_nonempty with h0 | ⟨x,hx⟩
      · exact h0.symm ▸ he
      obtain ⟨u,hu',hxu⟩ := hδ x (hs hx)
      apply hu'.2 s
      intro y hy
      apply hxu
      rw [Metric.mem_ball]
      by_contra! hle
      simpa using h y hy x hx hle
    | @insert b t _ ih =>
      intro s hs hsk hsc h
      let A := s ∩ {x | b.1 x ≤ b.2}
      let B := s ∩ {x | b.2 ≤ b.1 x}
      have hA : IsCompact A := hsk.inter_right (isClosed_le b.1.continuous continuous_const)
      have hB : IsCompact B := hsk.inter_right (isClosed_le continuous_const b.1.continuous)
      have cA : Convex ℝ A := hsc.inter (convex_halfSpace_le b.1.toLinearMap.isLinear _)
      have cB : Convex ℝ B := hsc.inter (convex_halfSpace_ge b.1.toLinearMap.isLinear _)
      have eq : A ∪ B = s := by
        ext x
        simp only [A,B, mem_union, mem_inter_iff, mem_ofPred_eq]
        grind
      rw [← eq]
      have asub : A ⊆ K := inter_subset_left.trans hs
      have bsub : B ⊆ K := inter_subset_left.trans hs
      refine hg A B asub bsub hA hB cA cB (ih A asub hA cA ?_) (ih B bsub hB cB ?_)
      · intro x hx y hy hxy
        obtain ⟨d, hd', hw'⟩ := h x hx.1 y hy.1 hxy
        rcases Finset.mem_insert.mp hd' with rfl | hdt
        · exact False.elim ((not_lt.mpr hy.2) hw'.2)
        exact ⟨d,hdt,hw'⟩
      · intro x hx y hy hxy
        obtain ⟨d, hd', hw'⟩ := h x hx.1 y hy.1 hxy
        rcases Finset.mem_insert.mp hd' with rfl | hdt
        · exact False.elim ((not_lt.mpr hx.2) hw'.1)
        exact ⟨d,hdt,hw'⟩
  exact aux T K subset_rfl hk hc fun x hx y hy hxy => by
    obtain ⟨b,hb,hb'⟩ := mem_iUnion₂.mp (ht (show (x,y) ∈ D from ⟨⟨hx,hy⟩,hxy⟩))
    exact ⟨b,hb,hb'⟩

abbrev X := Ambient
variable {A : Type} [AddCommGroup A]

def Loc (P : X → A → Prop) (x : X) (f : X → A) : Prop :=
  ∃ g : A, ∀ᶠ y in 𝓝 x, P y (f y - g)

def Lifts (P : X → A → Prop) (S : Set X) : Prop :=
  ∀ f, (∀ x ∈ S, Loc P x f) → ∃ g, ∀ x ∈ S, P x (f x - g)

structure Rule (P : X → A → Prop) : Prop where
  zero : ∀ x, P x 0
  sub : ∀ x a b, P x a → P x b → P x (a - b)
  near : ∀ x a, P x a → ∀ᶠ y in 𝓝 x, P y a

lemma Rule.add {P : X → A → Prop} (r : Rule P) (x : X) (a b : A)
    (ha : P x a) (hb : P x b) : P x (a + b) := by
  simpa using r.sub x a _ ha (r.sub x 0 b (r.zero x) hb)

lemma Rule.loc {P : X → A → Prop} (r : Rule P) : Rule (Loc P) where
  zero x := ⟨0, Eventually.of_forall fun y => by simpa using r.zero y⟩
  sub x a b ha hb := by
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    refine ⟨u-v, ?_⟩
    filter_upwards [hu,hv] with y hy hz
    change P y (a y - b y - (u-v))
    rw [sub_sub_sub_comm]
    exact r.sub _ _ _ hy hz
  near x a ha := by
    obtain ⟨u, hu⟩ := ha
    exact hu.eventually_nhds.mono fun y hy => ⟨u,hy⟩

theorem split_near {S T : Set X} (hs : IsCompact S) (ht : IsCompact T)
    {p : X → Prop} (hp : ∀ x ∈ S ∩ T, ∀ᶠ y in 𝓝 x, p y) :
    ∃ U ∈ 𝓝ˢ S, ∃ V ∈ 𝓝ˢ T, ∀ y ∈ U ∩ V, p y := by
  have h : {y | p y} ∈ 𝓝ˢ (S ∩ T) := mem_nhdsSet_iff_forall.mpr hp
  rw [hs.nhdsSet_inter_eq ht] at h
  exact mem_inf_iff_superset.mp h

theorem splice {S T : Set X} (hs : IsCompact S) (ht : IsCompact T)
    {B : Type} (u v : X → B) {p : X → B → B → Prop}
    (hp : ∀ x ∈ S ∩ T, ∀ᶠ y in 𝓝 x, p y (u y) (v y))
    (hr : ∀ x b, p x b b) (hsy : ∀ x a b, p x a b → p x b a) :
    ∃ w : X → B, (∀ x ∈ S, ∀ᶠ y in 𝓝 x, p y (u y) (w y)) ∧
      ∀ x ∈ T, ∀ᶠ y in 𝓝 x, p y (v y) (w y) := by
  classical
  obtain ⟨U,hU,V,hV,h⟩ := split_near hs ht hp
  refine ⟨U.piecewise u v, ?_, ?_⟩
  · intro x hx
    filter_upwards [mem_nhdsSet_iff_forall.mp hU x hx] with y hy
    rw [piecewise_eq_of_mem _ _ _ hy]
    exact hr _ _
  · intro x hx
    filter_upwards [mem_nhdsSet_iff_forall.mp hV x hx] with y hy
    by_cases hu : y ∈ U
    · rw [piecewise_eq_of_mem _ _ _ hu]
      exact hsy _ _ _ (h y ⟨hu,hy⟩)
    rw [piecewise_eq_of_notMem _ _ _ hu]
    exact hr _ _

def Merges (P : X → A → Prop) (S T : Set X) : Prop :=
  ∀ a b, (∀ x ∈ S ∩ T, P x (a-b)) →
    ∃ w, (∀ x ∈ S, P x (a-w)) ∧ ∀ x ∈ T, P x (b-w)

lemma merge_adjust {B : Type} [AddCommGroup B] {P : X → (X → B) → Prop}
    (r : Rule P) (q : X → B → Prop) (hq : ∀ x, q x 0)
    (hm : ∀ x b, q x b → q x (-b)) (hl : ∀ x (a : X → B), (∀ᶠ y in 𝓝 x, q y (a y)) → P x a)
    {S T : Set X} (hs : IsCompact S) (ht : IsCompact T)
    (hc : ∀ a, (∀ x ∈ S ∩ T, P x a) → ∃ c, (∀ x, P x c) ∧
      ∀ x ∈ S ∩ T, ∀ᶠ y in 𝓝 x, q y (a y - c y)) :
    Merges P S T := by
  intro a b h
  obtain ⟨c,hc',h'⟩ := hc (a-b) h
  obtain ⟨w,ha,hb⟩ := splice hs ht a (b+c) (p := fun y u v => q y (u-v))
    (fun x hx => (h' x hx).mono fun y hy => by
      change q y (a y - (b y + c y))
      rw [← sub_sub]
      exact hy)
    (by intros; simpa using hq _) (by intro x a b h; simpa using hm x _ h)
  refine ⟨w, fun x hx => hl x (a-w) (ha x hx), fun x hx => ?_⟩
  have t := r.sub x _ _ (hl x (b+c-w) (hb x hx)) (hc' x)
  convert t using 1
  abel

lemma loc_merge {P : X → A → Prop} (r : Rule P) {S T : Set X}
    (hs : IsCompact S) (ht : IsCompact T) (h : Lifts P (S ∩ T)) :
    Merges (Loc P) S T := by
  refine merge_adjust r.loc P r.zero (fun x a ha => ?_)
    (fun x a ha => ⟨0, by simpa using ha⟩) hs ht ?_
  · simpa using r.sub x _ _ (r.zero x) ha
  intro a ha
  obtain ⟨g,hg⟩ := h a ha
  refine ⟨fun _ => g, fun _ => ⟨g, Eventually.of_forall (fun y => by simpa using r.zero y)⟩, ?_⟩
  intro x hx
  obtain ⟨b,hb⟩ := ha x hx
  have hbg : P x (b-g) := by
    convert r.sub x _ _ (hg x hx) hb.self_of_nhds using 1
    abel
  filter_upwards [hb, r.near x _ hbg] with y hy hz
  simpa using r.add y _ _ hy hz

def Solves (P : X → A → Prop) (f : X → A) (S : Set X) : Prop :=
  ∃ g, ∀ x ∈ S, P x (f x - g)

lemma solve_merge {P : X → A → Prop} (r : Rule P) {S T : Set X}
    (hm : Merges P S T) {f : X → A} (hs : Solves P f S) (ht : Solves P f T) :
    Solves P f (S ∪ T) := by
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ := ht
  obtain ⟨w,hw,hw'⟩ := hm a b fun x hx => by
    convert r.sub x _ _ (hb x hx.2) (ha x hx.1) using 1
    abel
  refine ⟨w, ?_⟩
  rintro x (hx | hx)
  · simpa using r.add x _ _ (ha x hx) (hw x hx)
  · simpa using r.add x _ _ (hb x hx) (hw' x hx)

def Cell (S : Set X) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (K : Set E) (u : E → X), IsCompact K ∧ Convex ℝ K ∧ Continuous u ∧
    InjOn u K ∧ S = u '' K

lemma Cell.compact {S : Set X} (h : Cell S) : IsCompact S := by
  obtain ⟨F,ins,ns,K,u,hk,_,hu,_,rfl⟩ := h
  exact hk.image hu

lemma Cell.connected {S : Set X} (h : Cell S) : IsPreconnected S := by
  obtain ⟨F,ins,ns,K,u,_,hc,hu,_,rfl⟩ := h
  exact hc.isPreconnected.image _ hu.continuousOn

lemma cell_induction {S : Set X} (h : Cell S) (p : Set X → Prop) (he : p ∅)
    (hl : ∀ x ∈ S, ∃ u ∈ 𝓝 x, ∀ s ⊆ u, p s)
    (hg : ∀ s t : Set X, IsCompact s → IsCompact t → Cell (s ∩ t) →
      p s → p t → p (s ∪ t)) : p S := by
  obtain ⟨F,ins,ns,K,u,hk,hc,hu,hi,rfl⟩ := h
  apply subdivide hk hc (fun s => p (u '' s)) (by simpa)
  · intro x hx
    obtain ⟨v,hv,hp⟩ := hl (u x) ⟨x,hx,rfl⟩
    exact ⟨u ⁻¹' v, hu.continuousAt.preimage_mem_nhds hv,
      fun s hs => hp _ (image_subset_iff.mpr hs)⟩
  · intro s t hs ht sk tk sc tc ps pt
    rw [image_union]
    exact hg _ _ (sk.image hu) (tk.image hu)
      ⟨F,ins,ns,s ∩ t,u,sk.inter tk,sc.inter tc,hu,hi.mono (inter_subset_left.trans hs),
        (hi.image_inter hs ht).symm⟩ ps pt

lemma lift_cell {P : X → A → Prop} (r : Rule P) {S : Set X} (h : Cell S)
    (hm : ∀ s t, IsCompact s → IsCompact t → Cell (s ∩ t) → Merges P s t) :
    Lifts P S := by
  intro f hf
  apply cell_induction h (Solves P f) ⟨0, by simp⟩
  · intro x hx
    obtain ⟨g,hg⟩ := hf x hx
    exact ⟨_, hg, fun _ hs => ⟨g, fun _ hy => hs hy⟩⟩
  · exact fun s t hs ht hc => solve_merge r (hm s t hs ht hc)

abbrev Gauge := X → ℂ
variable (D : Set X)

def LogAt (x : X) (a g : Gauge) : Prop :=
  ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y ∧ (y ∈ D → Complex.exp (a y - g y) = 1)

def Reg (x : X) (a : Gauge) : Prop := ∃ g, LogAt D x a g

theorem reg_rule : Rule (Reg D) where
  zero x := ⟨0, Eventually.of_forall fun y => ⟨contDiffAt_const, by simp⟩⟩
  sub x a b ha hb := by
    obtain ⟨g,hg⟩ := ha
    obtain ⟨k,hk⟩ := hb
    refine ⟨g-k, ?_⟩
    filter_upwards [hg,hk] with y hy hz
    refine ⟨hy.1.sub hz.1, fun h => ?_⟩
    simp only [Pi.sub_apply, sub_sub_sub_comm (a y) (b y) (g y) (k y),
      Complex.exp_sub (a y - g y) (b y - k y), hy.2 h, hz.2 h, div_one]
  near x a h := by
    obtain ⟨g,hg⟩ := h
    exact (Eventually.eventually_nhds hg).mono fun y hy => ⟨g,hy⟩

lemma log_unique (hd : Dense D) {x : X} {a g k : Gauge}
    (hg : LogAt D x a g) (hk : LogAt D x a k) :
    ∀ᶠ y in 𝓝 x, Complex.exp ((g-k) y) = 1 := by
  filter_upwards [(Eventually.and hg hk).eventually_nhds] with y hy
  have hc : ContinuousAt (fun z => Complex.exp ((g-k) z)) y :=
    (hy.self_of_nhds.1.1.continuousAt.sub hy.self_of_nhds.2.1.continuousAt).cexp
  have h : NeBot (𝓝[D] y) := mem_closure_iff_nhdsWithin_neBot.mp (hd y)
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[D] y) (hc.tendsto.mono_left nhdsWithin_le_nhds)
    tendsto_const_nhds ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds hy, self_mem_nhdsWithin] with z hz hD
  exact Complex.exp_eq_exp_iff_exp_sub_eq_one.mp
    ((Complex.exp_eq_exp_iff_exp_sub_eq_one.mpr (hz.1.2 hD)).symm.trans
      (Complex.exp_eq_exp_iff_exp_sub_eq_one.mpr (hz.2.2 hD)))

lemma log_merge (hd : Dense D) {S T : Set X} (hs : IsCompact S) (ht : IsCompact T)
    (hi : IsPreconnected (S ∩ T)) (a : Gauge)
    (ha : ∃ g, ∀ x ∈ S, LogAt D x a g) (hb : ∃ k, ∀ x ∈ T, LogAt D x a k) :
    ∃ g, ∀ x ∈ S ∪ T, LogAt D x a g := by
  obtain ⟨g,hg⟩ := ha
  obtain ⟨k,hk⟩ := hb
  let Z := Complex.exp ⁻¹' {1}
  have hz : IsDiscrete Z :=
    isDiscrete_iff_discreteTopology.mpr
      (Complex.isCoveringMapOn_exp 1 (by simp)).discreteTopology_fiber
  have hn : ∀ x ∈ S ∩ T, ∀ᶠ y in 𝓝 x, Complex.exp ((g-k) y) = 1 :=
    fun x hx => log_unique D hd (hg x hx.1) (hk x hx.2)
  have hc : ∀ x ∈ S ∩ T, ContinuousAt (g-k) x := fun x hx =>
    (hg x hx.1).self_of_nhds.1.continuousAt.sub (hk x hx.2).self_of_nhds.1.continuousAt
  obtain ⟨z,hz',he⟩ := hi.eqOn_const_of_mapsTo hz
    (fun x hx => (hc x hx).continuousWithinAt)
    (fun x hx => (hn x hx).self_of_nhds) (show Z.Nonempty from ⟨0,Complex.exp_zero⟩)
  obtain ⟨U,hU,hsub⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hz z hz'
  have hzU : z ∈ U := (show z ∈ U ∩ Z by rw [hsub]; exact rfl).1
  have eq : ∀ x ∈ S ∩ T, ∀ᶠ y in 𝓝 x, g y = k y + z := by
    intro x hx
    have hm : (g-k) x ∈ U := (show (g-k) x = z from he hx).symm ▸ hzU
    filter_upwards [hn x hx, (hc x hx).preimage_mem_nhds (hU.mem_nhds hm)] with y hy hy'
    have heq : g y - k y = z := by
      have hm' : (g-k) y ∈ U ∩ Z := ⟨hy',hy⟩
      rw [hsub] at hm'
      exact hm'
    exact (sub_eq_iff_eq_add.mp heq).trans (add_comm _ _)
  obtain ⟨w,hw,hw'⟩ := splice hs ht g (fun y => k y + z)
    (p := fun _ u v => u = v) eq (fun _ _ => rfl) (fun _ _ _ h => h.symm)
  refine ⟨w, ?_⟩
  rintro x (hx | hx)
  · filter_upwards [hg x hx, (hw x hx).eventually_nhds] with y hy heq
    exact ⟨hy.1.congr_of_eventuallyEq (EventuallyEq.symm heq), by
      rw [← heq.self_of_nhds]; exact hy.2⟩
  · filter_upwards [hk x hx, (hw' x hx).eventually_nhds] with y hy heq
    refine ⟨(hy.1.add (contDiffAt_const (c := z))).congr_of_eventuallyEq (EventuallyEq.symm heq), fun h => ?_⟩
    rw [← heq.self_of_nhds, ← sub_sub, Complex.exp_sub, hy.2 h,
      show Complex.exp z = 1 from hz', div_one]

def HasLog (S : Set X) : Prop :=
  ∀ a, (∀ x ∈ S, Reg D x a) → ∃ g, ∀ x ∈ S, LogAt D x a g

lemma cell_log (hd : Dense D) {S : Set X} (hs : Cell S) : HasLog D S := by
  intro a ha
  apply cell_induction hs (fun s => ∃ g, ∀ x ∈ s, LogAt D x a g) ⟨0,by simp⟩
  · intro x hx
    obtain ⟨g,hg⟩ := ha x hx
    exact ⟨_, Eventually.eventually_nhds hg, fun _ h => ⟨g,fun _ hy => h hy⟩⟩
  exact fun s t h k hi => log_merge D hd h k hi.connected a

lemma reg_merge {S T : Set X} (hs : IsCompact S) (ht : IsCompact T)
    (h : HasLog D (S ∩ T)) : Merges (Reg D) S T := by
  refine merge_adjust (reg_rule D) (fun x z => x ∈ D → Complex.exp z = 1)
    (by simp) (by intro x z hz hx; rw [Complex.exp_neg, hz hx, inv_one]) ?_ hs ht ?_
  · intro x a ha
    refine ⟨0, ?_⟩
    filter_upwards [ha] with y hy
    exact ⟨contDiffAt_const, by simpa using hy⟩
  intro a ha
  obtain ⟨g,hg⟩ := h a ha
  let U := {x | ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y}
  have hu : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ h => Eventually.eventually_nhds h
  have hsub : S ∩ T ⊆ U := fun x hx => (hg x hx).mono fun _ hy => hy.1
  obtain ⟨b,h0,h1,-⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓡 6) (n := ⊤) hu.isClosed_compl (hs.inter ht).isClosed
    (disjoint_left.mpr fun _ hx hy => hx (hsub hy))
  let c : Gauge := fun y => b y • g y
  have hc : ∀ x, ContDiffAt ℝ ∞ c x := by
    intro x
    by_cases hx : x ∈ U
    · exact b.contMDiff.contDiff.contDiffAt.smul (Eventually.self_of_nhds hx)
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [h0.filter_mono (nhds_le_nhdsSet (mem_compl hx))] with y hy
      simp [c,hy]
  refine ⟨c, fun x => ⟨c, Eventually.of_forall fun y => ⟨hc y,by simp⟩⟩, ?_⟩
  intro x hx
  filter_upwards [h1.filter_mono (nhds_le_nhdsSet hx),hg x hx] with y hy hz
  simpa [c,hy] using hz.2

lemma reg_cell (hd : Dense D) {S : Set X} (hs : Cell S) : Lifts (Reg D) S :=
  lift_cell (reg_rule D) hs fun _ _ h k hi => reg_merge D h k (cell_log D hd hi)

lemma reg_loc_cell (hd : Dense D) {S : Set X} (hs : Cell S) : Lifts (Loc (Reg D)) S :=
  lift_cell (reg_rule D).loc hs fun _ _ h k hi =>
    loc_merge (reg_rule D) h k (reg_cell D hd hi)

open Metric
def put {n : ℕ} (a : ℝ) (v : Space n) : Space (n+1) :=
  WithLp.toLp 2 (Fin.cons a (⇑v))

lemma put_inj {n : ℕ} {a b : ℝ} {v w : Space n} (h : put a v = put b w) :
    a = b ∧ v = w := by
  constructor
  · exact congrArg (fun z : Space (n+1) => z 0) h
  · ext i
    simpa [put] using congrArg (fun z : Space (n+1) => z i.succ) h

lemma put_norm {n : ℕ} (a : ℝ) (v : Space n) :
    ‖put a v‖ ^ 2 = a^2 + ‖v‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  simp [put]

lemma continuous_put {n : ℕ} {f : Space n → ℝ} (hf : Continuous f) :
    Continuous fun v => put (f v) v := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n+1) => ℝ)).toHomeomorph.isInducing.continuous_iff.mpr
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => exact hf
  | succ i => simpa [put,Function.comp_def] using PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i

lemma split_sphere {n : ℕ} (u : Space (n+1) → X) (hu : Continuous u)
    (hi : Function.Injective u) {r : ℝ} (hr : 0 < r) :
    ∃ A B, Cell A ∧ Cell B ∧ u '' sphere 0 r = A ∪ B ∧
      A ∩ B = (fun v : Space n => u (put 0 v)) '' sphere 0 r := by
  let t := fun v : Space n => Real.sqrt (r^2 - ‖v‖^2)
  have ct : Continuous t := by unfold t; fun_prop
  let K := closedBall (0 : Space n) r
  let a := fun v => u (put (t v) v)
  let b := fun v => u (put (-t v) v)
  have ht : ∀ v ∈ K, t v ^ 2 + ‖v‖^2 = r^2 := by
    intro v hv
    have h := mem_closedBall_zero_iff.mp hv
    unfold t
    rw [Real.sq_sqrt (by nlinarith [norm_nonneg v])]
    ring
  have onSphere : ∀ (c : ℝ) (v : Space n), put c v ∈ sphere 0 r ↔ c^2 + ‖v‖^2 = r^2 := by
    intro c v
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) hr.le, put_norm]
  refine ⟨a '' K, b '' K, ⟨Space n, inferInstance, inferInstance, K, a,
    isCompact_closedBall _ _, convex_closedBall _ _, hu.comp (continuous_put ct),
    fun _ _ _ _ h => (put_inj (hi h)).2, rfl⟩,
    ⟨Space n, inferInstance, inferInstance, K, b,
    isCompact_closedBall _ _, convex_closedBall _ _, hu.comp (continuous_put ct.neg),
    fun _ _ _ _ h => (put_inj (hi h)).2, rfl⟩, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨w,hw,rfl⟩
      let v : Space n := WithLp.toLp 2 (fun i => w i.succ)
      have he : w = put (w 0) v := by
        ext i
        cases i using Fin.cases <;> simp [put,v]
      rw [he, onSphere] at hw
      have hv : v ∈ K := mem_closedBall_zero_iff.mpr (by nlinarith [sq_nonneg (w 0)])
      have hd : t v = w 0 ∨ -t v = w 0 := by
        have heq : (t v)^2 = (w 0)^2 := by linarith [ht v hv]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h
        · exact Or.inl h
        exact Or.inr (neg_eq_iff_eq_neg.mpr h)
      rw [he]
      rcases hd with h | h
      · exact Or.inl ⟨v,hv,by unfold a; rw [h]⟩
      exact Or.inr ⟨v,hv,by unfold b; rw [h]⟩
    · rintro (⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩)
      · exact ⟨_, (onSphere (t v) v).mpr (ht v hv), rfl⟩
      · exact ⟨_, (onSphere (-t v) v).mpr (by rw [neg_sq]; exact ht v hv), rfl⟩
  · ext y
    constructor
    · rintro ⟨⟨v,hv,rfl⟩,w,hw,he⟩
      obtain ⟨h,rfl⟩ := put_inj (hi he)
      have hz : t w = 0 := by linarith
      refine ⟨w, mem_sphere_zero_iff_norm.mpr ?_, by unfold a; rw [hz]⟩
      rw [← sq_eq_sq₀ (norm_nonneg _) hr.le]
      simpa [hz] using ht w hw
    · rintro ⟨v,hv,rfl⟩
      have hv' : v ∈ K := sphere_subset_closedBall hv
      have hz : t v = 0 := by simp [t,mem_sphere_zero_iff_norm.mp hv]
      exact ⟨⟨v,hv',by unfold a; rw [hz]⟩,⟨v,hv',by unfold b; rw [hz,neg_zero]⟩⟩

theorem sphere_lifts (hd : Dense D) {r : ℝ} (hr : 0 < r) :
    Lifts (Reg D) (sphere 0 r) := by
  obtain ⟨A,B,hA,hB,hu,hi⟩ := split_sphere (n := 5) id continuous_id Function.injective_id hr
  rw [image_id] at hu
  obtain ⟨C,F,hC,hF,hu',hi'⟩ := split_sphere (n := 4) (put 0)
    (continuous_put continuous_const) (fun _ _ h => (put_inj h).2) hr
  have con : IsPreconnected (C ∩ F) := by
    rw [hi']
    have h : 1 < Module.rank ℝ (Space 4) := by
      rw [← Module.finrank_eq_rank]
      simp [Space]
    exact (isPreconnected_sphere h 0 r).image _
      ((continuous_put continuous_const).comp (continuous_put continuous_const)).continuousOn
  have hl : HasLog D (A ∩ B) := by
    rw [hi]
    change HasLog D (put 0 '' sphere (0 : Space 5) r)
    rw [hu']
    intro a ha
    exact log_merge D hd hC.compact hF.compact con a
      (cell_log D hd hC a fun x hx => ha x (Or.inl hx))
      (cell_log D hd hF a fun x hx => ha x (Or.inr hx))
  rw [hu]
  intro a ha
  exact solve_merge (reg_rule D) (reg_merge D hA.compact hB.compact hl)
    (reg_cell D hd hA a fun x hx => ha x (Or.inl hx))
    (reg_cell D hd hB a fun x hx => ha x (Or.inr hx))

/-- Relative descent on a six-ball, keeping a trivialization at its boundary. -/
theorem ball_descent (hd : Dense D) {r : ℝ} (hr : 0 < r)
    (F : X → X → Gauge)
    (hl : ∀ x ∈ closedBall (0 : X) r, Loc (Loc (Reg D)) x F)
    (hb : ∀ x ∈ sphere (0 : X) r, Loc (Reg D) x (F x)) :
    ∃ g : X → Gauge, (∀ x ∈ closedBall (0 : X) r, Loc (Reg D) x (F x - g)) ∧
      ∀ x ∈ sphere (0 : X) r, ∀ᶠ y in 𝓝 x, Reg D y (g y) := by
  have he : Cell (closedBall (0 : X) r) :=
    ⟨X, inferInstance, inferInstance, closedBall 0 r, id,
      isCompact_closedBall _ _,convex_closedBall _ _,continuous_id,injOn_id _,by simp⟩
  obtain ⟨g,hg⟩ := reg_loc_cell D hd he F hl
  have ht : ∀ x ∈ sphere (0 : X) r, Loc (Reg D) x g := by
    intro x hx
    simpa using (reg_rule D).loc.sub x _ _ (hb x hx) (hg x (sphere_subset_closedBall hx))
  obtain ⟨k,hk⟩ := sphere_lifts D hd hr g ht
  let c : X → Gauge := fun _ => k
  refine ⟨g-c, fun x hx => ?_, fun x hx => ?_⟩
  · rw [show F x - (g-c) = F x - g + c by abel]
    exact (reg_rule D).loc.add x _ _ (hg x hx)
      ⟨k, Eventually.of_forall fun y => by simpa [c] using (reg_rule D).zero y⟩
  · obtain ⟨b,hb'⟩ := ht x hx
    have hd' : Reg D x (b-k) := by
      convert (reg_rule D).sub x _ _ (hk x hx) hb'.self_of_nhds using 1
      abel
    filter_upwards [hb',(reg_rule D).near x _ hd'] with y hy hz
    change Reg D y (g y - k)
    simpa using (reg_rule D).add y _ _ hy hz

end OMA.Descent
end
open OMA.S_mo_480802 Filter Set Topology Metric
open scoped ContDiff Manifold
noncomputable section
namespace OMA.Descent

/-- At a point z, changes of local model i to j are a torsor for regular
factors. Logarithms are arbitrary functions. Only the residual changes of
trivialization must be smooth. -/
structure Changes (D : Set X) where
  U : X → Set X
  nh : ∀ i, U i ∈ 𝓝 i
  op : ∀ i, IsOpen (U i)
  T : X → X → X → Gauge → Prop
  ex : ∀ z i j, z ∈ U i → z ∈ U j → ∃ a, T z i j a
  near : ∀ z i j a, T z i j a → ∀ᶠ w in 𝓝 z, T w i j a
  sub : ∀ z i j k a b, T z i k a → T z j k b → T z i j (a-b)
  diff : ∀ z i j a b, T z i j a → T z i j b → Reg D z (a-b)
  change : ∀ z i j a b, T z i j a → Reg D z (a-b) → T z i j b

namespace Changes
variable {D : Set X} (C : Changes D)

def raw (i z : X) : Gauge := by
  classical
  exact if h : z ∈ C.U i then (C.ex z i z h (mem_of_mem_nhds (C.nh z))).choose else 0

lemma raw_mem {i z : X} (h : z ∈ C.U i) : C.T z i z (C.raw i z) := by
  unfold raw
  rw [dif_pos h]
  exact (C.ex z i z h (mem_of_mem_nhds (C.nh z))).choose_spec

lemma coherent (i : X) : Loc (Loc (Reg D)) i C.raw := by
  refine ⟨C.raw i, ?_⟩
  filter_upwards [C.nh i] with j hj
  refine ⟨-C.raw i j, ?_⟩
  filter_upwards [(C.op i).mem_nhds hj, C.nh j,
    C.near _ _ _ _ (C.raw_mem hj)] with z hz hz' h
  have d := C.diff _ _ _ _ _ h (C.sub _ _ _ _ _ _ (C.raw_mem hz) (C.raw_mem hz'))
  change Reg D z (C.raw j z - C.raw i z - -C.raw i j)
  convert d using 1
  abel

structure System (r : ℝ) where
  V : X → Set X
  op : ∀ i, IsOpen (V i)
  self : ∀ i ∈ closedBall (0:X) r, i ∈ V i
  sub : ∀ i, V i ⊆ C.U i
  a : X → Gauge
  trans : ∀ z i j, z ∈ V i → z ∈ V j → C.T z i j (a i - a j)
  outer : ∀ z ∈ sphere (0:X) r, ∀ i, z ∈ V i → Reg D z (a i)

theorem exists_system (hd : Dense D) {r : ℝ} (hr : 0 < r)
    (hbd : ∀ x ∈ sphere (0:X) r, ∀ᶠ z in 𝓝 x, C.T z x z 0)
    (hext : ∀ x ∈ sphere (0:X) r, ∀ i, x ∈ C.U i → C.T x i x 0) :
    Nonempty (C.System r) := by
  classical
  have hb : ∀ x ∈ sphere (0:X) r, Loc (Reg D) x (C.raw x) := by
    intro x hx
    refine ⟨0,?_⟩
    filter_upwards [hbd x hx, C.nh x] with z hz h
    exact C.diff _ _ _ _ _ (C.raw_mem h) hz
  obtain ⟨g,hg,hg'⟩ := ball_descent D hd hr C.raw (fun x _ => C.coherent x) hb
  let K := closedBall (0:X) r
  let a := fun i => if h : i ∈ K then (hg i h).choose else 0
  let V := fun i => interior {z | z ∈ C.U i ∧ Reg D z (C.raw i z - g z - a i)}
  have hm : ∀ i z, z ∈ V i → z ∈ C.U i ∧ Reg D z (C.raw i z - g z - a i) :=
    fun i z h => by
      have t := interior_subset (s := {w | w ∈ C.U i ∧ Reg D w (C.raw i w - g w - a i)}) h
      exact t
  refine ⟨⟨V, fun _ => isOpen_interior, ?_, fun i z h => (hm i z h).1, a, ?_, ?_⟩⟩
  · intro i hi
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [C.nh i,(hg i hi).choose_spec] with z hz h
    refine ⟨hz,?_⟩
    unfold a
    rw [dif_pos (show i ∈ K from hi)]
    exact h
  · intro z i j hi hj
    obtain ⟨ui,ri⟩ := hm i z hi
    obtain ⟨uj,rj⟩ := hm j z hj
    apply C.change _ _ _ _ _ (C.sub _ _ _ _ _ _ (C.raw_mem ui) (C.raw_mem uj))
    convert (reg_rule D).sub z _ _ ri rj using 1
    abel
  · intro z hz i hi
    obtain ⟨ui,ri⟩ := hm i z hi
    have h := C.diff _ _ _ _ _ (C.raw_mem ui) (hext z hz i ui)
    convert (reg_rule D).sub z _ _ ((reg_rule D).sub z _ _ h (hg' z hz).self_of_nhds) ri using 1
    abel

end Changes
end OMA.Descent
end
open Filter Set Topology Module OMA.S_mo_480802
open scoped ContDiff ENNReal
noncomputable section
namespace OMA.RegularSection

variable {E F P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- A subset locally cut out by regular equations has the expected dimension bound. -/
theorem level_dim (S : Set E)
    (h : ∀ x ∈ S, ∃ (f : E → F) (L : E →L[ℝ] F), HasStrictFDerivAt f L x ∧
      Function.Surjective L ∧ ∀ᶠ y in 𝓝[S] x, f y = f x) :
    dimH S ≤ ↑(finrank ℝ E - finrank ℝ F) := by
  let := FiniteDimensional.complete ℝ E
  by_contra! hlt
  obtain ⟨x,hx,hbig⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH hlt
  obtain ⟨f,L,hf,hs,he⟩ := h x hx
  have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr hs
  let e := hf.implicitToOpenPartialHomeomorph f L hr
  let g := hf.implicitFunction f L hr (f x)
  obtain ⟨K,U,hU,hg⟩ := (hf.to_implicitFunction hr).exists_lipschitzOnWith
  have hw : ContinuousAt e x := e.continuousAt (hf.mem_implicitToOpenPartialHomeomorph_source hr)
  have ht : ∀ᶠ y in 𝓝 x, (e y).2 ∈ U := by
    apply hw.snd.preimage_mem_nhds
    rw [show e x = (f x,0) from hf.implicitToOpenPartialHomeomorph_self hr]
    exact hU
  have hm : g '' U ∈ 𝓝[S] x := by
    filter_upwards [he,mem_nhdsWithin_of_mem_nhds ht,
      mem_nhdsWithin_of_mem_nhds (hf.eq_implicitFunction hr)] with y hy hv hw'
    rw [hy] at hw'
    exact ⟨_,hv,hw'⟩
  have hk : finrank ℝ L.ker = finrank ℝ E - finrank ℝ F := by
    have hr' : LinearMap.range L.toLinearMap = ⊤ := hr
    have hdim := L.toLinearMap.finrank_range_add_finrank_ker
    rw [hr', finrank_top] at hdim
    exact Nat.eq_sub_of_add_eq' hdim
  apply (hbig _ hm).not_ge
  exact hg.dimH_image_le.trans ((dimH_mono (subset_univ U)).trans_eq
    ((Real.dimH_univ_eq_finrank L.ker).trans (congrArg Nat.cast hk)))

theorem exceptions (S : Set (E × P)) (hn : finrank ℝ E < finrank ℝ F)
    (h : ∀ x ∈ S, ∃ (f : E × P → F) (L : (E × P) →L[ℝ] F), HasStrictFDerivAt f L x ∧
      Function.Surjective L ∧ ∀ᶠ y in 𝓝[S] x, f y = f x) :
    dimH (Prod.snd '' S) ≤ ↑(finrank ℝ P - 1) := by
  apply (LipschitzWith.prod_snd.dimH_image_le S).trans
  apply (level_dim S h).trans
  rw [finrank_prod]
  exact Nat.cast_le.mpr (by omega)

abbrev Jet (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := ℂ × (E →L[ℝ] ℂ)
abbrev Constraint (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := ℂ × (E →L[ℝ] ℝ)

def obstruction (c : ℂ →L[ℝ] ℝ) (j : Jet E) : Constraint E := (j.1, c.comp j.2)

theorem obstruction_surj {c : ℂ →L[ℝ] ℝ} (hc : ∃ z, c z = 1) :
    Function.Surjective (obstruction (E := E) c) := by
  obtain ⟨z,hz⟩ := hc
  rintro ⟨w,L⟩
  refine ⟨(w,L.smulRight z),Prod.ext rfl ?_⟩
  change c.comp (L.smulRight z) = L
  ext u
  change c (L u • z) = L u
  rw [map_smul,hz,smul_eq_mul,mul_one]

def pencil (b : Bool) (t : ℝ) : ℂ →L[ℝ] ℝ :=
  if b then Complex.reCLM - t • Complex.imCLM else Complex.imCLM - t • Complex.reCLM

lemma pencil_surj (b : Bool) (t : ℝ) : ∃ z, pencil b t z = 1 := by
  cases b
  · exact ⟨Complex.I,by simp [pencil]⟩
  · exact ⟨1,by simp [pencil]⟩

omit [FiniteDimensional ℝ E] in
lemma pencil_test (L : E →L[ℝ] ℂ) (h : ¬ Function.Surjective L) :
    ∃ b t, (pencil b t).comp L = 0 := by
  by_cases hi : ∃ x, (L x).im ≠ 0
  · obtain ⟨x,hx⟩ := hi
    refine ⟨true,(L x).re / (L x).im, ?_⟩
    ext y
    change (L y).re - (L x).re / (L x).im * (L y).im = 0
    by_contra hn
    apply h
    let v := y - ((L y).im / (L x).im) • x
    have hv : (L v).im = 0 := by simp [v, hx]
    have hr : (L v).re ≠ 0 := by
      simp only [v,map_sub,map_smul,Complex.sub_re,Complex.smul_re, smul_eq_mul]
      convert hn using 1
      ring
    intro z
    refine ⟨(z.im / (L x).im) • x +
      ((z.re - z.im / (L x).im * (L x).re) / (L v).re) • v, ?_⟩
    apply Complex.ext <;> simp [hv,hx,hr]
  · push Not at hi
    refine ⟨false,0,?_⟩
    ext y
    simp [pencil,hi]


/-- We allow an arbitrary affine term independent of the parameters. -/
lemma affine_surj {f : E × P → F} {x : E × P} (hf : ContDiffAt ℝ 1 f x)
    (h : ∃ L : P →L[ℝ] F, Function.Surjective L ∧ ∀ p,
      f (x.1,p) = f (x.1,0) + L p) : Function.Surjective (fderiv ℝ f x) := by
  obtain ⟨L,hL,he⟩ := h
  let i : P → E × P := fun p => (x.1,p)
  have hi := (hasFDerivAt_const (𝕜 := ℝ) x.1 x.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) x.2)
  have hcomp := (hf.hasStrictFDerivAt one_ne_zero).hasFDerivAt.comp x.2 hi
  have h' : HasFDerivAt (f ∘ i) L x.2 := by
    rw [show f ∘ i = fun p => f (x.1,0) + L p from funext he]
    exact L.hasFDerivAt.const_add _
  have heq := hcomp.unique h'
  intro y
  obtain ⟨p,rfl⟩ := hL y
  exact ⟨_, DFunLike.congr_fun heq p⟩

theorem avoid_affine (U : Set E) (hn : finrank ℝ E < finrank ℝ F) (f : E × P → F)
    (hf : ∀ x : E × P, x.1 ∈ U → ContDiffAt ℝ 1 f x)
    (h : ∀ x ∈ U, ∃ L : P →L[ℝ] F, Function.Surjective L ∧
      ∀ p, f (x,p) = f (x,0) + L p) :
    dimH {p | ∃ x ∈ U, f (x,p) = 0} ≤ ↑(finrank ℝ P - 1) := by
  let S := {z : E × P | z.1 ∈ U ∧ f z = 0}
  refine (dimH_mono (show {p | ∃ x ∈ U, f (x,p) = 0} ⊆ Prod.snd '' S from ?_)).trans
    (exceptions S hn ?_)
  · rintro p ⟨x,hx,hp⟩
    exact ⟨(x,p),⟨hx,hp⟩,rfl⟩
  · intro x hx
    exact ⟨f,_,(hf x hx.1).hasStrictFDerivAt one_ne_zero,
      affine_surj (hf x hx.1) (h x.1 hx.1), (eventually_mem_nhdsWithin (a := x) (s := S)).mono fun y hy =>
        hy.2.trans hx.2.symm⟩

def obstructionL (c : ℂ →L[ℝ] ℝ) : Jet E →L[ℝ] Constraint E :=
  LinearMap.toContinuousLinearMap
    { toFun := obstruction c
      map_add' := by
        intro a b
        refine Prod.ext rfl ?_
        ext u
        exact c.map_add _ _
      map_smul' := by
        intro t a
        refine Prod.ext rfl ?_
        ext u
        exact c.map_smul _ _ }

def sing (U : Set E) (J : E × P → Jet E) :=
  {p | ∃ x ∈ U, (J (x,p)).1 = 0 ∧ ¬ Function.Surjective (J (x,p)).2}

theorem jet_exception (U : Set E) (J : E × P → Jet E)
    (hj : ∀ z : E × P, z.1 ∈ U → ContDiffAt ℝ 1 J z)
    (hv : ∀ x ∈ U, ∃ L : P →L[ℝ] Jet E, Function.Surjective L ∧
      ∀ p, J (x,p) = J (x,0) + L p) :
    dimH (sing U J) ≤ ↑(finrank ℝ P - 1) := by
  let f := fun (b : Bool) (z : (E × ℝ) × P) =>
    obstruction (pencil b z.1.2) (J (z.1.1,z.2))
  let B := fun b => {p | ∃ x ∈ U ×ˢ (univ : Set ℝ), f b (x,p) = 0}
  have hu : sing U J ⊆ ⋃ b, B b := by
    rintro p ⟨x,hx,he,hs⟩
    obtain ⟨b,t,ht⟩ := pencil_test _ hs
    exact mem_iUnion.mpr ⟨b,(x,t),⟨hx,trivial⟩,Prod.ext he ht⟩
  apply (dimH_mono hu).trans
  rw [dimH_iUnion]
  apply iSup_le
  intro b
  apply avoid_affine
  · have hr : finrank ℝ (E →L[ℝ] ℝ) = finrank ℝ E :=
      (LinearMap.toContinuousLinearMap.symm.finrank_eq).trans (Module.finrank_linearMap_self ℝ ℝ E)
    unfold Constraint
    rw [finrank_prod, finrank_prod, hr, Complex.finrank_real_complex,finrank_self]
    omega
  · intro z hz
    have hc : ContDiffAt ℝ 1 (fun w : (E × ℝ) × P => J (w.1.1,w.2)) z :=
      (hj _ hz.1).comp z (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have he : ContDiffAt ℝ 1 (fun w : (E × ℝ) × P => pencil b w.1.2) z := by
      cases b <;> simp only [pencil,Bool.false_eq_true,↓reduceIte] <;> fun_prop
    exact hc.fst.prodMk (he.clm_comp hc.snd)
  · rintro ⟨x,t⟩ ⟨hx,_⟩
    obtain ⟨L,hL,he⟩ := hv x hx
    let C := obstructionL (E := E) (pencil b t)
    refine ⟨C.comp L, (obstruction_surj (pencil_surj b t)).comp hL, fun p => ?_⟩
    change C (J (x,p)) = C (J (x,0)) + C (L p)
    rw [he,map_add]

end OMA.RegularSection
end
open OMA.S_mo_480802 Set Filter Topology
open scoped Quaternion ContDiff
noncomputable section
namespace OMA.Hopf

def i : ℍ := Complex.I
def j : ℍ := ⟨0,0,1,0⟩
def pr : ℍ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => ⟨q.re,q.imI⟩
      map_add' := by intros; rfl
      map_smul' := by intro r q; apply Complex.ext <;> simp }

@[simp] lemma pr_re (q : ℍ) : (pr q).re = q.re := rfl
@[simp] lemma pr_im (q : ℍ) : (pr q).im = q.imI := rfl
@[simp] lemma pr_complex (z : ℂ) : pr (z : ℍ) = z := rfl
lemma pr_mul (z : ℂ) (q : ℍ) : pr ((z : ℍ) * q) = z * pr q := by
  apply Complex.ext <;> simp

lemma ii : i * i = -1 := by
  unfold i
  rw [← Quaternion.coeComplex_mul, Complex.I_mul_I]
  ext <;> simp

lemma nj : i * j ≠ j * i := by
  intro h
  have he := congrArg (fun x : ℍ => x.imK) h
  rw [Quaternion.imK_mul,Quaternion.imK_mul] at he
  norm_num [i,j] at he

lemma i_anticomm (q : ℍ) : i * q = -(q * i) ↔ pr q = 0 := by
  constructor
  · intro h
    have h1 := congrArg (fun x : ℍ => x.re) h
    have h2 := congrArg (fun x : ℍ => x.imI) h
    simp [i] at h1 h2
    apply Complex.ext <;> simp only [pr_re,pr_im,Complex.zero_re,Complex.zero_im] <;> linarith
  · intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    ext <;> simp [i,h1,h2]

lemma i_comm (q : ℍ) (h : i*q = q*i) : (pr q : ℍ) = q := by
  have h1 := congrArg (fun x : ℍ => x.imJ) h
  have h2 := congrArg (fun x : ℍ => x.imK) h
  simp [i] at h1 h2
  ext <;> simp <;> linarith

def Lift (v q : ℍ) : Prop := q ≠ 0 ∧ v * q = ‖v‖ • (q * i)

def column (v t : ℍ) := ‖v‖ • t - v * t * i

theorem lift_column {v t : ℍ} (hv : v.re = 0) (h : column v t ≠ 0) :
    Lift v (column v t) := by
  have he : star v = -v := by ext <;> simp [hv]
  have hs : v*v = -((‖v‖ * ‖v‖ : ℝ) : ℍ) := by
    rw [← Quaternion.normSq_eq_norm_mul_self, ← Quaternion.star_mul_self, he,neg_mul,neg_neg]
  refine ⟨h,?_⟩
  unfold column
  rw [mul_sub, mul_smul_comm, ← mul_assoc v (v*t), ← mul_assoc v v, hs, neg_mul, neg_mul,
    sub_neg_eq_add, Quaternion.coe_mul_eq_smul, sub_mul, smul_mul_assoc, mul_assoc (v*t),
    smul_mul_assoc, ii, mul_neg_one, sub_neg_eq_add, smul_add, smul_smul, add_comm]

theorem exists_column {v : ℍ} (hv : v ≠ 0) : ∃ t, column v t ≠ 0 := by
  by_contra! he
  have h := sub_eq_zero.mp (he 1)
  have hj := sub_eq_zero.mp (he j)
  rw [mul_one] at h
  have h' := congrArg (fun a => a*j) h
  simp only [smul_mul_assoc,one_mul,mul_assoc] at h'
  rw [hj,mul_assoc] at h'
  exact nj (mul_left_cancel₀ hv h'.symm)

theorem relative {v q r : ℍ} (hv : v ≠ 0) (hq : Lift v q) (hr : Lift v r) :
    (pr (q⁻¹*r) : ℍ) = q⁻¹*r := by
  apply i_comm
  apply mul_left_cancel₀ hq.1
  apply smul_right_injective ℍ (norm_ne_zero_iff.mpr hv)
  dsimp only
  rw [← mul_assoc q i, ← smul_mul_assoc, ← hq.2, mul_assoc, mul_inv_cancel_left₀ hq.1,
    ← mul_assoc q (q⁻¹*r), mul_inv_cancel_left₀ hq.1,hr.2]

def eval (q b : ℍ) : ℂ := pr (q⁻¹*b)

lemma eval_change {q r : ℍ} (c : ℂ) (h : (c : ℍ) = q⁻¹*r) (hr : r ≠ 0) (b : ℍ) :
    eval q b = c * eval r b := by
  unfold eval
  rw [← pr_mul,h,mul_assoc, mul_inv_cancel_left₀ hr]

lemma eval_zero {v q b : ℍ} (hv : v ≠ 0) (hq : Lift v q) (hb : b ≠ 0) :
    eval q b = 0 ↔ b⁻¹*v*b = -(‖v‖ • i) := by
  have h : v * b = ‖v‖ • (q * (i * (q⁻¹*b))) := by
    rw [← mul_assoc q i,← smul_mul_assoc,← hq.2, mul_assoc,mul_inv_cancel_left₀ hq.1]
  unfold eval
  rw [← i_anticomm, ← mul_right_inj' hq.1, mul_neg, ← mul_assoc q (q⁻¹*b),
    mul_inv_cancel_left₀ hq.1]
  conv_rhs =>
    rw [← mul_right_inj' hb, ← mul_assoc b (b⁻¹*v), mul_inv_cancel_left₀ hb,
      mul_neg,mul_smul_comm,h,← smul_neg]
  exact (smul_right_injective ℍ (norm_ne_zero_iff.mpr hv)).eq_iff.symm

theorem eval_halfline {v q b : ℍ} (hv : v ≠ 0) (hq : Lift v q) (hb : b ≠ 0) :
    eval q b = 0 ↔ ∃ t : ℝ, 0 ≤ t ∧ b⁻¹*v*b = -(t • i) := by
  rw [eval_zero hv hq hb]
  refine ⟨fun h => ⟨_,norm_nonneg _,h⟩, ?_⟩
  rintro ⟨t,ht,he⟩
  have hi : ‖i‖ = 1 := by
    have hn := congrArg norm ii
    rw [norm_mul,norm_neg,norm_one] at hn
    nlinarith [norm_nonneg i]
  have hn := congrArg norm he
  rw [norm_mul,norm_mul,norm_inv,norm_neg,norm_smul,hi,mul_one,Real.norm_eq_abs,abs_of_nonneg ht,
    mul_right_comm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb),one_mul] at hn
  rw [hn,he]

end OMA.Hopf
end
open OMA.S_mo_480802 OMA.Descent Set Filter Topology
open scoped Quaternion ContDiff
noncomputable section
namespace OMA.Hopf

abbrev QField := X → ℍ
def scalar (z : ℂ) : ℍ := (Complex.exp z : ℍ)
@[simp] lemma scalar_zero : scalar 0 = 1 := by simp [scalar]
@[simp] lemma scalar_ne (z : ℂ) : scalar z ≠ 0 := by
  intro h
  have t := congrArg pr h
  simp [scalar] at t

lemma scalar_sub (z w : ℂ) : scalar (z-w) = scalar z * (scalar w)⁻¹ := by
  change Quaternion.ofComplex (Complex.exp _) = Quaternion.ofComplex _ * (Quaternion.ofComplex _)⁻¹
  rw [Complex.exp_sub, div_eq_mul_inv, map_mul, map_inv₀]

lemma smooth_inv {q : QField} {x : X} (hq : ContDiffAt ℝ ∞ q x) (h : q x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => (q y)⁻¹) x := by
  have hc : ContDiffAt ℝ ∞ Inv.inv (q x) := by
    simpa only [Ring.inverse_eq_inv'] using! contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 _ h)
  exact hc.comp x hq

lemma regular_of_smooth {D : Set X} {x : X} {a g : Gauge}
    (hs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) (hne : g x ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, y ∈ D → g y = Complex.exp (a y)) : Reg D x a := by
  let v := fun y => g y / g x
  have h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ v y := hs.mono fun y hy => hy.div_const _
  have hp : ∀ᶠ y in 𝓝 x, v y ∈ Complex.slitPlane :=
    h.self_of_nhds.continuousAt.preimage_mem_nhds
      (Complex.isOpen_slitPlane.mem_nhds (by simp [v,hne]))
  refine ⟨fun y => Complex.log (v y) + Complex.log (g x), ?_⟩
  filter_upwards [h,hp,he] with y hy hz hy'
  have hc : ContDiffAt ℝ ∞ Complex.log (v y) :=
    (Complex.contDiffAt_log hz).restrict_scalars ℝ
  refine ⟨(hc.comp y hy).add contDiffAt_const, fun hd => ?_⟩
  apply Complex.exp_eq_exp_iff_exp_sub_eq_one.mp
  rw [Complex.exp_add,Complex.exp_log (Complex.slitPlane_ne_zero hz),Complex.exp_log hne,← hy' hd]
  exact (div_mul_cancel₀ _ hne).symm

lemma central {r : ℍ} (hi : i*r = r*i) (hj : j*r = r*j) : r = (r.re : ℍ) := by
  have hc := i_comm r hi
  have h1 := congrArg (fun x : ℍ => x.imK) hj
  have h2 := congrArg (fun x : ℍ => x.imJ) hc
  have h3 := congrArg (fun x : ℍ => x.imK) hc
  rw [Quaternion.imK_mul,Quaternion.imK_mul] at h1
  simp [j] at h1 h2 h3
  ext <;> simp <;> linarith

/-- A chosen spinor q over the exterior is locally smooth up to a complex
factor. R records the imaginary coordinates in each normal frame. -/
structure Models (D : Set X) where
  exterior : IsOpen D
  U : X → Set X
  nh : ∀ a, U a ∈ 𝓝 a
  op : ∀ a, IsOpen (U a)
  q : X → QField
  nz : ∀ a y, y ∈ U a → y ∈ D → q a y ≠ 0
  R : X → X → X → ℍ
  full : ∀ a x, x ∈ U a → x ∉ D → ∀ᶠ y in 𝓝 x, i ∈ range (R a y) ∧ j ∈ range (R a y)
  chart : ∀ a x, x ∈ U a → x ∈ D → ∃ (s : QField) (c : Gauge),
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ s y ∧ s y ≠ 0 ∧ s y = q a y * scalar (c y)
  rot : ∀ a b x, x ∈ U a → x ∈ U b → x ∉ D → ∃ r : QField,
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ r y ∧ r y ≠ 0 ∧
      (∀ v, R a y v * r y = r y * R b y v) ∧
      (y ∈ D → ∃ c : ℂ, r y * q b y = q a y * scalar c)

namespace Models
variable {D : Set X} (M : Models D)

def Factor (x a b : X) (c : Gauge) : Prop :=
  x ∈ M.U a ∧ x ∈ M.U b ∧ ∃ r : QField, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ r y ∧ r y ≠ 0 ∧
    (x ∉ D → ∀ v, M.R a y v * r y = r y * M.R b y v) ∧
    (y ∈ D → r y * M.q b y = M.q a y * scalar (c y))

lemma factor_near {x a b : X} {c : Gauge} (h : M.Factor x a b c) :
    ∀ᶠ y in 𝓝 x, M.Factor y a b c := by
  obtain ⟨ha,hb,r,hr⟩ := h
  have hd : ∀ᶠ y in 𝓝 x, y ∉ D → x ∉ D := by
    by_cases hx : x ∈ D
    · filter_upwards [M.exterior.mem_nhds hx] with y hy h
      exact False.elim (h hy)
    exact Eventually.of_forall fun _ _ => hx
  filter_upwards [(M.op a).mem_nhds ha,(M.op b).mem_nhds hb,hr.eventually_nhds,hd]
    with y hy hz hr' hd'
  exact ⟨hy,hz,r,hr'.mono fun w hw =>
    ⟨hw.1,hw.2.1,fun h => hw.2.2.1 (hd' h),hw.2.2.2⟩⟩

lemma quotient_eq {q w p r s : ℍ} {c d : ℂ} (hs : s ≠ 0)
    (hr : r * p = q * scalar c) (ht : s * p = w * scalar d) :
    r * s⁻¹ * w = q * scalar (c-d) := by
  apply mul_right_cancel₀ (scalar_ne d)
  rw [mul_assoc, ← ht, ← mul_assoc, mul_assoc r, inv_mul_cancel₀ hs, mul_one, hr,
    scalar_sub, mul_assoc, inv_mul_cancel_right₀ (scalar_ne d)]

lemma intertwiners {v w t r s : ℍ} (hs : s ≠ 0) (h : v*r = r*t) (k : w*s = s*t) :
    v*(r*s⁻¹) = r*s⁻¹*w := by
  apply mul_right_cancel₀ hs
  rw [mul_assoc v, inv_mul_cancel_right₀ hs, h, mul_assoc _ w, k, ← mul_assoc, inv_mul_cancel_right₀ hs]

lemma factor_sub {x a b e : X} {c d : Gauge} (h : M.Factor x a e c) (k : M.Factor x b e d) :
    M.Factor x a b (c-d) := by
  obtain ⟨ha,_,r,hr⟩ := h
  obtain ⟨hb,_,s,hs⟩ := k
  refine ⟨ha,hb,fun y => r y * (s y)⁻¹, ?_⟩
  filter_upwards [hr,hs] with y hy hz
  exact ⟨hy.1.mul (smooth_inv hz.1 hz.2.1), mul_ne_zero hy.2.1 (inv_ne_zero hz.2.1),
    fun hd v => intertwiners hz.2.1 (hy.2.2.1 hd v) (hz.2.2.1 hd v),
    fun hd => quotient_eq hz.2.1 (hy.2.2.2 hd) (hz.2.2.2 hd)⟩

lemma factor_exists {x a b : X} (ha : x ∈ M.U a) (hb : x ∈ M.U b) :
    ∃ c, M.Factor x a b c := by
  by_cases hx : x ∈ D
  · obtain ⟨r,c,hr⟩ := M.chart a x ha hx
    obtain ⟨s,d,hs⟩ := M.chart b x hb hx
    refine ⟨c-d,ha,hb,fun y => r y * (s y)⁻¹, ?_⟩
    filter_upwards [hr,hs] with y hy hz
    refine ⟨hy.1.mul (smooth_inv hz.1 hz.2.1), mul_ne_zero hy.2.1 (inv_ne_zero hz.2.1),
      fun h => False.elim (h hx), fun hd => ?_⟩
    change r y * (s y)⁻¹ * M.q b y = M.q a y * scalar (c y-d y)
    apply mul_right_cancel₀ (scalar_ne (d y))
    rw [mul_assoc, ← hz.2.2, inv_mul_cancel_right₀ hz.2.1, hy.2.2, scalar_sub, mul_assoc,
      inv_mul_cancel_right₀ (scalar_ne (d y))]
  · obtain ⟨r,hr⟩ := M.rot a b x ha hb hx
    classical
    let c := fun y => if h : ∃ z, r y * M.q b y = M.q a y * scalar z then h.choose else 0
    refine ⟨c,ha,hb,r,?_⟩
    filter_upwards [hr] with y hy
    refine ⟨hy.1,hy.2.1,fun _ => hy.2.2.1,fun hd => ?_⟩
    have he := hy.2.2.2 hd
    unfold c
    rw [dif_pos he]
    exact he.choose_spec

lemma factor_identity {x a : X} {c : Gauge} (h : M.Factor x a a c) : Reg D x c := by
  obtain ⟨ha,_,r,hr⟩ := h
  by_cases hx : x ∈ D
  · obtain ⟨s,d,hs⟩ := M.chart a x ha hx
    let g : Gauge := fun y => pr ((s y)⁻¹ * (r y * s y))
    have he : ∀ᶠ y in 𝓝 x, g y = Complex.exp (c y) := by
      filter_upwards [hs,hr,M.exterior.mem_nhds hx] with y hy hz hd
      have eq : r y * s y = s y * scalar (c y) := by
        rw [hy.2.2,← mul_assoc,hz.2.2.2 hd,mul_assoc,mul_assoc]
        congr 1
        unfold scalar
        rw [← Quaternion.coeComplex_mul,← Quaternion.coeComplex_mul,mul_comm]
      unfold g
      rw [eq,inv_mul_cancel_left₀ hy.2.1]
      exact pr_complex _
    refine regular_of_smooth (g := g) ?_ (he.self_of_nhds.symm ▸ Complex.exp_ne_zero _)
      (he.mono fun _ h _ => h)
    filter_upwards [hs,hr] with y hy hz
    exact pr.contDiff.contDiffAt.comp y
      ((smooth_inv hy.1 hy.2.1).mul (hz.1.mul hy.1))
  · have hc : ∀ᶠ y in 𝓝 x, r y = ((r y).re : ℍ) := by
      filter_upwards [hr, M.full a x ha hx] with y hy hf
      obtain ⟨⟨v,hv⟩,w,hw⟩ := hf
      exact central (by rw [← hv]; exact hy.2.2.1 hx v) (by rw [← hw]; exact hy.2.2.1 hx w)
    refine regular_of_smooth (g := fun y => pr (r y))
      (hr.mono fun y hy => pr.contDiff.contDiffAt.comp y hy.1) ?_ ?_
    · intro he
      apply hr.self_of_nhds.2.1
      exact hc.self_of_nhds.trans (by rw [show (r x).re = 0 from congrArg Complex.re he]; rfl)
    filter_upwards [hr,hc,(M.op a).mem_nhds ha] with y hy hz hu hd
    have he : r y = scalar (c y) := by
      apply mul_left_cancel₀ (M.nz a y hu hd)
      rw [← hy.2.2.2 hd, hz, Quaternion.coe_commutes]
    rw [he]
    exact pr_complex _

def Transition (x a b : X) (c : Gauge) := ∃ d, M.Factor x a b d ∧ Reg D x (d-c)

def changes : Changes D where
  U := M.U
  nh := M.nh
  op := M.op
  T := M.Transition
  ex x a b ha hb := by
    obtain ⟨c,hc⟩ := M.factor_exists ha hb
    exact ⟨c,c,hc,by rw [sub_self]; exact (reg_rule D).zero x⟩
  near x a b c h := by
    obtain ⟨d,hd,hr⟩ := h
    filter_upwards [M.factor_near hd,(reg_rule D).near x _ hr] with y hy hz
    exact ⟨d,hy,hz⟩
  sub x a b e c d h h' := by
    obtain ⟨u,hu,ru⟩ := h
    obtain ⟨v,hv,rv⟩ := h'
    refine ⟨u-v,M.factor_sub hu hv,?_⟩
    rw [sub_sub_sub_comm]
    exact (reg_rule D).sub x _ _ ru rv
  diff x a b c d h h' := by
    obtain ⟨u,hu,ru⟩ := h
    obtain ⟨v,hv,rv⟩ := h'
    have hr := M.factor_identity (M.factor_sub hu hv)
    convert (reg_rule D).sub x _ _ hr ((reg_rule D).sub x _ _ ru rv) using 1
    abel
  change x a b c d h hr := by
    obtain ⟨u,hu,ru⟩ := h
    exact ⟨u,hu,by simpa using (reg_rule D).add x _ _ ru hr⟩

end Models
end OMA.Hopf
end
open OMA.S_mo_480802 OMA.Descent Set Filter Topology Metric
open scoped Quaternion ContDiff
noncomputable section
namespace OMA.Hopf

lemma lift_exists {v : ℍ} (h : v.re = 0) (hn : v ≠ 0) : ∃ q, Lift v q := by
  obtain ⟨t,ht⟩ := exists_column hn
  exact ⟨_, lift_column h ht⟩

def spin (v : ℍ) : ℍ := by
  classical
  exact if h : v.re = 0 ∧ v ≠ 0 then (lift_exists h.1 h.2).choose else 1

lemma spin_lift {v : ℍ} (h : v.re = 0) (hn : v ≠ 0) : Lift v (spin v) := by
  unfold spin
  rw [dif_pos (show v.re = 0 ∧ v ≠ 0 from ⟨h,hn⟩)]
  exact (lift_exists h hn).choose_spec

theorem compare_lifts {v q p : ℍ} (hv : v ≠ 0) (h : Lift v q) (k : Lift v p) :
    ∃ z, p = q * scalar z := by
  have he := relative hv h k
  have hn : pr (q⁻¹ * p) ≠ 0 := by
    intro e
    rw [e,Quaternion.coeComplex_zero] at he
    exact (mul_ne_zero (inv_ne_zero h.1) k.1) he.symm
  refine ⟨Complex.log (pr (q⁻¹*p)),?_⟩
  unfold scalar
  rw [Complex.exp_log hn,he,mul_inv_cancel_left₀ h.1]

theorem lift_rot {v w q p : ℍ} (h : Lift w q) (hp : p ≠ 0) (he : v*p = p*w) :
    Lift v (p*q) := by
  have hn : ‖v‖ = ‖w‖ := by
    have he' := congrArg norm he
    rw [norm_mul, norm_mul, mul_comm ‖p‖] at he'
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hp) he'
  refine ⟨mul_ne_zero hp h.1,?_⟩
  rw [← mul_assoc,he,mul_assoc,h.2,mul_smul_comm,← mul_assoc,hn]

structure Tubes (D : Set X) (r : ℝ) where
  exterior : IsOpen D
  U : X → Set X
  nh : ∀ a, U a ∈ 𝓝 a
  op : ∀ a, IsOpen (U a)
  v : X → QField
  pure : ∀ a y, y ∈ U a → (v a y).re = 0
  nz : ∀ a y, y ∈ U a → y ∈ D → v a y ≠ 0
  smooth : ∀ a y, y ∈ U a → ContDiffAt ℝ ∞ (v a) y
  R : X → X → X → ℍ
  full : ∀ a x, x ∈ U a → x ∉ D → ∀ᶠ y in 𝓝 x, i ∈ range (R a y) ∧ j ∈ range (R a y)
  rot : ∀ a b x, x ∈ U a → x ∈ U b → x ∉ D → ∃ p : QField,
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ p y ∧ p y ≠ 0 ∧
      (∀ u, R a y u * p y = p y * R b y u) ∧ v a y * p y = p y * v b y
  outer : ∀ x ∈ sphere (0:X) r, ∀ a, x ∈ U a → ∀ᶠ y in 𝓝 x, v a y = i
  far : ∀ x ∈ sphere (0:X) r, ∀ᶠ a in 𝓝 x, a ∈ D ∧ ∀ y ∈ U a, v a y = i

namespace Tubes
variable {D : Set X} {r : ℝ} (T : Tubes D r)

def q (a x : X) := spin (T.v a x)

lemma good {a x : X} (h : x ∈ T.U a) (hx : x ∈ D) : Lift (T.v a x) (T.q a x) :=
  spin_lift (T.pure _ _ h) (T.nz _ _ h hx)

lemma local_spin {a x : X} (h : x ∈ T.U a) (hx : x ∈ D) :
    ∃ (s : QField) (c : Gauge), ∀ᶠ y in 𝓝 x,
      ContDiffAt ℝ ∞ s y ∧ s y ≠ 0 ∧ s y = T.q a y * scalar (c y) := by
  obtain ⟨t,ht⟩ := exists_column (T.nz _ _ h hx)
  let s := fun y => column (T.v a y) t
  have hs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ s y := by
    filter_upwards [(T.op a).mem_nhds h,T.exterior.mem_nhds hx] with y hy hz
    have hc := T.smooth _ _ hy
    exact ((hc.norm ℝ (T.nz _ _ hy hz)).smul contDiffAt_const).sub
      ((hc.mul contDiffAt_const).mul contDiffAt_const)
  have hn : ∀ᶠ y in 𝓝 x, s y ≠ 0 := hs.self_of_nhds.continuousAt.eventually_ne ht
  classical
  let c := fun y => if h : ∃ z, s y = T.q a y * scalar z then h.choose else 0
  refine ⟨s,c,?_⟩
  filter_upwards [hs,hn,(T.op a).mem_nhds h,T.exterior.mem_nhds hx] with y hy hn' h1 h2
  have he : ∃ z, s y = T.q a y * scalar z :=
    compare_lifts (T.nz _ _ h1 h2) (T.good h1 h2) (lift_column (T.pure _ _ h1) hn')
  exact ⟨hy,hn',by unfold c; rw [dif_pos he]; exact he.choose_spec⟩

def models : Models D where
  exterior := T.exterior
  U := T.U
  nh := T.nh
  op := T.op
  q := T.q
  nz := fun _ _ h hx => (T.good h hx).1
  R := T.R
  full := T.full
  chart := fun _ _ h hx => T.local_spin h hx
  rot a b x ha hb hx := by
    obtain ⟨p,hp⟩ := T.rot a b x ha hb hx
    refine ⟨p,?_⟩
    filter_upwards [hp,(T.op a).mem_nhds ha,(T.op b).mem_nhds hb] with y hy h1 h2
    exact ⟨hy.1,hy.2.1,hy.2.2.1,fun hd => compare_lifts (T.nz _ _ h1 hd)
      (T.good h1 hd) (lift_rot (T.good h2 hd) hy.2.1 hy.2.2.2)⟩

lemma same_transition {a b x : X} (ha : x ∈ T.U a) (hb : x ∈ T.U b)
    (hx : x ∈ D) (h : ∀ᶠ y in 𝓝 x, T.v a y = T.v b y) :
    T.models.changes.T x a b 0 := by
  refine ⟨0,⟨ha,hb,fun _ => 1,?_⟩,by rw [sub_self]; exact (reg_rule D).zero x⟩
  filter_upwards [h] with y hy
  refine ⟨contDiffAt_const,one_ne_zero,fun hn => False.elim (hn hx),fun _ => ?_⟩
  change 1 * spin (T.v b y) = spin (T.v a y) * scalar 0
  rw [hy,one_mul,scalar_zero,mul_one]

theorem trivialize (hd : Dense D) (hr : 0 < r) : Nonempty (T.models.changes.System r) := by
  apply Changes.exists_system _ hd hr
  · intro x hx
    filter_upwards [T.far x hx,T.nh x] with z hz h
    refine T.same_transition h (mem_of_mem_nhds (T.nh z)) hz.1 ?_
    filter_upwards [(T.op x).mem_nhds h,T.nh z] with y h1 h2
    exact ((T.far x hx).self_of_nhds.2 y h1).trans (hz.2 y h2).symm
  intro x hx a ha
  have hb := mem_of_mem_nhds (T.nh x)
  apply T.same_transition ha hb (T.far x hx).self_of_nhds.1
  filter_upwards [T.outer x hx a ha,T.outer x hx x hb] with y h1 h2
  exact h1.trans h2.symm

end Tubes
end OMA.Hopf
end
open Manifold OMA.S_mo_480802 Set Filter Topology Metric
open scoped ContDiff Manifold RealInnerProductSpace
noncomputable section
namespace OMA.EmbeddedFilling
abbrev X := Ambient

lemma inverse_smooth {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} {L : E ≃L[ℝ] F}
    (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (hf : HasFDerivAt f L.toContinuousLinearMap x) :
    ∃ u : F → E, (∀ᶠ z in 𝓝 (f x), ContDiffAt ℝ ∞ u z) ∧
      (∀ᶠ y in 𝓝 x, u (f y) = y) ∧ ∀ᶠ z in 𝓝 (f x), f (u z) = z := by
  let e := h.self_of_nhds.toOpenPartialHomeomorph f hf (by simp)
  have hx : x ∈ e.source := h.self_of_nhds.mem_toOpenPartialHomeomorph_source hf (by simp)
  have hn : ∀ᶠ y in 𝓝 x,
      ∃ B : E ≃L[ℝ] F, B.toContinuousLinearMap = fderiv ℝ f y := by
    have hl := L.nhds
    rw [← hf.fderiv] at hl
    exact (h.self_of_nhds.continuousAt_fderiv (by simp)).preimage_mem_nhds hl
  refine ⟨e.symm,?_,e.eventually_left_inverse hx,e.eventually_right_inverse' hx⟩
  filter_upwards [e.open_target.mem_nhds (e.map_source hx),
    (e.tendsto_symm hx).eventually (h.and hn)] with z hz hy
  obtain ⟨B,hB⟩ := hy.2
  refine e.contDiffAt_symm (f₀' := B) hz ?_ hy.1
  rw [hB]
  exact (hy.1.differentiableAt (by simp)).hasFDerivAt

theorem retract {M : Type} [TopologicalSpace M] [ChartedSpace (Space 3) M]
    {f : M → X} (hf : IsSmoothEmbedding (𝓡 3) (𝓡 6) ∞ f) {x : X} (hx : x ∈ range f) :
    ∃ P : X → X, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ P y ∧ P y ∈ range f ∧
      (y ∈ range f → P y = y) := by
  obtain ⟨m,rfl⟩ := hx
  obtain ⟨G,L,hL,hs,he⟩ := local_model f hf m
  obtain ⟨u,hu,hl,hr⟩ := inverse_smooth hs hL
  let B : X → Model := fun y => ((G y).1,0)
  have h0 := he.self_of_nhds.mp (mem_range_self m)
  have hb : B (f m) = G (f m) := Prod.ext rfl h0.symm
  have hd : Tendsto B (𝓝 (f m)) (𝓝 (G (f m))) := by
    rw [← hb]
    exact (hL.continuousAt.fst.prodMk (continuousAt_const (y := (0 : Normal)))).tendsto
  have ht : Tendsto (u ∘ B) (𝓝 (f m)) (𝓝 (f m)) := by
    have h := hu.self_of_nhds.continuousAt.tendsto.comp hd
    rwa [hl.self_of_nhds] at h
  refine ⟨u ∘ B,?_⟩
  filter_upwards [hs,hd.eventually hu,hd.eventually hr,ht.eventually he,he,hl]
    with y hy hy' hz hw hk ht
  refine ⟨hy'.comp y (hy.fst.prodMk contDiffAt_const),hw.mpr ?_,fun h => ?_⟩
  · change (G (u (B y))).2 = 0
    rw [hz]
  · change u ((G y).1,0) = y
    rw [← hk.mp h,Prod.mk.eta,ht]

structure Nearest (S : Set X) where
  p : X → X
  mem : ∀ y, p y ∈ S
  best : ∀ y, ∀ z ∈ S, dist y (p y) ≤ dist y z

namespace Nearest
variable {S : Set X} (N : Nearest S)

lemma exists_of_compact (hs : IsCompact S) (hne : S.Nonempty) : Nonempty (Nearest S) := by
  choose p hp h using hs.exists_infDist_eq_dist hne
  exact ⟨⟨p,hp,fun y z hz => by rw [← h y]; exact infDist_le_dist_of_mem hz⟩⟩

lemma fix {x : X} (hx : x ∈ S) : N.p x = x :=
  (dist_le_zero.mp (by simpa only [dist_self] using N.best x x hx)).symm

lemma cont {x : X} (hx : x ∈ S) : ContinuousAt N.p x := by
  rw [Metric.continuousAt_iff]
  intro ε he
  refine ⟨ε/2, half_pos he,fun {y} hy => ?_⟩
  rw [N.fix hx]
  have h := dist_triangle (N.p y) y x
  rw [dist_comm (N.p y) y] at h
  linarith [N.best y x hx]

abbrev Op := X →L[ℝ] X
def adj : Op →L[ℝ] Op :=
  LinearMap.toContinuousLinearMap
    { toFun := ContinuousLinearMap.adjoint
      map_add' := map_add _
      map_smul' := by intro r a; simp }

lemma normal (y : X) {P : X → X} (hp : P (N.p y) = N.p y)
    (hm : ∀ᶠ z in 𝓝 (N.p y), P z ∈ S) (hd : DifferentiableAt ℝ P (N.p y)) :
    adj (fderiv ℝ P (N.p y)) (N.p y - y) = 0 := by
  let g := fun z => ‖P z - y‖^2
  have hmin : IsLocalMin g (N.p y) := by
    filter_upwards [hm] with z hz
    unfold g
    rw [hp,← dist_eq_norm, ← dist_eq_norm,dist_comm _ y,dist_comm (P z) y]
    exact pow_le_pow_left₀ dist_nonneg (N.best y _ hz) _
  have h := (hd.hasFDerivAt.sub_const y).norm_sq.fderiv.symm.trans hmin.fderiv_eq_zero
  let v := adj (fderiv ℝ P (N.p y)) (N.p y - y)
  have ht := DFunLike.congr_fun h v
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.zero_apply, two_smul, smul_eq_mul, two_mul] at ht
  rw [hp,← ContinuousLinearMap.adjoint_inner_left] at ht
  exact inner_self_eq_zero.mp (show ⟪v,v⟫ = 0 by change ⟪v,v⟫ + ⟪v,v⟫ = 0 at ht; linarith)

lemma kernel (A : Op) (ha : ∀ v, A (A v) = A v) (v : X)
    (h : v - A v + adj A v = 0) : v = 0 := by
  have h1 : A (v-A v) = 0 := by rw [map_sub,ha,sub_self]
  have h2 : ⟪adj A v,v-A v⟫ = 0 := by
    change ⟪ContinuousLinearMap.adjoint A v,v-A v⟫ = 0
    rw [ContinuousLinearMap.adjoint_inner_left,h1,inner_zero_right]
  have h3 : adj A v = -(v-A v) := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
  rw [h3, inner_neg_left, neg_eq_zero, inner_self_eq_zero] at h2
  rw [h2, zero_add] at h
  have ht := ContinuousLinearMap.adjoint_inner_left A v v
  change ⟪adj A v,v⟫ = ⟪v,A v⟫ at ht
  rw [h,inner_zero_left,← sub_eq_zero.mp h2] at ht
  exact inner_self_eq_zero.mp ht.symm

def system (P : X → X) (u : X × X) : X × X :=
  (u.1,u.2 - P u.2 + adj (fderiv ℝ P u.2) (u.2-u.1))

lemma system_smooth {x : X × X} {P : X → X} (hp : ContDiffAt ℝ ∞ P x.2) :
    ContDiffAt ℝ ∞ (system P) x :=
  contDiffAt_fst.prodMk ((contDiffAt_snd.sub (hp.comp x contDiffAt_snd)).add
    ((adj.contDiff.contDiffAt.comp x ((hp.fderiv_right (m := ∞) (by simp)).comp x contDiffAt_snd)
      ).clm_apply (contDiffAt_snd.sub contDiffAt_fst)))

lemma system_inverse {x : X} {P : X → X} (hp : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ P y)
    (hi : ∀ᶠ y in 𝓝 x, P (P y) = P y) (he : P x = x) :
    ∃ u : X × X → X × X, (∀ᶠ z in 𝓝 (x, (0 : X)), ContDiffAt ℝ ∞ u z) ∧
      ∀ᶠ y in 𝓝 (x,x), u (system P y) = y := by
  let A := fderiv ℝ P x
  have ha : HasFDerivAt P A x := (hp.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have ha' : HasFDerivAt P A (P x) := he.symm ▸ ha
  have hid : ∀ v, A (A v) = A v := by
    have hd : HasFDerivAt P (A.comp A) x := (ha'.comp x ha).congr_of_eventuallyEq
      (show P =ᶠ[𝓝 x] P ∘ P from hi.mono fun _ h => h.symm)
    exact fun v => DFunLike.congr_fun (hd.unique ha) v
  let R := fun y : X × X => adj (fderiv ℝ P y.2)
  have hd : DifferentiableAt ℝ R (x,x) :=
    (adj.differentiableAt.comp (x,x)
      (((hp.self_of_nhds.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).comp
        (x,x) differentiableAt_snd))
  let L := fderiv ℝ (system P) (x,x)
  have hl : HasFDerivAt (system P) L (x,x) :=
    ((system_smooth (x := (x,x)) hp.self_of_nhds).differentiableAt (by simp)).hasFDerivAt
  have hf : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ X X) (x,x) := hasFDerivAt_fst
  have hs : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ X X) (x,x) := hasFDerivAt_snd
  have hformula := hl.unique (hf.prodMk ((hs.sub (ha.comp (x,x) hs)).add
    (hd.hasFDerivAt.clm_apply (hs.sub hf))))
  have hin : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    rintro ⟨v,w⟩ h
    have hf' := DFunLike.congr_fun hformula (v,w)
    rw [h] at hf'
    change (0 : X × X) = (v,w - A w + (adj A (w-v) +
      fderiv ℝ R (x,x) (v,w) (x-x))) at hf'
    have hv : v = 0 := (congrArg Prod.fst hf').symm
    subst v
    simp only [sub_zero, sub_self, map_zero, add_zero] at hf'
    exact Prod.ext rfl (kernel A hid w (congrArg Prod.snd hf').symm)
  let B := (LinearEquiv.ofInjectiveEndo L.toLinearMap hin).toContinuousLinearEquiv
  have hsm : ∀ᶠ y in 𝓝 (x,x), ContDiffAt ℝ ∞ (system P) y :=
    (continuousAt_snd.eventually hp).mono fun _ h => system_smooth h
  obtain ⟨u,hu,hl',-⟩ := inverse_smooth (L := B) hsm hl
  have h0 : system P (x,x) = (x,0) := by simp [system,he]
  rw [h0] at hu
  exact ⟨u,hu,hl'⟩

theorem smooth {x : X} (hx : x ∈ S) (P : X → X)
    (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ P y ∧ P y ∈ S ∧ (y ∈ S → P y = y)) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ N.p y := by
  have he := h.self_of_nhds.2.2 hx
  have hc := h.self_of_nhds.1.continuousAt.tendsto
  rw [he] at hc
  have hi : ∀ᶠ y in 𝓝 x, P (P y) = P y :=
    (h.and (hc.eventually h)).mono fun y hy => hy.2.2.2 hy.1.2.1
  obtain ⟨u,hu,hl⟩ := system_inverse (h.mono fun _ hy => hy.1) hi he
  have ht := (N.cont hx).tendsto
  rw [N.fix hx] at ht
  have eq : N.p =ᶠ[𝓝 x] fun y => (u (y,0)).2 := by
    filter_upwards [ht.eventually h.eventually_nhds,
      (tendsto_id.prodMk_nhds ht).eventually hl] with y hy hz
    have hp := hy.self_of_nhds.2.2 (N.mem y)
    have hn := N.normal y hp (hy.mono fun _ hk => hk.2.1)
      (hy.self_of_nhds.1.differentiableAt (by simp))
    change u (system P (y,N.p y)) = (y,N.p y) at hz
    rw [show system P (y,N.p y) = (y,0) by simp [system,hp,hn]] at hz
    exact (congrArg Prod.snd hz).symm
  filter_upwards [eq.eventuallyEq_nhds,(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hu]
    with y hy hz
  exact ((hz.comp y (contDiffAt_id.prodMk contDiffAt_const)).snd).congr_of_eventuallyEq hy

end Nearest
end OMA.EmbeddedFilling
end
open Manifold OMA.S_mo_480802 Set Filter Topology Module
open scoped ContDiff Manifold RealInnerProductSpace
noncomputable section
namespace OMA.EmbeddedFilling
namespace Nearest

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Space 3) M]
    {f : M → X} (N : Nearest (range f))

def tangentSpace (x : X) := (fderiv ℝ N.p x).range

lemma smooth_of_embedding (hf : IsSmoothEmbedding (𝓡 3) (𝓡 6) ∞ f)
    {x : X} (hx : x ∈ range f) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ N.p y := by
  obtain ⟨P,h⟩ := retract hf hx
  exact N.smooth hx P h

lemma projected (hf : IsSmoothEmbedding (𝓡 3) (𝓡 6) ∞ f) (x : M) (v : Space 3) :
    fderiv ℝ N.p (f x) (mfderiv (𝓡 3) (𝓡 6) f x v) = mfderiv (𝓡 3) (𝓡 6) f x v := by
  have hd : MDifferentiableAt (𝓡 6) (𝓡 6) N.p (f x) :=
    mdifferentiableAt_iff_differentiableAt.mpr
      ((N.smooth_of_embedding hf (mem_range_self x)).self_of_nhds.differentiableAt (by simp))
  have hc := mfderiv_comp x hd (hf.contMDiff.mdifferentiable (by simp) x)
  have he : N.p ∘ f = f := funext fun z => N.fix (mem_range_self z)
  rw [he,mfderiv_eq_fderiv] at hc
  exact DFunLike.congr_fun hc.symm v

lemma tangent_upper (hf : IsSmoothEmbedding (𝓡 3) (𝓡 6) ∞ f) {x : X}
    (hx : x ∈ range f) : finrank ℝ (N.tangentSpace x) ≤ 3 := by
  obtain ⟨m,rfl⟩ := hx
  obtain ⟨G,B,hB,_,hg⟩ := local_model f hf m
  let L := fderiv ℝ N.p (f m)
  have hd : HasFDerivAt N.p L (f m) :=
    ((N.smooth_of_embedding hf (mem_range_self m)).self_of_nhds.differentiableAt
      (by simp)).hasFDerivAt
  have hi : HasFDerivAt G B.toContinuousLinearMap (N.p (f m)) := by
    rw [N.fix (mem_range_self m)]
    exact hB
  let C := ContinuousLinearMap.snd ℝ (Space 3) Normal
  have he : (fun y => (G (N.p y)).2) =ᶠ[𝓝 (f m)] fun _ => (0 : Normal) := by
    have h := hd.continuousAt.tendsto
    rw [N.fix (mem_range_self m)] at h
    exact (h.eventually hg).mono fun y hy => hy.mp (N.mem y)
  have h0 := (C.hasFDerivAt.comp (f m) (hi.comp (f m) hd)).unique
    ((hasFDerivAt_const (0 : Normal) (f m) (𝕜 := ℝ)).congr_of_eventuallyEq he)
  let V := N.tangentSpace (f m)
  let F : V →ₗ[ℝ] Space 3 :=
    (LinearMap.fst ℝ (Space 3) Normal).comp (B.toLinearEquiv.toLinearMap.comp V.subtype)
  have hzero : ∀ u : V, (B u.val).2 = 0 := by
    rintro ⟨_,v,rfl⟩
    exact DFunLike.congr_fun h0 v
  have hinj : Function.Injective F := by
    intro u v huv
    exact Subtype.ext (B.injective (Prod.ext huv ((hzero u).trans (hzero v).symm)))
  simpa [Space] using LinearMap.finrank_le_finrank_of_injective hinj

lemma tangent_injective {formsM : M → AmbientForm 3}
    (ho : Orients (fun x => mfderiv (𝓡 3) (𝓡 6) f x) formsM) (m : M) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 6) f m) := by
  let L : Space 3 →L[ℝ] X := mfderiv (𝓡 3) (𝓡 6) f m
  let v := fun i => L (std 3 i)
  have hv : LinearIndependent ℝ v := by
    by_contra hn
    exact ho.2 m _ (std 3).linearIndependent ((formsM m).map_linearDependent v hn)
  have he : L.toLinearMap = (std 3).constr ℝ v := by
    apply (std 3).ext
    intro i
    rw [Basis.constr_basis]
    rfl
  change Function.Injective L.toLinearMap
  rw [he]
  exact (std 3).injective_constr_of_linearIndependent hv

lemma tangent_range (hf : IsSmoothEmbedding (𝓡 3) (𝓡 6) ∞ f)
    {formsM : M → AmbientForm 3}
    (ho : Orients (fun x => mfderiv (𝓡 3) (𝓡 6) f x) formsM) (m : M) :
    N.tangentSpace (f m) = (mfderiv (𝓡 3) (𝓡 6) f m).range := by
  let L : Space 3 →L[ℝ] X := mfderiv (𝓡 3) (𝓡 6) f m
  change N.tangentSpace (f m) = L.range
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v,rfl⟩
    exact ⟨_,N.projected hf m v⟩
  · have he := LinearMap.finrank_range_of_inj
      (f := L.toLinearMap) (tangent_injective ho m)
    rw [show finrank ℝ (Space 3) = 3 by simp [Space]] at he
    exact (N.tangent_upper hf (mem_range_self m)).trans he.ge

lemma orth_dimension (hf : IsSmoothEmbedding (𝓡 3) (𝓡 6) ∞ f)
    {formsM : M → AmbientForm 3}
    (ho : Orients (fun x => mfderiv (𝓡 3) (𝓡 6) f x) formsM)
    {x : X} (hx : x ∈ range f) : finrank ℝ (N.tangentSpace x)ᗮ = 3 := by
  obtain ⟨m,rfl⟩ := hx
  rw [N.tangent_range hf ho m]
  let L : Space 3 →L[ℝ] X := mfderiv (𝓡 3) (𝓡 6) f m
  have he : finrank ℝ L.range = finrank ℝ (Space 3) :=
    LinearMap.finrank_range_of_inj (f := L.toLinearMap) (tangent_injective ho m)
  have h := L.range.finrank_add_finrank_orthogonal
  rw [he,show finrank ℝ (Space 3) = 3 by simp [Space],
    show finrank ℝ X = 6 by simp [X,Ambient,Space]] at h
  change finrank ℝ (L.range)ᗮ = 3
  omega

lemma displacement (hf : IsSmoothEmbedding (𝓡 3) (𝓡 6) ∞ f) (y : X) :
    y - N.p y ∈ (N.tangentSpace (N.p y))ᗮ := by
  unfold tangentSpace
  rw [ContinuousLinearMap.orthogonal_range,LinearMap.mem_ker]
  have hn := N.normal y (N.fix (N.mem y)) (Eventually.of_forall N.mem)
    ((N.smooth_of_embedding hf (N.mem y)).self_of_nhds.differentiableAt (by simp))
  change adj (fderiv ℝ N.p (N.p y)) (y - N.p y) = 0
  rw [← neg_sub, map_neg,hn,neg_zero]

def normalField (v x : X) := v - adj (fderiv ℝ N.p (N.p x)) v

lemma normalField_mem (hf : IsSmoothEmbedding (𝓡 3) (𝓡 6) ∞ f) (v y : X) :
    N.normalField v y ∈ (N.tangentSpace (N.p y))ᗮ := by
  let z := N.p y
  let A := fderiv ℝ N.p z
  have ha : HasFDerivAt N.p A z :=
    ((N.smooth_of_embedding hf (N.mem y)).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have ha' : HasFDerivAt N.p A (N.p z) := by rw [N.fix (N.mem y)]; exact ha
  have hid : A.comp A = A := by
    have hi : N.p =ᶠ[𝓝 z] N.p ∘ N.p := Eventually.of_forall fun x => (N.fix (N.mem x)).symm
    exact ((ha'.comp z ha).congr_of_eventuallyEq hi).unique ha
  unfold tangentSpace
  rw [ContinuousLinearMap.orthogonal_range,LinearMap.mem_ker]
  change A.adjoint (v - A.adjoint v) = 0
  rw [map_sub,← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.adjoint_comp,hid,sub_self]

lemma normalField_fix {x v : X} (hx : x ∈ range f) (hv : v ∈ (N.tangentSpace x)ᗮ) :
    N.normalField v x = v := by
  unfold tangentSpace at hv
  rw [ContinuousLinearMap.orthogonal_range,LinearMap.mem_ker] at hv
  unfold normalField
  rw [N.fix hx]
  exact sub_eq_self.mpr hv

lemma normalField_smooth (hf : IsSmoothEmbedding (𝓡 3) (𝓡 6) ∞ f)
    {x : X} (hx : x ∈ range f) (v : X) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (N.normalField v) y := by
  filter_upwards [N.smooth_of_embedding hf hx] with y hy
  have hc := (N.smooth_of_embedding hf (N.mem y)).self_of_nhds
  exact contDiffAt_const.sub ((adj.contDiff.contDiffAt.comp y
    ((hc.fderiv_right (m := ∞) (by simp)).comp y hy)).clm_apply contDiffAt_const)

end Nearest
end OMA.EmbeddedFilling
end
open Manifold OMA.S_mo_480802 Set Filter Topology Module
open scoped ContDiff Manifold RealInnerProductSpace
noncomputable section
namespace OMA.EmbeddedFilling
abbrev Tri := Fin 3 → X
def NormalBasis (U : Submodule ℝ X) (a : Tri) : Prop :=
  Orthonormal ℝ a ∧ ∀ i, a i ∈ U

lemma basis_ex {U : Submodule ℝ X} (h : finrank ℝ U = 3) : ∃ a, NormalBasis U a := by
  let b := (stdOrthonormalBasis ℝ U).reindex (finCongr h)
  exact ⟨fun i => (b i).val, b.orthonormal.comp_linearIsometry U.subtypeₗᵢ,
    fun i => (b i).property⟩

def unitVec (x : X) := ‖x‖⁻¹ • x
def removeDir (u v : X) := v - ⟪u,v⟫ • u

lemma dot_unit {x : X} (hx : x ≠ 0) : ⟪unitVec x,unitVec x⟫ = 1 :=
  inner_self_eq_one_of_norm_eq_one (norm_smul_inv_norm hx)

lemma dot_remove {u : X} (hu : ⟪u,u⟫ = 1) (v : X) : ⟪u,removeDir u v⟫ = 0 := by
  simp only [removeDir,inner_sub_right,inner_smul_right,hu,mul_one,sub_self]

lemma ortho_three (u v w : X)
    (hu : ⟪u,u⟫ = 1) (hv : ⟪v,v⟫ = 1) (hw : ⟪w,w⟫ = 1)
    (huv : ⟪u,v⟫ = 0) (huw : ⟪u,w⟫ = 0) (hvw : ⟪v,w⟫ = 0) :
    Orthonormal ℝ ![u,v,w] := by
  have hvu := (real_inner_comm u v).trans huv
  have hwu := (real_inner_comm u w).trans huw
  have hwv := (real_inner_comm v w).trans hvw
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact hu | exact hv | exact hw | exact huv | exact huw | exact hvw | exact hvu | exact hwu | exact hwv
lemma smooth_unit {f : X → X} {x : X} (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (hx : ‖f x‖ = 1) :
    unitVec (f x) = f x ∧ ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (fun z => unitVec (f z)) y ∧
      ⟪unitVec (f y),unitVec (f y)⟫ = 1 := by
  refine ⟨by simp [unitVec,hx],?_⟩
  have h : f x ≠ 0 := norm_ne_zero_iff.mp (by simp [hx])
  filter_upwards [hf,hf.self_of_nhds.continuousAt.eventually_ne h] with y hy hn
  exact ⟨((hy.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul hy, dot_unit hn⟩

lemma smooth_remove {f g : X → X} {x : X} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) : ContDiffAt ℝ ∞ (fun y => removeDir (f y) (g y)) x :=
  hg.sub ((hf.inner ℝ hg).smul hf)

lemma remove_mem {U : Submodule ℝ X} {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    removeDir x y ∈ U := U.sub_mem hy (U.smul_mem _ hx)

lemma unit_mem {U : Submodule ℝ X} {x : X} (hx : x ∈ U) : unitVec x ∈ U :=
  U.smul_mem _ hx

lemma smooth_frame {U : X → Submodule ℝ X} {x : X} (a : Fin 3 → X → X)
    (ha : ∀ i, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (a i) y ∧ a i y ∈ U y)
    (ho : Orthonormal ℝ (fun i => a i x)) :
    ∃ b : X → Tri, b x = (fun i => a i x) ∧
      ∀ᶠ y in 𝓝 x, NormalBasis (U y) (b y) ∧ ∀ i, ContDiffAt ℝ ∞ (fun z => b z i) y := by
  let u := fun y => unitVec (a 0 y)
  obtain ⟨u0,hu⟩ := smooth_unit ((ha 0).mono fun _ h => h.1) (ho.1 0)
  change u x = _ at u0
  let v' := fun y => removeDir (u y) (a 1 y)
  have vs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ v' y :=
    (hu.and (ha 1)).mono fun _ h => smooth_remove h.1.1 h.2.1
  have o := orthonormal_iff_ite.mp ho
  have v0 : v' x = a 1 x := by simp [v',u0,removeDir,o]
  let v := fun y => unitVec (v' y)
  obtain ⟨v1,hv⟩ := smooth_unit vs (by rw [v0]; exact ho.1 1)
  have v2 : v x = a 1 x := v1.trans v0
  let w' := fun y => removeDir (v y) (removeDir (u y) (a 2 y))
  have ws : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ w' y := by
    filter_upwards [hu,hv,ha 2] with y hy hz h
    exact smooth_remove hz.1 (smooth_remove hy.1 h.1)
  have w0 : w' x = a 2 x := by simp [w',u0,v2,removeDir,o]
  let w := fun y => unitVec (w' y)
  obtain ⟨w1,hw⟩ := smooth_unit ws (by rw [w0]; exact ho.1 2)
  have w2 : w x = a 2 x := w1.trans w0
  refine ⟨fun y => ![u y,v y,w y],?_,?_⟩
  · funext i
    fin_cases i <;> simp [u0,v2,w2]
  filter_upwards [hu,hv,hw,ha 0,ha 1,ha 2] with y hy hz h hu' hv' hw'
  have hU : u y ∈ U y := unit_mem hu'.2
  have hV : v y ∈ U y := unit_mem (remove_mem hU hv'.2)
  have hW : w y ∈ U y := unit_mem (remove_mem hV (remove_mem hU hw'.2))
  have hdu : ⟪u y,u y⟫ = 1 := hy.2
  have hdv : ⟪v y,v y⟫ = 1 := hz.2
  have huv : ⟪u y,v y⟫ = 0 := by simp [v,unitVec,v',inner_smul_right,dot_remove hdu]
  have hvw : ⟪v y,w y⟫ = 0 := by simp [w,unitVec,w',inner_smul_right,dot_remove hdv]
  have huw : ⟪u y,w y⟫ = 0 := by
    unfold w unitVec w'
    rw [inner_smul_right]
    unfold removeDir
    simp only [inner_sub_right,inner_smul_right,hdu,huv,mul_zero,mul_one,sub_self,smul_zero] <;> simp
  refine ⟨⟨ortho_three _ _ _ hdu hdv h.2 huv huw hvw,?_⟩,?_⟩
  · intro i
    fin_cases i
    · exact hU
    · exact hV
    · exact hW
  · intro i
    fin_cases i
    · exact hy.1
    · exact hz.1
    · exact h.1

namespace Nearest
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Space 3) M]
    {f : M → X} (N : Nearest (range f))

theorem frame (hf : IsSmoothEmbedding (𝓡 3) (𝓡 6) ∞ f)
    {x : X} (hx : x ∈ range f) {a : Tri} (ha : NormalBasis (N.tangentSpace x)ᗮ a) :
    ∃ b : X → Tri, b x = a ∧ ∀ᶠ y in 𝓝 x, NormalBasis (N.tangentSpace (N.p y))ᗮ (b y) ∧
      ∀ i, ContDiffAt ℝ ∞ (fun z => b z i) y := by
  have he : (fun i => N.normalField (a i) x) = a :=
    funext fun i => N.normalField_fix hx (ha.2 i)
  rw [← he]
  apply smooth_frame (fun i => N.normalField (a i))
  · intro i
    exact (N.normalField_smooth hf hx (a i)).mono fun y hy => ⟨hy,N.normalField_mem hf _ _⟩
  rw [he]
  exact ha.1

end Nearest
end OMA.EmbeddedFilling
end
open Manifold OMA.S_mo_480802 Set Filter Topology Module
open scoped ContDiff Manifold RealInnerProductSpace
noncomputable section
namespace OMA.EmbeddedFilling

def join (a t : Tri) : Fin 6 → X := Matrix.vecCons (a 0) (Matrix.vecCons (a 1) (Matrix.vecCons (a 2) t))

def three (a : Tri) : AmbientForm 3 :=
  ((((std 6).det.curryLeft (a 0)).curryLeft (a 1)).curryLeft (a 2))

set_option maxRecDepth 4096 in
lemma three_apply (a t : Tri) : three a t = (std 6).det (join a t) := by
  simp only [three,AlternatingMap.curryLeft_apply_apply,join]

set_option maxRecDepth 4096 in
lemma commute_three (a t : Tri) : three a t = - three t a := by
  let p := Equiv.swap (0 : Fin 6) 3
  let q := Equiv.swap (1 : Fin 6) 4
  let s := Equiv.swap (2 : Fin 6) 5
  have he : join a t = ((join t a ∘ p) ∘ q) ∘ s := by
    funext i
    fin_cases i <;> rfl
  rw [three_apply,three_apply,he]
  unfold p q s
  rw [AlternatingMap.map_swap _ _ (by decide : (2 : Fin 6) ≠ 5),
    AlternatingMap.map_swap _ _ (by decide : (1 : Fin 6) ≠ 4),
    AlternatingMap.map_swap _ _ (by decide : (0 : Fin 6) ≠ 3), neg_neg]

set_option maxRecDepth 4096 in
lemma indep_perp {n : ℕ} (v : Fin n → X) (hv : LinearIndependent ℝ v)
    (x : X) (hx : ⟪x,x⟫ = 1) (h : ∀ i, ⟪v i,x⟫ = 0) :
    LinearIndependent ℝ (Fin.cons x v : Fin (n+1) → X) := by
  apply linearIndependent_finCons.mpr
  refine ⟨hv,fun hm => ?_⟩
  have hs : Submodule.span ℝ (range v) ≤ (ℝ ∙ x)ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (h i)
  have hz := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hs hm)
  exact one_ne_zero (hx.symm.trans hz)

set_option maxRecDepth 4096 in
lemma three_ne {a t : Tri} (ha : Orthonormal ℝ a) (ht : LinearIndependent ℝ t)
    (hp : ∀ i j, ⟪t i, a j⟫ = 0) : three a t ≠ 0 := by
  have h := orthonormal_iff_ite.mp ha
  rw [three_apply]
  apply independent_det
  rw [show join a t = (Fin.cons (a 0) (Fin.cons (a 1) (Fin.cons (a 2) t)) : Fin 6 → X) by
    funext k; fin_cases k <;> rfl]
  apply indep_perp _ _ _ (by rw [h]; simp)
  · intro i
    cases i using Fin.cases with
    | zero => simp [h]
    | succ k =>
      cases k using Fin.cases <;> simp [h,hp]
  apply indep_perp _ _ _ (by rw [h]; simp)
  · intro i
    cases i using Fin.cases <;> simp [h,hp]
  exact indep_perp _ ht _ (by rw [h]; simp) fun i => hp i _

def positiveNormal (V : Submodule ℝ X) (vol : AmbientForm 3) (a : Tri) :=
  ∃ t : Tri, (∀ i, t i ∈ V) ∧ three a t * vol t < 0

set_option maxRecDepth 4096 in
lemma positiveNormal.exists_of_oriented {V : Submodule ℝ X} {vol : AmbientForm 3}
    (hd : finrank ℝ Vᗮ = 3) (t : Tri) (ht : ∀ i, t i ∈ V) (ho : vol t ≠ 0) :
    ∃ a, NormalBasis Vᗮ a ∧ positiveNormal V vol a := by
  obtain ⟨a,ha⟩ := basis_ex hd
  have hp : ∀ i j, ⟪t i, a j⟫ = 0 := fun i j => ha.2 j _ (ht i)
  have hi : LinearIndependent ℝ t := by
    by_contra hn
    exact ho (vol.map_linearDependent t hn)
  rcases (mul_ne_zero (three_ne ha.1 hi hp) ho).lt_or_gt with h | h
  · exact ⟨a,ha,t,ht,h⟩
  let s := Equiv.swap (0 : Fin 3) 1
  refine ⟨a ∘ s,⟨ha.1.comp _ s.injective,fun i => ha.2 _⟩,t,ht,?_⟩
  rw [commute_three, AlternatingMap.map_swap _ _ (by decide : (0:Fin 3) ≠ 1), neg_neg,
    commute_three t a, neg_mul]
  exact neg_lt_zero.mpr h

set_option maxRecDepth 4096 in
lemma positiveNormal.all {L : Space 3 →L[ℝ] X} {vol : AmbientForm 3} {a : Tri}
    (h : positiveNormal L.range vol a) (t : Tri) (ht : ∀ i, t i ∈ L.range)
    (ho : vol t ≠ 0) : three a t * vol t < 0 := by
  obtain ⟨u,hu,h⟩ := h
  choose v hv using fun i => show ∃ x, L x = u i from hu i
  choose w hw using fun i => show ∃ x, L x = t i from ht i
  rw [← show (fun i => L (v i)) = u from funext hv,eval_det,eval_det vol L,mul_mul_mul_comm] at h
  rw [← show (fun i => L (w i)) = t from funext hw,eval_det,eval_det vol L,mul_mul_mul_comm]
  rw [← show (fun i => L (w i)) = t from funext hw,eval_det] at ho
  have hv' := neg_of_mul_neg_left h (mul_self_nonneg _)
  exact mul_neg_of_neg_of_pos hv' (mul_self_pos.mpr (right_ne_zero_of_mul ho))

set_option maxRecDepth 4096 in
lemma continuous_three : Continuous (fun p : Tri × Tri => three p.1 p.2) := by
  have hc : Continuous (fun p : Tri × Tri => join p.1 p.2) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [join] <;> fun_prop
  simp_rw [three_apply, Basis.det_apply]
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [Basis.toMatrix_apply,std,PiLp.basisFun_repr]
  exact (PiLp.continuous_apply 2 (fun _ : Fin 6 => ℝ) i).comp ((continuous_apply j).comp hc)

namespace Nearest
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Space 3) M]
    {f : M → X} (N : Nearest (range f))

set_option maxRecDepth 4096 in
theorem positive_frame (hf : IsSmoothEmbedding (𝓡 3) (𝓡 6) ∞ f)
    {formsM : M → AmbientForm 3}
    (ho : Orients (fun x => mfderiv (𝓡 3) (𝓡 6) f x) formsM)
    {x : X} (hx : x ∈ range f) :
    ∃ b : X → Tri, ∀ᶠ y in 𝓝 x,
      NormalBasis (N.tangentSpace (N.p y))ᗮ (b y) ∧
      (∀ i, ContDiffAt ℝ ∞ (fun z => b z i) y) ∧
      ∀ m, N.p y = f m → positiveNormal (N.tangentSpace (f m)) (formsM m) (b y) := by
  obtain ⟨m,rfl⟩ := hx
  let t := tangent f m
  have ht : ∀ i, t i ∈ N.tangentSpace (f m) := fun i => ⟨_,N.projected hf m (std 3 i)⟩
  obtain ⟨a,ha,u,hu,he⟩ := positiveNormal.exists_of_oriented
    (N.orth_dimension hf ho (mem_range_self m)) t ht (ho.2 m _ (std 3).linearIndependent)
  obtain ⟨b,hb,hb'⟩ := N.frame hf (mem_range_self m) ha
  choose v hv using fun i => show ∃ z, fderiv ℝ N.p (f m) z = u i from hu i
  let w : X → Tri := fun y i => fderiv ℝ N.p (N.p y) (v i)
  have hnm := N.fix (mem_range_self m)
  have hw : w (f m) = u := by unfold w; rw [hnm]; exact funext hv
  have hp := N.cont (mem_range_self m)
  have hq : ContinuousAt w (f m) := by
    apply continuousAt_pi.mpr
    intro i
    have hder := (N.smooth_of_embedding hf (mem_range_self m)).self_of_nhds.continuousAt_fderiv
      (by simp)
    exact (hder.comp_of_eq hp hnm).clm_apply continuousAt_const
  have hc : ContinuousAt b (f m) := continuousAt_pi.mpr fun i =>
    (hb'.self_of_nhds.2 i).continuousAt
  letI : Nonempty M := ⟨m⟩
  let g := Function.invFun f
  have hg : ∀ y, f (g (N.p y)) = N.p y := fun y => Function.invFun_eq (N.mem y)
  have hg' : ContinuousAt (g ∘ N.p) (f m) := by
    rw [hf.isEmbedding.isInducing.continuousAt_iff]
    rwa [show f ∘ g ∘ N.p = N.p from funext hg]
  have hc' := (continuous_three.continuousAt.comp (hc.prodMk hq)).mul
    (ho.1.continuousAt.comp (hg'.prodMk hq))
  have hn : ∀ᶠ y in 𝓝 (f m), three (b y) (w y) * formsM (g (N.p y)) (w y) < 0 := by
    apply hc'.eventually (gt_mem_nhds ?_)
    change three (b (f m)) (w (f m)) * formsM (g (N.p (f m))) (w (f m)) < 0
    rw [hb,hw,hnm,show g (f m) = m from Function.leftInverse_invFun hf.isEmbedding.injective m]
    exact he
  refine ⟨b,?_⟩
  filter_upwards [hb',hn] with y hy hz
  refine ⟨hy.1,hy.2,fun z h => ⟨w y,?_,?_⟩⟩
  · rw [← h]
    exact fun i => ⟨v i,rfl⟩
  rw [← hf.isEmbedding.injective ((hg y).trans h)]
  exact hz

end Nearest
end OMA.EmbeddedFilling
end
open OMA.S_mo_480802 Set Filter Topology Module
open scoped ContDiff Quaternion RealInnerProductSpace
noncomputable section
namespace OMA.Hopf
open OMA.EmbeddedFilling
open scoped Matrix

abbrev V := Submodule ℝ OMA.EmbeddedFilling.X

set_option maxRecDepth 4096 in
lemma basis_rep {U : V} {a : Tri} (hd : finrank ℝ U = 3) (ha : NormalBasis U a) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ U, ∀ i, (b i).val = a i := by
  let t : Fin 3 → U := fun i => ⟨_,ha.2 i⟩
  have ht : Orthonormal ℝ t := by
    rw [orthonormal_iff_ite]
    exact orthonormal_iff_ite.mp ha.1
  have hs := ht.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [hd])
  exact ⟨OrthonormalBasis.mk ht hs.ge,fun i => by rw [OrthonormalBasis.coe_mk]⟩

set_option maxRecDepth 4096 in
lemma expansion {U : V} {a : Tri} (hd : finrank ℝ U = 3) (ha : NormalBasis U a)
    {x : OMA.EmbeddedFilling.X} (hx : x ∈ U) : ∑ i, ⟪a i,x⟫ • a i = x := by
  obtain ⟨b,hb⟩ := basis_rep hd ha
  simp_rw [← hb]
  have ht := congrArg (U.subtype : U →ₗ[ℝ] OMA.EmbeddedFilling.X) (b.sum_repr' ⟨x,hx⟩)
  rw [map_sum] at ht
  simp only [map_smul] at ht
  exact ht

set_option maxRecDepth 4096 in
lemma kernel_dot {U : V} {a : Tri} (hd : finrank ℝ U = 3) (ha : NormalBasis U a)
    {x : OMA.EmbeddedFilling.X} (hx : x ∈ U) (y : OMA.EmbeddedFilling.X) : ∑ i, ⟪a i,x⟫ * ⟪a i,y⟫ = ⟪x,y⟫ := by
  conv_rhs => rw [← expansion hd ha hx]
  simp [sum_inner,real_inner_smul_left]

def coefficients (a b : Tri) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun k l => ⟪a k,b l⟫

set_option maxRecDepth 4096 in
lemma volume_change {U : V} {a b : Tri} (hd : finrank ℝ U = 3) (ha : NormalBasis U a)
    (hb : ∀ i, b i ∈ U) (t : Tri) :
    three t b = three t a * (coefficients a b).det := by
  obtain ⟨e,he⟩ := basis_rep hd ha
  let v : Fin 3 → U := fun i => ⟨_,hb i⟩
  let p := (three t).compLinearMap U.subtype
  have hm := congrArg (fun g : AlternatingMap ℝ U ℝ (Fin 3) => g v) (p.eq_smul_basis_det e.toBasis)
  have hx : e.toBasis.toMatrix v = coefficients a b := by
    ext i j
    rw [Basis.toMatrix_apply,e.coe_toBasis_repr_apply,e.repr_apply_apply]
    change ⟪(e i).val,b j⟫ = ⟪a i,b j⟫
    rw [he]
  have h₁ : (fun i => U.subtype (v i)) = b := rfl
  have h₂ : (fun i => U.subtype (e.toBasis i)) = a := funext he
  simpa only [p,AlternatingMap.compLinearMap_apply,AlternatingMap.smul_apply,
    smul_eq_mul,h₁,h₂,Basis.det_apply,hx] using hm

set_option maxRecDepth 4096 in
lemma same_volume {U : V} {a b : Tri} (hd : finrank ℝ U = 3) (ha : NormalBasis U a)
    (hb : NormalBasis U b) {t : Tri} (ht : 0 < three a t * three b t) :
    (coefficients a b).det = 1 := by
  have hm : (coefficients a b)ᵀ * coefficients a b = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact (kernel_dot hd ha (hb.2 i) (b j)).trans (orthonormal_iff_ite.mp hb.1 i j)
  have h := congrArg Matrix.det hm
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at h
  rw [commute_three a,commute_three b,neg_mul_neg,volume_change hd ha hb.2,
    ← mul_assoc] at ht
  have hp := pos_of_mul_pos_right ht (mul_self_nonneg _)
  nlinarith

def pureQ (x y z : ℝ) : ℍ := ⟨0,x,y,z⟩
@[simp] lemma pure_re (a b c : ℝ) : (pureQ a b c).re = 0 := rfl
@[simp] lemma pure_i (a b c : ℝ) : (pureQ a b c).imI = a := rfl
@[simp] lemma pure_j (a b c : ℝ) : (pureQ a b c).imJ = b := rfl
@[simp] lemma pure_k (a b c : ℝ) : (pureQ a b c).imK = c := rfl
@[simp] lemma j_re : j.re = 0 := rfl
@[simp] lemma j_i : j.imI = 0 := rfl
@[simp] lemma j_j : j.imJ = 1 := rfl
@[simp] lemma j_k : j.imK = 0 := rfl
def coords (a : Tri) (x : OMA.EmbeddedFilling.X) := pureQ ⟪a 0,x⟫ ⟪a 1,x⟫ ⟪a 2,x⟫

set_option maxRecDepth 4096 in
lemma coords_self (a : Tri) (h : Orthonormal ℝ a) :
    coords a (a 0) = i ∧ coords a (a 1) = j ∧ coords a (a 2) = i*j := by
  have ho := orthonormal_iff_ite.mp h
  simp only [coords,ho]
  norm_num
  exact ⟨rfl,rfl,by ext <;> simp [i]⟩

set_option maxRecDepth 4096 in
lemma coords_inner {U : V} {a : Tri} (hd : finrank ℝ U = 3) (ha : NormalBasis U a)
    {x : OMA.EmbeddedFilling.X} (hx : x ∈ U) (y : OMA.EmbeddedFilling.X) : ⟪coords a x,coords a y⟫ = ⟪x,y⟫ := by
  rw [← kernel_dot hd ha hx y, Fin.sum_univ_three,Quaternion.inner_def]
  simp [coords]

set_option maxRecDepth 4096 in
lemma coords_unit {U : V} {a b : Tri} (hd : finrank ℝ U = 3) (ha : NormalBasis U a)
    (hb : NormalBasis U b) (k : Fin 3) : ‖coords a (b k)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,← real_inner_self_eq_norm_sq,
    coords_inner hd ha (hb.2 k),real_inner_self_eq_norm_sq,hb.1.1]

set_option maxRecDepth 4096 in
lemma coords_square {U : V} {a b : Tri} (hd : finrank ℝ U = 3) (ha : NormalBasis U a)
    (hb : NormalBasis U b) (k : Fin 3) :
    coords a (b k) * coords a (b k) = -1 := by
  rw [← sq, (Quaternion.sq_eq_neg_normSq).mpr (show (coords a (b k)).re = 0 from rfl),
    Quaternion.normSq_eq_norm_mul_self,coords_unit hd ha hb,one_mul,Quaternion.coe_one]

set_option maxRecDepth 4096 in
lemma coords_mul {U : V} {a b : Tri} (hd : finrank ℝ U = 3) (ha : NormalBasis U a)
    (hb : NormalBasis U b) (hp : (coefficients a b).det = 1) :
    coords a (b 0) * coords a (b 1) = coords a (b 2) := by
  have he : ⟪coords a (b 0) * coords a (b 1),coords a (b 2)⟫ = (coefficients a b).det := by
    rw [Quaternion.inner_def,Matrix.det_fin_three]
    simp [coords,coefficients]
    ring
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real,he,hp,norm_mul,coords_unit hd ha hb,coords_unit hd ha hb,coords_unit hd ha hb]
  norm_num

set_option maxRecDepth 4096 in
lemma coords_expand {U : V} {a b : Tri} (hd : finrank ℝ U = 3) (ha : NormalBasis U a)
    (hb : NormalBasis U b) (x : OMA.EmbeddedFilling.X) :
    coords a x = ∑ k, ⟪b k,x⟫ • coords a (b k) := by
  have h : ∀ l, ⟪a l,x⟫ = ∑ k, ⟪b k,x⟫ * ⟪a l,b k⟫ := by
    intro l
    rw [← kernel_dot hd hb (ha.2 l) x]
    exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm (a l),mul_comm]
  rw [Fin.sum_univ_three]
  ext <;> simp only [coords,pure_re,pure_i,pure_j,pure_k,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add,
    Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul,
    Quaternion.re_add,Quaternion.re_smul,smul_eq_mul] <;>
    first | exact (h _).trans (Fin.sum_univ_three _) | ring


set_option maxRecDepth 4096 in
lemma jj : j*j = -1 := by ext <;> norm_num
set_option maxRecDepth 4096 in
lemma ij : i*j = -(j*i) := by ext <;> norm_num [i]

def align (A e t : ℍ) := t - A*t*e
def rotor (A B t : ℍ) := align B j (align A i t)

set_option maxRecDepth 4096 in
lemma align_eq {A e : ℍ} (hA : A*A = -1) (he : e*e = -1) (t : ℍ) :
    A * align A e t = align A e t * e := by
  unfold align
  rw [mul_sub,← mul_assoc A,← mul_assoc A A,hA,neg_one_mul,neg_mul,
    sub_mul,mul_assoc (A*t),he,mul_neg_one,sub_neg_eq_add,sub_neg_eq_add,add_comm]

set_option maxRecDepth 4096 in
lemma align_right {A e t : ℍ} : align A e (t*e) = align A e t * e := by
  unfold align
  rw [sub_mul,← mul_assoc A t e]

set_option maxRecDepth 4096 in
lemma align_ne {A e t : ℍ} (he : e*e = -1) (h : align A e t = 0) :
    A*t = -(t*e) := by
  have k := congrArg (· * e) (sub_eq_zero.mp h)
  simp only [mul_assoc (A*t),he,mul_neg_one] at k
  rw [k,neg_neg]

set_option maxRecDepth 4096 in
lemma rotor_exists (A B : ℍ) : ∃ t, rotor A B t ≠ 0 := by
  have hn : ∃ t, align A i t ≠ 0 := by
    by_contra! h
    have h1 := align_ne ii (h 1)
    have h2 := align_ne ii (h j)
    rw [mul_one,one_mul] at h1
    rw [h1,neg_mul,neg_inj] at h2
    exact nj h2
  obtain ⟨t,ht⟩ := hn
  by_contra! h
  have h1 := align_ne jj (h t)
  have h2 := align_ne jj (h (t*i))
  rw [align_right,← mul_assoc B,h1,neg_mul,neg_inj,mul_assoc,mul_assoc] at h2
  exact nj (mul_left_cancel₀ ht h2.symm)

set_option maxRecDepth 4096 in
lemma rotor_axes {A B : ℍ} (hA : A*A = -1) (hB : B*B = -1) (hc : A*B = -(B*A))
    (t : ℍ) : A * rotor A B t = rotor A B t * i ∧ B * rotor A B t = rotor A B t * j := by
  refine ⟨?_,align_eq hB jj _⟩
  let q := align A i t
  have hq : A*q = q*i := align_eq hA ii t
  change A * (q - B*q*j) = (q - B*q*j) * i
  rw [mul_sub,hq,← mul_assoc A,← mul_assoc A B,hc,neg_mul,neg_mul,
    mul_assoc B A q,hq,sub_mul]
  simp only [mul_assoc,ij,mul_neg,neg_neg]

set_option maxRecDepth 4096 in
lemma coords_anti {U : V} {a b : Tri} (hd : finrank ℝ U = 3) (ha : NormalBasis U a)
    (hb : NormalBasis U b) :
    coords a (b 0) * coords a (b 1) = -(coords a (b 1) * coords a (b 0)) := by
  have h := coords_inner hd ha (hb.2 0) (b 1)
  rw [orthonormal_iff_ite.mp hb.1, Quaternion.inner_def] at h
  simp [coords] at h
  ext <;> simp [coords] <;> linarith

def spinChange (a b : Tri) (t : ℍ) := rotor (coords a (b 0)) (coords a (b 1)) t

set_option maxRecDepth 4096 in
theorem spinChange_apply {U : V} {a b : Tri} (hd : finrank ℝ U = 3) (ha : NormalBasis U a)
    (hb : NormalBasis U b) (hp : (coefficients a b).det = 1) (t : ℍ) (v : OMA.EmbeddedFilling.X) :
    coords a v * spinChange a b t = spinChange a b t * coords b v := by
  let p := spinChange a b t
  have h : coords a (b 0) * p = p * i ∧ coords a (b 1) * p = p * j :=
    rotor_axes (coords_square hd ha hb _) (coords_square hd ha hb _) (coords_anti hd ha hb) t
  obtain ⟨h0,h1,h2⟩ := coords_self b hb.1
  have he : ∀ k, coords a (b k) * p = p * coords b (b k) := by
    intro k
    fin_cases k
    · change coords a (b 0) * p = p * coords b (b 0)
      rw [h0,h.1]
    · change coords a (b 1) * p = p * coords b (b 1)
      rw [h1,h.2]
    · change coords a (b 2) * p = p * coords b (b 2)
      rw [h2,← coords_mul hd ha hb hp,mul_assoc,h.2,← mul_assoc,h.1,mul_assoc]
  change coords a v * p = p * coords b v
  rw [coords_expand hd ha hb v,coords_expand hd hb hb v, Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [smul_mul_assoc,mul_smul_comm,he]

def pureL : (ℝ × ℝ × ℝ) →L[ℝ] ℍ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => pureQ u.1 u.2.1 u.2.2
      map_add' := by intros; ext <;> simp
      map_smul' := by intros; ext <;> simp }

set_option maxRecDepth 4096 in
lemma coords_smooth {a : OMA.EmbeddedFilling.X → Tri} {v : OMA.EmbeddedFilling.X → OMA.EmbeddedFilling.X} {x : OMA.EmbeddedFilling.X}
    (ha : ∀ k, ContDiffAt ℝ ∞ (fun y => a y k) x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y => coords (a y) (v y)) x :=
  pureL.contDiff.contDiffAt.comp x (((ha 0).inner ℝ hv).prodMk
    (((ha 1).inner ℝ hv).prodMk ((ha 2).inner ℝ hv)))

set_option maxRecDepth 4096 in
lemma spinChange_smooth {a b : OMA.EmbeddedFilling.X → Tri} {x : OMA.EmbeddedFilling.X}
    (ha : ∀ k, ContDiffAt ℝ ∞ (fun y => a y k) x)
    (hb : ∀ k, ContDiffAt ℝ ∞ (fun y => b y k) x) (t : ℍ) :
    ContDiffAt ℝ ∞ (fun y => spinChange (a y) (b y) t) x := by
  have h := coords_smooth ha (hb 0)
  have h' := coords_smooth ha (hb 1)
  unfold spinChange rotor align
  fun_prop

end OMA.Hopf
end
open OMA.S_mo_480802 Manifold Metric Filter Set Topology
open scoped Quaternion RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace OMA.EmbeddedFilling
open OMA.Hopf
namespace Nearest

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Space 3) M]
    {f : M → X} (N : Nearest (range f)) {formsM : M → AmbientForm 3}
    (hf : IsSmoothEmbedding (𝓡 3) (𝓡 6) ∞ f)
    (ho : Orients (fun x => mfderiv (𝓡 3) (𝓡 6) f x) formsM)

def adapted (vol : M → AmbientForm 3) (a : X → Tri) (y : X) :=
  NormalBasis (N.tangentSpace (N.p y))ᗮ (a y) ∧
  (∀ k, ContDiffAt ℝ ∞ (fun z => a z k) y) ∧
  ∀ m, N.p y = f m → positiveNormal (N.tangentSpace (f m)) (vol m) (a y)

include hf ho in
lemma rotation {a b : X → Tri} {x : X}
    (ha : ∀ᶠ y in 𝓝 x, N.adapted formsM a y)
    (hb : ∀ᶠ y in 𝓝 x, N.adapted formsM b y) :
    ∃ p : X → ℍ, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ p y ∧ p y ≠ 0 ∧
      ∀ u, coords (a y) u * p y = p y * coords (b y) u := by
  obtain ⟨t,ht⟩ := rotor_exists (coords (a x) (b x 0)) (coords (a x) (b x 1))
  let p := fun y => spinChange (a y) (b y) t
  have hp : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ p y := by
    filter_upwards [ha,hb] with y h k
    exact spinChange_smooth h.2.1 k.2.1 t
  have hn : ∀ᶠ y in 𝓝 x, p y ≠ 0 := hp.self_of_nhds.continuousAt.eventually_ne ht
  refine ⟨p,?_⟩
  filter_upwards [ha,hb,hp,hn] with y h k h' k'
  have hd := N.orth_dimension hf ho (N.mem y)
  refine ⟨h',k',spinChange_apply hd h.1 k.1 (same_volume hd h.1 k.1 (t := ?_) ?_) t⟩
  · exact tangent f (Classical.choose (N.mem y))
  let m := Classical.choose (N.mem y)
  have hm : N.p y = f m := (Classical.choose_spec (N.mem y)).symm
  have hh := h.2.2 m hm
  have hk := k.2.2 m hm
  let L : Space 3 →L[ℝ] X := mfderiv (𝓡 3) (𝓡 6) f m
  rw [N.tangent_range hf ho m] at hh hk
  have he : ∀ l, tangent f m l ∈ L.range := fun l => ⟨std 3 l,rfl⟩
  have hv : formsM m (tangent f m) ≠ 0 := ho.2 m _ (std 3).linearIndependent
  have hu := mul_pos_of_neg_of_neg (positiveNormal.all (L := L) hh _ he hv)
    (positiveNormal.all (L := L) hk _ he hv)
  rw [mul_mul_mul_comm] at hu
  exact pos_of_mul_pos_left hu (mul_self_nonneg _)

variable {r : ℝ}

structure Patch (vol : M → AmbientForm 3) (r : ℝ) (x : X) where
  U : Set X
  op : IsOpen U
  nh : U ∈ 𝓝 x
  a : X → Tri
  v : X → ℍ
  pure : ∀ y ∈ U, (v y).re = 0
  nz : ∀ y ∈ U, y ∉ range f → v y ≠ 0
  smooth : ∀ y ∈ U, ContDiffAt ℝ ∞ v y
  chart : ∀ y ∈ U, y ∈ range f → ∀ᶠ z in 𝓝 y,
    N.adapted vol a z ∧ v z = coords (a z) (z - N.p z)
  outer : ∀ y ∈ U, y ∈ sphere (0:X) r → ∀ᶠ z in 𝓝 y, v z = i
  far : x ∉ range f → ∀ y ∈ U, v y = i

include hf ho in
lemma patch (hop : IsOpen (range f)ᶜ) (hs : range f ⊆ ball (0:X) r)
    (x : X) : Nonempty (N.Patch formsM r x) := by
  by_cases hx : x ∈ range f
  · obtain ⟨a,ha⟩ := N.positive_frame hf ho hx
    obtain ⟨U,hU,hu,hn⟩ := _root_.mem_nhds_iff.mp
      (ha.and ((N.smooth_of_embedding hf hx).and (isOpen_ball.eventually_mem (hs hx))))
    refine ⟨⟨U,hu,hu.mem_nhds hn,a,fun y => coords (a y) (y-N.p y),fun _ _ => rfl,
      ?_,?_,?_,?_,fun h => False.elim (h hx)⟩⟩
    · intro y hy h he
      have hd := N.orth_dimension hf ho (N.mem y)
      have hi := coords_inner hd (hU hy).1.1 (N.displacement hf y) (y-N.p y)
      rw [he,inner_zero_left] at hi
      exact h ((sub_eq_zero.mp (inner_self_eq_zero.mp hi.symm)).symm ▸ N.mem y)
    · intro y hy
      exact coords_smooth (hU hy).1.2.1 (contDiffAt_id.sub (hU hy).2.1)
    · intro y hy _
      filter_upwards [hu.mem_nhds hy] with z hz
      exact ⟨(hU hz).1,rfl⟩
    · intro y hy h
      exact False.elim ((mem_ball.mp (hU hy).2.2).ne (mem_sphere.mp h))
  exact ⟨⟨_,hop,hop.mem_nhds hx,fun _ _ => 0,fun _ => i,fun _ _ => rfl,
    fun _ _ _ h => nj (by rw [h,zero_mul,mul_zero]),fun _ _ => contDiffAt_const,
    fun _ h h' => False.elim (h h'),fun _ _ _ => Eventually.of_forall fun _ => rfl,
    fun _ _ _ => rfl⟩⟩


include hf ho in
theorem tubes (hop : IsOpen (range f)ᶜ) (hs : range f ⊆ ball (0:X) r) :
    ∃ T : Tubes (range f)ᶜ r, ∀ a x, x ∈ T.U a → x ∈ range f →
      ∃ b : X → Tri, ∀ᶠ z in 𝓝 x, N.adapted formsM b z ∧
        T.v a z = coords (b z) (z-N.p z) := by
  let P := fun x => Classical.choice (N.patch hf ho hop hs x)
  have hh : ∀ {x}, x ∈ sphere (0:X) r → x ∈ (range f)ᶜ := fun h e =>
    (mem_ball.mp (hs e)).ne (mem_sphere.mp h)
  refine ⟨⟨hop,fun x => (P x).U,fun x => (P x).nh,fun x => (P x).op,
    fun x => (P x).v,fun x => (P x).pure,fun x => (P x).nz,fun x => (P x).smooth,
    fun x y => coords ((P x).a y),?_,?_,fun x hx a ha => (P a).outer x ha hx,?_⟩,
    fun a x ha hx => ⟨_,(P a).chart x ha hx⟩⟩
  · intro a x ha hx
    filter_upwards [(P a).chart x ha (not_not.mp hx)] with y hy
    have hv := coords_self _ hy.1.1.1
    exact ⟨⟨_,hv.1⟩,⟨_,hv.2.1⟩⟩
  · intro a b x ha hb hx
    have h := (P a).chart x ha (not_not.mp hx)
    have k := (P b).chart x hb (not_not.mp hx)
    obtain ⟨p,hp⟩ := N.rotation hf ho (h.mono fun _ e => e.1) (k.mono fun _ e => e.1)
    refine ⟨p,?_⟩
    filter_upwards [hp,h,k] with y hy hz hw
    exact ⟨hy.1,hy.2.1,hy.2.2,by rw [hz.2,hw.2]; exact hy.2.2 _⟩
  · intro x hx
    filter_upwards [hop.mem_nhds (hh hx)] with a ha
    exact ⟨ha,(P a).far ha⟩

end Nearest
end OMA.EmbeddedFilling
end
open OMA.S_mo_480802 OMA.Descent Set Filter Topology Metric
open scoped Quaternion ContDiff
noncomputable section
namespace OMA.Hopf

def embedC : ℂ →L[ℝ] ℍ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => (z : ℍ)
      map_add' := by intro z w; rw [Quaternion.coeComplex_add]
      map_smul' := by intro t z; ext <;> simp }

lemma scalar_smooth {g : Gauge} {x : X} (h : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => scalar (g y)) x :=
  embedC.contDiff.contDiffAt.comp x h.cexp

lemma pr_right (q : ℍ) (z : ℂ) : pr (q * (z : ℍ)) = pr q * z := by
  apply Complex.ext <;> simp

lemma eval_trans {a b r : ℍ} {d : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hr : r * b = a * scalar d) (w : ℍ) :
    eval a (r*w) = Complex.exp d * eval b w := by
  have h : a⁻¹ * r = scalar d * b⁻¹ := by
    apply mul_right_cancel₀ hb
    rw [mul_assoc,hr,inv_mul_cancel_left₀ ha,inv_mul_cancel_right₀ hb]
  unfold eval
  rw [← mul_assoc,h,mul_assoc,scalar,pr_mul]

lemma eval_right (q b : ℍ) (d : ℂ) :
    eval q (b * scalar d) = eval q b * Complex.exp d := by
  unfold eval scalar
  rw [← mul_assoc,pr_right]

def test (q : ℍ) (a : ℂ) : ℍ →L[ℝ] ℂ := Complex.exp (-a) •
  (pr.comp (ContinuousLinearMap.mul ℝ ℍ q⁻¹))

lemma test_apply (q : ℍ) (a : ℂ) (b : ℍ) : test q a b = Complex.exp (-a) * eval q b := rfl

lemma test_change {a b r : ℍ} {d u v g : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hr : r * b = a * scalar d)
    (he : Complex.exp (d - (u-v) - g) = 1) (w : ℍ) :
    test a u (r * w * scalar (-g)) = test b v w := by
  rw [test_apply,test_apply,eval_right,eval_trans ha hb hr]
  have h : Complex.exp (-u) * Complex.exp d * Complex.exp (-g) = Complex.exp (-v) := by
    rw [← Complex.exp_add,← Complex.exp_add,
      show -u+d + -g = d-(u-v)-g + -v by ring,Complex.exp_add,he,one_mul]
  rw [← h]
  ring

namespace Tubes
variable {D : Set X} {r : ℝ} {T : Tubes D r}

abbrev Triv (T : Tubes D r) := T.models.changes.System r

def testAt (T : Tubes D r) (A : T.Triv) (a x : X) := test (T.q a x) (A.a a x)

theorem transport (A : T.Triv) {x a b : X} (ha : x ∈ A.V a) (hb : x ∈ A.V b) :
    ∃ (p : QField) (g : Gauge), ∀ᶠ y in 𝓝 x,
      ContDiffAt ℝ ∞ p y ∧ ContDiffAt ℝ ∞ g y ∧
      (y ∈ D → ∀ w, T.testAt A a y (p y * w * scalar (g y)) = T.testAt A b y w) := by
  obtain ⟨d,⟨_,_,p,hp⟩,g,hg⟩ := A.trans x a b ha hb
  refine ⟨p,-g,?_⟩
  filter_upwards [hp,hg,(A.op a).mem_nhds ha,(A.op b).mem_nhds hb] with y h k h1 h2
  refine ⟨h.1,k.1.neg,fun hy w => ?_⟩
  exact test_change (T.good (A.sub a h1) hy).1 (T.good (A.sub b h2) hy).1
    (h.2.2.2 hy) (k.2 hy) w

def Rep (T : Tubes D r) (A : T.Triv) (s : Gauge) (x : X) :=
  ∃ (a : X) (b : QField), x ∈ A.V a ∧
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ b y ∧ (y ∈ D → s y = T.testAt A a y (b y))

theorem rep_in {A : T.Triv} {s : Gauge} {x a : X} (h : T.Rep A s x) (ha : x ∈ A.V a) :
    ∃ b : QField, ∀ᶠ y in 𝓝 x,
      ContDiffAt ℝ ∞ b y ∧ (y ∈ D → s y = T.testAt A a y (b y)) := by
  obtain ⟨j,c,hj,hc⟩ := h
  obtain ⟨p,g,hp⟩ := transport A ha hj
  refine ⟨fun y => p y * c y * scalar (g y),?_⟩
  filter_upwards [hc,hp] with y h k
  exact ⟨(k.1.mul h.1).mul (scalar_smooth k.2.1),fun hy => (h.2 hy).trans (k.2.2 hy _).symm⟩

lemma outer_rep (A : T.Triv) {x : X} (hx : x ∈ sphere (0:X) r) : T.Rep A 1 x := by
  have ha := A.self x (sphere_subset_closedBall hx)
  obtain ⟨g,hg⟩ := A.outer x hx x ha
  refine ⟨x,fun y => spin i * scalar (g y),ha,?_⟩
  filter_upwards [hg,T.outer x hx x (A.sub x ha),(A.op x).mem_nhds ha] with y h k hy
  refine ⟨contDiffAt_const.mul (scalar_smooth h.1),fun hd => ?_⟩
  have he := (T.good (A.sub x hy) hd).1
  have hq : T.q x y = spin i := congrArg spin k
  rw [← hq,testAt,test_apply,eval_right,eval,inv_mul_cancel₀ he,show pr 1 = 1 from rfl,
    one_mul,← Complex.exp_add,show -(A.a x y) + g y = -(A.a x y - g y) by ring,
    Complex.exp_neg,h.2 hd,inv_one]
  rfl


open scoped Manifold in
theorem initial (A : T.Triv) : ∃ s : Gauge, (∀ x ∈ sphere (0:X) r, s x = 1) ∧
    ∀ x ∈ closedBall (0:X) r, T.Rep A s x := by
  let U := interior {x | T.Rep A 1 x}
  have h : sphere (0:X) r ⊆ U := by
    intro x hx
    obtain ⟨a,b,ha,hb⟩ := outer_rep A hx
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [(A.op a).mem_nhds ha,eventually_eventually_nhds.mpr hb] with y hy hz
    exact ⟨a,b,hy,hz⟩
  obtain ⟨u,h0,h1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤)
    (𝓘(ℝ,X)) (show IsClosed Uᶜ from isOpen_interior.isClosed_compl) isClosed_sphere
    (disjoint_left.mpr fun x hx hx' => hx (h hx'))
  have hu : ContDiff ℝ ∞ (u : X → ℝ) := u.contMDiff.contDiff
  refine ⟨fun y => u y • (1:ℂ),fun x hx => by simp only [h1.self_of_nhdsSet x hx,one_smul],?_⟩
  intro x hx
  by_cases hm : x ∈ U
  · obtain ⟨a,b,ha,hb⟩ := show T.Rep A 1 x from
      interior_subset (s := {x | T.Rep A 1 x}) hm
    refine ⟨a,fun y => u y • b y,ha,?_⟩
    filter_upwards [hb] with y hy
    exact ⟨hu.contDiffAt.smul hy.1,fun hd => by rw [map_smul,← hy.2 hd]; rfl⟩
  · refine ⟨x,fun _ => 0,A.self x hx,?_⟩
    have he : ∀ᶠ y in 𝓝 x, u y = 0 := h0.filter_mono (nhds_le_nhdsSet hm)
    filter_upwards [he] with y hy
    exact ⟨contDiffAt_const,fun _ => by rw [hy,zero_smul,map_zero]⟩

end Tubes
end OMA.Hopf
end
open OMA.S_mo_480802 OMA.Descent Set Filter Topology Metric Function Module
open scoped Quaternion ContDiff
noncomputable section
namespace OMA.Hopf
namespace Tubes
variable {D : Set X} {r : ℝ} {T : Tubes D r}

structure Cover (A : T.Triv) (ι : Type) where
  a : ι → X
  u : ι → X → ℝ
  sub : ∀ l, tsupport (u l) ⊆ A.V (a l)
  sm : ∀ l, ContDiff ℝ ∞ (u l)
  cover : ∀ x ∈ closedBall (0:X) r, ∃ l, u l x ≠ 0

theorem finite_cover (A : T.Triv) (hr : 0 < r) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι), Nonempty (Cover A ι) := by
  classical
  let K := closedBall (0:X) r
  have hu : ∀ x : K, ∃ u : X → ℝ, tsupport u ⊆ A.V x ∧
      ContDiff ℝ ∞ u ∧ u x = 1 := by
    intro x
    obtain ⟨u,h,_,hs,_,he⟩ := exists_contDiff_tsupport_subset (n := ⊤)
      ((A.op x).mem_nhds (A.self x x.property))
    exact ⟨u,h,hs,he⟩
  choose u hs hd he using hu
  obtain ⟨s,h⟩ := (isCompact_closedBall (0:X) r).elim_finite_subcover
    (fun x : K => support (u x)) (fun x => (hd x).continuous.isOpen_support)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,show u ⟨x,hx⟩ x ≠ 0 by rw [he]; norm_num⟩)
  have hk : ∀ x ∈ K, ∃ l : s, u l.val x ≠ 0 := by
    intro x hx
    obtain ⟨l,hl,hx'⟩ := mem_iUnion₂.mp (h hx)
    exact ⟨⟨l,hl⟩,hx'⟩
  obtain ⟨l,_⟩ := hk 0 (mem_closedBall_self hr.le)
  exact ⟨s,inferInstance,⟨l⟩,⟨⟨fun l => l.val.val,fun l => u l.val,fun l => hs _,
    fun l => hd _,hk⟩⟩⟩

def weight (r : ℝ) (x : X) : ℝ := r^2 - ‖x‖^2

lemma weight_pos {x : X} (hx : x ∈ ball (0:X) r) : 0 < weight r x := by
  have ht := mem_ball_zero_iff.mp hx
  exact sub_pos.mpr (pow_lt_pow_left₀ ht (norm_nonneg _) (by decide))

variable {A : T.Triv} {ι : Type} [Fintype ι] (C : Cover A ι)

abbrev Coeff (ι : Type) := ι → ℍ

def values (s : Gauge) (x : X) (p : Coeff ι) : ℂ :=
  s x + ∑ l, T.testAt A (C.a l) x ((weight r x * C.u l x) • p l)

lemma values_sphere {x : X} (hx : x ∈ sphere (0:X) r) (s : Gauge) (p : Coeff ι) :
    values C s x p = s x := by
  simp [values,weight,mem_sphere_zero_iff_norm.mp hx]

def twist (u : ℝ) (p q : ℍ) : ℍ →L[ℝ] ℍ :=
  u • (((ContinuousLinearMap.mul ℝ ℍ).flip q).comp (ContinuousLinearMap.mul ℝ ℍ p))

lemma twist_smooth {x : X} {u : X → ℝ} {p q : QField}
    (hu : ContDiffAt ℝ ∞ u x) (hp : ContDiffAt ℝ ∞ p x) (hq : ContDiffAt ℝ ∞ q x) :
    ContDiffAt ℝ ∞ (fun y => twist (u y) (p y) (q y)) x :=
  hu.smul ((((ContinuousLinearMap.mul ℝ ℍ).flip.contDiff.contDiffAt).comp x hq).clm_comp
    ((ContinuousLinearMap.mul ℝ ℍ).contDiff.contDiffAt.comp x hp))

lemma summand {x a : X} (ha : x ∈ A.V a) (l : ι) :
    ∃ L : X → ℍ →L[ℝ] ℍ, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ L y ∧
      (y ∈ D → ∀ w, T.testAt A a y (L y w) =
        T.testAt A (C.a l) y ((weight r y * C.u l y) • w)) ∧
      (C.a l = a → ∀ w, L y w = (weight r y * C.u l y) • w) := by
  have hu : ContDiff ℝ ∞ (fun y => weight r y * C.u l y) :=
    (contDiff_const.sub (contDiff_norm_sq ℝ)).mul (C.sm l)
  by_cases he : C.a l = a
  · refine ⟨fun y => twist (weight r y * C.u l y) 1 1,?_⟩
    apply Eventually.of_forall
    intro y
    have e : ∀ w, twist (weight r y * C.u l y) 1 1 w = (weight r y * C.u l y) • w := by
      intro w
      change (weight r y * C.u l y) • ((1:ℍ)*w*1) = _
      rw [one_mul,mul_one]
    exact ⟨twist_smooth hu.contDiffAt contDiffAt_const contDiffAt_const,
      fun _ w => by rw [he,e],fun _ => e⟩
  by_cases hx : x ∈ tsupport (C.u l)
  · obtain ⟨p,g,hp⟩ := transport A ha (C.sub l hx)
    refine ⟨fun y => twist (weight r y * C.u l y) (p y) (scalar (g y)),?_⟩
    filter_upwards [hp] with y hy
    refine ⟨twist_smooth hu.contDiffAt hy.1 (scalar_smooth hy.2.1),fun hd w => ?_,
      fun e => False.elim (he e)⟩
    change T.testAt A a y ((weight r y * C.u l y) • (p y * w * scalar (g y))) = _
    rw [map_smul,hy.2.2 hd,map_smul]
  · refine ⟨fun _ => 0,?_⟩
    filter_upwards [isClosed_tsupport (C.u l) |>.isOpen_compl.mem_nhds hx] with y hy
    have hy' : C.u l y = 0 := notMem_support.mp (fun h => hy (subset_tsupport _ h))
    exact ⟨contDiffAt_const,fun _ w => by simp [hy'],fun e => False.elim (he e)⟩


theorem all_values {s : Gauge} {x : X} (hx : x ∈ closedBall (0:X) r) (hs : T.Rep A s x) :
    ∃ (a : X) (b : QField) (L : X → Coeff ι →L[ℝ] ℍ), ∀ᶠ y in 𝓝 x,
      y ∈ A.V a ∧ ContDiffAt ℝ ∞ b y ∧ ContDiffAt ℝ ∞ L y ∧ (y ∈ ball (0:X) r → Surjective (L y)) ∧
      (y ∈ D → ∀ p, values C s y p = T.testAt A a y (b y + L y p)) := by
  classical
  obtain ⟨j,hj⟩ := C.cover x hx
  have ha : x ∈ A.V (C.a j) := C.sub j (subset_tsupport _ (show x ∈ support (C.u j) from hj))
  obtain ⟨b,hb⟩ := rep_in hs ha
  choose g hg using summand C ha
  let proj : ι → Coeff ι →L[ℝ] ℍ := fun l => ContinuousLinearMap.proj l
  let L : X → Coeff ι →L[ℝ] ℍ := fun y => ∑ l, (g l y).comp (proj l)
  have he : ∀ y p, L y p = ∑ l, g l y (p l) := by
    intro y p
    unfold L
    rw [ContinuousLinearMap.sum_apply]
    rfl
  refine ⟨C.a j,b,L,?_⟩
  filter_upwards [eventually_all.mpr hg,hb,(A.op _).mem_nhds ha,
    (C.sm j).continuous.continuousAt.eventually_ne hj] with y h k h1 h3
  refine ⟨h1,k.1,ContDiffAt.sum fun l _ => (h l).1.clm_comp contDiffAt_const,?_,?_⟩
  · intro h2 q
    have hn := mul_ne_zero (weight_pos h2).ne' h3
    refine ⟨Pi.single j ((weight r y * C.u j y)⁻¹ • q),?_⟩
    rw [he,Finset.sum_eq_single j]
    · rw [Pi.single_eq_same,(h j).2.2 rfl,smul_inv_smul₀ hn]
    · intro l _ hl
      rw [Pi.single_eq_of_ne hl,map_zero]
    · simp
  · intro hd p
    rw [he,map_add,map_sum,values,k.2 hd]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun l _ => ((h l).2.1 hd _).symm)

theorem local_values {s : Gauge} {x : X} (hx : x ∈ ball (0:X) r) (hs : T.Rep A s x) :
    ∃ (a : X) (b : QField) (L : X → Coeff ι →L[ℝ] ℍ), ∀ᶠ y in 𝓝 x,
      y ∈ A.V a ∧ ContDiffAt ℝ ∞ b y ∧ ContDiffAt ℝ ∞ L y ∧ Surjective (L y) ∧
      (y ∈ D → ∀ p, values C s y p = T.testAt A a y (b y + L y p)) := by
  obtain ⟨a,b,L,h⟩ := all_values C (ball_subset_closedBall hx) hs
  refine ⟨a,b,L,?_⟩
  filter_upwards [h,isOpen_ball.mem_nhds hx] with y hy hz
  exact ⟨hy.1,hy.2.1,hy.2.2.1,hy.2.2.2.1 hz,hy.2.2.2.2⟩

end Tubes
end OMA.Hopf
end
open Filter Set Topology Module Function OMA.S_mo_480802
open scoped ContDiff ENNReal
noncomputable section
namespace OMA.RegularSection
open ContinuousLinearMap

variable {E F B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

abbrev Param (E B : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] := B × (E →L[ℝ] B)

def plug (x : E) : Param E B →L[ℝ] B :=
  fst ℝ _ _ + (apply ℝ B x).comp (snd ℝ _ _)

lemma plug_eq (x : E) (p : Param E B) : plug x p = p.1 + p.2 x := rfl

lemma plug_surj (x : E) : Surjective (plug (B := B) x) :=
  fun b => ⟨(b,0),by simp [plug_eq]⟩

def affine (f : E → F) (L : E → B →L[ℝ] F) (p : Param E B) (x : E) :=
  f x + L x (plug x p)

lemma affine_smooth {f : E → F} {L : E → B →L[ℝ] F} {x : E} (hf : ContDiffAt ℝ ∞ f x)
    (hl : ContDiffAt ℝ ∞ L x) (p : Param E B) : ContDiffAt ℝ ∞ (affine f L p) x :=
  hf.add (hl.clm_apply (contDiffAt_const.add p.2.contDiff.contDiffAt))

def jet (f : E → ℂ) (L : E → B →L[ℝ] ℂ) (z : E × Param E B) : Jet E :=
  (affine f L z.2 z.1, fderiv ℝ f z.1 +
    ((L z.1).comp z.2.2 + (fderiv ℝ L z.1).flip (plug z.1 z.2)))

lemma jet_deriv {f : E → ℂ} {L : E → B →L[ℝ] ℂ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hl : ContDiffAt ℝ ∞ L x) (p : Param E B) :
    HasFDerivAt (affine f L p) (jet f L (x,p)).2 x :=
  (hf.differentiableAt (by simp)).hasFDerivAt.add
    ((hl.differentiableAt (by simp)).hasFDerivAt.clm_apply
      (p.2.hasFDerivAt.const_add p.1))

lemma jet_smooth {f : E → ℂ} {L : E → B →L[ℝ] ℂ} {z : E × Param E B}
    (hf : ContDiffAt ℝ ∞ f z.1) (hl : ContDiffAt ℝ ∞ L z.1) :
    ContDiffAt ℝ 1 (jet f L) z := by
  have h : ContDiffAt ℝ 1 (fun y : E × Param E B => plug y.1 y.2) z :=
    contDiffAt_snd.fst.add (contDiffAt_snd.snd.clm_apply contDiffAt_fst)
  have h1 : ContDiffAt ℝ 1 (fun y : E × Param E B => L y.1) z :=
    (hl.of_le (by simp)).comp z contDiffAt_fst
  have hv : ContDiff ℝ 1 (fun t : E →L[ℝ] B →L[ℝ] ℂ => t.flip) :=
    LinearIsometryEquiv.contDiff (𝕜 := ℝ) (E := E →L[ℝ] B →L[ℝ] ℂ)
      (F := B →L[ℝ] E →L[ℝ] ℂ) (flipₗᵢ ℝ E B ℂ)
  have h2 : ContDiffAt ℝ 1 (fun y : E × Param E B => (fderiv ℝ L y.1).flip) z :=
    hv.contDiffAt.comp z
      ((hl.fderiv_right (m := ∞) (by simp) |>.of_le (m := 1) (by simp)).comp z contDiffAt_fst)
  exact (((hf.of_le (by simp)).comp z contDiffAt_fst).add (h1.clm_apply h)).prodMk
    (((hf.fderiv_right (m := ∞) (by simp) |>.of_le (m := 1) (by simp)).comp z contDiffAt_fst).add
      ((h1.clm_comp contDiffAt_snd.snd).add (h2.clm_apply h)))

lemma jet_full {f : E → ℂ} {L : E → B →L[ℝ] ℂ} {x : E} (h : Surjective (L x)) :
    ∃ R : Param E B →L[ℝ] Jet E, Surjective R ∧
      ∀ p, jet f L (x,p) = jet f L (x,0) + R p := by
  let D := (fderiv ℝ L x).flip
  let R := ((L x).comp (plug x)).prod (((compL ℝ E B ℂ (L x)).comp (snd ℝ B (E →L[ℝ] B))) +
    D.comp (plug x))
  refine ⟨R,?_,?_⟩
  · obtain ⟨s,hs⟩ := HasRightInverse.of_surjective_of_finiteDimensional h
    rintro ⟨u,v⟩
    let W := s.comp (v - D (s u))
    let p : Param E B := (s u - W x,W)
    have he : plug x p = s u := sub_add_cancel _ _
    refine ⟨p,?_⟩
    change (L x (plug x p), (L x).comp W + D (plug x p)) = (u,v)
    rw [he,hs]
    congr 1
    apply ContinuousLinearMap.ext
    intro y
    change L x (s ((v - D (s u)) y)) + D (s u) y = v y
    rw [hs,sub_apply,sub_add_cancel]
  · intro p
    apply Prod.ext
    · change f x + L x (plug x p) = f x + L x (plug x 0) + L x (plug x p)
      rw [map_zero,map_zero,add_zero]
    · change fderiv ℝ f x + ((L x).comp p.2 + D (plug x p)) =
        fderiv ℝ f x + ((L x).comp 0 + D (plug x 0)) + ((L x).comp p.2 + D (plug x p))
      rw [map_zero,map_zero,ContinuousLinearMap.comp_zero,zero_add,add_zero]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ B]

theorem singular_dim (U : Set E) (f : E → ℂ) (L : E → B →L[ℝ] ℂ)
    (h : ∀ x ∈ U, ContDiffAt ℝ ∞ f x ∧ ContDiffAt ℝ ∞ L x ∧ Surjective (L x)) :
    dimH (sing U (jet f L)) ≤ ↑(finrank ℝ (Param E B) - 1) :=
  jet_exception U _ (fun _ hx => jet_smooth (h _ hx).1 (h _ hx).2.1)
    (fun _ hx => jet_full (h _ hx).2.2)

theorem local_exceptions (S : Set E) (good : E → B → Prop)
    (h : ∀ x ∈ S, ∃ D : Set B, dimH D ≤ ↑(finrank ℝ B - 1) ∧
       ∀ᶠ y in 𝓝[S] x, ∀ p ∉ D, good y p) :
    dimH {p | ¬ ∀ x ∈ S, good x p} ≤ ↑(finrank ℝ B - 1) := by
  classical
  choose! U hu hv using h
  let W := fun x => {y | ∀ p ∉ U x, good y p}
  obtain ⟨t,ht,hc,ht'⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := W) (s := S) hv
  letI : Countable t := hc.to_subtype
  have hn : {p | ¬ ∀ x ∈ S, good x p} ⊆ ⋃ i : t, U i := by
    intro p hp
    by_contra he
    apply hp
    intro x hx
    obtain ⟨i,hi,hm⟩ := mem_iUnion₂.mp (ht' hx)
    exact hm p (fun h => he (mem_iUnion.mpr ⟨⟨i,hi⟩,h⟩))
  apply (dimH_mono hn).trans
  rw [dimH_iUnion]
  exact iSup_le fun i => hu i (ht i.property)

end OMA.RegularSection
end
open OMA.S_mo_480802 OMA.Descent Set Filter Topology Metric Function Module
open scoped Quaternion ContDiff
noncomputable section
namespace OMA.Hopf

def evaluate (q : ℍ) : ℍ →L[ℝ] ℂ := pr.comp (ContinuousLinearMap.mul ℝ ℍ q⁻¹)
lemma evaluate_apply (q b : ℍ) : evaluate q b = eval q b := rfl
lemma evaluate_onto {q : ℍ} (h : q ≠ 0) : Surjective (evaluate q) := by
  intro z
  exact ⟨q * (z : ℍ),by rw [evaluate_apply,eval,inv_mul_cancel_left₀ h,pr_complex]⟩

lemma evaluate_smooth {q : QField} {x : X} (h : ContDiffAt ℝ ∞ q x) (hn : q x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => evaluate (q y)) x :=
  contDiffAt_const.clm_comp ((ContinuousLinearMap.mul ℝ ℍ).contDiff.contDiffAt.comp x
    (smooth_inv h hn))

namespace Tubes

variable {D : Set X} {r : ℝ} {T : Tubes D r} {A : T.Triv}

def View (A : T.Triv) (a x : X) (q : QField) (w : Gauge) :=
  ∀ᶠ y in 𝓝 x, y ∈ D ∧ y ∈ A.V a ∧ ContDiffAt ℝ ∞ q y ∧ Lift (T.v a y) (q y) ∧
    w y ≠ 0 ∧ ∀ b, w y * T.testAt A a y b = evaluate (q y) b

theorem view_exists {a x : X} (ha : x ∈ A.V a) (hx : x ∈ D) :
    ∃ q w, View A a x q w := by
  obtain ⟨q,c,hq⟩ := T.local_spin (A.sub a ha) hx
  refine ⟨q,fun y => Complex.exp (A.a a y - c y),?_⟩
  filter_upwards [(A.op _).mem_nhds ha,T.exterior.mem_nhds hx,hq] with y hy hd h
  have he := T.good (A.sub a hy) hd
  refine ⟨hd,hy,h.1,⟨h.2.1,?_⟩,Complex.exp_ne_zero _,fun b => ?_⟩
  · rw [h.2.2,← mul_assoc,he.2,smul_mul_assoc,mul_assoc,mul_assoc,scalar,i,
      ← Quaternion.coeComplex_mul,← Quaternion.coeComplex_mul,mul_comm Complex.I]
  · have hc : scalar (c y) = (T.q a y)⁻¹ * q y := by rw [h.2.2,inv_mul_cancel_left₀ he.1]
    rw [testAt,test_apply,eval_change (Complex.exp (c y)) hc h.2.1,← mul_assoc,
      ← mul_assoc,← Complex.exp_add,← Complex.exp_add,
      show A.a a y - c y + -A.a a y + c y = 0 by abel,Complex.exp_zero,one_mul]
    rfl

lemma View.regularize {x a : X} {q : QField} {w s : Gauge} (h : View A a x q w)
    (hs : T.Rep A s x) : ContDiffAt ℝ ∞ (w*s) x := by
  obtain ⟨b,hb⟩ := rep_in hs h.self_of_nhds.2.1
  have he : w*s =ᶠ[𝓝 x] fun y => evaluate (q y) (b y) := by
    filter_upwards [h,hb] with y hy hz
    rw [Pi.mul_apply,hz.2 hy.1,hy.2.2.2.2.2]
  exact ((evaluate_smooth h.self_of_nhds.2.2.1 h.self_of_nhds.2.2.2.1.1).clm_apply
    hb.self_of_nhds.1).congr_of_eventuallyEq he

lemma View.invRep {x a : X} {q : QField} {w : Gauge} (h : View A a x q w) :
    T.Rep A w⁻¹ x := by
  refine ⟨a,q,h.self_of_nhds.2.1,?_⟩
  filter_upwards [h] with y hy
  refine ⟨hy.2.2.1,fun _ => ?_⟩
  apply mul_left_cancel₀ hy.2.2.2.2.1
  rw [Pi.inv_apply,mul_inv_cancel₀ hy.2.2.2.2.1,hy.2.2.2.2.2,evaluate_apply,eval,
    inv_mul_cancel₀ hy.2.2.2.1.1]
  rfl

def InteriorOK (A : T.Triv) (s : Gauge) (x : X) :=
  ∃ a q w, View A a x q w ∧
    (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (w*s) y) ∧
    (s x = 0 → Surjective (fderiv ℝ (w*s) x))

def BoundaryOK (A : T.Triv) (s : Gauge) (x : X) :=
  ∃ (a : X) (b : QField), x ∈ A.V a ∧ b x ≠ (0:ℍ) ∧
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ b y ∧ (y ∈ D → s y = T.testAt A a y (b y))

end Tubes
end OMA.Hopf
end
open OMA.S_mo_480802 OMA.Descent OMA.RegularSection Set Filter Topology Metric Function Module
open scoped Quaternion ContDiff ENNReal Manifold
noncomputable section
namespace OMA.Hopf.Tubes

variable {D : Set X} {r : ℝ} {T : Tubes D r} {A : T.Triv} {ι : Type} [Fintype ι]
  (C : Cover A ι) {s : Gauge}

abbrev Params (ι : Type) [Fintype ι] := Param X (Coeff ι)
def perturb (s : Gauge) (p : Params ι) : Gauge := fun x => values C s x (plug x p)

theorem interior_exceptions (hs : ∀ x ∈ closedBall (0:X) r, T.Rep A s x) :
    dimH {p : Params ι | ¬ ∀ x ∈ ball (0:X) r ∩ D, InteriorOK A (perturb C s p) x}
      ≤ ↑(finrank ℝ (Params ι) - 1) := by
  apply local_exceptions
  rintro x ⟨hx,hD⟩
  obtain ⟨a,b,L,h⟩ := local_values C hx (hs x (ball_subset_closedBall hx))
  obtain ⟨q,w,hq⟩ := view_exists (A := A) h.self_of_nhds.1 hD
  let f := fun y => evaluate (q y) (b y)
  let G := fun y => (evaluate (q y)).comp (L y)
  have hv : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y ∧ ContDiffAt ℝ ∞ G y ∧
      Surjective (G y) ∧ ∀ p, (w * perturb C s p) y = affine f G p y := by
    filter_upwards [h,hq] with y hy hz
    have he := evaluate_smooth hz.2.2.1 hz.2.2.2.1.1
    refine ⟨he.clm_apply hy.2.1,he.clm_comp hy.2.2.1,
      (evaluate_onto hz.2.2.2.1.1).comp hy.2.2.2.1,fun p => ?_⟩
    rw [Pi.mul_apply,perturb,hy.2.2.2.2 hz.1,hz.2.2.2.2.2,map_add]
    rfl
  obtain ⟨U,hU,hu,hx'⟩ := _root_.mem_nhds_iff.mp hv
  refine ⟨sing U (jet f G),singular_dim U f G (fun y hy =>
    ⟨(hU hy).1,(hU hy).2.1,(hU hy).2.2.1⟩),?_⟩
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [hu.mem_nhds hx',eventually_eventually_nhds.mpr hq] with y hy hy' p hp
  have he : w * perturb C s p =ᶠ[𝓝 y] affine f G p :=
    (hu.eventually_mem hy).mono fun z hz => (hU hz).2.2.2 p
  refine ⟨a,q,w,hy',?_,fun hy0 => ?_⟩
  · filter_upwards [hu.mem_nhds hy,eventually_eventually_nhds.mpr he] with z hz hz'
    exact (affine_smooth (hU hz).1 (hU hz).2.1 p).congr_of_eventuallyEq hz'
  · rw [he.fderiv_eq,(jet_deriv (hU hy).1 (hU hy).2.1 p).fderiv]
    by_contra hn
    refine hp ⟨y,hy,?_,hn⟩
    change affine f G p y = 0
    rw [← he.self_of_nhds,Pi.mul_apply,hy0,mul_zero]

lemma immersed_patch {M : Type} [TopologicalSpace M] [ChartedSpace (Space 3) M]
    {f : M → X} (hf : Manifold.IsSmoothEmbedding (𝓡 3) (𝓡 6) ∞ f)
    {x : X} (hx : x ∈ range f) {U : Set X} (hu : U ∈ 𝓝 x) :
    ∃ (v : Space 3 → X) (W : Set (Space 3)),
      (∀ z ∈ W, ContDiffAt ℝ ∞ v z ∧ v z ∈ U) ∧ v '' W ∈ 𝓝[range f] x := by
  obtain ⟨m,rfl⟩ := hx
  obtain ⟨G,B,hG,hs,he⟩ := EmbeddedFilling.local_model f hf m
  obtain ⟨u,hu',hl,_⟩ := EmbeddedFilling.inverse_smooth hs hG
  let v : Space 3 → X := fun z => u (z,0)
  let W := {z | ContDiffAt ℝ ∞ v z ∧ v z ∈ U}
  refine ⟨v,W,fun _ h => h,?_⟩
  apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
  refine ⟨_,(he.and (hl.and ((hG.continuousAt.tendsto.eventually hu').and hu))),?_⟩
  rintro y ⟨⟨h1,h2,h3,h4⟩,hy⟩
  have h0 : ((G y).1,(0 : EmbeddedFilling.Normal)) = G y := Prod.ext rfl (h1.mp hy).symm
  have hd : ContDiffAt ℝ ∞ u ((G y).1,0) := by rw [h0]; exact h3
  have hv : v (G y).1 = y := by unfold v; rw [h0,h2]
  exact ⟨(G y).1,⟨hd.comp (f := fun w : Space 3 => (w,(0:EmbeddedFilling.Normal))) (G y).1 (contDiffAt_id.prodMk contDiffAt_const),hv.symm ▸ h4⟩,hv⟩

theorem boundary_dim {v : Space 3 → X} {U : Set (Space 3)}
    {b : QField} {L : X → Coeff ι →L[ℝ] ℍ}
    (h : ∀ z ∈ U, ContDiffAt ℝ ∞ v z ∧ ContDiffAt ℝ ∞ b (v z) ∧
      ContDiffAt ℝ ∞ L (v z) ∧ Surjective (L (v z))) :
    dimH {p : Params ι | ∃ z ∈ U, affine b L p (v z) = 0} ≤ ↑(finrank ℝ (Params ι) - 1) := by
  apply avoid_affine U (F := ℍ) (f := fun z : Space 3 × Params ι => affine b L z.2 (v z.1))
  · simp [Space,Quaternion.finrank_eq_four]
  · intro z hz
    obtain ⟨hv,hb,hL,_⟩ := h z.1 hz
    have hv' : ContDiffAt ℝ ∞ (fun y : Space 3 × Params ι => v y.1) z := hv.comp z contDiffAt_fst
    exact ((hb.comp z hv').add ((hL.comp z hv').clm_apply
      (contDiffAt_snd.fst.add (contDiffAt_snd.snd.clm_apply hv')))).of_le (by simp)
  · intro z hz
    refine ⟨(L (v z)).comp (plug (v z)),(h z hz).2.2.2.comp (plug_surj _),fun p => ?_⟩
    simp [affine]



theorem boundary_exceptions {M : Type} [TopologicalSpace M] [ChartedSpace (Space 3) M]
    {f : M → X} (hf : Manifold.IsSmoothEmbedding (𝓡 3) (𝓡 6) ∞ f)
    (hi : range f ⊆ ball (0:X) r) (hs : ∀ x ∈ closedBall (0:X) r, T.Rep A s x) :
    dimH {p : Params ι | ¬ ∀ x ∈ range f, BoundaryOK A (perturb C s p) x}
      ≤ ↑(finrank ℝ (Params ι) - 1) := by
  apply local_exceptions
  intro x hx
  obtain ⟨a,b,L,h⟩ := local_values C (hi hx) (hs x (ball_subset_closedBall (hi hx)))
  obtain ⟨U,hU,hu,hx'⟩ := _root_.mem_nhds_iff.mp h
  obtain ⟨v,W,hv,hw⟩ := immersed_patch hf hx (hu.mem_nhds hx')
  refine ⟨_,boundary_dim (v := v) (U := W) (b := b) (L := L) ?_,?_⟩
  · intro z hz
    have h' := hU (hv z hz).2
    exact ⟨(hv z hz).1,h'.2.1,h'.2.2.1,h'.2.2.2.1⟩
  filter_upwards [hw] with y hy p hp
  obtain ⟨z,hz,rfl⟩ := hy
  have h' := (hv z hz).2
  refine ⟨a,affine b L p,(hU h').1,fun e => hp ⟨z,hz,e⟩,?_⟩
  filter_upwards [hu.mem_nhds h'] with y hy
  have k := hU hy
  exact ⟨affine_smooth k.2.1 k.2.2.1 p,fun hd => k.2.2.2.2 hd _⟩

theorem choose_section {M : Type} [TopologicalSpace M] [ChartedSpace (Space 3) M]
    {f : M → X} (hf : Manifold.IsSmoothEmbedding (𝓡 3) (𝓡 6) ∞ f)
    (hr : 0 < r) (hi : range f ⊆ ball (0:X) r) (A : T.Triv) :
    ∃ s : Gauge, (∀ x ∈ sphere (0:X) r, s x = 1) ∧
      (∀ x ∈ range f, BoundaryOK A s x) ∧
      (∀ x ∈ ball (0:X) r ∩ D, InteriorOK A s x) ∧
      (∀ x ∈ closedBall (0:X) r, T.Rep A s x) := by
  obtain ⟨s,h1,hs⟩ := initial A
  obtain ⟨ι,hι,hι',⟨C⟩⟩ := finite_cover A hr
  have hdim := max_le (boundary_exceptions C hf hi hs) (interior_exceptions C hs)
  rw [← dimH_union] at hdim
  have hp : 0 < finrank ℝ (Params ι) := finrank_pos
  obtain ⟨p,hp'⟩ := (dense_compl_of_dimH_lt_finrank
    (hdim.trans_lt (Nat.cast_lt.mpr (show finrank ℝ (Params ι) - 1 < finrank ℝ (Params ι)
      by omega)))).nonempty
  simp only [mem_compl_iff,mem_union,mem_setOf_eq,not_or,not_not] at hp'
  refine ⟨perturb C s p,fun x hx => (values_sphere C hx _ _).trans (h1 x hx),hp'.1,hp'.2,?_⟩
  intro x hx
  obtain ⟨a,b,L,k⟩ := all_values C hx (hs x hx)
  refine ⟨a,affine b L p,k.self_of_nhds.1,?_⟩
  filter_upwards [k] with y hy
  exact ⟨affine_smooth hy.2.1 hy.2.2.1 p,fun hd => hy.2.2.2.2 hd _⟩

end OMA.Hopf.Tubes
end
open OMA.S_mo_480802 Set Filter Topology Module Function
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace OMA.EmbeddedFilling

abbrev PairOp := X →L[ℝ] ℂ
abbrev Quad := Fin 4 → X

def two (a b : X) : AmbientForm 4 := ((std 6).det.curryLeft a).curryLeft b

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
lemma two_swap (a b : X) : two b a = -two a b := by
  have h := (std 6).det.curryLeft_same (a+b)
  rw [map_add (std 6).det.curryLeft,AlternatingMap.curryLeft_add,LinearMap.add_apply,map_add,map_add,
    AlternatingMap.curryLeft_same,AlternatingMap.curryLeft_same,zero_add,add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
lemma two_linear (a b : X) (u v : ℝ) :
    two (u • a - v • b) (v • a + u • b) = (u^2 + v^2) • two a b := by
  have h := two_swap a b
  unfold two at *
  rw [sub_eq_add_neg,← neg_smul,map_add,map_smul,map_smul]
  simp only [
    AlternatingMap.curryLeft_add,AlternatingMap.curryLeft_smul,LinearMap.add_apply,
    LinearMap.smul_apply,map_add,map_smul,AlternatingMap.curryLeft_same,h,smul_zero,
    zero_add,add_zero]
  <;> module

def mass (L : PairOp) : ℝ := ‖L.adjoint 1‖^2 + ‖L.adjoint Complex.I‖^2
def volume (L : PairOp) : AmbientForm 4 :=
  (mass L)⁻¹ • two (L.adjoint 1) (L.adjoint Complex.I)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
lemma mass_pos {L : PairOp} (hl : Surjective L) : 0 < mass L := by
  have hn : L.adjoint 1 ≠ 0 := by
    intro he
    obtain ⟨x,hx⟩ := hl 1
    have h := L.adjoint_inner_left x 1
    simp [he,hx,Complex.inner] at h
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)) (sq_nonneg _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
lemma volume_change_complex {L R : PairOp} {z : ℂ} (hz : z ≠ 0) (h : ∀ x, R x = z * L x) :
    volume R = volume L := by
  have h1 : R.adjoint 1 = z.re • L.adjoint 1 - z.im • L.adjoint Complex.I := by
    apply ext_inner_right ℝ
    intro x
    simp [inner_sub_left,real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left,
      Complex.inner,h] <;> ring
  have h2 : R.adjoint Complex.I = z.im • L.adjoint 1 + z.re • L.adjoint Complex.I := by
    apply ext_inner_right ℝ
    intro x
    simp [inner_add_left,real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left,
      Complex.inner,h]
    <;> ring
  have m : mass R = (z.re^2 + z.im^2) * mass L := by
    rw [mass,mass,h1,h2,norm_sub_sq_real,norm_add_sq_real,real_inner_smul_left,
      real_inner_smul_right,real_inner_smul_left,real_inner_smul_right]
    simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  have hn : z.re^2 + z.im^2 ≠ 0 := by
    rw [sq,sq,← Complex.normSq_apply]
    exact mt Complex.normSq_eq_zero.mp hz
  rw [volume,volume,h1,h2,two_linear,m,mul_inv_rev,smul_smul,mul_assoc,inv_mul_cancel₀ hn,
    mul_one]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
lemma volume_ne {L : PairOp} (hl : Surjective L) {t : Quad} (ht : LinearIndependent ℝ t)
    (h : ∀ i, L (t i) = 0) : volume L t ≠ 0 := by
  have hk : Submodule.span ℝ (range t) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  have hh : ∀ z, L.adjoint z ∈ L.ker → z = 0 := by
    intro z hz
    have h0 := L.adjoint_inner_left (L.adjoint z) z
    rw [show L (L.adjoint z) = 0 from hz,inner_zero_right] at h0
    obtain ⟨x,hx⟩ := hl z
    have h1 := L.adjoint_inner_left x z
    rw [inner_self_eq_zero.mp h0,hx,inner_zero_left] at h1
    exact inner_self_eq_zero.mp h1.symm
  have hi := linearIndependent_finCons.mpr
    (show LinearIndependent ℝ t ∧ L.adjoint Complex.I ∉ Submodule.span ℝ (range t) from
      ⟨ht,fun he => Complex.I_ne_zero (hh _ (hk he))⟩)
  rw [volume,AlternatingMap.smul_apply,smul_eq_mul]
  refine mul_ne_zero (inv_ne_zero (mass_pos hl).ne') ?_
  rw [two,AlternatingMap.curryLeft_apply_apply,AlternatingMap.curryLeft_apply_apply]
  rw [show Matrix.vecCons (L.adjoint 1) (Matrix.vecCons (L.adjoint Complex.I) t) =
    (Fin.cons (L.adjoint 1) (Fin.cons (L.adjoint Complex.I) t) : Fin 6 → X) by
      funext k; fin_cases k <;> rfl]
  apply independent_det
  refine linearIndependent_finCons.mpr ⟨hi,?_⟩
  rw [Fin.range_cons,Submodule.mem_span_insert]
  rintro ⟨r,y,hy,he⟩
  have hh' : (1:ℂ) - r • Complex.I = 0 :=
    hh _ (by rw [map_sub,map_smul,he,add_sub_cancel_left]; exact hk hy)
  have := congrArg Complex.re hh'
  simp at this

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
lemma continuous_volume {L : PairOp} (hl : Surjective L) (t : Quad) :
    ContinuousAt (fun p : PairOp × Quad => volume p.1 p.2) (L,t) := by
  have h : ∀ z, Continuous (fun L : PairOp => L.adjoint z) := fun z =>
    (ContinuousLinearMap.adjoint.continuous.clm_apply continuous_const)
  let v := fun p : PairOp × Quad =>
    (Matrix.vecCons (p.1.adjoint 1) (Matrix.vecCons (p.1.adjoint Complex.I) p.2) : Fin 6 → X)
  have hv : Continuous v := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [v] <;> first | exact (h _).comp continuous_fst | fun_prop
  have hd : Continuous (fun p => (std 6).det (v p)) := by
    simp_rw [Basis.det_apply]
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    simp only [Basis.toMatrix_apply,std,PiLp.basisFun_repr]
    exact (PiLp.continuous_apply 2 (fun _ : Fin 6 => ℝ) i).comp ((continuous_apply j).comp hv)
  have hm : Continuous mass := ((h 1).norm.pow 2).add ((h Complex.I).norm.pow 2)
  simp only [volume,AlternatingMap.smul_apply,smul_eq_mul,two,AlternatingMap.curryLeft_apply_apply]
  have ht : ContinuousAt (fun p : PairOp × Quad => (mass p.1)⁻¹) (L,t) :=
    (hm.comp continuous_fst).continuousAt.inv₀ (mass_pos hl).ne'
  exact ht.mul hd.continuousAt

end OMA.EmbeddedFilling
end
open OMA.S_mo_480802 Set Filter Topology Module Function
open scoped ContDiff
noncomputable section
namespace OMA.EmbeddedFilling

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem complete_map {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] (L : X →L[ℝ] F) (hl : Surjective L)
    (hd : finrank ℝ G + finrank ℝ F = 6) :
    ∃ e : X ≃L[ℝ] G × F, ∀ x, (e x).2 = L x := by
  have he : finrank ℝ X = 6 := by simp [X,Ambient,Space]
  have ht := L.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hl,finrank_top,he] at ht
  let b : L.ker ≃L[ℝ] G := ContinuousLinearEquiv.ofFinrankEq (by omega)
  let R := (b.toContinuousLinearMap.comp L.ker.orthogonalProjectionOnto).prod L
  have hi : Injective R.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hk : x ∈ L.ker := show L x = 0 from congrArg Prod.snd hx
    have h : b (L.ker.orthogonalProjectionOnto x) = 0 := congrArg Prod.fst hx
    have h' := b.map_eq_zero_iff.mp h
    have hh : (⟨x,hk⟩ : L.ker) = 0 :=
      (L.ker.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x,hk⟩).symm.trans h'
    exact congrArg Subtype.val hh
  exact ⟨(R.toLinearMap.linearEquivOfInjective hi
    (by rw [he,finrank_prod,hd])).toContinuousLinearEquiv,fun _ => rfl⟩

abbrev Coord := Space 3 × ℝ × ℂ
def convertC : ℂ ≃L[ℝ] Space 2 := ContinuousLinearEquiv.ofFinrankEq
  (by simp [Space,Complex.finrank_real_complex])
def convertChart : Coord ≃L[ℝ] X :=
  ((ContinuousLinearEquiv.refl ℝ (Space 3)).prodCongr
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr convertC)).trans pack

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
lemma convert_zero (p : Coord) : proj (convertChart p) 0 = p.2.1 :=
  proj_pack_zero (p.1,p.2.1,convertC p.2.2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
lemma convert_mem (p : Coord) :
    (∃ z : H, convertChart p = plane z.val) ↔ 0 ≤ p.2.1 ∧ p.2.2 = 0 := by
  exact (pack_mem (p.1,p.2.1,convertC p.2.2)).trans (and_congr_right' convertC.map_eq_zero_iff)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
lemma convert_plane (u : Space 3) (h : ℝ) :
    convertChart (u,h,0) = plane (insertFirst (u,h)) := by
  change pack (u,h,convertC 0) = _
  rw [map_zero,pack_apply]
  rfl

structure Cut (S B : Set X) (x : S) where
  h : X → ℝ
  c : X → ℂ
  smooth : ∀ᶠ y in 𝓝 x.val, ContDiffAt ℝ ∞ h y ∧ ContDiffAt ℝ ∞ c y
  full : Surjective ((fderiv ℝ h x.val).prod (fderiv ℝ c x.val))
  locus : ∀ᶠ y in 𝓝 x.val, (y ∈ S ↔ 0 ≤ h y ∧ c y = 0) ∧
    (y ∈ S → (y ∈ B ↔ h y = 0))

namespace Cut
variable {S B : Set X} {x : S} (q : Cut S B x)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
lemma zero : q.c x.val = 0 := (q.locus.self_of_nhds.1.mp x.property).2
set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
lemma regular : Surjective (fderiv ℝ q.c x.val) := by
  intro z
  obtain ⟨v,hv⟩ := q.full (0,z)
  exact ⟨v,congrArg Prod.snd hv⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
lemma split :
    ∃ (F : X → Coord) (L : X ≃L[ℝ] Coord),
      HasFDerivAt F L.toContinuousLinearMap x.val ∧
      (∀ᶠ y in 𝓝 x.val, ContDiffAt ℝ ∞ F y) ∧
      (∀ y, (F y).2 = (q.h y,q.c y)) ∧
      (∀ v, (L v).2 = (fderiv ℝ q.h x.val v,fderiv ℝ q.c x.val v)) := by
  obtain ⟨e,he⟩ := complete_map (G := Space 3) _ q.full
    (by simp [Space,finrank_prod,Complex.finrank_real_complex])
  let a := (ContinuousLinearMap.fst ℝ (Space 3) (ℝ × ℂ)).comp e.toContinuousLinearMap
  refine ⟨fun y => (a y,q.h y,q.c y),e,?_,?_,fun _ => rfl,he⟩
  · have h := a.hasFDerivAt (x := x.val) |>.prodMk
      (((q.smooth.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt).prodMk
        ((q.smooth.self_of_nhds.2.differentiableAt (by simp)).hasFDerivAt))
    have heq : e.toContinuousLinearMap =
        a.prod ((fderiv ℝ q.h x.val).prod (fderiv ℝ q.c x.val)) := by
      apply ContinuousLinearMap.ext
      intro y
      apply Prod.ext
      · rfl
      · exact he y
    rw [heq]
    exact h
  exact q.smooth.mono fun y hy => a.contDiff.contDiffAt.prodMk (hy.1.prodMk hy.2)

include q in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
lemma reaches : ∃ᶠ y in 𝓝 x.val, y ∈ S ∧ y ∉ B := by
  obtain ⟨F,L,hF,hs,h,_⟩ := q.split
  obtain ⟨u,hu,hl,hr⟩ := inverse_smooth hs hF
  intro hn
  have he : u (F x.val) = x.val := hl.self_of_nhds
  have ht : Tendsto u (𝓝 (F x.val)) (𝓝 x.val) := by
    have ht := hu.self_of_nhds.continuousAt.tendsto
    rwa [he] at ht
  let p : ℝ → Coord := fun t => ((F x.val).1,t,0)
  have hp : Tendsto p (𝓝[>] (q.h x.val)) (𝓝 (F x.val)) := by
    have h0 : p (q.h x.val) = F x.val := Prod.ext rfl (by rw [h,q.zero])
    have ht : Tendsto p (𝓝[>] (q.h x.val)) (𝓝 (p (q.h x.val))) :=
      (show Continuous p by unfold p; fun_prop).continuousWithinAt.tendsto
    rwa [h0] at ht
  obtain ⟨t,h1,h2,h3⟩ := ((eventually_mem_nhdsWithin (s := Ioi (q.h x.val))).and
    ((hp.eventually hr).and ((ht.comp hp).eventually (q.locus.and hn)))).exists
  have ht' : 0 < t := lt_of_le_of_lt (q.locus.self_of_nhds.1.mp x.property).1 h1
  have hv : (q.h (u (p t)),q.c (u (p t))) = (t,0) := by rw [← h,h2]
  have hm := h3.1.1.mpr ⟨ht'.le.trans_eq (congrArg Prod.fst hv).symm,congrArg Prod.snd hv⟩
  exact h3.2 ⟨hm,fun hb => ht'.ne (((h3.1.2 hm).mp hb).symm.trans (congrArg Prod.fst hv))⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
lemma frame_inj (e : Equations S x) : Injective e.frameMap := by
  intro v w h
  have hv : plane v = plane w := e.L.symm.injective (show e.L.symm (plane v) = e.L.symm (plane w) from h)
  simpa only [proj_plane] using congrArg proj hv

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
lemma frame_apply (e : Equations S x) (L : X ≃L[ℝ] Coord) (h : e.L = L.trans convertChart)
    (p : Space 3 × ℝ) : e.frameMap (insertFirst p) = L.symm (p.1,p.2,0) := by
  rw [Equations.frameMap,ContinuousLinearMap.comp_apply,h]
  rw [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_trans_apply,← convert_plane p.1 p.2,convertChart.symm_apply_apply]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
lemma equations_comp (C : Coord ≃L[ℝ] X) (F : X → Coord) (L : X ≃L[ℝ] Coord)
    (hF : HasFDerivAt F L.toContinuousLinearMap x.val)
    (hs : ∀ᶠ y in 𝓝 x.val, ContDiffAt ℝ ∞ F y)
    (hm : ∀ᶠ y in 𝓝 x.val, y ∈ S ↔ ∃ z : H, C (F y) = plane z.val) :
    ∃ e : Equations S x, e.F = C ∘ F ∧ e.L = L.trans C :=
  ⟨⟨C ∘ F,L.trans C,C.hasFDerivAt.comp _ hF,
    hs.mono (fun _ hy => C.contDiff.contDiffAt.comp _ hy),hm⟩,rfl,rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
lemma mk_equations : ∃ (e : Equations S x) (L : X ≃L[ℝ] Coord),
    (proj (e.F x.val) 0 = 0 ↔ x.val ∈ B) ∧ e.L = L.trans convertChart ∧
    ∀ v, (L v).2 = (fderiv ℝ q.h x.val v,fderiv ℝ q.c x.val v) := by
  obtain ⟨F,L,hF,hs,h,hL⟩ := q.split
  have hm : ∀ᶠ y in 𝓝 x.val, y ∈ S ↔ ∃ z : H, convertChart (F y) = plane z.val := by
    filter_upwards [q.locus] with y hy
    rw [convert_mem,h]
    exact hy.1
  obtain ⟨e,he,hl⟩ := equations_comp (x := x) convertChart F L hF hs hm
  refine ⟨e,L,?_,hl,hL⟩
  rw [he,comp_apply,convert_zero,h]
  exact (q.locus.self_of_nhds.2 x.property).symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
lemma equations : ∃ e : Equations S x, (proj (e.F x.val) 0 = 0 ↔ x.val ∈ B) ∧
    Injective e.frameMap ∧
    (∀ v, fderiv ℝ q.c x.val (e.frameMap v) = 0) ∧
    ∀ u, fderiv ℝ q.c x.val u = 0 →
      ∃ v, e.frameMap v = u ∧ v 0 = fderiv ℝ q.h x.val u := by
  obtain ⟨e,L,hb,h,hL⟩ := q.mk_equations
  have he := frame_apply e L h
  refine ⟨e,hb,frame_inj e,?_,?_⟩
  · intro v
    obtain ⟨p,rfl⟩ := insertFirst.surjective v
    rw [he]
    have ht := hL (L.symm (p.1,p.2,0))
    rw [L.apply_symm_apply] at ht
    exact (congrArg Prod.snd ht).symm
  · intro u hu
    refine ⟨insertFirst ((L u).1,fderiv ℝ q.h x.val u),?_,insertFirst_zero _⟩
    rw [he]
    apply L.injective
    rw [L.apply_symm_apply]
    exact Prod.ext rfl (by rw [hL,hu])

end Cut
end OMA.EmbeddedFilling
end
open OMA.S_mo_480802 Manifold Set Filter Topology Function Module
open scoped ContDiff Manifold
noncomputable section
namespace OMA.EmbeddedFilling

namespace Cut
variable {S B : Set X} {x : S} (q : Cut S B x)

def Coherent (d : X → PairOp) :=
  ∀ᶠ y in 𝓝 x.val, y ∈ S → y ∉ B →
    volume (fderiv ℝ q.c y) = volume (d y)

set_option maxRecDepth 4096 in
lemma match_at {d : X → PairOp} (hq : q.Coherent d) (y : S) (r : Cut S B y)
    (hr : r.Coherent d)
    (h : ∀ᶠ z in 𝓝 y.val, z ∈ S → z ∉ B → volume (fderiv ℝ q.c z) = volume (d z))
    (hs : ContDiffAt ℝ ∞ q.c y.val)
    (hf : Surjective (fderiv ℝ q.c y.val)) (t : Quad) :
    volume (fderiv ℝ q.c y.val) t = volume (fderiv ℝ r.c y.val) t := by
  have h1 : ContinuousAt (fun z => volume (fderiv ℝ q.c z) t) y.val :=
    (continuous_volume hf t).comp (f := fun z => (fderiv ℝ q.c z,t)) ((hs.continuousAt_fderiv (by simp)).prodMk continuousAt_const)
  have h2 : ContinuousAt (fun z => volume (fderiv ℝ r.c z) t) y.val :=
    (continuous_volume r.regular t).comp (f := fun z => (fderiv ℝ r.c z,t))
      ((r.smooth.self_of_nhds.2.continuousAt_fderiv (by simp)).prodMk continuousAt_const)
  by_contra hn
  apply r.reaches
  filter_upwards [h,hr,(h1.ne_iff_eventually_ne h2).mp hn] with z hz hz' he hm
  exact he (by rw [hz hm.1 hm.2,hz' hm.1 hm.2])

end Cut

set_option maxRecDepth 4096 in
lemma surj_near {L : PairOp} (hl : Surjective L) :
    ∀ᶠ R : PairOp in 𝓝 L, Surjective R := by
  obtain ⟨u,hu⟩ := ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional hl
  have h : L.comp u = (ContinuousLinearEquiv.refl ℝ ℂ).toContinuousLinearMap :=
    ContinuousLinearMap.ext hu
  have he : ∀ᶠ R in 𝓝 L, ∃ e : ℂ ≃L[ℝ] ℂ, e.toContinuousLinearMap = R.comp u := by
    have hh := (ContinuousLinearEquiv.refl ℝ ℂ).nhds
    rw [← h] at hh
    exact (continuousAt_id.clm_comp (continuousAt_const (y := u))).preimage_mem_nhds hh
  filter_upwards [he] with R hR z
  obtain ⟨e,he⟩ := hR
  exact ⟨u (e.symm z),(DFunLike.congr_fun he.symm _).trans (e.apply_symm_apply z)⟩

set_option maxRecDepth 4096 in
lemma Cut.continuous {S B : Set X} (Q : ∀ x : S, Cut S B x) (d : X → PairOp)
    (h : ∀ x : S, (Q x).Coherent d) :
    Continuous (fun p : S × Quad => volume (fderiv ℝ (Q p.1).c p.1.val) p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let q := Q p.1
  have he : ContinuousAt (fun z : S × Quad => z.1.val) p :=
    continuous_subtype_val.continuousAt.comp continuousAt_fst
  have hd := q.smooth.self_of_nhds.2.continuousAt_fderiv (by simp)
  have hd' : ContinuousAt (fun z : S × Quad => fderiv ℝ q.c z.1.val) p :=
    hd.comp (f := fun z : S × Quad => z.1.val) he
  have hc : ContinuousAt (fun z : S × Quad => volume (fderiv ℝ q.c z.1.val) z.2) p :=
    (continuous_volume q.regular p.2).comp (f := fun z : S × Quad => (fderiv ℝ q.c z.1.val,z.2))
      (hd'.prodMk continuousAt_snd)
  apply hc.congr
  filter_upwards [he.eventually q.smooth,hd'.eventually (surj_near q.regular),
    he.eventually (eventually_eventually_nhds.mpr (h p.1))] with y hy hs hh
  exact q.match_at (h p.1) y.1 _ (h y.1) hh hy.2 hs y.2

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Space 3) M] {f : M → X}
    {formsM : M → AmbientForm 3}

def Induces {S : Set X} {x : S} (q : Cut S (range f) x) (formsM : M → AmbientForm 3) :=
  ∀ m, x.val = f m → ∃ u : X,
    fderiv ℝ q.c x.val u = 0 ∧ fderiv ℝ q.h x.val u < 0 ∧
    0 < formsM m (tangent f m) * volume (fderiv ℝ q.c x.val) (Fin.cons u (tangent f m))

set_option maxRecDepth 4096 in
theorem fill_cuts {S : Set X} (hk : IsCompact S) (hs : range f ⊆ S) (d : X → PairOp)
    (h : ∀ x : S, ∃ q : Cut S (range f) x, q.Coherent d ∧ Induces q formsM) :
    Fills f formsM := by
  choose Q hc hi using h
  choose E hb he ht hn using fun x => (Q x).equations
  choose A ha hd using fun x => (E x).exists_slice
  refine fill_of_slices f formsM hk A (fun x => volume (fderiv ℝ (Q x).c x.val))
    ⟨Cut.continuous Q d hc,?_⟩ hs (fun x => by rw [ha]; exact hb x) ?_
  · intro x v hv
    dsimp only
    rw [hd]
    apply volume_ne (Q x).regular (hv.map' (E x).frameMap.toLinearMap
      (LinearMap.ker_eq_bot.mpr (he x)))
    exact fun i => ht x _
  · intro x m hx
    obtain ⟨u,hu,h1,h2⟩ := hi x m hx
    obtain ⟨v,hv,hv'⟩ := hn x u hu
    refine ⟨v,hv'.trans_lt h1,?_⟩
    dsimp only
    rw [hd,hv]
    exact agree_all_frames (formsM m) _ (mfderiv (𝓡 3) (𝓡 6) f m) u h2

end OMA.EmbeddedFilling
end
open OMA.S_mo_480802 Set Filter Topology Metric Function Module
open scoped Manifold ContDiff Quaternion
noncomputable section
namespace OMA.EmbeddedFilling
open OMA.Hopf OMA.Hopf.Tubes

def surface (B : Set X) (r : ℝ) (s : Gauge) :=
  {x | x ∈ closedBall (0:X) r ∧ (x ∈ B ∨ s x = 0)}

variable {B : Set X} {r : ℝ} {T : Tubes Bᶜ r} {A : T.Triv} {s : Gauge}

structure Selected (A : T.Triv) (s : Gauge) : Prop where
  inside : B ⊆ ball (0:X) r
  sphere : ∀ x ∈ Metric.sphere (0:X) r, s x = 1
  boundary : ∀ x ∈ B, BoundaryOK A s x
  regular : ∀ x ∈ ball (0:X) r ∩ Bᶜ, InteriorOK A s x
  rep : ∀ x ∈ closedBall (0:X) r, T.Rep A s x

namespace Selected
variable (H : Selected A s)
include H

lemma sub : B ⊆ surface B r s := fun _ hx => ⟨ball_subset_closedBall (H.inside hx),Or.inl hx⟩

lemma inner {x : X} (h : x ∈ surface B r s) : x ∈ ball (0:X) r := by
  rcases h.2 with hm|he
  · exact H.inside hm
  apply mem_ball.mpr
  exact lt_of_le_of_ne (mem_closedBall.mp h.1)
    (fun ht => zero_ne_one (he.symm.trans (H.sphere x (mem_sphere.mpr ht))))

lemma compact : IsCompact (surface B r s) := by
  refine (isCompact_closedBall (0:X) r).of_isClosed_subset ?_ fun _ h => h.1
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  by_cases h : x ∈ closedBall (0:X) r
  · have hd : x ∈ Bᶜ := fun hb => hx (H.sub hb)
    have hn : s x ≠ 0 := fun he => hx ⟨h,Or.inr he⟩
    obtain ⟨q,w,hq⟩ := view_exists (A := A) (A.self _ h) hd
    have he : (w*s) x ≠ 0 := mul_ne_zero hq.self_of_nhds.2.2.2.2.1 hn
    filter_upwards [T.exterior.mem_nhds hd,
      (hq.regularize (H.rep x h)).continuousAt.eventually_ne he] with y hy hn' hm
    exact hn' (by rw [Pi.mul_apply,hm.2.resolve_left hy,mul_zero])
  · filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h] with y hy hm
    exact hy hm.1

def Canonical (A : T.Triv) (s : Gauge) (d : X → PairOp) :=
  ∀ x ∈ ball (0:X) r ∩ Bᶜ, ∃ a q w, View A a x q w ∧ d x = fderiv ℝ (w*s) x

lemma canonical : ∃ d, Canonical A s d := by
  classical
  have h : ∀ x ∈ ball (0:X) r ∩ Bᶜ, ∃ R a q w, View A a x q w ∧ R = fderiv ℝ (w*s) x := by
    intro x hx
    obtain ⟨a,q,w,hw,_⟩ := H.regular x hx
    exact ⟨_,a,q,w,hw,rfl⟩
  choose! d hd using h
  exact ⟨d,hd⟩

lemma compare {d : X → PairOp} (hd : Canonical A s d)
    {y : X} (hy : y ∈ surface B r s) (hb : y ∈ Bᶜ)
    {a : X} {q : QField} {w c g : Gauge} (hw : View A a y q w)
    (hg : ContDiffAt ℝ ∞ g y) (hn : g y ≠ 0) (he : c =ᶠ[𝓝 y] g * (w*s)) :
    volume (fderiv ℝ c y) = volume (d y) := by
  obtain ⟨a',q',w',hw',he'⟩ := hd y ⟨H.inner hy,hb⟩
  have h0 : s y = 0 := hy.2.resolve_left hb
  let t := g * (w * w'⁻¹)
  have ht : ContDiffAt ℝ ∞ t y := hg.mul (hw.regularize hw'.invRep)
  have ht' : t y ≠ 0 := mul_ne_zero hn (mul_ne_zero hw.self_of_nhds.2.2.2.2.1
    (inv_ne_zero hw'.self_of_nhds.2.2.2.2.1))
  have hc : c =ᶠ[𝓝 y] t * (w'*s) := by
    filter_upwards [he,hw'] with z hz hz'
    simp only [hz,t,Pi.mul_apply,Pi.inv_apply,mul_assoc,inv_mul_cancel_left₀ hz'.2.2.2.2.1]
  have h' := hw'.regularize (H.rep y hy.1)
  have hder := (ht.differentiableAt (by simp)).hasFDerivAt.mul
    (h'.differentiableAt (by simp)).hasFDerivAt
  apply volume_change_complex ht'
  intro v
  rw [he',hc.fderiv_eq,hder.fderiv]
  simp [h0]

lemma interior {d : X → PairOp} (hd : Canonical A s d)
    (x : surface B r s) (hb : x.val ∈ Bᶜ) :
    ∃ q : Cut (surface B r s) B x, q.Coherent d := by
  have hm := H.inner x.property
  obtain ⟨a,Q,w,hw,hs,hreg⟩ := H.regular x ⟨hm,hb⟩
  let c := w*s
  let L := fderiv ℝ c x.val
  have hc : Surjective L := hreg (x.property.2.resolve_left hb)
  obtain ⟨e,he⟩ := complete_map (G := Space 3 × ℝ) L hc
    (by simp [finrank_prod,Space,Complex.finrank_real_complex])
  let R := (ContinuousLinearMap.snd ℝ (Space 3) ℝ).comp
    ((ContinuousLinearMap.fst ℝ (Space 3 × ℝ) ℂ).comp e.toContinuousLinearMap)
  let k : X → ℝ := fun y => R y + (1 - R x.val)
  have hk : ContDiff ℝ ∞ k := R.contDiff.add contDiff_const
  have hpos : ∀ᶠ y in 𝓝 x.val, 0 < k y :=
    hk.continuous.continuousAt.eventually (lt_mem_nhds (by unfold k; linarith))
  have hfull : Surjective ((fderiv ℝ k x.val).prod L) := by
    rintro ⟨u,v⟩
    refine ⟨e.symm ((0,u),v),Prod.ext ?_ ?_⟩
    · rw [(show HasFDerivAt k R x.val from R.hasFDerivAt.add_const _).fderiv]
      change (e (e.symm ((0,u),v))).1.2 = u
      rw [e.apply_symm_apply]
    · change L (e.symm ((0,u),v)) = v
      rw [← he,e.apply_symm_apply]
  refine ⟨⟨k,c,hs.mono fun _ h => ⟨hk.contDiffAt,h⟩,hfull,?_⟩,?_⟩
  · filter_upwards [hpos,hw,isOpen_ball.mem_nhds hm] with y hy h hy'
    have hn : y ∉ B := h.1
    simp [surface,(mem_ball_zero_iff.mp hy').le,hn,hy.le,hy.ne',c,h.2.2.2.2.1]
  · filter_upwards [eventually_eventually_nhds.mpr hw] with y hy h1 h2
    exact H.compare hd h1 h2 hy (g := 1) contDiffAt_const one_ne_zero
      (by rw [one_mul])

end Selected
end OMA.EmbeddedFilling
end
open OMA.S_mo_480802 OMA.Descent Set Filter Topology Metric Function Module
open scoped Quaternion ContDiff RealInnerProductSpace
noncomputable section
namespace OMA.Hopf

def height : ℍ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => -q.imI
      map_add' := by intro a b; simp [add_comm]
      map_smul' := by intro r a; simp }
def crossC : ℍ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => ⟨q.imJ,-q.imK⟩
      map_add' := by intro a b; apply Complex.ext <;> simp [add_comm]
      map_smul' := by intro r a; apply Complex.ext <;> simp }
def side : ℍ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => ⟨q.imJ,q.imK⟩
      map_add' := by intro a b; rfl
      map_smul' := by intro r a; apply Complex.ext <;> simp }

@[simp] lemma height_eq (q : ℍ) : height q = -q.imI := rfl
@[simp] lemma crossC_re (q : ℍ) : (crossC q).re = q.imJ := rfl
@[simp] lemma crossC_im (q : ℍ) : (crossC q).im = -q.imK := rfl
@[simp] lemma side_re (q : ℍ) : (side q).re = q.imJ := rfl
@[simp] lemma side_im (q : ℍ) : (side q).im = q.imK := rfl

def conjQ (b v : ℍ) := b⁻¹ * v * b

lemma re_comm (a b : ℍ) : (a*b).re = (b*a).re := by
  simp only [Quaternion.re_mul]
  ring

lemma conj_pure {v b : ℍ} (hv : v.re = 0) (hb : b ≠ 0) : (conjQ b v).re = 0 := by
  rw [conjQ,re_comm,mul_inv_cancel_left₀ hb,hv]

lemma conj_zero {v b : ℍ} (hb : b ≠ 0) : conjQ b v = 0 ↔ v = 0 := by
  simp [conjQ,hb]

lemma axis_iff {z : ℍ} (hz : z.re = 0) :
    (∃ t : ℝ, 0 ≤ t ∧ z = -(t • i)) ↔ 0 ≤ height z ∧ crossC z = 0 := by
  constructor
  · rintro ⟨t,h,rfl⟩
    exact ⟨by simpa [i] using h,by apply Complex.ext <;> simp [i]⟩
  rintro ⟨h,he⟩
  have h1 := congrArg Complex.re he
  have h2 := congrArg Complex.im he
  simp at h1 h2
  exact ⟨height z,h,by ext <;> simp [i,h1,h2,hz]⟩

lemma zero_iff {z : ℍ} (hz : z.re = 0) (he : crossC z = 0) : z = 0 ↔ height z = 0 := by
  have h1 := congrArg Complex.re he
  have h2 := congrArg Complex.im he
  simp at h1 h2
  exact ⟨fun h => by rw [h,map_zero],fun h => by simp at h; ext <;> simp [h,h1,h2,hz]⟩

lemma side_ne {q : ℍ} (hn : q ≠ 0) (he : pr q = 0) : side q ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re he
  have h2 := congrArg Complex.im he
  have h3 := congrArg Complex.re h
  have h4 := congrArg Complex.im h
  simp at h1 h2 h3 h4
  exact hn (by ext <;> simp [h1,h2,h3,h4])

lemma polar_eq {d z : ℍ} {t : ℝ} (h : d*z = t • (i*d)) (hz : z.re = 0) :
    side d * crossC z = -((↑(t + height z) : ℂ) * Complex.I) * pr d := by
  have h1 := congrArg (fun q : ℍ => q.re) h
  have h2 := congrArg (fun q : ℍ => q.imI) h
  simp [hz,i] at h1 h2
  apply Complex.ext <;> simp <;> linarith

lemma polar_lift {v q b : ℍ} (hq : Lift v q) (hb : b ≠ 0) :
    (q⁻¹*b) * conjQ b v = ‖v‖ • (i*(q⁻¹*b)) := by
  have he : q⁻¹ * v = ‖v‖ • (i * q⁻¹) := by
    apply mul_right_cancel₀ hq.1
    rw [mul_assoc,hq.2,mul_smul_comm,inv_mul_cancel_left₀ hq.1,smul_mul_assoc,
      inv_mul_cancel_right₀ hq.1]
  rw [conjQ,mul_assoc,← mul_assoc b,mul_inv_cancel_left₀ hb,← mul_assoc,he,smul_mul_assoc,mul_assoc]

end OMA.Hopf
end
open OMA.S_mo_480802 Manifold Set Filter Topology Function Module
open scoped ContDiff Manifold Quaternion RealInnerProductSpace
noncomputable section
namespace OMA.EmbeddedFilling
open OMA.Hopf

def coordMap (a : Tri) : X →L[ℝ] ℍ :=
  pureL.comp ((innerSL ℝ (a 0)).prod ((innerSL ℝ (a 1)).prod (innerSL ℝ (a 2))))

def turn (b : ℍ) : ℍ →L[ℝ] ℍ :=
  ((ContinuousLinearMap.mul ℝ ℍ).flip b).comp (ContinuousLinearMap.mul ℝ ℍ b⁻¹)
def readMap (a : Tri) (b : ℍ) := (turn b).comp (coordMap a)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
lemma turn_apply (b q : ℍ) : turn b q = b⁻¹*q*b := rfl
set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
lemma coordMap_apply (a : Tri) (v : X) : coordMap a v = coords a v := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
lemma turn_norm {b : ℍ} (hb : b ≠ 0) (q : ℍ) : ‖turn b q‖ = ‖q‖ := by
  rw [turn_apply,norm_mul,norm_mul,norm_inv,mul_right_comm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb),one_mul]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
lemma turn_inner {b : ℍ} (hb : b ≠ 0) (q p : ℍ) : ⟪turn b q,turn b p⟫ = ⟪q,p⟫ := by
  simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← map_add,turn_norm hb]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
lemma turn_inv {b : ℍ} (hb : b ≠ 0) (q : ℍ) : turn b (turn b⁻¹ q) = q := by
  rw [turn_apply,turn_apply,inv_inv,← mul_assoc b⁻¹,inv_mul_cancel_left₀ hb,
    inv_mul_cancel_right₀ hb]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
lemma turn_adj {b : ℍ} (hb : b ≠ 0) : (turn b).adjoint = turn b⁻¹ := by
  apply ContinuousLinearMap.ext
  intro q
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left,← turn_inner hb (turn b⁻¹ q),turn_inv hb]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
lemma turn_mul {b : ℍ} (hb : b ≠ 0) (q p : ℍ) : turn b q * turn b p = turn b (q*p) := by
  rw [turn_apply,turn_apply,turn_apply,mul_assoc _ b,← mul_assoc b,mul_inv_cancel_left₀ hb]
  <;> simp only [mul_assoc]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
lemma coord_adj {a : Tri} (h : Orthonormal ℝ a) {q : ℍ} (hq : q.re = 0) :
    coordMap a ((coordMap a).adjoint q) = q := by
  obtain ⟨h0,h1,h2⟩ := coords_self a h
  rw [coordMap_apply]
  ext
  · exact hq.symm
  · rw [coords,pure_i,ContinuousLinearMap.adjoint_inner_right,coordMap_apply,h0]
    simp [Quaternion.inner_def,i]
  · rw [coords,pure_j,ContinuousLinearMap.adjoint_inner_right,coordMap_apply,h1]
    simp [Quaternion.inner_def]
  · rw [coords,pure_k,ContinuousLinearMap.adjoint_inner_right,coordMap_apply,h2]
    simp [Quaternion.inner_def,i]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
lemma read_axis {a : Tri} {b q : ℍ} (h : Orthonormal ℝ a) (hb : b ≠ 0) (hq : q.re = 0) :
    coords a ((readMap a b).adjoint q) = turn b⁻¹ q := by
  rw [readMap,ContinuousLinearMap.adjoint_comp,turn_adj hb,ContinuousLinearMap.comp_apply,
    ← coordMap_apply]
  exact coord_adj h (q := turn b⁻¹ q) (conj_pure hq (inv_ne_zero hb))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
lemma read_adj {a : Tri} {b q : ℍ} (h : Orthonormal ℝ a) (hb : b ≠ 0) (hq : q.re = 0) :
    readMap a b ((readMap a b).adjoint q) = q := by
  exact (congrArg (turn b) (read_axis h hb hq)).trans (turn_inv hb q)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
lemma read_mem {U : V} {a : Tri} (b q : ℍ) (h : NormalBasis Uᗮ a) :
    (readMap a b).adjoint q ∈ Uᗮ := by
  intro z hz
  have hh : ∀ k, ⟪a k,z⟫ = 0 := fun k => U.inner_left_of_mem_orthogonal hz (h.2 k)
  rw [ContinuousLinearMap.adjoint_inner_right,readMap,ContinuousLinearMap.comp_apply,
    coordMap_apply,coords,hh,hh,hh,show pureQ 0 0 0 = 0 from rfl,map_zero,inner_zero_left]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
lemma axis_mass : ‖i*j‖ = 1 := by
  have he : ‖i*j‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,Quaternion.inner_def]
    norm_num [i]
  nlinarith [norm_nonneg (i*j)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
lemma axis_volume {U : V} {a : Tri} {b : ℍ} (hd : finrank ℝ Uᗮ = 3)
    (h : NormalBasis Uᗮ a) (hb : b ≠ 0) (t : Tri) :
    three ![(readMap a b).adjoint i,(readMap a b).adjoint j,(readMap a b).adjoint (i*j)] t =
      three a t := by
  let n : Tri := ![(readMap a b).adjoint i,(readMap a b).adjoint j,(readMap a b).adjoint (i*j)]
  have hn : ∀ k, n k ∈ Uᗮ := by
    intro k
    fin_cases k
    · exact read_mem b i h
    · exact read_mem b j h
    · exact read_mem b (i*j) h
  have he : ⟪coords a (n 0) * coords a (n 1),coords a (n 2)⟫ = (coefficients a n).det := by
    rw [Quaternion.inner_def,Matrix.det_fin_three]
    simp [coords,coefficients]
    ring
  have hk : (i*j).re = 0 := by simp [i]
  have h0 : coords a (n 0) = turn b⁻¹ i := read_axis h.1 hb rfl
  have h1 : coords a (n 1) = turn b⁻¹ j := read_axis h.1 hb rfl
  have h2 : coords a (n 2) = turn b⁻¹ (i*j) := read_axis h.1 hb hk
  rw [h0,h1,h2,turn_mul (inv_ne_zero hb),real_inner_self_eq_norm_sq,
    turn_norm (inv_ne_zero hb),axis_mass,one_pow] at he
  change three n t = three a t
  rw [commute_three,volume_change hd h hn,← he,mul_one,commute_three t,neg_neg]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
lemma cross_adj_one : crossC.adjoint 1 = j := by
  apply ext_inner_right ℝ
  intro q
  simp [ContinuousLinearMap.adjoint_inner_left,Complex.inner,Quaternion.inner_def]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
lemma cross_adj_I : crossC.adjoint Complex.I = -(i*j) := by
  apply ext_inner_right ℝ
  intro q
  simp [ContinuousLinearMap.adjoint_inner_left,Complex.inner,Quaternion.inner_def,i]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
lemma full_axes {a : Tri} {b : ℍ} (h : Orthonormal ℝ a) (hb : b ≠ 0) :
    Surjective ((height.comp (readMap a b)).prod (crossC.comp (readMap a b))) := by
  rintro ⟨u,z⟩
  let q := pureQ (-u) z.re (-z.im)
  refine ⟨(readMap a b).adjoint q,?_⟩
  change (height (readMap a b _),crossC (readMap a b _)) = (u,z)
  rw [read_adj h hb (q := q) rfl]
  exact Prod.ext (by simp [q]) (by apply Complex.ext <;> simp [q])



set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
lemma two_cyclic (u v w : X) (t : Tri) : two v (-w) (Fin.cons u t) = -three ![u,v,w] t := by
  have he : two v w (Fin.cons u t) = three ![u,v,w] t := by
    rw [two,AlternatingMap.curryLeft_apply_apply,AlternatingMap.curryLeft_apply_apply,three_apply]
    let p := Equiv.swap (0:Fin 6) 1
    let q := Equiv.swap (1:Fin 6) 2
    rw [show Matrix.vecCons v (Matrix.vecCons w (Fin.cons u t : Fin 4 → X)) =
      (join ![u,v,w] t ∘ p) ∘ q by funext k; fin_cases k <;> rfl]
    unfold p q
    rw [AlternatingMap.map_swap _ _ (by decide : (1:Fin 6) ≠ 2),
      AlternatingMap.map_swap _ _ (by decide : (0:Fin 6) ≠ 1),neg_neg]
  rw [← he, two,two,map_neg,AlternatingMap.neg_apply]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
lemma right_orientation {U : V} {a : Tri} {b : ℍ} (hd : finrank ℝ Uᗮ = 3)
    (h : NormalBasis Uᗮ a) (hb : b ≠ 0) (t : Tri) (w : ℝ) (hw : three a t * w < 0) :
    ∃ u : X, (crossC.comp (readMap a b)) u = 0 ∧ (height.comp (readMap a b)) u < 0 ∧
      0 < w * volume (crossC.comp (readMap a b)) (Fin.cons u t) := by
  let L := readMap a b
  have he : L (L.adjoint i) = i := read_adj h.1 hb rfl
  refine ⟨L.adjoint i,?_,?_,?_⟩
  · change crossC (L (L.adjoint i)) = 0
    rw [he]
    apply Complex.ext <;> simp [i]
  · change height (L (L.adjoint i)) < 0
    rw [he]
    norm_num [i]
  · have hs : Surjective (crossC.comp L) := by
      intro z
      obtain ⟨u,hu⟩ := full_axes h.1 hb (0,z)
      exact ⟨u,congrArg Prod.snd hu⟩
    rw [volume,AlternatingMap.smul_apply,smul_eq_mul,ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,cross_adj_one,
      cross_adj_I,map_neg,two_cyclic,axis_volume hd h hb,mul_left_comm,mul_neg,mul_comm w]
    exact mul_pos (inv_pos.mpr (mass_pos hs)) (neg_pos.mpr hw)

end OMA.EmbeddedFilling
end
open OMA.S_mo_480802 Manifold Set Filter Topology Function Module
open scoped ContDiff Manifold Quaternion RealInnerProductSpace
noncomputable section
namespace OMA.EmbeddedFilling
open OMA.Hopf OMA.Hopf.Tubes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
lemma turn_smooth {b : QField} {x : X} (h : ContDiffAt ℝ ∞ b x) (hn : b x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => turn (b y)) x :=
  (((ContinuousLinearMap.mul ℝ ℍ).flip.contDiff.contDiffAt).comp x h).clm_comp
    ((ContinuousLinearMap.mul ℝ ℍ).contDiff.contDiffAt.comp x (smooth_inv h hn))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
lemma conj_deriv {x : X} {b v : QField} {L : X →L[ℝ] ℍ}
    (hb : ContDiffAt ℝ ∞ b x) (hn : b x ≠ 0) (hv : HasFDerivAt v L x) (h0 : v x = 0) :
    HasFDerivAt (fun y => conjQ (b y) (v y)) ((turn (b x)).comp L) x := by
  have h := ((turn_smooth hb hn).differentiableAt (by simp)).hasFDerivAt.clm_apply hv
  rw [h0,map_zero,add_zero] at h
  exact h

namespace Nearest

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Space 3) M]
  {f : M → X} (N : Nearest (range f)) {formsM : M → AmbientForm 3}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem displacement_deriv (hf : IsSmoothEmbedding (𝓡 3) (𝓡 6) ∞ f)
    {x : X} (hx : x ∈ range f) {a : X → Tri} {v : QField}
    (h : ∀ᶠ y in 𝓝 x, N.adapted formsM a y ∧ v y = coords (a y) (y - N.p y)) :
    v x = 0 ∧ HasFDerivAt v (coordMap (a x)) x := by
  have h0 : x - N.p x = 0 := sub_eq_zero.mpr (N.fix hx).symm
  have ha := h.self_of_nhds.1.1
  rw [N.fix hx] at ha
  have hp := ((N.smooth_of_embedding hf hx).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have ht : ∀ k, HasFDerivAt (fun y => ⟪a y k,y-N.p y⟫) (innerSL ℝ (a x k)) x := by
    intro k
    have hn := ((h.self_of_nhds.1.2.1 k).differentiableAt (by simp)).hasFDerivAt.inner ℝ
      ((hasFDerivAt_id (𝕜 := ℝ) x).sub hp)
    convert! hn using 1 <;> try rfl
    apply ContinuousLinearMap.ext
    intro u
    have he : ⟪a x k,fderiv ℝ N.p x u⟫ = 0 :=
      (N.tangentSpace x).inner_left_of_mem_orthogonal ⟨u,rfl⟩ (ha.2 k)
    simp only [ContinuousLinearMap.comp_apply,fderivInnerCLM_apply,ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,Pi.sub_apply,id_eq,h0,inner_zero_right,add_zero,innerSL_apply_apply]
    <;> rw [inner_sub_right,he,sub_zero]
  refine ⟨?_,?_⟩
  · rw [h.self_of_nhds.2,h0,← coordMap_apply,map_zero]
  exact (pureL.hasFDerivAt.comp x ((ht 0).prodMk ((ht 1).prodMk (ht 2)))).congr_of_eventuallyEq
    (h.mono fun y hy => hy.2)

end Nearest
end OMA.EmbeddedFilling
end
open OMA.S_mo_480802 Manifold Set Filter Topology Function Module Metric
open scoped ContDiff Manifold Quaternion RealInnerProductSpace
noncomputable section
namespace OMA.EmbeddedFilling
open OMA.Hopf OMA.Hopf.Tubes

variable {B : Set X} {r : ℝ} {T : Tubes Bᶜ r} {A : T.Triv} {s : Gauge}

def collar (T : Tubes Bᶜ r) (a : X) (b : QField) (y : X) := conjQ (b y) (T.v a y)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
lemma collar_smooth {a y : X} (hy : y ∈ A.V a) {b : QField}
    (hb : ContDiffAt ℝ ∞ b y) (hn : b y ≠ 0) :
    ContDiffAt ℝ ∞ (collar T a b) y :=
  (turn_smooth hb hn).clm_apply (T.smooth a y (A.sub _ hy))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
lemma collar_factor {a y : X} (hy : y ∈ A.V a) {b : QField}
    (h : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ b z ∧ b z ≠ 0 ∧
      (z ∈ Bᶜ → s z = T.testAt A a z (b z))) (hd : y ∈ Bᶜ) (hs : s y = 0) :
    ∃ (q : QField) (w g : Gauge), View A a y q w ∧ ContDiffAt ℝ ∞ g y ∧ g y ≠ (0:ℂ) ∧
      (crossC ∘ collar T a b) =ᶠ[𝓝 y] g * (w*s) := by
  obtain ⟨q,w,hq⟩ := view_exists (A := A) hy hd
  let d := fun z => (q z)⁻¹ * b z
  let u := collar T a b
  let g : Gauge := fun z => -((↑(‖T.v a z‖ + height (u z)) : ℂ) * Complex.I) / side (d z)
  have he : ∀ᶠ z in 𝓝 y, (w*s) z = pr (d z) := by
    filter_upwards [hq,h] with z hz hk
    rw [Pi.mul_apply,hk.2.2 hz.1,hz.2.2.2.2.2]
    rfl
  have hc := hq.self_of_nhds
  have hq' := hc.2.2.2.1
  have hb := h.self_of_nhds
  have hn := T.nz a y (A.sub _ hy) hd
  have h0 : pr (d y) = 0 := by rw [← he.self_of_nhds,Pi.mul_apply,hs,mul_zero]
  have hn' := side_ne (mul_ne_zero (inv_ne_zero hq'.1) hb.2.1) h0
  have hd' : ContDiffAt ℝ ∞ d y := (smooth_inv hc.2.2.1 hq'.1).mul hb.1
  have ha : ContDiffAt ℝ ∞ (fun z => side (d z)) y := side.contDiff.contDiffAt.comp y hd'
  have hpos : 0 < ‖T.v a y‖ + height (u y) := by
    have hz : u y = -(‖T.v a y‖ • i) := (eval_zero hn hq' hb.2.1).mp h0
    rw [hz]
    simpa [i] using add_pos (norm_pos_iff.mpr hn) (norm_pos_iff.mpr hn)
  refine ⟨q,w,g,hq,?_,?_,?_⟩
  · have hu : ContDiffAt ℝ ∞ u y := collar_smooth hy hb.1 hb.2.1
    have hk := ((T.smooth _ _ (A.sub _ hy)).norm ℝ hn).add (height.contDiff.contDiffAt.comp y hu)
    have ht : ContDiffAt ℝ ∞ (fun z => -((↑(‖T.v a z‖ + height (u z)) : ℂ) * Complex.I)) y :=
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp y hk).mul
        (contDiffAt_const (c := Complex.I))).neg
    simp only [g,div_eq_mul_inv]
    exact ht.mul (ha.inv hn')
  · exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr hpos.ne') Complex.I_ne_zero)) hn'
  filter_upwards [hq,h,he,ha.continuousAt.eventually_ne hn'] with z hz hk hl ht
  have hp := polar_eq (polar_lift hz.2.2.2.1 hk.2.1)
    (conj_pure (T.pure a z (A.sub _ hz.2.1)) hk.2.1)
  change crossC (u z) = g z * (w*s) z
  rw [hl]
  change side (d z) ≠ 0 at ht
  apply mul_left_cancel₀ ht
  unfold g
  rw [← mul_assoc,mul_div_cancel₀ _ ht]
  exact hp

namespace Selected

variable (H : Selected A s)
    (hz : ∀ a y, y ∈ T.U a → y ∈ B → T.v a y = 0)
include H hz in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
lemma collar_locus {a y : X} {b : QField} (hy : y ∈ A.V a) (hr : y ∈ ball (0:X) r)
    (hn : b y ≠ 0) (he : y ∈ Bᶜ → s y = T.testAt A a y (b y)) :
    (y ∈ surface B r s ↔ 0 ≤ height (collar T a b y) ∧ crossC (collar T a b y) = 0) ∧
      (y ∈ surface B r s → (y ∈ B ↔ height (collar T a b y) = 0)) := by
  have hu := A.sub a hy
  have hp : (collar T a b y).re = 0 := conj_pure (T.pure a y hu) hn
  have hr' := (mem_ball_zero_iff.mp hr).le
  have hf : y ∈ surface B r s ↔ 0 ≤ height (collar T a b y) ∧ crossC (collar T a b y) = 0 := by
    by_cases hb : y ∈ B
    · have h0 : collar T a b y = 0 := (conj_zero hn).mpr (hz a y hu hb)
      simp [surface,hr',hb,h0]
    · have hm := T.nz a y hu hb
      rw [← axis_iff hp]
      change _ ↔ ∃ t : ℝ, 0 ≤ t ∧ (b y)⁻¹ * T.v a y * b y = -(t • i)
      rw [← eval_halfline hm (T.good hu hb) hn]
      simp [surface,hr',hb,he hb,testAt,test_apply]
  refine ⟨hf,fun h => ?_⟩
  rw [← Hopf.zero_iff hp (hf.mp h).2,collar,conj_zero hn]
  exact ⟨hz a y hu,fun e => by by_contra hn'; exact T.nz a y hu hn' e⟩

include H hz in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
lemma collar_cut {d : X → PairOp} (hd : Canonical A s d)
    (x : surface B r s) (hx : x.val ∈ B)
    {a : X} {b : QField} (ha : x.val ∈ A.V a) (hn : b x.val ≠ 0)
    (hb : ∀ᶠ y in 𝓝 x.val, ContDiffAt ℝ ∞ b y ∧
      (y ∈ Bᶜ → s y = T.testAt A a y (b y)))
    {L : X →L[ℝ] ℍ} (hL : HasFDerivAt (collar T a b) L x.val)
    (hfull : Surjective ((height.comp L).prod (crossC.comp L))) :
    ∃ q : Cut (surface B r s) B x, q.Coherent d ∧
      fderiv ℝ q.c x.val = crossC.comp L ∧ fderiv ℝ q.h x.val = height.comp L := by
  have h : ∀ᶠ y in 𝓝 x.val, ContDiffAt ℝ ∞ b y ∧ b y ≠ 0 ∧
      (y ∈ Bᶜ → s y = T.testAt A a y (b y)) := by
    filter_upwards [hb,hb.self_of_nhds.1.continuousAt.eventually_ne hn] with y hy h
    exact ⟨hy.1,h,hy.2⟩
  have ht := (height.hasFDerivAt.comp x.val hL).fderiv
  have hc := (crossC.hasFDerivAt.comp x.val hL).fderiv
  have he := (A.op a).mem_nhds ha
  refine ⟨⟨height ∘ collar T a b,crossC ∘ collar T a b,?_,?_,?_⟩,?_,hc,ht⟩
  · filter_upwards [he,h] with y hy hh
    have hs := collar_smooth (A := A) hy hh.1 hh.2.1
    exact ⟨height.contDiff.contDiffAt.comp y hs,crossC.contDiff.contDiffAt.comp y hs⟩
  · rw [ht,hc]
    exact hfull
  · filter_upwards [he,h,isOpen_ball.mem_nhds (H.inner x.property)] with y hy hh hr
    exact H.collar_locus hz hy hr hh.2.1 hh.2.2
  · filter_upwards [he,eventually_eventually_nhds.mpr h] with y hy hh h1 h2
    obtain ⟨q,w,g,hv,hg,hg',he'⟩ := collar_factor (A := A) hy hh h2 (h1.2.resolve_left h2)
    exact H.compare hd h1 h2 hv hg hg' he'

end Selected
end OMA.EmbeddedFilling
end
open OMA.S_mo_480802 Manifold Set Filter Topology Function Module Metric
open scoped ContDiff Manifold Quaternion RealInnerProductSpace
noncomputable section
namespace OMA.EmbeddedFilling
open OMA.Hopf OMA.Hopf.Tubes

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Space 3) M]
    {f : M → X} {formsM : M → AmbientForm 3}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
theorem assemble (hf : IsSmoothEmbedding (𝓡 3) (𝓡 6) ∞ f)
    (ho : Orients (fun x => mfderiv (𝓡 3) (𝓡 6) f x) formsM)
    (N : Nearest (range f)) {r : ℝ} (T : Tubes (range f)ᶜ r)
    (ht : ∀ a x, x ∈ T.U a → x ∈ range f → ∃ b : X → Tri, ∀ᶠ z in 𝓝 x,
      N.adapted formsM b z ∧ T.v a z = coords (b z) (z-N.p z))
    {A : T.Triv} {s : Gauge} (H : Selected A s) : Fills f formsM := by
  obtain ⟨d,hd⟩ := H.canonical
  have hz : ∀ a y, y ∈ T.U a → y ∈ range f → T.v a y = 0 := by
    intro a y ha hy
    obtain ⟨b,hb⟩ := ht a y ha hy
    exact (N.displacement_deriv hf hy hb).1
  apply fill_cuts H.compact H.sub d
  intro x
  by_cases hx : x.val ∈ range f
  · obtain ⟨a,b,ha,hn,hb⟩ := H.boundary x.val hx
    obtain ⟨u,hu⟩ := ht a x.val (A.sub _ ha) hx
    obtain ⟨h0,hv⟩ := N.displacement_deriv hf hx hu
    have ha' := hu.self_of_nhds.1.1
    rw [N.fix hx] at ha'
    have hs := conj_deriv hb.self_of_nhds.1 hn hv h0
    obtain ⟨q,hq,hc,hh⟩ := H.collar_cut hz hd x hx ha hn hb hs (full_axes ha'.1 hn)
    refine ⟨q,hq,?_⟩
    intro m hm
    have he := hu.self_of_nhds.1.2.2 m ((N.fix hx).trans hm)
    rw [N.tangent_range hf ho m] at he
    let L : Space 3 →L[ℝ] X := mfderiv (𝓡 3) (𝓡 6) f m
    have hw := positiveNormal.all (L := L) he (tangent f m) (fun k => ⟨std 3 k,rfl⟩)
      (ho.2 m _ (std 3).linearIndependent)
    rw [hc,hh]
    exact right_orientation (N.orth_dimension hf ho hx) ha' hn _ _ hw
  · obtain ⟨q,hq⟩ := H.interior hd x hx
    exact ⟨q,hq,fun m hm => False.elim (hx ⟨m,hm.symm⟩)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
theorem solve [CompactSpace M] (hf : IsSmoothEmbedding (𝓡 3) (𝓡 6) ∞ f)
    (ho : Orients (fun x => mfderiv (𝓡 3) (𝓡 6) f x) formsM) : Fills f formsM := by
  cases isEmpty_or_nonempty M with
  | inl he => exact fill_empty f formsM
  | inr he =>
    have hk := isCompact_range hf.contMDiff.continuous
    obtain ⟨r,hr,hi⟩ := hk.isBounded.subset_ball_lt 0 (0:X)
    obtain ⟨N⟩ := Nearest.exists_of_compact hk (range_nonempty f)
    obtain ⟨T,ht⟩ := N.tubes hf ho hk.isClosed.isOpen_compl hi
    obtain ⟨A⟩ := T.trivialize (dense_exterior hf) hr
    obtain ⟨s,hs,hb,hg,hp⟩ := choose_section hf hr hi A
    exact assemble hf ho N T ht (A := A) (s := s) ⟨hi,hs,hb,hg,hp⟩

end OMA.EmbeddedFilling
end

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
theorem OMA.solution : type_of% @OMA.S_mo_480802.main := by
  intro M _ _ _ _ f formsM hf ho
  exact OMA.EmbeddedFilling.solve hf ho
