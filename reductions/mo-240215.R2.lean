import OMAStatements.S_mo_240215

-- Credit: @grosslynne397-ai
-- Source: https://mathoverflow.net/questions/240215 (T. Banakh)
-- R2. Remove a countable union of closed homeomorphic pieces. The closed
-- remainder has no nonempty relatively open patch of inverse continuity.
namespace OMA.R_mo_240215_R2
open Set TopologicalSpace OMA.S_mo_240215

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

-- Take the union of all basic opens admitting countably many closed pieces.
-- Only countably many families have to be chosen, even when Y is not Baire.
theorem peel [MetrizableSpace Y] [SecondCountableTopology Y] (g : Y → X) :
    ∃ (K : Set Y) (C : Set (Set Y)), IsClosed K ∧ C.Countable ∧
      (∀ F ∈ C, IsClosed F ∧ ContinuousOn g F) ∧ K ∪ ⋃₀ C = univ ∧
      ∀ U : Set Y, IsOpen U → (K ∩ U).Nonempty → ¬ ContinuousOn g (K ∩ U) := by
  classical
  let B := {U : Set Y | U ∈ countableBasis Y ∧ ∃ C : Set (Set Y), C.Countable ∧
    (∀ F ∈ C, IsClosed F ∧ ContinuousOn g F) ∧ U ⊆ ⋃₀ C}
  have hb : B.Countable := (countable_countableBasis Y).mono (fun _ h => h.1)
  have : Countable B := hb.to_subtype
  have chooseCover (U : B) : ∃ C : Set (Set Y), C.Countable ∧
      (∀ F ∈ C, IsClosed F ∧ ContinuousOn g F) ∧ U.val ⊆ ⋃₀ C := U.property.2
  choose c hc using chooseCover
  let C := ⋃ U : B, c U
  have count : C.Countable := countable_iUnion fun U => (hc U).1
  have good : ∀ F ∈ C, IsClosed F ∧ ContinuousOn g F := by
    intro F hF
    obtain ⟨U,h⟩ := mem_iUnion.mp hF
    exact (hc U).2.1 F h
  have sub : ⋃₀ B ⊆ ⋃₀ C := by
    rintro y ⟨U,hU,hy⟩
    obtain ⟨F,hF,hyF⟩ := (hc ⟨U,hU⟩).2.2 hy
    exact ⟨F,mem_iUnion.mpr ⟨⟨U,hU⟩,hF⟩,hyF⟩
  let K := (⋃₀ B)ᶜ
  have closedK : IsClosed K :=
    (isOpen_sUnion (fun U hU => isOpen_of_mem_countableBasis (show U ∈ countableBasis Y from hU.1))).isClosed_compl
  have cover : K ∪ ⋃₀ C = univ := by
    apply eq_univ_of_forall
    intro y
    by_cases h : y ∈ ⋃₀ B
    · exact Or.inr (sub h)
    · exact Or.inl h
  refine ⟨K,C,closedK,count,good,cover,?_⟩
  rintro U hU ⟨y,hy,hyU⟩ hg
  obtain ⟨V,hV,hyV,hcl⟩ := (isBasis_countableBasis Y).exists_closure_subset (hU.mem_nhds hyU)
  have hv : V ∈ B := by
    refine ⟨hV, insert (K ∩ closure V) C, count.insert _, ?_, ?_⟩
    · rintro F (rfl | hf)
      · exact ⟨closedK.inter isClosed_closure,hg.mono (inter_subset_inter_right _ hcl)⟩
      · exact good F hf
    · intro z hz
      by_cases h : z ∈ K
      · exact ⟨_,mem_insert _ _,h,subset_closure hz⟩
      · obtain ⟨F,hF,hzF⟩ := sub (show z ∈ ⋃₀ B from not_not.mp h)
        exact ⟨F,mem_insert_of_mem _ hF,hzF⟩
  exact hy ⟨V,hv,hyV⟩

private theorem transport (e : X ≃ₜ Y) {n : ℕ} (h : CoveringDimensionLE X n) :
    CoveringDimensionLE Y n := by
  intro k U ho hc
  obtain ⟨m,V,hv,hall,ref,mult⟩ := h k (fun i => e ⁻¹' U i)
    (fun i => (ho i).preimage e.continuous) (by rw [← preimage_iUnion,hc,preimage_univ])
  refine ⟨m,fun j => e.symm ⁻¹' V j,fun j => (hv j).preimage e.symm.continuous,
    by rw [← preimage_iUnion,hall,preimage_univ],?_,fun y => mult (e.symm y)⟩
  intro j
  obtain ⟨i,hi⟩ := ref j
  refine ⟨i,fun y hy => ?_⟩
  simpa using (show e (e.symm y) ∈ U i from hi hy)

-- A closed subspace inherits the dimension bound: add its complement to
-- each ambient open, then pull the refinement back. Handle k=0 separately.
theorem inherits {n : ℕ} (h : CoveringDimensionLE X n) (F : Set X) (hf : IsClosed F) :
    CoveringDimensionLE F n := by
  intro k U ho hc
  cases k with
  | zero =>
    refine ⟨0,U,ho,hc,fun j => ⟨j,Subset.rfl⟩,?_⟩
    intro x
    have : x ∈ ⋃ i, U i := by rw [hc]; trivial
    obtain ⟨i,_⟩ := mem_iUnion.mp this
    exact Fin.elim0 i
  | succ k =>
    choose W hw he using fun i => isOpen_induced_iff.mp (ho i)
    have cover : (⋃ i, W i ∪ Fᶜ) = univ := by
      apply eq_univ_of_forall
      intro x
      by_cases hx : x ∈ F
      · have hmem : (⟨x,hx⟩ : F) ∈ ⋃ i, U i := by rw [hc]; trivial
        obtain ⟨i,hi⟩ := mem_iUnion.mp hmem
        rw [← he i] at hi
        exact mem_iUnion.mpr ⟨i,Or.inl hi⟩
      · exact mem_iUnion.mpr ⟨0,Or.inr hx⟩
    obtain ⟨m,V,hv,hall,ref,mult⟩ := h _ _ (fun i => (hw i).union hf.isOpen_compl) cover
    refine ⟨m,fun j => Subtype.val ⁻¹' V j,fun j => (hv j).preimage continuous_subtype_val,
      by rw [← preimage_iUnion,hall,preimage_univ],?_,fun x => mult x.val⟩
    intro j
    obtain ⟨i,hi⟩ := ref j
    refine ⟨i,?_⟩
    rw [← he i]
    exact fun x hx => (hi hx).resolve_right (fun he => he x.property)

private theorem patch (e : X ≃ Y) (he : Continuous e) (F : Set Y)
    (hg : ContinuousOn e.symm F) (n : ℕ) :
    CoveringDimensionLE (e ⁻¹' F) n ↔ CoveringDimensionLE F n := by
  let a : (e ⁻¹' F) ≃ₜ F :=
    { toFun := fun x => ⟨e x, x.property⟩
      invFun := fun y => ⟨e.symm y, by change e (e.symm y) ∈ F; rw [e.apply_symm_apply]; exact y.property⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val)
      continuous_toFun := (he.comp (continuous_subtype_val (p := fun x => x ∈ e ⁻¹' F))).subtype_mk (fun x => x.property)
      continuous_invFun := hg.domRestrict.subtype_mk (fun y => show e (e.symm y) ∈ F by rw [e.apply_symm_apply]; exact y.property) }
  exact ⟨transport a,transport a.symm⟩

-- The usual countable closed sum theorem, just its gluing direction.
def H1 : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] [MetrizableSpace Z] [SeparableSpace Z]
    (ι : Type) [Countable ι] (F : ι → Set Z) (n : ℕ),
    (∀ i, IsClosed (F i)) → (⋃ i, F i) = univ →
    (∀ i, CoveringDimensionLE (F i) n) → CoveringDimensionLE Z n

-- Only the residual case: no relative open patch of inverse continuity.
def H2 : Prop :=
  ∀ (A B : Type) [TopologicalSpace A] [MetrizableSpace A] [SeparableSpace A]
    [TopologicalSpace B] [MetrizableSpace B] [SeparableSpace B]
    (e : A ≃ B), Continuous e → (∀ U : Set A, IsOpen U → IsGδ (e '' U)) →
    (∀ U : Set B, IsOpen U → U.Nonempty → ¬ ContinuousOn e.symm U) →
    ∀ n : ℕ, CoveringDimensionLE A n ↔ CoveringDimensionLE B n

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_240215.main := by
  intro glue residual X Y _ _ _ _ _ _ f hf hb hG n
  letI : MetricSpace X := metrizableSpaceMetric X
  letI : MetricSpace Y := metrizableSpaceMetric Y
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have : SecondCountableTopology Y := UniformSpace.secondCountable_of_separable Y
  let e : X ≃ Y := Equiv.ofBijective f hb
  obtain ⟨K,C,hK,hC,hc,hcov,bad⟩ := peel e.symm
  let r : (e ⁻¹' K) ≃ K :=
    { toFun := fun x => ⟨e x,x.property⟩
      invFun := fun y => ⟨e.symm y,by change e (e.symm y) ∈ K; rw [e.apply_symm_apply]; exact y.property⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }
  have hr : Continuous r := (hf.comp (continuous_subtype_val (p := fun x => x ∈ e ⁻¹' K))).subtype_mk (fun x => x.property)
  have hrg : ∀ U : Set (e ⁻¹' K), IsOpen U → IsGδ (r '' U) := by
    intro U hu
    obtain ⟨W,hw,rfl⟩ := isOpen_induced_iff.mp hu
    have eq : r '' (Subtype.val ⁻¹' W) = (Subtype.val : K → Y) ⁻¹' (f '' W) := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x,hx,rfl⟩
      · rintro ⟨x,hx,he⟩
        exact ⟨⟨x,show f x ∈ K from he.symm ▸ y.property⟩,hx,Subtype.ext he⟩
    rw [eq]
    exact (hG W hw).preimage continuous_subtype_val
  have nowhere : ∀ U : Set K, IsOpen U → U.Nonempty → ¬ ContinuousOn r.symm U := by
    intro U hu
    obtain ⟨W,hw,rfl⟩ := isOpen_induced_iff.mp hu
    rintro ⟨y,hy⟩ hg
    apply bad W hw ⟨y.val,y.property,hy⟩
    let j : (K ∩ W : Set Y) → K := fun z => ⟨z,z.property.1⟩
    have hj : Continuous j := continuous_subtype_val.subtype_mk _
    have h := hg.comp_continuous hj (fun z => z.property.2)
    exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp h)
  have kernel := residual _ _ r hr hrg nowhere n
  let S := insert K C
  have : Countable S := (hC.insert K).to_subtype
  have closed : ∀ F : S, IsClosed F.val := by
    rintro ⟨F,hF⟩
    rcases hF with rfl | h
    · exact hK
    · exact (hc F h).1
  have eq : ∀ F : S, CoveringDimensionLE (e ⁻¹' F.val) n ↔ CoveringDimensionLE F.val n := by
    rintro ⟨F,hF⟩
    rcases hF with rfl | h
    · exact kernel
    · exact patch e hf F (hc F h).2 n
  have cover : (⋃ F : S, F.val) = univ := by
    rw [← sUnion_eq_iUnion]
    simpa [S] using hcov
  constructor
  · intro hx
    exact glue Y S (fun F => F.val) n closed cover
      (fun F => (eq F).mp (inherits hx _ ((closed F).preimage hf)))
  · intro hy
    exact glue X S (fun F => e ⁻¹' F.val) n (fun F => (closed F).preimage hf)
      (by rw [← preimage_iUnion,cover,preimage_univ])
      (fun F => (eq F).mpr (inherits hy _ (closed F)))

end OMA.R_mo_240215_R2
