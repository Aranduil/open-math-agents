import OMAReductions.R_mo_226355_R1

-- Credit: @sashaMSU

/-!
Lift the quotient measure without choosing a global section.
On any compact chart, the supremum of the admissible measures is exactly the
pullback of the quotient measure. Since the family is stable under translation,
the supremum is left invariant. Local finiteness follows from compact charts,
so uniqueness of Haar measure on compact sets gives a common scalar.
-/

open Set Filter Topology

-- Discreteness of the stabilizer gives a compact quotient chart around every point.
private theorem compact_coset_chart {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (Λ : Subgroup G)
    [DiscreteTopology Λ] (x : G) :
    ∃ C ∈ 𝓝 x, IsCompact C ∧ InjOn (fun y : G => (y : G ⧸ Λ)) C := by
  obtain ⟨U, hU, hΛ⟩ := (IsInducing.subtypeVal.isOpen_iff).mp
    (isOpen_discrete ({1} : Set Λ))
  change (Subtype.val : Λ → G) ⁻¹' U = ({1} : Set Λ) at hΛ
  have hone : (1 : G) ∈ U := by
    change (1 : Λ) ∈ (Subtype.val : Λ → G) ⁻¹' U
    rw [hΛ]
    exact mem_singleton _
  have small : (fun p : G × G => p.1⁻¹ * p.2) ⁻¹' U ∈ 𝓝 (x,x) :=
    continuousAt_fst.inv.mul continuousAt_snd (hU.mem_nhds (by simpa using hone))
  rw [nhds_prod_eq, mem_prod_self_iff] at small
  obtain ⟨V, hV, h⟩ := small
  obtain ⟨C, ⟨hC,hc⟩, hCV⟩ := (compact_basis_nhds x).mem_iff.mp hV
  refine ⟨C, hC, hc, ?_⟩
  intro a ha b hb hab
  have hm : a⁻¹ * b ∈ Λ := QuotientGroup.eq.mp hab
  have hi : (⟨a⁻¹ * b, hm⟩ : Λ) ∈ (Subtype.val : Λ → G) ⁻¹' U :=
    h (show (a,b) ∈ V ×ˢ V from ⟨hCV ha, hCV hb⟩)
  rw [hΛ, mem_singleton_iff] at hi
  exact inv_mul_eq_one.mp (congrArg (Subtype.val : Λ → G) hi)

open MeasureTheory
open scoped ENNReal

-- The envelope of the measures bounded by the quotient on injective Borel sets.
private def chartMeasures {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (π : X → Y) (ν : Measure Y) : Set (Measure X) :=
  {m | ∀ B : Set X, MeasurableSet B → InjOn π B → m B ≤ ν (π '' B)}

private theorem chartMeasure_eq {X Y : Type}
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : X → Y} (hπ : Continuous π) (ν : Measure Y)
    {C : Set X} (hc : IsCompact C) (hi : InjOn π C) :
    sSup (chartMeasures π ν) C = ν (π '' C) := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let f : C → Y := fun x => π x
  have hf : Continuous f := hπ.comp continuous_subtype_val
  have he := (hf.isClosedEmbedding (fun x y h => Subtype.ext (hi x.property y.property h))).measurableEmbedding
  let ρ := (ν.comap f).map (Subtype.val : C → X)
  have local_eq (B : Set X) (hB : MeasurableSet B) : ρ B = ν (π '' (B ∩ C)) := by
    unfold ρ
    rw [Measure.map_apply measurable_subtype_coe hB,
      Measure.comap_apply f he.injective (fun _ h => he.measurableSet_image' h)
        ν (measurable_subtype_coe hB)]
    congr 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.val, ⟨hx, x.property⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hC⟩, rfl⟩
      exact ⟨⟨x,hC⟩, hx, rfl⟩
  let m := sSup (chartMeasures π ν)
  have hC := hc.isClosed.measurableSet
  have lower : ρ ≤ m := by
    apply le_sSup
    intro B hB _
    rw [local_eq B hB]
    exact measure_mono (image_mono inter_subset_left)
  -- Bound the supremum by replacing its restriction to C with the chart measure.
  have upper : m ≤ ρ + m.restrict Cᶜ := by
    apply sSup_le
    intro ξ hξ
    have h : ξ.restrict C ≤ ρ := by
      apply Measure.le_iff.mpr
      intro B hB
      rw [Measure.restrict_apply hB, local_eq B hB]
      exact hξ _ (hB.inter hC) (hi.mono inter_subset_right)
    calc
      ξ = ξ.restrict C + ξ.restrict Cᶜ := (Measure.restrict_add_restrict_compl hC).symm
      _ ≤ _ := add_le_add h (Measure.restrict_mono_measure (le_sSup hξ) _)
  have hρ : ρ C = ν (π '' C) := by rw [local_eq C hC, inter_self]
  rw [← hρ]
  refine le_antisymm ?_ (lower C)
  simpa only [Measure.add_apply, Measure.restrict_apply hC, inter_compl_self,
    measure_empty, add_zero] using upper C

-- Translations permute the family in the definition of the envelope.
private theorem chartMeasure_invariant {G Y : Type} [Group G]
    [MeasurableSpace G] [MeasurableMul G] [MeasurableSpace Y]
    [MulAction G Y] (π : G → Y) (hπ : ∀ g x, π (g * x) = g • π x)
    (ν : Measure Y) [SMulInvariantMeasure G Y ν] :
    (sSup (chartMeasures π ν)).IsMulLeftInvariant := by
  let m := sSup (chartMeasures π ν)
  have stable (g : G) (ξ : Measure G) (hξ : ξ ∈ chartMeasures π ν) :
      ξ.map (g * ·) ≤ m := by
    apply le_sSup
    intro B hB hi
    rw [Measure.map_apply (measurable_const_mul g) hB]
    have inj : InjOn π ((g * ·) ⁻¹' B) := by
      intro a ha b hb hab
      apply mul_left_cancel (a := g)
      exact hi ha hb (by rw [hπ, hπ, hab])
    refine (hξ _ ((measurable_const_mul g) hB) inj).trans ?_
    refine le_trans (measure_mono ?_) (measure_preimage_smul_le ν g (π '' B))
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨g * x, hx, hπ g x⟩
  have le_map (g : G) : m ≤ m.map (g * ·) := by
    apply sSup_le
    intro ξ hξ
    have h := Measure.map_mono (stable g⁻¹ ξ hξ) (measurable_const_mul g)
    rw [Measure.map_map (measurable_const_mul g) (measurable_const_mul g⁻¹)] at h
    simpa only [Function.comp_def, mul_inv_cancel_left, Measure.map_id'] using h
  constructor
  intro g
  refine le_antisymm ?_ (le_map g)
  have h := Measure.map_mono (le_map g⁻¹) (measurable_const_mul g)
  rw [Measure.map_map (measurable_const_mul g) (measurable_const_mul g⁻¹)] at h
  simpa only [Function.comp_def, mul_inv_cancel_left, Measure.map_id'] using h

-- The local formula makes the lifted measure finite in a neighborhood of each point.
private theorem lift_coset_measure {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (Λ : Subgroup G)
    [DiscreteTopology Λ] [IsClosed (Λ : Set G)]
    [MeasurableSpace (G ⧸ Λ)] [BorelSpace (G ⧸ Λ)]
    (ν : Measure (G ⧸ Λ)) [IsFiniteMeasure ν] [SMulInvariantMeasure G (G ⧸ Λ) ν] :
    ∃ m : Measure G, m.IsMulLeftInvariant ∧ IsLocallyFiniteMeasure m ∧
      ∀ C : Set G, IsCompact C → InjOn (fun x : G => (x : G ⧸ Λ)) C →
        ν ((fun x : G => (x : G ⧸ Λ)) '' C) = m C := by
  let π := fun x : G => (x : G ⧸ Λ)
  have hπ : Continuous π := QuotientGroup.continuous_mk
  refine ⟨sSup (chartMeasures π ν), chartMeasure_invariant π (fun _ _ => rfl) ν,
    ⟨?_⟩, fun C hc hi => (chartMeasure_eq hπ ν hc hi).symm⟩
  intro x
  obtain ⟨C, hx, hc, hi⟩ := compact_coset_chart Λ x
  refine ⟨C, hx, ?_⟩
  rw [chartMeasure_eq hπ ν hc hi]
  exact measure_lt_top _ _

theorem OMA.solution : OMA.R_mo_226355_R1.H2 := by
  intro G _ _ _ _ _ _ _ μ hμ Λ hΛ
  have : DiscreteTopology Λ := hΛ.1
  have : IsClosed (Λ : Set G) := hΛ.2.1
  let : MeasurableSpace (G ⧸ Λ) := borel _
  have : BorelSpace (G ⧸ Λ) := ⟨rfl⟩
  intro ν hν _ hsmul
  obtain ⟨m, hm, hfin, hchart⟩ := lift_coset_measure Λ ν
  refine ⟨(m.haarScalarFactor μ : ℝ≥0∞), ?_⟩
  intro C hc hi
  rw [hchart C hc hi]
  exact Measure.measure_isMulInvariant_eq_smul_of_isCompact_closure m μ
    (s := C) (by rwa [hc.isClosed.closure_eq])
