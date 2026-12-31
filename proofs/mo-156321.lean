import OMAStatements.S_mo_156321

-- Credit: @GooDgRaF
-- Adapted from @ivillar's example and separability argument:
-- https://github.com/lefttosolve2/open-math-agents/pull/33521
-- Source: https://mathoverflow.net/questions/156321/convex-hulls-of-compact-sets
-- Keep the Baire argument. Place the shrinking values directly in single
-- coordinates and test the hull against the predicate of eventual vanishing.

open Filter Topology TopologicalSpace

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156321.main) := by
  intro h
  let E := lp (fun _ : ℕ => ℝ) 2
  have : SeparableSpace E := by
    let b := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ E)
    have hs := ((Set.countable_range b).isSeparable.span (R := ℝ)).closure
    rwa [← Submodule.topologicalClosure_coe, b.dense_span, Submodule.top_coe,
      isSeparable_univ_iff] at hs
  let u : ℕ → E := fun n => lp.single 2 n (1 / ((n : ℝ) + 1))
  have hu : Tendsto u atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [u, lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
    exact tendsto_zero_iff_norm_tendsto_zero.mp tendsto_one_div_add_atTop_nhds_zero_nat
  let A := insert (0 : E) (Set.range u)
  let K := convexHull ℝ A
  have : CompactSpace K := isCompact_iff_compactSpace.mp (h E A hu.isCompact_insert_range)
  have hk (i : ℕ) : u i ∈ K := subset_convexHull ℝ A (Or.inr ⟨i, rfl⟩)
  have : Nonempty K := ⟨⟨_, hk 0⟩⟩
  let U := fun i : ℕ => {x : K | x.val i ≠ 0}
  have ho (i : ℕ) : IsOpen (U i) :=
    isOpen_ne_fun ((lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 i).continuous.comp continuous_subtype_val)
      continuous_const
  -- An open segment towards u i immediately leaves the ith coordinate plane.
  have hd (i : ℕ) : Dense (U i) := by
    intro x
    by_cases hx : x.val i = 0
    · apply closure_subtype.mpr
      refine closure_mono ?_ (segment_subset_closure_openSegment
        (left_mem_segment ℝ x.val (u i)))
      rintro _ ⟨a,b,ha,hb,hab,rfl⟩
      refine ⟨⟨_, (convex_convexHull ℝ A) x.property (hk i) ha.le hb.le hab⟩, ?_, rfl⟩
      change a * x.val i + b * (u i) i ≠ 0
      simp only [hx, mul_zero, zero_add, u, lp.single_apply_self]
      positivity
    · exact subset_closure (show x ∈ U i from hx)
  obtain ⟨x,hx⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  -- Finite convex combinations vanish eventually, unlike this Baire point.
  have hf : ∀ᶠ i in atTop, x.val i = 0 := by
    refine mem_convexHull_iff.mp x.property {v : E | ∀ᶠ i in atTop, v i = 0} ?_ ?_
    · rintro _ (rfl | ⟨m,rfl⟩)
      · exact Eventually.of_forall fun _ => rfl
      · exact (eventually_gt_atTop m).mono fun i hi =>
          lp.single_apply_ne (E := fun _ : ℕ => ℝ) 2 m _ hi.ne'
    · intro v hv w hw a b _ _ _
      exact (Filter.Eventually.and hv hw).mono fun i hi => by
        change a * v i + b * w i = 0
        rw [hi.1, hi.2, mul_zero, mul_zero, zero_add]
  obtain ⟨i,hi⟩ := hf.exists
  exact (Set.mem_iInter.mp hx i) hi
