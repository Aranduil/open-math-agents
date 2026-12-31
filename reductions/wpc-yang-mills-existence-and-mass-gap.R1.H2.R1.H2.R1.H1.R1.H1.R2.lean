import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1
-- Credit: @vince-gonzalez

/-!
# The one-field decay rate is automatically uniform in the test function

The target asks for one decay rate valid for every field label and every test function.
H1 asks only that each single vector `field l f vacuum` has some energy gap of its own.
H2 asks that the gaps do not shrink to zero along the engineering dimension `d`, and it may
assume that for each fixed `d` one gap already serves all fields and all test functions.

The proof supplies that assumption. For fixed `d`, the test functions whose vectors have no
energy in a given window form countably many closed subspaces covering Schwartz space, so by
Baire one of them is everything; the finite-dimensional space of fields is then handled the
same way. This needs Schwartz space to be complete, which is proved here (`schwartz_complete`).

Both hypotheses are open. No gap on the orthogonal sector and no existence claim is made.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter SchwartzMap ContDiff
open scoped Topology InnerProductSpace

noncomputable section

/-- Every one-field vector has some energy gap, which may depend on the field and the test. -/
def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    ∀ (l : T.labels.carrier) (f : YangMills.TestFunction), ∃ k : ℕ,
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)}
        (T.theory.fields.field l f T.theory.fields.vacuum).1 = 0

/-- If each engineering dimension has its own one-field gap, then these gaps are bounded below. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    (∀ d : ℕ, ∃ k : ℕ, ∀ (v : T.Field d) (f : YangMills.TestFunction),
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)}
        (T.theory.fields.field (T.toLabel d v) f T.theory.fields.vacuum).1 = 0) →
    ∃ k : ℕ, ∀ (d : ℕ) (v : T.Field d) (f : YangMills.TestFunction),
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)}
        (T.theory.fields.field (T.toLabel d v) f T.theory.fields.vacuum).1 = 0

/-- Schwartz space with complete values is complete. -/
lemma schwartz_complete {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    CompleteSpace (SchwartzMap E F) := by
  have : (uniformity (SchwartzMap E F)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hsemi : ∀ k n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i, N ≤ i → ∀ j, N ≤ j →
      SchwartzMap.seminorm ℝ k n (u i - u j) < ε := by
    intro k n ε hε
    have hc : Continuous fun f : SchwartzMap E F => SchwartzMap.seminorm ℝ k n f :=
      (schwartz_withSeminorms ℝ E F).continuous_seminorm (k, n)
    have hV : {f : SchwartzMap E F | SchwartzMap.seminorm ℝ k n f < ε} ∈ 𝓝 0 :=
      (isOpen_lt hc continuous_const).mem_nhds (by simpa using hε)
    have hU : {p : SchwartzMap E F × SchwartzMap E F |
        SchwartzMap.seminorm ℝ k n (p.2 - p.1) < ε} ∈ uniformity (SchwartzMap E F) := by
      rw [uniformity_eq_comap_nhds_zero]
      exact preimage_mem_comap hV
    obtain ⟨N, hN⟩ := cauchySeq_iff.1 hu _ hU
    exact ⟨N, fun i hi j hj => hN j hj i hi⟩
  have hpt : ∀ (k n i j : ℕ) (x : E), ‖x‖ ^ k *
      ‖iteratedFDeriv ℝ n (u i) x - iteratedFDeriv ℝ n (u j) x‖ ≤
        SchwartzMap.seminorm ℝ k n (u i - u j) := by
    intro k n i j x
    have h := SchwartzMap.le_seminorm ℝ k n (u i - u j) x
    have he : iteratedFDeriv ℝ n (⇑(u i - u j)) x =
        iteratedFDeriv ℝ n (u i) x - iteratedFDeriv ℝ n (u j) x := by
      have hs : (⇑(u i - u j) : E → F) = ⇑(u i) - ⇑(u j) := by
        ext y
        simp
      rw [hs]
      exact iteratedFDeriv_sub_apply ((u i).smooth n).contDiffAt ((u j).smooth n).contDiffAt
    rwa [he] at h
  have hex : ∀ (n : ℕ) (x : E), ∃ L, Tendsto (fun i => iteratedFDeriv ℝ n (u i) x) atTop (𝓝 L) := by
    intro n x
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨N, hN⟩ := hsemi 0 n ε hε
    refine ⟨N, fun i hi j hj => ?_⟩
    have h := hpt 0 n i j x
    rw [pow_zero, one_mul] at h
    rw [dist_eq_norm]
    exact h.trans_lt (hN i hi j hj)
  choose G hG using hex
  have hlim : ∀ k n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i, N ≤ i → ∀ x,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (u i) x - G n x‖ ≤ ε := by
    intro k n ε hε
    obtain ⟨N, hN⟩ := hsemi k n ε hε
    refine ⟨N, fun i hi x => ?_⟩
    have ht : Tendsto (fun j => ‖x‖ ^ k *
        ‖iteratedFDeriv ℝ n (u i) x - iteratedFDeriv ℝ n (u j) x‖) atTop
        (𝓝 (‖x‖ ^ k * ‖iteratedFDeriv ℝ n (u i) x - G n x‖)) :=
      ((tendsto_const_nhds.sub (hG n x)).norm).const_mul _
    exact le_of_tendsto ht (eventually_atTop.2
      ⟨N, fun j hj => (hpt k n i j x).trans (hN i hi j hj).le⟩)
  have hunif : ∀ n : ℕ, TendstoUniformly (fun i x => iteratedFDeriv ℝ n (u i) x) (G n) atTop := by
    intro n
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hlim 0 n (ε / 2) (half_pos hε)
    refine eventually_atTop.2 ⟨N, fun i hi x => ?_⟩
    have h := hN i hi x
    rw [pow_zero, one_mul] at h
    rw [dist_comm, dist_eq_norm]
    exact h.trans_lt (half_lt_self hε)
  have hT : HasFTaylorSeriesUpTo ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => (G 0 x).curry0)
      (fun x n => G n x) := by
    refine ⟨fun _ => rfl, fun m _ x => ?_, fun m _ => ?_⟩
    · refine hasFDerivAt_of_tendstoUniformly (l := atTop)
        (f := fun i y => iteratedFDeriv ℝ m (u i) y)
        (f' := fun i y => (iteratedFDeriv ℝ (m + 1) (u i) y).curryLeft)
        (g' := fun y => (G (m + 1) y).curryLeft) ?_ ?_ (fun y => hG m y) x
      · refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
        filter_upwards [Metric.tendstoUniformly_iff.1 (hunif (m + 1)) ε hε] with i hi y
        have h := hi y
        rw [dist_eq_norm] at h ⊢
        have he : (G (m + 1) y).curryLeft - (iteratedFDeriv ℝ (m + 1) (u i) y).curryLeft =
            (G (m + 1) y - iteratedFDeriv ℝ (m + 1) (u i) y).curryLeft := rfl
        rw [he, ContinuousMultilinearMap.curryLeft_norm]
        exact h
      · intro i y
        exact ((u i).smooth ⊤).ftaylorSeries.fderiv m (by exact_mod_cast ENat.natCast_lt_top m) y
    · exact (hunif m).continuous (Frequently.of_forall fun i =>
        ((u i).smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast le_top))
  have hGe : ∀ (n : ℕ) (x : E), iteratedFDeriv ℝ n (fun x => (G 0 x).curry0) x = G n x :=
    fun n x => (hT.eq_iteratedFDeriv (by exact_mod_cast le_top) x).symm
  let f : SchwartzMap E F :=
    { toFun := fun x => (G 0 x).curry0
      smooth' := hT.contDiff
      decay' := by
        intro k n
        obtain ⟨N, hN⟩ := hlim k n 1 one_pos
        refine ⟨1 + SchwartzMap.seminorm ℝ k n (u N), fun x => ?_⟩
        rw [hGe]
        have h1 := hN N le_rfl x
        have h2 := SchwartzMap.le_seminorm ℝ k n (u N) x
        have h3 : ‖G n x‖ ≤ ‖iteratedFDeriv ℝ n (u N) x - G n x‖ +
            ‖iteratedFDeriv ℝ n (u N) x‖ := by
          rw [norm_sub_rev]
          exact norm_le_norm_sub_add _ _
        calc ‖x‖ ^ k * ‖G n x‖ ≤ ‖x‖ ^ k * (‖iteratedFDeriv ℝ n (u N) x - G n x‖ +
              ‖iteratedFDeriv ℝ n (u N) x‖) := by gcongr
          _ ≤ _ := by
            rw [mul_add]
            exact add_le_add h1 h2 }
  refine ⟨f, ((schwartz_withSeminorms ℝ E F).tendsto_nhds_atTop u f).2 ?_⟩
  rintro ⟨k, n⟩ ε hε
  obtain ⟨N, hN⟩ := hlim k n (ε / 2) (half_pos hε)
  refine ⟨N, fun i hi => ?_⟩
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine SchwartzMap.seminorm_le_bound ℝ k n _ (half_pos hε).le fun x => ?_
  have hs : (⇑(u i - f) : E → F) = ⇑(u i) - fun x => (G 0 x).curry0 := by
    ext y
    rfl
  rw [hs, iteratedFDeriv_sub_apply ((u i).smooth n).contDiffAt
    ((hT.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt), hGe]
  exact hN i hi x

lemma schwartz_baire {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    BaireSpace (SchwartzMap E F) := by
  have : CompleteSpace (SchwartzMap E F) := schwartz_complete
  have : (uniformity (SchwartzMap E F)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  infer_instance

/-- Countably many closed subspaces covering a Baire space: one of them is everything. -/
lemma exists_eq_top {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] [BaireSpace X]
    (K : ℕ → Submodule ℂ X) (hc : ∀ k, IsClosed (K k : Set X))
    (hcov : ∀ x, ∃ k, x ∈ K k) : ∃ k, K k = ⊤ := by
  obtain ⟨k, hk⟩ := nonempty_interior_of_iUnion_of_closed hc (iUnion_eq_univ_iff.2 hcov)
  exact ⟨k, Submodule.eq_top_of_nonempty_interior' _ hk⟩

/-- For a fixed engineering dimension one gap serves all fields and all test functions. -/
lemma uniform_in_dimension {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hT : T.Reconstructed) (P : ℕ → T.H.Operator)
    (h : ∀ (l : T.labels.carrier) (f : YangMills.TestFunction), ∃ k : ℕ,
      P k (T.theory.fields.field l f T.theory.fields.vacuum).1 = 0) (d : ℕ) :
    ∃ k : ℕ, ∀ (v : T.Field d) (f : YangMills.TestFunction),
      P k (T.theory.fields.field (T.toLabel d v) f T.theory.fields.vacuum).1 = 0 := by
  have : BaireSpace YangMills.TestFunction := schwartz_baire
  have step : ∀ v : T.Field d, ∃ k : ℕ, ∀ f : YangMills.TestFunction,
      P k (T.theory.fields.field (T.toLabel d v) f T.theory.fields.vacuum).1 = 0 := by
    intro v
    let K : ℕ → Submodule ℂ YangMills.TestFunction := fun k =>
      { carrier := {f | P k (T.theory.fields.field (T.toLabel d v) f T.theory.fields.vacuum).1 = 0}
        add_mem' := by
          intro a b ha hb
          simp only [mem_ofPred_eq] at ha hb ⊢
          simp [ha, hb]
        zero_mem' := by simp
        smul_mem' := by
          intro c a ha
          simp only [mem_ofPred_eq] at ha ⊢
          simp [ha] }
    have hK : ∀ k, IsClosed (K k : Set YangMills.TestFunction) := fun k =>
      isClosed_eq ((P k).continuous.comp
        (hT.wightman.w1.domain.tempered (T.toLabel d v) T.theory.fields.vacuum)) continuous_const
    obtain ⟨k, hk⟩ := exists_eq_top K hK (h (T.toLabel d v))
    refine ⟨k, fun f => ?_⟩
    have hf : f ∈ K k := by
      rw [hk]
      exact Submodule.mem_top
    exact hf
  let K : ℕ → Submodule ℂ (T.Field d) := fun k =>
    { carrier := {v | ∀ f : YangMills.TestFunction,
        P k (T.theory.fields.field (T.toLabel d v) f T.theory.fields.vacuum).1 = 0}
      add_mem' := by
        intro a b ha hb f
        have ha' := ha f
        have hb' := hb f
        simp [ha', hb']
      zero_mem' := by
        intro f
        simp
      smul_mem' := by
        intro c a ha f
        have ha' := ha f
        simp [ha'] }
  have : FiniteDimensional ℂ (T.Field d) := T.fieldFinite d
  have : CompleteSpace (T.Field d) := FiniteDimensional.complete ℂ (T.Field d)
  obtain ⟨k, hk⟩ := exists_eq_top K (fun k => (K k).closed_of_finiteDimensional) step
  refine ⟨k, fun v => ?_⟩
  have hv : v ∈ K k := by
    rw [hk]
    exact Submodule.mem_top
  exact hv

/-- A measure with no mass at times in `(0, b)` has Laplace decay at rate `b`. -/
lemma laplace_bound (μ : Measure Spacetime) [IsFiniteMeasure μ] (b : ℝ)
    (hz : μ {p | 0 < time p ∧ time p < b} = 0) (n : ℕ) :
    (∫ p in {p : Spacetime | 0 < time p}, Real.exp (-(n : ℝ) * 1 * time p) ∂μ) ≤
      μ.real {p : Spacetime | 0 < time p} * Real.exp (-b) ^ n := by
  have hae : ∀ᵐ p ∂μ, p ∈ {p : Spacetime | 0 < time p} →
      ‖Real.exp (-(n : ℝ) * 1 * time p)‖ ≤ Real.exp (-b) ^ n := by
    have hnot : ∀ᵐ p ∂μ, ¬ (0 < time p ∧ time p < b) := by
      rw [ae_iff]
      simpa only [not_not] using hz
    filter_upwards [hnot] with p hp hpos
    have hb : b ≤ time p := le_of_not_gt fun hlt => hp ⟨hpos, hlt⟩
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul, Real.exp_le_exp]
    have hm := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have hle := norm_setIntegral_le_of_norm_le_const_ae' (measure_lt_top μ _) hae
  exact (le_abs_self _).trans (hle.trans_eq (mul_comm _ _))

theorem main : H1 → H2 →
    OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 g C order T hn hg hreg hord hp hcurv hstress
  obtain ⟨k, hk⟩ := h2 g C order T hn hg hreg hord hp hcurv hstress
    (uniform_in_dimension T hp.reconstruction
      (fun k => T.theory.energyMomentum.projection
        {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)})
      (h1 g C order T hn hg hreg hord hp hcurv hstress))
  have hb : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  refine ⟨1 / ((k : ℝ) + 1) / 2, 1, Real.exp (-(1 / ((k : ℝ) + 1))), half_pos hb, one_pos,
    (Real.exp_pos _).le, Real.exp_lt_exp.2 (by linarith), fun l f => ?_⟩
  obtain ⟨⟨d, v⟩, hv⟩ := hp.reconstruction.covers l
  have hv' : T.toLabel d v = l := hv
  subst hv'
  refine ⟨_, laplace_bound _ _ ?_⟩
  have ht : Continuous time := (EuclideanSpace.proj timeAxis).continuous
  have hm : MeasurableSet {p : Spacetime | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)} :=
    (measurableSet_lt measurable_const ht.measurable).inter
      (measurableSet_lt ht.measurable measurable_const)
  have hd := T.theory.energyMomentum.diagonalIdentity hm
    (T.theory.fields.field (T.toLabel d v) f T.theory.fields.vacuum).1
  rw [hk d v f, inner_zero_right] at hd
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (Complex.ofReal_eq_zero.1 hd)

end

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2
