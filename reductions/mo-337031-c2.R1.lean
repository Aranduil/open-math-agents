import OMAStatements.S_mo_337031_c2
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_337031_c2
open scoped ENNReal Topology ContDiff

namespace OMA.R_mo_337031_c2_R1

noncomputable section

/-- Geometric p-rough paths for n >= 1, p >= 2, T > 0 are homeomorphic to a
nonempty Polish absolute retract with the discrete approximation property. -/
def H1 : Prop :=
  ∀ (n : ℕ) (p T : ℝ), 1 ≤ n → 2 ≤ p → 0 < T →
    ∃ (X : Type) (_ : MetricSpace X),
      Nonempty (@Homeomorph (Geometric n p T) X (variationTopology n p T) inferInstance) ∧
      Nonempty X ∧
      CompleteSpace X ∧
      SecondCountableTopology X ∧
      (∀ (Y : Type) [MetricSpace Y] (e : X → Y), Topology.IsClosedEmbedding e →
        ∃ r : Y → X, Continuous r ∧ Function.LeftInverse r e) ∧
      (∀ (K : ℕ → Type) [∀ k, TopologicalSpace (K k)] [∀ k, CompactSpace (K k)]
        (f : ∀ k, K k → X), (∀ k, Continuous (f k)) →
        ∀ ε : X → ℝ, Continuous ε → (∀ x, 0 < ε x) →
          ∃ g : ∀ k, K k → X, (∀ k, Continuous (g k)) ∧
            (∀ k z, dist (g k z) (f k z) < ε (f k z)) ∧
            ∀ x : X, ∃ δ : ℝ, 0 < δ ∧ ∀ i j, ∀ u : K i, ∀ v : K j,
              dist (g i u) x < δ → dist (g j v) x < δ → i = j)

/-- Torunczyk characterization of separable Hilbert space:
every nonempty separable completely metrizable absolute retract with the
discrete approximation property is homeomorphic to a Frechet space.
Easier than the root target because all rough-path analysis, iterated
integrals, Chen identities, nilpotent Lie groups, Carnot interpolation,
and p-variation estimates are discharged by R1 and H1, leaving only the
general-topology characterization theorem. -/
def H2 : Prop :=
  ∀ (X : Type) [MetricSpace X] [Nonempty X] [CompleteSpace X]
    [SecondCountableTopology X],
    (∀ (Y : Type) [MetricSpace Y] (e : X → Y), Topology.IsClosedEmbedding e →
      ∃ r : Y → X, Continuous r ∧ Function.LeftInverse r e) →
    (∀ (K : ℕ → Type) [∀ k, TopologicalSpace (K k)] [∀ k, CompactSpace (K k)]
      (f : ∀ k, K k → X), (∀ k, Continuous (f k)) →
      ∀ ε : X → ℝ, Continuous ε → (∀ x, 0 < ε x) →
        ∃ g : ∀ k, K k → X, (∀ k, Continuous (g k)) ∧
          (∀ k z, dist (g k z) (f k z) < ε (f k z)) ∧
          ∀ x : X, ∃ δ : ℝ, 0 < δ ∧ ∀ i j, ∀ u : K i, ∀ v : K j,
            dist (g i u) x < δ → dist (g j v) x < δ → i = j) →
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E) (_ : MetricSpace E)
      (_ : IsUniformAddGroup E) (_ : CompleteSpace E) (_ : ContinuousSMul ℝ E)
      (_ : LocallyConvexSpace ℝ E),
      Nonempty (X ≃ₜ E)

section Helpers


variable {n : ℕ} {p T : ℝ}

private def exponent (j : Fin ⌊p⌋₊) : ℝ := p / ((j.val : ℝ) + 1)

theorem exponent_one_le (hp : 1 ≤ p) (j : Fin ⌊p⌋₊) : 1 ≤ exponent j := by
  have hj : j.val + 1 ≤ ⌊p⌋₊ := j.isLt
  have hk : ((j.val : ℝ) + 1) ≤ p := by
    exact_mod_cast (le_trans (Nat.cast_le.mpr hj) (Nat.floor_le (by linarith : 0 ≤ p)) :
      ((j.val + 1 : ℕ) : ℝ) ≤ p)
  exact (le_div_iff₀ (by positivity)).2 (by simpa using hk)

private def Test (n : ℕ) (p T : ℝ) :=
  Σ j : Fin ⌊p⌋₊, (Fin (j.val + 1) → Fin n) ×
    (Σ m : ℕ, {I : Fin m → Segment T // ∀ a b, a < b → (I a).val.2 ≤ (I b).val.1})

private def sample (a : Test n p T) (X : Increments n p T) :
    PiLp (ENNReal.ofReal (exponent a.1)) (fun _ : Fin a.2.2.1 => ℝ) :=
  WithLp.toLp _ (fun i => X a.1 a.2.1 (a.2.2.2.val i))

private def testDist (a : Test n p T) (X Y : Increments n p T) : ℝ≥0∞ :=
  (ENNReal.ofReal (‖sample a X - sample a Y‖)) ^ (1 / ((a.1.val : ℝ) + 1))

private def variationEDist (X Y : Increments n p T) : ℝ≥0∞ :=
  ⨆ a : Test n p T, testDist a X Y

theorem testDist_formula (hp : 1 ≤ p) (a : Test n p T) (X Y : Increments n p T) :
    testDist a X Y =
      ENNReal.ofReal (∑ i : Fin a.2.2.1,
        |X a.1 a.2.1 (a.2.2.2.val i) - Y a.1 a.2.1 (a.2.2.2.val i)| ^ exponent a.1) ^
      (1 / p) := by
  have hq : 0 < exponent a.1 := lt_of_lt_of_le zero_lt_one (exponent_one_le hp a.1)
  have hs : (0 : ℝ) ≤ ∑ i : Fin a.2.2.1,
      |X a.1 a.2.1 (a.2.2.2.val i) - Y a.1 a.2.1 (a.2.2.2.val i)| ^ exponent a.1 :=
    Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
  rw [testDist, PiLp.norm_eq_sum (by simpa [ENNReal.toReal_ofReal hq.le] using hq)]
  simp only [PiLp.sub_apply, sample, Real.norm_eq_abs,
    ENNReal.toReal_ofReal hq.le]
  rw [← ENNReal.ofReal_rpow_of_nonneg (p := 1 / exponent a.1) hs (by positivity), ← ENNReal.rpow_mul]
  congr 1
  have hk : (a.1.val : ℝ) + 1 ≠ 0 := by positivity
  have hn : p ≠ 0 := by linarith
  unfold exponent
  field_simp

theorem variationEDist_self (hp : 1 ≤ p) (X : Increments n p T) :
    variationEDist X X = 0 := by
  refine le_antisymm ?_ bot_le
  apply iSup_le
  intro a
  have hq : exponent a.1 ≠ 0 := (lt_of_lt_of_le zero_lt_one (exponent_one_le hp a.1)).ne'
  have hpow : 0 < 1 / p := by positivity
  simp [testDist_formula hp, Real.zero_rpow hq, (show 0 < p by linarith)]

theorem variationEDist_comm (hp : 1 ≤ p) (X Y : Increments n p T) :
    variationEDist X Y = variationEDist Y X := by
  apply iSup_congr
  intro a
  simp only [testDist_formula hp]
  simp_rw [abs_sub_comm (X a.1 a.2.1 _) (Y a.1 a.2.1 _)]

theorem testDist_triangle (hp : 1 ≤ p) (a : Test n p T) (X Y Z : Increments n p T) :
    testDist a X Z ≤ testDist a X Y + testDist a Y Z := by
  haveI : Fact (1 ≤ ENNReal.ofReal (exponent a.1)) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal (exponent_one_le hp a.1)⟩
  have hh : 0 ≤ 1 / ((a.1.val : ℝ) + 1) := by positivity
  have hb : 1 / ((a.1.val : ℝ) + 1) ≤ 1 := by
    apply div_le_one_of_le₀
    · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    · positivity
  unfold testDist
  calc
    _ ≤ (ENNReal.ofReal (‖sample a X - sample a Y‖ + ‖sample a Y - sample a Z‖)) ^
        (1 / ((a.1.val : ℝ) + 1)) :=
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by
        simpa only [dist_eq_norm] using dist_triangle (sample a X) (sample a Y) (sample a Z))) hh
    _ ≤ _ := by
      rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact ENNReal.rpow_add_le_add_rpow _ _ hh hb

theorem variationEDist_triangle (hp : 1 ≤ p) (X Y Z : Increments n p T) :
    variationEDist X Z ≤ variationEDist X Y + variationEDist Y Z := by
  apply iSup_le
  intro a
  exact (testDist_triangle hp a _ _ _).trans
    (add_le_add (le_iSup (fun b => testDist b X Y) a) (le_iSup (fun b => testDist b Y Z) a))

theorem variationEDist_eval_le (hp : 1 ≤ p) (X Y : Increments n p T)
    (j : Fin ⌊p⌋₊) (w : Fin (j.val + 1) → Fin n) (I : Segment T) :
    ENNReal.ofReal |X j w I - Y j w I| ^ (1 / ((j.val : ℝ) + 1)) ≤ variationEDist X Y := by
  let a : Test n p T := ⟨j, w, 1, ⟨fun _ => I, fun b c h => (not_lt_of_ge (Subsingleton.elim b c).ge h).elim⟩⟩
  refine le_trans (le_of_eq ?_) (le_iSup (fun b => testDist b X Y) a)
  rw [testDist_formula hp]
  simp only [a, Fin.sum_univ_one]
  rw [← ENNReal.ofReal_rpow_of_nonneg (p := exponent j) (abs_nonneg _)
    (zero_le_one.trans (exponent_one_le hp j)), ← ENNReal.rpow_mul]
  congr 1
  unfold exponent
  have hk : (j.val : ℝ) + 1 ≠ 0 := by positivity
  have hn : p ≠ 0 := by linarith
  field_simp

private def variationEMetric (hp : 1 ≤ p) : EMetricSpace (Increments n p T) where
  toPseudoEMetricSpace := PseudoEMetricSpace.ofEDist variationEDist
    (variationEDist_self hp) (variationEDist_comm hp) (variationEDist_triangle hp)
  eq_of_edist_eq_zero := by
    intro X Y h
    funext j w I
    have hle := variationEDist_eval_le hp X Y j w I
    change variationEDist X Y = 0 at h
    rw [h, ← ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / ((j.val : ℝ) + 1)),
      ENNReal.rpow_le_rpow_iff (by positivity)] at hle
    exact sub_eq_zero.mp (by simpa using hle)


theorem variationEDist_le (hp : 1 ≤ p) (X Y : Increments n p T)
    {b : ℝ} (hb : 0 ≤ b) :
    variationEDist X Y ≤ ENNReal.ofReal b ^ (1 / p) ↔
      ∀ a : Test n p T, (∑ i : Fin a.2.2.1,
        |X a.1 a.2.1 (a.2.2.2.val i) - Y a.1 a.2.1 (a.2.2.2.val i)| ^ exponent a.1) ≤ b := by
  have hp' : 0 < 1 / p := by positivity
  simp only [variationEDist, iSup_le_iff, testDist_formula hp, ENNReal.rpow_le_rpow_iff hp',
    ENNReal.ofReal_le_ofReal_iff hb]

theorem near_iff (hp : 1 ≤ p) (X Y : Increments n p T) {ε : ℝ} :
    near X Y ε ↔ variationEDist X Y < ENNReal.ofReal ε ^ (1 / p) := by
  have hpow : 0 < 1 / p := by positivity
  constructor
  · rintro ⟨b, hb, hlt, h⟩
    refine lt_of_le_of_lt ((variationEDist_le hp X Y hb).2 fun a => ?_) ?_
    · exact h a.1 a.2.1 a.2.2.1 _ a.2.2.2.property
    · exact (ENNReal.rpow_lt_rpow_iff hpow).2 ((ENNReal.ofReal_lt_ofReal_iff (hb.trans_lt hlt)).2 hlt)
  · intro h
    have hε : 0 < ε := by
      by_contra! hn
      rw [ENNReal.ofReal_eq_zero.mpr hn, ENNReal.zero_rpow_of_pos hpow] at h
      exact not_lt_zero h
    have hh : variationEDist X Y ^ p < ENNReal.ofReal ε := by
      rw [← ENNReal.rpow_lt_rpow_iff hpow, ← ENNReal.rpow_mul, mul_one_div_cancel (by linarith : p ≠ 0),
        ENNReal.rpow_one]
      exact h
    obtain ⟨b, hb, h₁, h₂⟩ := ENNReal.lt_iff_exists_real_btwn.mp hh
    refine ⟨b, hb, (ENNReal.ofReal_lt_ofReal_iff hε).1 h₂, ?_⟩
    intro j w m I hI
    have hd := (ENNReal.rpow_lt_rpow_iff hpow).2 h₁
    rw [← ENNReal.rpow_mul, mul_one_div_cancel (by linarith : p ≠ 0), ENNReal.rpow_one] at hd
    exact (variationEDist_le hp X Y hb).1 hd.le ⟨j, w, m, I, hI⟩

open Filter in
theorem variationComplete (hp : 1 ≤ p) :
    @CompleteSpace (Increments n p T) (variationEMetric hp).toUniformSpace := by
  letI := variationEMetric (n := n) (T := T) hp
  letI : UniformSpace (Increments n p T) := (variationEMetric hp).toUniformSpace
  letI : TopologicalSpace (Increments n p T) := (variationEMetric hp).toUniformSpace.toTopologicalSpace
  apply UniformSpace.complete_of_cauchySeq_tendsto
  intro u hu
  have hc (j : Fin ⌊p⌋₊) (w : Fin (j.val + 1) → Fin n) (I : Segment T) :
      CauchySeq (fun m => u m j w I) := by
    apply Metric.cauchySeq_iff.2
    intro ε hε
    let k : ℝ := 1 / ((j.val : ℝ) + 1)
    have hk : 0 < k := by dsimp [k]; positivity
    have hb : 0 < ENNReal.ofReal ε ^ k :=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hε) ENNReal.ofReal_ne_top
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 hu _ hb
    refine ⟨N, fun a ha b hb' => ?_⟩
    have hh := (variationEDist_eval_le hp (u a) (u b) j w I).trans_lt (hN a ha b hb')
    exact (ENNReal.ofReal_lt_ofReal_iff hε).1 ((ENNReal.rpow_lt_rpow_iff hk).1 hh)
  choose X hX using fun j w I => cauchySeq_tendsto_of_complete (hc j w I)
  refine ⟨X, EMetric.tendsto_atTop.2 ?_⟩
  intro ε hε
  obtain ⟨r, hr₀, hrε⟩ := exists_between hε
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 hu r hr₀
  refine ⟨N, fun a ha => lt_of_le_of_lt (iSup_le fun test => ?_) hrε⟩
  have hsum :
      Tendsto (fun b => ∑ i : Fin test.2.2.1,
        |u a test.1 test.2.1 (test.2.2.2.val i) - u b test.1 test.2.1 (test.2.2.2.val i)| ^
          exponent test.1) atTop
        (𝓝 (∑ i : Fin test.2.2.1,
          |u a test.1 test.2.1 (test.2.2.2.val i) - X test.1 test.2.1 (test.2.2.2.val i)| ^
            exponent test.1)) := by
    apply tendsto_finsetSum
    intro i _
    refine ((tendsto_const_nhds.sub (hX test.1 test.2.1 _)).abs).rpow_const ?_
    exact Or.inr (zero_le_one.trans (exponent_one_le hp test.1))
  have htest : Tendsto (fun b => testDist test (u a) (u b)) atTop
      (𝓝 (testDist test (u a) X)) := by
    simp only [testDist_formula hp]
    exact (ENNReal.continuous_rpow_const.tendsto _).comp
      ((ENNReal.continuous_ofReal.tendsto _).comp hsum)
  apply le_of_tendsto htest
  filter_upwards [eventually_ge_atTop N] with b hb
  exact (le_iSup (fun test => testDist test (u a) (u b)) test).trans (hN a ha b hb).le


theorem small_radius (hp : 1 ≤ p) {d : ℝ≥0∞} (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε ^ (1 / p) < d := by
  obtain ⟨r, hr, hpos, hlt⟩ := ENNReal.lt_iff_exists_real_btwn.1 hd
  have hr' := ENNReal.ofReal_pos.1 hpos
  refine ⟨r ^ p, Real.rpow_pos_of_pos hr' _, ?_⟩
  rw [← ENNReal.ofReal_rpow_of_nonneg hr (by linarith : 0 ≤ p),
    ← ENNReal.rpow_mul, mul_one_div_cancel (by linarith : p ≠ 0), ENNReal.rpow_one]
  exact hlt

private def smoothLifts (n : ℕ) (p T : ℝ) : Set (Increments n p T) :=
  {X | ∃ x : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (x i)) ∧ X = lift p T x}

theorem geometric_iff_closure (hp : 1 ≤ p) (X : Increments n p T) :
    (∀ ε : ℝ, 0 < ε → ∃ x : Fin n → ℝ → ℝ,
      (∀ i, ContDiff ℝ ∞ (x i)) ∧ near X (lift p T x) ε) ↔
    X ∈ @closure _ (variationEMetric hp).toUniformSpace.toTopologicalSpace (smoothLifts n p T) := by
  letI := variationEMetric (n := n) (T := T) hp
  letI : TopologicalSpace (Increments n p T) := (variationEMetric hp).toUniformSpace.toTopologicalSpace
  rw [EMetric.mem_closure_iff]
  constructor
  · intro h δ hδ
    obtain ⟨ε, hε, hsmall⟩ := small_radius hp hδ
    obtain ⟨x, hx, hnear⟩ := h ε hε
    exact ⟨lift p T x, ⟨x, hx, rfl⟩, ((near_iff hp _ _).1 hnear).trans hsmall⟩
  · intro h ε hε
    have hpos : 0 < ENNReal.ofReal ε ^ (1 / p) :=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hε) ENNReal.ofReal_ne_top
    obtain ⟨Y, ⟨x, hx, rfl⟩, hlt⟩ := h _ hpos
    exact ⟨x, hx, (near_iff hp _ _).2 hlt⟩

private def geometricEMetric (n : ℕ) (p T : ℝ) (hp : 1 ≤ p) : EMetricSpace (Geometric n p T) :=
  letI := variationEMetric (n := n) (T := T) hp
  inferInstanceAs (EMetricSpace (Subtype _))

theorem topology_eq (n : ℕ) (p T : ℝ) (hp : 1 ≤ p) :
    variationTopology n p T = (geometricEMetric n p T hp).toUniformSpace.toTopologicalSpace := by
  letI := geometricEMetric n p T hp
  letI : TopologicalSpace (Geometric n p T) :=
    (geometricEMetric n p T hp).toUniformSpace.toTopologicalSpace
  have hball (X : Geometric n p T) (ε : ℝ) :
      {Y : Geometric n p T | near X.val Y.val ε} =
        EMetric.ball X (ENNReal.ofReal ε ^ (1 / p)) := by
    ext Y
    change near X.val Y.val ε ↔ variationEDist Y.val X.val < _
    rw [variationEDist_comm hp Y.val X.val]
    exact near_iff hp _ _
  apply le_antisymm
  · intro U hU
    rw [EMetric.isOpen_iff] at hU
    have hc (X : Geometric n p T) (ε : ℝ) (hε : 0 < ε) :
        @IsOpen _ (variationTopology n p T) (EMetric.ball X (ENNReal.ofReal ε ^ (1 / p))) := by
      rw [← hball]
      exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨X, ε, hε, rfl⟩
    have hs : U = ⋃ X : U, ⋃ ε : {ε : ℝ // 0 < ε ∧
        EMetric.ball X.val (ENNReal.ofReal ε ^ (1 / p)) ⊆ U},
        EMetric.ball X.val (ENNReal.ofReal ε.val ^ (1 / p)) := by
      ext X
      simp only [Set.mem_iUnion]
      constructor
      · intro hX
        obtain ⟨d, hd, hdU⟩ := hU X hX
        obtain ⟨ε, hε, he⟩ := small_radius hp hd
        exact ⟨⟨X, hX⟩, ⟨ε, hε, (EMetric.ball_subset_ball he.le).trans hdU⟩,
          EMetric.mem_ball_self (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hε) ENNReal.ofReal_ne_top)⟩
      · rintro ⟨Y, ε, h⟩
        exact ε.property.2 h
    rw [hs]
    letI : TopologicalSpace (Geometric n p T) := variationTopology n p T
    exact isOpen_iUnion fun X => isOpen_iUnion fun ε => hc X.val ε.val ε.property.1
  · apply TopologicalSpace.le_generateFrom_iff_subset_isOpen.2
    rintro U ⟨X, ε, _, rfl⟩
    rw [hball]
    exact EMetric.isOpen_ball (x := X) (ε := ENNReal.ofReal ε ^ (1 / p))

theorem geometricComplete (n : ℕ) (p T : ℝ) (hp : 1 ≤ p) :
    @CompleteSpace (Geometric n p T) (geometricEMetric n p T hp).toUniformSpace := by
  letI := variationEMetric (n := n) (T := T) hp
  letI : UniformSpace (Increments n p T) := (variationEMetric hp).toUniformSpace
  letI : TopologicalSpace (Increments n p T) := (variationEMetric hp).toUniformSpace.toTopologicalSpace
  haveI : CompleteSpace (Increments n p T) := variationComplete hp
  have hclosed : IsClosed {X : Increments n p T | ∀ ε : ℝ, 0 < ε →
      ∃ x : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (x i)) ∧ near X (lift p T x) ε} := by
    convert (isClosed_closure (s := smoothLifts n p T)) using 1
    ext X
    exact geometric_iff_closure hp X
  exact hclosed.completeSpace_coe

theorem geometric_completelyMetrizable (n : ℕ) (p T : ℝ) (hp : 1 ≤ p) :
    @TopologicalSpace.IsCompletelyMetrizableSpace (Geometric n p T) (variationTopology n p T) := by
  rw [topology_eq n p T hp]
  letI := geometricEMetric n p T hp
  letI : TopologicalSpace (Geometric n p T) :=
    (geometricEMetric n p T hp).toUniformSpace.toTopologicalSpace
  letI : UniformSpace (Geometric n p T) := (geometricEMetric n p T hp).toUniformSpace
  haveI : @CompleteSpace (Geometric n p T) (geometricEMetric n p T hp).toUniformSpace :=
    geometricComplete n p T hp
  infer_instance


theorem level_one_index (h : p < 2) (j : Fin ⌊p⌋₊) : j.val = 0 := by
  by_cases hp : 0 ≤ p
  · have hf : ⌊p⌋₊ < 2 := (Nat.floor_lt hp).2 (by exact_mod_cast h)
    omega
  · have hf : ⌊p⌋₊ = 0 := Nat.floor_of_nonpos (le_of_not_ge hp)
    omega
theorem lift_level_one (h : p < 2) (x : Fin n → ℝ → ℝ)
    (hx : ∀ i, ContDiff ℝ ∞ (x i)) (j : Fin ⌊p⌋₊) (w : Fin (j.val + 1) → Fin n)
    (I : Segment T) :
    lift p T x j w I = x (w 0) I.val.2 - x (w 0) I.val.1 := by
  have hj := level_one_index h j
  unfold lift
  generalize j.val = k at *
  subst k
  simp only [coord, one_mul, show (Fin.last 0 : Fin 1) = 0 from rfl]
  apply intervalIntegral.integral_deriv_eq_sub
  · intro t _
    exact ((hx (w 0)).differentiable (by simp)) t
  · exact ((hx (w 0)).continuous_deriv (by simp)).intervalIntegrable _ _

theorem variation_sub_zero (X Y : Increments n p T) :
    variationEDist X Y = variationEDist (X - Y) 0 := by
  apply iSup_congr
  intro a
  have h : sample a (X - Y) = sample a X - sample a Y := rfl
  have hz : sample a 0 = 0 := rfl
  rw [testDist, testDist, h, hz, sub_zero]

theorem variation_add_le (hp : 1 ≤ p) (X Y U V : Increments n p T) :
    variationEDist (X + Y) (U + V) ≤ variationEDist X U + variationEDist Y V := by
  have h₁ : X + Y - (U + Y) = X - U := by abel
  have h₂ : U + Y - (U + V) = Y - V := by abel
  have h₃ := variationEDist_triangle hp (X + Y) (U + Y) (U + V)
  rw [variation_sub_zero (X + Y) (U + Y), variation_sub_zero (U + Y) (U + V),
    h₁, h₂, ← variation_sub_zero X U, ← variation_sub_zero Y V] at h₃
  exact h₃

theorem level_one_smul_dist (hp : 1 ≤ p) (h : p < 2) (r : ℝ) (X Y : Increments n p T) :
    variationEDist (r • X) (r • Y) = ENNReal.ofReal |r| * variationEDist X Y := by
  rw [variationEDist, variationEDist, ENNReal.mul_iSup]
  apply iSup_congr
  intro a
  haveI : Fact (1 ≤ ENNReal.ofReal (exponent a.1)) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal (exponent_one_le hp a.1)⟩
  have hx (Z : Increments n p T) : sample a (r • Z) = r • sample a Z := rfl
  simp only [testDist, level_one_index h a.1, Nat.cast_zero, zero_add, div_one,
    ENNReal.rpow_one, hx, ← smul_sub, norm_smul, Real.norm_eq_abs,
    ENNReal.ofReal_mul (abs_nonneg r)]

theorem geometric_approx (hp : 1 ≤ p) (X : Increments n p T) :
    (∀ ε : ℝ, 0 < ε → ∃ x : Fin n → ℝ → ℝ,
      (∀ i, ContDiff ℝ ∞ (x i)) ∧ near X (lift p T x) ε) ↔
    ∀ d : ℝ≥0∞, 0 < d → ∃ Y ∈ smoothLifts n p T, variationEDist X Y < d := by
  letI := variationEMetric (n := n) (T := T) hp
  letI : TopologicalSpace (Increments n p T) := (variationEMetric hp).toUniformSpace.toTopologicalSpace
  exact (geometric_iff_closure hp X).trans EMetric.mem_closure_iff

private def levelOneSubmodule (n : ℕ) (p T : ℝ) (hp : 1 ≤ p) (h : p < 2) :
    Submodule ℝ (Increments n p T) where
  carrier := {X | ∀ ε : ℝ, 0 < ε → ∃ x : Fin n → ℝ → ℝ,
    (∀ i, ContDiff ℝ ∞ (x i)) ∧ near X (lift p T x) ε}
  zero_mem' := by
    apply (geometric_approx hp _).2
    intro d hd
    have hz : lift p T (fun _ : Fin n => fun _ => 0) = 0 := by
      funext j w I
      rw [lift_level_one h _ (fun _ => contDiff_const)]
      simp
    exact ⟨0, ⟨_, fun _ => contDiff_const, hz.symm⟩, (variationEDist_self hp _).symm ▸ hd⟩
  add_mem' := by
    intro X Y hX hY
    apply (geometric_approx hp _).2
    intro d hd
    obtain ⟨r, _, hr, hrd⟩ := ENNReal.lt_iff_exists_real_btwn.1 hd
    have hhalf : 0 < (ENNReal.ofReal (r / 2)) := ENNReal.ofReal_pos.2 (by
      have := ENNReal.ofReal_pos.1 hr
      linarith)
    obtain ⟨_, ⟨x, hx, rfl⟩, hxd⟩ := (geometric_approx hp X).1 hX _ hhalf
    obtain ⟨_, ⟨y, hy, rfl⟩, hyd⟩ := (geometric_approx hp Y).1 hY _ hhalf
    have hxy : lift p T (fun i => x i + y i) = lift p T x + lift p T y := by
      funext j w I
      change lift p T (fun i => x i + y i) j w I = lift p T x j w I + lift p T y j w I
      rw [lift_level_one h (fun i => x i + y i) (fun i => (hx i).add (hy i)), lift_level_one h x hx,
        lift_level_one h y hy]
      simp only [Pi.add_apply]
      ring
    refine ⟨_, ⟨_, fun i => (hx i).add (hy i), hxy.symm⟩,
      (variation_add_le hp X Y _ _).trans_lt ?_⟩
    have hsum : ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) = ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_add (ENNReal.ofReal_pos.1 hhalf).le (ENNReal.ofReal_pos.1 hhalf).le]
      congr 1
      ring
    exact (add_le_add hxd.le hyd.le).trans_lt ((hsum.symm ▸ hrd))
  smul_mem' := by
    intro r X hX
    apply (geometric_approx hp _).2
    intro d hd
    let c : ℝ≥0∞ := ENNReal.ofReal |r| + 1
    have hc : c ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩
    have hcp : c ≠ 0 := ne_of_gt (by dsimp [c]; positivity)
    obtain ⟨_, ⟨x, hx, rfl⟩, hdist⟩ := (geometric_approx hp X).1 hX (d / c)
      (ENNReal.div_pos hd.ne' hc)
    have hl : lift p T (fun i => r • x i) = r • lift p T x := by
      funext j w I
      change lift p T (fun i => r • x i) j w I = r * lift p T x j w I
      rw [lift_level_one h (fun i => r • x i) (fun i => (hx i).const_smul r), lift_level_one h x hx]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    refine ⟨_, ⟨_, fun i => (hx i).const_smul r, hl.symm⟩, ?_⟩
    rw [level_one_smul_dist hp h]
    exact (mul_le_mul' (le_self_add) le_rfl).trans_lt
      (by simpa only [mul_comm] using (ENNReal.lt_div_iff_mul_lt (Or.inl hcp) (Or.inl hc)).1 hdist)

theorem sum_segment_lengths (T : ℝ) (m : ℕ) (I : Fin m → Segment T)
    (hs : ∀ a b, a < b → (I a).val.2 ≤ (I b).val.1) (L : ℝ) (hLT : L ≤ T)
    (hL : ∀ a, L ≤ (I a).val.1) :
    ∑ i, ((I i).val.2 - (I i).val.1) ≤ T - L := by
  induction m generalizing L with
  | zero => simpa using sub_nonneg.2 hLT
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have htail := ih (fun i => I i.succ) (fun a b h => hs _ _ (Fin.succ_lt_succ_iff.2 h))
      (I 0).val.2 (I 0).property.2.2 (fun a => hs 0 a.succ (Fin.succ_pos a))
    linarith [hL 0]

theorem smooth_level_one_finite (hp : 1 ≤ p) (h : p < 2) (hT : 0 < T)
    (Y : Increments n p T) (hY : Y ∈ smoothLifts n p T) :
    variationEDist Y 0 ≠ ⊤ := by
  obtain ⟨x, hx, rfl⟩ := hY
  have hcont : Continuous (fun z : ℝ => fun i : Fin n => deriv (x i) z) :=
    continuous_pi fun i => (hx i).continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) T) hcont.continuousOn
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hT.le⟩)
  have hb (j : Fin ⌊p⌋₊) (w : Fin (j.val + 1) → Fin n) (I : Segment T) :
      |lift p T x j w I| ≤ C * (I.val.2 - I.val.1) := by
    rw [lift_level_one h x hx]
    have hder (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) : ‖deriv (x (w 0)) t‖ ≤ C :=
      (norm_le_pi_norm (fun i => deriv (x i) t) (w 0)).trans (hC t ht)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 I.property.2.1.le)] using
      (Convex.norm_image_sub_le_of_norm_deriv_le
        (fun t _ => ((hx (w 0)).differentiable (by simp)) t) hder (convex_Icc (0 : ℝ) T)
        ⟨I.property.1, I.property.2.1.le.trans I.property.2.2⟩
        ⟨I.property.1.trans I.property.2.1.le, I.property.2.2⟩)
  let B := C ^ p * T ^ (p - 1) * T
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
    ((variationEDist_le hp _ _ hB).2 fun a => ?_)
  simp only [Pi.zero_apply, sub_zero, exponent, level_one_index h a.1, Nat.cast_zero, zero_add, div_one]
  let L (i : Fin a.2.2.1) := (a.2.2.2.val i).val.2 - (a.2.2.2.val i).val.1
  have hlen (i) : 0 < L i := sub_pos.2 (a.2.2.2.val i).property.2.1
  calc
    _ ≤ ∑ i, C ^ p * T ^ (p - 1) * L i := by
      apply Finset.sum_le_sum
      intro i _
      have hi : L i ≤ T := by
        dsimp [L]
        linarith [(a.2.2.2.val i).property.1, (a.2.2.2.val i).property.2.2]
      calc
        _ ≤ (C * L i) ^ p := Real.rpow_le_rpow (abs_nonneg _) (hb _ _ _) (by linarith)
        _ = C ^ p * (L i ^ (p - 1) * L i) := by
          rw [Real.mul_rpow hC₀ (hlen i).le, ← Real.rpow_add_one (hlen i).ne', sub_add_cancel]
        _ ≤ _ := by
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (hlen i).le
          exact Real.rpow_le_rpow (hlen i).le hi (sub_nonneg.2 hp)
    _ ≤ B := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (by simpa [L] using (sum_segment_lengths T _ _ a.2.2.2.property 0 hT.le
          (fun i => (a.2.2.2.val i).property.1))) (by positivity)


theorem geometric_level_one_finite (hp : 1 ≤ p) (h : p < 2) (hT : 0 < T)
    (X : Geometric n p T) :
    variationEDist X.val 0 ≠ ⊤ := by
  obtain ⟨Y, hY, hXY⟩ := (geometric_approx hp X.val).1 X.property 1 zero_lt_one
  exact ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨(hXY.trans_le le_top).ne, smooth_level_one_finite hp h hT _ hY⟩)
    (variationEDist_triangle hp _ _ _)

private abbrev LevelOne (n : ℕ) (p T : ℝ) (hp : 1 ≤ p) (h : p < 2) :=
  ↥(levelOneSubmodule n p T hp h)

private instance levelOneNorm (hp : 1 ≤ p) (h : p < 2) : Norm (LevelOne n p T hp h) :=
  ⟨fun X => (variationEDist X.val 0).toReal⟩

theorem levelOneCore (hp : 1 ≤ p) (h : p < 2) (hT : 0 < T) :
    NormedSpace.Core ℝ (LevelOne n p T hp h) where
  norm_nonneg _ := ENNReal.toReal_nonneg
  norm_smul r X := by
    change (variationEDist (r • X.val) 0).toReal = ‖r‖ * (variationEDist X.val 0).toReal
    have he := level_one_smul_dist hp h r X.val 0
    rw [smul_zero] at he
    rw [he, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs]
  norm_triangle X Y := by
    change (variationEDist (X.val + Y.val) 0).toReal ≤
      (variationEDist X.val 0).toReal + (variationEDist Y.val 0).toReal
    have hf (Z : LevelOne n p T hp h) := geometric_level_one_finite hp h hT ⟨Z.val, Z.property⟩
    rw [← ENNReal.toReal_add (hf X) (hf Y)]
    apply ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf X, hf Y⟩)
    simpa only [zero_add] using variation_add_le hp X.val Y.val 0 0
  norm_eq_zero_iff X := by
    constructor
    swap
    · rintro rfl
      change (variationEDist (0 : Increments n p T) 0).toReal = 0
      simp [variationEDist_self hp]
    intro hd
    change (variationEDist X.val 0).toReal = 0 at hd
    have hf := geometric_level_one_finite hp h hT (⟨X.val, X.property⟩ : Geometric n p T)
    have hz : variationEDist X.val 0 = 0 := by
      rw [← ENNReal.ofReal_toReal hf, hd, ENNReal.ofReal_zero]
    letI := variationEMetric (n := n) (T := T) hp
    exact Subtype.ext ((edist_eq_zero (x := X.val) (y := 0)).mp hz)

theorem level_one_homeomorph (n : ℕ) (p T : ℝ) (hp : 1 ≤ p) (h : p < 2) (hT : 0 < T) :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E) (_ : MetricSpace E)
        (_ : IsUniformAddGroup E) (_ : CompleteSpace E) (_ : ContinuousSMul ℝ E)
        (_ : LocallyConvexSpace ℝ E),
        Nonempty (@Homeomorph (Geometric n p T) E (variationTopology n p T) inferInstance) := by
  let E := LevelOne n p T hp h
  let normed : NormedAddCommGroup E := NormedAddCommGroup.ofCore (levelOneCore hp h hT)
  letI : NormedAddCommGroup E := normed
  letI : MetricSpace E := normed.toMetricSpace
  letI : UniformSpace E := normed.toMetricSpace.toUniformSpace
  letI : TopologicalSpace E := normed.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : NormedSpace ℝ E := NormedSpace.ofCore (levelOneCore hp h hT)
  letI := geometricEMetric n p T hp
  letI : UniformSpace (Geometric n p T) := (geometricEMetric n p T hp).toUniformSpace
  letI : TopologicalSpace (Geometric n p T) :=
    (geometricEMetric n p T hp).toUniformSpace.toTopologicalSpace
  haveI : CompleteSpace (Geometric n p T) := geometricComplete n p T hp
  let e : Geometric n p T ≃ᵢ E :=
    { toFun := fun X => ⟨X.val, X.property⟩
      invFun := fun X => ⟨X.val, X.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      isometry_toFun := by
        intro X Y
        rw [edist_dist]
        change ENNReal.ofReal ((variationEDist (-X.val + Y.val) 0).toReal) =
          variationEDist X.val Y.val
        have hsub : -X.val + Y.val = Y.val - X.val := by abel
        rw [hsub, ← variation_sub_zero, variationEDist_comm hp Y.val X.val,
          ENNReal.ofReal_toReal]
        have hf := geometric_level_one_finite (n := n) hp h hT
        exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hf X, hf Y⟩)
          (by simpa only [variationEDist_comm hp 0 Y.val] using variationEDist_triangle hp X.val 0 Y.val) }
  haveI : CompleteSpace E := e.completeSpace_iff.mp inferInstance
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_⟩
  rw [topology_eq n p T hp]
  exact ⟨e.toHomeomorph⟩


theorem zero_dimension_homeomorph (p T : ℝ) (hp : 1 ≤ p) :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E) (_ : MetricSpace E)
        (_ : IsUniformAddGroup E) (_ : CompleteSpace E) (_ : ContinuousSMul ℝ E)
        (_ : LocallyConvexSpace ℝ E),
        Nonempty (@Homeomorph (Geometric 0 p T) E (variationTopology 0 p T) inferInstance) := by
  let X : Geometric 0 p T := ⟨lift p T Fin.elim0, fun ε hε =>
    ⟨Fin.elim0, (fun i => Fin.elim0 i), (near_iff hp _ _).2 (by
      rw [variationEDist_self hp]
      exact ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hε) ENNReal.ofReal_ne_top)⟩⟩
  haveI : Subsingleton (Geometric 0 p T) := ⟨fun a b => Subtype.ext (by
    funext j w
    exact (Fin.elim0 (w 0)))⟩
  letI : TopologicalSpace (Geometric 0 p T) := variationTopology 0 p T
  refine ⟨Fin 0 → ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ?_⟩
  exact ⟨{ toFun := fun _ => 0
           invFun := fun _ => X
           left_inv := fun _ => Subsingleton.elim _ _
           right_inv := fun _ => Subsingleton.elim _ _
           continuous_toFun := continuous_const
           continuous_invFun := continuous_const }⟩

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_mo_337031_c2.main := by
  intro h1 h2 n p T hp hT
  by_cases hn : n = 0
  · subst hn
    exact zero_dimension_homeomorph p T hp
  · by_cases hp2 : p < 2
    · exact level_one_homeomorph n p T hp hp2 hT
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hp2_ge : 2 ≤ p := le_of_not_gt hp2
      rcases h1 n p T hn1 hp2_ge hT with ⟨X, mX, ⟨e₁⟩, hne, hcomp, hsc, har, hdap⟩
      rcases @h2 X mX hne hcomp hsc har hdap with
        ⟨E, h1E, h2E, h3E, h4E, h5E, h6E, h7E, ⟨e₂⟩⟩
      exact ⟨E, h1E, h2E, h3E, h4E, h5E, h6E, h7E,
        ⟨@Homeomorph.trans (Geometric n p T) X E (variationTopology n p T)
          mX.toUniformSpace.toTopologicalSpace h3E.toUniformSpace.toTopologicalSpace e₁ e₂⟩⟩

end

end OMA.R_mo_337031_c2_R1
