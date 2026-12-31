import OMAReductions.R_mo_337031_c2_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_337031_c2
open scoped ENNReal Topology ContDiff
namespace OMA.P_mo_337031_c2
noncomputable section

variable {n : ℕ} {p T : ℝ}

def exponent (j : Fin ⌊p⌋₊) : ℝ := p / ((j.val : ℝ) + 1)

theorem exponent_one_le (hp : 1 ≤ p) (j : Fin ⌊p⌋₊) : 1 ≤ exponent j := by
  have hj : j.val + 1 ≤ ⌊p⌋₊ := j.isLt
  have hk : ((j.val : ℝ) + 1) ≤ p := by
    exact_mod_cast (le_trans (Nat.cast_le.mpr hj) (Nat.floor_le (by linarith : 0 ≤ p)) :
      ((j.val + 1 : ℕ) : ℝ) ≤ p)
  exact (le_div_iff₀ (by positivity)).2 (by simpa using hk)

def Test (n : ℕ) (p T : ℝ) :=
  Σ j : Fin ⌊p⌋₊, (Fin (j.val + 1) → Fin n) ×
    (Σ m : ℕ, {I : Fin m → Segment T // ∀ a b, a < b → (I a).val.2 ≤ (I b).val.1})

def sample (a : Test n p T) (X : Increments n p T) :
    PiLp (ENNReal.ofReal (exponent a.1)) (fun _ : Fin a.2.2.1 => ℝ) :=
  WithLp.toLp _ (fun i => X a.1 a.2.1 (a.2.2.2.val i))

def testDist (a : Test n p T) (X Y : Increments n p T) : ℝ≥0∞ :=
  (ENNReal.ofReal (‖sample a X - sample a Y‖)) ^ (1 / ((a.1.val : ℝ) + 1))

def variationEDist (X Y : Increments n p T) : ℝ≥0∞ :=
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

def variationEMetric (hp : 1 ≤ p) : EMetricSpace (Increments n p T) where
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

def smoothLifts (n : ℕ) (p T : ℝ) : Set (Increments n p T) :=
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

def geometricEMetric (n : ℕ) (p T : ℝ) (hp : 1 ≤ p) : EMetricSpace (Geometric n p T) :=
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

def levelOneSubmodule (n : ℕ) (p T : ℝ) (hp : 1 ≤ p) (h : p < 2) :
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

abbrev LevelOne (n : ℕ) (p T : ℝ) (hp : 1 ≤ p) (h : p < 2) :=
  ↥(levelOneSubmodule n p T hp h)

instance levelOneNorm (hp : 1 ≤ p) (h : p < 2) : Norm (LevelOne n p T hp h) :=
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

def dilate (r : ℝ) (X : Increments n p T) : Increments n p T :=
  fun j w I => r ^ (j.val + 1) * X j w I

theorem coord_dilate (x : Fin n → ℝ → ℝ) (hx : ∀ i, ContDiff ℝ ∞ (x i))
    (r s : ℝ) (k : ℕ) (w : Fin k → Fin n) (t : ℝ) :
    coord (fun i => r • x i) s k w t = r ^ k * coord x s k w t := by
  induction k generalizing t with
  | zero => simp [coord]
  | succ k ih =>
    simp only [coord, ih]
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    have hder : deriv (fun v => r * x (w (Fin.last k)) v) u =
        r * deriv (x (w (Fin.last k))) u :=
      deriv_const_mul r (((hx (w (Fin.last k))).differentiable (by simp)) u)
    change (r ^ k * _) * deriv (fun v => r * x (w (Fin.last k)) v) u =
      r ^ (k + 1) * (_ * _)
    rw [hder, pow_succ]
    ring

theorem dilate_lift (x : Fin n → ℝ → ℝ) (hx : ∀ i, ContDiff ℝ ∞ (x i)) (r : ℝ) :
    dilate r (lift p T x) = lift p T (fun i => r • x i) := by
  funext j w I
  exact (coord_dilate x hx r I.val.1 (j.val + 1) w I.val.2).symm

theorem testDist_mul (hp : 1 ≤ p) (a : Test n p T) (r : ℝ)
    (X Y : Increments n p T)
    (hr : ∀ i : Fin a.2.2.1, X a.1 a.2.1 (a.2.2.2.val i) =
      r * Y a.1 a.2.1 (a.2.2.2.val i)) :
    testDist a X 0 = ENNReal.ofReal |r| ^ (1 / ((a.1.val : ℝ) + 1)) * testDist a Y 0 := by
  haveI : Fact (1 ≤ ENNReal.ofReal (exponent a.1)) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal (exponent_one_le hp a.1)⟩
  have h : sample a X = r • sample a Y := by
    ext i
    exact hr i
  have hz : sample a 0 = 0 := rfl
  simp only [testDist, h, hz, sub_zero, norm_smul, Real.norm_eq_abs,
    ENNReal.ofReal_mul (abs_nonneg r), ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / ((a.1.val : ℝ) + 1))]

theorem variation_dilate (hp : 1 ≤ p) (r : ℝ) (X Y : Increments n p T) :
    variationEDist (dilate r X) (dilate r Y) = ENNReal.ofReal |r| * variationEDist X Y := by
  rw [variation_sub_zero (dilate r X) (dilate r Y), variation_sub_zero X Y,
     variationEDist, variationEDist, ENNReal.mul_iSup]
  apply iSup_congr
  intro a
  have hr : ENNReal.ofReal |r ^ (a.1.val + 1)| ^
      (1 / ((a.1.val : ℝ) + 1)) = ENNReal.ofReal |r| := by
    rw [abs_pow, ← Real.rpow_natCast, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
      ← ENNReal.rpow_mul, Nat.cast_add, Nat.cast_one,
      mul_one_div_cancel (by positivity : (a.1.val : ℝ) + 1 ≠ 0), ENNReal.rpow_one]
  rw [testDist_mul hp a (r ^ (a.1.val + 1)) _ (X - Y) (fun i => by
    change r ^ (a.1.val + 1) * X a.1 a.2.1 (a.2.2.2.val i) -
      r ^ (a.1.val + 1) * Y a.1 a.2.1 (a.2.2.2.val i) = _
    exact (mul_sub _ _ _).symm), hr]

theorem dilate_zero (X : Increments n p T) : dilate 0 X = 0 := by
  funext j w I
  change (0 : ℝ) ^ (j.val + 1) * X j w I = 0
  simp

theorem dilate_one (X : Increments n p T) : dilate 1 X = X := by
  funext j w I
  simp [dilate]

def geometricDilate (hp : 1 ≤ p) (r : ℝ) (X : Geometric n p T) : Geometric n p T :=
  ⟨dilate r X.val, (geometric_approx hp _).2 (by
    intro d hd
    by_cases hr : r = 0
    · subst r
      rw [dilate_zero]
      obtain ⟨x, hx, -⟩ := X.property 1 zero_lt_one
      have hl := dilate_lift (p := p) (T := T) x hx 0
      rw [dilate_zero] at hl
      exact ⟨0, ⟨fun i => (0 : ℝ) • x i, fun i => (hx i).const_smul (0 : ℝ), hl⟩, (variationEDist_self hp _).symm ▸ hd⟩
    · let c := ENNReal.ofReal |r|
      have hc : c ≠ ⊤ := ENNReal.ofReal_ne_top
      have hc' : c ≠ 0 := (ENNReal.ofReal_pos.2 (abs_pos.2 hr)).ne'
      obtain ⟨_, ⟨x, hx, rfl⟩, hdist⟩ := (geometric_approx hp X.val).1 X.property (d / c)
        (ENNReal.div_pos hd.ne' hc)
      refine ⟨_, ⟨_, fun i => (hx i).const_smul r, dilate_lift x hx r⟩, ?_⟩
      rw [variation_dilate hp]
      simpa only [mul_comm] using (ENNReal.lt_div_iff_mul_lt (Or.inl hc') (Or.inl hc)).1 hdist)⟩


theorem coord_bound {x : Fin n → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hT : 0 ≤ T) (hder : ∀ i t, t ∈ Set.Icc 0 T → ‖deriv (x i) t‖ ≤ C)
    (k : ℕ) (w : Fin k → Fin n) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ‖coord x s k w t‖ ≤ (max 1 (C * T)) ^ k := by
  induction k generalizing t with
  | zero => simp [coord]
  | succ k ih =>
    rw [coord]
    have h (u : ℝ) (hu : u ∈ Set.uIoc s t) :
        ‖coord x s k (fun i => w i.castSucc) u * deriv (x (w (Fin.last k))) u‖ ≤
          max 1 (C * T) ^ k * C := by
      rw [Set.uIoc_of_le hst] at hu
      rw [norm_mul]
      exact mul_le_mul (ih _ hu.1.le (hu.2.trans ht))
        (hder _ _ ⟨hs.trans hu.1.le, hu.2.trans ht⟩) (norm_nonneg _) (by positivity)
    calc
      _ ≤ (max 1 (C * T) ^ k * C) * |t - s| :=
        intervalIntegral.norm_integral_le_of_norm_le_const h
      _ ≤ _ := by
        rw [abs_of_nonneg (sub_nonneg.2 hst), mul_assoc, pow_succ]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (mul_le_mul_of_nonneg_left (by linarith) hC).trans (le_max_right _ _)

theorem smooth_finite (hp : 1 ≤ p) (hT : 0 < T)
    (Y : Increments n p T) (hY : Y ∈ smoothLifts n p T) :
    variationEDist Y 0 ≠ ⊤ := by
  obtain ⟨x, hx, rfl⟩ := hY
  have hcont : Continuous (fun z : ℝ => fun i : Fin n => deriv (x i) z) :=
    continuous_pi fun i => (hx i).continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) T) hcont.continuousOn
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hT.le⟩)
  have hder (i : Fin n) (z : ℝ) (hz : z ∈ Set.Icc 0 T) : ‖deriv (x i) z‖ ≤ C :=
    (norm_le_pi_norm (fun i => deriv (x i) z) i).trans (hC z hz)
  let A : ℝ := max 1 (C * T)
  have hA : 1 ≤ A := le_max_left _ _
  let D : ℝ := A ^ ⌊p⌋₊ * C
  have hD : 0 ≤ D := by dsimp [D, A]; positivity
  have hinc (j : Fin ⌊p⌋₊) (w : Fin (j.val + 1) → Fin n) (I : Segment T) :
      |lift p T x j w I| ≤ D * (I.val.2 - I.val.1) := by
    have h (u : ℝ) (hu : u ∈ Set.uIoc I.val.1 I.val.2) :
        ‖coord x I.val.1 j.val (fun i => w i.castSucc) u * deriv (x (w (Fin.last j.val))) u‖ ≤
          D := by
      rw [Set.uIoc_of_le I.property.2.1.le] at hu
      rw [norm_mul]
      apply mul_le_mul _ (hder _ _ ⟨I.property.1.trans hu.1.le, hu.2.trans I.property.2.2⟩)
        (norm_nonneg _) (by positivity)
      exact (coord_bound hC₀ hT.le hder _ _ I.property.1 hu.1.le
        (hu.2.trans I.property.2.2)).trans (pow_le_pow_right₀ hA j.isLt.le)
    simpa only [lift, coord, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 I.property.2.1.le)]
      using intervalIntegral.norm_integral_le_of_norm_le_const h
  let K : ℝ := max 1 (D * T)
  have hK : 1 ≤ K := le_max_left _ _
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  refine ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
    ((variationEDist_le hp _ _ (Real.rpow_nonneg hK₀ p)).2 fun a => ?_)
  simp only [Pi.zero_apply, sub_zero]
  let L (i : Fin a.2.2.1) := (a.2.2.2.val i).val.2 - (a.2.2.2.val i).val.1
  have hlen (i) : 0 < L i := sub_pos.2 (a.2.2.2.val i).property.2.1
  have hq := exponent_one_le hp a.1
  have hq₀ : 0 ≤ exponent a.1 := zero_le_one.trans hq
  have hqmax : exponent a.1 ≤ p := by
    unfold exponent
    apply div_le_self (by linarith)
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ i, K ^ p * (L i / T) := by
      apply Finset.sum_le_sum
      intro i _
      have hi : L i / T ≤ 1 := (div_le_iff₀ hT).2 (by
        dsimp [L]
        linarith [(a.2.2.2.val i).property.1, (a.2.2.2.val i).property.2.2])
      have hi₀ : 0 ≤ L i / T := div_nonneg (hlen i).le hT.le
      have hmul : D * L i ≤ K * (L i / T) := by
        calc
          _ = (D * T) * (L i / T) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hi₀
      calc
        _ ≤ (K * (L i / T)) ^ exponent a.1 :=
          Real.rpow_le_rpow (abs_nonneg _) ((hinc _ _ _).trans hmul) hq₀
        _ = K ^ exponent a.1 * (L i / T) ^ exponent a.1 := Real.mul_rpow hK₀ hi₀
        _ ≤ _ := mul_le_mul (Real.rpow_le_rpow_of_exponent_le hK hqmax)
          (by simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos (hlen i) hT) hi hq)
          (Real.rpow_nonneg hi₀ _) (Real.rpow_nonneg hK₀ _)
    _ = K ^ p * ((∑ i, L i) / T) := by
      rw [Finset.sum_div, Finset.mul_sum]
    _ ≤ _ := by
      nth_rw 2 [← mul_one (K ^ p)]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hK₀ _)
      apply (div_le_iff₀ hT).2
      simpa [L] using (sum_segment_lengths T _ _ a.2.2.2.property 0 hT.le
        (fun i => (a.2.2.2.val i).property.1))

theorem geometric_finite (hp : 1 ≤ p) (hT : 0 < T) (X : Geometric n p T) :
    variationEDist X.val 0 ≠ ⊤ := by
  obtain ⟨Y, hY, hXY⟩ := (geometric_approx hp X.val).1 X.property 1 zero_lt_one
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2
    ⟨(hXY.trans_le le_top).ne, smooth_finite hp hT _ hY⟩) (variationEDist_triangle hp _ _ _)


open Filter in
theorem tendsto_dilate_fixed (hp : 1 ≤ p) (hT : 0 < T) (X : Geometric n p T) (s : ℝ) :
    Tendsto (fun r => variationEDist (dilate r X.val) (dilate s X.val)) (𝓝 s) (𝓝 0) := by
  let bound (j : Fin ⌊p⌋₊) (r : ℝ) :=
    ENNReal.ofReal |r ^ (j.val + 1) - s ^ (j.val + 1)| ^ (1 / ((j.val : ℝ) + 1)) *
      variationEDist X.val 0
  have hb (j) : Tendsto (bound j) (𝓝 s) (𝓝 0) := by
    have hpow : 0 < 1 / ((j.val : ℝ) + 1) := by positivity
    have hc : Continuous (fun r : ℝ => |r ^ (j.val + 1) - s ^ (j.val + 1)|) := by fun_prop
    have hd := (ENNReal.continuous_rpow_const (y := 1 / ((j.val : ℝ) + 1))).tendsto _
      |>.comp (ENNReal.continuous_ofReal.tendsto _ |>.comp (hc.tendsto s))
    have hf := geometric_finite hp hT X
    rw [sub_self, abs_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hpow] at hd
    simpa only [bound, zero_mul, Function.comp_apply] using ENNReal.Tendsto.mul_const hd (Or.inr hf)
  apply tendsto_order.2
  refine ⟨fun _ h => (not_lt_zero h).elim, fun d hd => ?_⟩
  obtain ⟨q, hq, hqd⟩ := exists_between hd
  have he : ∀ᶠ r in 𝓝 s, ∀ j, bound j r < q :=
    eventually_all.2 fun j => (tendsto_order.1 (hb j)).2 q hq
  filter_upwards [he] with r hr
  apply lt_of_le_of_lt _ hqd
  rw [variation_sub_zero, variationEDist]
  apply iSup_le
  intro a
  rw [testDist_mul hp a (r ^ (a.1.val + 1) - s ^ (a.1.val + 1)) _ X.val (fun i => by
    simp only [Pi.sub_apply, dilate]
    exact (sub_mul _ _ _).symm)]
  exact (mul_le_mul' le_rfl (le_iSup (fun a => testDist a X.val 0) a)).trans (hr a.1).le

open Filter in
theorem continuous_geometricDilate (n : ℕ) (p T : ℝ) (hp : 1 ≤ p) (hT : 0 < T) :
    @Continuous _ _ (@instTopologicalSpaceProd ℝ (Geometric n p T) inferInstance
      (variationTopology n p T)) (variationTopology n p T)
      (fun z : ℝ × Geometric n p T => geometricDilate hp z.1 z.2) := by
  rw [topology_eq n p T hp]
  letI := geometricEMetric n p T hp
  letI : TopologicalSpace (Geometric n p T) :=
    (geometricEMetric n p T hp).toUniformSpace.toTopologicalSpace
  apply continuous_iff_continuousAt.2
  intro z
  apply EMetric.tendsto_nhds.2
  have hX : Tendsto (fun y : ℝ × Geometric n p T => variationEDist y.2.val z.2.val)
      (𝓝 z) (𝓝 0) := by
    have hh := (continuous_edist.comp (continuous_snd.prodMk (continuous_const (y := z.2)))).tendsto z
    exact (variationEDist_self hp z.2.val) ▸ hh
  have hR : Tendsto (fun y : ℝ × Geometric n p T => ENNReal.ofReal |y.1|)
      (𝓝 z) (𝓝 (ENNReal.ofReal |z.1|)) :=
    (ENNReal.continuous_ofReal.comp continuous_fst.abs).tendsto z
  have hA : Tendsto (fun y : ℝ × Geometric n p T =>
      ENNReal.ofReal |y.1| * variationEDist y.2.val z.2.val) (𝓝 z) (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.mul hR (Or.inr ENNReal.zero_ne_top) hX (Or.inr ENNReal.ofReal_ne_top)
  have hB : Tendsto (fun y : ℝ × Geometric n p T =>
      variationEDist (dilate y.1 z.2.val) (dilate z.1 z.2.val)) (𝓝 z) (𝓝 0) :=
    (tendsto_dilate_fixed hp hT z.2 z.1).comp (continuous_fst.tendsto z)
  have hsum := hA.add hB
  intro ε hε
  rw [add_zero] at hsum
  have hh := (tendsto_order.1 hsum).2 ε hε
  filter_upwards [hh] with y hy
  change variationEDist (dilate y.1 y.2.val) (dilate z.1 z.2.val) < ε
  apply lt_of_le_of_lt (variationEDist_triangle hp _ (dilate y.1 z.2.val) _) ?_
  rw [variation_dilate hp]
  exact hy

theorem geometric_contractible (n : ℕ) (p T : ℝ) (hp : 1 ≤ p) (hT : 0 < T) :
    @ContractibleSpace (Geometric n p T) (variationTopology n p T) := by
  letI := variationTopology n p T
  apply (contractible_iff_id_nullhomotopic _).2
  let Z : Geometric n p T := ⟨0, by
    intro ε hε
    refine ⟨fun _ => 0, fun _ => contDiff_const, ?_⟩
    apply (near_iff hp _ _).2
    have hz : (0 : Increments n p T) = lift p T (fun _ => 0) := by
      simpa only [dilate_zero, smul_zero] using
        dilate_lift (p := p) (T := T) (fun _ : Fin n => (0 : ℝ → ℝ)) (fun _ => contDiff_const) 0
    rw [← hz]
    simp only [smul_zero, variationEDist_self hp]
    exact ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hε) ENNReal.ofReal_ne_top⟩
  refine ⟨Z, ⟨{
    toFun := fun z => geometricDilate hp (1 - (z.1 : ℝ)) z.2
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · exact (continuous_geometricDilate n p T hp hT).comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  · intro X
    apply Subtype.ext
    change dilate (1 - 0) X.val = X.val
    rw [sub_zero, dilate_one]
  · intro X
    apply Subtype.ext
    change dilate (1 - 1) X.val = 0
    rw [sub_self, dilate_zero]


theorem continuous_coord (x : Fin n → ℝ → ℝ) (hx : ∀ i, ContDiff ℝ ∞ (x i))
    (s : ℝ) (k : ℕ) (w : Fin k → Fin n) : Continuous (coord x s k w) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    change Continuous (fun t => ∫ u in s..t,
      coord x s k (fun i => w i.castSucc) u * deriv (x (w (Fin.last k))) u)
    exact intervalIntegral.continuous_primitive (fun a b =>
      ((ih _).mul ((hx _).continuous_deriv (by simp))).intervalIntegrable a b) s

theorem coord_difference_bound (n : ℕ) (T C : ℝ) (hT : 0 ≤ T) (hC : 0 ≤ C) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧
    ∀ (x y : Fin n → ℝ → ℝ) (_hx : ∀ i, ContDiff ℝ ∞ (x i))
      (_hy : ∀ i, ContDiff ℝ ∞ (y i)) (δ : ℝ) (_hδ : 0 ≤ δ)
      (_hcx : ∀ i t, t ∈ Set.Icc 0 T → ‖deriv (x i) t‖ ≤ C)
      (_hcy : ∀ i t, t ∈ Set.Icc 0 T → ‖deriv (y i) t‖ ≤ C)
      (_hd : ∀ i t, t ∈ Set.Icc 0 T → ‖deriv (x i) t - deriv (y i) t‖ ≤ δ)
      (w : Fin k → Fin n) (s t : ℝ) (_hs : 0 ≤ s) (_hst : s ≤ t) (_ht : t ≤ T),
      ‖coord x s k w t - coord y s k w t‖ ≤ B * δ * (t - s) := by
  induction k with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    intros
    simp [coord]
  | succ k ih =>
    obtain ⟨B, hB, ih⟩ := ih
    let A := max 1 (C * T)
    have hA : 0 ≤ A := by dsimp [A]; positivity
    refine ⟨B * T * C + A ^ k, by positivity, ?_⟩
    intro x y hx hy δ hδ hcx hcy hd w s t hs hst ht
    let i := w (Fin.last k)
    let vx := coord x s k (fun i => w i.castSucc)
    let vy := coord y s k (fun i => w i.castSucc)
    have hvx := continuous_coord x hx s k (fun i => w i.castSucc)
    have hvy := continuous_coord y hy s k (fun i => w i.castSucc)
    change ‖(∫ u in s..t, vx u * deriv (x i) u) - (∫ u in s..t, vy u * deriv (y i) u)‖ ≤ _
    have hxInt : IntervalIntegrable (fun u => vx u * deriv (x i) u) MeasureTheory.volume s t :=
      (hvx.mul ((hx i).continuous_deriv (by simp))).intervalIntegrable s t
    have hyInt : IntervalIntegrable (fun u => vy u * deriv (y i) u) MeasureTheory.volume s t :=
      (hvy.mul ((hy i).continuous_deriv (by simp))).intervalIntegrable s t
    rw [← intervalIntegral.integral_sub hxInt hyInt]
    have hb (u : ℝ) (hu : u ∈ Set.uIoc s t) :
        ‖vx u * deriv (x i) u - vy u * deriv (y i) u‖ ≤ (B * T * C + A ^ k) * δ := by
      rw [Set.uIoc_of_le hst] at hu
      have hmem : u ∈ Set.Icc 0 T := ⟨hs.trans hu.1.le, hu.2.trans ht⟩
      have he :
          vx u * deriv (x i) u - vy u * deriv (y i) u =
          (vx u - vy u) * deriv (x i) u + vy u * (deriv (x i) u - deriv (y i) u) := by ring
      rw [he]
      calc
        _ ≤ ‖vx u - vy u‖ * ‖deriv (x i) u‖ + ‖vy u‖ * ‖deriv (x i) u - deriv (y i) u‖ := by
          simpa only [norm_mul] using norm_add_le ((vx u - vy u) * deriv (x i) u)
            (vy u * (deriv (x i) u - deriv (y i) u))
        _ ≤ (B * δ * T) * C + A ^ k * δ := by
          apply add_le_add
          · exact mul_le_mul ((ih x y hx hy δ hδ hcx hcy hd _ _ _ hs hu.1.le hmem.2).trans
              (mul_le_mul_of_nonneg_left (by linarith [hmem.2]) (by positivity)))
              (hcx _ _ hmem) (norm_nonneg _) (by positivity)
          · exact mul_le_mul (coord_bound hC hT hcy _ _ hs hu.1.le hmem.2)
              (hd _ _ hmem) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    simpa [abs_of_nonneg (sub_nonneg.2 hst)] using intervalIntegral.norm_integral_le_of_norm_le_const hb

theorem testDist_le_of_bound (hp : 1 ≤ p) (hT : 0 < T) (a : Test n p T)
    (X Y : Increments n p T) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i : Fin a.2.2.1, |X a.1 a.2.1 (a.2.2.2.val i) -
      Y a.1 a.2.1 (a.2.2.2.val i)| ≤ B * ((a.2.2.2.val i).val.2 - (a.2.2.2.val i).val.1)) :
    testDist a X Y ≤ ENNReal.ofReal (B * T) ^ (1 / ((a.1.val : ℝ) + 1)) := by
  have hq := exponent_one_le hp a.1
  have hq₀ : 0 ≤ exponent a.1 := zero_le_one.trans hq
  have he : exponent a.1 * (1 / p) = 1 / ((a.1.val : ℝ) + 1) := by
    unfold exponent
    have hk : (a.1.val : ℝ) + 1 ≠ 0 := by positivity
    have hn : p ≠ 0 := by linarith
    field_simp
  rw [testDist_formula hp, ← he, ENNReal.rpow_mul,
    ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ B * T) hq₀,
    ENNReal.rpow_le_rpow_iff (by positivity : 0 < 1 / p)]
  apply ENNReal.ofReal_le_ofReal
  let L (i : Fin a.2.2.1) := (a.2.2.2.val i).val.2 - (a.2.2.2.val i).val.1
  have hlen (i) : 0 < L i / T := div_pos (sub_pos.2 (a.2.2.2.val i).property.2.1) hT
  calc
    _ ≤ ∑ i, (B * T) ^ exponent a.1 * (L i / T) := by
      apply Finset.sum_le_sum
      intro i _
      have hi : L i / T ≤ 1 := (div_le_iff₀ hT).2 (by
        dsimp [L]
        linarith [(a.2.2.2.val i).property.1, (a.2.2.2.val i).property.2.2])
      calc
        _ ≤ (B * L i) ^ exponent a.1 := Real.rpow_le_rpow (abs_nonneg _) (h i) hq₀
        _ = (B * T) ^ exponent a.1 * (L i / T) ^ exponent a.1 := by
          rw [← Real.mul_rpow (by positivity) (hlen i).le]
          congr 1
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (by simpa using Real.rpow_le_rpow_of_exponent_ge (hlen i) hi hq)
          (Real.rpow_nonneg (by positivity) _)
    _ = (B * T) ^ exponent a.1 * ((∑ i, L i) / T) := by
      rw [Finset.sum_div, Finset.mul_sum]
    _ ≤ _ := by
      nth_rw 2 [← mul_one ((B * T) ^ exponent a.1)]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
      apply (div_le_iff₀ hT).2
      simpa [L] using (sum_segment_lengths T _ _ a.2.2.2.property 0 hT.le
        (fun i => (a.2.2.2.val i).property.1))

def SmoothPaths (n : ℕ) := {x : Fin n → ℝ → ℝ // ∀ i, ContDiff ℝ ∞ (x i)}

open scoped ContinuousMap in
def derivativeData (n : ℕ) (T : ℝ) (x : SmoothPaths n) :
    C(Set.Icc (0 : ℝ) T, Fin n → ℝ) :=
  ⟨fun t i => deriv (x.val i) t.val,
    continuous_pi fun i => ((x.property i).continuous_deriv (by simp)).comp continuous_subtype_val⟩

def smoothPathTopology (n : ℕ) (T : ℝ) : TopologicalSpace (SmoothPaths n) := by
  letI : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact TopologicalSpace.induced (derivativeData n T) inferInstance

def smoothToGeometric (hp : 1 ≤ p) (x : SmoothPaths n) : Geometric n p T :=
  ⟨lift p T x.val, fun ε hε => ⟨x.val, x.property, (near_iff hp _ _).2 (by
    rw [variationEDist_self hp]
    exact ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hε) ENNReal.ofReal_ne_top)⟩⟩

open Filter in
theorem continuous_smoothToGeometric (n : ℕ) (p T : ℝ) (hp : 1 ≤ p) (hT : 0 < T) :
    @Continuous _ _ (smoothPathTopology n T) (variationTopology n p T)
      (smoothToGeometric hp) := by
  letI : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  rw [topology_eq n p T hp]
  letI := geometricEMetric n p T hp
  letI : TopologicalSpace (Geometric n p T) :=
    (geometricEMetric n p T hp).toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace (SmoothPaths n) := smoothPathTopology n T
  have hg : Continuous (derivativeData n T) := continuous_induced_dom
  apply continuous_iff_continuousAt.2
  intro x
  let D (z : SmoothPaths n) := ‖derivativeData n T z - derivativeData n T x‖
  let C := ‖derivativeData n T x‖ + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : Tendsto D (𝓝 x) (𝓝 0) := by
    simpa only [D, Pi.sub_apply, sub_self, norm_zero] using
      ((hg.sub (continuous_const (y := derivativeData n T x))).norm).tendsto x
  have hnear : ∀ᶠ z in 𝓝 x, D z < 1 := (tendsto_order.1 hD).2 1 zero_lt_one
  have hder (u : SmoothPaths n) (i : Fin n) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      ‖deriv (u.val i) t‖ ≤ ‖derivativeData n T u‖ :=
    (norm_le_pi_norm (derivativeData n T u ⟨t, ht⟩) i).trans
      (ContinuousMap.norm_coe_le_norm _ (⟨t, ht⟩ : Set.Icc (0 : ℝ) T))
  have hdiff (z : SmoothPaths n) (i : Fin n) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      ‖deriv (z.val i) t - deriv (x.val i) t‖ ≤ D z :=
    (norm_le_pi_norm ((derivativeData n T z - derivativeData n T x) ⟨t, ht⟩) i).trans
      (ContinuousMap.norm_coe_le_norm _ (⟨t, ht⟩ : Set.Icc (0 : ℝ) T))
  choose B hB hbd using fun j : Fin ⌊p⌋₊ => coord_difference_bound n T C hT.le hC (j.val + 1)
  apply EMetric.tendsto_nhds.2
  intro ε hε
  obtain ⟨r, hr, hlt⟩ := exists_between hε
  have ht (j : Fin ⌊p⌋₊) :
      Tendsto (fun z => ENNReal.ofReal (B j * D z * T) ^ (1 / ((j.val : ℝ) + 1))) (𝓝 x) (𝓝 0) := by
    have hd := (tendsto_const_nhds (x := B j)).mul hD |>.mul_const T
    simp only [mul_zero, zero_mul] at hd
    have hpj : 0 < 1 / ((j.val : ℝ) + 1) := by positivity
    simpa only [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hpj, Function.comp_def] using
      ((ENNReal.continuous_rpow_const (y := 1 / ((j.val : ℝ) + 1))).tendsto _).comp
        ((ENNReal.continuous_ofReal.tendsto _).comp hd)
  have he := eventually_all.2 fun j => (tendsto_order.1 (ht j)).2 r hr
  filter_upwards [he, hnear] with z hz hn
  apply lt_of_le_of_lt _ hlt
  change (⨆ a : Test n p T, testDist a (lift p T z.val) (lift p T x.val)) ≤ r
  apply iSup_le
  intro a
  refine (testDist_le_of_bound hp hT a _ _ (mul_nonneg (hB a.1) (norm_nonneg _)) ?_).trans
    (hz a.1).le
  intro i
  have hnorm : ‖derivativeData n T z‖ ≤ C :=
    by
      have h' := norm_add_le (derivativeData n T z - derivativeData n T x) (derivativeData n T x)
      rw [sub_add_cancel] at h'
      exact h'.trans (by dsimp [C]; linarith)
  let I := a.2.2.2.val i
  simpa only [lift, Real.norm_eq_abs] using
    hbd a.1 z.val x.val z.property x.property (D z) (norm_nonneg _)
      (fun i t ht => (hder z i t ht).trans hnorm)
      (fun i t ht => (hder x i t ht).trans (le_add_of_nonneg_right zero_le_one))
      (hdiff z) a.2.1 I.val.1 I.val.2 I.property.1 I.property.2.1.le I.property.2.2

theorem geometric_secondCountable (n : ℕ) (p T : ℝ) (hp : 1 ≤ p) (hT : 0 < T) :
    @SecondCountableTopology (Geometric n p T) (variationTopology n p T) := by
  letI : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  rw [topology_eq n p T hp]
  letI := geometricEMetric n p T hp
  letI : UniformSpace (Geometric n p T) := (geometricEMetric n p T hp).toUniformSpace
  letI : TopologicalSpace (Geometric n p T) :=
    (geometricEMetric n p T hp).toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace (SmoothPaths n) := smoothPathTopology n T
  haveI : SecondCountableTopology (SmoothPaths n) :=
    (show Topology.IsInducing (derivativeData n T) from ⟨rfl⟩).secondCountableTopology
  have hc : Continuous (smoothToGeometric (n := n) (T := T) hp) := by
    have H := continuous_smoothToGeometric n p T hp hT
    rw [topology_eq n p T hp] at H
    exact H
  have hd : DenseRange (smoothToGeometric (n := n) (T := T) hp) := by
    intro X
    apply EMetric.mem_closure_iff.2
    intro ε hε
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := (geometric_approx hp X.val).1 X.property ε hε
    exact ⟨smoothToGeometric hp ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, hlt⟩
  haveI : TopologicalSpace.SeparableSpace (Geometric n p T) := hd.separableSpace hc
  exact UniformSpace.secondCountable_of_separable _

end
end OMA.P_mo_337031_c2

namespace RoughAlg

noncomputable section

variable {n : ℕ}

abbrev TAlg (n : ℕ) := List (Fin n) → ℝ

def tOne : TAlg n := fun w => if w = [] then 1 else 0

def tMul (a b : TAlg n) : TAlg n := fun w =>
  ∑ i ∈ Finset.range (w.length + 1), a (w.take i) * b (w.drop i)

def tSingle (i : Fin n) : TAlg n := fun w => if w = [i] then 1 else 0

def tVec (v : Fin n → ℝ) : TAlg n := fun w =>
  match w with
  | [i] => v i
  | _ => 0

def tBracket (a b : TAlg n) : TAlg n := tMul a b - tMul b a

def tPow (a : TAlg n) : ℕ → TAlg n
  | 0 => tOne
  | m + 1 => tMul (tPow a m) a

def tInv (a : TAlg n) : TAlg n := fun w =>
  ∑ m ∈ Finset.range (w.length + 1), (-1 : ℝ) ^ m * tPow (a - tOne) m w

def tExp (a : TAlg n) : TAlg n := fun w =>
  ∑ m ∈ Finset.range (w.length + 1), ((m.factorial : ℝ)⁻¹) * tPow a m w

def tLog (a : TAlg n) : TAlg n := fun w =>
  ∑ m ∈ Finset.range (w.length + 1),
    if m = 0 then 0 else ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * tPow (a - tOne) m w

lemma tOne_mul (a : TAlg n) : tMul tOne a = a := by
  funext w
  simp only [tMul, tOne]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i hi hne
    have hi' : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hne' : w.take i ≠ [] := by
      intro h
      have hlen := congr_arg List.length h
      simp only [List.length_take, List.length_nil] at hlen
      omega
    simp [hne']
  · simp

lemma tMul_one (a : TAlg n) : tMul a tOne = a := by
  funext w
  simp only [tMul, tOne]
  rw [Finset.sum_eq_single w.length]
  · simp
  · intro i hi hne
    have hlt : i < w.length := by
      have := Finset.mem_range.mp hi
      omega
    have hd : w.drop i ≠ [] := by
      intro h
      have hlen := congr_arg List.length h
      simp only [List.length_drop, List.length_nil] at hlen
      omega
    simp [hd]
  · simp

lemma tMul_add (a b c : TAlg n) : tMul a (b + c) = tMul a b + tMul a c := by
  funext w
  simp only [tMul, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma add_tMul (a b c : TAlg n) : tMul (a + b) c = tMul a c + tMul b c := by
  funext w
  simp only [tMul, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma tMul_sub (a b c : TAlg n) : tMul a (b - c) = tMul a b - tMul a c := by
  funext w
  simp only [tMul, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma sub_tMul (a b c : TAlg n) : tMul (a - b) c = tMul a c - tMul b c := by
  funext w
  simp only [tMul, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma tSmul_tMul (r : ℝ) (a b : TAlg n) : tMul (r • a) b = r • tMul a b := by
  funext w
  simp only [tMul, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma tMul_tSmul (r : ℝ) (a b : TAlg n) : tMul a (r • b) = r • tMul a b := by
  funext w
  simp only [tMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma tMul_zero (a : TAlg n) : tMul a 0 = 0 := by
  funext w; simp [tMul]

lemma zero_tMul (a : TAlg n) : tMul 0 a = 0 := by
  funext w; simp [tMul]

lemma tMul_assoc (a b c : TAlg n) : tMul (tMul a b) c = tMul a (tMul b c) := by
  funext w
  simp only [tMul]
  -- Both sides sum over 0 ≤ i ≤ j ≤ w.length of a (w.take i) * b ((w.take j).drop i) * c (w.drop j)
  have hL :
      ∑ j ∈ Finset.range (w.length + 1),
        (∑ i ∈ Finset.range ((w.take j).length + 1),
          a ((w.take j).take i) * b ((w.take j).drop i)) * c (w.drop j) =
      ∑ p ∈ (Finset.range (w.length + 1) ×ˢ Finset.range (w.length + 1)).filter (fun p => p.1 ≤ p.2),
        a (w.take p.1) * b ((w.take p.2).drop p.1) * c (w.drop p.2) := by
    rw [Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Finset.sum_mul, List.length_take, Nat.min_eq_left hj']
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (w.length + 1)).filter (fun i => i ≤ j) = Finset.range (j + 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [List.take_take, Nat.min_eq_left hi']
  have hR :
      ∑ i ∈ Finset.range (w.length + 1),
        a (w.take i) * ∑ k ∈ Finset.range ((w.drop i).length + 1),
          b ((w.drop i).take k) * c ((w.drop i).drop k) =
      ∑ p ∈ (Finset.range (w.length + 1) ×ˢ Finset.range (w.length + 1)).filter (fun p => p.1 ≤ p.2),
        a (w.take p.1) * b ((w.take p.2).drop p.1) * c (w.drop p.2) := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Finset.mul_sum, List.length_drop]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ => i + k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      omega
    · intro k₁ _ k₂ _ h; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      exact ⟨j - i, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk
      rw [List.drop_drop, List.take_drop]
      ring
  rw [hL, hR]

lemma tPow_eq_zero_of_lt {a : TAlg n} (ha : a [] = 0) :
    ∀ (m : ℕ) (w : List (Fin n)), w.length < m → tPow a m w = 0
  | 0, w, hw => by omega
  | m + 1, w, hw => by
    simp only [tPow, tMul]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hlt : i < m
    · have hlen : (w.take i).length < m := by simp [List.length_take]; omega
      rw [tPow_eq_zero_of_lt ha m (w.take i) hlen, zero_mul]
    · have heq : w.drop i = [] := by
        rw [List.drop_eq_nil_iff]; omega
      rw [heq, ha, mul_zero]

lemma tPow_succ_left (a : TAlg n) (m : ℕ) : tPow a (m + 1) = tMul a (tPow a m) := by
  induction m with
  | zero => simp [tPow, tOne_mul, tMul_one]
  | succ m ih =>
    calc tPow a (m + 2) = tMul (tPow a (m + 1)) a := rfl
      _ = tMul (tMul a (tPow a m)) a := by rw [ih]
      _ = tMul a (tMul (tPow a m) a) := tMul_assoc _ _ _

lemma tPow_comm (a : TAlg n) (m k : ℕ) : tMul (tPow a m) (tPow a k) = tPow a (m + k) := by
  induction k with
  | zero => simp [tPow, tMul_one]
  | succ k ih =>
    calc tMul (tPow a m) (tPow a (k + 1))
        = tMul (tPow a m) (tMul (tPow a k) a) := rfl
      _ = tMul (tMul (tPow a m) (tPow a k)) a := (tMul_assoc _ _ _).symm
      _ = tMul (tPow a (m + k)) a := by rw [ih]
      _ = tPow a (m + (k + 1)) := rfl

lemma tInv_eq_trunc {a : TAlg n} (ha : a [] = 1) (N : ℕ) (w : List (Fin n)) (hw : w.length ≤ N) :
    tInv a w = ∑ m ∈ Finset.range (N + 1), (-1 : ℝ) ^ m * tPow (a - tOne) m w := by
  have hu : (a - tOne (n := n)) [] = 0 := by simp [tOne, ha]
  unfold tInv
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hw)) ?_
  intro m _ hm
  have hlt : w.length < m := by
    simp only [Finset.mem_range] at hm; omega
  rw [tPow_eq_zero_of_lt hu m w hlt, mul_zero]

lemma tMul_tInv {a : TAlg n} (ha : a [] = 1) : tMul a (tInv a) = tOne := by
  funext w
  set u : TAlg n := a - tOne
  have hu : u [] = 0 := by simp [u, tOne, ha]
  have ha_eq : a = tOne + u := by funext z; simp [u]
  set N := w.length
  let S : TAlg n := fun z => ∑ m ∈ Finset.range (N + 1), (-1 : ℝ) ^ m * tPow u m z
  have hEq : tMul a (tInv a) w = tMul a S w := by
    simp only [tMul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hd : (w.drop i).length ≤ N := by simp [N]
    rw [tInv_eq_trunc ha N (w.drop i) hd]
  rw [hEq, ha_eq, add_tMul, tOne_mul]
  have hS_lin : tMul u S w = ∑ m ∈ Finset.range (N + 1), (-1 : ℝ) ^ m * tPow u (m + 1) w := by
    simp only [tMul, S]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have : tPow u (m + 1) w = ∑ i ∈ Finset.range (w.length + 1), u (w.take i) * tPow u m (w.drop i) := by
      rw [tPow_succ_left]; rfl
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp only [Pi.add_apply, S, hS_lin]
  have hzero : (-1 : ℝ) ^ N * tPow u (N + 1) w = 0 := by
    rw [tPow_eq_zero_of_lt hu (N + 1) w (Nat.lt_succ_self _), mul_zero]
  have hshift : ∀ M : ℕ,
      ∑ m ∈ Finset.range (M + 1), (-1 : ℝ) ^ m * tPow u m w +
      ∑ m ∈ Finset.range (M + 1), (-1 : ℝ) ^ m * tPow u (m + 1) w =
      (-1 : ℝ) ^ 0 * tPow u 0 w + (-1 : ℝ) ^ M * tPow u (M + 1) w := by
    intro M
    induction M with
    | zero => simp
    | succ k ih =>
      have h1 := Finset.sum_range_succ (fun m => (-1 : ℝ) ^ m * tPow u m w) (k + 1)
      have h2 := Finset.sum_range_succ (fun m => (-1 : ℝ) ^ m * tPow u (m + 1) w) (k + 1)
      have hcancel : (-1 : ℝ) ^ (k + 1) * tPow u (k + 1) w + (-1 : ℝ) ^ k * tPow u (k + 1) w = 0 := by
        rw [pow_succ]; ring
      linarith [h1, h2, ih, hcancel]
  rw [hshift N, hzero]
  simp [tPow]

lemma tInv_tMul {a : TAlg n} (ha : a [] = 1) : tMul (tInv a) a = tOne := by
  have hinv0 : tInv a [] = 1 := by simp [tInv, tPow, tOne]
  have h1 := tMul_tInv ha
  have h2 := tMul_tInv hinv0
  calc tMul (tInv a) a
      = tMul (tMul (tInv a) a) tOne := (tMul_one _).symm
    _ = tMul (tMul (tInv a) a) (tMul (tInv a) (tInv (tInv a))) := by rw [h2]
    _ = tMul (tInv a) (tMul (tMul a (tInv a)) (tInv (tInv a))) := by simp only [tMul_assoc]
    _ = tMul (tInv a) (tInv (tInv a)) := by rw [h1, tOne_mul]
    _ = tOne := h2



def rcoord (x : Fin n → ℝ → ℝ) (s : ℝ) : List (Fin n) → ℝ → ℝ
  | [] => fun _ => 1
  | a :: l => fun t => ∫ u in s..t, rcoord x s l u * deriv (x a) u

def lcoord (x : Fin n → ℝ → ℝ) (s : ℝ) (w : List (Fin n)) (t : ℝ) : ℝ :=
  rcoord x s w.reverse t

lemma lcoord_nil (x : Fin n → ℝ → ℝ) (s t : ℝ) : lcoord x s [] t = 1 := rfl

lemma lcoord_append_singleton (x : Fin n → ℝ → ℝ) (s : ℝ) (w : List (Fin n)) (a : Fin n) (t : ℝ) :
    lcoord x s (w ++ [a]) t = ∫ u in s..t, lcoord x s w u * deriv (x a) u := by
  simp [lcoord, rcoord]

lemma lcoord_self (x : Fin n → ℝ → ℝ) (s : ℝ) (w : List (Fin n)) :
    lcoord x s w s = tOne w := by
  cases hw : w.reverse with
  | nil =>
    have : w = [] := List.reverse_eq_nil_iff.mp hw
    subst this; simp [lcoord, rcoord, tOne]
  | cons a l =>
    have hne : w ≠ [] := by intro h; subst h; simp at hw
    simp [lcoord, hw, rcoord, tOne, hne]

lemma rcoord_continuous {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i)) (s : ℝ) :
    ∀ l : List (Fin n), Continuous (rcoord x s l)
  | [] => continuous_const
  | a :: l => by
    have hc : Continuous (fun u => rcoord x s l u * deriv (x a) u) :=
      (rcoord_continuous hx s l).mul ((hx a).continuous_deriv (by simp))
    exact intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) s

lemma lcoord_continuous {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i)) (s : ℝ) (w : List (Fin n)) :
    Continuous (lcoord x s w) :=
  rcoord_continuous hx s w.reverse

lemma lcoord_hasDerivAt {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i))
    (s : ℝ) (w : List (Fin n)) (a : Fin n) (t : ℝ) :
    HasDerivAt (lcoord x s (w ++ [a])) (lcoord x s w t * deriv (x a) t) t := by
  have hc : Continuous (fun u => lcoord x s w u * deriv (x a) u) :=
    (lcoord_continuous hx s w).mul ((hx a).continuous_deriv (by simp))
  have h := intervalIntegral.integral_hasDerivAt_right (a := s) (b := t)
    (hc.intervalIntegrable s t) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have heq : lcoord x s (w ++ [a]) = fun τ => ∫ u in s..τ, lcoord x s w u * deriv (x a) u :=
    funext (lcoord_append_singleton x s w a)
  rw [heq]
  exact h

/-- Chen's identity for smooth iterated integrals. -/
lemma lcoord_chen {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i)) (s u : ℝ) :
    ∀ (w : List (Fin n)) (t : ℝ),
      lcoord x s w t = tMul (fun v => lcoord x s v u) (fun v => lcoord x u v t) w := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro t
    simp [lcoord_nil, tMul]
  | append_singleton w a ih =>
    intro t
    let f : ℝ → ℝ := fun τ => lcoord x s (w ++ [a]) τ
    let g : ℝ → ℝ := fun τ => tMul (fun v => lcoord x s v u) (fun v => lcoord x u v τ) (w ++ [a])
    have hf0 : f u = g u := by
      simp only [f, g, tMul]
      rw [Finset.sum_eq_single (w ++ [a]).length]
      · rw [List.take_length, List.drop_length, lcoord_self]; simp [tOne]
      · intro i hi hne
        have hi' : i < (w ++ [a]).length := by
          have := Finset.mem_range.mp hi; omega
        have hd : (w ++ [a]).drop i ≠ [] := by
          intro h; have hlen := congr_arg List.length h
          simp only [List.length_drop, List.length_nil] at hlen; omega
        simp [lcoord_self, tOne, hd]
      · simp
    have hderiv : ∀ τ : ℝ, HasDerivAt (fun τ => f τ - g τ) 0 τ := by
      intro τ
      have hfd : HasDerivAt f (lcoord x s w τ * deriv (x a) τ) τ := lcoord_hasDerivAt hx s w a τ
      have hgd : HasDerivAt g (tMul (fun v => lcoord x s v u) (fun v => lcoord x u v τ) w * deriv (x a) τ) τ := by
        have hg_eq : g = fun τ =>
            (∑ i ∈ Finset.range (w.length + 1),
              lcoord x s (w.take i) u * lcoord x u (w.drop i ++ [a]) τ) +
            lcoord x s (w ++ [a]) u * 1 := by
          funext τ
          simp only [g, tMul, List.length_append, List.length_singleton]
          rw [Finset.sum_range_succ]
          congr 1
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hi' : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [List.take_append_of_le_length hi', List.drop_append_of_le_length hi']
          · have ht : (w ++ [a]).take (w.length + 1) = w ++ [a] :=
              List.take_of_length_le (by simp)
            have hd : (w ++ [a]).drop (w.length + 1) = [] :=
              List.drop_eq_nil_iff.mpr (by simp)
            rw [ht, hd, lcoord_nil]
        rw [hg_eq]
        have hsum : HasDerivAt
            (fun τ => ∑ i ∈ Finset.range (w.length + 1),
              lcoord x s (w.take i) u * lcoord x u (w.drop i ++ [a]) τ)
            (∑ i ∈ Finset.range (w.length + 1),
              lcoord x s (w.take i) u * (lcoord x u (w.drop i) τ * deriv (x a) τ)) τ :=
          HasDerivAt.fun_sum fun i _ => (lcoord_hasDerivAt hx u (w.drop i) a τ).const_mul _
        have htot := hsum.add_const (lcoord x s (w ++ [a]) u * 1)
        have heq : ∑ i ∈ Finset.range (w.length + 1),
              lcoord x s (w.take i) u * (lcoord x u (w.drop i) τ * deriv (x a) τ) =
            tMul (fun v => lcoord x s v u) (fun v => lcoord x u v τ) w * deriv (x a) τ := by
          simp only [tMul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [heq] at htot
        exact htot
      have hsub := hfd.fun_sub hgd
      rw [ih τ, sub_self] at hsub
      exact hsub
    have hconst : ∀ τ, f τ - g τ = f u - g u := fun τ =>
      is_const_of_deriv_eq_zero (fun r => (hderiv r).differentiableAt)
        (fun r => (hderiv r).deriv) τ u
    linarith [hconst t, hf0]

/-- Smooth time reparametrization of iterated integrals. -/
lemma lcoord_comp {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (s : ℝ) :
    ∀ (w : List (Fin n)) (t : ℝ),
      lcoord (fun i τ => x i (φ τ)) s w t = lcoord x (φ s) w (φ t) := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro t; rfl
  | append_singleton w a ih =>
    intro t
    have hxφ : ∀ i, ContDiff ℝ ∞ (fun τ => x i (φ τ)) := fun i => (hx i).comp hφ
    let f : ℝ → ℝ := fun τ => lcoord (fun i r => x i (φ r)) s (w ++ [a]) τ
    let g : ℝ → ℝ := fun τ => lcoord x (φ s) (w ++ [a]) (φ τ)
    have hf0 : f s = g s := by simp [f, g, lcoord_self]
    have hderiv : ∀ τ, HasDerivAt (fun τ => f τ - g τ) 0 τ := by
      intro τ
      have hfd : HasDerivAt f (lcoord (fun i r => x i (φ r)) s w τ * deriv (fun r => x a (φ r)) τ) τ :=
        lcoord_hasDerivAt hxφ s w a τ
      have hcomp : HasDerivAt (fun r => x a (φ r)) (deriv (x a) (φ τ) * deriv φ τ) τ :=
        ((hx a).differentiable (by simp) _).hasDerivAt.comp τ (hφ.differentiable (by simp) _).hasDerivAt
      have hgd : HasDerivAt g ((lcoord x (φ s) w (φ τ) * deriv (x a) (φ τ)) * deriv φ τ) τ :=
        (lcoord_hasDerivAt hx (φ s) w a (φ τ)).comp τ (hφ.differentiable (by simp) _).hasDerivAt
      have hsub := hfd.fun_sub hgd
      rw [hcomp.deriv, ih τ] at hsub
      simpa [mul_assoc] using hsub
    have hconst : ∀ τ, f τ - g τ = f s - g s := fun τ =>
      is_const_of_deriv_eq_zero (fun r => (hderiv r).differentiableAt)
        (fun r => (hderiv r).deriv) τ s
    linarith [hconst t, hf0]

/-- Straight-line smooth segment signature equals tExp. -/
lemma tPow_tVec (v : Fin n → ℝ) :
    ∀ (m : ℕ) (w : List (Fin n)),
      tPow (tVec v) m w = if w.length = m then (w.map v).prod else 0
  | 0, w => by
    cases w with
    | nil => simp [tPow, tOne]
    | cons a l => simp [tPow, tOne]
  | m + 1, w => by
    simp only [tPow, tMul]
    cases w using List.reverseRecOn with
    | nil =>
      simp [tVec]
    | append_singleton w a =>
      rw [Finset.sum_eq_single w.length]
      · simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff]
        rw [List.take_left, List.drop_left, tPow_tVec v m w]
        simp only [tVec, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
        split_ifs <;> ring
      · intro i hi hne
        have hi' : i ≤ w.length + 1 := by
          have := Finset.mem_range.mp hi; simp at this; omega
        have hdrop : (w ++ [a]).drop i ≠ [a] ∨ i ≠ w.length := Or.inr hne
        have hlen : ((w ++ [a]).drop i).length ≠ 1 := by
          simp only [List.length_drop, List.length_append, List.length_singleton]
          omega
        cases h : (w ++ [a]).drop i with
        | nil => simp [tVec]
        | cons b l =>
          cases l with
          | nil => exfalso; apply hlen; simp [h]
          | cons c l' => simp [tVec]
      · simp

lemma lcoord_straight (v : Fin n → ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (s : ℝ) :
    ∀ (w : List (Fin n)) (t : ℝ),
      lcoord (fun i τ => v i * φ τ) s w t = tExp ((φ t - φ s) • tVec v) w := by
  have hexp : ∀ (w : List (Fin n)) (r : ℝ),
      tExp (r • tVec v) w = ((w.length.factorial : ℝ)⁻¹) * r ^ w.length * (w.map v).prod := by
    intro w r
    simp only [tExp]
    have hpow : ∀ m, tPow (r • tVec v) m = (r ^ m) • tPow (tVec v) m := by
      intro m
      induction m with
      | zero => simp [tPow]
      | succ m ih =>
        rw [tPow, ih, tSmul_tMul, tMul_tSmul, smul_smul, pow_succ, tPow]
    rw [Finset.sum_eq_single w.length]
    · rw [hpow, Pi.smul_apply, smul_eq_mul, tPow_tVec]; simp; ring
    · intro m _ hm
      rw [hpow, Pi.smul_apply, smul_eq_mul, tPow_tVec, if_neg (Ne.symm hm)]; ring
    · simp
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro t
    rw [lcoord_nil, hexp]; simp
  | append_singleton w a ih =>
    intro t
    have hx : ∀ i, ContDiff ℝ ∞ (fun τ => v i * φ τ) := fun i => contDiff_const.mul hφ
    let f : ℝ → ℝ := fun τ => lcoord (fun i r => v i * φ r) s (w ++ [a]) τ
    let g : ℝ → ℝ := fun τ => tExp ((φ τ - φ s) • tVec v) (w ++ [a])
    have hf0 : f s = g s := by
      simp only [f, g, lcoord_self, tOne, hexp, sub_self, List.length_append, List.length_singleton]
      simp [zero_pow (Nat.succ_ne_zero _)]
    have hderiv : ∀ τ, HasDerivAt (fun τ => f τ - g τ) 0 τ := by
      intro τ
      have hfd : HasDerivAt f (lcoord (fun i r => v i * φ r) s w τ * deriv (fun r => v a * φ r) τ) τ :=
        lcoord_hasDerivAt hx s w a τ
      have hφd : HasDerivAt φ (deriv φ τ) τ := (hφ.differentiable (by simp) _).hasDerivAt
      have hvφ : HasDerivAt (fun r => v a * φ r) (v a * deriv φ τ) τ := hφd.const_mul (v a)
      have hgd : HasDerivAt g
          (((w.length.factorial : ℝ)⁻¹) * (φ τ - φ s) ^ w.length * (w.map v).prod * (v a * deriv φ τ)) τ := by
        have hg_eq : g = fun τ =>
            (((w.length + 1).factorial : ℝ)⁻¹ * ((w.map v).prod * v a)) * (φ τ - φ s) ^ (w.length + 1) := by
          funext τ
          simp only [g, hexp, List.length_append, List.length_singleton,
            List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
          ring
        rw [hg_eq]
        have hpow_d := (hφd.sub_const (φ s)).pow (w.length + 1)
        have hmul_d := hpow_d.const_mul (((w.length + 1).factorial : ℝ)⁻¹ * ((w.map v).prod * v a))
        have heq : (((w.length + 1).factorial : ℝ)⁻¹ * ((w.map v).prod * v a)) *
            (((w.length + 1 : ℕ) : ℝ) * (φ τ - φ s) ^ (w.length + 1 - 1) * deriv φ τ) =
            ((w.length.factorial : ℝ)⁻¹) * (φ τ - φ s) ^ w.length * (w.map v).prod * (v a * deriv φ τ) := by
          rw [Nat.add_sub_cancel]
          have hfac : ((w.length + 1).factorial : ℝ) = ((w.length + 1 : ℕ) : ℝ) * (w.length.factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          have h1 : ((w.length + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have h2 : (w.length.factorial : ℝ) ≠ 0 := by positivity
          rw [hfac]; field_simp
        rw [heq] at hmul_d
        exact hmul_d
      have hsub := hfd.fun_sub hgd
      rw [hvφ.deriv, ih τ, hexp] at hsub
      simpa using hsub
    have hconst : ∀ τ, f τ - g τ = f s - g s := fun τ =>
      is_const_of_deriv_eq_zero (fun r => (hderiv r).differentiableAt)
        (fun r => (hderiv r).deriv) τ s
    linarith [hconst t, hf0]



lemma tExp_smul_deriv {a : TAlg n} (ha : a [] = 0) (w : List (Fin n)) (r : ℝ) :
    HasDerivAt (fun τ => tExp (τ • a) w) (tMul (tExp (r • a)) a w) r := by
  have hpow : ∀ m (τ : ℝ), tPow (τ • a) m w = τ ^ m * tPow a m w := by
    intro m τ
    induction m generalizing w with
    | zero => simp [tPow]
    | succ m ih =>
      simp only [tPow, tMul, Pi.smul_apply, smul_eq_mul]
      simp_rw [ih]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
  have heq : (fun τ => tExp (τ • a) w) = fun τ =>
      ∑ m ∈ Finset.range (w.length + 1), ((m.factorial : ℝ)⁻¹ * tPow a m w) * τ ^ m := by
    funext τ
    simp only [tExp, hpow]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [heq]
  have hd : HasDerivAt
      (fun τ => ∑ m ∈ Finset.range (w.length + 1), ((m.factorial : ℝ)⁻¹ * tPow a m w) * τ ^ m)
      (∑ m ∈ Finset.range (w.length + 1), ((m.factorial : ℝ)⁻¹ * tPow a m w) * ((m : ℝ) * r ^ (m - 1))) r :=
    HasDerivAt.fun_sum fun m _ => (hasDerivAt_pow m r).const_mul _
  have hderiv_eq : ∑ m ∈ Finset.range (w.length + 1),
        ((m.factorial : ℝ)⁻¹ * tPow a m w) * ((m : ℝ) * r ^ (m - 1)) =
      tMul (tExp (r • a)) a w := by
    have htrunc' : ∀ z : List (Fin n), z.length ≤ w.length →
        tExp (r • a) z = ∑ m ∈ Finset.range (w.length + 1), ((m.factorial : ℝ)⁻¹) * (r ^ m * tPow a m z) := by
      intro z hz
      have hbase : tExp (r • a) z = ∑ m ∈ Finset.range (z.length + 1), ((m.factorial : ℝ)⁻¹) * (r ^ m * tPow a m z) := by
        simp only [tExp]
        refine Finset.sum_congr rfl fun m _ => by
          have hpm : tPow (r • a) m z = r ^ m * tPow a m z := by
            have hpm' : ∀ k, tPow (r • a) k = (r ^ k) • tPow a k := by
              intro k; induction k with
              | zero => simp [tPow]
              | succ k ih => rw [tPow, ih, tSmul_tMul, tMul_tSmul, smul_smul, pow_succ, tPow]
            rw [hpm' m]; rfl
          rw [hpm]
      rw [hbase]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hz)) ?_
      intro m _ hm
      have hlt : z.length < m := by simp only [Finset.mem_range] at hm; omega
      rw [tPow_eq_zero_of_lt ha m z hlt, mul_zero, mul_zero]
    have h1 : tMul (tExp (r • a)) a w =
        ∑ m ∈ Finset.range (w.length + 1), ((m.factorial : ℝ)⁻¹) * r ^ m * tPow a (m + 1) w := by
      simp only [tMul]
      calc ∑ i ∈ Finset.range (w.length + 1), tExp (r • a) (w.take i) * a (w.drop i)
          = ∑ i ∈ Finset.range (w.length + 1),
              (∑ m ∈ Finset.range (w.length + 1), ((m.factorial : ℝ)⁻¹) * (r ^ m * tPow a m (w.take i))) * a (w.drop i) := by
            refine Finset.sum_congr rfl fun i _ => by rw [htrunc' (w.take i) (by simp)]
        _ = ∑ m ∈ Finset.range (w.length + 1),
              ((m.factorial : ℝ)⁻¹) * r ^ m * (∑ i ∈ Finset.range (w.length + 1), tPow a m (w.take i) * a (w.drop i)) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = _ := rfl
    rw [h1]
    cases hk : w.length with
    | zero =>
      have hw : w = [] := List.eq_nil_of_length_eq_zero hk
      subst hw
      simp [tPow, tOne_mul, ha]
    | succ k =>
      conv_lhs => rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
      conv_rhs => rw [Finset.sum_range_succ]
      have htop : ((k + 1).factorial : ℝ)⁻¹ * r ^ (k + 1) * tPow a (k + 1 + 1) w = 0 := by
        rw [tPow_eq_zero_of_lt ha (k + 2) w (by omega), mul_zero]
      rw [htop, add_zero]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
      rw [hfac]; field_simp
  rw [hderiv_eq] at hd
  exact hd

-- Part 2 of algebra: tExp_tLog, Magnus Lie-ness, Dynkin-Specht-Wever, and smooth commutator path buildPath.
-- Designed to be appended to RoughAlg in scratch_h1_alg.lean.

section DSWAndBuild



def degPart (k : ℕ) (a : TAlg n) : TAlg n :=
  fun w => if w.length = k then a w else 0

lemma degPart_apply_eq (k : ℕ) (a : TAlg n) {w : List (Fin n)} (hw : w.length = k) :
    degPart k a w = a w := if_pos hw

lemma degPart_apply_ne (k : ℕ) (a : TAlg n) {w : List (Fin n)} (hw : w.length ≠ k) :
    degPart k a w = 0 := if_neg hw

def bracketWord : List (Fin n) → TAlg n
  | [] => 0
  | a :: l => l.foldl (fun acc c => tBracket acc (tSingle c)) (tSingle a)

lemma bracketWord_append_singleton (w : List (Fin n)) (hw : w ≠ []) (c : Fin n) :
    bracketWord (w ++ [c]) = tBracket (bracketWord w) (tSingle c) := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons a l =>
    simp [bracketWord, List.foldl_append]

lemma tMul_homog {a b : TAlg n} {j k : ℕ}
    (ha : ∀ w, w.length ≠ j → a w = 0) (hb : ∀ w, w.length ≠ k → b w = 0) :
    ∀ w, w.length ≠ j + k → tMul a b w = 0 := by
  intro w hw
  simp only [tMul]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  by_cases h1 : (w.take i).length = j
  · have h2 : (w.drop i).length ≠ k := by
      simp only [List.length_take, List.length_drop] at h1 ⊢; omega
    rw [hb _ h2, mul_zero]
  · rw [ha _ h1, zero_mul]

lemma tBracket_homog {a b : TAlg n} {j k : ℕ}
    (ha : ∀ w, w.length ≠ j → a w = 0) (hb : ∀ w, w.length ≠ k → b w = 0) :
    ∀ w, w.length ≠ j + k → tBracket a b w = 0 := by
  intro w hw
  simp only [tBracket, Pi.sub_apply]
  rw [tMul_homog ha hb w hw, tMul_homog hb ha w (by omega), sub_self]

lemma tSingle_homog (i : Fin n) : ∀ w, w.length ≠ 1 → tSingle i w = 0 := by
  intro w hw
  simp only [tSingle]
  rw [if_neg]
  intro h; subst h; exact hw rfl

lemma bracketWord_homog : ∀ (w : List (Fin n)) (z : List (Fin n)),
    z.length ≠ w.length → bracketWord w z = 0 := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro z _; rfl
  | append_singleton w c ih =>
    by_cases hw : w = []
    · subst hw
      intro z hz
      exact tSingle_homog c z (by simpa using hz)
    · rw [bracketWord_append_singleton w hw c]
      intro z hz
      exact tBracket_homog ih (tSingle_homog c) z (by simpa using hz)

lemma tBracket_anticomm (a b : TAlg n) : tBracket a b = -tBracket b a := by
  funext w; simp [tBracket]

lemma tBracket_jacobi (a b c : TAlg n) :
    tBracket a (tBracket b c) = tBracket (tBracket a b) c + tBracket b (tBracket a c) := by
  funext w
  simp only [tBracket, tMul_sub, sub_tMul, tMul_assoc, Pi.add_apply, Pi.sub_apply]
  ring

lemma tBracket_add_left (a b c : TAlg n) : tBracket (a + b) c = tBracket a c + tBracket b c := by
  funext w; simp only [tBracket, add_tMul, tMul_add, Pi.add_apply, Pi.sub_apply]; ring

lemma tBracket_add_right (a b c : TAlg n) : tBracket a (b + c) = tBracket a b + tBracket a c := by
  funext w; simp only [tBracket, add_tMul, tMul_add, Pi.add_apply, Pi.sub_apply]; ring

lemma tBracket_smul_left (r : ℝ) (a b : TAlg n) : tBracket (r • a) b = r • tBracket a b := by
  funext w; simp only [tBracket, tSmul_tMul, tMul_tSmul, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

lemma tBracket_smul_right (r : ℝ) (a b : TAlg n) : tBracket a (r • b) = r • tBracket a b := by
  funext w; simp only [tBracket, tSmul_tMul, tMul_tSmul, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

lemma tBracket_zero_left (a : TAlg n) : tBracket 0 a = 0 := by
  funext w; simp [tBracket, tMul_zero, zero_tMul]

lemma tBracket_zero_right (a : TAlg n) : tBracket a 0 = 0 := by
  funext w; simp [tBracket, tMul_zero, zero_tMul]

def LieSpan (n : ℕ) (k : ℕ) : Submodule ℝ (TAlg n) :=
  Submodule.span ℝ {a | ∃ w : Fin k → Fin n, a = bracketWord (List.ofFn w)}

lemma bracketWord_mem_LieSpan (w : List (Fin n)) :
    bracketWord w ∈ LieSpan n w.length := by
  apply Submodule.subset_span
  refine ⟨fun i => w.get i, ?_⟩
  rw [List.ofFn_get]

lemma mem_LieSpan_homog {k : ℕ} {a : TAlg n} (ha : a ∈ LieSpan n k) :
    ∀ z, z.length ≠ k → a z = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨w, rfl⟩ z hz
    exact bracketWord_homog (List.ofFn w) z (by simpa using hz)
  · intro z _; rfl
  · intro x y _ _ hx hy z hz
    simp [hx z hz, hy z hz]
  · intro r x _ hx z hz
    simp [hx z hz]

lemma tBracket_mem_LieSpan_single {k : ℕ} (hk : 1 ≤ k) {a : TAlg n} (ha : a ∈ LieSpan n k) (c : Fin n) :
    tBracket a (tSingle c) ∈ LieSpan n (k + 1) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨w, rfl⟩
    have hne : List.ofFn w ≠ [] := by
      intro h; have := congr_arg List.length h; simp at this; omega
    rw [← bracketWord_append_singleton (List.ofFn w) hne c]
    have hlen : (List.ofFn w ++ [c]).length = k + 1 := by simp
    rw [← hlen]
    exact bracketWord_mem_LieSpan _
  · rw [tBracket_zero_left]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [tBracket_add_left]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx
    rw [tBracket_smul_left]; exact Submodule.smul_mem _ r hx

lemma tBracket_mem_LieSpan_word : ∀ (m : ℕ) (u : List (Fin n)), u.length = m → 1 ≤ m →
    ∀ (k : ℕ), 1 ≤ k → ∀ {a : TAlg n}, a ∈ LieSpan n k →
      tBracket a (bracketWord u) ∈ LieSpan n (k + m)
  | 0, _, _, hm, _, _, _, _ => by omega
  | 1, u, hu, _, k, hk, a, ha => by
    cases u with
    | nil => simp at hu
    | cons c rest =>
      cases rest with
      | nil => exact tBracket_mem_LieSpan_single hk ha c
      | cons _ _ => simp at hu
  | m + 2, u, hu, _, k, hk, a, ha => by
    cases u using List.reverseRecOn with
    | nil => simp at hu
    | append_singleton v c =>
      have hvlen : v.length = m + 1 := by simp at hu; omega
      have hvne : v ≠ [] := by intro h; subst h; simp at hvlen
      rw [bracketWord_append_singleton v hvne c, tBracket_jacobi]
      have h1 : tBracket a (bracketWord v) ∈ LieSpan n (k + (m + 1)) :=
        tBracket_mem_LieSpan_word (m + 1) v hvlen (by omega) k hk ha
      have h1' : tBracket (tBracket a (bracketWord v)) (tSingle c) ∈ LieSpan n (k + (m + 2)) := by
        simpa [Nat.add_assoc] using tBracket_mem_LieSpan_single (by omega) h1 c
      have h2 : tBracket a (tSingle c) ∈ LieSpan n (k + 1) :=
        tBracket_mem_LieSpan_single hk ha c
      have h2' : tBracket (tBracket a (tSingle c)) (bracketWord v) ∈ LieSpan n (k + 1 + (m + 1)) :=
        tBracket_mem_LieSpan_word (m + 1) v hvlen (by omega) (k + 1) (by omega) h2
      have h2'' : tBracket (bracketWord v) (tBracket a (tSingle c)) ∈ LieSpan n (k + (m + 2)) := by
        rw [tBracket_anticomm]
        have heq : k + 1 + (m + 1) = k + (m + 2) := by omega
        rw [heq] at h2'
        exact Submodule.neg_mem _ h2'
      exact Submodule.add_mem _ h1' h2''

lemma tBracket_mem_LieSpan {j m : ℕ} (hj : 1 ≤ j) (hm : 1 ≤ m)
    {a b : TAlg n} (ha : a ∈ LieSpan n j) (hb : b ∈ LieSpan n m) :
    tBracket a b ∈ LieSpan n (j + m) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
  · rintro _ ⟨w, rfl⟩
    exact tBracket_mem_LieSpan_word m (List.ofFn w) (by simp) hm j hj ha
  · rw [tBracket_zero_right]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [tBracket_add_right]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx
    rw [tBracket_smul_right]; exact Submodule.smul_mem _ r hx



def rAct (y : TAlg n) : List (Fin n) → TAlg n
  | [] => y
  | c :: l => rAct (tBracket y (tSingle c)) l

lemma rAct_append (y : TAlg n) (l₁ l₂ : List (Fin n)) :
    rAct y (l₁ ++ l₂) = rAct (rAct y l₁) l₂ := by
  induction l₁ generalizing y with
  | nil => rfl
  | cons c l₁ ih => simp [rAct, ih]

lemma bracketWord_eq_rAct (a : Fin n) (l : List (Fin n)) :
    bracketWord (a :: l) = rAct (tSingle a) l := by
  simp only [bracketWord]
  generalize tSingle a = y
  induction l generalizing y with
  | nil => rfl
  | cons c l ih => simp [rAct, ih]

def dynkin (k : ℕ) (u : TAlg n) : TAlg n :=
  ∑ w : Fin k → Fin n, u (List.ofFn w) • bracketWord (List.ofFn w)

def rActT (y : TAlg n) (m : ℕ) (v : TAlg n) : TAlg n :=
  ∑ w : Fin m → Fin n, v (List.ofFn w) • rAct y (List.ofFn w)

lemma dynkin_add (k : ℕ) (u v : TAlg n) : dynkin k (u + v) = dynkin k u + dynkin k v := by
  simp [dynkin, add_smul, Finset.sum_add_distrib]

lemma dynkin_sub (k : ℕ) (u v : TAlg n) : dynkin k (u - v) = dynkin k u - dynkin k v := by
  simp [dynkin, sub_smul, Finset.sum_sub_distrib]

lemma dynkin_smul (k : ℕ) (r : ℝ) (u : TAlg n) : dynkin k (r • u) = r • dynkin k u := by
  simp [dynkin, mul_smul, Finset.smul_sum]

lemma rActT_add_right (y : TAlg n) (m : ℕ) (u v : TAlg n) :
    rActT y m (u + v) = rActT y m u + rActT y m v := by
  simp [rActT, add_smul, Finset.sum_add_distrib]

lemma rActT_sub_right (y : TAlg n) (m : ℕ) (u v : TAlg n) :
    rActT y m (u - v) = rActT y m u - rActT y m v := by
  simp [rActT, sub_smul, Finset.sum_sub_distrib]

lemma rActT_smul_right (y : TAlg n) (m : ℕ) (r : ℝ) (u : TAlg n) :
    rActT y m (r • u) = r • rActT y m u := by
  simp [rActT, mul_smul, Finset.smul_sum]

lemma rAct_add_left (y₁ y₂ : TAlg n) (l : List (Fin n)) :
    rAct (y₁ + y₂) l = rAct y₁ l + rAct y₂ l := by
  induction l generalizing y₁ y₂ with
  | nil => rfl
  | cons c l ih => simp [rAct, tBracket_add_left, ih]

lemma rAct_smul_left (r : ℝ) (y : TAlg n) (l : List (Fin n)) :
    rAct (r • y) l = r • rAct y l := by
  induction l generalizing y with
  | nil => rfl
  | cons c l ih => simp [rAct, tBracket_smul_left, ih]

lemma rActT_add_left (y₁ y₂ : TAlg n) (m : ℕ) (v : TAlg n) :
    rActT (y₁ + y₂) m v = rActT y₁ m v + rActT y₂ m v := by
  simp [rActT, rAct_add_left, smul_add, Finset.sum_add_distrib]

lemma rActT_smul_left (r : ℝ) (y : TAlg n) (m : ℕ) (v : TAlg n) :
    rActT (r • y) m v = r • rActT y m v := by
  unfold rActT
  simp only [rAct_smul_left, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => smul_comm _ _ _

lemma rActT_sum_left {ι : Type*} (s : Finset ι) (f : ι → TAlg n) (m : ℕ) (v : TAlg n) :
    rActT (∑ i ∈ s, f i) m v = ∑ i ∈ s, rActT (f i) m v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, rActT]
    have hz : ∀ l, rAct (0 : TAlg n) l = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons c l ih => simp [rAct, tBracket_zero_left, ih]
    simp [hz]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, rActT_add_left, ih]

lemma rActT_tMul {a b : TAlg n} {j k : ℕ}
    (ha : ∀ w, w.length ≠ j → a w = 0) (hb : ∀ w, w.length ≠ k → b w = 0) (y : TAlg n) :
    rActT y (j + k) (tMul a b) = rActT (rActT y j a) k b := by
  conv_lhs => unfold rActT
  let e : (Fin j → Fin n) × (Fin k → Fin n) ≃ (Fin (j + k) → Fin n) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun w => (fun i => w (Fin.castAdd k i), fun i => w (Fin.natAdd j i))
      left_inv := fun p => by
        ext i
        · simp [Fin.append_left]
        · simp [Fin.append_right]
      right_inv := fun w => by
        ext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp [Fin.append_left]
        · simp [Fin.append_right] }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  conv_rhs => arg 1; unfold rActT
  rw [rActT_sum_left]
  simp_rw [rActT_smul_left]
  refine Finset.sum_congr rfl fun w₁ _ => ?_
  rw [rActT, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w₂ _ => ?_
  have hofFn : List.ofFn (e (w₁, w₂)) = List.ofFn w₁ ++ List.ofFn w₂ := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    have hijk : i < j + k := by simpa using h₁
    simp only [e, Equiv.coe_fn_mk, List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with hi
    · have : (⟨i, hijk⟩ : Fin (j + k)) = Fin.castAdd k ⟨i, hi⟩ := rfl
      rw [this, Fin.append_left]
    · have : (⟨i, hijk⟩ : Fin (j + k)) = Fin.natAdd j ⟨i - j, by omega⟩ := by
        ext; simp; omega
      rw [this, Fin.append_right]
  rw [hofFn, rAct_append, smul_smul]
  congr 1
  simp only [tMul]
  rw [Finset.sum_eq_single j]
  · simp [List.take_left, List.drop_left]
  · intro i hi hne
    have hlen : ((List.ofFn w₁ ++ List.ofFn w₂).take i).length ≠ j := by
      simp only [List.length_take, List.length_append, List.length_ofFn]
      have hi' : i ≤ (List.ofFn w₁ ++ List.ofFn w₂).length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [List.length_append, List.length_ofFn] at hi'
      omega
    rw [ha _ hlen, zero_mul]
  · intro h; exfalso; apply h; exact Finset.mem_range.mpr (by simp)

lemma dynkin_tMul {a b : TAlg n} {j k : ℕ} (hj : 1 ≤ j)
    (ha : ∀ w, w.length ≠ j → a w = 0) (hb : ∀ w, w.length ≠ k → b w = 0) :
    dynkin (j + k) (tMul a b) = rActT (dynkin j a) k b := by
  unfold dynkin
  let e : (Fin j → Fin n) × (Fin k → Fin n) ≃ (Fin (j + k) → Fin n) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun w => (fun i => w (Fin.castAdd k i), fun i => w (Fin.natAdd j i))
      left_inv := fun p => by ext i <;> simp [Fin.append_left, Fin.append_right]
      right_inv := fun w => by
        ext i; refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp [Fin.append_left, Fin.append_right] }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, rActT_sum_left]
  refine Finset.sum_congr rfl fun w₁ _ => ?_
  rw [rActT_smul_left, rActT, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w₂ _ => ?_
  have hofFn : List.ofFn (e (w₁, w₂)) = List.ofFn w₁ ++ List.ofFn w₂ := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    have hijk : i < j + k := by simpa using h₁
    simp only [e, Equiv.coe_fn_mk, List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with hi
    · have : (⟨i, hijk⟩ : Fin (j + k)) = Fin.castAdd k ⟨i, hi⟩ := rfl
      rw [this, Fin.append_left]
    · have : (⟨i, hijk⟩ : Fin (j + k)) = Fin.natAdd j ⟨i - j, by omega⟩ := by
        ext; simp; omega
      rw [this, Fin.append_right]
  have hbw : bracketWord (List.ofFn w₁ ++ List.ofFn w₂) = rAct (bracketWord (List.ofFn w₁)) (List.ofFn w₂) := by
    cases hw : List.ofFn w₁ with
    | nil =>
      have := congr_arg List.length hw; simp at this; omega
    | cons c rest =>
      rw [List.cons_append, bracketWord_eq_rAct, bracketWord_eq_rAct, rAct_append]
  rw [hofFn, hbw, smul_smul]
  congr 1
  simp only [tMul]
  rw [Finset.sum_eq_single j]
  · simp [List.take_left, List.drop_left]
  · intro i hi hne
    have hlen : ((List.ofFn w₁ ++ List.ofFn w₂).take i).length ≠ j := by
      simp only [List.length_take, List.length_append, List.length_ofFn]
      have hi' : i ≤ (List.ofFn w₁ ++ List.ofFn w₂).length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [List.length_append, List.length_ofFn] at hi'
      omega
    rw [ha _ hlen, zero_mul]
  · intro h; exfalso; apply h; exact Finset.mem_range.mpr (by simp)

lemma eq_const_of_ofFn_singleton {u : Fin 1 → Fin n} {c : Fin n} (h : List.ofFn u = [c]) :
    u = fun _ => c := by
  have h1 : [u 0] = [c] := by simpa [List.ofFn_succ] using h
  have h0 : u 0 = c := (List.cons.inj h1).1
  funext i
  rw [Subsingleton.elim i 0, h0]

lemma rActT_bracketWord : ∀ (w : List (Fin n)), w ≠ [] → ∀ (y : TAlg n),
    rActT y w.length (bracketWord w) = tBracket y (bracketWord w) := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro h; exact (h rfl).elim
  | append_singleton w c ih =>
    intro _ y
    by_cases hw : w = []
    · subst hw
      simp only [List.nil_append, List.length_singleton, bracketWord, List.foldl_nil, rActT]
      rw [Finset.sum_eq_single (fun _ : Fin 1 => c)]
      · simp [tSingle, rAct]
      · intro u _ hu
        have hne : List.ofFn u ≠ [c] := fun heq => hu (eq_const_of_ofFn_singleton heq)
        rw [tSingle, if_neg hne, zero_smul]
      · simp
    · rw [bracketWord_append_singleton w hw c]
      have hlen : (w ++ [c]).length = w.length + 1 := by simp
      rw [hlen]
      conv_lhs => rw [tBracket]
      rw [rActT_sub_right]
      have h1 := rActT_tMul (bracketWord_homog w) (tSingle_homog c) y
      have h2 := rActT_tMul (tSingle_homog c) (bracketWord_homog w) y
      have hlen2 : 1 + w.length = w.length + 1 := Nat.add_comm 1 w.length
      rw [hlen2] at h2
      rw [h1, h2, ih hw y]
      have hsing : ∀ z : TAlg n, rActT z 1 (tSingle c) = tBracket z (tSingle c) := by
        intro z
        simp only [rActT]
        rw [Finset.sum_eq_single (fun _ : Fin 1 => c)]
        · simp [tSingle, rAct]
        · intro u _ hu
          have hne : List.ofFn u ≠ [c] := fun heq => hu (eq_const_of_ofFn_singleton heq)
          rw [tSingle, if_neg hne, zero_smul]
        · simp
      rw [hsing, hsing, ih hw (tBracket y (tSingle c))]
      symm
      rw [tBracket_jacobi, tBracket_anticomm (bracketWord w) (tBracket y (tSingle c))]
      funext z; simp [tBracket]; ring

lemma dynkin_bracketWord : ∀ (w : List (Fin n)), w ≠ [] →
    dynkin w.length (bracketWord w) = (w.length : ℝ) • bracketWord w := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro h; exact (h rfl).elim
  | append_singleton w c ih =>
    intro _
    by_cases hw : w = []
    · subst hw
      simp only [List.nil_append, List.length_singleton, Nat.cast_one, one_smul,
        bracketWord, List.foldl_nil, dynkin]
      rw [Finset.sum_eq_single (fun _ : Fin 1 => c)]
      · simp [tSingle, bracketWord]
      · intro u _ hu
        have hne : List.ofFn u ≠ [c] := fun heq => hu (eq_const_of_ofFn_singleton heq)
        rw [tSingle, if_neg hne, zero_smul]
      · simp
    · have hwlen : 1 ≤ w.length := List.length_pos_iff.mpr hw
      rw [bracketWord_append_singleton w hw c]
      have hlen : (w ++ [c]).length = w.length + 1 := by simp
      rw [hlen, tBracket, dynkin_sub]
      have h1 := dynkin_tMul hwlen (bracketWord_homog w) (tSingle_homog c)
      have h2 := dynkin_tMul (le_refl 1) (tSingle_homog c) (bracketWord_homog w)
      have hlen2 : 1 + w.length = w.length + 1 := Nat.add_comm 1 w.length
      rw [hlen2] at h2
      rw [h1, h2, ih hw]
      have hd1 : dynkin 1 (tSingle c) = tSingle c := by
        simp only [dynkin]
        rw [Finset.sum_eq_single (fun _ : Fin 1 => c)]
        · simp [tSingle, bracketWord]
        · intro u _ hu
          have hne : List.ofFn u ≠ [c] := fun heq => hu (eq_const_of_ofFn_singleton heq)
          rw [tSingle, if_neg hne, zero_smul]
        · simp
      have hsing : ∀ z : TAlg n, rActT z 1 (tSingle c) = tBracket z (tSingle c) := by
        intro z
        simp only [rActT]
        rw [Finset.sum_eq_single (fun _ : Fin 1 => c)]
        · simp [tSingle, rAct]
        · intro u _ hu
          have hne : List.ofFn u ≠ [c] := fun heq => hu (eq_const_of_ofFn_singleton heq)
          rw [tSingle, if_neg hne, zero_smul]
        · simp
      rw [hd1, hsing, rActT_bracketWord w hw (tSingle c), tBracket_smul_left,
        tBracket_anticomm (tSingle c) (bracketWord w)]
      push_cast
      rw [add_smul, one_smul, sub_neg_eq_add]
      rfl

theorem dynkin_eq_nsmul {k : ℕ} (hk : 1 ≤ k) {L : TAlg n} (hL : L ∈ LieSpan n k) :
    dynkin k L = (k : ℝ) • L := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hL
  · rintro _ ⟨w, rfl⟩
    have hne : List.ofFn w ≠ [] := by
      intro h; have := congr_arg List.length h; simp at this; omega
    simpa using dynkin_bracketWord (List.ofFn w) hne
  · simp [dynkin]
  · intro x y _ _ hx hy
    rw [dynkin_add, hx, hy, smul_add]
  · intro r x _ hx
    rw [dynkin_smul, hx, smul_comm]

end DSWAndBuild

-- Part 3: tExp_tLog, tExp_add_comm, and Magnus logDeriv formula (split into fast lemmas).

section MagnusAndPaths

lemma tPow_smul (r : ℝ) (a : TAlg n) : ∀ m, tPow (r • a) m = (r ^ m) • tPow a m
  | 0 => by simp [tPow]
  | m + 1 => by
    rw [tPow, tPow_smul r a m, tSmul_tMul, tMul_tSmul, smul_smul, pow_succ, tPow]

lemma tExp_trunc {a : TAlg n} (ha : a [] = 0) (N : ℕ) (w : List (Fin n)) (hw : w.length ≤ N) :
    tExp a w = ∑ m ∈ Finset.range (N + 1), ((m.factorial : ℝ)⁻¹) * tPow a m w := by
  unfold tExp
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hw)) ?_
  intro m _ hm
  have hlt : w.length < m := by simp only [Finset.mem_range] at hm; omega
  rw [tPow_eq_zero_of_lt ha m w hlt, mul_zero]

lemma tExp_zero : tExp (0 : TAlg n) = tOne := by
  funext w; simp only [tExp]
  rw [Finset.sum_eq_single 0]
  · simp [tPow]
  · intro m _ hm; cases m with | zero => exact (hm rfl).elim | succ k => simp [tPow, tMul_zero]
  · simp

lemma tMul_tPow_comm (u : TAlg n) (m : ℕ) : tMul (tPow u m) u = tMul u (tPow u m) := by
  rw [← tPow, tPow_succ_left]

lemma tMul_comm_tExp {a b : TAlg n} (hb : b [] = 0) (hcomm : tMul a b = tMul b a) (r : ℝ) :
    tMul a (tExp (r • b)) = tMul (tExp (r • b)) a := by
  funext z
  have hpa : ∀ m, tMul a (tPow b m) = tMul (tPow b m) a := by
    intro m; induction m with
    | zero => simp [tPow, tMul_one, tOne_mul]
    | succ m ih => rw [tPow, ← tMul_assoc, ih, tMul_assoc, hcomm, ← tMul_assoc]
  have htr : ∀ u : List (Fin n), u.length ≤ z.length →
      tExp (r • b) u = ∑ m ∈ Finset.range (z.length + 1), ((m.factorial : ℝ)⁻¹ * r ^ m) * tPow b m u := by
    intro u hu
    have hb' : tExp (r • b) u = ∑ m ∈ Finset.range (u.length + 1), ((m.factorial : ℝ)⁻¹ * r ^ m) * tPow b m u := by
      simp only [tExp, tPow_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hb']
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hu)) ?_
    intro m _ hm; have hlt : u.length < m := by simp only [Finset.mem_range] at hm; omega
    rw [tPow_eq_zero_of_lt hb m u hlt, mul_zero]
  simp only [tMul]
  calc ∑ i ∈ Finset.range (z.length + 1), a (z.take i) * tExp (r • b) (z.drop i)
      = ∑ m ∈ Finset.range (z.length + 1), ((m.factorial : ℝ)⁻¹ * r ^ m) * tMul a (tPow b m) z := by
        simp_rw [fun i => htr (z.drop i) (by simp), Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [tMul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ m ∈ Finset.range (z.length + 1), ((m.factorial : ℝ)⁻¹ * r ^ m) * tMul (tPow b m) a z := by
        refine Finset.sum_congr rfl fun m _ => by rw [hpa m]
    _ = ∑ i ∈ Finset.range (z.length + 1), tExp (r • b) (z.take i) * a (z.drop i) := by
        simp_rw [fun i => htr (z.take i) (by simp), Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [tMul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring

lemma tMul_hasDerivAt {f g f' g' : ℝ → TAlg n} {r : ℝ}
    (hf : ∀ v, HasDerivAt (fun τ => f τ v) (f' r v) r)
    (hg : ∀ v, HasDerivAt (fun τ => g τ v) (g' r v) r)
    (w : List (Fin n)) :
    HasDerivAt (fun τ => tMul (f τ) (g τ) w) (tMul (f' r) (g r) w + tMul (f r) (g' r) w) r := by
  simp only [tMul]
  have hd := HasDerivAt.fun_sum (u := Finset.range (w.length + 1)) fun i _ =>
    (hf (w.take i)).mul (hg (w.drop i))
  have heq : ∑ i ∈ Finset.range (w.length + 1),
      (f' r (w.take i) * g r (w.drop i) + f r (w.take i) * g' r (w.drop i)) =
      tMul (f' r) (g r) w + tMul (f r) (g' r) w := Finset.sum_add_distrib
  rw [heq] at hd
  exact hd

lemma tExp_neg_smul_deriv {a : TAlg n} (ha : a [] = 0) (w : List (Fin n)) (r : ℝ) :
    HasDerivAt (fun τ => tExp ((-τ) • a) w) (tMul (tExp ((-r) • a)) (-a) w) r := by
  have h := (tExp_smul_deriv ha w (-r)).comp r (hasDerivAt_neg r)
  have heq : tMul (tExp ((-r) • a)) a w * -1 = tMul (tExp ((-r) • a)) (-a) w := by
    have hneg : (-a) = (-1 : ℝ) • a := by funext z; simp
    rw [hneg, tMul_tSmul]; simp
  rw [heq] at h
  exact h

lemma tPow_hasDerivAt_comm {f f' : ℝ → TAlg n} {r : ℝ}
    (hf : ∀ v, HasDerivAt (fun τ => f τ v) (f' r v) r)
    (hcomm : tMul (f r) (f' r) = tMul (f' r) (f r)) :
    ∀ (m : ℕ) (w : List (Fin n)),
      HasDerivAt (fun τ => tPow (f τ) m w) ((m : ℝ) * tMul (tPow (f r) (m - 1)) (f' r) w) r
  | 0, w => by
    simp only [tPow, Nat.cast_zero, zero_mul]
    exact hasDerivAt_const r (tOne w)
  | m + 1, w => by
    have hprev := tPow_hasDerivAt_comm hf hcomm m
    have hmul := tMul_hasDerivAt (f := fun τ => tPow (f τ) m) (g := f)
      (f' := fun _ => (m : ℝ) • tMul (tPow (f r) (m - 1)) (f' r)) (g' := f')
      (fun v => hprev v) hf w
    have heq : tMul ((m : ℝ) • tMul (tPow (f r) (m - 1)) (f' r)) (f r) w + tMul (tPow (f r) m) (f' r) w =
        (((m + 1 : ℕ) : ℝ) * tMul (tPow (f r) (m + 1 - 1)) (f' r) w) := by
      cases m with
      | zero =>
        simp [tPow, zero_tMul, tOne_mul]
      | succ k =>
        have hcomm_pow : tMul (tMul (tPow (f r) k) (f' r)) (f r) = tMul (tPow (f r) (k + 1)) (f' r) := by
          rw [tMul_assoc, ← hcomm, ← tMul_assoc, ← tPow]
        simp only [Nat.add_sub_cancel, tSmul_tMul, hcomm_pow, Pi.smul_apply, smul_eq_mul]
        push_cast; ring
    rw [heq] at hmul
    exact hmul

lemma tExp_hasDerivAt_comm {f f' : ℝ → TAlg n} {r : ℝ}
    (h0 : ∀ τ, f τ [] = 0)
    (hf : ∀ v, HasDerivAt (fun τ => f τ v) (f' r v) r)
    (hcomm : tMul (f r) (f' r) = tMul (f' r) (f r))
    (w : List (Fin n)) :
    HasDerivAt (fun τ => tExp (f τ) w) (tMul (tExp (f r)) (f' r) w) r := by
  have hd : HasDerivAt (fun τ => tExp (f τ) w)
      (∑ m ∈ Finset.range (w.length + 1),
        ((m.factorial : ℝ)⁻¹) * ((m : ℝ) * tMul (tPow (f r) (m - 1)) (f' r) w)) r :=
    HasDerivAt.fun_sum fun m _ => (tPow_hasDerivAt_comm hf hcomm m w).const_mul _
  have heq : ∑ m ∈ Finset.range (w.length + 1),
        ((m.factorial : ℝ)⁻¹) * ((m : ℝ) * tMul (tPow (f r) (m - 1)) (f' r) w) =
      tMul (tExp (f r)) (f' r) w := by
    have h1 : tMul (tExp (f r)) (f' r) w =
        ∑ m ∈ Finset.range (w.length + 1), ((m.factorial : ℝ)⁻¹) * tMul (tPow (f r) m) (f' r) w := by
      simp only [tMul]
      calc ∑ i ∈ Finset.range (w.length + 1), tExp (f r) (w.take i) * f' r (w.drop i)
          = ∑ i ∈ Finset.range (w.length + 1),
              (∑ m ∈ Finset.range (w.length + 1), ((m.factorial : ℝ)⁻¹) * tPow (f r) m (w.take i)) * f' r (w.drop i) := by
            refine Finset.sum_congr rfl fun i _ => by rw [tExp_trunc (h0 r) w.length (w.take i) (by simp)]
        _ = ∑ m ∈ Finset.range (w.length + 1),
              ((m.factorial : ℝ)⁻¹) * (∑ i ∈ Finset.range (w.length + 1), tPow (f r) m (w.take i) * f' r (w.drop i)) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    have hf'0 : f' r [] = 0 := by
      have h1 := hf []
      have h2 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 r := hasDerivAt_const r 0
      have heq0 : (fun τ => f τ []) = fun _ => 0 := funext h0
      rw [heq0] at h1
      exact h1.unique h2
    cases hk : w.length with
    | zero =>
      have hw : w = [] := List.eq_nil_of_length_eq_zero hk
      subst hw; simp [tPow, tOne_mul, hf'0]
    | succ k =>
      conv_lhs => rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
      conv_rhs => rw [Finset.sum_range_succ]
      have htop : ((k + 1).factorial : ℝ)⁻¹ * tMul (tPow (f r) (k + 1)) (f' r) w = 0 := by
        have hz : tMul (tPow (f r) (k + 1)) (f' r) w = 0 := by
          simp only [tMul]
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi' : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          by_cases hlt : i < k + 1
          · rw [tPow_eq_zero_of_lt (h0 r) (k + 1) (w.take i) (by simp; omega), zero_mul]
          · have hd0 : w.drop i = [] := by rw [List.drop_eq_nil_iff]; omega
            rw [hd0, hf'0, mul_zero]
        rw [hz, mul_zero]
      rw [htop, add_zero]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
      rw [hfac]; field_simp
  rw [heq] at hd
  exact hd

lemma tMul_neg_right (a b : TAlg n) : tMul a (-b) = -(tMul a b) := by
  have hs : -b = (-1 : ℝ) • b := by funext z; simp
  rw [hs, tMul_tSmul]; funext z; simp

lemma tMul_cancel_comm (a b c : TAlg n) (hbc : tMul b c = tMul c b) (w : List (Fin n)) :
    tMul (tMul a (tMul b c)) c w + tMul a (-(tMul c (tMul b c))) w = 0 := by
  have h0 : tMul (tMul a (tMul b c)) c = tMul a (tMul c (tMul b c)) := by
    calc tMul (tMul a (tMul b c)) c
        = tMul a (tMul (tMul b c) c) := tMul_assoc _ _ _
      _ = tMul a (tMul (tMul c b) c) := by rw [hbc]
      _ = tMul a (tMul c (tMul b c)) := by rw [tMul_assoc]
  rw [h0, tMul_neg_right]; simp

lemma tLog_line_deriv {u : TAlg n} (hu : u [] = 0) (r : ℝ) (w : List (Fin n)) :
    HasDerivAt (fun τ : ℝ => tLog (tOne + τ • u) w) (tMul u (tInv (tOne + r • u)) w) r := by
  have hG0 : ∀ τ : ℝ, ((tOne + τ • u : TAlg n) []) = 1 := fun τ => by
    change tOne [] + τ * u [] = 1; simp [tOne, hu]
  have hGu : ∀ τ : ℝ, (tOne + τ • u : TAlg n) - tOne = τ • u := fun τ => by
    funext z; change (tOne z + τ * u z) - tOne z = τ * u z; ring
  have hAeq : (fun τ => tLog (tOne + τ • u) w) = fun τ =>
      ∑ m ∈ Finset.range (w.length + 1),
        (if m = 0 then 0 else ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * tPow u m w) * τ ^ m := by
    funext τ; simp only [tLog, hGu, tPow_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
  rw [hAeq]
  have hd := HasDerivAt.fun_sum (u := Finset.range (w.length + 1)) fun m _ =>
    (hasDerivAt_pow m r).const_mul (if m = 0 then 0 else ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * tPow u m w)
  have hF : tMul u (tInv (tOne + r • u)) w =
      ∑ m ∈ Finset.range (w.length + 1), (-1 : ℝ) ^ m * r ^ m * tPow u (m + 1) w := by
    simp only [tMul]
    calc ∑ i ∈ Finset.range (w.length + 1), u (w.take i) * tInv (tOne + r • u) (w.drop i)
        = ∑ i ∈ Finset.range (w.length + 1),
            u (w.take i) * ∑ m ∈ Finset.range (w.length + 1), (-1 : ℝ) ^ m * (r ^ m * tPow u m (w.drop i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have htr := tInv_eq_trunc (hG0 r) w.length (w.drop i) (by simp)
          simp only [htr, hGu, tPow_smul, Pi.smul_apply, smul_eq_mul]
      _ = ∑ m ∈ Finset.range (w.length + 1),
            (-1 : ℝ) ^ m * r ^ m * ∑ i ∈ Finset.range (w.length + 1), u (w.take i) * tPow u m (w.drop i) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
          refine Finset.sum_congr rfl fun m _ => by
            have : tPow u (m + 1) w = ∑ i ∈ Finset.range (w.length + 1), u (w.take i) * tPow u m (w.drop i) := by
              rw [tPow_succ_left]; rfl
            rw [this]
  have heq : ∑ m ∈ Finset.range (w.length + 1),
        (if m = 0 then 0 else ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * tPow u m w) * ((m : ℝ) * r ^ (m - 1)) =
      tMul u (tInv (tOne + r • u)) w := by
    rw [hF]
    cases hk : w.length with
    | zero =>
      have hw : w = [] := List.eq_nil_of_length_eq_zero hk
      subst hw; simp [tPow, tOne_mul, hu]
    | succ k =>
      conv_lhs => rw [Finset.sum_range_succ']
      simp only [ite_true, zero_mul, add_zero, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false]
      conv_rhs => rw [Finset.sum_range_succ]
      have htop : (-1 : ℝ) ^ (k + 1) * r ^ (k + 1) * tPow u (k + 1 + 1) w = 0 := by
        rw [tPow_eq_zero_of_lt hu (k + 2) w (by omega), mul_zero]
      rw [htop, add_zero]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hpow1 : (-1 : ℝ) ^ (m + 1 + 1) = (-1 : ℝ) ^ m := by rw [pow_succ, pow_succ]; ring
      rw [hpow1]; field_simp
  rw [heq] at hd
  exact hd

lemma tInv_line_deriv {u : TAlg n} (hu : u [] = 0) (r : ℝ) (w : List (Fin n)) :
    HasDerivAt (fun τ => tInv (tOne + τ • u) w)
      (-(tMul (tInv (tOne + r • u)) (tMul u (tInv (tOne + r • u))) w)) r := by
  let G : ℝ → TAlg n := fun τ => tOne + τ • u
  have hG0 : ∀ τ, G τ [] = 1 := fun τ => by simp [G, tOne, hu]
  have hGu : ∀ τ, G τ - tOne = τ • u := fun τ => by funext z; simp [G]
  let F : ℝ → TAlg n := fun τ => tInv (G τ)
  have hF_diff : ∀ v, DifferentiableAt ℝ (fun τ => F τ v) r := by
    intro v
    have hFeq : (fun τ => F τ v) = fun τ =>
        ∑ m ∈ Finset.range (v.length + 1), ((-1 : ℝ) ^ m * tPow u m v) * τ ^ m := by
      funext τ; simp only [F, tInv, hGu, tPow_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hFeq]
    exact DifferentiableAt.fun_sum fun m _ => (differentiableAt_pow m).const_mul _
  let F' : TAlg n := fun v => deriv (fun τ => F τ v) r
  have hFd : ∀ v, HasDerivAt (fun τ => F τ v) (F' v) r := fun v => (hF_diff v).hasDerivAt
  have hGd : ∀ v, HasDerivAt (fun τ => G τ v) (u v) r := by
    intro v
    have : HasDerivAt (fun τ => tOne v + τ * u v) (0 + 1 * u v) r :=
      (hasDerivAt_const r (tOne v)).add ((hasDerivAt_id r).mul_const (u v))
    simpa [G] using this
  have hprod_d : ∀ z, tMul u (F r) z + tMul (G r) F' z = 0 := by
    intro z
    have h1 := tMul_hasDerivAt (f := G) (g := F) (f' := fun _ => u) (g' := fun _ => F') hGd hFd z
    have hconst : (fun τ => tMul (G τ) (F τ) z) = fun _ => tOne z := by
      funext τ; rw [tMul_tInv (hG0 τ)]
    rw [hconst] at h1
    exact h1.unique (hasDerivAt_const r (tOne z))
  have hGF' : tMul (G r) F' = -(tMul u (F r)) := by
    funext z; simp only [Pi.neg_apply]; linarith [hprod_d z]
  have hF'_eq : F' = -(tMul (F r) (tMul u (F r))) := by
    calc F' = tMul tOne F' := (tOne_mul _).symm
      _ = tMul (tMul (F r) (G r)) F' := by rw [tInv_tMul (hG0 r)]
      _ = tMul (F r) (tMul (G r) F') := tMul_assoc _ _ _
      _ = tMul (F r) (-(tMul u (F r))) := by rw [hGF']
      _ = -(tMul (F r) (tMul u (F r))) := by
        have hs : -(tMul u (F r)) = (-1 : ℝ) • tMul u (F r) := by funext z; simp
        rw [hs, tMul_tSmul]; funext z; simp
  have hval : F' w = -(tMul (F r) (tMul u (F r)) w) := congr_fun hF'_eq w
  rw [← hval]
  exact hFd w

lemma tLog_line_comm {u : TAlg n} (hu : u [] = 0) (r : ℝ) :
    tMul (tLog (tOne + r • u)) (tMul u (tInv (tOne + r • u))) =
      tMul (tMul u (tInv (tOne + r • u))) (tLog (tOne + r • u)) := by
  have hG0 : (tOne + r • u : TAlg n) [] = 1 := by
    change tOne [] + r * u [] = 1; simp [tOne, hu]
  have hGu : (tOne + r • u : TAlg n) - tOne = r • u := by
    funext w; change (tOne w + r * u w) - tOne w = r * u w; ring
  have hu_comm_pow : ∀ m, tMul u (tPow u m) = tMul (tPow u m) u := fun m => (tMul_tPow_comm u m).symm
  have hcomm_u : tMul (tLog (tOne + r • u)) u = tMul u (tLog (tOne + r • u)) := by
    funext w
    have htrunc : ∀ z : List (Fin n), z.length ≤ w.length →
        tLog (tOne + r • u) z = ∑ m ∈ Finset.range (w.length + 1),
          (if m = 0 then 0 else ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * r ^ m) * tPow u m z := by
      intro z hz
      have hbase : tLog (tOne + r • u) z = ∑ m ∈ Finset.range (z.length + 1),
          (if m = 0 then 0 else ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * r ^ m) * tPow u m z := by
        simp only [tLog, hGu, tPow_smul, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
      rw [hbase]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hz)) ?_
      intro m _ hm; have hlt : z.length < m := by simp only [Finset.mem_range] at hm; omega
      rw [tPow_eq_zero_of_lt hu m z hlt, mul_zero]
    simp only [tMul]
    have hL1 : ∑ i ∈ Finset.range (w.length + 1), tLog (tOne + r • u) (w.take i) * u (w.drop i) =
        ∑ m ∈ Finset.range (w.length + 1),
          (if m = 0 then 0 else ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * r ^ m) * tMul (tPow u m) u w := by
      calc ∑ i ∈ Finset.range (w.length + 1), tLog (tOne + r • u) (w.take i) * u (w.drop i)
          = ∑ i ∈ Finset.range (w.length + 1),
              (∑ m ∈ Finset.range (w.length + 1),
                (if m = 0 then 0 else ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * r ^ m) * tPow u m (w.take i)) * u (w.drop i) :=
            Finset.sum_congr rfl fun i _ => by rw [htrunc (w.take i) (by simp)]
        _ = _ := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            simp only [tMul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    have hR1 : ∑ i ∈ Finset.range (w.length + 1), u (w.take i) * tLog (tOne + r • u) (w.drop i) =
        ∑ m ∈ Finset.range (w.length + 1),
          (if m = 0 then 0 else ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * r ^ m) * tMul u (tPow u m) w := by
      calc ∑ i ∈ Finset.range (w.length + 1), u (w.take i) * tLog (tOne + r • u) (w.drop i)
          = ∑ i ∈ Finset.range (w.length + 1),
              u (w.take i) * ∑ m ∈ Finset.range (w.length + 1),
                (if m = 0 then 0 else ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * r ^ m) * tPow u m (w.drop i) :=
            Finset.sum_congr rfl fun i _ => by rw [htrunc (w.drop i) (by simp)]
        _ = _ := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            simp only [tMul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hL1, hR1]
    refine Finset.sum_congr rfl fun m _ => by rw [hu_comm_pow m]
  have hcomm_F : tMul (tLog (tOne + r • u)) (tInv (tOne + r • u)) =
      tMul (tInv (tOne + r • u)) (tLog (tOne + r • u)) := by
    have hGcomm : tMul (tLog (tOne + r • u)) (tOne + r • u) = tMul (tOne + r • u) (tLog (tOne + r • u)) := by
      simp only [tMul_add, add_tMul, tMul_one, tOne_mul, tMul_tSmul, tSmul_tMul, hcomm_u]
    calc tMul (tLog (tOne + r • u)) (tInv (tOne + r • u))
        = tMul tOne (tMul (tLog (tOne + r • u)) (tInv (tOne + r • u))) := (tOne_mul _).symm
      _ = tMul (tMul (tInv (tOne + r • u)) (tOne + r • u)) (tMul (tLog (tOne + r • u)) (tInv (tOne + r • u))) := by
          rw [tInv_tMul hG0]
      _ = tMul (tInv (tOne + r • u)) (tMul (tMul (tOne + r • u) (tLog (tOne + r • u))) (tInv (tOne + r • u))) := by
          simp only [tMul_assoc]
      _ = tMul (tInv (tOne + r • u)) (tMul (tMul (tLog (tOne + r • u)) (tOne + r • u)) (tInv (tOne + r • u))) := by
          rw [hGcomm]
      _ = tMul (tInv (tOne + r • u)) (tMul (tLog (tOne + r • u)) (tMul (tOne + r • u) (tInv (tOne + r • u)))) := by
          simp only [tMul_assoc]
      _ = tMul (tInv (tOne + r • u)) (tLog (tOne + r • u)) := by rw [tMul_tInv hG0, tMul_one]
  calc tMul (tLog (tOne + r • u)) (tMul u (tInv (tOne + r • u)))
      = tMul (tMul (tLog (tOne + r • u)) u) (tInv (tOne + r • u)) := (tMul_assoc _ _ _).symm
    _ = tMul (tMul u (tLog (tOne + r • u))) (tInv (tOne + r • u)) := by rw [hcomm_u]
    _ = tMul u (tMul (tLog (tOne + r • u)) (tInv (tOne + r • u))) := tMul_assoc _ _ _
    _ = tMul u (tMul (tInv (tOne + r • u)) (tLog (tOne + r • u))) := by rw [hcomm_F]
    _ = tMul (tMul u (tInv (tOne + r • u))) (tLog (tOne + r • u)) := (tMul_assoc _ _ _).symm

lemma tExp_tLog_aux {u : TAlg n} (hu : u [] = 0) : tExp (tLog (tOne + u)) = tOne + u := by
  have hG0 : ∀ τ : ℝ, (tOne + τ • u : TAlg n) [] = 1 := fun τ => by
    change tOne [] + τ * u [] = 1; simp [tOne, hu]
  have hA0 : ∀ τ : ℝ, tLog (tOne + τ • u) [] = 0 := fun τ => by simp [tLog]
  have hu_comm_F : ∀ r : ℝ, tMul u (tInv (tOne + r • u)) = tMul (tInv (tOne + r • u)) u := by
    intro r
    have hGcomm : tMul u (tOne + r • u) = tMul (tOne + r • u) u := by
      simp only [tMul_add, add_tMul, tMul_one, tOne_mul, tMul_tSmul, tSmul_tMul]
    calc tMul u (tInv (tOne + r • u))
        = tMul tOne (tMul u (tInv (tOne + r • u))) := (tOne_mul _).symm
      _ = tMul (tMul (tInv (tOne + r • u)) (tOne + r • u)) (tMul u (tInv (tOne + r • u))) := by
          rw [tInv_tMul (hG0 r)]
      _ = tMul (tInv (tOne + r • u)) (tMul (tMul (tOne + r • u) u) (tInv (tOne + r • u))) := by
          simp only [tMul_assoc]
      _ = tMul (tInv (tOne + r • u)) (tMul (tMul u (tOne + r • u)) (tInv (tOne + r • u))) := by
          rw [hGcomm]
      _ = tMul (tInv (tOne + r • u)) (tMul u (tMul (tOne + r • u) (tInv (tOne + r • u)))) := by
          simp only [tMul_assoc]
      _ = tMul (tInv (tOne + r • u)) u := by rw [tMul_tInv (hG0 r), tMul_one]
  have hQ : ∀ w, tMul (tExp (tLog (tOne + (1 : ℝ) • u))) (tInv (tOne + (1 : ℝ) • u)) w =
      tMul (tExp (tLog (tOne + (0 : ℝ) • u))) (tInv (tOne + (0 : ℝ) • u)) w := by
    intro w
    have hQd : ∀ r : ℝ, HasDerivAt (fun τ : ℝ => tMul (tExp (tLog (tOne + τ • u))) (tInv (tOne + τ • u)) w) 0 r := by
      intro r
      have hEd : ∀ v, HasDerivAt (fun τ : ℝ => tExp (tLog (tOne + τ • u)) v)
          (tMul (tExp (tLog (tOne + r • u))) (tMul u (tInv (tOne + r • u))) v) r :=
        fun v => tExp_hasDerivAt_comm
          (f := fun τ : ℝ => tLog (tOne + τ • u))
          (f' := fun r : ℝ => tMul u (tInv (tOne + r • u)))
          hA0 (tLog_line_deriv hu r) (tLog_line_comm hu r) v
      have hFd : ∀ v, HasDerivAt (fun τ : ℝ => tInv (tOne + τ • u) v)
          ((-(tMul (tInv (tOne + r • u)) (tMul u (tInv (tOne + r • u)))) : TAlg n) v) r :=
        fun v => by simpa only [Pi.neg_apply] using tInv_line_deriv hu r v
      have hmul := tMul_hasDerivAt
        (f := fun τ : ℝ => tExp (tLog (tOne + τ • u)))
        (g := fun τ : ℝ => tInv (tOne + τ • u))
        (f' := fun r : ℝ => tMul (tExp (tLog (tOne + r • u))) (tMul u (tInv (tOne + r • u))))
        (g' := fun r : ℝ => -(tMul (tInv (tOne + r • u)) (tMul u (tInv (tOne + r • u)))))
        hEd hFd w
      have hzero := tMul_cancel_comm (tExp (tLog (tOne + r • u))) u (tInv (tOne + r • u)) (hu_comm_F r) w
      rw [hzero] at hmul
      exact hmul
    exact is_const_of_deriv_eq_zero (fun r => (hQd r).differentiableAt)
      (fun r => (hQd r).deriv) 1 0
  have hA0_zero : tLog (tOne (n := n)) = 0 := by
    funext w; simp only [tLog, sub_self]
    refine Finset.sum_eq_zero fun m _ => ?_
    split_ifs with hm
    · rfl
    · cases m with | zero => exact (hm rfl).elim | succ k => simp [tPow, tMul_zero]
  have hF0 : tInv (tOne (n := n)) = tOne := by
    funext w; simp only [tInv, sub_self]
    rw [Finset.sum_eq_single 0]
    · simp [tPow]
    · intro m _ hm; cases m with | zero => exact (hm rfl).elim | succ k => simp [tPow, tMul_zero]
    · simp
  have hQ1 : tMul (tExp (tLog (tOne + u))) (tInv (tOne + u)) = tOne := by
    funext w
    have := hQ w
    simp only [one_smul, zero_smul, add_zero, hA0_zero, tExp_zero, hF0, tMul_one] at this
    exact this
  have hG10 : (tOne + u : TAlg n) [] = 1 := by change tOne [] + u [] = 1; simp [tOne, hu]
  calc tExp (tLog (tOne + u)) = tMul (tExp (tLog (tOne + u))) tOne := (tMul_one _).symm
    _ = tMul (tExp (tLog (tOne + u))) (tMul (tInv (tOne + u)) (tOne + u)) := by rw [tInv_tMul hG10]
    _ = tMul (tMul (tExp (tLog (tOne + u))) (tInv (tOne + u))) (tOne + u) := (tMul_assoc _ _ _).symm
    _ = tMul tOne (tOne + u) := by rw [hQ1]
    _ = tOne + u := tOne_mul _

lemma tExp_tLog {g : TAlg n} (hg : g [] = 1) : tExp (tLog g) = g := by
  have hu : (g - tOne : TAlg n) [] = 0 := by change g [] - tOne [] = 0; simp [tOne, hg]
  have heq : tOne + (g - tOne) = g := by funext w; change tOne w + (g w - tOne w) = g w; ring
  rw [← heq]
  exact tExp_tLog_aux hu

lemma tExp_neg_mul {a : TAlg n} (ha : a [] = 0) : tMul (tExp (-a)) (tExp a) = tOne := by
  have hQ : ∀ w, tMul (tExp ((-(1 : ℝ)) • a)) (tExp ((1 : ℝ) • a)) w =
      tMul (tExp ((-(0 : ℝ)) • a)) (tExp ((0 : ℝ) • a)) w := by
    intro w
    have hQd : ∀ r : ℝ, HasDerivAt (fun τ => tMul (tExp ((-τ) • a)) (tExp (τ • a)) w) 0 r := by
      intro r
      have h1 : ∀ v, HasDerivAt (fun τ => tExp ((-τ) • a) v) (tMul (tExp ((-r) • a)) (-a) v) r :=
        fun v => tExp_neg_smul_deriv ha v r
      have h2 : ∀ v, HasDerivAt (fun τ => tExp (τ • a) v) (tMul (tExp (r • a)) a v) r :=
        fun v => tExp_smul_deriv ha v r
      have hm := tMul_hasDerivAt (f := fun τ => tExp ((-τ) • a)) (g := fun τ => tExp (τ • a))
        (f' := fun r => tMul (tExp ((-r) • a)) (-a)) (g' := fun r => tMul (tExp (r • a)) a) h1 h2 w
      have hz : tMul (tMul (tExp ((-r) • a)) (-a)) (tExp (r • a)) w +
          tMul (tExp ((-r) • a)) (tMul (tExp (r • a)) a) w = 0 := by
        have h0 : tMul (tMul (tExp ((-r) • a)) (-a)) (tExp (r • a)) +
            tMul (tExp ((-r) • a)) (tMul (tExp (r • a)) a) = 0 := by
          have hneg : (-a) = (-1 : ℝ) • a := by funext z; simp
          rw [hneg, tMul_tSmul, tSmul_tMul, tMul_assoc, tMul_comm_tExp ha rfl r]
          funext z; simp
        exact congr_fun h0 w
      rw [hz] at hm; exact hm
    exact is_const_of_deriv_eq_zero (fun r => (hQd r).differentiableAt) (fun r => (hQd r).deriv) 1 0
  funext w
  have := hQ w
  simp only [neg_smul, one_smul, zero_smul, neg_zero, tExp_zero, tMul_one] at this
  exact this

def adPow (a : TAlg n) : ℕ → TAlg n → TAlg n
  | 0, b => b
  | m + 1, b => tBracket a (adPow a m b)

lemma adPow_eq_zero_of_lt {a : TAlg n} (ha : a [] = 0) (b : TAlg n) :
    ∀ (m : ℕ) (w : List (Fin n)), w.length < m → adPow a m b w = 0
  | 0, w, hw => by omega
  | m + 1, w, hw => by
    simp only [adPow, tBracket, Pi.sub_apply, tMul]
    have h1 : ∑ i ∈ Finset.range (w.length + 1), a (w.take i) * adPow a m b (w.drop i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      cases i with
      | zero => simp [ha]
      | succ i' =>
        have hlen : (w.drop (i' + 1)).length < m := by simp; omega
        rw [adPow_eq_zero_of_lt ha b m _ hlen, mul_zero]
    have h2 : ∑ i ∈ Finset.range (w.length + 1), adPow a m b (w.take i) * a (w.drop i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hlt : i < m
      · rw [adPow_eq_zero_of_lt ha b m (w.take i) (by simp; omega), zero_mul]
      · have hd : w.drop i = [] := by rw [List.drop_eq_nil_iff]; omega
        rw [hd, ha, mul_zero]
    rw [h1, h2, sub_self]

lemma conj_tExp_eq_adPow {a b : TAlg n} (ha : a [] = 0) (u : ℝ) (v : List (Fin n)) :
    tMul (tMul (tExp ((-u) • a)) b) (tExp (u • a)) v =
      ∑ m ∈ Finset.range (v.length + 1), ((-u) ^ m / (m.factorial : ℝ)) * adPow a m b v := by
  let P : ℝ → TAlg n := fun r z =>
    ∑ m ∈ Finset.range (z.length + 1), ((-r) ^ m / (m.factorial : ℝ)) * adPow a m b z
  have hP_d : ∀ r z, HasDerivAt (fun τ => P τ z) (-(tBracket a (P r) z)) r := by
    intro r z
    have hd : HasDerivAt (fun τ => P τ z)
        (∑ m ∈ Finset.range (z.length + 1),
          ((-(m : ℝ) * (-r) ^ (m - 1)) / (m.factorial : ℝ)) * adPow a m b z) r := by
      refine HasDerivAt.fun_sum fun m _ => ?_
      have h1 : HasDerivAt (fun τ => (-τ) ^ m) ((m : ℝ) * (-r) ^ (m - 1) * (-1)) r :=
        (hasDerivAt_pow m (-r)).comp r (hasDerivAt_neg r)
      have h2 := (h1.div_const (m.factorial : ℝ)).mul_const (adPow a m b z)
      have hring : ((m : ℝ) * (-r) ^ (m - 1) * -1) / (m.factorial : ℝ) * adPow a m b z =
          (-(m : ℝ) * (-r) ^ (m - 1)) / (m.factorial : ℝ) * adPow a m b z := by ring
      rw [hring] at h2; exact h2
    have htr : ∀ q : List (Fin n), q.length ≤ z.length →
        P r q = ∑ m ∈ Finset.range (z.length + 1), ((-r) ^ m / (m.factorial : ℝ)) * adPow a m b q := by
      intro q hq; unfold P
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hq)) ?_
      intro m _ hm; have hlt : q.length < m := by simp only [Finset.mem_range] at hm; omega
      rw [adPow_eq_zero_of_lt ha b m q hlt, mul_zero]
    have hbr : tBracket a (P r) z =
        ∑ m ∈ Finset.range (z.length + 1), ((-r) ^ m / (m.factorial : ℝ)) * adPow a (m + 1) b z := by
      have hL1 : tMul a (P r) z =
          ∑ m ∈ Finset.range (z.length + 1), ((-r) ^ m / (m.factorial : ℝ)) * tMul a (adPow a m b) z := by
        simp only [tMul]
        calc ∑ i ∈ Finset.range (z.length + 1), a (z.take i) * P r (z.drop i)
            = ∑ i ∈ Finset.range (z.length + 1),
                a (z.take i) * ∑ m ∈ Finset.range (z.length + 1), ((-r) ^ m / (m.factorial : ℝ)) * adPow a m b (z.drop i) :=
              Finset.sum_congr rfl fun i _ => by rw [htr (z.drop i) (by simp)]
          _ = _ := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ => ?_
              refine Finset.sum_congr rfl fun i _ => by ring
      have hL2 : tMul (P r) a z =
          ∑ m ∈ Finset.range (z.length + 1), ((-r) ^ m / (m.factorial : ℝ)) * tMul (adPow a m b) a z := by
        simp only [tMul]
        calc ∑ i ∈ Finset.range (z.length + 1), P r (z.take i) * a (z.drop i)
            = ∑ i ∈ Finset.range (z.length + 1),
                (∑ m ∈ Finset.range (z.length + 1), ((-r) ^ m / (m.factorial : ℝ)) * adPow a m b (z.take i)) * a (z.drop i) :=
              Finset.sum_congr rfl fun i _ => by rw [htr (z.take i) (by simp)]
          _ = _ := by
              simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      simp only [tBracket, Pi.sub_apply, hL1, hL2, ← Finset.sum_sub_distrib, adPow]
      refine Finset.sum_congr rfl fun m _ => by ring
    have heq : ∑ m ∈ Finset.range (z.length + 1),
          ((-(m : ℝ) * (-r) ^ (m - 1)) / (m.factorial : ℝ)) * adPow a m b z =
        -(tBracket a (P r) z) := by
      rw [hbr, ← Finset.sum_neg_distrib]
      cases hk : z.length with
      | zero =>
        have hz : z = [] := List.eq_nil_of_length_eq_zero hk
        subst hz; simp [adPow, tBracket, tMul, ha]
      | succ k =>
        conv_lhs => rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, neg_zero, zero_mul, zero_div, add_zero, Nat.add_sub_cancel]
        conv_rhs => rw [Finset.sum_range_succ]
        have htop : -(((-r) ^ (k + 1) / ((k + 1).factorial : ℝ)) * adPow a (k + 1 + 1) b z) = 0 := by
          rw [adPow_eq_zero_of_lt ha b (k + 2) z (by omega), mul_zero, neg_zero]
        rw [htop, add_zero]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
        rw [hfac]; field_simp
    rw [heq] at hd; exact hd
  have hM_const : ∀ z, tMul (tExp (u • a)) (tMul (P u) (tExp ((-u) • a))) z = b z := by
    intro z
    have hMd : ∀ r, HasDerivAt (fun τ => tMul (tExp (τ • a)) (tMul (P τ) (tExp ((-τ) • a))) z) 0 r := by
      intro r
      have h1 : ∀ q, HasDerivAt (fun τ => tExp (τ • a) q) (tMul (tExp (r • a)) a q) r :=
        fun q => tExp_smul_deriv ha q r
      have h2 : ∀ q, HasDerivAt (fun τ => tExp ((-τ) • a) q) (tMul (-a) (tExp ((-r) • a)) q) r := by
        intro q
        have h := tExp_neg_smul_deriv ha q r
        have hc : tMul (tExp ((-r) • a)) (-a) = tMul (-a) (tExp ((-r) • a)) := by
          have hneg : (-a) = (-1 : ℝ) • a := by funext y; simp
          rw [hneg, tMul_tSmul, tSmul_tMul, tMul_comm_tExp ha rfl (-r)]
        rw [hc] at h; exact h
      have h23 : ∀ q, HasDerivAt (fun τ => tMul (P τ) (tExp ((-τ) • a)) q)
          (tMul (-(tBracket a (P r))) (tExp ((-r) • a)) q + tMul (P r) (tMul (-a) (tExp ((-r) • a))) q) r :=
        fun q => tMul_hasDerivAt (f := P) (g := fun τ => tExp ((-τ) • a))
          (f' := fun r => -(tBracket a (P r))) (g' := fun r => tMul (-a) (tExp ((-r) • a))) (hP_d r) h2 q
      have htot := tMul_hasDerivAt (f := fun τ => tExp (τ • a)) (g := fun τ => tMul (P τ) (tExp ((-τ) • a)))
        (f' := fun r => tMul (tExp (r • a)) a)
        (g' := fun r => tMul (-(tBracket a (P r))) (tExp ((-r) • a)) + tMul (P r) (tMul (-a) (tExp ((-r) • a))))
        h1 h23 z
      have hzero : tMul (tMul (tExp (r • a)) a) (tMul (P r) (tExp ((-r) • a))) z +
          tMul (tExp (r • a)) (tMul (-(tBracket a (P r))) (tExp ((-r) • a)) +
            tMul (P r) (tMul (-a) (tExp ((-r) • a)))) z = 0 := by
        have h0 : tMul (tMul (tExp (r • a)) a) (tMul (P r) (tExp ((-r) • a))) +
            tMul (tExp (r • a)) (tMul (-(tBracket a (P r))) (tExp ((-r) • a)) +
              tMul (P r) (tMul (-a) (tExp ((-r) • a)))) = 0 := by
          have hn1 : -(tBracket a (P r)) = tMul (P r) a - tMul a (P r) := by funext y; simp [tBracket]
          have hn2 : (-a) = (-1 : ℝ) • a := by funext y; simp
          rw [hn1, hn2, tSmul_tMul, tMul_tSmul, sub_tMul, tMul_add, tMul_sub, tMul_tSmul]
          simp only [tMul_assoc]
          funext y; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
        exact congr_fun h0 z
      rw [hzero] at htot; exact htot
    have h0 := is_const_of_deriv_eq_zero (fun r => (hMd r).differentiableAt) (fun r => (hMd r).deriv) u 0
    have hP0 : P 0 z = b z := by
      simp only [P, neg_zero]
      rw [Finset.sum_eq_single 0]
      · simp [adPow]
      · intro m _ hm; cases m with | zero => exact (hm rfl).elim | succ k => simp [zero_pow (Nat.succ_ne_zero k)]
      · simp
    rw [h0]; simp only [zero_smul, neg_zero, tExp_zero, tOne_mul, tMul_one, hP0]
  have hM : tMul (tExp (u • a)) (tMul (P u) (tExp ((-u) • a))) = b := funext hM_const
  have hinvL : tMul (tExp ((-u) • a)) (tExp (u • a)) = tOne := by
    have := tExp_neg_mul (a := u • a) (by simp [ha])
    simpa [neg_smul] using this
  have heq : P u = tMul (tMul (tExp ((-u) • a)) b) (tExp (u • a)) := by
    calc P u = tMul tOne (tMul (P u) tOne) := by rw [tMul_one, tOne_mul]
      _ = tMul (tMul (tExp ((-u) • a)) (tExp (u • a)))
            (tMul (P u) (tMul (tExp ((-u) • a)) (tExp (u • a)))) := by rw [hinvL]
      _ = tMul (tExp ((-u) • a))
            (tMul (tMul (tExp (u • a)) (tMul (P u) (tExp ((-u) • a)))) (tExp (u • a))) := by
          simp only [tMul_assoc]
      _ = tMul (tMul (tExp ((-u) • a)) b) (tExp (u • a)) := by rw [hM, ← tMul_assoc]
  exact (congr_fun heq v).symm

lemma tExp_logDeriv_formula {L L' : ℝ → TAlg n} {t : ℝ}
    (hL0 : ∀ τ, L τ [] = 0)
    (hLd : ∀ v, HasDerivAt (fun τ => L τ v) (L' t v) t)
    (w : List (Fin n)) :
    tMul (tExp (-(L t))) (fun v => deriv (fun τ => tExp (L τ) v) t) w =
      ∑ m ∈ Finset.range (w.length + 1),
        ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) * adPow (L t) m (L' t) w := by
  have hL_diff : ∀ v, DifferentiableAt ℝ (fun τ => L τ v) t := fun v => (hLd v).differentiableAt
  have hPow_diff : ∀ m v, DifferentiableAt ℝ (fun τ => tPow (L τ) m v) t := by
    intro m; induction m with
    | zero => intro v; exact differentiableAt_const _
    | succ m ih =>
      intro v; simp only [tPow, tMul]
      exact DifferentiableAt.fun_sum fun i _ => (ih _).mul (hL_diff _)
  let Ep : ℝ → TAlg n := fun u v =>
    ∑ m ∈ Finset.range (v.length + 1), ((m.factorial : ℝ)⁻¹ * u ^ m) * deriv (fun τ => tPow (L τ) m v) t
  have hEp_eq_deriv : ∀ u v, HasDerivAt (fun τ => tExp (u • L τ) v) (Ep u v) t := by
    intro u v
    have hEq : (fun τ => tExp (u • L τ) v) = fun τ =>
        ∑ m ∈ Finset.range (v.length + 1), ((m.factorial : ℝ)⁻¹ * u ^ m) * tPow (L τ) m v := by
      funext τ; simp only [tExp, tPow_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hEq]
    exact HasDerivAt.fun_sum fun m _ => (hPow_diff m v).hasDerivAt.const_mul _
  have hEp1 : ∀ v, Ep 1 v = deriv (fun τ => tExp (L τ) v) t := by
    intro v; have h := hEp_eq_deriv 1 v; simp only [one_smul] at h; exact h.deriv.symm
  have hEp0 : Ep 0 = 0 := by
    funext v; simp only [Ep, Pi.zero_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    cases m with
    | zero =>
      have : (fun τ => tPow (L τ) 0 v) = fun _ => tOne v := rfl
      rw [this, deriv_const, mul_zero]
    | succ k => simp [zero_pow (Nat.succ_ne_zero k)]
  have hEp_u_deriv : ∀ u v,
      HasDerivAt (fun r => Ep r v) (tMul (L' t) (tExp (u • L t)) v + tMul (L t) (Ep u) v) u := by
    intro u v
    have hd1 : HasDerivAt (fun r => Ep r v)
        (∑ m ∈ Finset.range (v.length + 1),
          ((m.factorial : ℝ)⁻¹ * ((m : ℝ) * u ^ (m - 1))) * deriv (fun τ => tPow (L τ) m v) t) u :=
      HasDerivAt.fun_sum fun m _ => ((hasDerivAt_pow m u).const_mul (m.factorial : ℝ)⁻¹).mul_const _
    have hmul_tau : HasDerivAt (fun τ => tMul (L τ) (tExp (u • L τ)) v)
        (tMul (L' t) (tExp (u • L t)) v + tMul (L t) (Ep u) v) t :=
      tMul_hasDerivAt (f := L) (g := fun τ => tExp (u • L τ)) (f' := L') (g' := fun _ => Ep u) hLd (hEp_eq_deriv u) v
    have hmul_eq : (fun τ => tMul (L τ) (tExp (u • L τ)) v) = fun τ =>
        ∑ m ∈ Finset.range (v.length + 1),
          ((m.factorial : ℝ)⁻¹ * ((m : ℝ) * u ^ (m - 1))) * tPow (L τ) m v := by
      funext τ
      have htr : ∀ z : List (Fin n), z.length ≤ v.length →
          tExp (u • L τ) z = ∑ m ∈ Finset.range (v.length + 1), ((m.factorial : ℝ)⁻¹ * u ^ m) * tPow (L τ) m z := by
        intro z hz
        have hb : tExp (u • L τ) z = ∑ m ∈ Finset.range (z.length + 1), ((m.factorial : ℝ)⁻¹ * u ^ m) * tPow (L τ) m z := by
          simp only [tExp, tPow_smul, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun m _ => by ring
        rw [hb]
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hz)) ?_
        intro m _ hm; have hlt : z.length < m := by simp only [Finset.mem_range] at hm; omega
        rw [tPow_eq_zero_of_lt (hL0 τ) m z hlt, mul_zero]
      have h1 : tMul (L τ) (tExp (u • L τ)) v =
          ∑ m ∈ Finset.range (v.length + 1), ((m.factorial : ℝ)⁻¹ * u ^ m) * tPow (L τ) (m + 1) v := by
        simp only [tMul]
        calc ∑ i ∈ Finset.range (v.length + 1), L τ (v.take i) * tExp (u • L τ) (v.drop i)
            = ∑ i ∈ Finset.range (v.length + 1),
                L τ (v.take i) * ∑ m ∈ Finset.range (v.length + 1), ((m.factorial : ℝ)⁻¹ * u ^ m) * tPow (L τ) m (v.drop i) :=
              Finset.sum_congr rfl fun i _ => by rw [htr (v.drop i) (by simp)]
          _ = ∑ m ∈ Finset.range (v.length + 1), ((m.factorial : ℝ)⁻¹ * u ^ m) *
                ∑ i ∈ Finset.range (v.length + 1), L τ (v.take i) * tPow (L τ) m (v.drop i) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ => ?_
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = _ := by
              refine Finset.sum_congr rfl fun m _ => ?_
              have : tPow (L τ) (m + 1) v = ∑ i ∈ Finset.range (v.length + 1), L τ (v.take i) * tPow (L τ) m (v.drop i) := by
                rw [tPow_succ_left]; rfl
              rw [this]
      rw [h1]
      cases hk : v.length with
      | zero =>
        have hv : v = [] := List.eq_nil_of_length_eq_zero hk
        subst hv; simp [Finset.sum_range_one, tPow, tMul, hL0 τ]
      | succ k =>
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
        conv_lhs => rw [Finset.sum_range_succ]
        have htop : ((k + 1).factorial : ℝ)⁻¹ * u ^ (k + 1) * tPow (L τ) (k + 1 + 1) v = 0 := by
          rw [tPow_eq_zero_of_lt (hL0 τ) (k + 2) v (by omega), mul_zero]
        rw [htop, add_zero]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
        rw [hfac]; field_simp
    rw [hmul_eq] at hmul_tau
    have hsum_d : HasDerivAt
        (fun τ => ∑ m ∈ Finset.range (v.length + 1),
          ((m.factorial : ℝ)⁻¹ * ((m : ℝ) * u ^ (m - 1))) * tPow (L τ) m v)
        (∑ m ∈ Finset.range (v.length + 1),
          ((m.factorial : ℝ)⁻¹ * ((m : ℝ) * u ^ (m - 1))) * deriv (fun τ => tPow (L τ) m v) t) t :=
      HasDerivAt.fun_sum fun m _ => (hPow_diff m v).hasDerivAt.const_mul _
    rw [hsum_d.unique hmul_tau] at hd1
    exact hd1
  let Φ : ℝ → ℝ := fun u => tMul (tExp ((-u) • L t)) (Ep u) w
  let Q : ℝ → ℝ := fun u =>
    ∑ m ∈ Finset.range (w.length + 1),
      ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) * adPow (L t) m (L' t) w * u ^ (m + 1)
  have hΦ0 : Φ 0 = 0 := by simp [Φ, hEp0, tMul_zero]
  have hQ0 : Q 0 = 0 := by
    simp only [Q]; refine Finset.sum_eq_zero fun m _ => by simp [zero_pow (Nat.succ_ne_zero m)]
  have hdiff : ∀ u, HasDerivAt (fun r => Φ r - Q r) 0 u := by
    intro u
    have hΦd : HasDerivAt Φ (tMul (tMul (tExp ((-u) • L t)) (L' t)) (tExp (u • L t)) w) u := by
      have hm := tMul_hasDerivAt (f := fun r => tExp ((-r) • L t)) (g := Ep)
        (f' := fun r => tMul (tExp ((-r) • L t)) (-(L t)))
        (g' := fun r => tMul (L' t) (tExp (r • L t)) + tMul (L t) (Ep r))
        (fun z => tExp_neg_smul_deriv (hL0 t) z u) (hEp_u_deriv u) w
      have heq : tMul (tMul (tExp ((-u) • L t)) (-(L t))) (Ep u) w +
          tMul (tExp ((-u) • L t)) (tMul (L' t) (tExp (u • L t)) + tMul (L t) (Ep u)) w =
          tMul (tMul (tExp ((-u) • L t)) (L' t)) (tExp (u • L t)) w := by
        have h0 : tMul (tMul (tExp ((-u) • L t)) (-(L t))) (Ep u) +
            tMul (tExp ((-u) • L t)) (tMul (L' t) (tExp (u • L t)) + tMul (L t) (Ep u)) =
            tMul (tMul (tExp ((-u) • L t)) (L' t)) (tExp (u • L t)) := by
          have hneg : -(L t) = (-1 : ℝ) • L t := by funext y; simp
          rw [hneg, tMul_tSmul, tSmul_tMul, tMul_add]; simp only [tMul_assoc]; funext y; simp
        exact congr_fun h0 w
      rw [heq] at hm; exact hm
    have hQd : HasDerivAt Q (∑ m ∈ Finset.range (w.length + 1), ((-u) ^ m / (m.factorial : ℝ)) * adPow (L t) m (L' t) w) u := by
      have hd : HasDerivAt Q
          (∑ m ∈ Finset.range (w.length + 1),
            ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) * adPow (L t) m (L' t) w *
              (((m + 1 : ℕ) : ℝ) * u ^ m)) u :=
        HasDerivAt.fun_sum fun m _ => by
          simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (m + 1) u).const_mul _
      have heq : ∑ m ∈ Finset.range (w.length + 1),
            ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) * adPow (L t) m (L' t) w *
              (((m + 1 : ℕ) : ℝ) * u ^ m) =
          ∑ m ∈ Finset.range (w.length + 1), ((-u) ^ m / (m.factorial : ℝ)) * adPow (L t) m (L' t) w := by
        refine Finset.sum_congr rfl fun m _ => ?_
        have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
        have hpow : (-u) ^ m = (-1 : ℝ) ^ m * u ^ m := by rw [← mul_pow]; simp
        rw [hfac, hpow]; field_simp
      rw [heq] at hd; exact hd
    have hsub := hΦd.fun_sub hQd
    rw [conj_tExp_eq_adPow (hL0 t) u w, sub_self] at hsub
    exact hsub
  have h1 := is_const_of_deriv_eq_zero (fun r => (hdiff r).differentiableAt) (fun r => (hdiff r).deriv) 1 0
  have hΦQ1 : Φ 1 = Q 1 := by linarith [h1, hΦ0, hQ0]
  have hΦ1_eq : Φ 1 = tMul (tExp (-(L t))) (fun v => deriv (fun τ => tExp (L τ) v) t) w := by
    simp only [Φ, neg_smul, one_smul, tMul]
    refine Finset.sum_congr rfl fun i _ => by rw [hEp1]
  have hQ1_eq : Q 1 = ∑ m ∈ Finset.range (w.length + 1),
      ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) * adPow (L t) m (L' t) w := by
    simp only [Q, one_pow, mul_one]
  rw [← hΦ1_eq, ← hQ1_eq, hΦQ1]

end MagnusAndPaths

-- Part 4: tLog_lcoord_mem_LieSpan + flat-endpoint smooth paths + gammaPath + buildPath.

section BuildPath

lemma degPart_tBracket {a b : TAlg n} (ha0 : a [] = 0) (hb0 : b [] = 0) (k : ℕ) :
    degPart k (tBracket a b) =
      ∑ j ∈ Finset.Ico 1 k, tBracket (degPart j a) (degPart (k - j) b) := by
  funext w
  simp only [degPart, tBracket, Pi.sub_apply, Finset.sum_apply]
  by_cases hwk : w.length = k
  · rw [if_pos hwk]
    simp only [tMul]
    have hL : ∑ i ∈ Finset.range (w.length + 1), a (w.take i) * b (w.drop i) =
        ∑ j ∈ Finset.Ico 1 k, ∑ i ∈ Finset.range (w.length + 1),
          degPart j a (w.take i) * degPart (k - j) b (w.drop i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ k := by have := Finset.mem_range.mp hi; omega
      by_cases hi0 : i = 0
      · subst hi0
        rw [List.take_zero, ha0, zero_mul]
        symm
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
        rw [degPart_apply_ne j a (by simp; omega), zero_mul]
      · by_cases hik : i = k
        · rw [hik]
          have hd : w.drop k = [] := by rw [List.drop_eq_nil_iff]; omega
          rw [hd, hb0, mul_zero]
          symm
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjk : j < k := (Finset.mem_Ico.mp hj).2
          rw [degPart_apply_ne (k - j) b (by simp; omega), mul_zero]
        · rw [Finset.sum_eq_single i]
          · have h1 : (w.take i).length = i := by simp; omega
            have h2 : (w.drop i).length = k - i := by simp; omega
            simp [degPart, h1, h2]
          · intro j _ hji
            have h1 : (w.take i).length = i := by simp; omega
            simp [degPart, h1, Ne.symm hji]
          · intro hni; exfalso; apply hni; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hR : ∑ i ∈ Finset.range (w.length + 1), b (w.take i) * a (w.drop i) =
        ∑ j ∈ Finset.Ico 1 k, ∑ i ∈ Finset.range (w.length + 1),
          degPart (k - j) b (w.take i) * degPart j a (w.drop i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ k := by have := Finset.mem_range.mp hi; omega
      by_cases hi0 : i = 0
      · subst hi0
        rw [List.take_zero, hb0, zero_mul]
        symm
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjk : j < k := (Finset.mem_Ico.mp hj).2
        rw [degPart_apply_ne (k - j) b (by simp; omega), zero_mul]
      · by_cases hik : i = k
        · rw [hik]
          have hd : w.drop k = [] := by rw [List.drop_eq_nil_iff]; omega
          rw [hd, ha0, mul_zero]
          symm
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
          rw [degPart_apply_ne j a (by simp; omega), mul_zero]
        · rw [Finset.sum_eq_single (k - i)]
          · have h1 : (w.take i).length = i := by simp; omega
            have h2 : (w.drop i).length = k - i := by simp; omega
            have hki : k - (k - i) = i := by omega
            simp [degPart, h1, h2, hki]
          · intro j hj hji
            have hjk : j < k := (Finset.mem_Ico.mp hj).2
            have h1 : (w.take i).length = i := by simp; omega
            have hne : i ≠ k - j := by omega
            simp [degPart, h1, hne]
          · intro hni; exfalso; apply hni; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    rw [hL, hR, ← Finset.sum_sub_distrib]
  · rw [if_neg hwk]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjk : j < k := (Finset.mem_Ico.mp hj).2
    have hsum : j + (k - j) = k := by omega
    exact tBracket_homog (fun z hz => degPart_apply_ne j a hz)
      (fun z hz => degPart_apply_ne (k - j) b hz) w (by omega)

lemma degPart_adPow_mem_LieSpan {a b : TAlg n} (ha0 : a [] = 0) (hb0 : b [] = 0)
    (k : ℕ) (ha : ∀ j, 1 ≤ j → j < k → degPart j a ∈ LieSpan n j)
    (hb : ∀ j, 1 ≤ j → j < k → degPart j b ∈ LieSpan n j) :
    ∀ m, 1 ≤ m → ∀ r, r ≤ k → degPart r (adPow a m b) ∈ LieSpan n r
  | 0, hm, _, _ => by omega
  | 1, _, r, hr => by
    simp only [adPow]
    rw [degPart_tBracket ha0 hb0 r]
    refine Submodule.sum_mem _ fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjr : j < r := (Finset.mem_Ico.mp hj).2
    have hmem := tBracket_mem_LieSpan hj1 (by omega) (ha j hj1 (by omega)) (hb (r - j) (by omega) (by omega))
    simpa [Nat.add_sub_of_le hjr.le] using hmem
  | m + 2, _, r, hr => by
    have had0 : adPow a (m + 1) b [] = 0 := adPow_eq_zero_of_lt ha0 b (m + 1) [] (by simp)
    change degPart r (tBracket a (adPow a (m + 1) b)) ∈ LieSpan n r
    rw [degPart_tBracket ha0 had0 r]
    refine Submodule.sum_mem _ fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjr : j < r := (Finset.mem_Ico.mp hj).2
    have hprev := degPart_adPow_mem_LieSpan ha0 hb0 k ha hb (m + 1) (by omega) (r - j) (by omega)
    have hmem := tBracket_mem_LieSpan hj1 (by omega) (ha j hj1 (by omega)) hprev
    simpa [Nat.add_sub_of_le hjr.le] using hmem

lemma integral_degPart_mem_LieSpan {k : ℕ} {f : ℝ → TAlg n} (s t : ℝ)
    (hcont : ∀ w : List (Fin n), Continuous (fun τ => f τ w))
    (hmem : ∀ τ, degPart k (f τ) ∈ LieSpan n k) :
    degPart k (fun w => ∫ τ in s..t, f τ w) ∈ LieSpan n k := by
  -- Identify degree-k homogeneous elements with V = (Fin k → Fin n) → ℝ
  let V := (Fin k → Fin n) → ℝ
  let toV : TAlg n →ₗ[ℝ] V :=
    { toFun := fun a w => a (List.ofFn w)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ofV : V →ₗ[ℝ] TAlg n :=
    { toFun := fun v w => if h : w.length = k then v (fun i => w.get (i.cast h.symm)) else 0
      map_add' := fun u v => by
        funext w
        change (if h : w.length = k then (u + v) (fun i => w.get (i.cast h.symm)) else 0) =
          (if h : w.length = k then u (fun i => w.get (i.cast h.symm)) else 0) +
          (if h : w.length = k then v (fun i => w.get (i.cast h.symm)) else 0)
        split_ifs
        · rfl
        · simp
      map_smul' := fun r v => by
        funext w
        change (if h : w.length = k then (r • v) (fun i => w.get (i.cast h.symm)) else 0) =
          r * (if h : w.length = k then v (fun i => w.get (i.cast h.symm)) else 0)
        split_ifs
        · rfl
        · simp }
  have hofV_toV : ∀ a : TAlg n, ofV (toV a) = degPart k a := by
    intro a; funext w; simp only [ofV, toV, degPart, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h
    · congr 1
      apply List.ext_getElem (by simp [h])
      intro i h₁ h₂
      simp [List.getElem_ofFn]
    · rfl
  have htoV_ofV : ∀ v : V, toV (ofV v) = v := by
    intro v; funext w; simp only [toV, ofV, LinearMap.coe_mk, AddHom.coe_mk, List.length_ofFn, dite_true]
    congr 1; ext i; simp
  let S : Submodule ℝ V := (LieSpan n k).map toV
  have hmem_iff : ∀ a : TAlg n, degPart k a ∈ LieSpan n k ↔ toV a ∈ S := by
    intro a; constructor
    · intro h
      refine ⟨degPart k a, h, ?_⟩
      funext w; simp [toV, degPart]
    · rintro ⟨b, hb, hba⟩
      have hdeg_b : degPart k b = b := by
        funext w; simp only [degPart]; split_ifs with h
        · rfl
        · exact (mem_LieSpan_homog hb w h).symm
      rw [← hofV_toV a, ← hba, hofV_toV b, hdeg_b]
      exact hb
  rw [hmem_iff]
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  let P : V →ₗ[ℝ] V := S.subtype.comp (S.linearProjOfIsCompl T hST)
  have hP_mem : ∀ v : V, P v ∈ S := fun v => (S.linearProjOfIsCompl T hST v).property
  have hP_id : ∀ v ∈ S, P v = v := fun v hv => by
    have h := Submodule.linearProjOfIsCompl_apply_left hST (⟨v, hv⟩ : S)
    exact congr_arg Subtype.val h
  -- Write P in coordinates: P v u = ∑ w : Fin k → Fin n, v w * P (Pi.single w 1) u
  classical
  have hP_coord : ∀ (v : V) (u : Fin k → Fin n),
      P v u = ∑ w : Fin k → Fin n, v w * P (Pi.single w 1) u := by
    intro v u
    have hv : v = ∑ w : Fin k → Fin n, v w • Pi.single w (1 : ℝ) := by
      funext z
      symm
      rw [Finset.sum_apply, Finset.sum_eq_single z]
      · simp
      · intro w _ hw
        rw [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (Ne.symm hw), mul_zero]
      · simp
    conv_lhs => rw [hv]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun w _ => by
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
  have h_eq : P (toV (fun w => ∫ τ in s..t, f τ w)) = toV (fun w => ∫ τ in s..t, f τ w) := by
    funext u
    rw [hP_coord]
    have hint : ∀ w : Fin k → Fin n, IntervalIntegrable (fun τ => f τ (List.ofFn w) * P (Pi.single w 1) u) MeasureTheory.volume s t :=
      fun w => ((hcont (List.ofFn w)).mul continuous_const).intervalIntegrable s t
    change ∑ w : Fin k → Fin n, (∫ τ in s..t, f τ (List.ofFn w)) * P (Pi.single w 1) u = ∫ τ in s..t, f τ (List.ofFn u)
    calc ∑ w : Fin k → Fin n, (∫ τ in s..t, f τ (List.ofFn w)) * P (Pi.single w 1) u
        = ∑ w : Fin k → Fin n, ∫ τ in s..t, f τ (List.ofFn w) * P (Pi.single w 1) u := by
          refine Finset.sum_congr rfl fun w _ => (intervalIntegral.integral_mul_const _ _).symm
      _ = ∫ τ in s..t, ∑ w : Fin k → Fin n, f τ (List.ofFn w) * P (Pi.single w 1) u :=
          (intervalIntegral.integral_finset_sum fun w _ => hint w).symm
      _ = ∫ τ in s..t, P (toV (f τ)) u := by
          refine intervalIntegral.integral_congr fun τ _ => ?_
          exact (hP_coord (toV (f τ)) u).symm
      _ = ∫ τ in s..t, f τ (List.ofFn u) := by
          refine intervalIntegral.integral_congr fun τ _ => ?_
          have hτ : toV (f τ) ∈ S := (hmem_iff (f τ)).mp (hmem τ)
          rw [hP_id _ hτ]
          rfl
  rw [← h_eq]
  exact hP_mem _

/-- Magnus Lie-ness: for every smooth path x, every homogeneous degree k ≥ 1 of
    tLog (lcoord x s · t) lies in LieSpan n k. -/
theorem tLog_lcoord_mem_LieSpan {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i)) (s : ℝ) :
    ∀ k, 1 ≤ k → ∀ t, degPart k (tLog (fun w => lcoord x s w t)) ∈ LieSpan n k := by
  let S : ℝ → TAlg n := fun t w => lcoord x s w t
  let L : ℝ → TAlg n := fun t => tLog (S t)
  have hS0 : ∀ t, S t [] = 1 := fun _ => rfl
  have hL0 : ∀ t, L t [] = 0 := fun t => by simp [L, tLog]
  have hS_deriv : ∀ t w, HasDerivAt (fun τ => S τ w) (tMul (S t) (tVec (fun i => deriv (x i) t)) w) t := by
    intro t w
    cases w using List.reverseRecOn with
    | nil =>
      have h0 : tMul (S t) (tVec (fun i => deriv (x i) t)) [] = 0 := by simp [tMul, tVec]
      rw [h0]
      exact hasDerivAt_const t 1
    | append_singleton w a =>
      have hmul : tMul (S t) (tVec (fun i => deriv (x i) t)) (w ++ [a]) = S t w * deriv (x a) t := by
        simp only [tMul]
        rw [Finset.sum_eq_single w.length]
        · simp [List.take_left, List.drop_left, tVec]
        · intro i hi hne
          have hi' : i ≤ w.length + 1 := by have := Finset.mem_range.mp hi; simp at this; omega
          have hlen : ((w ++ [a]).drop i).length ≠ 1 := by simp; omega
          cases h : (w ++ [a]).drop i with
          | nil => simp [tVec]
          | cons b l =>
            cases l with
            | nil => exfalso; apply hlen; simp [h]
            | cons c l' => simp [tVec]
        · simp
      rw [hmul]
      exact lcoord_hasDerivAt hx s w a t
  -- L τ w is differentiable with continuous derivative L' τ w
  have hPow_diff : ∀ (m : ℕ) (w : List (Fin n)),
      ∃ d : ℝ → ℝ, Continuous d ∧ ∀ t, HasDerivAt (fun τ => tPow (S τ - tOne) m w) (d t) t := by
    intro m
    induction m with
    | zero =>
      intro w; exact ⟨fun _ => 0, continuous_const, fun t => hasDerivAt_const t (tOne w)⟩
    | succ m ih =>
      intro w
      have hS_cont : ∀ v, Continuous (fun τ => S τ v - tOne v) := fun v =>
        (lcoord_continuous hx s v).sub continuous_const
      have hSd_cont : ∀ v, Continuous (fun τ => tMul (S τ) (tVec (fun i => deriv (x i) τ)) v) := by
        intro v; simp only [tMul]
        refine continuous_finset_sum _ fun i _ => (lcoord_continuous hx s _).mul ?_
        cases v.drop i with
        | nil => exact continuous_const
        | cons a l =>
          cases l with
          | nil => exact (hx a).continuous_deriv (by simp)
          | cons _ _ => exact continuous_const
      have hPow_cont : ∀ v, Continuous (fun τ => tPow (S τ - tOne) m v) := by
        intro v; obtain ⟨d, _, hd⟩ := ih v
        exact continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
      choose dm hdm_cont hdm_deriv using ih
      refine ⟨fun τ => ∑ i ∈ Finset.range (w.length + 1),
          (dm (w.take i) τ * (S τ (w.drop i) - tOne (w.drop i)) +
           tPow (S τ - tOne) m (w.take i) * tMul (S τ) (tVec (fun j => deriv (x j) τ)) (w.drop i)), ?_, ?_⟩
      · refine continuous_finset_sum _ fun i _ =>
          ((hdm_cont _).mul (hS_cont _)).add ((hPow_cont _).mul (hSd_cont _))
      · intro t
        simp only [tPow, tMul]
        refine HasDerivAt.fun_sum fun i _ => ?_
        have h1 := hdm_deriv (w.take i) t
        have h2 : HasDerivAt (fun τ => S τ (w.drop i) - tOne (w.drop i))
            (tMul (S t) (tVec (fun j => deriv (x j) t)) (w.drop i)) t :=
          (hS_deriv t (w.drop i)).sub_const _
        exact h1.mul h2
  choose dPow hdPow_cont hdPow_deriv using hPow_diff
  let L' : ℝ → TAlg n := fun t w =>
    ∑ m ∈ Finset.range (w.length + 1),
      if m = 0 then 0 else ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * dPow m w t
  have hL'_cont : ∀ w, Continuous (fun t => L' t w) := by
    intro w; refine continuous_finset_sum _ fun m _ => ?_
    split_ifs
    · exact continuous_const
    · exact continuous_const.mul (hdPow_cont m w)
  have hL_deriv : ∀ t w, HasDerivAt (fun τ => L τ w) (L' t w) t := by
    intro t w
    refine HasDerivAt.fun_sum fun m _ => ?_
    split_ifs
    · exact hasDerivAt_const t 0
    · exact (hdPow_deriv m w t).const_mul _
  have hL'0 : ∀ t, L' t [] = 0 := fun t => by simp [L']
  -- Magnus identity: tVec (x' t) w = ∑_{m=0}^{|w|} ((-1)^m / (m+1)!) * adPow (L t) m (L' t) w
  have hMagnus : ∀ t w, tVec (fun i => deriv (x i) t) w =
      ∑ m ∈ Finset.range (w.length + 1),
        ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) * adPow (L t) m (L' t) w := by
    intro t w
    have hform := tExp_logDeriv_formula hL0 (hL_deriv t) w
    have hExpL : ∀ τ, tExp (L τ) = S τ := fun τ => tExp_tLog (hS0 τ)
    have hExpNeg : tExp (-(L t)) = tInv (S t) := by
      have h1 := tExp_neg_mul (a := L t) (hL0 t)
      rw [hExpL t] at h1
      calc tExp (-(L t)) = tMul (tExp (-(L t))) tOne := (tMul_one _).symm
        _ = tMul (tExp (-(L t))) (tMul (S t) (tInv (S t))) := by rw [tMul_tInv (hS0 t)]
        _ = tMul (tMul (tExp (-(L t))) (S t)) (tInv (S t)) := (tMul_assoc _ _ _).symm
        _ = tInv (S t) := by rw [h1, tOne_mul]
    have hLHS : tMul (tExp (-(L t))) (fun v => deriv (fun τ => tExp (L τ) v) t) w =
        tVec (fun i => deriv (x i) t) w := by
      have hderiv_eq : (fun v => deriv (fun τ => tExp (L τ) v) t) =
          tMul (S t) (tVec (fun i => deriv (x i) t)) := by
        funext v
        have : (fun τ => tExp (L τ) v) = fun τ => S τ v := funext fun τ => congr_fun (hExpL τ) v
        rw [this]
        exact (hS_deriv t v).deriv
      rw [hExpNeg, hderiv_eq, ← tMul_assoc, tInv_tMul (hS0 t), tOne_mul]
    rw [← hLHS, hform]
  -- Strong induction on k proving both L t and L' t lie in LieSpan n k
  have hboth : ∀ k, 1 ≤ k → ∀ t, degPart k (L t) ∈ LieSpan n k ∧ degPart k (L' t) ∈ LieSpan n k := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      have hL'_mem : ∀ t, degPart k (L' t) ∈ LieSpan n k := by
        intro t
        have hsplit : degPart k (L' t) = degPart k (tVec (fun i => deriv (x i) t)) -
            ∑ m ∈ Finset.Ico 1 (k + 1),
              ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) • degPart k (adPow (L t) m (L' t)) := by
          funext w
          simp only [degPart, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hwk : w.length = k
          · rw [if_pos hwk, if_pos hwk]
            have hM := hMagnus t w
            rw [hwk, Finset.sum_range_succ'] at hM
            simp only [pow_zero, Nat.zero_add, Nat.factorial_one, Nat.cast_one, div_one, one_mul, adPow] at hM
            have hsum_eq : ∑ m ∈ Finset.Ico 1 (k + 1),
                ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) * (if w.length = k then adPow (L t) m (L' t) w else 0) =
                ∑ m ∈ Finset.range k,
                  ((-1 : ℝ) ^ (m + 1) / ((m + 1 + 1).factorial : ℝ)) * adPow (L t) (m + 1) (L' t) w := by
              refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
              · intro m hm; simp only [Finset.mem_Ico, Finset.mem_range] at hm ⊢; omega
              · intro m₁ hm₁ m₂ hm₂ h; simp only [Finset.mem_Ico] at hm₁ hm₂; omega
              · intro j hj; refine ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩
              · intro m hm
                have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
                have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hm1
                rw [if_pos hwk, hsub]
            rw [hsum_eq]
            simp only [adPow] at hM ⊢
            linarith
          · rw [if_neg hwk, if_neg hwk]
            simp [hwk]
        rw [hsplit]
        have hvec_mem : degPart k (tVec (fun i => deriv (x i) t)) ∈ LieSpan n k := by
          by_cases hk1 : k = 1
          · subst hk1
            have heq : degPart 1 (tVec (fun i => deriv (x i) t)) =
                ∑ i : Fin n, deriv (x i) t • tSingle i := by
              funext w
              simp only [degPart, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tSingle]
              cases w with
              | nil => simp
              | cons a l =>
                cases l with
                | nil =>
                  simp only [List.length_singleton, ite_true, tVec]
                  rw [Finset.sum_eq_single a]
                  · simp
                  · intro b _ hba; simp [hba.symm]
                  · simp
                | cons _ _ => simp
            rw [heq]
            refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
            simpa [bracketWord] using bracketWord_mem_LieSpan [i]
          · have hz : degPart k (tVec (fun i => deriv (x i) t)) = 0 := by
              funext w; simp only [degPart, Pi.zero_apply]
              split_ifs with h
              · cases w with
                | nil => simp at h; omega
                | cons a l =>
                  cases l with
                  | nil => simp at h; omega
                  | cons _ _ => rfl
              · rfl
            rw [hz]; exact Submodule.zero_mem _
        exact Submodule.sub_mem _ hvec_mem (Submodule.sum_mem _ fun m hm =>
          Submodule.smul_mem _ _ (degPart_adPow_mem_LieSpan (hL0 t) (hL'0 t) k
            (fun j hj1 hjk => (ih j hjk hj1 t).1)
            (fun j hj1 hjk => (ih j hjk hj1 t).2) m (Finset.mem_Ico.mp hm).1 k le_rfl))
      intro t
      refine ⟨?_, hL'_mem t⟩
      have hint : ∀ w, L t w = ∫ τ in s..t, L' τ w := by
        intro w
        have h0 : L s w = 0 := by
          simp only [L, tLog]
          refine Finset.sum_eq_zero fun m _ => ?_
          split_ifs with hm
          · rfl
          · have hSs : S s - tOne = 0 := by funext v; simp [S, lcoord_self]
            rw [hSs]
            cases m with
            | zero => exact (hm rfl).elim
            | succ m' => simp [tPow, tMul_zero]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun τ _ => hL_deriv τ w) ((hL'_cont w).intervalIntegrable s t)
        linarith
      have heq : degPart k (L t) = degPart k (fun w => ∫ τ in s..t, L' τ w) := by
        funext w; simp [degPart, hint w]
      rw [heq]
      exact integral_degPart_mem_LieSpan s t hL'_cont hL'_mem
  intro k hk t
  exact (hboth k hk t).1

end BuildPath

-- Part 5: Flat-endpoint smooth paths, group commutator gammaPath, and degree-by-degree buildPath.

section SmoothBuild

structure IsFlatPath (x : Fin n → ℝ → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (x i)
  zero_left : ∀ i t, t ≤ 0 → x i t = 0
  const_right : ∀ i t, 1 ≤ t → x i t = x i 1

lemma lcoord_deriv_congr {x y : Fin n → ℝ → ℝ}
    (hx : ∀ i, ContDiff ℝ ∞ (x i)) (hy : ∀ i, ContDiff ℝ ∞ (y i))
    {a b : ℝ} (hab : a ≤ b)
    (heq : ∀ i t, t ∈ Set.Icc a b → deriv (x i) t = deriv (y i) t) :
    ∀ (w : List (Fin n)) (s t : ℝ), s ∈ Set.Icc a b → t ∈ Set.Icc a b →
      lcoord x s w t = lcoord y s w t := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro s t _ _; rfl
  | append_singleton w c ih =>
    intro s t hs ht
    rw [lcoord_append_singleton, lcoord_append_singleton]
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hu' : u ∈ Set.Icc a b := Set.uIcc_subset_Icc hs ht hu
    rw [ih s u hs hu', heq c u hu']

lemma lcoord_add_const {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i)) (c : Fin n → ℝ)
    (s : ℝ) (w : List (Fin n)) (t : ℝ) :
    lcoord (fun i τ => x i τ + c i) s w t = lcoord x s w t := by
  induction w using List.reverseRecOn generalizing t with
  | nil => rfl
  | append_singleton w a ih =>
    rw [lcoord_append_singleton, lcoord_append_singleton]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [ih u]
    have hd : deriv (fun τ => x a τ + c a) u = deriv (x a) u := by
      simpa using (((hx a).differentiable (by simp) u).hasDerivAt.add_const (c a)).deriv
    rw [hd]

lemma lcoord_zero (s : ℝ) (w : List (Fin n)) (t : ℝ) :
    lcoord (fun (_ : Fin n) (_ : ℝ) => (0 : ℝ)) s w t = tOne w := by
  cases w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a =>
    rw [lcoord_append_singleton]
    simp [deriv_const, tOne]

def zeroPath : Fin n → ℝ → ℝ := fun _ _ => 0

lemma isFlatPath_zero : IsFlatPath (zeroPath (n := n)) where
  smooth _ := contDiff_const
  zero_left _ _ _ := rfl
  const_right _ _ _ := rfl

def segPath (c : Fin n) (s : ℝ) : Fin n → ℝ → ℝ :=
  fun i t => if i = c then s * Real.smoothTransition t else 0

lemma isFlatPath_seg (c : Fin n) (s : ℝ) : IsFlatPath (segPath c s) where
  smooth i := by
    unfold segPath
    split_ifs
    · exact contDiff_const.mul Real.smoothTransition.contDiff
    · exact contDiff_const
  zero_left i t ht := by
    unfold segPath; split_ifs
    · rw [Real.smoothTransition.zero_of_nonpos ht, mul_zero]
    · rfl
  const_right i t ht := by
    unfold segPath; split_ifs
    · rw [Real.smoothTransition.one_of_one_le ht, Real.smoothTransition.one]
    · rfl

lemma lcoord_segPath (c : Fin n) (s : ℝ) (w : List (Fin n)) :
    lcoord (segPath c s) 0 w 1 = tExp (s • tSingle c) w := by
  have heq : segPath c s = fun i τ => (if i = c then s else 0) * Real.smoothTransition τ := by
    funext i τ; unfold segPath; split_ifs <;> simp
  rw [heq, lcoord_straight _ Real.smoothTransition.contDiff]
  simp only [Real.smoothTransition.one, Real.smoothTransition.zero, sub_zero, one_smul]
  congr 1
  funext z
  cases z with
  | nil => simp [tVec, tSingle]
  | cons a l =>
    cases l with
    | nil =>
      simp only [tVec, Pi.smul_apply, smul_eq_mul, tSingle, List.cons.injEq, and_true]
      split_ifs <;> simp
    | cons _ _ => simp [tVec, tSingle]

def revPath (x : Fin n → ℝ → ℝ) : Fin n → ℝ → ℝ :=
  fun i t => x i (1 - t) - x i 1

lemma isFlatPath_rev {x : Fin n → ℝ → ℝ} (hx : IsFlatPath x) : IsFlatPath (revPath x) where
  smooth i := ((hx.smooth i).comp (contDiff_const.sub contDiff_id)).sub contDiff_const
  zero_left i t ht := by
    simp [revPath, hx.const_right i (1 - t) (by linarith)]
  const_right i t ht := by
    simp [revPath, hx.zero_left i (1 - t) (by linarith), hx.zero_left i 0 le_rfl]

lemma lcoord_revPath {x : Fin n → ℝ → ℝ} (hx : IsFlatPath x) (w : List (Fin n)) :
    lcoord (revPath x) 0 w 1 = tInv (fun z => lcoord x 0 z 1) w := by
  have h1 : lcoord (revPath x) 0 w 1 = lcoord x 1 w 0 := by
    have hshift : revPath x = fun i τ => (fun j r => x j (1 - r)) i τ + (- x i 1) := by
      funext i τ; simp [revPath, sub_eq_add_neg]
    have hsm : ∀ j, ContDiff ℝ ∞ (fun r : ℝ => x j (1 - r)) :=
      fun j => (hx.smooth j).comp (contDiff_const.sub contDiff_id)
    rw [hshift, lcoord_add_const hsm]
    have hcomp := lcoord_comp hx.smooth (φ := fun r : ℝ => 1 - r) (contDiff_const.sub contDiff_id) 0 w 1
    simpa using hcomp
  have hmul : tMul (fun z => lcoord x 0 z 1) (fun z => lcoord x 1 z 0) = tOne := by
    funext z
    rw [← lcoord_chen hx.smooth 0 1 z 0, lcoord_self]
  have hinv : (fun z => lcoord x 1 z 0) = tInv (fun z => lcoord x 0 z 1) := by
    calc (fun z => lcoord x 1 z 0)
        = tMul tOne (fun z => lcoord x 1 z 0) := (tOne_mul _).symm
      _ = tMul (tMul (tInv (fun z => lcoord x 0 z 1)) (fun z => lcoord x 0 z 1)) (fun z => lcoord x 1 z 0) := by
          rw [tInv_tMul (lcoord_nil x 0 1)]
      _ = tMul (tInv (fun z => lcoord x 0 z 1)) (tMul (fun z => lcoord x 0 z 1) (fun z => lcoord x 1 z 0)) :=
          tMul_assoc _ _ _
      _ = tInv (fun z => lcoord x 0 z 1) := by rw [hmul, tMul_one]
  rw [h1, congr_fun hinv w]

def concatPath (x y : Fin n → ℝ → ℝ) : Fin n → ℝ → ℝ :=
  fun i t => x i (2 * t) + y i (2 * t - 1)

lemma isFlatPath_concat {x y : Fin n → ℝ → ℝ} (hx : IsFlatPath x) (hy : IsFlatPath y) :
    IsFlatPath (concatPath x y) where
  smooth i :=
    ((hx.smooth i).comp (contDiff_const.mul contDiff_id)).add
      ((hy.smooth i).comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  zero_left i t ht := by
    simp [concatPath, hx.zero_left i (2 * t) (by linarith), hy.zero_left i (2 * t - 1) (by linarith)]
  const_right i t ht := by
    simp only [concatPath]
    rw [hx.const_right i (2 * t) (by linarith), hx.const_right i (2 * 1) (by norm_num),
      hy.const_right i (2 * t - 1) (by linarith), show (2 : ℝ) * 1 - 1 = 1 by norm_num]

lemma deriv_eq_zero_of_const_on {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a b : ℝ} (hab : a < b)
    (hc : ∀ t ∈ Set.Icc a b, f t = f a) (t : ℝ) (ht : t ∈ Set.Icc a b) :
    deriv f t = 0 := by
  have hcont : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hopen : ∀ u ∈ Set.Ioo a b, deriv f u = 0 := by
    intro u hu
    have hev : f =ᶠ[nhds u] fun _ => f a := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with r hr
      exact hc r ⟨hr.1.le, hr.2.le⟩
    rw [hev.deriv_eq, deriv_const]
  have hmem : t ∈ closure (Set.Ioo a b) := by
    rw [closure_Ioo hab.ne]; exact ht
  have heq : Set.EqOn (deriv f) (fun _ => 0) (Set.Ioo a b) := hopen
  exact heq.closure hcont continuous_const hmem

lemma lcoord_concatPath {x y : Fin n → ℝ → ℝ} (hx : IsFlatPath x) (hy : IsFlatPath y) (w : List (Fin n)) :
    lcoord (concatPath x y) 0 w 1 = tMul (fun z => lcoord x 0 z 1) (fun z => lcoord y 0 z 1) w := by
  have hflat := isFlatPath_concat hx hy
  rw [lcoord_chen hflat.smooth 0 (1/2) w 1]
  simp only [tMul]
  have hxs : ∀ j, ContDiff ℝ ∞ (fun τ : ℝ => x j (2 * τ)) :=
    fun j => (hx.smooth j).comp (contDiff_const.mul contDiff_id)
  have hys : ∀ j, ContDiff ℝ ∞ (fun τ : ℝ => y j (2 * τ - 1)) :=
    fun j => (hy.smooth j).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  · have h1 := lcoord_deriv_congr (y := fun j τ => x j (2 * τ)) hflat.smooth hxs
      (a := 0) (b := 1/2) (by norm_num) ?_ (w.take i) 0 (1/2) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
    · rw [h1, lcoord_comp hx.smooth (φ := fun τ : ℝ => 2 * τ) (contDiff_const.mul contDiff_id)]
      norm_num
    · intro j t ht
      have hy0 : deriv (fun τ => y j (2 * τ - 1)) t = 0 := by
        apply deriv_eq_zero_of_const_on (hys j) (a := 0) (b := 1/2) (by norm_num) _ t ht
        intro r hr
        rw [hy.zero_left j (2 * r - 1) (by linarith [hr.2]), hy.zero_left j (2 * 0 - 1) (by norm_num)]
      have hadd := ((hxs j).differentiable (by simp) t).hasDerivAt.fun_add ((hys j).differentiable (by simp) t).hasDerivAt
      change deriv (fun τ => x j (2 * τ) + y j (2 * τ - 1)) t = deriv (fun τ => x j (2 * τ)) t
      rw [hadd.deriv, hy0, add_zero]
  · have h2 := lcoord_deriv_congr (y := fun j τ => y j (2 * τ - 1)) hflat.smooth hys
      (a := 1/2) (b := 1) (by norm_num) ?_ (w.drop i) (1/2) 1 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
    · rw [h2, lcoord_comp hy.smooth (φ := fun τ : ℝ => 2 * τ - 1) ((contDiff_const.mul contDiff_id).sub contDiff_const)]
      norm_num
    · intro j t ht
      have hx0 : deriv (fun τ => x j (2 * τ)) t = 0 := by
        apply deriv_eq_zero_of_const_on (hxs j) (a := 1/2) (b := 1) (by norm_num) _ t ht
        intro r hr
        rw [hx.const_right j (2 * r) (by linarith [hr.1]), hx.const_right j (2 * (1/2)) (by norm_num)]
      have hadd := ((hxs j).differentiable (by simp) t).hasDerivAt.fun_add ((hys j).differentiable (by simp) t).hasDerivAt
      change deriv (fun τ => x j (2 * τ) + y j (2 * τ - 1)) t = deriv (fun τ => y j (2 * τ - 1)) t
      rw [hadd.deriv, hx0, zero_add]



lemma group_commutator_leading {g h A B : TAlg n} {k : ℕ} (hk : 1 ≤ k)
    (hg0 : ∀ z, z.length < k → g z = tOne z)
    (hgA : ∀ z, z.length = k → g z = A z)
    (hA0 : ∀ z, z.length ≠ k → A z = 0)
    (hh0 : h [] = 1)
    (hhB : ∀ z, z.length = 1 → h z = B z)
    (hB0 : ∀ z, z.length ≠ 1 → B z = 0) :
    let C := tMul (tMul g h) (tMul (tInv g) (tInv h))
    (∀ z, z.length < k + 1 → C z = tOne z) ∧
    (∀ z, z.length = k + 1 → C z = tBracket A B z) := by
  intro C
  have hg_nil : g [] = 1 := by simpa [tOne] using hg0 [] (by simp; omega)
  have hC_sub : C - tOne = tMul (tMul g h - tMul h g) (tMul (tInv g) (tInv h)) := by
    rw [sub_tMul]
    have h1 : tMul (tMul h g) (tMul (tInv g) (tInv h)) = tOne := by
      calc tMul (tMul h g) (tMul (tInv g) (tInv h))
          = tMul h (tMul (tMul g (tInv g)) (tInv h)) := by simp only [tMul_assoc]
        _ = tMul h (tInv h) := by rw [tMul_tInv hg_nil, tOne_mul]
        _ = tOne := tMul_tInv hh0
    rw [h1]
  have hD_lt : ∀ z, z.length ≤ k → (tMul g h - tMul h g) z = 0 := by
    intro z hz
    simp only [Pi.sub_apply, tMul]
    have h1 : ∑ i ∈ Finset.range (z.length + 1), g (z.take i) * h (z.drop i) =
        h z + if z.length = k then g z else 0 := by
      by_cases hzk : z.length = k
      · rw [if_pos hzk]
        cases hm : k with
        | zero => omega
        | succ m =>
          have hzm : z.length = m + 1 := by omega
          rw [hzm, Finset.sum_range_succ, Finset.sum_range_succ']
          simp only [List.take_zero, List.drop_zero, hg_nil, one_mul,
            List.take_of_length_le hzm.le, List.drop_eq_nil_iff.mpr hzm.le, hh0, mul_one]
          have hmid : ∑ i ∈ Finset.range m, g (z.take (i + 1)) * h (z.drop (i + 1)) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hi' : i < m := Finset.mem_range.mp hi
            have hlt : (z.take (i + 1)).length < k := by simp; omega
            have hne : z.take (i + 1) ≠ [] := by
              intro he; have := congr_arg List.length he; simp only [List.length_take, List.length_nil] at this; omega
            rw [hg0 _ hlt, tOne, if_neg hne, zero_mul]
          rw [hmid, zero_add, add_comm]
      · rw [if_neg hzk, add_zero]
        rw [Finset.sum_eq_single 0]
        · simp [hg_nil]
        · intro i hi hi0
          have hi' : i ≤ z.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hlt : (z.take i).length < k := by simp; omega
          have hne : z.take i ≠ [] := by
            intro he; have := congr_arg List.length he; simp only [List.length_take, List.length_nil] at this; omega
          rw [hg0 _ hlt, tOne, if_neg hne, zero_mul]
        · simp
    have h2 : ∑ i ∈ Finset.range (z.length + 1), h (z.take i) * g (z.drop i) =
        h z + if z.length = k then g z else 0 := by
      by_cases hzk : z.length = k
      · rw [if_pos hzk]
        cases hm : k with
        | zero => omega
        | succ m =>
          have hzm : z.length = m + 1 := by omega
          rw [hzm, Finset.sum_range_succ, Finset.sum_range_succ']
          simp only [List.take_zero, List.drop_zero, hh0, one_mul,
            List.take_of_length_le hzm.le, List.drop_eq_nil_iff.mpr hzm.le, hg_nil, mul_one]
          have hmid : ∑ i ∈ Finset.range m, h (z.take (i + 1)) * g (z.drop (i + 1)) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hi' : i < m := Finset.mem_range.mp hi
            have hlt : (z.drop (i + 1)).length < k := by simp; omega
            have hne : z.drop (i + 1) ≠ [] := by
              intro he; have := congr_arg List.length he; simp only [List.length_drop, List.length_nil] at this; omega
            rw [hg0 _ hlt, tOne, if_neg hne, mul_zero]
          rw [hmid, zero_add]; ring
      · rw [if_neg hzk, add_zero]
        rw [Finset.sum_eq_single z.length]
        · simp [hg_nil]
        · intro i hi hik
          have hi' : i < z.length := by have := Finset.mem_range.mp hi; omega
          have hlt : (z.drop i).length < k := by simp; omega
          have hne : z.drop i ≠ [] := by intro he; have := congr_arg List.length he; simp at this; omega
          rw [hg0 _ hlt, tOne, if_neg hne, mul_zero]
        · simp
    linarith
  have hD_eq : ∀ z, z.length = k + 1 → (tMul g h - tMul h g) z = tBracket A B z := by
    intro z hz
    simp only [Pi.sub_apply, tBracket, tMul]
    have h1 : ∑ i ∈ Finset.range (z.length + 1), g (z.take i) * h (z.drop i) =
        h z + A (z.take k) * B (z.drop k) + g z := by
      cases hm : k with
      | zero => omega
      | succ m =>
        have hzm : z.length = m + 1 + 1 := by omega
        rw [hzm, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [List.take_zero, List.drop_zero, hg_nil, one_mul]
        have htk : (z.take (m + 1)).length = m + 1 := by simp; omega
        have hdk : (z.drop (m + 1)).length = 1 := by simp; omega
        have hzl1 : z.take (m + 1 + 1) = z := List.take_of_length_le (by omega)
        have hzl2 : z.drop (m + 1 + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
        rw [hzl1, hzl2, hh0, mul_one, hgA _ (by omega), hhB _ hdk]
        have hmid : ∑ i ∈ Finset.range m, g (z.take (i + 1)) * h (z.drop (i + 1)) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi' : i < m := Finset.mem_range.mp hi
          have hlt : (z.take (i + 1)).length < k := by simp; omega
          have hne : z.take (i + 1) ≠ [] := by
            intro he; have := congr_arg List.length he; simp only [List.length_take, List.length_nil] at this; omega
          rw [hg0 _ hlt, tOne, if_neg hne, zero_mul]
        rw [hmid, zero_add]
    have h2 : ∑ i ∈ Finset.range (z.length + 1), h (z.take i) * g (z.drop i) =
        h z + B (z.take 1) * A (z.drop 1) + g z := by
      cases hm : k with
      | zero => omega
      | succ m =>
        have hzm : z.length = m + 1 + 1 := by omega
        rw [hzm, Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [List.take_zero, List.drop_zero, hh0, one_mul]
        have ht1 : (z.take 1).length = 1 := by simp; omega
        have hd1 : (z.drop 1).length = m + 1 := by simp; omega
        have hzl1 : z.take (m + 1 + 1) = z := List.take_of_length_le (by omega)
        have hzl2 : z.drop (m + 1 + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
        rw [hzl1, hzl2, hg_nil, mul_one, hhB _ ht1, hgA _ (hd1.trans hm.symm)]
        have hmid : ∑ i ∈ Finset.range m, h (z.take (i + 1 + 1)) * g (z.drop (i + 1 + 1)) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi' : i < m := Finset.mem_range.mp hi
          have hlt : (z.drop (i + 2)).length < k := by simp; omega
          have hne : z.drop (i + 2) ≠ [] := by
            intro he; have := congr_arg List.length he; simp only [List.length_drop, List.length_nil] at this; omega
          rw [hg0 _ hlt, tOne, if_neg hne, mul_zero]
        rw [hmid, zero_add]
        ring
    have hAB : ∑ i ∈ Finset.range (z.length + 1), A (z.take i) * B (z.drop i) = A (z.take k) * B (z.drop k) := by
      rw [Finset.sum_eq_single k]
      · intro i hi hik
        have hi' : i ≤ k + 1 := by have := Finset.mem_range.mp hi; omega
        have hlen : (z.take i).length ≠ k := by simp; omega
        rw [hA0 _ hlen, zero_mul]
      · intro hk'; exfalso; apply hk'; exact Finset.mem_range.mpr (by omega)
    have hBA : ∑ i ∈ Finset.range (z.length + 1), B (z.take i) * A (z.drop i) = B (z.take 1) * A (z.drop 1) := by
      rw [Finset.sum_eq_single 1]
      · intro i hi hi1
        have hi' : i ≤ k + 1 := by have := Finset.mem_range.mp hi; omega
        have hlen : (z.take i).length ≠ 1 := by simp; omega
        rw [hB0 _ hlen, zero_mul]
      · intro h1'; exfalso; apply h1'; exact Finset.mem_range.mpr (by omega)
    rw [h1, h2, hAB, hBA]; ring
  have hinv_nil : tMul (tInv g) (tInv h) [] = 1 := by simp [tMul, tInv, tPow, tOne]
  constructor
  · intro z hz
    have hsub : ((C - tOne : TAlg n) z) = 0 := by
      rw [hC_sub]; simp only [tMul]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hlen : (z.take i).length ≤ k := by simp; omega
      rw [hD_lt _ hlen, zero_mul]
    have : C z - tOne z = 0 := hsub
    linarith
  · intro z hz
    have hsub : ((C - tOne : TAlg n) z) = tBracket A B z := by
      rw [hC_sub]
      change ∑ i ∈ Finset.range (z.length + 1),
        (tMul g h - tMul h g) (z.take i) * tMul (tInv g) (tInv h) (z.drop i) = tBracket A B z
      rw [Finset.sum_eq_single z.length]
      · simp only [List.take_length, List.drop_length]
        rw [hD_eq z hz, hinv_nil, mul_one]
      · intro i hi hne
        have hi' : i < z.length := by have := Finset.mem_range.mp hi; omega
        have hlen : (z.take i).length ≤ k := by simp; omega
        rw [hD_lt _ hlen, zero_mul]
      · simp
    have h10 : tOne z = 0 := by
      simp only [tOne, if_neg (show z ≠ [] by intro h; subst h; simp at hz)]
    have : C z - tOne z = tBracket A B z := hsub
    linarith

def gammaWordRev : List (Fin n) → ℝ → (Fin n → ℝ → ℝ)
  | [], _ => zeroPath
  | [a], s => segPath a s
  | c :: a :: rest, s =>
    concatPath
      (concatPath (gammaWordRev (a :: rest) s) (segPath c s))
      (concatPath (revPath (gammaWordRev (a :: rest) s)) (segPath c (-s)))

def gammaPath (w : List (Fin n)) (s : ℝ) : Fin n → ℝ → ℝ :=
  gammaWordRev w.reverse s

lemma isFlatPath_gammaWordRev : ∀ (l : List (Fin n)) (s : ℝ), IsFlatPath (gammaWordRev l s)
  | [], _ => isFlatPath_zero
  | [a], s => isFlatPath_seg a s
  | c :: a :: rest, s =>
    isFlatPath_concat
      (isFlatPath_concat (isFlatPath_gammaWordRev (a :: rest) s) (isFlatPath_seg c s))
      (isFlatPath_concat (isFlatPath_rev (isFlatPath_gammaWordRev (a :: rest) s)) (isFlatPath_seg c (-s)))

lemma isFlatPath_gammaPath (w : List (Fin n)) (s : ℝ) : IsFlatPath (gammaPath w s) :=
  isFlatPath_gammaWordRev w.reverse s

lemma lcoord_gammaPath : ∀ (w : List (Fin n)) (hw : w ≠ []) (s : ℝ),
    (∀ z, z.length < w.length → lcoord (gammaPath w s) 0 z 1 = tOne z) ∧
    (∀ z, z.length = w.length → lcoord (gammaPath w s) 0 z 1 = s ^ w.length * bracketWord w z) := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro h; exact (h rfl).elim
  | append_singleton w c ih =>
    intro _ s
    by_cases hw : w = []
    · subst hw
      simp only [List.nil_append, List.length_singleton, pow_one, gammaPath, List.reverse_singleton,
        gammaWordRev, lcoord_segPath, bracketWord, List.foldl_nil]
      constructor
      · intro z hz
        have hzn : z = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hzn; simp [tExp, tPow, tOne]
      · intro z hz
        simp only [tExp, hz]
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, tPow, tOne,
          if_neg (show z ≠ [] by intro h; subst h; simp at hz), zero_add,
          Nat.factorial_one, tOne_mul, Pi.smul_apply, smul_eq_mul]
    · have hrev : (w ++ [c]).reverse = c :: w.reverse := by simp
      have hwrev : ∃ a rest, w.reverse = a :: rest := by
        cases h : w.reverse with
        | nil => exfalso; exact hw (List.reverse_eq_nil_iff.mp h)
        | cons a rest => exact ⟨a, rest, rfl⟩
      rcases hwrev with ⟨a, rest, hare⟩
      have hgp : gammaPath (w ++ [c]) s =
          concatPath (concatPath (gammaPath w s) (segPath c s))
            (concatPath (revPath (gammaPath w s)) (segPath c (-s))) := by
        simp [gammaPath, hrev, hare, gammaWordRev]
      have hflat_w : IsFlatPath (gammaPath w s) := isFlatPath_gammaPath w s
      have hsig : ∀ z, lcoord (gammaPath (w ++ [c]) s) 0 z 1 =
          tMul (tMul (fun u => lcoord (gammaPath w s) 0 u 1) (tExp (s • tSingle c)))
            (tMul (tInv (fun u => lcoord (gammaPath w s) 0 u 1)) (tInv (tExp (s • tSingle c)))) z := by
        intro z
        rw [hgp, lcoord_concatPath (isFlatPath_concat hflat_w (isFlatPath_seg c s))
          (isFlatPath_concat (isFlatPath_rev hflat_w) (isFlatPath_seg c (-s)))]
        have h1 : (fun u => lcoord (concatPath (gammaPath w s) (segPath c s)) 0 u 1) =
            tMul (fun u => lcoord (gammaPath w s) 0 u 1) (tExp (s • tSingle c)) := by
          funext u
          rw [lcoord_concatPath hflat_w (isFlatPath_seg c s)]
          simp only [tMul]
          refine Finset.sum_congr rfl fun i _ => by rw [lcoord_segPath]
        have hinv_exp : tExp ((-s) • tSingle c) = tInv (tExp (s • tSingle c)) := by
          have hneg : tMul (tExp ((-s) • tSingle c)) (tExp (s • tSingle c)) = tOne := by
            have := tExp_neg_mul (a := s • tSingle c) (by simp [tSingle])
            simpa [neg_smul] using this
          have hexp0 : tExp (s • tSingle c) [] = 1 := by simp [tExp, tPow, tOne]
          calc tExp ((-s) • tSingle c)
              = tMul (tExp ((-s) • tSingle c)) tOne := (tMul_one _).symm
            _ = tMul (tExp ((-s) • tSingle c)) (tMul (tExp (s • tSingle c)) (tInv (tExp (s • tSingle c)))) := by
                rw [tMul_tInv hexp0]
            _ = tMul (tMul (tExp ((-s) • tSingle c)) (tExp (s • tSingle c))) (tInv (tExp (s • tSingle c))) :=
                (tMul_assoc _ _ _).symm
            _ = tInv (tExp (s • tSingle c)) := by rw [hneg, tOne_mul]
        have h2 : (fun u => lcoord (concatPath (revPath (gammaPath w s)) (segPath c (-s))) 0 u 1) =
            tMul (tInv (fun u => lcoord (gammaPath w s) 0 u 1)) (tInv (tExp (s • tSingle c))) := by
          funext u
          rw [lcoord_concatPath (isFlatPath_rev hflat_w) (isFlatPath_seg c (-s))]
          simp only [tMul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [lcoord_revPath hflat_w, lcoord_segPath, hinv_exp]
        rw [h1, h2]
      have hcomm := group_commutator_leading
        (g := fun u => lcoord (gammaPath w s) 0 u 1)
        (h := tExp (s • tSingle c))
        (A := s ^ w.length • bracketWord w) (B := s • tSingle c)
        (k := w.length) (List.length_pos_iff.mpr hw)
        (ih hw s).1 (ih hw s).2
        (fun z hz => by simp only [Pi.smul_apply, smul_eq_mul, bracketWord_homog w z hz, mul_zero])
        (by simp [tExp, tPow, tOne])
        (fun z hz => by
          have hzn : z ≠ [] := by intro h; subst h; simp at hz
          unfold tExp
          rw [hz, Finset.sum_range_succ, Finset.sum_range_one]
          simp [tPow, tOne, hzn, tOne_mul])
        (fun z hz => by
          change s * tSingle c z = 0
          rw [tSingle_homog c z hz, mul_zero])
      constructor
      · intro z hz
        rw [hsig z]
        exact hcomm.1 z (by simpa using hz)
      · intro z hz
        rw [hsig z, hcomm.2 z (by simpa using hz), bracketWord_append_singleton w hw c,
          tBracket_smul_left, tBracket_smul_right, smul_smul]
        simp only [List.length_append, List.length_singleton, pow_succ, Pi.smul_apply, smul_eq_mul]

end SmoothBuild

-- Part 6: Linearity of gammaPath, signedGammaPath, allWords, and buildStep (exact smooth reconstruction + length bound + continuity).

section Reconstruct

def allWords (n : ℕ) : ℕ → List (List (Fin n))
  | 0 => [[]]
  | k + 1 => (List.finRange n).flatMap fun c => (allWords n k).map fun w => c :: w

lemma mem_allWords (n : ℕ) : ∀ (k : ℕ) (w : List (Fin n)), w ∈ allWords n k ↔ w.length = k
  | 0, w => by
    simp only [allWords, List.mem_singleton, List.length_eq_zero_iff]
  | k + 1, w => by
    simp only [allWords, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
    constructor
    · rintro ⟨c, u, hu, rfl⟩
      rw [List.length_cons, (mem_allWords n k u).mp hu]
    · intro hlen
      cases w with
      | nil => simp at hlen
      | cons c u =>
        exact ⟨c, u, (mem_allWords n k u).mpr (by simpa using hlen), rfl⟩

lemma nodup_allWords (n : ℕ) : ∀ k : ℕ, (allWords n k).Nodup
  | 0 => List.nodup_singleton []
  | k + 1 => by
    simp only [allWords]
    rw [List.nodup_flatMap]
    refine ⟨fun c _ => (nodup_allWords n k).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    exact (List.nodup_finRange n).pairwise_of_forall_ne fun c₁ _ c₂ _ hne =>
      List.disjoint_left.mpr fun x h₁ h₂ => by
        rcases List.mem_map.mp h₁ with ⟨u₁, _, rfl⟩
        rcases List.mem_map.mp h₂ with ⟨u₂, _, heq⟩
        exact hne (List.cons.inj heq).1.symm

lemma sum_allWords_eq_sum_fin (n k : ℕ) (f : List (Fin n) → TAlg n) :
    ((allWords n k).map f).sum = ∑ w : Fin k → Fin n, f (List.ofFn w) := by
  have h1 : ((allWords n k).map f).sum = ∑ w ∈ (allWords n k).toFinset, f w := by
    rw [List.sum_toFinset _ (nodup_allWords n k)]
  rw [h1]
  symm
  refine Finset.sum_bij (fun (w : Fin k → Fin n) _ => List.ofFn w) ?_ ?_ ?_ ?_
  · intro w _; rw [List.mem_toFinset, mem_allWords]; simp
  · intro w₁ _ w₂ _ h
    exact List.ofFn_injective h
  · intro u hu
    rw [List.mem_toFinset, mem_allWords] at hu
    refine ⟨fun i => u.get (i.cast hu.symm), Finset.mem_univ _, ?_⟩
    apply List.ext_getElem (by simp [hu])
    intro i h₁ h₂; simp [List.getElem_ofFn]
  · intro _ _; rfl



lemma gammaWordRev_eq_smul : ∀ (l : List (Fin n)) (s : ℝ) (i : Fin n) (t : ℝ),
    gammaWordRev l s i t = s * gammaWordRev l 1 i t
  | [], s, i, t => by simp [gammaWordRev, zeroPath]
  | [a], s, i, t => by
    simp only [gammaWordRev, segPath]; split_ifs <;> ring
  | c :: a :: rest, s, i, t => by
    simp only [gammaWordRev, concatPath, revPath, segPath]
    have ih1 := gammaWordRev_eq_smul (a :: rest) s i
    rw [ih1, ih1, ih1]
    split_ifs <;> ring

lemma gammaPath_eq_smul (w : List (Fin n)) (s : ℝ) (i : Fin n) (t : ℝ) :
    gammaPath w s i t = s * gammaPath w 1 i t :=
  gammaWordRev_eq_smul w.reverse s i t

lemma revPath_eq_smul (x : Fin n → ℝ → ℝ) (s : ℝ) (i : Fin n) (t : ℝ) :
    revPath (fun j τ => s * x j τ) i t = s * revPath x i t := by
  simp only [revPath]; ring

def signedGammaPath (w : List (Fin n)) (a : ℝ) : Fin n → ℝ → ℝ :=
  if 0 ≤ a then gammaPath w (a ^ ((w.length : ℝ)⁻¹))
  else revPath (gammaPath w ((-a) ^ ((w.length : ℝ)⁻¹)))

lemma isFlatPath_signedGammaPath (w : List (Fin n)) (a : ℝ) : IsFlatPath (signedGammaPath w a) := by
  unfold signedGammaPath
  split_ifs
  · exact isFlatPath_gammaPath w _
  · exact isFlatPath_rev (isFlatPath_gammaPath w _)

lemma lcoord_signedGammaPath (w : List (Fin n)) (hw : w ≠ []) (a : ℝ) :
    (∀ z, z.length < w.length → lcoord (signedGammaPath w a) 0 z 1 = tOne z) ∧
    (∀ z, z.length = w.length → lcoord (signedGammaPath w a) 0 z 1 = a * bracketWord w z) := by
  have hkpos : (0 : ℝ) < w.length := Nat.cast_pos.mpr (List.length_pos_iff.mpr hw)
  have hpow : ∀ r : ℝ, 0 ≤ r → (r ^ ((w.length : ℝ)⁻¹)) ^ w.length = r := by
    intro r hr
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr, inv_mul_cancel₀ hkpos.ne', Real.rpow_one]
  unfold signedGammaPath
  split_ifs with ha
  · have hg := lcoord_gammaPath w hw (a ^ ((w.length : ℝ)⁻¹))
    refine ⟨hg.1, fun z hz => ?_⟩
    rw [hg.2 z hz, hpow a ha]
  · have hneg : 0 ≤ -a := by linarith
    have hg := lcoord_gammaPath w hw ((-a) ^ ((w.length : ℝ)⁻¹))
    set g : TAlg n := fun z => lcoord (gammaPath w ((-a) ^ ((w.length : ℝ)⁻¹))) 0 z 1
    have hg0 : g [] = 1 := lcoord_nil _ 0 1
    have hinv_eq : ∀ z, lcoord (revPath (gammaPath w ((-a) ^ ((w.length : ℝ)⁻¹)))) 0 z 1 = tInv g z :=
      fun z => lcoord_revPath (isFlatPath_gammaPath w _) z
    -- Since g = tOne + (-a) • b_w + O(k+1), tInv g = tOne - (-a) • b_w + O(k+1) = tOne + a • b_w + O(k+1)!
    have hu_lt : ∀ z : List (Fin n), z.length < w.length → ((g - tOne : TAlg n) z) = 0 := fun z hz => by
      change g z - tOne z = 0; simp [g, hg.1 z hz]
    have hpow_lt : ∀ m, 1 ≤ m → ∀ z, z.length < m * w.length → tPow (g - tOne) m z = 0 := by
      intro m
      induction m with
      | zero => intro hm; omega
      | succ m ih =>
        intro _ z hz
        cases m with
        | zero => simpa [tPow, tOne_mul] using hu_lt z (by simpa using hz)
        | succ m' =>
          change ∑ i ∈ Finset.range (z.length + 1), tPow (g - tOne) (m' + 1) (z.take i) * ((g - tOne : TAlg n) (z.drop i)) = 0
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi' : i ≤ z.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          by_cases h1 : i < (m' + 1) * w.length
          · have htk : (z.take i).length < (m' + 1) * w.length := by simp only [List.length_take]; omega
            rw [ih (by omega) (z.take i) htk, zero_mul]
          · have hmul_eq : (m' + 1) * w.length + w.length = (m' + 1 + 1) * w.length := by ring
            have hdk : (z.drop i).length < w.length := by simp only [List.length_drop]; omega
            rw [hu_lt (z.drop i) hdk, mul_zero]
    constructor
    · intro z hz
      rw [hinv_eq z]
      simp only [tInv]
      rw [Finset.sum_eq_single 0]
      · simp [tPow]
      · intro m _ hm
        have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
        have hlt : z.length < m * w.length := lt_of_lt_of_le hz (Nat.le_mul_of_pos_left _ hm1)
        rw [hpow_lt m hm1 z hlt, mul_zero]
      · simp
    · intro z hz
      rw [hinv_eq z]
      simp only [tInv]
      cases hzl : z.length with
      | zero => exfalso; exact hw (List.eq_nil_of_length_eq_zero (by omega))
      | succ k' =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have htail : ∑ m ∈ Finset.range k', (-1 : ℝ) ^ (m + 1 + 1) * tPow (g - tOne) (m + 1 + 1) z = 0 := by
          refine Finset.sum_eq_zero fun m _ => ?_
          have hlt : z.length < (m + 2) * w.length := by
            have := List.length_pos_iff.mpr hw; nlinarith
          rw [hpow_lt (m + 2) (by omega) z hlt, mul_zero]
        rw [htail, zero_add]
        have hzn : z ≠ [] := by intro h; subst h; simp at hzl
        simp only [pow_zero, one_mul, tPow, tOne, if_neg hzn, zero_add, add_zero, pow_one, neg_mul,
          tOne_mul, Pi.sub_apply, sub_zero]
        rw [show g z = ((-a) ^ ((w.length : ℝ)⁻¹)) ^ w.length * bracketWord w z from hg.2 z hz, hpow (-a) hneg]
        ring



def concatList : List (Fin n → ℝ → ℝ) → (Fin n → ℝ → ℝ)
  | [] => zeroPath
  | x :: xs => concatPath x (concatList xs)

lemma isFlatPath_concatList : ∀ (xs : List (Fin n → ℝ → ℝ)),
    (∀ x ∈ xs, IsFlatPath x) → IsFlatPath (concatList xs)
  | [], _ => isFlatPath_zero
  | x :: xs, h =>
    isFlatPath_concat (h x (by simp)) (isFlatPath_concatList xs fun y hy => h y (by simp [hy]))

lemma lcoord_concatList_leading (k : ℕ) (hk : 1 ≤ k) :
    ∀ (xs : List (Fin n → ℝ → ℝ)),
      (∀ x ∈ xs, IsFlatPath x) →
      (∀ x ∈ xs, ∀ z, z.length < k → lcoord x 0 z 1 = tOne z) →
      (∀ z, z.length < k → lcoord (concatList xs) 0 z 1 = tOne z) ∧
      (∀ z, z.length = k → lcoord (concatList xs) 0 z 1 =
        (xs.map fun x => lcoord x 0 z 1).sum)
  | [], _, _ => ⟨fun z _ => lcoord_zero 0 z 1, fun z hz => by
      change lcoord (fun _ _ => 0) 0 z 1 = 0
      rw [lcoord_zero]
      simp [tOne, show z ≠ [] by intro h; subst h; simp at hz; omega]⟩
  | x :: xs, hflat, hlead => by
    have hx := hflat x (by simp)
    have hxs := isFlatPath_concatList xs fun y hy => hflat y (by simp [hy])
    have ih := lcoord_concatList_leading k hk xs (fun y hy => hflat y (by simp [hy]))
      (fun y hy => hlead y (by simp [hy]))
    have hmul := fun z => lcoord_concatPath hx hxs z
    constructor
    · intro z hz
      rw [concatList, hmul z]
      simp only [tMul]
      cases hzn : z with
      | nil => simp [lcoord_nil, tOne]
      | cons a l =>
        simp only [tOne, List.cons_ne_nil, ite_false]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi' : i ≤ (a :: l).length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hlen : (a :: l).length < k := by simpa [hzn] using hz
        have ht : ((a :: l).take i).length < k := by simp only [List.length_take]; omega
        have hd : ((a :: l).drop i).length < k := by simp only [List.length_drop]; omega
        rw [hlead x (by simp) _ ht, ih.1 _ hd]
        by_cases hi0 : i = 0
        · subst hi0; simp [tOne]
        · have hne : (a :: l).take i ≠ [] := by
            intro h; have := congr_arg List.length h; simp only [List.length_take, List.length_nil] at this; omega
          simp [tOne, hne]
    · intro z hz
      rw [concatList, hmul z]
      simp only [tMul, List.map_cons, List.sum_cons]
      cases hzl : z.length with
      | zero => omega
      | succ k' =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        have hmid : ∑ i ∈ Finset.range k',
            lcoord x 0 (z.take (i + 1)) 1 * lcoord (concatList xs) 0 (z.drop (i + 1)) 1 = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi' : i < k' := Finset.mem_range.mp hi
          have ht : (z.take (i + 1)).length < k := by simp only [List.length_take]; omega
          have hne : z.take (i + 1) ≠ [] := by
            intro h; have := congr_arg List.length h; simp only [List.length_take, List.length_nil] at this; omega
          rw [hlead x (by simp) _ ht, tOne, if_neg hne, zero_mul]
        rw [hmid, zero_add]
        simp only [List.take_zero, List.drop_zero, lcoord_nil, one_mul,
          List.take_of_length_le hzl.le, List.drop_eq_nil_iff.mpr hzl.le, mul_one, ih.2 z hz]
        ring

def stepPath (k : ℕ) (R : TAlg n) : Fin n → ℝ → ℝ :=
  concatList ((allWords n k).map fun w => signedGammaPath w (R w / (k : ℝ)))

lemma isFlatPath_stepPath (k : ℕ) (R : TAlg n) : IsFlatPath (stepPath k R) := by
  apply isFlatPath_concatList
  intro x hx
  rcases List.mem_map.mp hx with ⟨w, _, rfl⟩
  exact isFlatPath_signedGammaPath w _

def buildStep : ℕ → TAlg n → (Fin n → ℝ → ℝ)
  | 0, _ => zeroPath
  | k + 1, g =>
    let prev := buildStep k g
    let R := tMul (tInv (fun z => lcoord prev 0 z 1)) g
    concatPath prev (stepPath (k + 1) R)

lemma isFlatPath_buildStep : ∀ (k : ℕ) (g : TAlg n), IsFlatPath (buildStep k g)
  | 0, _ => isFlatPath_zero
  | k + 1, g => isFlatPath_concat (isFlatPath_buildStep k g) (isFlatPath_stepPath (k + 1) _)

lemma tLog_eq_self_of_vanish_lt {g : TAlg n} {k : ℕ} (hk : 1 ≤ k)
    (hg0 : ∀ z, z.length < k → g z = tOne z) (z : List (Fin n)) (hz : z.length = k) :
    tLog g z = g z := by
  have hu_lt : ∀ v : List (Fin n), v.length < k → ((g - tOne : TAlg n) v) = 0 := fun v hv => by
    change g v - tOne v = 0; simp [hg0 v hv]
  have hpow_lt : ∀ m, 1 ≤ m → ∀ v : List (Fin n), v.length < m * k → tPow (g - tOne) m v = 0 := by
    intro m; induction m with
    | zero => intro hm; omega
    | succ m ih =>
      intro _ v hv
      cases m with
      | zero => simpa [tPow, tOne_mul] using hu_lt v (by simpa using hv)
      | succ m' =>
        change ∑ i ∈ Finset.range (v.length + 1), tPow (g - tOne) (m' + 1) (v.take i) * ((g - tOne : TAlg n) (v.drop i)) = 0
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi' : i ≤ v.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_cases h1 : i < (m' + 1) * k
        · have htk : (v.take i).length < (m' + 1) * k := by simp only [List.length_take]; omega
          rw [ih (by omega) (v.take i) htk, zero_mul]
        · have hmul_eq : (m' + 1) * k + k = (m' + 1 + 1) * k := by ring
          have hdk : (v.drop i).length < k := by simp only [List.length_drop]; omega
          rw [hu_lt (v.drop i) hdk, mul_zero]
  simp only [tLog]
  rw [Finset.sum_eq_single 1]
  · simp only [Nat.one_ne_zero, ite_false, Nat.cast_one, div_one, pow_succ, pow_one, neg_mul,
      one_mul, neg_neg, tPow, tOne_mul, Pi.sub_apply]
    have hzn : z ≠ [] := by intro h; subst h; simp at hz; omega
    simp [tOne, hzn]
  · intro m _ hm1
    by_cases hm0 : m = 0
    · simp [hm0]
    · have hm2 : 2 ≤ m := by omega
      have hlt : z.length < m * k := by nlinarith
      rw [if_neg hm0, hpow_lt m (by omega) z hlt, mul_zero]
  · intro h; exfalso; apply h; exact Finset.mem_range.mpr (by omega)

/-- Exact reconstruction theorem: if g = lcoord x s · t for a smooth path x,
    then buildStep k g matches g on every word of length ≤ k! -/
theorem lcoord_buildStep_exact {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i))
    (s t : ℝ) :
    ∀ k : ℕ, ∀ z : List (Fin n), z.length ≤ k →
      lcoord (buildStep k (fun w => lcoord x s w t)) 0 z 1 = lcoord x s z t := by
  set g : TAlg n := fun w => lcoord x s w t
  have hg_flat : ∃ y : Fin n → ℝ → ℝ, IsFlatPath y ∧ ∀ w, lcoord y 0 w 1 = g w := by
    let φ : ℝ → ℝ := fun τ => s + (t - s) * Real.smoothTransition τ
    have hφ : ContDiff ℝ ∞ φ := contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
    refine ⟨fun i τ => x i (φ τ) - x i s, ?_, ?_⟩
    · exact
      { smooth := fun i => ((hx i).comp hφ).sub contDiff_const
        zero_left := fun i τ hτ => by simp [φ, Real.smoothTransition.zero_of_nonpos hτ]
        const_right := fun i τ hτ => by simp [φ, Real.smoothTransition.one_of_one_le hτ] }
    · intro w
      have hsh : (fun i τ => x i (φ τ) - x i s) = fun i τ => (fun j r => x j (φ r)) i τ + (- x i s) := by
        funext i τ; ring
      have hsm : ∀ j, ContDiff ℝ ∞ (fun r : ℝ => x j (φ r)) := fun j => (hx j).comp hφ
      rw [hsh, lcoord_add_const hsm, lcoord_comp hx hφ]
      simp [φ, g]
  rcases hg_flat with ⟨y, hy_flat, hy_eq⟩
  intro k
  induction k with
  | zero =>
    intro z hz
    have hzn : z = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hz)
    subst hzn; simp [lcoord_nil, g]
  | succ k ih =>
    set prev := buildStep k g
    have hprev_flat : IsFlatPath prev := isFlatPath_buildStep k g
    set Sprev : TAlg n := fun w => lcoord prev 0 w 1
    set R : TAlg n := tMul (tInv Sprev) g
    have hR_lt : ∀ z, z.length ≤ k → R z = tOne z := by
      intro z hz
      have h1 : tMul (tInv Sprev) g z = tMul (tInv Sprev) Sprev z := by
        change ∑ i ∈ Finset.range (z.length + 1), tInv Sprev (z.take i) * g (z.drop i) =
          ∑ i ∈ Finset.range (z.length + 1), tInv Sprev (z.take i) * Sprev (z.drop i)
        refine Finset.sum_congr rfl fun i _ => ?_
        have hd : (z.drop i).length ≤ k := by simp; omega
        rw [show Sprev (z.drop i) = g (z.drop i) from ih (z.drop i) hd]
      change tMul (tInv Sprev) g z = tOne z
      rw [h1, tInv_tMul (lcoord_nil prev 0 1)]
    have hR_smooth : ∀ w, R w = lcoord (concatPath (revPath prev) y) 0 w 1 := by
      intro w
      rw [lcoord_concatPath (isFlatPath_rev hprev_flat) hy_flat w]
      simp only [R, tMul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [lcoord_revPath hprev_flat, hy_eq]
    have hR_lie : degPart (k + 1) R ∈ LieSpan n (k + 1) := by
      have hflat_ry := isFlatPath_concat (isFlatPath_rev hprev_flat) hy_flat
      have hlog_mem := tLog_lcoord_mem_LieSpan hflat_ry.smooth 0 (k + 1) (by omega) 1
      have heq : degPart (k + 1) R = degPart (k + 1) (tLog (fun w => lcoord (concatPath (revPath prev) y) 0 w 1)) := by
        funext z; simp only [degPart]; split_ifs with hz
        · have hR_eq : R = fun w => lcoord (concatPath (revPath prev) y) 0 w 1 := funext hR_smooth
          rw [← hR_eq, tLog_eq_self_of_vanish_lt (k := k + 1) (by omega) (fun v hv => hR_lt v (by omega)) z hz]
        · rfl
      rw [heq]; exact hlog_mem
    have hstep_lead := lcoord_concatList_leading (k + 1) (by omega)
      ((allWords n (k + 1)).map fun w => signedGammaPath w (R w / ((k + 1 : ℕ) : ℝ)))
      (fun p hp => by rcases List.mem_map.mp hp with ⟨w, _, rfl⟩; exact isFlatPath_signedGammaPath w _)
      (fun p hp z hz => by
        rcases List.mem_map.mp hp with ⟨w, hw, rfl⟩
        have hwlen : w.length = k + 1 := (mem_allWords n (k + 1) w).mp hw
        have hwne : w ≠ [] := by intro h; subst h; simp at hwlen
        exact (lcoord_signedGammaPath w hwne _).1 z (by omega))
    have hstep_k : ∀ z, z.length = k + 1 → lcoord (stepPath (k + 1) R) 0 z 1 = R z := by
      intro z hz
      rw [stepPath, hstep_lead.2 z hz, List.map_map]
      simp only [Function.comp_def]
      have hmap : ((allWords n (k + 1)).map (fun w => lcoord (signedGammaPath w (R w / ((k + 1 : ℕ) : ℝ))) 0 z 1)).sum =
          ((allWords n (k + 1)).map (fun w => (R w / ((k + 1 : ℕ) : ℝ)) * bracketWord w z)).sum := by
        congr 1
        refine List.map_congr_left fun w hw => ?_
        have hwlen : w.length = k + 1 := (mem_allWords n (k + 1) w).mp hw
        have hwne : w ≠ [] := by intro h; subst h; simp at hwlen
        exact (lcoord_signedGammaPath w hwne _).2 z (by omega)
      rw [hmap]
      have hdyn := congr_fun (dynkin_eq_nsmul (k := k + 1) (by omega) hR_lie) z
      simp only [dynkin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, degPart, if_pos hz,
        List.length_ofFn, ite_true] at hdyn
      have hsum_fn : ((allWords n (k + 1)).map (fun w => (R w / ((k + 1 : ℕ) : ℝ)) * bracketWord w z)).sum =
          (((k + 1 : ℕ) : ℝ)⁻¹) * ∑ w : Fin (k + 1) → Fin n, R (List.ofFn w) * bracketWord (List.ofFn w) z := by
        have hS := congr_fun (sum_allWords_eq_sum_fin n (k + 1) (fun w => (R w / ((k + 1 : ℕ) : ℝ)) • bracketWord w)) z
        have hlist_apply : ∀ (L : List (TAlg n)), L.sum z = (L.map (fun f => f z)).sum := by
          intro L; induction L with | nil => rfl | cons f L ih => simp [ih]
        rw [hlist_apply, List.map_map] at hS
        have hS' : ((allWords n (k + 1)).map (fun w => (R w / ((k + 1 : ℕ) : ℝ)) * bracketWord w z)).sum =
            ∑ w : Fin (k + 1) → Fin n, (R (List.ofFn w) / ((k + 1 : ℕ) : ℝ)) * bracketWord (List.ofFn w) z := by
          simpa [Function.comp_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hS
        rw [hS', Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => by ring
      rw [hsum_fn, hdyn]
      have hkpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    -- Now lcoord (concatPath prev (stepPath (k+1) R)) 0 z 1 = tMul Sprev (step) z = tMul Sprev R z = g z!
    intro z hz
    change lcoord (concatPath prev (stepPath (k + 1) R)) 0 z 1 = g z
    rw [lcoord_concatPath hprev_flat (isFlatPath_stepPath (k + 1) R) z]
    have hmatch : tMul Sprev (fun w => lcoord (stepPath (k + 1) R) 0 w 1) z = tMul Sprev R z := by
      simp only [tMul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hd : (z.drop i).length ≤ k + 1 := by simp only [List.length_drop]; omega
      by_cases hdk : (z.drop i).length = k + 1
      · rw [hstep_k _ hdk]
      · have hdlt : (z.drop i).length < k + 1 := by omega
        have hdle : (z.drop i).length ≤ k := by omega
        rw [stepPath, hstep_lead.1 _ hdlt, hR_lt _ hdle]
    rw [hmatch]
    have hg_eq : tMul Sprev R = g := by
      change tMul Sprev (tMul (tInv Sprev) g) = g
      rw [← tMul_assoc, tMul_tInv (a := Sprev) (lcoord_nil prev 0 1), tOne_mul]
    exact congr_fun hg_eq z

end Reconstruct

end
end RoughAlg


namespace RoughAlg

noncomputable section

variable {n : ℕ}

section AnalyticBuild

def pathVar1 (x : Fin n → ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ u in a..b, ∑ i : Fin n, |deriv (x i) u|

lemma pathVar1_nonneg {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i)) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ pathVar1 x a b :=
  intervalIntegral.integral_nonneg hab fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma pathVar1_mono_right {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i))
    {a u b : ℝ} (hau : a ≤ u) (hub : u ≤ b) :
    pathVar1 x a u ≤ pathVar1 x a b := by
  have hc : Continuous (fun r => ∑ i : Fin n, |deriv (x i) r|) :=
    continuous_finset_sum _ fun i _ => ((hx i).continuous_deriv (by simp)).abs
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := MeasureTheory.volume) a u)
    (hc.intervalIntegrable (μ := MeasureTheory.volume) u b)
  have hnn : 0 ≤ pathVar1 x u b := pathVar1_nonneg hx hub
  unfold pathVar1 at hnn ⊢
  linarith

lemma lcoord_abs_le_pathVar1 {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i))
    {a b : ℝ} (hab : a ≤ b) :
    ∀ (w : List (Fin n)) (t : ℝ), a ≤ t → t ≤ b →
      |lcoord x a w t| ≤ (pathVar1 x a t) ^ w.length := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro t _ _; simp [lcoord_nil]
  | append_singleton w c ih =>
    intro t hat htb
    rw [lcoord_append_singleton]
    have hcont1 : Continuous (fun u => lcoord x a w u * deriv (x c) u) :=
      (lcoord_continuous hx a w).mul ((hx c).continuous_deriv (by simp))
    have hcont2 : Continuous (fun u => (pathVar1 x a t) ^ w.length * ∑ i : Fin n, |deriv (x i) u|) :=
      continuous_const.mul (continuous_finset_sum _ fun i _ => ((hx i).continuous_deriv (by simp)).abs)
    calc |∫ u in a..t, lcoord x a w u * deriv (x c) u|
        ≤ ∫ u in a..t, |lcoord x a w u * deriv (x c) u| :=
          intervalIntegral.abs_integral_le_integral_abs hat
      _ ≤ ∫ u in a..t, (pathVar1 x a t) ^ w.length * ∑ i : Fin n, |deriv (x i) u| := by
          refine intervalIntegral.integral_mono_on hat (hcont1.abs.intervalIntegrable a t)
            (hcont2.intervalIntegrable a t) fun u hu => ?_
          rw [abs_mul]
          have h1 : |lcoord x a w u| ≤ (pathVar1 x a t) ^ w.length :=
            (ih u hu.1 (hu.2.trans htb)).trans
              (pow_le_pow_left₀ (pathVar1_nonneg hx hu.1) (pathVar1_mono_right hx hu.1 hu.2) _)
          have h2 : |deriv (x c) u| ≤ ∑ i : Fin n, |deriv (x i) u| :=
            Finset.single_le_sum (f := fun i => |deriv (x i) u|) (fun i _ => abs_nonneg _) (Finset.mem_univ c)
          exact mul_le_mul h1 h2 (abs_nonneg _) (pow_nonneg (pathVar1_nonneg hx hat) _)
      _ = (pathVar1 x a t) ^ w.length * pathVar1 x a t := by
          rw [intervalIntegral.integral_const_mul]; rfl
      _ = (pathVar1 x a t) ^ (w ++ [c]).length := by
          simp [pow_succ]

lemma pathVar1_zero : pathVar1 (zeroPath (n := n)) 0 1 = 0 := by
  unfold pathVar1
  have h0 : ∀ i : Fin n, zeroPath i = fun _ => (0 : ℝ) := fun _ => rfl
  simp [h0, deriv_const]

lemma pathVar1_smul {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i)) (s : ℝ) :
    pathVar1 (fun i t => s * x i t) 0 1 = |s| * pathVar1 x 0 1 := by
  unfold pathVar1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : deriv (fun t => s * x i t) u = s * deriv (x i) u :=
    (((hx i).differentiable (by simp) u).hasDerivAt.const_mul s).deriv
  rw [hd, abs_mul]

lemma pathVar1_rev {x : Fin n → ℝ → ℝ} (hx : IsFlatPath x) :
    pathVar1 (revPath x) 0 1 = pathVar1 x 0 1 := by
  unfold pathVar1
  have h1 : ∫ u in (0 : ℝ)..1, ∑ i : Fin n, |deriv (revPath x i) u| =
      ∫ u in (0 : ℝ)..1, ∑ i : Fin n, |deriv (x i) (1 - u)| := by
    refine intervalIntegral.integral_congr fun u _ => Finset.sum_congr rfl fun i _ => ?_
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    have hd : HasDerivAt (revPath x i) (deriv (x i) (1 - u) * (-1)) u :=
      ((((hx.smooth i).differentiable (by simp) (1 - u)).hasDerivAt.comp u hsub).sub_const (x i 1))
    rw [hd.deriv, abs_mul, abs_neg, abs_one, mul_one]
  rw [h1]
  simpa using intervalIntegral.integral_comp_sub_left (fun u => ∑ i : Fin n, |deriv (x i) u|) (1 : ℝ) (a := 0) (b := 1)

lemma pathVar1_concat {x y : Fin n → ℝ → ℝ} (hx : IsFlatPath x) (hy : IsFlatPath y) :
    pathVar1 (concatPath x y) 0 1 = pathVar1 x 0 1 + pathVar1 y 0 1 := by
  have hflat := isFlatPath_concat hx hy
  have hc : Continuous (fun u => ∑ i : Fin n, |deriv (concatPath x y i) u|) :=
    continuous_finset_sum _ fun i _ => ((hflat.smooth i).continuous_deriv (by simp)).abs
  unfold pathVar1
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (1/2 : ℝ))
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 (1/2))
    (hc.intervalIntegrable (μ := MeasureTheory.volume) (1/2) 1)]
  congr 1
  · let gx : ℝ → ℝ := fun r => ∑ i : Fin n, |deriv (x i) r|
    have h1 : ∫ u in (0 : ℝ)..(1/2), ∑ i : Fin n, |deriv (concatPath x y i) u| =
        (2 : ℝ) • ∫ u in (0 : ℝ)..(1/2), gx (2 * u - 0) := by
      simp only [smul_eq_mul, sub_zero, gx]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1/2)] at hu
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hy_sm : ContDiff ℝ ∞ (fun τ : ℝ => y i (2 * τ - 1)) :=
        (hy.smooth i).comp (((contDiff_const (c := (2 : ℝ))).mul contDiff_id).sub (contDiff_const (c := (1 : ℝ))))
      have hy0 : deriv (fun τ => y i (2 * τ - 1)) u = 0 := by
        apply deriv_eq_zero_of_const_on hy_sm (a := 0) (b := 1/2) (by norm_num) _ u hu
        intro r hr
        rw [hy.zero_left i (2 * r - 1) (by linarith [hr.2]), hy.zero_left i (2 * 0 - 1) (by norm_num)]
      have h2u : HasDerivAt (fun τ : ℝ => 2 * τ) 2 u := by simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
      have hxd : HasDerivAt (fun τ => x i (2 * τ)) (deriv (x i) (2 * u) * 2) u :=
        ((hx.smooth i).differentiable (by simp) (2 * u)).hasDerivAt.comp u h2u
      have hadd : HasDerivAt (concatPath x y i) (deriv (x i) (2 * u) * 2 + deriv (fun τ => y i (2 * τ - 1)) u) u :=
        hxd.add (hy_sm.differentiable (by simp) u).hasDerivAt
      change |deriv (concatPath x y i) u| = 2 * |deriv (x i) (2 * u)|
      rw [hadd.deriv, hy0, add_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rw [h1, intervalIntegral.smul_integral_comp_mul_sub gx 2 0]
    norm_num [gx]
  · let gy : ℝ → ℝ := fun r => ∑ i : Fin n, |deriv (y i) r|
    have h2 : ∫ u in (1/2 : ℝ)..1, ∑ i : Fin n, |deriv (concatPath x y i) u| =
        (2 : ℝ) • ∫ u in (1/2 : ℝ)..1, gy (2 * u - 1) := by
      simp only [smul_eq_mul, gy]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num : (1/2 : ℝ) ≤ 1)] at hu
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hx_sm : ContDiff ℝ ∞ (fun τ : ℝ => x i (2 * τ)) :=
        (hx.smooth i).comp ((contDiff_const (c := (2 : ℝ))).mul contDiff_id)
      have hx0 : deriv (fun τ => x i (2 * τ)) u = 0 := by
        apply deriv_eq_zero_of_const_on hx_sm (a := 1/2) (b := 1) (by norm_num) _ u hu
        intro r hr
        rw [hx.const_right i (2 * r) (by linarith [hr.1]), hx.const_right i (2 * (1/2)) (by norm_num)]
      have h2u : HasDerivAt (fun τ : ℝ => 2 * τ - 1) 2 u := by
        simpa using ((hasDerivAt_id u).const_mul (2 : ℝ)).sub_const (1 : ℝ)
      have hyd : HasDerivAt (fun τ => y i (2 * τ - 1)) (deriv (y i) (2 * u - 1) * 2) u :=
        ((hy.smooth i).differentiable (by simp) (2 * u - 1)).hasDerivAt.comp u h2u
      have hadd : HasDerivAt (concatPath x y i) (deriv (fun τ => x i (2 * τ)) u + deriv (y i) (2 * u - 1) * 2) u :=
        (hx_sm.differentiable (by simp) u).hasDerivAt.add hyd
      change |deriv (concatPath x y i) u| = 2 * |deriv (y i) (2 * u - 1)|
      rw [hadd.deriv, hx0, zero_add, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rw [h2, intervalIntegral.smul_integral_comp_mul_sub gy 2 1]
    norm_num [gy]

end AnalyticBuild

end
end RoughAlg


namespace AnalyticCore

open OMA.S_mo_337031_c2
open OMA.P_mo_337031_c2
open RoughAlg
open Set Filter Function Metric Topology
open scoped ENNReal Topology ContDiff BigOperators Classical

noncomputable section

section MetricHelpers

variable {n : ℕ} {p T : ℝ}

lemma lift_zero_eq (p T : ℝ) : lift (n := n) p T (fun _ _ => 0) = 0 := by
  funext j w I
  simp [lift, coord, deriv_const]

def zeroGeometric (n : ℕ) (p T : ℝ) (hp : 1 ≤ p) : Geometric n p T :=
  ⟨0, fun ε hε => ⟨fun _ _ => 0, fun _ => contDiff_const, (near_iff hp _ _).2 (by
    rw [lift_zero_eq, variationEDist_self hp]
    exact ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hε) ENNReal.ofReal_ne_top)⟩⟩

lemma geometric_edist_ne_top (hp : 1 ≤ p) (hT : 0 < T) (X Y : Geometric n p T) :
    variationEDist X.val Y.val ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨geometric_finite hp hT X, ?_⟩)
    (variationEDist_triangle hp X.val 0 Y.val)
  rw [variationEDist_comm hp]
  exact geometric_finite hp hT Y

def geometricMetric (n : ℕ) (p T : ℝ) (hp : 1 ≤ p) (hT : 0 < T) :
    MetricSpace (Geometric n p T) :=
  @EMetricSpace.toMetricSpace (Geometric n p T) (geometricEMetric n p T hp)
    (geometric_edist_ne_top hp hT)

lemma geometricMetric_dist (hp : 1 ≤ p) (hT : 0 < T) (X Y : Geometric n p T) :
    @dist (Geometric n p T) (geometricMetric n p T hp hT).toDist X Y =
      (variationEDist X.val Y.val).toReal := rfl

lemma geometricMetric_ofReal_dist (hp : 1 ≤ p) (hT : 0 < T) (X Y : Geometric n p T) :
    ENNReal.ofReal (@dist (Geometric n p T) (geometricMetric n p T hp hT).toDist X Y) =
      variationEDist X.val Y.val :=
  ENNReal.ofReal_toReal (geometric_edist_ne_top hp hT X Y)

lemma geometricMetric_top_eq (hp : 1 ≤ p) (hT : 0 < T) :
    (geometricMetric n p T hp hT).toUniformSpace.toTopologicalSpace = variationTopology n p T :=
  (topology_eq n p T hp).symm

lemma continuous_smoothToGeometric_metric (hp : 1 ≤ p) (hT : 0 < T) :
    @Continuous (SmoothPaths n) (Geometric n p T) (smoothPathTopology n T)
      (geometricMetric n p T hp hT).toUniformSpace.toTopologicalSpace
      (smoothToGeometric hp) := by
  rw [geometricMetric_top_eq hp hT]
  exact continuous_smoothToGeometric n p T hp hT

lemma cont_comp_explicit {α β γ : Type*} (tα : TopologicalSpace α) (tβ : TopologicalSpace β)
    (tγ : TopologicalSpace γ) {g : β → γ} {f : α → β}
    (hg : @Continuous β γ tβ tγ g) (hf : @Continuous α β tα tβ f) :
    @Continuous α γ tα tγ (fun x => g (f x)) :=
  @Continuous.comp α β γ tα tβ tγ f g hg hf

lemma cont_prodMap_explicit {α β γ δ : Type*}
    (tα : TopologicalSpace α) (tβ : TopologicalSpace β)
    (tγ : TopologicalSpace γ) (tδ : TopologicalSpace δ)
    {f : α → β} {g : γ → δ}
    (hf : @Continuous α β tα tβ f) (hg : @Continuous γ δ tγ tδ g) :
    @Continuous (α × γ) (β × δ) (@instTopologicalSpaceProd α γ tα tγ)
      (@instTopologicalSpaceProd β δ tβ tδ) (Prod.map f g) := by
  letI : TopologicalSpace α := tα
  letI : TopologicalSpace β := tβ
  letI : TopologicalSpace γ := tγ
  letI : TopologicalSpace δ := tδ
  exact Continuous.prodMap hf hg

lemma mul_div_cancel_factor (a b c : ℝ) (ha : a ≠ 0) : a * (b / (c * a)) = b / c := by
  field_simp [ha]

end MetricHelpers

section ChenAndLocal

variable {n : ℕ} {p T : ℝ}

lemma coord_eq_lcoord (x : Fin n → ℝ → ℝ) (s : ℝ) :
    ∀ (k : ℕ) (w : Fin k → Fin n) (t : ℝ),
      coord x s k w t = lcoord x s (List.ofFn w) t
  | 0, w, t => by simp [coord, lcoord_nil]
  | k + 1, w, t => by
    have hfn : List.ofFn w = List.ofFn (fun i : Fin k => w i.castSucc) ++ [w (Fin.last k)] := by
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp only [List.getElem_ofFn]
      by_cases hi : i < k
      · rw [List.getElem_append_left (by simpa using hi)]
        simp [Fin.castSucc]
      · have hik : i = k := by simp at h1; omega
        subst hik
        rw [List.getElem_append_right (by simp)]
        simp [Fin.last]
    rw [hfn, lcoord_append_singleton, coord]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [coord_eq_lcoord x s k (fun i => w i.castSucc) u]

def listToFin {k : ℕ} (w : List (Fin n)) (hw : w.length = k) : Fin k → Fin n :=
  fun i => w[i.val]'(by omega)

lemma ofFn_listToFin {k : ℕ} (w : List (Fin n)) (hw : w.length = k) :
    List.ofFn (listToFin w hw) = w := by
  apply List.ext_getElem (by simp [hw])
  intro i h1 h2
  simp [listToFin]

lemma listToFin_ofFn {k : ℕ} (f : Fin k → Fin n) :
    listToFin (List.ofFn f) (List.length_ofFn) = f := by
  funext i
  simp [listToFin]

def incTAlg (X : Increments n p T) (a b : ℝ) : TAlg n := fun w =>
  if hw0 : w = [] then 1
  else if hseg : 0 ≤ a ∧ a < b ∧ b ≤ T then
    if hlen : w.length - 1 < ⌊p⌋₊ then
      have hk : w.length = (w.length - 1) + 1 := by
        have := List.length_pos_iff.mpr hw0; omega
      X ⟨w.length - 1, hlen⟩ (listToFin w hk) ⟨(a, b), hseg⟩
    else 0
  else 0

lemma incTAlg_nil (X : Increments n p T) (a b : ℝ) : incTAlg X a b [] = 1 := by
  simp [incTAlg]

lemma incTAlg_self (X : Increments n p T) (a : ℝ) (w : List (Fin n)) :
    incTAlg X a a w = tOne w := by
  by_cases hw : w = []
  · subst hw; simp [incTAlg, tOne]
  · have hns : ¬ (0 ≤ a ∧ a < a ∧ a ≤ T) := fun h => lt_irrefl a h.2.1
    simp [incTAlg, hw, hns, tOne]

lemma incTAlg_ofFn (X : Increments n p T) (j : Fin ⌊p⌋₊) (f : Fin (j.val + 1) → Fin n)
    (I : Segment T) :
    incTAlg X I.val.1 I.val.2 (List.ofFn f) = X j f I := by
  have hw0 : List.ofFn f ≠ [] := by
    intro h
    have := congr_arg List.length h
    simp at this
  have hlen : (List.ofFn f).length - 1 < ⌊p⌋₊ := by
    simp [j.isLt]
  simp only [incTAlg, dif_neg hw0, dif_pos I.property, dif_pos hlen]
  have hj : (⟨(List.ofFn f).length - 1, hlen⟩ : Fin ⌊p⌋₊) = j := by
    ext; simp
  have hcast : ∀ (j' : Fin ⌊p⌋₊) (hj' : j' = j) (hk : (List.ofFn f).length = j'.val + 1),
      X j' (listToFin (List.ofFn f) hk) ⟨(I.val.1, I.val.2), I.property⟩ = X j f I := by
    rintro _ rfl hk
    have hf : listToFin (List.ofFn f) hk = f := listToFin_ofFn f
    have hI : (⟨(I.val.1, I.val.2), I.property⟩ : Segment T) = I := by ext <;> rfl
    rw [hf, hI]
  exact hcast _ hj _

lemma incTAlg_lift {x : Fin n → ℝ → ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (w : List (Fin n)) (hw : w.length ≤ ⌊p⌋₊) :
    incTAlg (lift p T x) a b w = lcoord x a w b := by
  by_cases hw0 : w = []
  · subst hw0; simp [incTAlg, lcoord_nil]
  · rcases hab.eq_or_lt with rfl | hlt
    · rw [incTAlg_self, lcoord_self]
    · have hseg : 0 ≤ a ∧ a < b ∧ b ≤ T := ⟨ha, hlt, hb⟩
      have hpos : 1 ≤ w.length := Nat.one_le_iff_ne_zero.mpr (List.length_pos_iff.mpr hw0).ne'
      have hlen : w.length - 1 < ⌊p⌋₊ := by omega
      have hk : w.length = (w.length - 1) + 1 := by omega
      simp only [incTAlg, dif_neg hw0, dif_pos hseg, dif_pos hlen, lift]
      rw [coord_eq_lcoord, ofFn_listToFin w hk]

lemma continuous_incTAlg (hp : 1 ≤ p) (hT : 0 < T) (a b : ℝ) (w : List (Fin n)) :
    @Continuous (Geometric n p T) ℝ
      (geometricMetric n p T hp hT).toUniformSpace.toTopologicalSpace inferInstance
      (fun X => incTAlg X.val a b w) := by
  let mInst : MetricSpace (Geometric n p T) := geometricMetric n p T hp hT
  letI : MetricSpace (Geometric n p T) := mInst
  letI : UniformSpace (Geometric n p T) := mInst.toUniformSpace
  letI : TopologicalSpace (Geometric n p T) := mInst.toUniformSpace.toTopologicalSpace
  by_cases hw0 : w = []
  · subst hw0; simpa [incTAlg_nil] using continuous_const
  · by_cases hseg : 0 ≤ a ∧ a < b ∧ b ≤ T
    · by_cases hlen : w.length - 1 < ⌊p⌋₊
      · have hk : w.length = (w.length - 1) + 1 := by
          have := List.length_pos_iff.mpr hw0; omega
        let j : Fin ⌊p⌋₊ := ⟨w.length - 1, hlen⟩
        let f : Fin (j.val + 1) → Fin n := listToFin w hk
        let I : Segment T := ⟨(a, b), hseg⟩
        have heq : (fun X : Geometric n p T => incTAlg X.val a b w) =
            (fun X : Geometric n p T => X.val j f I) := by
          funext X; simp [incTAlg, hw0, hseg, hlen, j, f, I]
        rw [heq, Metric.continuous_iff]
        intro X ε hε
        refine ⟨ε ^ (1 / ((j.val : ℝ) + 1)), Real.rpow_pos_of_pos hε _, fun Y hYX => ?_⟩
        rw [Real.dist_eq]
        have hev := variationEDist_eval_le hp Y.val X.val j f I
        rw [← geometricMetric_ofReal_dist hp hT Y X] at hev
        have hpos : 0 < 1 / ((j.val : ℝ) + 1) := by positivity
        have hlt : ENNReal.ofReal |Y.val j f I - X.val j f I| ^ (1 / ((j.val : ℝ) + 1)) <
            ENNReal.ofReal ε ^ (1 / ((j.val : ℝ) + 1)) := by
          refine lt_of_le_of_lt hev ?_
          rw [ENNReal.ofReal_rpow_of_nonneg hε.le hpos.le]
          exact (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hε _)).2 hYX
        exact (ENNReal.ofReal_lt_ofReal_iff hε).1 ((ENNReal.rpow_lt_rpow_iff hpos).1 hlt)
      · have heq : (fun X : Geometric n p T => incTAlg X.val a b w) = fun _ => 0 := by
          funext X; simp [incTAlg, hw0, hseg, hlen]
        rw [heq]; exact continuous_const
    · have heq : (fun X : Geometric n p T => incTAlg X.val a b w) = fun _ => 0 := by
        funext X; simp [incTAlg, hw0, hseg]
      rw [heq]; exact continuous_const

theorem geometric_chen (hp : 1 ≤ p) (hT : 0 < T) (X : Geometric n p T)
    {a u b : ℝ} (ha : 0 ≤ a) (hau : a ≤ u) (hub : u ≤ b) (hb : b ≤ T)
    (w : List (Fin n)) (hw : w.length ≤ ⌊p⌋₊) :
    incTAlg X.val a b w = tMul (incTAlg X.val a u) (incTAlg X.val u b) w := by
  let mInst : MetricSpace (Geometric n p T) := geometricMetric n p T hp hT
  letI : MetricSpace (Geometric n p T) := mInst
  letI : UniformSpace (Geometric n p T) := mInst.toUniformSpace
  letI : TopologicalSpace (Geometric n p T) := mInst.toUniformSpace.toTopologicalSpace
  let lhs : Geometric n p T → ℝ := fun Z => incTAlg Z.val a b w
  let rhs : Geometric n p T → ℝ := fun Z =>
    ∑ i ∈ Finset.range (w.length + 1), incTAlg Z.val a u (w.take i) * incTAlg Z.val u b (w.drop i)
  have hlhs : Continuous lhs := continuous_incTAlg hp hT a b w
  have hrhs : Continuous rhs :=
    continuous_finset_sum _ fun i _ =>
      (continuous_incTAlg hp hT a u (w.take i)).mul (continuous_incTAlg hp hT u b (w.drop i))
  have hd : DenseRange (smoothToGeometric (n := n) (T := T) hp) := by
    intro Z
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := (geometric_approx hp Z.val).1 Z.property (ENNReal.ofReal ε)
      (ENNReal.ofReal_pos.2 hε)
    refine ⟨smoothToGeometric hp (⟨x, hx⟩ : SmoothPaths n), ⟨(⟨x, hx⟩ : SmoothPaths n), rfl⟩, ?_⟩
    rw [← (ENNReal.ofReal_lt_ofReal_iff hε), geometricMetric_ofReal_dist hp hT]
    exact hlt
  have hEq : lhs = rhs := by
    apply hd.equalizer hlhs hrhs
    funext (xs : SmoothPaths n)
    rcases xs with ⟨x, hx⟩
    change incTAlg (lift p T x) a b w =
      ∑ i ∈ Finset.range (w.length + 1), incTAlg (lift p T x) a u (w.take i) * incTAlg (lift p T x) u b (w.drop i)
    rw [incTAlg_lift ha (hau.trans hub) hb w hw, lcoord_chen hx a u w b]
    simp only [tMul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have htk : (w.take i).length ≤ ⌊p⌋₊ := by simp; omega
    have hdk : (w.drop i).length ≤ ⌊p⌋₊ := by simp; omega
    rw [incTAlg_lift ha hau (hub.trans hb) _ htk, incTAlg_lift (ha.trans hau) hub hb _ hdk]
  exact congr_fun hEq X



def TestOn (n : ℕ) (p T u v : ℝ) :=
  {a : Test n p T // ∀ i : Fin a.2.2.1, u ≤ (a.2.2.2.val i).val.1 ∧ (a.2.2.2.val i).val.2 ≤ v}

def localEDist (u v : ℝ) (X Y : Increments n p T) : ℝ≥0∞ :=
  ⨆ a : TestOn n p T u v, testDist a.1 X Y

lemma localEDist_le_variationEDist (u v : ℝ) (X Y : Increments n p T) :
    localEDist u v X Y ≤ variationEDist X Y :=
  iSup_le fun a => le_iSup (fun b => testDist b X Y) a.1

lemma localEDist_zero_T (X Y : Increments n p T) :
    localEDist 0 T X Y = variationEDist X Y := by
  refine le_antisymm (localEDist_le_variationEDist 0 T X Y) (iSup_le fun a => ?_)
  let a' : TestOn n p T 0 T := ⟨a, fun i => ⟨(a.2.2.2.val i).property.1, (a.2.2.2.val i).property.2.2⟩⟩
  exact le_iSup (fun b : TestOn n p T 0 T => testDist b.1 X Y) a'

lemma localEDist_mono {u₁ v₁ u₂ v₂ : ℝ} (hu : u₂ ≤ u₁) (hv : v₁ ≤ v₂)
    (X Y : Increments n p T) :
    localEDist u₁ v₁ X Y ≤ localEDist u₂ v₂ X Y :=
  iSup_le fun a =>
    let a' : TestOn n p T u₂ v₂ := ⟨a.1, fun i => ⟨hu.trans (a.2 i).1, (a.2 i).2.trans hv⟩⟩
    le_iSup (fun b : TestOn n p T u₂ v₂ => testDist b.1 X Y) a'

lemma localEDist_self (hp : 1 ≤ p) (u v : ℝ) (X : Increments n p T) :
    localEDist u v X X = 0 :=
  le_antisymm ((localEDist_le_variationEDist u v X X).trans_eq (variationEDist_self hp X)) bot_le

lemma localEDist_comm (hp : 1 ≤ p) (u v : ℝ) (X Y : Increments n p T) :
    localEDist u v X Y = localEDist u v Y X := by
  apply iSup_congr; intro a
  simp only [testDist_formula hp]
  simp_rw [abs_sub_comm (X a.1.1 a.1.2.1 _) (Y a.1.1 a.1.2.1 _)]

lemma localEDist_triangle (hp : 1 ≤ p) (u v : ℝ) (X Y Z : Increments n p T) :
    localEDist u v X Z ≤ localEDist u v X Y + localEDist u v Y Z :=
  iSup_le fun a =>
    (testDist_triangle hp a.1 X Y Z).trans
      (add_le_add (le_iSup (fun b : TestOn n p T u v => testDist b.1 X Y) a)
        (le_iSup (fun b : TestOn n p T u v => testDist b.1 Y Z) a))

lemma localEDist_le (hp : 1 ≤ p) (u v : ℝ) (X Y : Increments n p T) {b : ℝ} (hb : 0 ≤ b) :
    localEDist u v X Y ≤ ENNReal.ofReal b ^ (1 / p) ↔
      ∀ a : TestOn n p T u v, (∑ i : Fin a.1.2.2.1,
        |X a.1.1 a.1.2.1 (a.1.2.2.2.val i) - Y a.1.1 a.1.2.1 (a.1.2.2.2.val i)| ^ exponent a.1.1) ≤ b := by
  have hp' : 0 < 1 / p := by positivity
  simp only [localEDist, iSup_le_iff, testDist_formula hp, ENNReal.rpow_le_rpow_iff hp',
    ENNReal.ofReal_le_ofReal_iff hb]

lemma localEDist_eval_le (hp : 1 ≤ p) {u v : ℝ} (X Y : Increments n p T)
    (j : Fin ⌊p⌋₊) (w : Fin (j.val + 1) → Fin n) (I : Segment T)
    (hu : u ≤ I.val.1) (hv : I.val.2 ≤ v) :
    ENNReal.ofReal |X j w I - Y j w I| ^ (1 / ((j.val : ℝ) + 1)) ≤ localEDist u v X Y := by
  let a : TestOn n p T u v :=
    ⟨⟨j, w, 1, ⟨fun _ => I, fun b c h => (not_lt_of_ge (Subsingleton.elim b c).ge h).elim⟩⟩,
      fun _ => ⟨hu, hv⟩⟩
  refine le_trans (le_of_eq ?_) (le_iSup (fun b : TestOn n p T u v => testDist b.1 X Y) a)
  rw [testDist_formula hp]
  simp only [a, Fin.sum_univ_one]
  rw [← ENNReal.ofReal_rpow_of_nonneg (p := exponent j) (abs_nonneg _)
    (zero_le_one.trans (exponent_one_le hp j)), ← ENNReal.rpow_mul]
  congr 1
  unfold exponent
  have hk : (j.val : ℝ) + 1 ≠ 0 := by positivity
  have hn : p ≠ 0 := by linarith
  field_simp

def locDist (u v : ℝ) (X Y : Increments n p T) : ℝ :=
  (localEDist u v X Y).toReal

lemma locDist_nonneg (u v : ℝ) (X Y : Increments n p T) : 0 ≤ locDist u v X Y :=
  ENNReal.toReal_nonneg

lemma localEDist_ne_top_of_var {X Y : Increments n p T}
    (hX : variationEDist X 0 ≠ ⊤) (hY : variationEDist Y 0 ≠ ⊤) (hp : 1 ≤ p) (u v : ℝ) :
    localEDist u v X Y ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (localEDist_le_variationEDist u v X Y)
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hX, ?_⟩) (variationEDist_triangle hp X 0 Y)
  rw [variationEDist_comm hp]; exact hY

lemma ofReal_locDist (hp : 1 ≤ p) {X Y : Increments n p T}
    (hX : variationEDist X 0 ≠ ⊤) (hY : variationEDist Y 0 ≠ ⊤) (u v : ℝ) :
    ENNReal.ofReal (locDist u v X Y) = localEDist u v X Y :=
  ENNReal.ofReal_toReal (localEDist_ne_top_of_var hX hY hp u v)

lemma locDist_zero_T_geometric (hp : 1 ≤ p) (hT : 0 < T) (X Y : Geometric n p T) :
    locDist 0 T X.val Y.val =
      @dist (Geometric n p T) (geometricMetric n p T hp hT).toDist X Y := by
  simp [locDist, localEDist_zero_T, geometricMetric_dist]

lemma locDist_self (hp : 1 ≤ p) (u v : ℝ) (X : Increments n p T) :
    locDist u v X X = 0 := by
  simp [locDist, localEDist_self hp]

lemma locDist_comm (hp : 1 ≤ p) (u v : ℝ) (X Y : Increments n p T) :
    locDist u v X Y = locDist u v Y X := by
  simp [locDist, localEDist_comm hp]

lemma locDist_mono (hp : 1 ≤ p) {X Y : Increments n p T}
    (hX : variationEDist X 0 ≠ ⊤) (hY : variationEDist Y 0 ≠ ⊤)
    {u₁ v₁ u₂ v₂ : ℝ} (hu : u₂ ≤ u₁) (hv : v₁ ≤ v₂) :
    locDist u₁ v₁ X Y ≤ locDist u₂ v₂ X Y :=
  ENNReal.toReal_mono (localEDist_ne_top_of_var hX hY hp u₂ v₂) (localEDist_mono hu hv X Y)

lemma locDist_triangle (hp : 1 ≤ p) {X Y Z : Increments n p T}
    (hX : variationEDist X 0 ≠ ⊤) (hY : variationEDist Y 0 ≠ ⊤) (hZ : variationEDist Z 0 ≠ ⊤)
    (u v : ℝ) :
    locDist u v X Z ≤ locDist u v X Y + locDist u v Y Z := by
  have h1 := localEDist_ne_top_of_var hX hY hp u v
  have h2 := localEDist_ne_top_of_var hY hZ hp u v
  calc locDist u v X Z
      ≤ (localEDist u v X Y + localEDist u v Y Z).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, h2⟩) (localEDist_triangle hp u v X Y Z)
    _ = locDist u v X Y + locDist u v Y Z := ENNReal.toReal_add h1 h2

lemma localEDist_le_of_sum_le (hp : 1 ≤ p) (u v : ℝ) (X Y : Increments n p T) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ a : TestOn n p T u v, (∑ i : Fin a.1.2.2.1,
      |X a.1.1 a.1.2.1 (a.1.2.2.2.val i) - Y a.1.1 a.1.2.1 (a.1.2.2.2.val i)| ^ exponent a.1.1) ≤ R ^ p) :
    localEDist u v X Y ≤ ENNReal.ofReal R := by
  have hle : localEDist u v X Y ≤ ENNReal.ofReal (R ^ p) ^ (1 / p) :=
    (localEDist_le hp u v X Y (Real.rpow_nonneg hR p)).2 h
  have hEq : ENNReal.ofReal (R ^ p) ^ (1 / p) = ENNReal.ofReal R := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hR p) (by positivity),
      ← Real.rpow_mul hR, mul_one_div_cancel (by linarith : p ≠ 0), Real.rpow_one]
  exact hle.trans_eq hEq

lemma locDist_le_of_sum_le (hp : 1 ≤ p) (u v : ℝ) (X Y : Increments n p T) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ a : TestOn n p T u v, (∑ i : Fin a.1.2.2.1,
      |X a.1.1 a.1.2.1 (a.1.2.2.2.val i) - Y a.1.1 a.1.2.1 (a.1.2.2.2.val i)| ^ exponent a.1.1) ≤ R ^ p) :
    locDist u v X Y ≤ R :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top (localEDist_le_of_sum_le hp u v X Y hR h)).trans_eq
    (ENNReal.toReal_ofReal hR)

lemma sum_le_locDist_rpow (hp : 1 ≤ p) {X Y : Increments n p T}
    (hX : variationEDist X 0 ≠ ⊤) (hY : variationEDist Y 0 ≠ ⊤)
    (u v : ℝ) (a : TestOn n p T u v) :
    (∑ i : Fin a.1.2.2.1,
      |X a.1.1 a.1.2.1 (a.1.2.2.2.val i) - Y a.1.1 a.1.2.1 (a.1.2.2.2.val i)| ^ exponent a.1.1) ≤
      (locDist u v X Y) ^ p := by
  have hle : localEDist u v X Y ≤ ENNReal.ofReal ((locDist u v X Y) ^ p) ^ (1 / p) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (locDist_nonneg u v X Y) p) (by positivity),
      ← Real.rpow_mul (locDist_nonneg u v X Y), mul_one_div_cancel (by linarith : p ≠ 0),
      Real.rpow_one, ofReal_locDist hp hX hY]
  exact (localEDist_le hp u v X Y (Real.rpow_nonneg (locDist_nonneg u v X Y) p)).1 hle a

lemma incTAlg_sub_le_locDist (hp : 1 ≤ p) {X Y : Increments n p T}
    (hX : variationEDist X 0 ≠ ⊤) (hY : variationEDist Y 0 ≠ ⊤)
    {u a b v : ℝ} (hu : 0 ≤ u) (hua : u ≤ a) (hab : a ≤ b) (hbv : b ≤ v) (hv : v ≤ T)
    (w : List (Fin n)) (hw1 : 1 ≤ w.length) (hw2 : w.length ≤ ⌊p⌋₊) :
    |incTAlg X a b w - incTAlg Y a b w| ≤ (locDist u v X Y) ^ w.length := by
  have hw0 : w ≠ [] := by intro h; subst h; simp at hw1
  rcases hab.eq_or_lt with rfl | hlt
  · simp [incTAlg_self]
    exact pow_nonneg (locDist_nonneg u v X Y) _
  · have hseg : 0 ≤ a ∧ a < b ∧ b ≤ T := ⟨hu.trans hua, hlt, hbv.trans hv⟩
    have hlen : w.length - 1 < ⌊p⌋₊ := by omega
    have hk : w.length = (w.length - 1) + 1 := by omega
    simp only [incTAlg, dif_neg hw0, dif_pos hseg, dif_pos hlen]
    let j : Fin ⌊p⌋₊ := ⟨w.length - 1, hlen⟩
    have hev := localEDist_eval_le hp X Y j (listToFin w hk) ⟨(a, b), hseg⟩ hua hbv
    rw [← ofReal_locDist hp hX hY u v] at hev
    have hpos : 0 < ((j.val : ℝ) + 1) := by positivity
    have hev' := ENNReal.rpow_le_rpow hev hpos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hpos.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (locDist_nonneg u v X Y) hpos.le,
      ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (locDist_nonneg u v X Y) _)] at hev'
    have hkeq : (j.val : ℝ) + 1 = (w.length : ℝ) := by
      simp [j]; exact_mod_cast hk.symm
    rw [hkeq, Real.rpow_natCast] at hev'
    exact hev'

lemma variationEDist_zero_self (hp : 1 ≤ p) :
    variationEDist (0 : Increments n p T) 0 ≠ ⊤ := by
  rw [variationEDist_self hp]; exact ENNReal.zero_ne_top

lemma incTAlg_abs_le_of_bound (hp : 1 ≤ p) {X : Increments n p T} (hX : variationEDist X 0 ≠ ⊤)
    {u a b v M : ℝ} (hu : 0 ≤ u) (hua : u ≤ a) (hab : a ≤ b) (hbv : b ≤ v) (hv : v ≤ T)
    (hM1 : 1 ≤ M) (hXM : locDist u v X 0 ≤ M)
    (w : List (Fin n)) (hw2 : w.length ≤ ⌊p⌋₊) :
    |incTAlg X a b w| ≤ M ^ w.length := by
  by_cases hw0 : w = []
  · subst hw0; simp [incTAlg_nil]
  · have hw1 : 1 ≤ w.length := Nat.one_le_iff_ne_zero.mpr (List.length_pos_iff.mpr hw0).ne'
    have h0 : incTAlg (0 : Increments n p T) a b w = 0 := by
      simp only [incTAlg, dif_neg hw0]
      split_ifs <;> rfl
    have hsub := incTAlg_sub_le_locDist hp hX (variationEDist_zero_self hp) hu hua hab hbv hv w hw1 hw2
    rw [h0, sub_zero] at hsub
    exact hsub.trans (pow_le_pow_left₀ (locDist_nonneg u v X 0) hXM _)



lemma sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) {q : ℝ}
    (hq : 1 ≤ q) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ q ≤ (∑ i ∈ s, f i) ^ q := by
  set S := ∑ i ∈ s, f i
  have hS : 0 ≤ S := Finset.sum_nonneg hf
  rcases hS.eq_or_lt with hS0 | hSpos
  · have hall : ∀ i ∈ s, f i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hf).mp hS0.symm
    rw [← hS0, Real.zero_rpow (by linarith)]
    refine le_of_eq (Finset.sum_eq_zero fun i hi => ?_)
    rw [hall i hi, Real.zero_rpow (by linarith)]
  · calc ∑ i ∈ s, (f i) ^ q
        = ∑ i ∈ s, S ^ q * (f i / S) ^ q := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [← Real.mul_rpow hS (div_nonneg (hf i hi) hS), mul_div_cancel₀ _ hSpos.ne']
      _ ≤ ∑ i ∈ s, S ^ q * (f i / S) := by
          refine Finset.sum_le_sum fun i hi => ?_
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hS q)
          rcases (hf i hi).eq_or_lt with h0 | hpos
          · rw [← h0, zero_div, Real.zero_rpow (by linarith)]
          · have hle1 : f i / S ≤ 1 := (div_le_one hSpos).mpr
              (Finset.single_le_sum hf hi)
            simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hpos hSpos) hle1 hq
      _ = S ^ q := by
          rw [← Finset.mul_sum, ← Finset.sum_div, div_self hSpos.ne', mul_one]

lemma sum_pathVar1_disjoint {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i))
    {u v : ℝ} (m : ℕ) (I : Fin m → Segment T)
    (hdisj : ∀ a b, a < b → (I a).val.2 ≤ (I b).val.1)
    (hu : ∀ i, u ≤ (I i).val.1) (hv : ∀ i, (I i).val.2 ≤ v) (huv : u ≤ v) :
    ∑ i : Fin m, pathVar1 x (I i).val.1 (I i).val.2 ≤ pathVar1 x u v := by
  have hc : Continuous (fun r => ∑ j : Fin n, |deriv (x j) r|) :=
    continuous_finset_sum _ fun j _ => ((hx j).continuous_deriv (by simp)).abs
  have hnn : ∀ a b : ℝ, a ≤ b → 0 ≤ pathVar1 x a b := fun a b h => pathVar1_nonneg hx h
  have hadd : ∀ a b c : ℝ, a ≤ b → b ≤ c → pathVar1 x a b + pathVar1 x b c = pathVar1 x a c := by
    intro a b c hab hbc
    unfold pathVar1
    exact intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a b) (hc.intervalIntegrable b c)
  induction m generalizing u with
  | zero => simp [hnn u v huv]
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have h01 : u ≤ (I 0).val.1 := hu 0
    have h12 : (I 0).val.1 ≤ (I 0).val.2 := (I 0).property.2.1.le
    have h2v : (I 0).val.2 ≤ v := hv 0
    have htail := ih (u := (I 0).val.2) (fun i => I i.succ)
      (fun a b h => hdisj _ _ (Fin.succ_lt_succ_iff.2 h))
      (fun i => hdisj 0 i.succ (Fin.succ_pos i))
      (fun i => hv i.succ) h2v
    have hsplit1 := hadd u (I 0).val.1 (I 0).val.2 h01 h12
    have hsplit2 := hadd u (I 0).val.2 v (h01.trans h12) h2v
    have hpos0 := hnn u (I 0).val.1 h01
    linarith

lemma locDist_lift_le_pathVar1 (hp : 1 ≤ p) {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i))
    {u v : ℝ} (huv : u ≤ v) :
    locDist u v (lift p T x) 0 ≤ pathVar1 x u v := by
  refine locDist_le_of_sum_le hp u v (lift p T x) 0 (pathVar1_nonneg hx huv) fun a => ?_
  let j := a.1.1
  let w := a.1.2.1
  let m := a.1.2.2.1
  let I := a.1.2.2.2.val
  calc ∑ i : Fin m, |lift p T x j w (I i) - (0 : Increments n p T) j w (I i)| ^ exponent j
      ≤ ∑ i : Fin m, (pathVar1 x (I i).val.1 (I i).val.2) ^ p := by
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [Pi.zero_apply, sub_zero, lift]
        rw [coord_eq_lcoord]
        have hlen := (I i).property.2.1.le
        have habs := lcoord_abs_le_pathVar1 hx hlen (List.ofFn w) (I i).val.2 hlen le_rfl
        simp only [List.length_ofFn] at habs
        have hq0 : 0 ≤ exponent j := zero_le_one.trans (exponent_one_le hp j)
        calc |lcoord x (I i).val.1 (List.ofFn w) (I i).val.2| ^ exponent j
            ≤ ((pathVar1 x (I i).val.1 (I i).val.2) ^ (j.val + 1)) ^ exponent j :=
              Real.rpow_le_rpow (abs_nonneg _) habs hq0
          _ = (pathVar1 x (I i).val.1 (I i).val.2) ^ p := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (pathVar1_nonneg hx hlen)]
              congr 1
              unfold exponent
              have hk : (j.val : ℝ) + 1 ≠ 0 := by positivity
              push_cast; field_simp
    _ ≤ (∑ i : Fin m, pathVar1 x (I i).val.1 (I i).val.2) ^ p :=
        sum_rpow_le_rpow_sum Finset.univ _ hp fun i _ => pathVar1_nonneg hx (I i).property.2.1.le
    _ ≤ (pathVar1 x u v) ^ p :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => pathVar1_nonneg hx (I i).property.2.1.le)
          (sum_pathVar1_disjoint hx m I a.1.2.2.2.property (fun i => (a.2 i).1) (fun i => (a.2 i).2) huv)
          (by linarith)

lemma pathVar1_le_bound {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i))
    {u v C : ℝ} (huv : u ≤ v) (hC : 0 ≤ C)
    (hder : ∀ i t, t ∈ Set.Icc u v → |deriv (x i) t| ≤ C) :
    pathVar1 x u v ≤ (n : ℝ) * C * (v - u) := by
  unfold pathVar1
  have hc : Continuous (fun r => ∑ i : Fin n, |deriv (x i) r|) :=
    continuous_finset_sum _ fun i _ => ((hx i).continuous_deriv (by simp)).abs
  have h1 : ∫ r in u..v, ∑ i : Fin n, |deriv (x i) r| ≤ ∫ _ in u..v, (n : ℝ) * C := by
    refine intervalIntegral.integral_mono_on huv (hc.intervalIntegrable u v) intervalIntegrable_const
      fun r hr => ?_
    calc ∑ i : Fin n, |deriv (x i) r|
        ≤ ∑ _ : Fin n, C := Finset.sum_le_sum fun i _ => hder i r hr
      _ = (n : ℝ) * C := by simp
  calc ∫ r in u..v, ∑ i : Fin n, |deriv (x i) r|
      ≤ ∫ _ in u..v, (n : ℝ) * C := h1
    _ = (n : ℝ) * C * (v - u) := by simp; ring

lemma geometric_local_small (hp : 1 ≤ p) (hT : 0 < T) (X : Geometric n p T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ T → v - u < η →
      locDist u v X.val 0 < ε := by
  obtain ⟨_, ⟨x, hx, rfl⟩, happrox⟩ := (geometric_approx hp X.val).1 X.property
    (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.2 (by linarith))
  have hcont : Continuous (fun t : ℝ => fun i : Fin n => deriv (x i) t) :=
    continuous_pi fun i => (hx i).continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) T) hcont.continuousOn
  let C' : ℝ := max 1 ((n : ℝ) * max 0 C)
  have hC' : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨(ε / 2) / C', div_pos (by linarith) hC', fun u v hu huv hv hlen => ?_⟩
  have hX0 := geometric_finite hp hT X
  have hL0 := smooth_finite hp hT (lift p T x) ⟨x, hx, rfl⟩
  have hZ0 := variationEDist_zero_self (n := n) (T := T) hp
  calc locDist u v X.val 0
      ≤ locDist u v X.val (lift p T x) + locDist u v (lift p T x) 0 :=
        locDist_triangle hp hX0 hL0 hZ0 u v
    _ < ε / 2 + ε / 2 := by
        apply add_lt_add_of_lt_of_le
        · have hle := (localEDist_le_variationEDist u v X.val (lift p T x)).trans_lt happrox
          exact (ENNReal.toReal_lt_toReal (localEDist_ne_top_of_var hX0 hL0 hp u v) ENNReal.ofReal_ne_top).2 hle
            |>.trans_le (le_of_eq (ENNReal.toReal_ofReal (by linarith)))
        · refine (locDist_lift_le_pathVar1 hp hx huv).trans ?_
          have hder : ∀ i t, t ∈ Set.Icc u v → |deriv (x i) t| ≤ max 0 C := by
            intro i t ht
            refine le_max_of_le_right ?_
            simpa [Real.norm_eq_abs] using
              (norm_le_pi_norm (fun j => deriv (x j) t) i).trans (hC t ⟨hu.trans ht.1, ht.2.trans hv⟩)
          calc pathVar1 x u v
              ≤ (n : ℝ) * max 0 C * (v - u) := pathVar1_le_bound hx huv (le_max_left 0 C) hder
            _ ≤ C' * (v - u) := mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.2 huv)
            _ ≤ C' * ((ε / 2) / C') := mul_le_mul_of_nonneg_left hlen.le hC'.le
            _ = ε / 2 := mul_div_cancel₀ _ hC'.ne'
    _ = ε := by ring

end ChenAndLocal

section CutSpliceAndPulses

variable {n : ℕ} {p T : ℝ}

def cutSpliceInc (X Y : Increments n p T) (c : ℝ) : Increments n p T :=
  fun j w I =>
    if I.val.2 ≤ c then Y j w I
    else if c ≤ I.val.1 then X j w I
    else tMul (incTAlg Y I.val.1 c) (incTAlg X c I.val.2) (List.ofFn w)

lemma cutSpliceInc_zero (X Y : Increments n p T) : cutSpliceInc X Y 0 = X := by
  funext j w I
  have h1 : ¬ (I.val.2 ≤ 0) := not_le.mpr (lt_of_le_of_lt I.property.1 I.property.2.1)
  simp [cutSpliceInc, h1, I.property.1]

lemma cutSpliceInc_T (X Y : Increments n p T) : cutSpliceInc X Y T = Y := by
  funext j w I
  simp [cutSpliceInc, I.property.2.2]

lemma cutSpliceInc_self (hp : 1 ≤ p) (hT : 0 < T) (X : Geometric n p T)
    {c : ℝ} (hc0 : 0 ≤ c) (hcT : c ≤ T) :
    cutSpliceInc X.val X.val c = X.val := by
  funext j w I
  unfold cutSpliceInc
  split_ifs with h1 h2
  · rfl
  · rfl
  · push_neg at h1 h2
    have hlen : (List.ofFn w).length ≤ ⌊p⌋₊ := by simp [Nat.succ_le_of_lt j.isLt]
    rw [← geometric_chen hp hT X I.property.1 h2.le h1.le I.property.2.2 (List.ofFn w) hlen,
      incTAlg_ofFn]

lemma sum_subpartition_le (hp : 1 ≤ p) {X Y : Increments n p T}
    (hX : variationEDist X 0 ≠ ⊤) (hY : variationEDist Y 0 ≠ ⊤)
    {u v : ℝ} (j : Fin ⌊p⌋₊) (w : Fin (j.val + 1) → Fin n)
    {m : ℕ} (I : Fin m → Segment T)
    (hdisj : ∀ a b, a < b → (I a).val.2 ≤ (I b).val.1)
    (S : Finset (Fin m))
    (hS : ∀ r ∈ S, u ≤ (I r).val.1 ∧ (I r).val.2 ≤ v) :
    ∑ r ∈ S, |X j w (I r) - Y j w (I r)| ^ exponent j ≤ (locDist u v X Y) ^ p := by
  let e := S.orderEmbOfFin rfl
  let a : TestOn n p T u v :=
    ⟨⟨j, w, S.card, ⟨fun s => I (e s), fun s₁ s₂ h => hdisj _ _ (e.strictMono h)⟩⟩,
      fun s => hS (e s) (S.orderEmbOfFin_mem rfl s)⟩
  have hbound := sum_le_locDist_rpow hp hX hY u v a
  have hsum_eq : ∑ r ∈ S, |X j w (I r) - Y j w (I r)| ^ exponent j =
      ∑ s : Fin S.card, |X j w (I (e s)) - Y j w (I (e s))| ^ exponent j := by
    rw [← Finset.sum_coe_sort S]
    refine Fintype.sum_equiv (S.orderIsoOfFin rfl).symm.toEquiv _ _ fun x => ?_
    have hx_eq : e ((S.orderIsoOfFin rfl).symm x) = x.1 :=
      congr_arg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply x)
    change |X j w (I x.1) - Y j w (I x.1)| ^ exponent j =
      |X j w (I (e ((S.orderIsoOfFin rfl).symm x))) - Y j w (I (e ((S.orderIsoOfFin rfl).symm x)))| ^ exponent j
    rw [hx_eq]
  rw [hsum_eq]
  exact hbound

theorem cutSplice_localEDist_le (hp2 : 2 ≤ p) {X₁ X₂ Y₁ Y₂ : Increments n p T}
    (hX₁ : variationEDist X₁ 0 ≠ ⊤) (hX₂ : variationEDist X₂ 0 ≠ ⊤)
    (hY₁ : variationEDist Y₁ 0 ≠ ⊤) (hY₂ : variationEDist Y₂ 0 ≠ ⊤)
    {u₀ c v₀ : ℝ} (hu₀ : 0 ≤ u₀) (huc : u₀ ≤ c) (hcv : c ≤ v₀) (hv₀ : v₀ ≤ T) :
    let dY := locDist u₀ c Y₁ Y₂
    let dX := locDist c v₀ X₁ X₂
    let δ := dX + dY
    let M := 1 + locDist 0 T X₁ 0 + locDist 0 T X₂ 0 + locDist 0 T Y₁ 0 + locDist 0 T Y₂ 0
    localEDist u₀ v₀ (cutSpliceInc X₁ Y₁ c) (cutSpliceInc X₂ Y₂ c) ≤
      ENNReal.ofReal ((3 * ((⌊p⌋₊ : ℝ) + 1)) * (M + δ) * (δ / (M + δ)) ^ (1 / (⌊p⌋₊ : ℝ))) := by
  have hp : 1 ≤ p := by linarith
  have hN2 : 2 ≤ ⌊p⌋₊ := Nat.le_floor hp2
  have hNpos : (0 : ℝ) < ⌊p⌋₊ := by exact_mod_cast (show 0 < ⌊p⌋₊ by omega)
  intro dY dX δ M
  have hdY : 0 ≤ dY := locDist_nonneg u₀ c Y₁ Y₂
  have hdX : 0 ≤ dX := locDist_nonneg c v₀ X₁ X₂
  have hδ : 0 ≤ δ := add_nonneg hdX hdY
  have hM1 : 1 ≤ M := by
    dsimp [M]
    linarith [locDist_nonneg 0 T X₁ 0, locDist_nonneg 0 T X₂ 0,
      locDist_nonneg 0 T Y₁ 0, locDist_nonneg 0 T Y₂ 0]
  have hMδ_pos : 0 < M + δ := by linarith
  set u := δ / (M + δ)
  have hu_nn : 0 ≤ u := div_nonneg hδ hMδ_pos.le
  have hu_le1 : u ≤ 1 := (div_le_one hMδ_pos).mpr (by linarith)
  set R := (M + δ) * u ^ (1 / (⌊p⌋₊ : ℝ))
  have hR_nn : 0 ≤ R := mul_nonneg hMδ_pos.le (Real.rpow_nonneg hu_nn _)
  set K := 3 * ((⌊p⌋₊ : ℝ) + 1)
  have hN1_r : (1 : ℝ) ≤ (⌊p⌋₊ : ℝ) := by exact_mod_cast (show 1 ≤ ⌊p⌋₊ by omega)
  have hK1 : 1 ≤ K := by dsimp [K]; linarith
  have hδ_le_R : δ ≤ R := by
    rcases hδ.eq_or_lt with h0 | hpos
    · rw [← h0]; exact hR_nn
    · have hu_pos : 0 < u := div_pos hpos hMδ_pos
      have hexp : 1 / (⌊p⌋₊ : ℝ) ≤ 1 := div_le_one_of_le₀ hN1_r hNpos.le
      calc δ = (M + δ) * u ^ (1 : ℝ) := by rw [Real.rpow_one]; dsimp [u]; field_simp
        _ ≤ (M + δ) * u ^ (1 / (⌊p⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hu_pos hu_le1 hexp) hMδ_pos.le
  refine localEDist_le_of_sum_le hp u₀ v₀ _ _ (by positivity) fun a => ?_
  let j := a.1.1
  let w := a.1.2.1
  let m := a.1.2.2.1
  let I := a.1.2.2.2.val
  let q := exponent j
  have hq1 : 1 ≤ q := exponent_one_le hp j
  have hq_le_p : q ≤ p := by
    dsimp [q, exponent]
    have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
    exact div_le_self (by linarith) (by linarith)
  let SL : Finset (Fin m) := Finset.univ.filter (fun r => (I r).val.2 ≤ c)
  let SR : Finset (Fin m) := Finset.univ.filter (fun r => c ≤ (I r).val.1)
  let SM : Finset (Fin m) := Finset.univ.filter (fun r => (I r).val.1 < c ∧ c < (I r).val.2)
  let f : Fin m → ℝ := fun r =>
    |cutSpliceInc X₁ Y₁ c j w (I r) - cutSpliceInc X₂ Y₂ c j w (I r)| ^ q
  have hf_nn : ∀ r, 0 ≤ f r := fun r => Real.rpow_nonneg (abs_nonneg _) _
  have hsplit_sum : ∑ r : Fin m, f r ≤ ∑ r ∈ SL, f r + ∑ r ∈ SR, f r + ∑ r ∈ SM, f r := by
    have hunion : ∀ (s₁ s₂ : Finset (Fin m)), ∑ r ∈ s₁ ∪ s₂, f r ≤ ∑ r ∈ s₁, f r + ∑ r ∈ s₂, f r := by
      intro s₁ s₂
      rw [← Finset.sum_sdiff (Finset.subset_union_left (s₁ := s₁) (s₂ := s₂))]
      have hsub : (s₁ ∪ s₂) \ s₁ ⊆ s₂ := fun x hx => by
        simp only [Finset.mem_sdiff, Finset.mem_union] at hx
        exact hx.1.resolve_left hx.2
      linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => hf_nn r)]
    have hcov : Finset.univ ⊆ SL ∪ SR ∪ SM := by
      intro r _
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, SL, SR, SM]
      by_cases h1 : (I r).val.2 ≤ c
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : c ≤ (I r).val.1
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨not_le.mp h2, not_le.mp h1⟩
    calc ∑ r ∈ Finset.univ, f r
        ≤ ∑ r ∈ SL ∪ SR ∪ SM, f r := Finset.sum_le_sum_of_subset_of_nonneg hcov (fun r _ _ => hf_nn r)
      _ ≤ ∑ r ∈ SL ∪ SR, f r + ∑ r ∈ SM, f r := hunion _ _
      _ ≤ ∑ r ∈ SL, f r + ∑ r ∈ SR, f r + ∑ r ∈ SM, f r :=
          add_le_add (hunion _ _) le_rfl
  have hSL : ∑ r ∈ SL, f r ≤ R ^ p := by
    have heq : ∑ r ∈ SL, f r = ∑ r ∈ SL, |Y₁ j w (I r) - Y₂ j w (I r)| ^ q := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrc : (I r).val.2 ≤ c := (Finset.mem_filter.mp hr).2
      simp [f, cutSpliceInc, hrc, q]
    rw [heq]
    refine (sum_subpartition_le hp hY₁ hY₂ j w I a.1.2.2.2.property SL
      (fun r hr => ⟨(a.2 r).1, (Finset.mem_filter.mp hr).2⟩)).trans ?_
    exact Real.rpow_le_rpow hdY ((le_add_of_nonneg_left hdX).trans hδ_le_R) (by linarith)
  have hSR : ∑ r ∈ SR, f r ≤ R ^ p := by
    have heq : ∑ r ∈ SR, f r = ∑ r ∈ SR, |X₁ j w (I r) - X₂ j w (I r)| ^ q := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrc : c ≤ (I r).val.1 := (Finset.mem_filter.mp hr).2
      have hn1 : ¬ ((I r).val.2 ≤ c) := not_le.mpr (lt_of_le_of_lt hrc (I r).property.2.1)
      simp [f, cutSpliceInc, hn1, hrc, q]
    rw [heq]
    refine (sum_subpartition_le hp hX₁ hX₂ j w I a.1.2.2.2.property SR
      (fun r hr => ⟨(Finset.mem_filter.mp hr).2, (a.2 r).2⟩)).trans ?_
    exact Real.rpow_le_rpow hdX ((le_add_of_nonneg_right hdY).trans hδ_le_R) (by linarith)
  have hSM_card : SM.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ => ?_
    have h1 := (Finset.mem_filter.mp hr₁).2
    have h2 := (Finset.mem_filter.mp hr₂).2
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · linarith [a.1.2.2.2.property r₁ r₂ hlt]
    · rfl
    · linarith [a.1.2.2.2.property r₂ r₁ hgt]
  have hSM_term : ∀ r ∈ SM, f r ≤ (2 * ((⌊p⌋₊ : ℝ) + 1)) ^ p * R ^ p := by
    intro r hr
    have hrc := (Finset.mem_filter.mp hr).2
    have hn1 : ¬ ((I r).val.2 ≤ c) := not_le.mpr hrc.2
    have hn2 : ¬ (c ≤ (I r).val.1) := not_le.mpr hrc.1
    let wl := List.ofFn w
    let k := j.val + 1
    have hwl : wl.length = k := List.length_ofFn
    have hk_le_N : k ≤ ⌊p⌋₊ := j.isLt
    have hZ0 := variationEDist_zero_self (n := n) (T := T) hp
    have hX1M : locDist 0 T X₁ 0 ≤ M := by dsimp [M]; linarith [locDist_nonneg 0 T X₂ 0, locDist_nonneg 0 T Y₁ 0, locDist_nonneg 0 T Y₂ 0]
    have hY2M : locDist 0 T Y₂ 0 ≤ M := by dsimp [M]; linarith [locDist_nonneg 0 T X₁ 0, locDist_nonneg 0 T X₂ 0, locDist_nonneg 0 T Y₁ 0]
    have hterm_diff : |cutSpliceInc X₁ Y₁ c j w (I r) - cutSpliceInc X₂ Y₂ c j w (I r)| ≤
        (2 * ((⌊p⌋₊ : ℝ) + 1)) * (δ * (M + δ) ^ (k - 1)) := by
      simp only [cutSpliceInc, if_neg hn1, if_neg hn2, tMul]
      have hrewrite :
          (∑ i ∈ Finset.range (wl.length + 1), incTAlg Y₁ (I r).val.1 c (wl.take i) * incTAlg X₁ c (I r).val.2 (wl.drop i)) -
          (∑ i ∈ Finset.range (wl.length + 1), incTAlg Y₂ (I r).val.1 c (wl.take i) * incTAlg X₂ c (I r).val.2 (wl.drop i)) =
          ∑ i ∈ Finset.range (k + 1),
            ((incTAlg Y₁ (I r).val.1 c (wl.take i) - incTAlg Y₂ (I r).val.1 c (wl.take i)) * incTAlg X₁ c (I r).val.2 (wl.drop i) +
             incTAlg Y₂ (I r).val.1 c (wl.take i) * (incTAlg X₁ c (I r).val.2 (wl.drop i) - incTAlg X₂ c (I r).val.2 (wl.drop i))) := by
        rw [hwl, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      change |(∑ i ∈ Finset.range (wl.length + 1), incTAlg Y₁ (I r).val.1 c (wl.take i) * incTAlg X₁ c (I r).val.2 (wl.drop i)) -
              (∑ i ∈ Finset.range (wl.length + 1), incTAlg Y₂ (I r).val.1 c (wl.take i) * incTAlg X₂ c (I r).val.2 (wl.drop i))| ≤ _
      rw [hrewrite]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i ∈ Finset.range (k + 1),
            |(incTAlg Y₁ (I r).val.1 c (wl.take i) - incTAlg Y₂ (I r).val.1 c (wl.take i)) * incTAlg X₁ c (I r).val.2 (wl.drop i) +
             incTAlg Y₂ (I r).val.1 c (wl.take i) * (incTAlg X₁ c (I r).val.2 (wl.drop i) - incTAlg X₂ c (I r).val.2 (wl.drop i))|
          ≤ ∑ _ ∈ Finset.range (k + 1), 2 * (δ * (M + δ) ^ (k - 1)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have htk_len : (wl.take i).length = i := by simp [hwl, hi_le]
            have hdk_len : (wl.drop i).length = k - i := by simp [hwl]
            have hp1 : |(incTAlg Y₁ (I r).val.1 c (wl.take i) - incTAlg Y₂ (I r).val.1 c (wl.take i)) *
                incTAlg X₁ c (I r).val.2 (wl.drop i)| ≤ δ * (M + δ) ^ (k - 1) := by
              rw [abs_mul]
              by_cases hi0 : i = 0
              · subst hi0; simp [incTAlg_nil]; positivity
              · have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
                have hY_sub := incTAlg_sub_le_locDist hp hY₁ hY₂ hu₀ (a.2 r).1 hrc.1.le le_rfl (hcv.trans hv₀)
                  (wl.take i) (by omega) (by omega)
                have hX_bd := incTAlg_abs_le_of_bound hp hX₁ (le_refl (0 : ℝ)) (hu₀.trans (huc.trans le_rfl))
                  hrc.2.le (I r).property.2.2 le_rfl hM1 hX1M (wl.drop i) (by omega)
                rw [htk_len] at hY_sub
                rw [hdk_len] at hX_bd
                calc |incTAlg Y₁ (I r).val.1 c (wl.take i) - incTAlg Y₂ (I r).val.1 c (wl.take i)| *
                      |incTAlg X₁ c (I r).val.2 (wl.drop i)|
                    ≤ dY ^ i * M ^ (k - i) :=
                      mul_le_mul hY_sub hX_bd (abs_nonneg _) (pow_nonneg hdY _)
                  _ ≤ δ ^ i * (M + δ) ^ (k - i) :=
                      mul_le_mul (pow_le_pow_left₀ hdY (le_add_of_nonneg_left hdX) _)
                        (pow_le_pow_left₀ (by linarith) (le_add_of_nonneg_right hδ) _)
                        (pow_nonneg (by linarith) _) (pow_nonneg hδ _)
                  _ = δ * (δ ^ (i - 1) * (M + δ) ^ (k - i)) := by
                      have hpow : δ ^ i = δ * δ ^ (i - 1) := by
                        cases i with | zero => omega | succ i' => simp [pow_succ']
                      rw [hpow, mul_assoc]
                  _ ≤ δ * ((M + δ) ^ (i - 1) * (M + δ) ^ (k - i)) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ (le_add_of_nonneg_left (by linarith)) _)
                          (pow_nonneg hMδ_pos.le _)) hδ
                  _ = δ * (M + δ) ^ (k - 1) := by
                      rw [← pow_add]; congr 2; omega
            have hp2' : |incTAlg Y₂ (I r).val.1 c (wl.take i) *
                (incTAlg X₁ c (I r).val.2 (wl.drop i) - incTAlg X₂ c (I r).val.2 (wl.drop i))| ≤
                δ * (M + δ) ^ (k - 1) := by
              rw [abs_mul]
              by_cases hik : i = k
              · have hdnil : wl.drop i = [] := List.drop_eq_nil_iff.mpr (by omega)
                rw [hdnil]; simp [incTAlg_nil]; positivity
              · have hdk1 : 1 ≤ k - i := by omega
                have hY_bd := incTAlg_abs_le_of_bound hp hY₂ (le_refl (0 : ℝ)) (I r).property.1
                  hrc.1.le (hcv.trans hv₀) le_rfl hM1 hY2M (wl.take i) (by omega)
                have hX_sub := incTAlg_sub_le_locDist hp hX₁ hX₂ (hu₀.trans huc) le_rfl hrc.2.le (a.2 r).2 hv₀
                  (wl.drop i) (by omega) (by omega)
                rw [htk_len] at hY_bd
                rw [hdk_len] at hX_sub
                calc |incTAlg Y₂ (I r).val.1 c (wl.take i)| *
                      |incTAlg X₁ c (I r).val.2 (wl.drop i) - incTAlg X₂ c (I r).val.2 (wl.drop i)|
                    ≤ M ^ i * dX ^ (k - i) :=
                      mul_le_mul hY_bd hX_sub (abs_nonneg _) (pow_nonneg (by linarith) _)
                  _ ≤ (M + δ) ^ i * δ ^ (k - i) :=
                      mul_le_mul (pow_le_pow_left₀ (by linarith) (le_add_of_nonneg_right hδ) _)
                        (pow_le_pow_left₀ hdX (le_add_of_nonneg_right hdY) _)
                        (pow_nonneg hdX _) (pow_nonneg hMδ_pos.le _)
                  _ = δ * ((M + δ) ^ i * δ ^ (k - i - 1)) := by
                      have hpow : δ ^ (k - i) = δ * δ ^ (k - i - 1) := by
                        rcases Nat.exists_eq_succ_of_ne_zero (show k - i ≠ 0 by omega) with ⟨l, hl⟩
                        rw [hl]; simp [pow_succ']
                      rw [hpow]; ring
                  _ ≤ δ * ((M + δ) ^ i * (M + δ) ^ (k - i - 1)) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ (le_add_of_nonneg_left (by linarith)) _)
                          (pow_nonneg hMδ_pos.le _)) hδ
                  _ = δ * (M + δ) ^ (k - 1) := by
                      rw [← pow_add]; congr 2; omega
            exact (abs_add_le _ _).trans (by linarith)
        _ = ((k : ℝ) + 1) * (2 * (δ * (M + δ) ^ (k - 1))) := by simp
        _ ≤ (2 * ((⌊p⌋₊ : ℝ) + 1)) * (δ * (M + δ) ^ (k - 1)) := by
            have hkN : (k : ℝ) ≤ (⌊p⌋₊ : ℝ) := by exact_mod_cast hk_le_N
            have hfac_nn : 0 ≤ δ * (M + δ) ^ (k - 1) := mul_nonneg hδ (pow_nonneg hMδ_pos.le _)
            nlinarith
    have hRk : δ * (M + δ) ^ (k - 1) ≤ R ^ k := by
      rcases hδ.eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul]; exact pow_nonneg hR_nn k
      · have hu_pos : 0 < u := div_pos hpos hMδ_pos
        have hkpos : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
        have hexp : (k : ℝ) / (⌊p⌋₊ : ℝ) ≤ 1 :=
          (div_le_one hNpos).mpr (by exact_mod_cast hk_le_N)
        calc δ * (M + δ) ^ (k - 1)
            = (M + δ) ^ k * u ^ (1 : ℝ) := by
              rw [Real.rpow_one]
              have hpow : (M + δ) ^ k = (M + δ) * (M + δ) ^ (k - 1) := by
                simp [k, pow_succ']
              rw [hpow]; dsimp [u]; field_simp
          _ ≤ (M + δ) ^ k * u ^ ((k : ℝ) / (⌊p⌋₊ : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hu_pos hu_le1 hexp)
                (pow_nonneg hMδ_pos.le k)
          _ = R ^ k := by
              dsimp [R]
              rw [mul_pow, ← Real.rpow_natCast (u ^ _), ← Real.rpow_mul hu_nn]
              congr 2; ring
    have hC1 : 1 ≤ 2 * ((⌊p⌋₊ : ℝ) + 1) := by linarith [hN1_r]
    calc f r
        ≤ ((2 * ((⌊p⌋₊ : ℝ) + 1)) * R ^ k) ^ q :=
          Real.rpow_le_rpow (abs_nonneg _)
            (hterm_diff.trans (mul_le_mul_of_nonneg_left hRk (by positivity))) (by linarith)
      _ = (2 * ((⌊p⌋₊ : ℝ) + 1)) ^ q * (R ^ k) ^ q :=
          Real.mul_rpow (by positivity) (pow_nonneg hR_nn k)
      _ ≤ (2 * ((⌊p⌋₊ : ℝ) + 1)) ^ p * R ^ p := by
          apply mul_le_mul (Real.rpow_le_rpow_of_exponent_le hC1 hq_le_p) _
            (Real.rpow_nonneg (pow_nonneg hR_nn k) _) (Real.rpow_nonneg (by positivity) _)
          rw [← Real.rpow_natCast R, ← Real.rpow_mul hR_nn]
          have hkq : (k : ℝ) * q = p := by
            dsimp [k, q, exponent]
            have hk0 : (j.val : ℝ) + 1 ≠ 0 := by positivity
            push_cast; field_simp
          rw [hkq]
  have hSM : ∑ r ∈ SM, f r ≤ (2 * ((⌊p⌋₊ : ℝ) + 1)) ^ p * R ^ p := by
    calc ∑ r ∈ SM, f r
        ≤ ∑ _ ∈ SM, (2 * ((⌊p⌋₊ : ℝ) + 1)) ^ p * R ^ p := Finset.sum_le_sum hSM_term
      _ = (SM.card : ℝ) * ((2 * ((⌊p⌋₊ : ℝ) + 1)) ^ p * R ^ p) := by simp
      _ ≤ 1 * ((2 * ((⌊p⌋₊ : ℝ) + 1)) ^ p * R ^ p) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hSM_card) (by positivity)
      _ = _ := one_mul _
  calc ∑ r : Fin m, f r
      ≤ R ^ p + R ^ p + (2 * ((⌊p⌋₊ : ℝ) + 1)) ^ p * R ^ p :=
        hsplit_sum.trans (add_le_add (add_le_add hSL hSR) hSM)
    _ = (2 + (2 * ((⌊p⌋₊ : ℝ) + 1)) ^ p) * R ^ p := by ring
    _ ≤ K ^ p * R ^ p := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hR_nn p)
        let A : ℝ := 2 * ((⌊p⌋₊ : ℝ) + 1)
        have hA6 : 6 ≤ A := by
          have : (2 : ℝ) ≤ (⌊p⌋₊ : ℝ) := by exact_mod_cast hN2
          dsimp [A]; linarith
        have h32 : (9 / 4 : ℝ) ≤ (3 / 2 : ℝ) ^ p := by
          calc (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
            _ ≤ (3 / 2 : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp2
        have hAp : (36 : ℝ) ≤ A ^ p := by
          calc (36 : ℝ) = (6 : ℝ) ^ (2 : ℝ) := by norm_num
            _ ≤ A ^ (2 : ℝ) := Real.rpow_le_rpow (by norm_num) hA6 (by norm_num)
            _ ≤ A ^ p := Real.rpow_le_rpow_of_exponent_le (by linarith) hp2
        have hKA : K ^ p = (3 / 2 : ℝ) ^ p * A ^ p := by
          have hK_eq : K = (3 / 2 : ℝ) * A := by dsimp [K, A]; ring
          rw [hK_eq, Real.mul_rpow (by norm_num) (by linarith)]
        change 2 + A ^ p ≤ K ^ p
        rw [hKA]
        nlinarith
    _ = (K * R) ^ p := (Real.mul_rpow (by positivity) hR_nn).symm
    _ = (K * (M + δ) * u ^ (1 / (⌊p⌋₊ : ℝ))) ^ p := by dsimp [R]; ring

lemma real_rpow_add_le {u v q : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (u + v) ^ q ≤ u ^ q + v ^ q := by
  have h := ENNReal.rpow_add_le_add_rpow (ENNReal.ofReal u) (ENNReal.ofReal v) hq0 hq1
  rw [← ENNReal.ofReal_add hu hv, ENNReal.ofReal_rpow_of_nonneg (add_nonneg hu hv) hq0,
    ENNReal.ofReal_rpow_of_nonneg hu hq0, ENNReal.ofReal_rpow_of_nonneg hv hq0,
    ← ENNReal.ofReal_add (Real.rpow_nonneg hu q) (Real.rpow_nonneg hv q)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (Real.rpow_nonneg hu q) (Real.rpow_nonneg hv q))).1 h

lemma cutSplice_edist_simplified (hp2 : 2 ≤ p) {X₁ X₂ Y₁ Y₂ : Increments n p T}
    (hX₁ : variationEDist X₁ 0 ≠ ⊤) (hX₂ : variationEDist X₂ 0 ≠ ⊤)
    (hY₁ : variationEDist Y₁ 0 ≠ ⊤) (hY₂ : variationEDist Y₂ 0 ≠ ⊤)
    {u₀ c v₀ : ℝ} (hu₀ : 0 ≤ u₀) (huc : u₀ ≤ c) (hcv : c ≤ v₀) (hv₀ : v₀ ≤ T) :
    let δ := locDist c v₀ X₁ X₂ + locDist u₀ c Y₁ Y₂
    let M := 1 + locDist 0 T X₁ 0 + locDist 0 T X₂ 0 + locDist 0 T Y₁ 0 + locDist 0 T Y₂ 0
    localEDist u₀ v₀ (cutSpliceInc X₁ Y₁ c) (cutSpliceInc X₂ Y₂ c) ≤
      ENNReal.ofReal ((3 * ((⌊p⌋₊ : ℝ) + 1)) * (M + δ) * δ ^ (1 / (⌊p⌋₊ : ℝ))) := by
  intro δ M
  have hδ : 0 ≤ δ := add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)
  have hM1 : 1 ≤ M := by
    dsimp [M]; linarith [locDist_nonneg 0 T X₁ 0, locDist_nonneg 0 T X₂ 0,
      locDist_nonneg 0 T Y₁ 0, locDist_nonneg 0 T Y₂ 0]
  have hMδ1 : 1 ≤ M + δ := by linarith
  refine (cutSplice_localEDist_le hp2 hX₁ hX₂ hY₁ hY₂ hu₀ huc hcv hv₀).trans
    (ENNReal.ofReal_le_ofReal ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.rpow_le_rpow (div_nonneg hδ (by linarith)) (div_le_self hδ hMδ1) (by positivity)

lemma cutSplice_bound_simplified (hp2 : 2 ≤ p) {X₁ X₂ Y₁ Y₂ : Increments n p T}
    (hX₁ : variationEDist X₁ 0 ≠ ⊤) (hX₂ : variationEDist X₂ 0 ≠ ⊤)
    (hY₁ : variationEDist Y₁ 0 ≠ ⊤) (hY₂ : variationEDist Y₂ 0 ≠ ⊤)
    {u₀ c v₀ : ℝ} (hu₀ : 0 ≤ u₀) (huc : u₀ ≤ c) (hcv : c ≤ v₀) (hv₀ : v₀ ≤ T) :
    let δ := locDist c v₀ X₁ X₂ + locDist u₀ c Y₁ Y₂
    let M := 1 + locDist 0 T X₁ 0 + locDist 0 T X₂ 0 + locDist 0 T Y₁ 0 + locDist 0 T Y₂ 0
    locDist u₀ v₀ (cutSpliceInc X₁ Y₁ c) (cutSpliceInc X₂ Y₂ c) ≤
      (3 * ((⌊p⌋₊ : ℝ) + 1)) * (M + δ) * δ ^ (1 / (⌊p⌋₊ : ℝ)) := by
  intro δ M
  have hδ : 0 ≤ δ := add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)
  have hM0 : 0 ≤ M := by
    dsimp [M]; linarith [locDist_nonneg 0 T X₁ 0, locDist_nonneg 0 T X₂ 0,
      locDist_nonneg 0 T Y₁ 0, locDist_nonneg 0 T Y₂ 0]
  have hB0 : 0 ≤ (3 * ((⌊p⌋₊ : ℝ) + 1)) * (M + δ) * δ ^ (1 / (⌊p⌋₊ : ℝ)) := by positivity
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (cutSplice_edist_simplified hp2 hX₁ hX₂ hY₁ hY₂ hu₀ huc hcv hv₀)).trans_eq
    (ENNReal.toReal_ofReal hB0)

lemma cutSpliceInc_zero_zero (c : ℝ) :
    cutSpliceInc (0 : Increments n p T) 0 c = 0 := by
  funext j w I
  unfold cutSpliceInc
  split_ifs
  · rfl
  · rfl
  · simp only [Pi.zero_apply, tMul]
    have hne : List.ofFn w ≠ [] := by intro h; have := congr_arg List.length h; simp at this
    refine Finset.sum_eq_zero fun i hi => ?_
    by_cases hi0 : i = 0
    · subst hi0
      have hd : (List.ofFn w).drop 0 ≠ [] := by simpa using hne
      simp only [List.drop_zero, incTAlg, dif_neg hd]
      split_ifs <;> simp
    · have ht : (List.ofFn w).take i ≠ [] := by
        intro h; have := congr_arg List.length h; simp at this; omega
      simp only [incTAlg, dif_neg ht]
      split_ifs <;> simp

lemma cutSpliceInc_finite (hp2 : 2 ≤ p) {X Y : Increments n p T}
    (hX : variationEDist X 0 ≠ ⊤) (hY : variationEDist Y 0 ≠ ⊤)
    {c : ℝ} (hc0 : 0 ≤ c) (hcT : c ≤ T) :
    variationEDist (cutSpliceInc X Y c) 0 ≠ ⊤ := by
  have hp : 1 ≤ p := by linarith
  have hZ0 := variationEDist_zero_self (n := n) (T := T) hp
  have hbd := cutSplice_edist_simplified hp2 hX hZ0 hY hZ0 le_rfl hc0 hcT le_rfl
  rw [localEDist_zero_T, cutSpliceInc_zero_zero] at hbd
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbd

end CutSpliceAndPulses

end
end AnalyticCore


namespace AnalyticCore

open OMA.S_mo_337031_c2
open OMA.P_mo_337031_c2
open RoughAlg
open Set Filter Function Metric Topology
open scoped ENNReal Topology ContDiff BigOperators Classical

noncomputable section

section SmoothCutAndSplicing

variable {n : ℕ} {p T : ℝ}

lemma smoothTransition_smooth : ContDiff ℝ ∞ Real.smoothTransition :=
  Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))

lemma hasDerivAt_smoothTransition_comp {g : ℝ → ℝ} {g' u : ℝ} (hg : HasDerivAt g g' u) :
    HasDerivAt (fun r => Real.smoothTransition (g r)) (deriv Real.smoothTransition (g u) * g') u := by
  have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (g u)) (g u) :=
    (smoothTransition_smooth.differentiable (by simp) (g u)).hasDerivAt
  exact HasDerivAt.comp u hst hg

lemma deriv_eq_of_eq_on {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {a b : ℝ} (hab : a < b) (heq : ∀ r ∈ Set.Icc a b, f r = g r)
    (t : ℝ) (ht : t ∈ Set.Icc a b) : deriv f t = deriv g t := by
  have h0 : deriv (f - g) t = 0 := by
    apply deriv_eq_zero_of_const_on (hf.sub hg) hab (fun r hr => ?_) t ht
    simp only [Pi.sub_apply, heq r hr, heq a ⟨le_rfl, hab.le⟩, sub_self]
  have hsub := ((hf.differentiable (by simp) t).hasDerivAt.sub
    (hg.differentiable (by simp) t).hasDerivAt).deriv
  linarith

lemma deriv_smoothTransition_zero_of_lt_zero {t : ℝ} (ht : t < 0) :
    deriv Real.smoothTransition t = 0 := by
  apply deriv_eq_zero_of_const_on smoothTransition_smooth (a := t - 1) (b := 0) (by linarith)
  · intro r hr
    rw [Real.smoothTransition.zero_of_nonpos hr.2, Real.smoothTransition.zero_of_nonpos (by linarith)]
  · exact ⟨by linarith, ht.le⟩

lemma deriv_smoothTransition_zero_of_one_lt {t : ℝ} (ht : 1 < t) :
    deriv Real.smoothTransition t = 0 := by
  apply deriv_eq_zero_of_const_on smoothTransition_smooth (a := 1) (b := t + 1) (by linarith)
  · intro r hr
    rw [Real.smoothTransition.one_of_one_le hr.1, Real.smoothTransition.one_of_one_le le_rfl]
  · exact ⟨ht.le, by linarith⟩

lemma exists_smoothTransition_deriv_bound :
    ∃ Mφ : ℝ, 1 ≤ Mφ ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ Mφ := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    smoothTransition_smooth.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1) hc.continuousOn
  refine ⟨max (1 : ℝ) C, le_max_left (1 : ℝ) C, fun t => ?_⟩
  by_cases ht0 : t < 0
  · rw [deriv_smoothTransition_zero_of_lt_zero ht0, abs_zero]; linarith [le_max_left (1 : ℝ) C]
  · by_cases ht1 : 1 < t
    · rw [deriv_smoothTransition_zero_of_one_lt ht1, abs_zero]; linarith [le_max_left (1 : ℝ) C]
    · refine (le_of_eq (Real.norm_eq_abs _).symm).trans
        ((hC t ⟨not_lt.mp ht0, not_lt.mp ht1⟩).trans (le_max_right (1 : ℝ) C))

lemma localEDist_congr_on {u v : ℝ} {X₁ X₂ Y₁ Y₂ : Increments n p T}
    (hX : ∀ j w (I : Segment T), u ≤ I.val.1 → I.val.2 ≤ v → X₁ j w I = X₂ j w I)
    (hY : ∀ j w (I : Segment T), u ≤ I.val.1 → I.val.2 ≤ v → Y₁ j w I = Y₂ j w I) :
    localEDist u v X₁ Y₁ = localEDist u v X₂ Y₂ := by
  apply iSup_congr
  intro a
  have hp_eq : sample a.1 X₁ - sample a.1 Y₁ = sample a.1 X₂ - sample a.1 Y₂ := by
    ext i
    simp only [PiLp.sub_apply, sample]
    rw [hX _ _ _ (a.2 i).1 (a.2 i).2, hY _ _ _ (a.2 i).1 (a.2 i).2]
  simp only [testDist, hp_eq]

lemma locDist_congr_on {u v : ℝ} {X₁ X₂ Y₁ Y₂ : Increments n p T}
    (hX : ∀ j w (I : Segment T), u ≤ I.val.1 → I.val.2 ≤ v → X₁ j w I = X₂ j w I)
    (hY : ∀ j w (I : Segment T), u ≤ I.val.1 → I.val.2 ≤ v → Y₁ j w I = Y₂ j w I) :
    locDist u v X₁ Y₁ = locDist u v X₂ Y₂ := by
  simp [locDist, localEDist_congr_on hX hY]

lemma lift_eq_cutSpliceInc_self (hp : 1 ≤ p) (hT : 0 < T)
    {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i))
    {c : ℝ} (hc0 : 0 ≤ c) (hcT : c ≤ T) :
    lift p T x = cutSpliceInc (lift p T x) (lift p T x) c :=
  (cutSpliceInc_self hp hT (smoothToGeometric hp ⟨x, hx⟩) hc0 hcT).symm

lemma smooth_cutSplice_mem_closure (hp2 : 2 ≤ p) (hT : 0 < T)
    {x y : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i)) (hy : ∀ i, ContDiff ℝ ∞ (y i))
    {c : ℝ} (hc0 : 0 ≤ c) (hcT : c ≤ T) :
    ∀ d : ℝ≥0∞, 0 < d → ∃ Z ∈ smoothLifts n p T,
      variationEDist (cutSpliceInc (lift p T x) (lift p T y) c) Z < d := by
  have hp : 1 ≤ p := by linarith
  rcases hc0.eq_or_lt with hc0_eq | hc0_pos
  · intro d hd
    rw [← hc0_eq, cutSpliceInc_zero]
    exact ⟨lift p T x, ⟨x, hx, rfl⟩, (variationEDist_self hp _).symm ▸ hd⟩
  rcases hcT.eq_or_lt with hcT_eq | hcT_lt
  · intro d hd
    rw [hcT_eq, cutSpliceInc_T]
    exact ⟨lift p T y, ⟨y, hy, rfl⟩, (variationEDist_self hp _).symm ▸ hd⟩
  intro d hd
  obtain ⟨ε, hε_nn, hε_pos_enn, hε_lt_d⟩ := ENNReal.lt_iff_exists_real_btwn.1 hd
  have hε : 0 < ε := ENNReal.ofReal_pos.1 hε_pos_enn
  obtain ⟨Mφ, hMφ1, hMφ⟩ := exists_smoothTransition_deriv_bound
  have hcx_cont : Continuous (fun t : ℝ => fun i : Fin n => deriv (x i) t) :=
    continuous_pi fun i => (hx i).continuous_deriv (by simp)
  have hcy_cont : Continuous (fun t : ℝ => fun i : Fin n => deriv (y i) t) :=
    continuous_pi fun i => (hy i).continuous_deriv (by simp)
  obtain ⟨Cx0, hCx0⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) T) hcx_cont.continuousOn
  obtain ⟨Cy0, hCy0⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) T) hcy_cont.continuousOn
  obtain ⟨Cxy, hCxy1, hder_x, hder_y⟩ :
      ∃ Cxy : ℝ, 1 ≤ Cxy ∧
        (∀ i t, t ∈ Set.Icc 0 T → |deriv (x i) t| ≤ Cxy) ∧
        (∀ i t, t ∈ Set.Icc 0 T → |deriv (y i) t| ≤ Cxy) := by
    refine ⟨max 1 (max Cx0 Cy0), le_max_left _ _, ?_, ?_⟩
    · exact fun i t ht =>
        (le_of_eq (Real.norm_eq_abs _).symm).trans
          (((norm_le_pi_norm (fun j => deriv (x j) t) i).trans (hCx0 t ht)).trans
            ((le_max_left _ _).trans (le_max_right _ _)))
    · exact fun i t ht =>
        (le_of_eq (Real.norm_eq_abs _).symm).trans
          (((norm_le_pi_norm (fun j => deriv (y j) t) i).trans (hCy0 t ht)).trans
            ((le_max_right _ _).trans (le_max_right _ _)))
  let K : ℝ := 3 * ((⌊p⌋₊ : ℝ) + 1)
  have hN2 : 2 ≤ ⌊p⌋₊ := Nat.le_floor hp2
  have hNpos : (0 : ℝ) < ⌊p⌋₊ := by exact_mod_cast (show 0 < ⌊p⌋₊ by omega)
  obtain ⟨D, hD1, hD_def⟩ : ∃ D : ℝ, 1 ≤ D ∧ D = ((n : ℝ) + 1) * (Cxy * (1 + Mφ)) := by
    refine ⟨((n : ℝ) + 1) * (Cxy * (1 + Mφ)), ?_, rfl⟩
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hCM : 1 ≤ Cxy * (1 + Mφ) := by nlinarith
    nlinarith
  obtain ⟨Vmax, hVmax1, hVmax_def⟩ : ∃ Vmax : ℝ, 1 ≤ Vmax ∧ Vmax = D * (T + 1) :=
    ⟨D * (T + 1), by nlinarith, rfl⟩
  obtain ⟨Mbound, hMbound_pos, hMbound_def⟩ : ∃ Mbound : ℝ, 0 < Mbound ∧ Mbound = 1 + 4 * Vmax :=
    ⟨1 + 4 * Vmax, by linarith, rfl⟩
  obtain ⟨A₁, hA₁_pos, hA₁_def⟩ :
      ∃ A₁ : ℝ, 0 < A₁ ∧ A₁ = K * (Mbound + 2 * D) * (2 * D) ^ (1 / (⌊p⌋₊ : ℝ)) :=
    ⟨_, by dsimp [K]; positivity, rfl⟩
  obtain ⟨A₂, hA₂_pos, hA₂_def⟩ :
      ∃ A₂ : ℝ, 0 < A₂ ∧ A₂ = K * (Mbound + 2 * A₁) * (2 * A₁) ^ (1 / (⌊p⌋₊ : ℝ)) :=
    ⟨_, by dsimp [K]; positivity, rfl⟩
  obtain ⟨δ, hδ_pos, hδ_le1, hδ_c, hδ_Tc, hδ_le_t⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ < c ∧ c + δ < T ∧
        δ ≤ (ε / (2 * A₂)) ^ ((⌊p⌋₊ : ℝ) * (⌊p⌋₊ : ℝ)) := by
    let target : ℝ := min 1 ((ε / (2 * A₂)) ^ ((⌊p⌋₊ : ℝ) * (⌊p⌋₊ : ℝ)))
    have htarget_pos : 0 < target :=
      lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos hε (by positivity)) _)
    let δ₀ : ℝ := min (min (c / 2) ((T - c) / 2)) (target / 2)
    refine ⟨δ₀, lt_min (lt_min (by linarith) (by linarith)) (by linarith),
      (min_le_right _ _).trans ((by linarith : target / 2 ≤ target).trans (min_le_left _ _)),
      lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith),
      ?_, (min_le_right _ _).trans ((by linarith : target / 2 ≤ target).trans (min_le_right _ _))⟩
    have : δ₀ ≤ (T - c) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  let α : ℝ → ℝ := fun u => c + (u - c) * (1 - Real.smoothTransition ((u - (c - δ)) / δ))
  let β : ℝ → ℝ := fun u => c + (u - c) * Real.smoothTransition ((u - c) / δ)
  have hα_smooth : ContDiff ℝ ∞ α :=
    (contDiff_const (c := c)).add ((contDiff_id.sub (contDiff_const (c := c))).mul
      ((contDiff_const (c := (1 : ℝ))).sub (smoothTransition_smooth.comp
        ((contDiff_id.sub (contDiff_const (c := c - δ))).div_const δ))))
  have hβ_smooth : ContDiff ℝ ∞ β :=
    (contDiff_const (c := c)).add ((contDiff_id.sub (contDiff_const (c := c))).mul
      (smoothTransition_smooth.comp ((contDiff_id.sub (contDiff_const (c := c))).div_const δ)))
  let yα : Fin n → ℝ → ℝ := fun i u => y i (α u)
  let xβ : Fin n → ℝ → ℝ := fun i u => x i (β u)
  let z : Fin n → ℝ → ℝ := fun i u => yα i u + xβ i u
  have hyα_smooth : ∀ i, ContDiff ℝ ∞ (yα i) := fun i => (hy i).comp hα_smooth
  have hxβ_smooth : ∀ i, ContDiff ℝ ∞ (xβ i) := fun i => (hx i).comp hβ_smooth
  have hz_smooth : ∀ i, ContDiff ℝ ∞ (z i) := fun i => (hyα_smooth i).add (hxβ_smooth i)
  have hα_left : ∀ u ≤ c - δ, α u = u := by
    intro u hu
    have hs : (u - (c - δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le
    dsimp only [α]
    rw [Real.smoothTransition.zero_of_nonpos hs]
    ring
  have hα_right : ∀ u, c ≤ u → α u = c := by
    intro u hu
    have hs : 1 ≤ (u - (c - δ)) / δ := (one_le_div hδ_pos).mpr (by linarith)
    dsimp only [α]
    rw [Real.smoothTransition.one_of_one_le hs]
    ring
  have hβ_left : ∀ u ≤ c, β u = c := by
    intro u hu
    have hs : (u - c) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le
    dsimp only [β]
    rw [Real.smoothTransition.zero_of_nonpos hs]
    ring
  have hβ_right : ∀ u, c + δ ≤ u → β u = u := by
    intro u hu
    have hs : 1 ≤ (u - c) / δ := (one_le_div hδ_pos).mpr (by linarith)
    dsimp only [β]
    rw [Real.smoothTransition.one_of_one_le hs]
    ring
  have hα_mem : ∀ u ∈ Set.Icc 0 T, α u ∈ Set.Icc 0 T := by
    intro u hu
    by_cases h1 : u ≤ c - δ
    · rw [hα_left u h1]; exact hu
    · by_cases h2 : c ≤ u
      · rw [hα_right u h2]; exact ⟨hc0_pos.le, hcT_lt.le⟩
      · set w := 1 - Real.smoothTransition ((u - (c - δ)) / δ)
        have hw0 : 0 ≤ w := sub_nonneg.mpr (Real.smoothTransition.le_one _)
        have hw1 : 0 ≤ 1 - w := by dsimp [w]; simpa using Real.smoothTransition.nonneg ((u - (c - δ)) / δ)
        have hconv : α u = (1 - w) * c + w * u := by dsimp [α, w]; ring
        rw [hconv]
        refine ⟨add_nonneg (mul_nonneg hw1 hc0_pos.le) (mul_nonneg hw0 hu.1), ?_⟩
        calc (1 - w) * c + w * u ≤ (1 - w) * T + w * T :=
              add_le_add (mul_le_mul_of_nonneg_left hcT_lt.le hw1) (mul_le_mul_of_nonneg_left hu.2 hw0)
          _ = T := by ring
  have hβ_mem : ∀ u ∈ Set.Icc 0 T, β u ∈ Set.Icc 0 T := by
    intro u hu
    by_cases h1 : u ≤ c
    · rw [hβ_left u h1]; exact ⟨hc0_pos.le, hcT_lt.le⟩
    · by_cases h2 : c + δ ≤ u
      · rw [hβ_right u h2]; exact hu
      · set w := Real.smoothTransition ((u - c) / δ)
        have hw0 : 0 ≤ w := Real.smoothTransition.nonneg _
        have hw1 : 0 ≤ 1 - w := sub_nonneg.mpr (Real.smoothTransition.le_one _)
        have hconv : β u = (1 - w) * c + w * u := by dsimp [β, w]; ring
        rw [hconv]
        refine ⟨add_nonneg (mul_nonneg hw1 hc0_pos.le) (mul_nonneg hw0 hu.1), ?_⟩
        calc (1 - w) * c + w * u ≤ (1 - w) * T + w * T :=
              add_le_add (mul_le_mul_of_nonneg_left hcT_lt.le hw1) (mul_le_mul_of_nonneg_left hu.2 hw0)
          _ = T := by ring
  have hα_deriv : ∀ u : ℝ, |deriv α u| ≤ 1 + Mφ := by
    intro u
    let s := (u - (c - δ)) / δ
    have hs_d : HasDerivAt (fun r => (r - (c - δ)) / δ) (1 / δ) u := by
      simpa only [id_eq] using ((hasDerivAt_id u).sub_const (c - δ)).div_const δ
    have hφ_comp : HasDerivAt (fun r => Real.smoothTransition ((r - (c - δ)) / δ))
        (deriv Real.smoothTransition s * (1 / δ)) u :=
      hasDerivAt_smoothTransition_comp hs_d
    have hφ_d : HasDerivAt (fun r => 1 - Real.smoothTransition ((r - (c - δ)) / δ))
        (- (deriv Real.smoothTransition s * (1 / δ))) u :=
      hφ_comp.const_sub (1 : ℝ)
    have hα_d : HasDerivAt α
        (1 * (1 - Real.smoothTransition s) + (u - c) * (- (deriv Real.smoothTransition s * (1 / δ)))) u := by
      simpa only [α, id_eq, Pi.mul_apply] using (((hasDerivAt_id u).sub_const c).mul hφ_d).const_add c
    rw [hα_d.deriv]
    have h1 : |1 * (1 - Real.smoothTransition s)| ≤ 1 := by
      rw [one_mul, abs_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one s))]
      linarith [Real.smoothTransition.nonneg s]
    have h2 : |(u - c) * (- (deriv Real.smoothTransition s * (1 / δ)))| ≤ Mφ := by
      by_cases hlt : u < c - δ
      · have hs0 : s < 0 := div_neg_of_neg_of_pos (by linarith) hδ_pos
        rw [deriv_smoothTransition_zero_of_lt_zero hs0, zero_mul, neg_zero, mul_zero, abs_zero]
        linarith
      · by_cases hgt : c < u
        · have hs1 : 1 < s := (lt_div_iff₀ hδ_pos).mpr (by linarith)
          rw [deriv_smoothTransition_zero_of_one_lt hs1, zero_mul, neg_zero, mul_zero, abs_zero]
          linarith
        · rw [abs_mul, abs_neg, abs_mul, abs_of_pos (one_div_pos.mpr hδ_pos)]
          have huc : |u - c| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
          calc |u - c| * (|deriv Real.smoothTransition s| * (1 / δ))
              ≤ δ * (Mφ * (1 / δ)) :=
                mul_le_mul huc (mul_le_mul_of_nonneg_right (hMφ s) (by positivity)) (by positivity) hδ_pos.le
            _ = Mφ := by have hδ_ne : δ ≠ 0 := hδ_pos.ne'; field_simp [hδ_ne]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hβ_deriv : ∀ u : ℝ, |deriv β u| ≤ 1 + Mφ := by
    intro u
    let s := (u - c) / δ
    have hs_d : HasDerivAt (fun r => (r - c) / δ) (1 / δ) u := by
      simpa only [id_eq] using ((hasDerivAt_id u).sub_const c).div_const δ
    have hφ_d : HasDerivAt (fun r => Real.smoothTransition ((r - c) / δ))
        (deriv Real.smoothTransition s * (1 / δ)) u :=
      hasDerivAt_smoothTransition_comp hs_d
    have hβ_d : HasDerivAt β
        (1 * Real.smoothTransition s + (u - c) * (deriv Real.smoothTransition s * (1 / δ))) u := by
      simpa only [β, id_eq, Pi.mul_apply] using (((hasDerivAt_id u).sub_const c).mul hφ_d).const_add c
    rw [hβ_d.deriv]
    have h1 : |1 * Real.smoothTransition s| ≤ 1 := by
      rw [one_mul, abs_of_nonneg (Real.smoothTransition.nonneg s)]
      exact Real.smoothTransition.le_one s
    have h2 : |(u - c) * (deriv Real.smoothTransition s * (1 / δ))| ≤ Mφ := by
      by_cases hlt : u < c
      · have hs0 : s < 0 := div_neg_of_neg_of_pos (by linarith) hδ_pos
        rw [deriv_smoothTransition_zero_of_lt_zero hs0, zero_mul, mul_zero, abs_zero]
        linarith
      · by_cases hgt : c + δ < u
        · have hs1 : 1 < s := (lt_div_iff₀ hδ_pos).mpr (by linarith)
          rw [deriv_smoothTransition_zero_of_one_lt hs1, zero_mul, mul_zero, abs_zero]
          linarith
        · rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hδ_pos)]
          have huc : |u - c| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
          calc |u - c| * (|deriv Real.smoothTransition s| * (1 / δ))
              ≤ δ * (Mφ * (1 / δ)) :=
                mul_le_mul huc (mul_le_mul_of_nonneg_right (hMφ s) (by positivity)) (by positivity) hδ_pos.le
            _ = Mφ := by have hδ_ne : δ ≠ 0 := hδ_pos.ne'; field_simp [hδ_ne]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hyα_der : ∀ i u, u ∈ Set.Icc 0 T → |deriv (yα i) u| ≤ Cxy * (1 + Mφ) := by
    intro i u hu
    have hd : HasDerivAt (yα i) (deriv (y i) (α u) * deriv α u) u :=
      ((hy i).differentiable (by simp) (α u)).hasDerivAt.comp u
        (hα_smooth.differentiable (by simp) u).hasDerivAt
    rw [hd.deriv, abs_mul]
    exact mul_le_mul (hder_y i (α u) (hα_mem u hu)) (hα_deriv u) (abs_nonneg _) (by positivity)
  have hxβ_der : ∀ i u, u ∈ Set.Icc 0 T → |deriv (xβ i) u| ≤ Cxy * (1 + Mφ) := by
    intro i u hu
    have hd : HasDerivAt (xβ i) (deriv (x i) (β u) * deriv β u) u :=
      ((hx i).differentiable (by simp) (β u)).hasDerivAt.comp u
        (hβ_smooth.differentiable (by simp) u).hasDerivAt
    rw [hd.deriv, abs_mul]
    exact mul_le_mul (hder_x i (β u) (hβ_mem u hu)) (hβ_deriv u) (abs_nonneg _) (by positivity)
  have hz_left : ∀ (w : List (Fin n)) (a b : ℝ), a ∈ Set.Icc 0 c → b ∈ Set.Icc 0 c →
      lcoord z a w b = lcoord yα a w b := by
    refine lcoord_deriv_congr hz_smooth hyα_smooth hc0_pos.le fun i t ht => ?_
    have hx0 : deriv (xβ i) t = 0 := by
      apply deriv_eq_zero_of_const_on (hxβ_smooth i) hc0_pos (fun r hr => ?_) t ht
      dsimp only [xβ]; rw [hβ_left r hr.2, hβ_left 0 hc0_pos.le]
    have hadd := ((hyα_smooth i).differentiable (by simp) t).hasDerivAt.add
      ((hxβ_smooth i).differentiable (by simp) t).hasDerivAt
    change deriv (yα i + xβ i) t = deriv (yα i) t
    rw [hadd.deriv, hx0, add_zero]
  have hz_right : ∀ (w : List (Fin n)) (a b : ℝ), a ∈ Set.Icc c T → b ∈ Set.Icc c T →
      lcoord z a w b = lcoord xβ a w b := by
    refine lcoord_deriv_congr hz_smooth hxβ_smooth hcT_lt.le fun i t ht => ?_
    have hy0 : deriv (yα i) t = 0 := by
      apply deriv_eq_zero_of_const_on (hyα_smooth i) hcT_lt (fun r hr => ?_) t ht
      dsimp only [yα]; rw [hα_right r hr.1, hα_right c le_rfl]
    have hadd := ((hyα_smooth i).differentiable (by simp) t).hasDerivAt.add
      ((hxβ_smooth i).differentiable (by simp) t).hasDerivAt
    change deriv (yα i + xβ i) t = deriv (xβ i) t
    rw [hadd.deriv, hy0, zero_add]
  have hz_eq_cut : lift p T z = cutSpliceInc (lift p T xβ) (lift p T yα) c := by
    funext j w I
    unfold cutSpliceInc
    split_ifs with h1 h2
    · simp only [lift]
      rw [coord_eq_lcoord, coord_eq_lcoord]
      exact hz_left _ _ _ ⟨I.property.1, I.property.2.1.le.trans h1⟩ ⟨I.property.1.trans I.property.2.1.le, h1⟩
    · simp only [lift]
      rw [coord_eq_lcoord, coord_eq_lcoord]
      exact hz_right _ _ _ ⟨h2, I.property.2.1.le.trans I.property.2.2⟩ ⟨h2.trans I.property.2.1.le, I.property.2.2⟩
    · push_neg at h1 h2
      simp only [lift]
      rw [coord_eq_lcoord, lcoord_chen hz_smooth I.val.1 c (List.ofFn w) I.val.2]
      simp only [tMul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have htk : ((List.ofFn w).take i).length ≤ ⌊p⌋₊ := by
        rw [List.length_take, List.length_ofFn]; have := j.isLt; omega
      have hdk : ((List.ofFn w).drop i).length ≤ ⌊p⌋₊ := by
        rw [List.length_drop, List.length_ofFn]; have := j.isLt; omega
      rw [hz_left _ _ _ ⟨I.property.1, h2.le⟩ ⟨hc0_pos.le, le_rfl⟩,
        hz_right _ _ _ ⟨le_rfl, hcT_lt.le⟩ ⟨h1.le, I.property.2.2⟩,
        incTAlg_lift I.property.1 h2.le hcT_lt.le _ htk,
        incTAlg_lift hc0_pos.le h1.le I.property.2.2 _ hdk]
  have hfin_x := smooth_finite (n := n) hp hT (lift p T x) ⟨x, hx, rfl⟩
  have hfin_y := smooth_finite (n := n) hp hT (lift p T y) ⟨y, hy, rfl⟩
  have hfin_xβ := smooth_finite (n := n) hp hT (lift p T xβ) ⟨xβ, hxβ_smooth, rfl⟩
  have hfin_yα := smooth_finite (n := n) hp hT (lift p T yα) ⟨yα, hyα_smooth, rfl⟩
  have hfin_0 := variationEDist_zero_self (n := n) (T := T) hp
  have hCxy_le_mul : Cxy ≤ Cxy * (1 + Mφ) :=
    le_mul_of_one_le_right (by linarith only [hCxy1]) (by linarith only [hMφ1])
  have hbd_sub : ∀ (w : Fin n → ℝ → ℝ) (hw : ∀ i, ContDiff ℝ ∞ (w i)) (u v : ℝ),
      0 ≤ u → u ≤ v → v ≤ T →
      (∀ i t, t ∈ Set.Icc 0 T → |deriv (w i) t| ≤ Cxy * (1 + Mφ)) →
      locDist u v (lift p T w) 0 ≤ D * (v - u) := by
    intro w hw u v hu huv hv hdw
    refine (locDist_lift_le_pathVar1 hp hw huv).trans ?_
    refine (pathVar1_le_bound hw huv (by positivity) (fun i t ht => hdw i t ⟨hu.trans ht.1, ht.2.trans hv⟩)).trans ?_
    rw [hD_def]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
      (sub_nonneg.2 huv)
  have hDT_le : D * (T - 0) ≤ Vmax := by
    rw [hVmax_def, sub_zero]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by linarith only [hD1])
  have hVx : locDist 0 T (lift p T x) 0 ≤ Vmax :=
    (hbd_sub x hx 0 T le_rfl hT.le le_rfl (fun i t ht => (hder_x i t ht).trans hCxy_le_mul)).trans hDT_le
  have hVy : locDist 0 T (lift p T y) 0 ≤ Vmax :=
    (hbd_sub y hy 0 T le_rfl hT.le le_rfl (fun i t ht => (hder_y i t ht).trans hCxy_le_mul)).trans hDT_le
  have hVxβ : locDist 0 T (lift p T xβ) 0 ≤ Vmax :=
    (hbd_sub xβ hxβ_smooth 0 T le_rfl hT.le le_rfl hxβ_der).trans hDT_le
  have hVyα : locDist 0 T (lift p T yα) 0 ≤ Vmax :=
    (hbd_sub yα hyα_smooth 0 T le_rfl hT.le le_rfl hyα_der).trans hDT_le
  -- Sub-cut 1: on [0, c] at cut c - δ, yα agrees with cutSpliceInc yα y (c - δ)
  have hyα_on_left : ∀ j w (I : Segment T), 0 ≤ I.val.1 → I.val.2 ≤ c →
      lift p T yα j w I = cutSpliceInc (lift p T yα) (lift p T y) (c - δ) j w I := by
    have hyα_eq_y : ∀ (wl : List (Fin n)) (a b : ℝ), a ∈ Set.Icc 0 (c - δ) → b ∈ Set.Icc 0 (c - δ) →
        lcoord yα a wl b = lcoord y a wl b :=
      lcoord_deriv_congr hyα_smooth hy (by linarith only [hδ_c]) fun i t ht =>
        deriv_eq_of_eq_on (hyα_smooth i) (hy i) (by linarith only [hδ_c])
          (fun r hr => by dsimp only [yα]; rw [hα_left r hr.2]) t ht
    intro j w I _ hIc
    unfold cutSpliceInc
    split_ifs with h1 h2
    · simp only [lift]; rw [coord_eq_lcoord, coord_eq_lcoord]
      exact hyα_eq_y _ _ _ ⟨I.property.1, I.property.2.1.le.trans h1⟩ ⟨I.property.1.trans I.property.2.1.le, h1⟩
    · rfl
    · push_neg at h1 h2
      simp only [lift]
      rw [coord_eq_lcoord, lcoord_chen hyα_smooth I.val.1 (c - δ) (List.ofFn w) I.val.2]
      simp only [tMul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have htk : ((List.ofFn w).take i).length ≤ ⌊p⌋₊ := by
        rw [List.length_take, List.length_ofFn]; have := j.isLt; omega
      have hdk : ((List.ofFn w).drop i).length ≤ ⌊p⌋₊ := by
        rw [List.length_drop, List.length_ofFn]; have := j.isLt; omega
      rw [hyα_eq_y _ _ _ ⟨I.property.1, h2.le⟩ ⟨by linarith only [hδ_c], le_rfl⟩,
        incTAlg_lift I.property.1 h2.le (by linarith only [hδ_pos, hcT_lt]) _ htk,
        incTAlg_lift (by linarith only [hδ_c]) h1.le (hIc.trans hcT_lt.le) _ hdk]
  have hdY_main : locDist 0 c (lift p T yα) (lift p T y) ≤ A₁ * δ ^ (1 / (⌊p⌋₊ : ℝ)) := by
    have hcongr : locDist 0 c (lift p T yα) (lift p T y) =
        locDist 0 c (cutSpliceInc (lift p T yα) (lift p T y) (c - δ))
          (cutSpliceInc (lift p T y) (lift p T y) (c - δ)) :=
      locDist_congr_on hyα_on_left fun j w I _ _ =>
        congr_fun (congr_fun (congr_fun
          (lift_eq_cutSpliceInc_self hp hT hy (by linarith only [hδ_c]) (by linarith only [hδ_pos, hcT_lt])) j) w) I
    rw [hcongr]
    have hsub := cutSplice_bound_simplified (u₀ := 0) (c := c - δ) (v₀ := c)
      hp2 hfin_yα hfin_y hfin_y hfin_y
      le_rfl (by linarith only [hδ_c]) (by linarith only [hδ_pos]) hcT_lt.le
    refine hsub.trans ?_
    have hδ_sub : locDist (c - δ) c (lift p T yα) (lift p T y) + locDist 0 (c - δ) (lift p T y) (lift p T y) ≤
        2 * D * δ := by
      rw [locDist_self hp, add_zero]
      calc locDist (c - δ) c (lift p T yα) (lift p T y)
          ≤ locDist (c - δ) c (lift p T yα) 0 + locDist (c - δ) c 0 (lift p T y) :=
            locDist_triangle hp hfin_yα hfin_0 hfin_y (c - δ) c
        _ = locDist (c - δ) c (lift p T yα) 0 + locDist (c - δ) c (lift p T y) 0 := by
            rw [locDist_comm hp (c - δ) c 0 (lift p T y)]
        _ ≤ D * (c - (c - δ)) + D * (c - (c - δ)) :=
            add_le_add (hbd_sub yα hyα_smooth (c - δ) c (by linarith only [hδ_c]) (by linarith only [hδ_pos]) hcT_lt.le hyα_der)
              (hbd_sub y hy (c - δ) c (by linarith only [hδ_c]) (by linarith only [hδ_pos]) hcT_lt.le
                (fun i t ht => (hder_y i t ht).trans hCxy_le_mul))
        _ = 2 * D * δ := by ring
    have hM_sub : 1 + locDist 0 T (lift p T yα) 0 + locDist 0 T (lift p T y) 0 +
        locDist 0 T (lift p T y) 0 + locDist 0 T (lift p T y) 0 +
        (locDist (c - δ) c (lift p T yα) (lift p T y) + locDist 0 (c - δ) (lift p T y) (lift p T y)) ≤
        Mbound + 2 * D := by
      have h2Dδ : 2 * D * δ ≤ 2 * D := mul_le_of_le_one_right (by linarith only [hD1]) hδ_le1
      rw [hMbound_def]
      linarith only [hVyα, hVy, hδ_sub, h2Dδ]
    have hpow_sub : (locDist (c - δ) c (lift p T yα) (lift p T y) + locDist 0 (c - δ) (lift p T y) (lift p T y)) ^
        (1 / (⌊p⌋₊ : ℝ)) ≤ (2 * D) ^ (1 / (⌊p⌋₊ : ℝ)) * δ ^ (1 / (⌊p⌋₊ : ℝ)) := by
      rw [← Real.mul_rpow (by positivity) hδ_pos.le]
      exact Real.rpow_le_rpow (add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)) hδ_sub (by positivity)
    calc K * _ * _
        ≤ K * (Mbound + 2 * D) * ((2 * D) ^ (1 / (⌊p⌋₊ : ℝ)) * δ ^ (1 / (⌊p⌋₊ : ℝ))) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hM_sub (by dsimp [K]; positivity)) hpow_sub
            (Real.rpow_nonneg (add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)) _)
            (by dsimp [K]; positivity)
      _ = A₁ * δ ^ (1 / (⌊p⌋₊ : ℝ)) := by rw [hA₁_def]; ring
  -- Sub-cut 2: on [c, T] at cut c + δ, xβ agrees with cutSpliceInc x xβ (c + δ)
  have hxβ_on_right : ∀ j w (I : Segment T), c ≤ I.val.1 → I.val.2 ≤ T →
      lift p T xβ j w I = cutSpliceInc (lift p T x) (lift p T xβ) (c + δ) j w I := by
    have hxβ_eq_x : ∀ (wl : List (Fin n)) (a b : ℝ), a ∈ Set.Icc (c + δ) T → b ∈ Set.Icc (c + δ) T →
        lcoord xβ a wl b = lcoord x a wl b :=
      lcoord_deriv_congr hxβ_smooth hx hδ_Tc.le fun i t ht =>
        deriv_eq_of_eq_on (hxβ_smooth i) (hx i) hδ_Tc
          (fun r hr => by dsimp only [xβ]; rw [hβ_right r hr.1]) t ht
    intro j w I hIc _
    unfold cutSpliceInc
    split_ifs with h1 h2
    · rfl
    · simp only [lift]; rw [coord_eq_lcoord, coord_eq_lcoord]
      exact hxβ_eq_x _ _ _ ⟨h2, I.property.2.1.le.trans I.property.2.2⟩ ⟨h2.trans I.property.2.1.le, I.property.2.2⟩
    · push_neg at h1 h2
      simp only [lift]
      rw [coord_eq_lcoord, lcoord_chen hxβ_smooth I.val.1 (c + δ) (List.ofFn w) I.val.2]
      simp only [tMul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have htk : ((List.ofFn w).take i).length ≤ ⌊p⌋₊ := by
        rw [List.length_take, List.length_ofFn]; have := j.isLt; omega
      have hdk : ((List.ofFn w).drop i).length ≤ ⌊p⌋₊ := by
        rw [List.length_drop, List.length_ofFn]; have := j.isLt; omega
      rw [hxβ_eq_x _ _ _ ⟨le_rfl, hδ_Tc.le⟩ ⟨h1.le, I.property.2.2⟩,
        incTAlg_lift (hc0_pos.le.trans hIc) h2.le hδ_Tc.le _ htk,
        incTAlg_lift (by linarith only [hc0_pos, hδ_pos]) h1.le I.property.2.2 _ hdk]
  have hdX_main : locDist c T (lift p T xβ) (lift p T x) ≤ A₁ * δ ^ (1 / (⌊p⌋₊ : ℝ)) := by
    have hcongr : locDist c T (lift p T xβ) (lift p T x) =
        locDist c T (cutSpliceInc (lift p T x) (lift p T xβ) (c + δ))
          (cutSpliceInc (lift p T x) (lift p T x) (c + δ)) :=
      locDist_congr_on hxβ_on_right fun j w I _ _ =>
        congr_fun (congr_fun (congr_fun
          (lift_eq_cutSpliceInc_self hp hT hx (by linarith only [hc0_pos, hδ_pos]) hδ_Tc.le) j) w) I
    rw [hcongr]
    have hsub := cutSplice_bound_simplified (u₀ := c) (c := c + δ) (v₀ := T)
      hp2 hfin_x hfin_x hfin_xβ hfin_x
      hc0_pos.le (by linarith only [hδ_pos]) hδ_Tc.le le_rfl
    refine hsub.trans ?_
    have hδ_sub : locDist (c + δ) T (lift p T x) (lift p T x) + locDist c (c + δ) (lift p T xβ) (lift p T x) ≤
        2 * D * δ := by
      rw [locDist_self hp, zero_add]
      calc locDist c (c + δ) (lift p T xβ) (lift p T x)
          ≤ locDist c (c + δ) (lift p T xβ) 0 + locDist c (c + δ) 0 (lift p T x) :=
            locDist_triangle hp hfin_xβ hfin_0 hfin_x c (c + δ)
        _ = locDist c (c + δ) (lift p T xβ) 0 + locDist c (c + δ) (lift p T x) 0 := by
            rw [locDist_comm hp c (c + δ) 0 (lift p T x)]
        _ ≤ D * ((c + δ) - c) + D * ((c + δ) - c) :=
            add_le_add (hbd_sub xβ hxβ_smooth c (c + δ) hc0_pos.le (by linarith only [hδ_pos]) hδ_Tc.le hxβ_der)
              (hbd_sub x hx c (c + δ) hc0_pos.le (by linarith only [hδ_pos]) hδ_Tc.le
                (fun i t ht => (hder_x i t ht).trans hCxy_le_mul))
        _ = 2 * D * δ := by ring
    have hM_sub : 1 + locDist 0 T (lift p T x) 0 + locDist 0 T (lift p T x) 0 +
        locDist 0 T (lift p T xβ) 0 + locDist 0 T (lift p T x) 0 +
        (locDist (c + δ) T (lift p T x) (lift p T x) + locDist c (c + δ) (lift p T xβ) (lift p T x)) ≤
        Mbound + 2 * D := by
      have h2Dδ : 2 * D * δ ≤ 2 * D := mul_le_of_le_one_right (by linarith only [hD1]) hδ_le1
      rw [hMbound_def]
      linarith only [hVxβ, hVx, hδ_sub, h2Dδ]
    have hpow_sub : (locDist (c + δ) T (lift p T x) (lift p T x) + locDist c (c + δ) (lift p T xβ) (lift p T x)) ^
        (1 / (⌊p⌋₊ : ℝ)) ≤ (2 * D) ^ (1 / (⌊p⌋₊ : ℝ)) * δ ^ (1 / (⌊p⌋₊ : ℝ)) := by
      rw [← Real.mul_rpow (by positivity) hδ_pos.le]
      exact Real.rpow_le_rpow (add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)) hδ_sub (by positivity)
    calc K * _ * _
        ≤ K * (Mbound + 2 * D) * ((2 * D) ^ (1 / (⌊p⌋₊ : ℝ)) * δ ^ (1 / (⌊p⌋₊ : ℝ))) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hM_sub (by dsimp [K]; positivity)) hpow_sub
            (Real.rpow_nonneg (add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)) _)
            (by dsimp [K]; positivity)
      _ = A₁ * δ ^ (1 / (⌊p⌋₊ : ℝ)) := by rw [hA₁_def]; ring
  -- Main cut at c on [0, T]!
  refine ⟨lift p T z, ⟨z, hz_smooth, rfl⟩, ?_⟩
  rw [variationEDist_comm hp, ← localEDist_zero_T, hz_eq_cut]
  have hmain := cutSplice_edist_simplified hp2 hfin_xβ hfin_x hfin_yα hfin_y le_rfl hc0_pos.le hcT_lt.le le_rfl
  refine (hmain.trans ?_).trans_lt hε_lt_d
  have hδ_tot : locDist c T (lift p T xβ) (lift p T x) + locDist 0 c (lift p T yα) (lift p T y) ≤
      2 * A₁ * δ ^ (1 / (⌊p⌋₊ : ℝ)) := by linarith only [hdX_main, hdY_main]
  have hδ_pow_le1 : δ ^ (1 / (⌊p⌋₊ : ℝ)) ≤ 1 := Real.rpow_le_one hδ_pos.le hδ_le1 (by positivity)
  have hM_tot : 1 + locDist 0 T (lift p T xβ) 0 + locDist 0 T (lift p T x) 0 +
      locDist 0 T (lift p T yα) 0 + locDist 0 T (lift p T y) 0 +
      (locDist c T (lift p T xβ) (lift p T x) + locDist 0 c (lift p T yα) (lift p T y)) ≤
      Mbound + 2 * A₁ := by
    have h2Aδ : 2 * A₁ * δ ^ (1 / (⌊p⌋₊ : ℝ)) ≤ 2 * A₁ :=
      mul_le_of_le_one_right (by linarith only [hA₁_pos]) hδ_pow_le1
    rw [hMbound_def]
    linarith only [hVxβ, hVx, hVyα, hVy, hδ_tot, h2Aδ]
  have hpow_tot : (locDist c T (lift p T xβ) (lift p T x) + locDist 0 c (lift p T yα) (lift p T y)) ^
      (1 / (⌊p⌋₊ : ℝ)) ≤ (2 * A₁) ^ (1 / (⌊p⌋₊ : ℝ)) * (δ ^ (1 / (⌊p⌋₊ : ℝ))) ^ (1 / (⌊p⌋₊ : ℝ)) := by
    rw [← Real.mul_rpow (by positivity) (Real.rpow_nonneg hδ_pos.le _)]
    exact Real.rpow_le_rpow (add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)) hδ_tot (by positivity)
  apply ENNReal.ofReal_le_ofReal
  calc K * _ * _
      ≤ K * (Mbound + 2 * A₁) * ((2 * A₁) ^ (1 / (⌊p⌋₊ : ℝ)) * (δ ^ (1 / (⌊p⌋₊ : ℝ))) ^ (1 / (⌊p⌋₊ : ℝ))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hM_tot (by dsimp [K]; positivity)) hpow_tot
          (Real.rpow_nonneg (add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)) _)
          (by dsimp [K]; positivity)
    _ = A₂ * δ ^ (1 / ((⌊p⌋₊ : ℝ) * (⌊p⌋₊ : ℝ))) := by
        rw [← Real.rpow_mul hδ_pos.le, hA₂_def]
        have : (1 / (⌊p⌋₊ : ℝ)) * (1 / (⌊p⌋₊ : ℝ)) = 1 / ((⌊p⌋₊ : ℝ) * (⌊p⌋₊ : ℝ)) :=
          one_div_mul_one_div _ _
        rw [this]; ring
    _ ≤ A₂ * (ε / (2 * A₂)) := by
        apply mul_le_mul_of_nonneg_left _ hA₂_pos.le
        calc δ ^ (1 / ((⌊p⌋₊ : ℝ) * (⌊p⌋₊ : ℝ)))
            ≤ ((ε / (2 * A₂)) ^ ((⌊p⌋₊ : ℝ) * (⌊p⌋₊ : ℝ))) ^ (1 / ((⌊p⌋₊ : ℝ) * (⌊p⌋₊ : ℝ))) :=
              Real.rpow_le_rpow hδ_pos.le hδ_le_t (by positivity)
          _ = ε / (2 * A₂) := by
              rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (mul_pos hNpos hNpos).ne', Real.rpow_one]
    _ = ε / 2 := by have hA₂_ne : A₂ ≠ 0 := hA₂_pos.ne'; field_simp [hA₂_ne]
    _ ≤ ε := by linarith

theorem cutSplice_mem_geometric (hp2 : 2 ≤ p) (hT : 0 < T)
    (X Y : Geometric n p T) {c : ℝ} (hc0 : 0 ≤ c) (hcT : c ≤ T) :
    ∀ ε : ℝ, 0 < ε → ∃ z : Fin n → ℝ → ℝ,
      (∀ i, ContDiff ℝ ∞ (z i)) ∧ near (cutSpliceInc X.val Y.val c) (lift p T z) ε := by
  have hp : 1 ≤ p := by linarith
  apply (geometric_approx hp _).2
  intro d hd
  obtain ⟨ε, _, hε_enn, hε_d⟩ := ENNReal.lt_iff_exists_real_btwn.1 hd
  have hε : 0 < ε := ENNReal.ofReal_pos.1 hε_enn
  have hN2 : 2 ≤ ⌊p⌋₊ := Nat.le_floor hp2
  have hNpos : (0 : ℝ) < ⌊p⌋₊ := by exact_mod_cast (show 0 < ⌊p⌋₊ by omega)
  have hX0 := geometric_finite hp hT X
  have hY0 := geometric_finite hp hT Y
  let K : ℝ := 3 * ((⌊p⌋₊ : ℝ) + 1)
  let M₀ : ℝ := 1 + 2 * locDist 0 T X.val 0 + 2 * locDist 0 T Y.val 0 + 4
  have hKM_pos : 0 < K * M₀ := by
    dsimp [K, M₀]
    have := locDist_nonneg 0 T X.val 0
    have := locDist_nonneg 0 T Y.val 0
    positivity
  let η : ℝ := min 1 (((ε / (4 * (K * M₀))) ^ (⌊p⌋₊ : ℝ)) / 2)
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos (Real.rpow_pos_of_pos (div_pos hε (by positivity)) _) two_pos)
  have hη_le1 : η ≤ 1 := min_le_left _ _
  obtain ⟨_, ⟨x, hx, rfl⟩, hXx⟩ := (geometric_approx hp X.val).1 X.property
    (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη_pos)
  obtain ⟨_, ⟨y, hy, rfl⟩, hYy⟩ := (geometric_approx hp Y.val).1 Y.property
    (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη_pos)
  have hfx := smooth_finite (n := n) hp hT (lift p T x) ⟨x, hx, rfl⟩
  have hfy := smooth_finite (n := n) hp hT (lift p T y) ⟨y, hy, rfl⟩
  have hZ0 := variationEDist_zero_self (n := n) (T := T) hp
  have hdX : locDist 0 T X.val (lift p T x) ≤ η :=
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top ((localEDist_zero_T _ _).trans_lt hXx).le).trans_eq
      (ENNReal.toReal_ofReal hη_pos.le))
  have hdY : locDist 0 T Y.val (lift p T y) ≤ η :=
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top ((localEDist_zero_T _ _).trans_lt hYy).le).trans_eq
      (ENNReal.toReal_ofReal hη_pos.le))
  have hdiff : variationEDist (cutSpliceInc X.val Y.val c) (cutSpliceInc (lift p T x) (lift p T y) c) ≤
      ENNReal.ofReal (ε / 2) := by
    rw [← localEDist_zero_T]
    refine (cutSplice_edist_simplified hp2 hX0 hfx hY0 hfy le_rfl hc0 hcT le_rfl).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hδ_le : locDist c T X.val (lift p T x) + locDist 0 c Y.val (lift p T y) ≤ 2 * η := by
      have h1 := (locDist_mono hp hX0 hfx hc0 le_rfl).trans hdX
      have h2 := (locDist_mono hp hY0 hfy le_rfl hcT).trans hdY
      linarith
    have hLx : locDist 0 T (lift p T x) 0 ≤ locDist 0 T X.val 0 + 1 := by
      have h1 := locDist_triangle hp hfx hX0 hZ0 0 T
      rw [locDist_comm hp 0 T (lift p T x) X.val] at h1
      linarith [hdX, hη_le1]
    have hLy : locDist 0 T (lift p T y) 0 ≤ locDist 0 T Y.val 0 + 1 := by
      have h1 := locDist_triangle hp hfy hY0 hZ0 0 T
      rw [locDist_comm hp 0 T (lift p T y) Y.val] at h1
      linarith [hdY, hη_le1]
    have hM_le : 1 + locDist 0 T X.val 0 + locDist 0 T (lift p T x) 0 +
        locDist 0 T Y.val 0 + locDist 0 T (lift p T y) 0 +
        (locDist c T X.val (lift p T x) + locDist 0 c Y.val (lift p T y)) ≤ M₀ := by
      dsimp [M₀]; linarith [hLx, hLy, hδ_le, hη_le1]
    have h2η : 2 * η ≤ (ε / (4 * (K * M₀))) ^ (⌊p⌋₊ : ℝ) := by
      have : η ≤ ((ε / (4 * (K * M₀))) ^ (⌊p⌋₊ : ℝ)) / 2 := min_le_right _ _
      linarith
    have hpow_le : (locDist c T X.val (lift p T x) + locDist 0 c Y.val (lift p T y)) ^ (1 / (⌊p⌋₊ : ℝ)) ≤
        ε / (4 * (K * M₀)) := by
      calc _ ≤ ((ε / (4 * (K * M₀))) ^ (⌊p⌋₊ : ℝ)) ^ (1 / (⌊p⌋₊ : ℝ)) :=
            Real.rpow_le_rpow (add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _))
              (hδ_le.trans h2η) (by positivity)
        _ = ε / (4 * (K * M₀)) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hNpos.ne', Real.rpow_one]
    calc K * _ * _
        ≤ K * M₀ * (ε / (4 * (K * M₀))) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hM_le (by dsimp [K]; positivity)) hpow_le
            (Real.rpow_nonneg (add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)) _) hKM_pos.le
      _ = ε / 4 := mul_div_cancel_factor (K * M₀) ε 4 hKM_pos.ne'
      _ ≤ ε / 2 := by linarith
  obtain ⟨Z, hZ, hZ_close⟩ := smooth_cutSplice_mem_closure hp2 hT hx hy hc0 hcT
    (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.2 (by linarith))
  refine ⟨Z, hZ, (variationEDist_triangle hp (cutSpliceInc X.val Y.val c) (cutSpliceInc (lift p T x) (lift p T y) c) Z).trans_lt ?_⟩
  refine (ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdiff) hdiff hZ_close).trans_le ?_
  rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
  have : ε / 2 + ε / 2 = ε := by ring
  rw [this]; exact hε_d.le

def geomCutSplice (hp2 : 2 ≤ p) (hT : 0 < T) (X Y : Geometric n p T)
    (c : ℝ) (hc0 : 0 ≤ c) (hcT : c ≤ T) : Geometric n p T :=
  ⟨cutSpliceInc X.val Y.val c, cutSplice_mem_geometric hp2 hT X Y hc0 hcT⟩

def clampCut (T t : ℝ) : ℝ := max 0 (min 1 t) * T

lemma clampCut_nonneg {T : ℝ} (hT : 0 < T) (t : ℝ) : 0 ≤ clampCut T t :=
  mul_nonneg (le_max_left _ _) hT.le

lemma clampCut_le_T {T : ℝ} (hT : 0 < T) (t : ℝ) : clampCut T t ≤ T := by
  unfold clampCut
  have h1 : max 0 (min 1 t) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  nlinarith

lemma continuous_clampCut (T : ℝ) : Continuous (clampCut T) :=
  (continuous_const.max (continuous_const.min continuous_id)).mul continuous_const

def geomSplice (hp2 : 2 ≤ p) (hT : 0 < T) (X Y : Geometric n p T) (t : ℝ) : Geometric n p T :=
  geomCutSplice hp2 hT X Y (clampCut T t) (clampCut_nonneg hT t) (clampCut_le_T hT t)

lemma geomCutSplice_moving_cut_le (hp2 : 2 ≤ p) (hT : 0 < T)
    (X Y : Geometric n p T) {c₁ c₂ : ℝ} (hc1 : 0 ≤ c₁) (h12 : c₁ ≤ c₂) (hc2 : c₂ ≤ T) :
    let W₁ := geomCutSplice hp2 hT X Y c₁ hc1 (h12.trans hc2)
    let W₂ := geomCutSplice hp2 hT X Y c₂ (hc1.trans h12) hc2
    let η := locDist c₁ c₂ X.val 0 + locDist c₁ c₂ Y.val 0
    let K := 3 * ((⌊p⌋₊ : ℝ) + 1)
    let M₁ := 1 + locDist 0 T X.val 0 + 3 * locDist 0 T Y.val 0 + η
    let dY := K * M₁ * η ^ (1 / (⌊p⌋₊ : ℝ))
    let M₂ := 1 + 2 * locDist 0 T X.val 0 + locDist 0 T W₁.val 0 + locDist 0 T Y.val 0 + dY
    @dist (Geometric n p T) (geometricMetric n p T (by linarith) hT).toDist W₁ W₂ ≤
      K * M₂ * dY ^ (1 / (⌊p⌋₊ : ℝ)) := by
  have hp : 1 ≤ p := by linarith
  intro W₁ W₂ η K M₁ dY M₂
  have hX0 := geometric_finite hp hT X
  have hY0 := geometric_finite hp hT Y
  have hW10 := geometric_finite hp hT W₁
  have hZ0 := variationEDist_zero_self (n := n) (T := T) hp
  -- Step 1: bound locDist 0 c₂ W₁.val Y.val ≤ dY at cut c₁!
  have hdY_le : locDist 0 c₂ W₁.val Y.val ≤ dY := by
    have hY_eq : Y.val = cutSpliceInc Y.val Y.val c₁ :=
      (cutSpliceInc_self hp hT Y hc1 (h12.trans hc2)).symm
    have hcongr : locDist 0 c₂ W₁.val Y.val =
        locDist 0 c₂ (cutSpliceInc X.val Y.val c₁) (cutSpliceInc Y.val Y.val c₁) :=
      locDist_congr_on (fun _ _ _ _ _ => rfl)
        (fun j w I _ _ => congr_fun (congr_fun (congr_fun hY_eq j) w) I)
    rw [hcongr]
    refine (cutSplice_bound_simplified hp2 hX0 hY0 hY0 hY0 le_rfl hc1 h12 hc2).trans ?_
    have hδ1 : locDist c₁ c₂ X.val Y.val + locDist 0 c₁ Y.val Y.val ≤ η := by
      rw [locDist_self hp, add_zero]
      calc locDist c₁ c₂ X.val Y.val
          ≤ locDist c₁ c₂ X.val 0 + locDist c₁ c₂ 0 Y.val := locDist_triangle hp hX0 hZ0 hY0 c₁ c₂
        _ = η := by rw [locDist_comm hp c₁ c₂ 0 Y.val]
    have hM1_le : 1 + locDist 0 T X.val 0 + locDist 0 T Y.val 0 +
        locDist 0 T Y.val 0 + locDist 0 T Y.val 0 +
        (locDist c₁ c₂ X.val Y.val + locDist 0 c₁ Y.val Y.val) ≤ M₁ := by
      dsimp [M₁]; linarith [hδ1]
    have hη_nn : 0 ≤ η := add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)
    have hK_nn : (0 : ℝ) ≤ 3 * ((⌊p⌋₊ : ℝ) + 1) := by positivity
    apply mul_le_mul (mul_le_mul_of_nonneg_left hM1_le hK_nn)
      (Real.rpow_le_rpow (add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)) hδ1 (by positivity))
      (Real.rpow_nonneg (add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)) _)
      (mul_nonneg hK_nn (by linarith [locDist_nonneg 0 T X.val 0, locDist_nonneg 0 T Y.val 0, hη_nn]))
  -- Step 2: notice W₁.val = cutSpliceInc X.val W₁.val c₂!
  have hW1_eq : W₁.val = cutSpliceInc X.val W₁.val c₂ := by
    have hself := (cutSpliceInc_self hp hT W₁ (hc1.trans h12) hc2).symm
    refine hself.trans ?_
    funext j w I
    unfold cutSpliceInc
    split_ifs with h1 h2
    · rfl
    · change W₁.val j w I = X.val j w I
      dsimp [W₁, geomCutSplice, cutSpliceInc]
      have hn1 : ¬ (I.val.2 ≤ c₁) := not_le.mpr (lt_of_le_of_lt (h12.trans h2) I.property.2.1)
      have hp2' : c₁ ≤ I.val.1 := h12.trans h2
      simp [hn1, hp2']
    · push_neg at h1 h2
      simp only [tMul]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      -- Need incTAlg W₁.val c₂ I.val.2 ((List.ofFn w).drop i) = incTAlg X.val c₂ I.val.2 ((List.ofFn w).drop i)
      set v := (List.ofFn w).drop i
      by_cases hv0 : v = []
      · simp [hv0, incTAlg_nil]
      · have hseg : 0 ≤ c₂ ∧ c₂ < I.val.2 ∧ I.val.2 ≤ T := ⟨hc1.trans h12, h1, I.property.2.2⟩
        by_cases hlen : v.length - 1 < ⌊p⌋₊
        · simp only [incTAlg, dif_neg hv0, dif_pos hseg, dif_pos hlen]
          dsimp [W₁, geomCutSplice, cutSpliceInc]
          have hn1' : ¬ (I.val.2 ≤ c₁) := not_le.mpr (lt_of_le_of_lt h12 h1)
          simp [hn1', h12]
        · simp [incTAlg, hv0, hseg, hlen]
  rw [← locDist_zero_T_geometric hp hT W₁ W₂]
  have hcongr2 : locDist 0 T W₁.val W₂.val =
      locDist 0 T (cutSpliceInc X.val W₁.val c₂) (cutSpliceInc X.val Y.val c₂) :=
    locDist_congr_on (fun j w I _ _ => congr_fun (congr_fun (congr_fun hW1_eq j) w) I)
      (fun _ _ _ _ _ => rfl)
  rw [hcongr2]
  refine (cutSplice_bound_simplified hp2 hX0 hX0 hW10 hY0 le_rfl (hc1.trans h12) hc2 le_rfl).trans ?_
  have hδ2 : locDist c₂ T X.val X.val + locDist 0 c₂ W₁.val Y.val ≤ dY := by
    rw [locDist_self hp, zero_add]; exact hdY_le
  have hM2_le : 1 + locDist 0 T X.val 0 + locDist 0 T X.val 0 +
      locDist 0 T W₁.val 0 + locDist 0 T Y.val 0 +
      (locDist c₂ T X.val X.val + locDist 0 c₂ W₁.val Y.val) ≤ M₂ := by
    dsimp [M₂]; linarith [hδ2]
  have hdY_nn : 0 ≤ dY := (locDist_nonneg _ _ _ _).trans hdY_le
  have hK_nn2 : (0 : ℝ) ≤ 3 * ((⌊p⌋₊ : ℝ) + 1) := by positivity
  apply mul_le_mul (mul_le_mul_of_nonneg_left hM2_le hK_nn2)
    (Real.rpow_le_rpow (add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)) hδ2 (by positivity))
    (Real.rpow_nonneg (add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)) _)
    (mul_nonneg hK_nn2 (by linarith [locDist_nonneg 0 T X.val 0, locDist_nonneg 0 T W₁.val 0, locDist_nonneg 0 T Y.val 0, hdY_nn]))

theorem geometric_splicing_props (hp2 : 2 ≤ p) (hT : 0 < T) :
    let mInst : MetricSpace (Geometric n p T) := geometricMetric n p T (by linarith) hT
    let tInst : TopologicalSpace (Geometric n p T) := mInst.toUniformSpace.toTopologicalSpace
    @Continuous (Geometric n p T × Geometric n p T × ℝ) (Geometric n p T)
      (@instTopologicalSpaceProd _ _ tInst (@instTopologicalSpaceProd _ _ tInst inferInstance)) tInst
      (fun z => geomSplice hp2 hT z.1 z.2.1 z.2.2) ∧
    (∀ (x y : Geometric n p T) (t : ℝ), t ≤ 0 → geomSplice hp2 hT x y t = x) ∧
    (∀ (x y : Geometric n p T) (t : ℝ), 1 ≤ t → geomSplice hp2 hT x y t = y) ∧
    (∀ x : Geometric n p T, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ u v : Geometric n p T, @dist _ mInst.toDist u x < δ → @dist _ mInst.toDist v x < δ →
        ∀ t : ℝ, @dist _ mInst.toDist (geomSplice hp2 hT u v t) x < ε) := by
  have hp : 1 ≤ p := by linarith
  let mInst : MetricSpace (Geometric n p T) := geometricMetric n p T hp hT
  letI : MetricSpace (Geometric n p T) := mInst
  letI : UniformSpace (Geometric n p T) := mInst.toUniformSpace
  letI : TopologicalSpace (Geometric n p T) := mInst.toUniformSpace.toTopologicalSpace
  have hN2 : 2 ≤ ⌊p⌋₊ := Nat.le_floor hp2
  have hNpos : (0 : ℝ) < ⌊p⌋₊ := by exact_mod_cast (show 0 < ⌊p⌋₊ by omega)
  let Z0 : Geometric n p T := zeroGeometric n p T hp
  let K : ℝ := 3 * ((⌊p⌋₊ : ℝ) + 1)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  -- Helper: fixed-cut distance bound on Geometric n p T
  have hfixed : ∀ (U₁ U₂ V₁ V₂ : Geometric n p T) (c : ℝ) (hc0 : 0 ≤ c) (hcT : c ≤ T),
      dist (geomCutSplice hp2 hT U₁ V₁ c hc0 hcT) (geomCutSplice hp2 hT U₂ V₂ c hc0 hcT) ≤
        K * (1 + dist U₁ Z0 + dist U₂ Z0 + dist V₁ Z0 + dist V₂ Z0 + (dist U₁ U₂ + dist V₁ V₂)) *
        (dist U₁ U₂ + dist V₁ V₂) ^ (1 / (⌊p⌋₊ : ℝ)) := by
    intro U₁ U₂ V₁ V₂ c hc0 hcT
    rw [← locDist_zero_T_geometric hp hT]
    have h1 := cutSplice_bound_simplified hp2 (geometric_finite hp hT U₁) (geometric_finite hp hT U₂)
      (geometric_finite hp hT V₁) (geometric_finite hp hT V₂) le_rfl hc0 hcT le_rfl
    refine h1.trans ?_
    have hδ : locDist c T U₁.val U₂.val + locDist 0 c V₁.val V₂.val ≤ dist U₁ U₂ + dist V₁ V₂ := by
      rw [← locDist_zero_T_geometric hp hT U₁ U₂, ← locDist_zero_T_geometric hp hT V₁ V₂]
      exact add_le_add (locDist_mono hp (geometric_finite hp hT U₁) (geometric_finite hp hT U₂) hc0 le_rfl)
        (locDist_mono hp (geometric_finite hp hT V₁) (geometric_finite hp hT V₂) le_rfl hcT)
    have hM : 1 + locDist 0 T U₁.val 0 + locDist 0 T U₂.val 0 + locDist 0 T V₁.val 0 + locDist 0 T V₂.val 0 +
        (locDist c T U₁.val U₂.val + locDist 0 c V₁.val V₂.val) ≤
        1 + dist U₁ Z0 + dist U₂ Z0 + dist V₁ Z0 + dist V₂ Z0 + (dist U₁ U₂ + dist V₁ V₂) := by
      have hZ : ∀ W : Geometric n p T, locDist 0 T W.val 0 = dist W Z0 := fun W =>
        locDist_zero_T_geometric hp hT W Z0
      rw [hZ, hZ, hZ, hZ]; linarith [hδ]
    apply mul_le_mul (mul_le_mul_of_nonneg_left hM hK_pos.le)
      (Real.rpow_le_rpow (add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)) hδ (by positivity))
      (Real.rpow_nonneg (add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)) _)
      (by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Joint continuity of geomSplice
    rw [continuous_iff_continuousAt]
    rintro ⟨X₀, Y₀, t₀⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    let c₀ := clampCut T t₀
    have hc0 : 0 ≤ c₀ := clampCut_nonneg hT t₀
    have hcT : c₀ ≤ T := clampCut_le_T hT t₀
    -- Bound 1: fixed-cut perturbation for dist X X₀ < δ₁, dist Y Y₀ < δ₁ (δ₁ ≤ 1)
    let Mf : ℝ := 1 + 2 * dist X₀ Z0 + 2 * dist Y₀ Z0 + 4
    have hMf_pos : 0 < K * Mf := mul_pos hK_pos (by dsimp [Mf]; positivity)
    let δ₁ : ℝ := min 1 (((ε / (4 * (K * Mf))) ^ (⌊p⌋₊ : ℝ)) / 2)
    have hδ₁_pos : 0 < δ₁ := lt_min zero_lt_one (div_pos (Real.rpow_pos_of_pos (div_pos hε (by positivity)) _) two_pos)
    -- Bound 2: moving-cut perturbation for |c - c₀| < η₀
    -- First note for any c ∈ [0, T], dist (geomCutSplice X₀ Y₀ c) Z0 ≤ dist X₀ Z0 + K * (1 + 2 * dist X₀ Z0 + 2 * dist Y₀ Z0 + 2 * dist Y₀ X₀) * (dist Y₀ X₀ + 1)!
    let Wbound : ℝ := dist X₀ Z0 + K * (2 + 3 * dist X₀ Z0 + 2 * dist Y₀ Z0 + dist X₀ Y₀) * (1 + dist X₀ Y₀)
    let Mm1 : ℝ := 1 + dist X₀ Z0 + 3 * dist Y₀ Z0 + 2
    let Mm2 : ℝ := 1 + 2 * dist X₀ Z0 + Wbound + dist Y₀ Z0 + 2
    have hMm2_pos : 0 < K * Mm2 := by
      have hWb : 0 ≤ Wbound := by dsimp [Wbound]; positivity
      exact mul_pos hK_pos (by dsimp [Mm2]; positivity)
    let dY_target : ℝ := min 1 ((ε / (4 * (K * Mm2))) ^ (⌊p⌋₊ : ℝ))
    have hdYt_pos : 0 < dY_target := lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos hε (by positivity)) _)
    have hMm1_pos : 0 < K * Mm1 := mul_pos hK_pos (by dsimp [Mm1]; positivity)
    let η_target : ℝ := min 1 ((dY_target / (2 * (K * Mm1))) ^ (⌊p⌋₊ : ℝ))
    have hηt_pos : 0 < η_target := lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos hdYt_pos (by positivity)) _)
    obtain ⟨ηX, hηX_pos, hηX⟩ := geometric_local_small hp hT X₀ (ε := η_target / 2) (by linarith)
    obtain ⟨ηY, hηY_pos, hηY⟩ := geometric_local_small hp hT Y₀ (ε := η_target / 2) (by linarith)
    have hclamp_cont : ContinuousAt (clampCut T) t₀ := (continuous_clampCut T).continuousAt
    rw [Metric.continuousAt_iff] at hclamp_cont
    obtain ⟨δt, hδt_pos, hδt⟩ := hclamp_cont (min ηX ηY) (lt_min hηX_pos hηY_pos)
    refine ⟨min δ₁ δt, lt_min hδ₁_pos hδt_pos, ?_⟩
    rintro ⟨X, Y, t⟩ hdist
    rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at hdist
    have hdist1 : dist X X₀ < δ₁ := lt_of_lt_of_le hdist.1 (min_le_left _ _)
    have hdist2 : dist Y Y₀ < δ₁ := lt_of_lt_of_le hdist.2.1 (min_le_left _ _)
    have hdist3 : dist t t₀ < δt := lt_of_lt_of_le hdist.2.2 (min_le_right _ _)
    let c := clampCut T t
    have hc_0 : 0 ≤ c := clampCut_nonneg hT t
    have hc_T : c ≤ T := clampCut_le_T hT t
    -- Triangle inequality: split into fixed-cut at c and moving-cut from c to c₀
    calc dist (geomSplice hp2 hT X Y t) (geomSplice hp2 hT X₀ Y₀ t₀)
        ≤ dist (geomCutSplice hp2 hT X Y c hc_0 hc_T) (geomCutSplice hp2 hT X₀ Y₀ c hc_0 hc_T) +
          dist (geomCutSplice hp2 hT X₀ Y₀ c hc_0 hc_T) (geomCutSplice hp2 hT X₀ Y₀ c₀ hc0 hcT) :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
          apply add_lt_add
          · -- Fixed cut at c:
            have h1 := hfixed X X₀ Y Y₀ c hc_0 hc_T
            refine lt_of_le_of_lt h1 ?_
            have hδ₁_le1 : δ₁ ≤ 1 := min_le_left _ _
            have hXZ : dist X Z0 ≤ dist X₀ Z0 + 1 := by
              have := dist_triangle X X₀ Z0; linarith [hdist1.le, hδ₁_le1]
            have hYZ : dist Y Z0 ≤ dist Y₀ Z0 + 1 := by
              have := dist_triangle Y Y₀ Z0; linarith [hdist2.le, hδ₁_le1]
            have hsum_le : dist X X₀ + dist Y Y₀ ≤ 2 * δ₁ := by linarith
            have hM_le : 1 + dist X Z0 + dist X₀ Z0 + dist Y Z0 + dist Y₀ Z0 + (dist X X₀ + dist Y Y₀) ≤ Mf := by
              dsimp [Mf]; linarith
            have h2δ : 2 * δ₁ ≤ (ε / (4 * (K * Mf))) ^ (⌊p⌋₊ : ℝ) := by
              have : δ₁ ≤ ((ε / (4 * (K * Mf))) ^ (⌊p⌋₊ : ℝ)) / 2 := min_le_right _ _
              linarith
            have hpow : (dist X X₀ + dist Y Y₀) ^ (1 / (⌊p⌋₊ : ℝ)) ≤ ε / (4 * (K * Mf)) := by
              calc _ ≤ ((ε / (4 * (K * Mf))) ^ (⌊p⌋₊ : ℝ)) ^ (1 / (⌊p⌋₊ : ℝ)) :=
                    Real.rpow_le_rpow (add_nonneg dist_nonneg dist_nonneg) (hsum_le.trans h2δ) (by positivity)
                _ = ε / (4 * (K * Mf)) := by
                    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hNpos.ne', Real.rpow_one]
            calc K * _ * _
                ≤ K * Mf * (ε / (4 * (K * Mf))) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hM_le hK_pos.le) hpow
                    (Real.rpow_nonneg (add_nonneg dist_nonneg dist_nonneg) _) hMf_pos.le
              _ = ε / 4 := mul_div_cancel_factor (K * Mf) ε 4 hMf_pos.ne'
              _ < ε / 2 := by linarith
          · -- Moving cut between c and c₀:
            have hcc₀ : |c - c₀| < min ηX ηY := by simpa [Real.dist_eq, c, c₀] using hδt hdist3
            let c₁ := min c c₀
            let c₂ := max c c₀
            have hc1_0 : 0 ≤ c₁ := le_min hc_0 hc0
            have h12 : c₁ ≤ c₂ := min_le_max
            have hc2_T : c₂ ≤ T := max_le hc_T hcT
            have hlen_c : c₂ - c₁ < min ηX ηY := by
              rcases le_total c c₀ with hle | hge
              · simp only [c₁, c₂, min_eq_left hle, max_eq_right hle]
                rw [abs_of_nonpos (sub_nonpos.2 hle), neg_sub] at hcc₀; exact hcc₀
              · simp only [c₁, c₂, min_eq_right hge, max_eq_left hge]
                rw [abs_of_nonneg (sub_nonneg.2 hge)] at hcc₀; exact hcc₀
            have hdist_eq : dist (geomCutSplice hp2 hT X₀ Y₀ c hc_0 hc_T) (geomCutSplice hp2 hT X₀ Y₀ c₀ hc0 hcT) =
                dist (geomCutSplice hp2 hT X₀ Y₀ c₁ hc1_0 (h12.trans hc2_T))
                  (geomCutSplice hp2 hT X₀ Y₀ c₂ (hc1_0.trans h12) hc2_T) := by
              rcases le_total c c₀ with hle | hge
              · have h1 : geomCutSplice hp2 hT X₀ Y₀ c₁ hc1_0 (h12.trans hc2_T) =
                    geomCutSplice hp2 hT X₀ Y₀ c hc_0 hc_T := by
                  ext j w I; simp [geomCutSplice, c₁, min_eq_left hle]
                have h2 : geomCutSplice hp2 hT X₀ Y₀ c₂ (hc1_0.trans h12) hc2_T =
                    geomCutSplice hp2 hT X₀ Y₀ c₀ hc0 hcT := by
                  ext j w I; simp [geomCutSplice, c₂, max_eq_right hle]
                rw [h1, h2]
              · have h1 : geomCutSplice hp2 hT X₀ Y₀ c₁ hc1_0 (h12.trans hc2_T) =
                    geomCutSplice hp2 hT X₀ Y₀ c₀ hc0 hcT := by
                  ext j w I; simp [geomCutSplice, c₁, min_eq_right hge]
                have h2 : geomCutSplice hp2 hT X₀ Y₀ c₂ (hc1_0.trans h12) hc2_T =
                    geomCutSplice hp2 hT X₀ Y₀ c hc_0 hc_T := by
                  ext j w I; simp [geomCutSplice, c₂, max_eq_left hge]
                rw [h1, h2, dist_comm]
            rw [hdist_eq]
            have hmov := geomCutSplice_moving_cut_le hp2 hT X₀ Y₀ hc1_0 h12 hc2_T
            refine lt_of_le_of_lt hmov ?_
            set W₁ := geomCutSplice hp2 hT X₀ Y₀ c₁ hc1_0 (h12.trans hc2_T)
            set η := locDist c₁ c₂ X₀.val 0 + locDist c₁ c₂ Y₀.val 0
            have hη_lt : η < η_target := by
              have h1 := hηX c₁ c₂ hc1_0 h12 hc2_T (lt_of_lt_of_le hlen_c (min_le_left _ _))
              have h2 := hηY c₁ c₂ hc1_0 h12 hc2_T (lt_of_lt_of_le hlen_c (min_le_right _ _))
              dsimp [η]; linarith
            have hη_le1 : η ≤ 1 := hη_lt.le.trans (min_le_left _ _)
            have hZ : ∀ W : Geometric n p T, locDist 0 T W.val 0 = dist W Z0 := fun W =>
              locDist_zero_T_geometric hp hT W Z0
            have hW1_Z0 : dist W₁ Z0 ≤ Wbound := by
              have hself : X₀ = geomCutSplice hp2 hT X₀ X₀ c₁ hc1_0 (h12.trans hc2_T) :=
                Subtype.ext (cutSpliceInc_self hp hT X₀ hc1_0 (h12.trans hc2_T)).symm
              have hWX : dist W₁ X₀ ≤ K * (1 + dist X₀ Z0 + dist X₀ Z0 + dist Y₀ Z0 + dist X₀ Z0 + (0 + dist Y₀ X₀)) *
                  (0 + dist Y₀ X₀) ^ (1 / (⌊p⌋₊ : ℝ)) := by
                have hf := hfixed X₀ X₀ Y₀ X₀ c₁ hc1_0 (h12.trans hc2_T)
                rw [← hself] at hf
                simpa [dist_self] using hf
              have hrpow_le : (dist Y₀ X₀) ^ (1 / (⌊p⌋₊ : ℝ)) ≤ 1 + dist X₀ Y₀ := by
                rw [dist_comm Y₀ X₀]
                by_cases hle1 : dist X₀ Y₀ ≤ 1
                · exact (Real.rpow_le_one dist_nonneg hle1 (by positivity)).trans (by linarith [dist_nonneg (x := X₀) (y := Y₀)])
                · have hgt1 : 1 ≤ dist X₀ Y₀ := le_of_not_ge hle1
                  have hN1_r : (1 : ℝ) ≤ (⌊p⌋₊ : ℝ) := by exact_mod_cast (show 1 ≤ ⌊p⌋₊ by omega)
                  exact (Real.rpow_le_rpow_of_exponent_le hgt1 (div_le_one_of_le₀ hN1_r hNpos.le)).trans
                    (by rw [Real.rpow_one]; linarith)
              have hWX2 : dist W₁ X₀ ≤ K * (2 + 3 * dist X₀ Z0 + 2 * dist Y₀ Z0 + dist X₀ Y₀) * (1 + dist X₀ Y₀) := by
                rw [zero_add] at hWX
                refine hWX.trans (mul_le_mul ?_ hrpow_le (Real.rpow_nonneg dist_nonneg _) (by positivity))
                apply mul_le_mul_of_nonneg_left _ hK_pos.le
                rw [dist_comm Y₀ X₀]
                linarith [dist_nonneg (x := X₀) (y := Z0), dist_nonneg (x := Y₀) (y := Z0)]
              calc dist W₁ Z0 ≤ dist W₁ X₀ + dist X₀ Z0 := dist_triangle _ _ _
                _ ≤ Wbound := by dsimp [Wbound]; linarith
            have hdY_le : K * (1 + locDist 0 T X₀.val 0 + 3 * locDist 0 T Y₀.val 0 + η) * η ^ (1 / (⌊p⌋₊ : ℝ)) ≤
                dY_target := by
              rw [hZ X₀, hZ Y₀]
              have hM1_le : 1 + dist X₀ Z0 + 3 * dist Y₀ Z0 + η ≤ Mm1 := by dsimp [Mm1]; linarith
              have hη_pow : η ^ (1 / (⌊p⌋₊ : ℝ)) ≤ dY_target / (2 * (K * Mm1)) := by
                calc η ^ (1 / (⌊p⌋₊ : ℝ))
                    ≤ ((dY_target / (2 * (K * Mm1))) ^ (⌊p⌋₊ : ℝ)) ^ (1 / (⌊p⌋₊ : ℝ)) :=
                      Real.rpow_le_rpow (add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _))
                        (hη_lt.le.trans (min_le_right _ _)) (by positivity)
                  _ = dY_target / (2 * (K * Mm1)) := by
                      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hNpos.ne', Real.rpow_one]
              calc K * (1 + dist X₀ Z0 + 3 * dist Y₀ Z0 + η) * η ^ (1 / (⌊p⌋₊ : ℝ))
                  ≤ K * Mm1 * (dY_target / (2 * (K * Mm1))) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hM1_le hK_pos.le) hη_pow
                      (Real.rpow_nonneg (add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)) _) hMm1_pos.le
                _ = dY_target / 2 := mul_div_cancel_factor (K * Mm1) dY_target 2 hMm1_pos.ne'
                _ ≤ dY_target := by linarith
            set dY := K * (1 + locDist 0 T X₀.val 0 + 3 * locDist 0 T Y₀.val 0 + η) * η ^ (1 / (⌊p⌋₊ : ℝ))
            have hdY_nn : 0 ≤ dY := by
              dsimp [dY]
              have hη_nn : 0 ≤ η := add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)
              have h1_nn : 0 ≤ 1 + locDist 0 T X₀.val 0 + 3 * locDist 0 T Y₀.val 0 + η := by
                linarith [locDist_nonneg 0 T X₀.val 0, locDist_nonneg 0 T Y₀.val 0, hη_nn]
              exact mul_nonneg (mul_nonneg hK_pos.le h1_nn) (Real.rpow_nonneg hη_nn _)
            have hdY_le1 : dY ≤ 1 := hdY_le.trans (min_le_left _ _)
            have hM2_le : 1 + 2 * locDist 0 T X₀.val 0 + locDist 0 T W₁.val 0 + locDist 0 T Y₀.val 0 + dY ≤ Mm2 := by
              rw [hZ X₀, hZ W₁, hZ Y₀]
              dsimp [Mm2]; linarith [hW1_Z0, hdY_le1]
            have hdY_pow : dY ^ (1 / (⌊p⌋₊ : ℝ)) ≤ ε / (4 * (K * Mm2)) := by
              calc dY ^ (1 / (⌊p⌋₊ : ℝ))
                  ≤ ((ε / (4 * (K * Mm2))) ^ (⌊p⌋₊ : ℝ)) ^ (1 / (⌊p⌋₊ : ℝ)) :=
                    Real.rpow_le_rpow hdY_nn (hdY_le.trans (min_le_right _ _)) (by positivity)
                _ = ε / (4 * (K * Mm2)) := by
                    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hNpos.ne', Real.rpow_one]
            calc K * _ * dY ^ (1 / (⌊p⌋₊ : ℝ))
                ≤ K * Mm2 * (ε / (4 * (K * Mm2))) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hM2_le hK_pos.le) hdY_pow
                    (Real.rpow_nonneg hdY_nn _) hMm2_pos.le
              _ = ε / 4 := mul_div_cancel_factor (K * Mm2) ε 4 hMm2_pos.ne'
              _ < ε / 2 := by linarith
      _ = ε := by ring
  · -- t ≤ 0
    intro x y t ht
    apply Subtype.ext
    have hc : clampCut T t = 0 := by
      simp [clampCut, max_eq_left ((min_le_right 1 t).trans ht)]
    change cutSpliceInc x.val y.val (clampCut T t) = x.val
    rw [hc, cutSpliceInc_zero]
  · -- 1 ≤ t
    intro x y t ht
    apply Subtype.ext
    have hc : clampCut T t = T := by
      simp [clampCut, min_eq_left ht]
    change cutSpliceInc x.val y.val (clampCut T t) = y.val
    rw [hc, cutSpliceInc_T]
  · -- Diagonal uniformity
    intro x ε hε
    let Mf : ℝ := 1 + 4 * dist x Z0 + 4
    have hMf_pos : 0 < K * Mf := mul_pos hK_pos (by dsimp [Mf]; positivity)
    let δ : ℝ := min 1 (((ε / (2 * (K * Mf))) ^ (⌊p⌋₊ : ℝ)) / 2)
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (Real.rpow_pos_of_pos (div_pos hε (by positivity)) _) two_pos)
    refine ⟨δ, hδ_pos, fun u v hu hv t => ?_⟩
    let c := clampCut T t
    have hc_0 := clampCut_nonneg hT t
    have hc_T := clampCut_le_T hT t
    have hx_self : x = geomCutSplice hp2 hT x x c hc_0 hc_T :=
      Subtype.ext (cutSpliceInc_self hp hT x hc_0 hc_T).symm
    calc dist (geomSplice hp2 hT u v t) x
        = dist (geomCutSplice hp2 hT u v c hc_0 hc_T) (geomCutSplice hp2 hT x x c hc_0 hc_T) := by
          conv_rhs => rw [← hx_self]
          rfl
      _ ≤ K * (1 + dist u Z0 + dist x Z0 + dist v Z0 + dist x Z0 + (dist u x + dist v x)) *
          (dist u x + dist v x) ^ (1 / (⌊p⌋₊ : ℝ)) := hfixed u x v x c hc_0 hc_T
      _ < ε := by
          have hδ_le1 : δ ≤ 1 := min_le_left _ _
          have huZ : dist u Z0 ≤ dist x Z0 + 1 := by have := dist_triangle u x Z0; linarith [hu.le, hδ_le1]
          have hvZ : dist v Z0 ≤ dist x Z0 + 1 := by have := dist_triangle v x Z0; linarith [hv.le, hδ_le1]
          have hM_le : 1 + dist u Z0 + dist x Z0 + dist v Z0 + dist x Z0 + (dist u x + dist v x) ≤ Mf := by
            dsimp [Mf]; linarith [hu.le, hv.le, hδ_le1]
          have h2δ : dist u x + dist v x ≤ (ε / (2 * (K * Mf))) ^ (⌊p⌋₊ : ℝ) := by
            have : δ ≤ ((ε / (2 * (K * Mf))) ^ (⌊p⌋₊ : ℝ)) / 2 := min_le_right _ _
            linarith [hu.le, hv.le]
          have hpow : (dist u x + dist v x) ^ (1 / (⌊p⌋₊ : ℝ)) ≤ ε / (2 * (K * Mf)) := by
            calc _ ≤ ((ε / (2 * (K * Mf))) ^ (⌊p⌋₊ : ℝ)) ^ (1 / (⌊p⌋₊ : ℝ)) :=
                  Real.rpow_le_rpow (add_nonneg dist_nonneg dist_nonneg) h2δ (by positivity)
              _ = ε / (2 * (K * Mf)) := by
                  rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hNpos.ne', Real.rpow_one]
          calc K * _ * _
              ≤ K * Mf * (ε / (2 * (K * Mf))) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hM_le hK_pos.le) hpow
                  (Real.rpow_nonneg (add_nonneg dist_nonneg dist_nonneg) _) hMf_pos.le
            _ = ε / 2 := mul_div_cancel_factor (K * Mf) ε 2 hMf_pos.ne'
            _ < ε := by linarith

end SmoothCutAndSplicing

section PulsesConstruction

variable {n : ℕ} {p T : ℝ}

def dyadicTime (T : ℝ) (k : ℕ) : ℝ := T / ((2 : ℝ) ^ (k + 1))

lemma dyadicTime_pos {T : ℝ} (hT : 0 < T) (k : ℕ) : 0 < dyadicTime T k :=
  div_pos hT (by positivity)

lemma dyadicTime_le_half {T : ℝ} (hT : 0 < T) (k : ℕ) : dyadicTime T k ≤ T / 2 := by
  unfold dyadicTime
  apply div_le_div_of_nonneg_left hT.le two_pos
  calc (2 : ℝ) = (2 : ℝ) ^ 1 := by ring
    _ ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)

lemma dyadicTime_lt_T {T : ℝ} (hT : 0 < T) (k : ℕ) : dyadicTime T k < T :=
  (dyadicTime_le_half hT k).trans_lt (by linarith)

lemma dyadicTime_succ (T : ℝ) (k : ℕ) : dyadicTime T k = 2 * dyadicTime T (k + 1) := by
  unfold dyadicTime
  rw [pow_succ' (2 : ℝ) (k + 1)]
  have h2 : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
  field_simp [h2]

lemma dyadicTime_anti {T : ℝ} (hT : 0 < T) {m k : ℕ} (hmk : m ≤ k) :
    dyadicTime T k ≤ dyadicTime T m := by
  unfold dyadicTime
  exact div_le_div_of_nonneg_left hT.le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hmk))

def pulseUnit (T : ℝ) (hn : 1 ≤ n) (m : ℕ) : Fin n → ℝ → ℝ :=
  let h := dyadicTime T (m + 1)
  fun i u =>
    if i = ⟨0, hn⟩ then
      Real.smoothTransition (u / h) * (1 - Real.smoothTransition ((u - h) / h))
    else 0

lemma pulseUnit_smooth (T : ℝ) (hn : 1 ≤ n) (m : ℕ) (i : Fin n) :
    ContDiff ℝ ∞ (pulseUnit T hn m i) := by
  unfold pulseUnit
  split_ifs
  · exact (smoothTransition_smooth.comp (contDiff_id.div_const _)).mul
      ((contDiff_const (c := (1 : ℝ))).sub (smoothTransition_smooth.comp
        ((contDiff_id.sub (contDiff_const (c := dyadicTime T (m + 1)))).div_const _)))
  · exact contDiff_const

lemma pulseUnit_zero_left {T : ℝ} (hT : 0 < T) (hn : 1 ≤ n) (m : ℕ) (i : Fin n)
    {u : ℝ} (hu : u ≤ 0) : pulseUnit T hn m i u = 0 := by
  unfold pulseUnit
  split_ifs
  · have hs : u / dyadicTime T (m + 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hu (dyadicTime_pos hT (m + 1)).le
    simp [Real.smoothTransition.zero_of_nonpos hs]
  · rfl

lemma pulseUnit_zero_right {T : ℝ} (hT : 0 < T) (hn : 1 ≤ n) (m : ℕ) (i : Fin n)
    {u : ℝ} (hu : dyadicTime T m ≤ u) : pulseUnit T hn m i u = 0 := by
  unfold pulseUnit
  split_ifs
  · have h2 : dyadicTime T m = 2 * dyadicTime T (m + 1) := dyadicTime_succ T m
    have hs : 1 ≤ (u - dyadicTime T (m + 1)) / dyadicTime T (m + 1) :=
      (one_le_div (dyadicTime_pos hT (m + 1))).mpr (by linarith)
    simp [Real.smoothTransition.one_of_one_le hs]
  · rfl

lemma pulseUnit_at_succ {T : ℝ} (hT : 0 < T) (hn : 1 ≤ n) (m : ℕ) :
    pulseUnit T hn m ⟨0, hn⟩ (dyadicTime T (m + 1)) = 1 := by
  unfold pulseUnit
  simp only [ite_true]
  have hpos : 0 < dyadicTime T (m + 1) := dyadicTime_pos hT (m + 1)
  rw [div_self hpos.ne', sub_self, zero_div, Real.smoothTransition.one, Real.smoothTransition.zero]
  ring

lemma pulseUnit_pos_of_gt {T : ℝ} (hT : 0 < T) (hn : 1 ≤ n) {m k : ℕ} (hmk : m < k) :
    0 < pulseUnit T hn m ⟨0, hn⟩ (dyadicTime T k) := by
  unfold pulseUnit
  simp only [ite_true]
  have hle : dyadicTime T k ≤ dyadicTime T (m + 1) := dyadicTime_anti hT hmk
  have hpos_k : 0 < dyadicTime T k := dyadicTime_pos hT k
  have hpos_m : 0 < dyadicTime T (m + 1) := dyadicTime_pos hT (m + 1)
  have hs2 : (dyadicTime T k - dyadicTime T (m + 1)) / dyadicTime T (m + 1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hpos_m.le
  rw [Real.smoothTransition.zero_of_nonpos hs2, sub_zero, mul_one]
  have hratio : 0 < dyadicTime T k / dyadicTime T (m + 1) := div_pos hpos_k hpos_m
  have hne0 : Real.smoothTransition (dyadicTime T k / dyadicTime T (m + 1)) ≠ 0 := by
    intro hz
    exact not_le.mpr hratio (Real.smoothTransition.zero_iff_nonpos.mp hz)
  exact lt_of_le_of_ne (Real.smoothTransition.nonneg _) (Ne.symm hne0)

lemma pathVar1_pulseUnit_le {T : ℝ} (hT : 0 < T) (hn : 1 ≤ n) (m : ℕ)
    {Mφ : ℝ} (hMφ1 : 1 ≤ Mφ) (hMφ : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ Mφ) :
    pathVar1 (pulseUnit T hn m) 0 T ≤ 4 * Mφ := by
  have hsm := pulseUnit_smooth T hn m
  have hc : Continuous (fun r => ∑ i : Fin n, |deriv (pulseUnit T hn m i) r|) :=
    continuous_finset_sum _ fun i _ => ((hsm i).continuous_deriv (by simp)).abs
  let tm := dyadicTime T m
  let h := dyadicTime T (m + 1)
  have htm_le : tm ≤ T := (dyadicTime_lt_T hT m).le
  have htm_eq : tm = 2 * h := dyadicTime_succ T m
  have hh_pos : 0 < h := dyadicTime_pos hT (m + 1)
  unfold pathVar1
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := tm)
    (hc.intervalIntegrable 0 tm) (hc.intervalIntegrable tm T)]
  have hright : ∫ r in tm..T, ∑ i : Fin n, |deriv (pulseUnit T hn m i) r| = 0 := by
    have hlt : tm < T := dyadicTime_lt_T hT m
    have heq : ∫ r in tm..T, ∑ i : Fin n, |deriv (pulseUnit T hn m i) r| = ∫ _ in tm..T, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      have hr' : r ∈ Set.Icc tm T := by simpa [Set.uIcc_of_le hlt.le] using hr
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [deriv_eq_zero_of_const_on (hsm i) hlt (fun u hu => ?_) r hr', abs_zero]
      rw [pulseUnit_zero_right hT hn m i hu.1, pulseUnit_zero_right hT hn m i le_rfl]
    rw [heq]; simp
  rw [hright, add_zero]
  have hder_bd : ∀ r ∈ Set.Icc 0 tm, ∑ i : Fin n, |deriv (pulseUnit T hn m i) r| ≤ 2 * Mφ / h := by
    intro r _
    have hsum_single : ∑ i : Fin n, |deriv (pulseUnit T hn m i) r| =
        |deriv (pulseUnit T hn m ⟨0, hn⟩) r| := by
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · intro i _ hne
        have hi0 : pulseUnit T hn m i = fun _ => 0 := by
          funext u; simp [pulseUnit, hne]
        rw [hi0, deriv_const, abs_zero]
      · simp
    rw [hsum_single]
    have hf_eq : pulseUnit T hn m ⟨0, hn⟩ =
        fun u => Real.smoothTransition (u / h) * (1 - Real.smoothTransition ((u - h) / h)) := by
      funext u; simp [pulseUnit, h]
    rw [hf_eq]
    have hu1 : HasDerivAt (fun u : ℝ => u / h) (1 / h) r := by
      simpa using (hasDerivAt_id r).div_const h
    have hu2 : HasDerivAt (fun u : ℝ => (u - h) / h) (1 / h) r := by
      simpa using ((hasDerivAt_id r).sub_const h).div_const h
    have hd1 : HasDerivAt (fun u => Real.smoothTransition (u / h))
        (deriv Real.smoothTransition (r / h) * (1 / h)) r :=
      hasDerivAt_smoothTransition_comp hu1
    have hd2_inner : HasDerivAt (fun u => Real.smoothTransition ((u - h) / h))
        (deriv Real.smoothTransition ((r - h) / h) * (1 / h)) r :=
      hasDerivAt_smoothTransition_comp hu2
    have hd2 : HasDerivAt (fun u => 1 - Real.smoothTransition ((u - h) / h))
        (- (deriv Real.smoothTransition ((r - h) / h) * (1 / h))) r :=
      hd2_inner.const_sub (1 : ℝ)
    have hdmul : HasDerivAt
        (fun u => Real.smoothTransition (u / h) * (1 - Real.smoothTransition ((u - h) / h)))
        (deriv Real.smoothTransition (r / h) * (1 / h) * (1 - Real.smoothTransition ((r - h) / h)) +
         Real.smoothTransition (r / h) * (- (deriv Real.smoothTransition ((r - h) / h) * (1 / h)))) r :=
      hd1.mul hd2
    rw [hdmul.deriv]
    have hb1 : |deriv Real.smoothTransition (r / h) * (1 / h) * (1 - Real.smoothTransition ((r - h) / h))| ≤
        Mφ / h := by
      rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hh_pos),
        abs_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _))]
      have h1 : 1 - Real.smoothTransition ((r - h) / h) ≤ 1 := by
        linarith [Real.smoothTransition.nonneg ((r - h) / h)]
      calc |deriv Real.smoothTransition (r / h)| * (1 / h) * (1 - Real.smoothTransition ((r - h) / h))
          ≤ Mφ * (1 / h) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hMφ _) (by positivity)) h1
              (sub_nonneg.2 (Real.smoothTransition.le_one _)) (by positivity)
        _ = Mφ / h := by ring
    have hb2 : |Real.smoothTransition (r / h) * (- (deriv Real.smoothTransition ((r - h) / h) * (1 / h)))| ≤
        Mφ / h := by
      rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _),
        abs_of_pos (one_div_pos.mpr hh_pos)]
      calc Real.smoothTransition (r / h) * (|deriv Real.smoothTransition ((r - h) / h)| * (1 / h))
          ≤ 1 * (Mφ * (1 / h)) :=
            mul_le_mul (Real.smoothTransition.le_one _)
              (mul_le_mul_of_nonneg_right (hMφ _) (by positivity)) (by positivity) zero_le_one
        _ = Mφ / h := by ring
    calc |deriv Real.smoothTransition (r / h) * (1 / h) * (1 - Real.smoothTransition ((r - h) / h)) +
          Real.smoothTransition (r / h) * (- (deriv Real.smoothTransition ((r - h) / h) * (1 / h)))|
        ≤ Mφ / h + Mφ / h := (abs_add_le _ _).trans (add_le_add hb1 hb2)
      _ = 2 * Mφ / h := by ring
  calc ∫ r in (0 : ℝ)..tm, ∑ i : Fin n, |deriv (pulseUnit T hn m i) r|
      ≤ ∫ _ in (0 : ℝ)..tm, (2 * Mφ / h) :=
        intervalIntegral.integral_mono_on (dyadicTime_pos hT m).le
          (hc.intervalIntegrable 0 tm) intervalIntegrable_const hder_bd
    _ = tm * (2 * Mφ / h) := by simp; ring
    _ = 4 * Mφ := by have hh_ne : h ≠ 0 := hh_pos.ne'; rw [htm_eq]; field_simp [hh_ne]; ring

def pulseGeom (hp : 1 ≤ p) (T : ℝ) (hn : 1 ≤ n) (m : ℕ) (a : ℝ) : Geometric n p T :=
  smoothToGeometric hp ⟨fun i u => a * pulseUnit T hn m i u,
    fun i => contDiff_const.mul (pulseUnit_smooth T hn m i)⟩

lemma continuous_pulseGeom (hp : 1 ≤ p) (hT : 0 < T) (hn : 1 ≤ n) (m : ℕ) :
    @Continuous ℝ (Geometric n p T) inferInstance
      (geometricMetric n p T hp hT).toUniformSpace.toTopologicalSpace
      (pulseGeom hp T hn m) := by
  letI : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  refine cont_comp_explicit inferInstance (smoothPathTopology n T)
    (geometricMetric n p T hp hT).toUniformSpace.toTopologicalSpace
    (g := smoothToGeometric hp)
    (f := fun a : ℝ => (⟨fun i u => a * pulseUnit T hn m i u,
      fun i => contDiff_const.mul (pulseUnit_smooth T hn m i)⟩ : SmoothPaths n))
    (continuous_smoothToGeometric_metric (n := n) (p := p) (T := T) hp hT) ?_
  unfold smoothPathTopology
  refine continuous_induced_rng.mpr ?_
  have hlin : (derivativeData n T ∘ fun a : ℝ =>
      (⟨fun i u => a * pulseUnit T hn m i u,
        fun i => contDiff_const.mul (pulseUnit_smooth T hn m i)⟩ : SmoothPaths n)) =
      fun a : ℝ => a • derivativeData n T (⟨pulseUnit T hn m, pulseUnit_smooth T hn m⟩ : SmoothPaths n) := by
    funext a
    ext t i
    simp only [Function.comp_apply, derivativeData, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
      Pi.smul_apply, smul_eq_mul]
    exact (((pulseUnit_smooth T hn m i).differentiable (by simp) t.val).hasDerivAt.const_mul a).deriv
  rw [hlin]
  exact continuous_id.smul continuous_const

theorem geometric_pulses_exists (hn : 1 ≤ n) (hp2 : 2 ≤ p) (hT : 0 < T) :
    let mInst : MetricSpace (Geometric n p T) := geometricMetric n p T (by linarith) hT
    ∃ (put : ℕ → Geometric n p T → ℝ → Geometric n p T)
      (level : ℕ → Geometric n p T → ℝ),
      (∀ m, @Continuous (Geometric n p T × ℝ) (Geometric n p T)
        (@instTopologicalSpaceProd _ _ mInst.toUniformSpace.toTopologicalSpace inferInstance)
        mInst.toUniformSpace.toTopologicalSpace (fun z => put m z.1 z.2)) ∧
      (∀ m x r, 0 < r → r ≤ 1 →
        level m (put m x r) = 0 ∧
        (∀ k > m, 0 < level k (put m x r)) ∧
        (@dist _ mInst.toDist (put m x r) x ≤ 1 → r ≤ level (m + 1) (put m x r))) ∧
      (∀ x : Geometric n p T, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
        ∀ m ≥ N, ∀ y, @dist _ mInst.toDist y x < δ →
          level m y < ε ∧
          ∀ r : ℝ, 0 < r → r ≤ 1 → @dist _ mInst.toDist (put m y r) y ≤ r / 4 + ε) := by
  have hp : 1 ≤ p := by linarith
  let mInst : MetricSpace (Geometric n p T) := geometricMetric n p T hp hT
  letI : MetricSpace (Geometric n p T) := mInst
  letI : UniformSpace (Geometric n p T) := mInst.toUniformSpace
  letI : TopologicalSpace (Geometric n p T) := mInst.toUniformSpace.toTopologicalSpace
  have hN2 : 2 ≤ ⌊p⌋₊ := Nat.le_floor hp2
  have hNpos : 0 < ⌊p⌋₊ := by omega
  have hNpos_r : (0 : ℝ) < ⌊p⌋₊ := by exact_mod_cast hNpos
  obtain ⟨Mφ, hMφ1, hMφ⟩ := exists_smoothTransition_deriv_bound
  let Z0 : Geometric n p T := zeroGeometric n p T hp
  let K : ℝ := 3 * ((⌊p⌋₊ : ℝ) + 1)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let B : ℝ := 96 * K * (4 * Mφ + 1)
  have hB2 : 2 ≤ B := by
    have : (1 : ℝ) ≤ K := by dsimp [K]; linarith [hNpos_r]
    dsimp [B]; nlinarith
  have hB_pos : 0 < B := by linarith
  let amp : Geometric n p T → ℝ → ℝ := fun X r =>
    (max 0 r / (B * (1 + dist X Z0))) ^ ⌊p⌋₊
  have hamp_cont : Continuous (fun z : Geometric n p T × ℝ => amp z.1 z.2) := by
    dsimp [amp]
    refine Continuous.pow ?_ ⌊p⌋₊
    refine Continuous.div (continuous_const.max continuous_snd) ?_ (fun z => ?_)
    · exact continuous_const.mul (continuous_const.add (continuous_fst.dist continuous_const))
    · have := dist_nonneg (x := z.1) (y := Z0); positivity
  have hpulseGeom_cont : ∀ m, Continuous (pulseGeom (p := p) hp T hn m) :=
    fun m => continuous_pulseGeom hp hT hn m
  let put : ℕ → Geometric n p T → ℝ → Geometric n p T := fun m X r =>
    geomCutSplice hp2 hT X (pulseGeom hp T hn m (amp X r)) (dyadicTime T m)
      (dyadicTime_pos hT m).le (dyadicTime_lt_T hT m).le
  let seg_tk : ∀ k : ℕ, Segment T := fun k =>
    ⟨(0, dyadicTime T k), ⟨le_rfl, dyadicTime_pos hT k, (dyadicTime_lt_T hT k).le⟩⟩
  let level : ℕ → Geometric n p T → ℝ := fun k Z =>
    B * (2 + dist Z Z0) *
      (max 0 (Z.val ⟨0, hNpos⟩ (fun _ => ⟨0, hn⟩) (seg_tk k))) ^ (1 / (⌊p⌋₊ : ℝ))
  have hput_coord : ∀ (m k : ℕ) (hmk : m ≤ k) (X : Geometric n p T) (r : ℝ),
      (put m X r).val ⟨0, hNpos⟩ (fun _ => ⟨0, hn⟩) (seg_tk k) =
        amp X r * pulseUnit T hn m ⟨0, hn⟩ (dyadicTime T k) := by
    intro m k hmk X r
    dsimp [put, geomCutSplice, cutSpliceInc]
    have hle : (seg_tk k).val.2 ≤ dyadicTime T m := dyadicTime_anti hT hmk
    rw [if_pos hle]
    dsimp [pulseGeom, smoothToGeometric, lift, coord, seg_tk]
    simp only [one_mul]
    have hsm : ContDiff ℝ ∞ (fun u => amp X r * pulseUnit T hn m ⟨0, hn⟩ u) :=
      contDiff_const.mul (pulseUnit_smooth T hn m ⟨0, hn⟩)
    have hftc := intervalIntegral.integral_deriv_eq_sub
      (fun u _ => (hsm.differentiable (by simp) u))
      ((hsm.continuous_deriv (by simp)).intervalIntegrable 0 (dyadicTime T k))
    rw [hftc, pulseUnit_zero_left hT hn m ⟨0, hn⟩ le_rfl, mul_zero, sub_zero]
  refine ⟨put, level, ?_, ?_, ?_⟩
  · -- 1. Continuity of put m
    intro m
    -- Reuse continuity of geomSplice at fixed t_norm = 2^{-(m+1)}!
    have heq : (fun z : Geometric n p T × ℝ => put m z.1 z.2) =
        (fun z : Geometric n p T × ℝ =>
          geomSplice hp2 hT z.1 (pulseGeom hp T hn m (amp z.1 z.2)) ((1 : ℝ) / ((2 : ℝ) ^ (m + 1)))) := by
      funext z
      apply Subtype.ext
      dsimp [put, geomSplice, geomCutSplice]
      have hclamp : clampCut T ((1 : ℝ) / ((2 : ℝ) ^ (m + 1))) = dyadicTime T m := by
        have hpos : (0 : ℝ) ≤ (1 : ℝ) / ((2 : ℝ) ^ (m + 1)) := by positivity
        have hle1 : (1 : ℝ) / ((2 : ℝ) ^ (m + 1)) ≤ 1 :=
          div_le_one_of_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by positivity)
        unfold clampCut dyadicTime
        rw [min_eq_right hle1, max_eq_right hpos]; ring
      rw [hclamp]
    rw [heq]
    exact (geometric_splicing_props hp2 hT).1.comp
      (continuous_fst.prodMk (((hpulseGeom_cont m).comp hamp_cont).prodMk continuous_const))
  · -- 2. Marker properties for 0 < r ≤ 1
    intro m X r hr0 hr1
    have hamp_pos : 0 < amp X r := by
      dsimp [amp]
      rw [max_eq_right hr0.le]
      have := dist_nonneg (x := X) (y := Z0)
      positivity
    refine ⟨?_, ?_, ?_⟩
    · -- level m (put m X r) = 0
      dsimp [level]
      rw [hput_coord m m le_rfl X r, pulseUnit_zero_right hT hn m ⟨0, hn⟩ le_rfl,
        mul_zero, max_self, Real.zero_rpow (by positivity), mul_zero]
    · -- ∀ k > m, 0 < level k (put m X r)
      intro k hmk
      dsimp [level]
      rw [hput_coord m k hmk.le X r]
      have hp_pos : 0 < amp X r * pulseUnit T hn m ⟨0, hn⟩ (dyadicTime T k) :=
        mul_pos hamp_pos (pulseUnit_pos_of_gt hT hn hmk)
      rw [max_eq_right hp_pos.le]
      have := dist_nonneg (x := put m X r) (y := Z0)
      positivity
    · -- dist (put m X r) X ≤ 1 → r ≤ level (m + 1) (put m X r)
      intro hdist_le1
      dsimp [level]
      rw [hput_coord m (m + 1) (Nat.le_succ m) X r, pulseUnit_at_succ hT hn m, mul_one]
      rw [max_eq_right hamp_pos.le]
      have hamp_root : (amp X r) ^ (1 / (⌊p⌋₊ : ℝ)) = r / (B * (1 + dist X Z0)) := by
        dsimp [amp]
        rw [max_eq_right hr0.le, ← Real.rpow_natCast,
          ← Real.rpow_mul (by have := dist_nonneg (x := X) (y := Z0); positivity),
          mul_one_div_cancel hNpos_r.ne', Real.rpow_one]
      rw [hamp_root]
      have htri : dist X Z0 ≤ 1 + dist (put m X r) Z0 := by
        have := dist_triangle X (put m X r) Z0
        rw [dist_comm X (put m X r)] at this
        linarith
      have hden_pos : 0 < 1 + dist X Z0 := by have := dist_nonneg (x := X) (y := Z0); positivity
      calc r = r * ((1 + dist X Z0) / (1 + dist X Z0)) := by rw [div_self hden_pos.ne', mul_one]
        _ ≤ r * ((2 + dist (put m X r) Z0) / (1 + dist X Z0)) :=
            mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right hden_pos).mpr (by linarith)) hr0.le
        _ = B * (2 + dist (put m X r) Z0) * (r / (B * (1 + dist X Z0))) := by
            have hB_ne : B ≠ 0 := hB_pos.ne'
            have hden_ne : 1 + dist X Z0 ≠ 0 := hden_pos.ne'
            field_simp [hB_ne, hden_ne]
  · -- 3. Local vanishing of level m y and dist (put m y r) y ≤ r / 4 + ε
    intro x ε hε
    let Lmax : ℝ := B * (3 + dist x Z0)
    have hLmax_pos : 0 < Lmax := by
      have := dist_nonneg (x := x) (y := Z0); dsimp [Lmax]; positivity
    let Mmax : ℝ := 6 * (2 + dist x Z0)
    have hKM_pos : 0 < K * Mmax := by
      have := dist_nonneg (x := x) (y := Z0); exact mul_pos hK_pos (by dsimp [Mmax]; positivity)
    let η_lvl : ℝ := (ε / (2 * Lmax)) ^ (⌊p⌋₊ : ℝ)
    let η_put : ℝ := (ε / (2 * (K * Mmax))) ^ (⌊p⌋₊ : ℝ)
    let η_all : ℝ := min 1 (min η_lvl η_put)
    have hη_all_pos : 0 < η_all := by
      dsimp [η_all, η_lvl, η_put]
      exact lt_min zero_lt_one (lt_min (Real.rpow_pos_of_pos (div_pos hε (by positivity)) _)
        (Real.rpow_pos_of_pos (div_pos hε (by positivity)) _))
    obtain ⟨τ, hτ_pos, hτ⟩ := geometric_local_small hp hT x (ε := η_all / 2) (by linarith)
    -- Pick N such that T / 2 ^ (N + 1) < τ
    obtain ⟨N, hN_pow⟩ := exists_pow_lt_of_lt_one (div_pos hτ_pos hT) (by norm_num : (1 / 2 : ℝ) < 1)
    let δ : ℝ := min 1 (η_all / 2)
    have hδ_pos : 0 < δ := lt_min zero_lt_one (by linarith)
    refine ⟨δ, hδ_pos, N, fun m hm y hyx => ?_⟩
    have hyx_1 : dist y x < 1 := lt_of_lt_of_le hyx (min_le_left _ _)
    have hyx_η : dist y x < η_all / 2 := lt_of_lt_of_le hyx (min_le_right _ _)
    have htm_lt_τ : dyadicTime T m < τ := by
      have h1 : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h2 : (1 / 2 : ℝ) ^ (m + 1) < τ / T := lt_of_le_of_lt h1 hN_pow
      have h3 := (mul_lt_mul_iff_right₀ hT).mpr h2
      have h4 : T * (1 / 2 : ℝ) ^ (m + 1) = dyadicTime T m := by
        unfold dyadicTime; rw [one_div_pow]; ring
      have h5 : T * (τ / T) = τ := mul_div_cancel₀ τ hT.ne'
      linarith
    have hy0 := geometric_finite hp hT y
    have hx0 := geometric_finite hp hT x
    have h00 := variationEDist_zero_self (n := n) (T := T) hp
    have hloc_y : locDist 0 (dyadicTime T m) y.val 0 < η_all := by
      have htri : locDist 0 (dyadicTime T m) y.val 0 ≤
          locDist 0 (dyadicTime T m) y.val x.val + locDist 0 (dyadicTime T m) x.val 0 :=
        locDist_triangle hp hy0 hx0 h00 0 (dyadicTime T m)
      have h1 : locDist 0 (dyadicTime T m) y.val x.val ≤ dist y x := by
        rw [← locDist_zero_T_geometric hp hT y x]
        exact locDist_mono hp hy0 hx0 le_rfl (dyadicTime_lt_T hT m).le
      have h2 : locDist 0 (dyadicTime T m) x.val 0 < η_all / 2 :=
        hτ 0 (dyadicTime T m) le_rfl (dyadicTime_pos hT m).le (dyadicTime_lt_T hT m).le
          (by simpa using htm_lt_τ)
      linarith
    refine ⟨?_, ?_⟩
    · -- level m y < ε
      dsimp [level]
      have hyZ : dist y Z0 ≤ dist x Z0 + 1 := by
        have := dist_triangle y x Z0; linarith [hyx_1.le]
      have hcoord_le : max 0 (y.val ⟨0, hNpos⟩ (fun _ => ⟨0, hn⟩) (seg_tk m)) ≤
          locDist 0 (dyadicTime T m) y.val 0 := by
        refine max_le (locDist_nonneg _ _ _ _) ?_
        have hsub := incTAlg_sub_le_locDist hp hy0 h00 le_rfl le_rfl (dyadicTime_pos hT m).le le_rfl
          (dyadicTime_lt_T hT m).le [⟨0, hn⟩] (by simp) (by simp; omega)
        have hinc0 : incTAlg (0 : Increments n p T) 0 (dyadicTime T m) [⟨0, hn⟩] = 0 := by
          simp only [incTAlg, List.cons_ne_nil, dif_neg, not_false_eq_true]
          split_ifs <;> rfl
        have hincy : incTAlg y.val 0 (dyadicTime T m) [⟨0, hn⟩] =
            y.val ⟨0, hNpos⟩ (fun _ => ⟨0, hn⟩) (seg_tk m) := by
          simpa using incTAlg_ofFn y.val ⟨0, hNpos⟩ (fun _ => ⟨0, hn⟩) (seg_tk m)
        rw [hinc0, sub_zero, hincy, List.length_singleton, pow_one] at hsub
        exact (le_abs_self _).trans hsub
      have hpow_le : (max 0 (y.val ⟨0, hNpos⟩ (fun _ => ⟨0, hn⟩) (seg_tk m))) ^ (1 / (⌊p⌋₊ : ℝ)) ≤
          ε / (2 * Lmax) := by
        calc _ ≤ (η_lvl) ^ (1 / (⌊p⌋₊ : ℝ)) :=
              Real.rpow_le_rpow (le_max_left _ _)
                (hcoord_le.trans (hloc_y.le.trans ((min_le_right _ _).trans (min_le_left _ _))))
                (by positivity)
          _ = ε / (2 * Lmax) := by
              dsimp [η_lvl]
              rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hNpos_r.ne', Real.rpow_one]
      calc B * (2 + dist y Z0) * _
          ≤ Lmax * (ε / (2 * Lmax)) :=
            mul_le_mul (by dsimp [Lmax]; nlinarith [hB_pos, hyZ]) hpow_le
              (Real.rpow_nonneg (le_max_left _ _) _) hLmax_pos.le
        _ = ε / 2 := by have hL_ne : Lmax ≠ 0 := hLmax_pos.ne'; field_simp [hL_ne]
        _ < ε := by linarith
    · -- ∀ r ∈ (0, 1], dist (put m y r) y ≤ r / 4 + ε
      intro r hr0 hr1
      let ρ : ℝ := r / (B * (1 + dist y Z0))
      have hρ_pos : 0 < ρ := by
        have := dist_nonneg (x := y) (y := Z0); dsimp [ρ]; positivity
      have hρ_le : ρ ≤ 1 / B := by
        dsimp [ρ]
        rw [div_le_div_iff₀ (by have := dist_nonneg (x := y) (y := Z0); positivity) hB_pos]
        have := dist_nonneg (x := y) (y := Z0); nlinarith
      have hamp_eq : amp y r = ρ ^ ⌊p⌋₊ := by
        dsimp [amp, ρ]; rw [max_eq_right hr0.le]
      let E : Geometric n p T := pulseGeom hp T hn m (amp y r)
      have hE0 := geometric_finite hp hT E
      have hE_var : locDist 0 T E.val 0 ≤ 4 * Mφ * ρ ^ ⌊p⌋₊ := by
        have hsm : ∀ i, ContDiff ℝ ∞ (fun u => amp y r * pulseUnit T hn m i u) :=
          fun i => contDiff_const.mul (pulseUnit_smooth T hn m i)
        have h1 : locDist 0 T E.val 0 ≤ pathVar1 (fun i u => amp y r * pulseUnit T hn m i u) 0 T :=
          locDist_lift_le_pathVar1 hp hsm hT.le
        have h2 : pathVar1 (fun i u => amp y r * pulseUnit T hn m i u) 0 T =
            |amp y r| * pathVar1 (pulseUnit T hn m) 0 T := by
          unfold pathVar1
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [(((pulseUnit_smooth T hn m i).differentiable (by simp) u).hasDerivAt.const_mul (amp y r)).deriv, abs_mul]
        rw [h2, hamp_eq, abs_of_pos (pow_pos hρ_pos _)] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_left (pathVar1_pulseUnit_le hT hn m hMφ1 hMφ)
          (pow_nonneg hρ_pos.le _)).trans_eq (by ring))
      have hE_le1 : locDist 0 T E.val 0 ≤ 1 := by
        have hρ1 : ρ ≤ 1 := hρ_le.trans (div_le_one_of_le₀ (by linarith) hB_pos.le)
        have hpow_le : ρ ^ ⌊p⌋₊ ≤ ρ := by
          calc ρ ^ ⌊p⌋₊ ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ_pos.le hρ1 (by omega)
            _ = ρ := pow_one ρ
        calc locDist 0 T E.val 0 ≤ 4 * Mφ * ρ := hE_var.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
          _ ≤ 4 * Mφ * (1 / B) := mul_le_mul_of_nonneg_left hρ_le (by positivity)
          _ ≤ 1 := by
              rw [mul_one_div]
              exact (div_le_one hB_pos).mpr (by dsimp [B]; have : (1 : ℝ) ≤ K := (by dsimp [K]; linarith [hNpos_r]); nlinarith)
      -- Compare put m y r = cutSpliceInc y E tm with y = cutSpliceInc y y tm!
      rw [← locDist_zero_T_geometric hp hT (put m y r) y]
      have hy_self : y.val = cutSpliceInc y.val y.val (dyadicTime T m) :=
        (cutSpliceInc_self hp hT y (dyadicTime_pos hT m).le (dyadicTime_lt_T hT m).le).symm
      have hcongr : locDist 0 T (put m y r).val y.val =
          locDist 0 T (cutSpliceInc y.val E.val (dyadicTime T m))
            (cutSpliceInc y.val y.val (dyadicTime T m)) :=
        locDist_congr_on (fun _ _ _ _ _ => rfl)
          (fun j w I _ _ => congr_fun (congr_fun (congr_fun hy_self j) w) I)
      rw [hcongr]
      have hcut := cutSplice_bound_simplified hp2 hy0 hy0 hE0 hy0 le_rfl
        (dyadicTime_pos hT m).le (dyadicTime_lt_T hT m).le le_rfl
      refine hcut.trans ?_
      set η_y := locDist 0 (dyadicTime T m) y.val 0
      have hδ_le : locDist (dyadicTime T m) T y.val y.val + locDist 0 (dyadicTime T m) E.val y.val ≤
          4 * Mφ * ρ ^ ⌊p⌋₊ + η_y := by
        rw [locDist_self hp, zero_add]
        calc locDist 0 (dyadicTime T m) E.val y.val
            ≤ locDist 0 (dyadicTime T m) E.val 0 + locDist 0 (dyadicTime T m) 0 y.val :=
              locDist_triangle hp hE0 h00 hy0 0 (dyadicTime T m)
          _ = locDist 0 (dyadicTime T m) E.val 0 + η_y := by
              rw [locDist_comm hp 0 (dyadicTime T m) 0 y.val]
          _ ≤ 4 * Mφ * ρ ^ ⌊p⌋₊ + η_y :=
              add_le_add ((locDist_mono hp hE0 h00 le_rfl (dyadicTime_lt_T hT m).le).trans hE_var) le_rfl
      have hηy_le1 : η_y ≤ 1 := hloc_y.le.trans (min_le_left _ _)
      have hZ : locDist 0 T y.val 0 = dist y Z0 := locDist_zero_T_geometric hp hT y Z0
      have hM_le : 1 + locDist 0 T y.val 0 + locDist 0 T y.val 0 +
          locDist 0 T E.val 0 + locDist 0 T y.val 0 +
          (locDist (dyadicTime T m) T y.val y.val + locDist 0 (dyadicTime T m) E.val y.val) ≤
          6 * (1 + dist y Z0) := by
        have hEy : locDist (dyadicTime T m) T y.val y.val + locDist 0 (dyadicTime T m) E.val y.val ≤ 2 := by
          have : 4 * Mφ * ρ ^ ⌊p⌋₊ ≤ 1 := by
            --Wait: we showed 4 * Mφ * ρ ^ ⌊p⌋₊ ≤ 1 inside hE_le1! Repeat cleanly:
            have hρ1 : ρ ≤ 1 := hρ_le.trans (div_le_one_of_le₀ (by linarith) hB_pos.le)
            calc 4 * Mφ * ρ ^ ⌊p⌋₊ ≤ 4 * Mφ * ρ ^ 1 :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ_pos.le hρ1 (by omega)) (by positivity)
              _ ≤ 4 * Mφ * (1 / B) := by rw [pow_one]; exact mul_le_mul_of_nonneg_left hρ_le (by positivity)
              _ ≤ 1 := by
                  rw [mul_one_div]
                  exact (div_le_one hB_pos).mpr (by dsimp [B]; have : (1 : ℝ) ≤ K := (by dsimp [K]; linarith [hNpos_r]); nlinarith)
          linarith [hδ_le, hηy_le1]
        rw [hZ]; linarith [hE_le1, hEy, dist_nonneg (x := y) (y := Z0)]
      have hpow_split : (locDist (dyadicTime T m) T y.val y.val + locDist 0 (dyadicTime T m) E.val y.val) ^
          (1 / (⌊p⌋₊ : ℝ)) ≤ (4 * Mφ + 1) * ρ + η_y ^ (1 / (⌊p⌋₊ : ℝ)) := by
        have hN1_r : (1 : ℝ) ≤ (⌊p⌋₊ : ℝ) := by exact_mod_cast (show 1 ≤ ⌊p⌋₊ by omega)
        have hexp1 : 1 / (⌊p⌋₊ : ℝ) ≤ 1 := div_le_one_of_le₀ hN1_r hNpos_r.le
        calc _ ≤ (4 * Mφ * ρ ^ ⌊p⌋₊ + η_y) ^ (1 / (⌊p⌋₊ : ℝ)) :=
              Real.rpow_le_rpow (add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)) hδ_le (by positivity)
          _ ≤ (4 * Mφ * ρ ^ ⌊p⌋₊) ^ (1 / (⌊p⌋₊ : ℝ)) + η_y ^ (1 / (⌊p⌋₊ : ℝ)) :=
              real_rpow_add_le (by positivity) (locDist_nonneg _ _ _ _) (by positivity) hexp1
          _ ≤ (4 * Mφ + 1) * ρ + η_y ^ (1 / (⌊p⌋₊ : ℝ)) := by
              refine add_le_add ?_ le_rfl
              rw [Real.mul_rpow (by positivity) (pow_nonneg hρ_pos.le _),
                ← Real.rpow_natCast ρ, ← Real.rpow_mul hρ_pos.le,
                mul_one_div_cancel hNpos_r.ne', Real.rpow_one]
              apply mul_le_mul_of_nonneg_right _ hρ_pos.le
              have h41 : 1 ≤ 4 * Mφ := by linarith
              calc (4 * Mφ) ^ (1 / (⌊p⌋₊ : ℝ)) ≤ (4 * Mφ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le h41 hexp1
                _ ≤ 4 * Mφ + 1 := by rw [Real.rpow_one]; linarith
      have hpart1 : K * (6 * (1 + dist y Z0)) * ((4 * Mφ + 1) * ρ) ≤ r / 4 := by
        have hden : 1 + dist y Z0 ≠ 0 := by have := dist_nonneg (x := y) (y := Z0); positivity
        have hB_ne : B ≠ 0 := hB_pos.ne'
        have heq : K * (6 * (1 + dist y Z0)) * ((4 * Mφ + 1) * ρ) =
            (6 * K * (4 * Mφ + 1) / B) * r := by
          dsimp [ρ]; field_simp [hB_ne, hden]
        rw [heq]
        have hB_eq : 6 * K * (4 * Mφ + 1) / B = 1 / 16 := by
          dsimp [B]
          have h1 : K * (4 * Mφ + 1) ≠ 0 := mul_ne_zero hK_pos.ne' (by linarith)
          field_simp [h1]; norm_num
        rw [hB_eq]; linarith
      have hpart2 : K * (6 * (1 + dist y Z0)) * η_y ^ (1 / (⌊p⌋₊ : ℝ)) ≤ ε := by
        have hyZ : dist y Z0 ≤ dist x Z0 + 1 := by
          have := dist_triangle y x Z0; linarith [hyx_1.le]
        have h6_le : 6 * (1 + dist y Z0) ≤ Mmax := by dsimp [Mmax]; linarith
        have hη_pow : η_y ^ (1 / (⌊p⌋₊ : ℝ)) ≤ ε / (2 * (K * Mmax)) := by
          calc η_y ^ (1 / (⌊p⌋₊ : ℝ))
              ≤ (η_put) ^ (1 / (⌊p⌋₊ : ℝ)) :=
                Real.rpow_le_rpow (locDist_nonneg _ _ _ _)
                  (hloc_y.le.trans ((min_le_right _ _).trans (min_le_right _ _))) (by positivity)
            _ = ε / (2 * (K * Mmax)) := by
                dsimp [η_put]
                rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hNpos_r.ne', Real.rpow_one]
        calc K * (6 * (1 + dist y Z0)) * η_y ^ (1 / (⌊p⌋₊ : ℝ))
            ≤ K * Mmax * (ε / (2 * (K * Mmax))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h6_le hK_pos.le) hη_pow
                (Real.rpow_nonneg (locDist_nonneg _ _ _ _) _) hKM_pos.le
          _ = ε / 2 := mul_div_cancel_factor (K * Mmax) ε 2 hKM_pos.ne'
          _ ≤ ε := by linarith
      calc K * _ * _
          ≤ K * (6 * (1 + dist y Z0)) * ((4 * Mφ + 1) * ρ + η_y ^ (1 / (⌊p⌋₊ : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hM_le hK_pos.le) hpow_split
              (Real.rpow_nonneg (add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)) _)
              (by have := dist_nonneg (x := y) (y := Z0); positivity)
        _ = K * (6 * (1 + dist y Z0)) * ((4 * Mφ + 1) * ρ) +
            K * (6 * (1 + dist y Z0)) * η_y ^ (1 / (⌊p⌋₊ : ℝ)) := by ring
        _ ≤ r / 4 + ε := add_le_add hpart1 hpart2

end PulsesConstruction

end
end AnalyticCore


namespace AnalyticCore

open OMA.S_mo_337031_c2
open OMA.P_mo_337031_c2
open RoughAlg
open Set Filter Function Metric Topology
open scoped ENNReal Topology ContDiff BigOperators Classical

noncomputable section

section BuildStepBoundsAndContinuity

variable {n : ℕ}

lemma pathVar1_concatList : ∀ (xs : List (Fin n → ℝ → ℝ)),
    (∀ x ∈ xs, IsFlatPath x) →
    pathVar1 (concatList xs) 0 1 = (xs.map fun x => pathVar1 x 0 1).sum
  | [], _ => by simp [concatList, pathVar1_zero]
  | x :: xs, h => by
    have hx := h x (by simp)
    have hxs : ∀ y ∈ xs, IsFlatPath y := fun y hy => h y (by simp [hy])
    simp only [concatList, List.map_cons, List.sum_cons]
    rw [pathVar1_concat hx (isFlatPath_concatList xs hxs), pathVar1_concatList xs hxs]

lemma pathVar1_signedGammaPath (w : List (Fin n)) (a : ℝ) :
    pathVar1 (signedGammaPath w a) 0 1 =
      |a| ^ ((w.length : ℝ)⁻¹) * pathVar1 (gammaPath w 1) 0 1 := by
  have hsmul : ∀ s : ℝ, gammaPath w s = fun i t => s * gammaPath w 1 i t := by
    intro s; funext i t; exact gammaPath_eq_smul w s i t
  unfold signedGammaPath
  split_ifs with ha
  · rw [abs_of_nonneg ha, hsmul, pathVar1_smul (isFlatPath_gammaPath w 1).smooth,
      abs_of_nonneg (Real.rpow_nonneg ha _)]
  · have hneg : 0 ≤ -a := by linarith
    have habs : |a| = -a := abs_of_neg (not_le.mp ha)
    rw [habs, pathVar1_rev (isFlatPath_gammaPath w _), hsmul,
      pathVar1_smul (isFlatPath_gammaPath w 1).smooth,
      abs_of_nonneg (Real.rpow_nonneg hneg _)]

lemma tPow_abs_le {u : TAlg n} {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ z : List (Fin n), |u z| ≤ B ^ z.length) :
    ∀ (m : ℕ) (v : List (Fin n)),
      |tPow u m v| ≤ ((v.length : ℝ) + 1) ^ m * B ^ v.length
  | 0, v => by
    by_cases hv : v = []
    · subst hv; simp [tPow, tOne]
    · simp [tPow, tOne, hv]; positivity
  | m + 1, v => by
    simp only [tPow, tMul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ Finset.range (v.length + 1), |tPow u m (v.take i) * u (v.drop i)|
        ≤ ∑ _ ∈ Finset.range (v.length + 1), ((v.length : ℝ) + 1) ^ m * B ^ v.length := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [abs_mul]
          have hi_le : i ≤ v.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have h1 := tPow_abs_le hB hu m (v.take i)
          have h2 := hu (v.drop i)
          have htk_le : ((v.take i).length : ℝ) + 1 ≤ (v.length : ℝ) + 1 := by
            have : (v.take i).length ≤ v.length := by simp
            exact_mod_cast Nat.succ_le_succ this
          have hlen_sum : (v.take i).length + (v.drop i).length = v.length := by
            simp [hi_le]
          calc |tPow u m (v.take i)| * |u (v.drop i)|
              ≤ (((v.take i).length : ℝ) + 1) ^ m * B ^ (v.take i).length * B ^ (v.drop i).length :=
                mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
            _ ≤ ((v.length : ℝ) + 1) ^ m * B ^ (v.take i).length * B ^ (v.drop i).length :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) htk_le m) (pow_nonneg hB _))
                  (pow_nonneg hB _)
            _ = ((v.length : ℝ) + 1) ^ m * B ^ v.length := by
                rw [mul_assoc, ← pow_add, hlen_sum]
      _ = ((v.length : ℝ) + 1) ^ (m + 1) * B ^ v.length := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          ring

lemma tInv_abs_le {S : TAlg n} {B : ℝ} (hB : 0 ≤ B) (hS0 : S [] = 1)
    (hS : ∀ z : List (Fin n), |S z| ≤ B ^ z.length) (v : List (Fin n)) :
    |tInv S v| ≤ ((v.length : ℝ) + 1) ^ (v.length + 1) * B ^ v.length := by
  have hu : ∀ z : List (Fin n), |((S - tOne : TAlg n) z)| ≤ B ^ z.length := by
    intro z
    by_cases hz : z = []
    · subst hz; change |S [] - tOne []| ≤ B ^ ([] : List (Fin n)).length; simp [tOne, hS0]
    · change |S z - tOne z| ≤ B ^ z.length; simpa [tOne, hz] using hS z
  unfold tInv
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ m ∈ Finset.range (v.length + 1), |(-1 : ℝ) ^ m * tPow (S - tOne) m v|
      ≤ ∑ _ ∈ Finset.range (v.length + 1), ((v.length : ℝ) + 1) ^ v.length * B ^ v.length := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm_le : m ≤ v.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        refine (tPow_abs_le hB hu m v).trans ?_
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) v.length]) hm_le)
          (pow_nonneg hB _)
    _ = ((v.length : ℝ) + 1) ^ (v.length + 1) * B ^ v.length := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring

lemma buildStep_congr : ∀ (k : ℕ) {g₁ g₂ : TAlg n},
    (∀ z : List (Fin n), z.length ≤ k → g₁ z = g₂ z) →
    buildStep k g₁ = buildStep k g₂
  | 0, _, _, _ => rfl
  | k + 1, g₁, g₂, h => by
    have hprev : buildStep k g₁ = buildStep k g₂ :=
      buildStep_congr k fun z hz => h z (hz.trans (Nat.le_succ k))
    dsimp [buildStep]
    rw [hprev]
    congr 1
    unfold stepPath
    congr 1
    refine List.map_congr_left fun w hw => ?_
    have hw_len : w.length = k + 1 := (mem_allWords n (k + 1) w).mp hw
    congr 1
    congr 1
    simp only [tMul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact h (w.drop i) (by simp [hw_len])

theorem exists_buildStep_var_const (n : ℕ) : ∀ (k : ℕ),
    ∃ Ck : ℝ, 1 ≤ Ck ∧ ∀ (g : TAlg n) (H : ℝ), 0 ≤ H → g [] = 1 →
      (∀ z : List (Fin n), z.length ≤ k → |g z| ≤ H ^ z.length) →
      pathVar1 (buildStep k g) 0 1 ≤ Ck * H
  | 0 => ⟨1, le_rfl, fun _ H hH _ _ => by simp [buildStep, pathVar1_zero, hH]⟩
  | k + 1 => by
    obtain ⟨Ck, hCk1, ih⟩ := exists_buildStep_var_const n k
    let D : ℝ := (((k + 1 : ℕ) : ℝ) + 1) ^ (k + 3) * Ck ^ (k + 1)
    have hD1 : 1 ≤ D := by
      dsimp [D]
      have h1 : (1 : ℝ) ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ (k + 3) :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)])
      have h2 : (1 : ℝ) ≤ Ck ^ (k + 1) := one_le_pow₀ hCk1
      nlinarith
    let Wsum : ℝ := (((allWords n (k + 1)).map fun w => pathVar1 (gammaPath w 1) 0 1)).sum
    have hWsum_nn : 0 ≤ Wsum :=
      List.sum_nonneg (by
        intro y hy
        rcases List.mem_map.mp hy with ⟨w, _, rfl⟩
        exact pathVar1_nonneg (isFlatPath_gammaPath w 1).smooth zero_le_one)
    let Cnext : ℝ := Ck + D ^ ((((k + 1 : ℕ) : ℝ))⁻¹) * Wsum
    refine ⟨Cnext, by dsimp [Cnext]; nlinarith [Real.rpow_nonneg ( zero_le_one.trans hD1 ) ((((k + 1 : ℕ) : ℝ))⁻¹)], ?_⟩
    intro g H hH hg0 hg
    set prev := buildStep k g
    have hprev_flat := isFlatPath_buildStep k g
    have hprev_var : pathVar1 prev 0 1 ≤ Ck * H :=
      ih g H hH hg0 fun z hz => hg z (hz.trans (Nat.le_succ k))
    set Sprev : TAlg n := fun z => lcoord prev 0 z 1
    have hSprev0 : Sprev [] = 1 := lcoord_nil prev 0 1
    have hSprev_bd : ∀ z : List (Fin n), |Sprev z| ≤ (Ck * H) ^ z.length := fun z =>
      (lcoord_abs_le_pathVar1 hprev_flat.smooth zero_le_one z 1 zero_le_one le_rfl).trans
        (pow_le_pow_left₀ (pathVar1_nonneg hprev_flat.smooth zero_le_one) hprev_var _)
    set R : TAlg n := tMul (tInv Sprev) g
    have hR_bd : ∀ w : List (Fin n), w.length = k + 1 → |R w| ≤ D * H ^ (k + 1) := by
      intro w hw
      simp only [R, tMul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [hw]
      calc ∑ i ∈ Finset.range (k + 1 + 1), |tInv Sprev (w.take i) * g (w.drop i)|
          ≤ ∑ _ ∈ Finset.range (k + 1 + 1),
              (((k + 1 : ℕ) : ℝ) + 1) ^ (k + 2) * Ck ^ (k + 1) * H ^ (k + 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_le : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have htk_len : (w.take i).length = i := by simp [hw, hi_le]
            have hdk_len : (w.drop i).length = k + 1 - i := by simp [hw]
            rw [abs_mul]
            have hinv := tInv_abs_le (mul_nonneg (zero_le_one.trans hCk1) hH) hSprev0 hSprev_bd (w.take i)
            rw [htk_len] at hinv
            have hg_d := hg (w.drop i) (by omega)
            rw [hdk_len] at hg_d
            have h1 : ((i : ℝ) + 1) ^ (i + 1) ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ (k + 2) := by
              have hbase : (i : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hi_le
              calc ((i : ℝ) + 1) ^ (i + 1)
                  ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ (i + 1) :=
                    pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) i]) hbase _
                _ ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ (k + 2) :=
                    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]) (by omega)
            have h2 : Ck ^ i ≤ Ck ^ (k + 1) := pow_le_pow_right₀ hCk1 hi_le
            calc |tInv Sprev (w.take i)| * |g (w.drop i)|
                ≤ (((i : ℝ) + 1) ^ (i + 1) * (Ck * H) ^ i) * H ^ (k + 1 - i) :=
                  mul_le_mul hinv hg_d (abs_nonneg _) (by positivity)
              _ = ((i : ℝ) + 1) ^ (i + 1) * Ck ^ i * (H ^ i * H ^ (k + 1 - i)) := by
                  rw [mul_pow]; ring
              _ = ((i : ℝ) + 1) ^ (i + 1) * Ck ^ i * H ^ (k + 1) := by
                  rw [← pow_add, show i + (k + 1 - i) = k + 1 by omega]
              _ ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ (k + 2) * Ck ^ (k + 1) * H ^ (k + 1) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul h1 h2 (pow_nonneg (zero_le_one.trans hCk1) _) (by positivity))
                    (pow_nonneg hH _)
        _ = D * H ^ (k + 1) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, D]
            push_cast; ring
    change pathVar1 (concatPath prev (stepPath (k + 1) R)) 0 1 ≤ Cnext * H
    rw [pathVar1_concat hprev_flat (isFlatPath_stepPath (k + 1) R)]
    have hstep_var : pathVar1 (stepPath (k + 1) R) 0 1 ≤ D ^ ((((k + 1 : ℕ) : ℝ))⁻¹) * Wsum * H := by
      unfold stepPath
      rw [pathVar1_concatList _ (fun x hx => by
        rcases List.mem_map.mp hx with ⟨w, _, rfl⟩
        exact isFlatPath_signedGammaPath w _), List.map_map]
      simp only [Function.comp_def]
      -- Bound each element of allWords n (k + 1) pointwise
      have hlist_le : ∀ (L : List (List (Fin n))),
          (∀ w ∈ L, w.length = k + 1) →
          (L.map (fun w => pathVar1 (signedGammaPath w (R w / ((k + 1 : ℕ) : ℝ))) 0 1)).sum ≤
          D ^ ((((k + 1 : ℕ) : ℝ))⁻¹) * (L.map (fun w => pathVar1 (gammaPath w 1) 0 1)).sum * H := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons w ws ihL =>
          intro hlen
          have hw : w.length = k + 1 := hlen w (by simp)
          simp only [List.map_cons, List.sum_cons]
          have hws := ihL fun u hu => hlen u (by simp [hu])
          rw [pathVar1_signedGammaPath, hw]
          have hdiv_le : |R w / ((k + 1 : ℕ) : ℝ)| ≤ D * H ^ (k + 1) := by
            rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
            exact (div_le_self (abs_nonneg _) (by exact_mod_cast (show 1 ≤ k + 1 by omega))).trans (hR_bd w hw)
          have hroot_le : |R w / ((k + 1 : ℕ) : ℝ)| ^ ((((k + 1 : ℕ) : ℝ))⁻¹) ≤
              D ^ ((((k + 1 : ℕ) : ℝ))⁻¹) * H := by
            calc _ ≤ (D * H ^ (k + 1)) ^ ((((k + 1 : ℕ) : ℝ))⁻¹) :=
                  Real.rpow_le_rpow (abs_nonneg _) hdiv_le (by positivity)
              _ = D ^ ((((k + 1 : ℕ) : ℝ))⁻¹) * H := by
                  rw [Real.mul_rpow (zero_le_one.trans hD1) (pow_nonneg hH _),
                    ← Real.rpow_natCast H, ← Real.rpow_mul hH,
                    mul_inv_cancel₀ (by positivity), Real.rpow_one]
          have hg_nn : 0 ≤ pathVar1 (gammaPath w 1) 0 1 :=
            pathVar1_nonneg (isFlatPath_gammaPath w 1).smooth zero_le_one
          have hterm : |R w / ((k + 1 : ℕ) : ℝ)| ^ ((((k + 1 : ℕ) : ℝ))⁻¹) * pathVar1 (gammaPath w 1) 0 1 ≤
              D ^ ((((k + 1 : ℕ) : ℝ))⁻¹) * pathVar1 (gammaPath w 1) 0 1 * H := by
            have := mul_le_mul_of_nonneg_right hroot_le hg_nn
            linarith
          linarith
      exact hlist_le (allWords n (k + 1)) fun w hw => (mem_allWords n (k + 1) w).mp hw
    dsimp [Cnext]
    linarith



lemma continuous_derivativeData_of_joint {α : Type*} [TopologicalSpace α]
    (T : ℝ) (f : α → Fin n → ℝ → ℝ) (hsm : ∀ a i, ContDiff ℝ ∞ (f a i))
    (hjoint : ∀ i, Continuous (fun p : α × ℝ => deriv (f p.1 i) p.2)) :
    letI : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
    Continuous (fun a : α => derivativeData n T (⟨f a, hsm a⟩ : SmoothPaths n)) := by
  letI : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  rw [continuous_iff_continuousAt]
  intro a₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hpoint : Continuous (fun p : α × Set.Icc (0 : ℝ) T =>
      dist (derivativeData n T (⟨f p.1, hsm p.1⟩ : SmoothPaths n) p.2)
        (derivativeData n T (⟨f a₀, hsm a₀⟩ : SmoothPaths n) p.2)) := by
    refine Continuous.dist ?_ ?_
    · exact continuous_pi fun i => (hjoint i).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    · exact continuous_pi fun i => (hjoint i).comp (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))
  have hev := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := a₀)
    (P := fun a t => dist (derivativeData n T (⟨f a, hsm a⟩ : SmoothPaths n) t)
      (derivativeData n T (⟨f a₀, hsm a₀⟩ : SmoothPaths n) t) < ε)
    fun t _ => hpoint.continuousAt.eventually (gt_mem_nhds (by simp [hε]))
  filter_upwards [hev] with a ha
  exact (ContinuousMap.dist_lt_iff hε).mpr fun t => ha t (Set.mem_univ t)

lemma continuous_lcoord_at_one_of_joint {α : Type*} [TopologicalSpace α]
    (f : α → Fin n → ℝ → ℝ) (hsm : ∀ a i, ContDiff ℝ ∞ (f a i))
    (hjoint : ∀ i, Continuous (fun p : α × ℝ => deriv (f p.1 i) p.2))
    (w : List (Fin n)) :
    Continuous (fun a : α => lcoord (f a) 0 w 1) := by
  let p' : ℝ := max 1 (w.length : ℝ)
  have hp' : 1 ≤ p' := le_max_left _ _
  have hw' : w.length ≤ ⌊p'⌋₊ := Nat.le_floor (le_max_right _ _)
  letI : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hsm_map : @Continuous α (SmoothPaths n) inferInstance (smoothPathTopology n 1)
      (fun a : α => (⟨f a, hsm a⟩ : SmoothPaths n)) := by
    unfold smoothPathTopology
    exact continuous_induced_rng.mpr (continuous_derivativeData_of_joint 1 f hsm hjoint)
  have hgeom_map : @Continuous α (Geometric n p' 1) inferInstance
      (geometricMetric n p' 1 hp' zero_lt_one).toUniformSpace.toTopologicalSpace
      (fun a => smoothToGeometric (T := 1) hp' (⟨f a, hsm a⟩ : SmoothPaths n)) :=
    cont_comp_explicit inferInstance (smoothPathTopology n 1)
      (geometricMetric n p' 1 hp' zero_lt_one).toUniformSpace.toTopologicalSpace
      (g := smoothToGeometric (T := 1) hp') (f := fun a => (⟨f a, hsm a⟩ : SmoothPaths n))
      (continuous_smoothToGeometric_metric (n := n) (p := p') (T := 1) hp' zero_lt_one) hsm_map
  have hinc : Continuous (fun a : α => incTAlg (smoothToGeometric (T := 1) hp' (⟨f a, hsm a⟩ : SmoothPaths n)).val 0 1 w) :=
    cont_comp_explicit inferInstance
      (geometricMetric n p' 1 hp' zero_lt_one).toUniformSpace.toTopologicalSpace inferInstance
      (g := fun X : Geometric n p' 1 => incTAlg X.val 0 1 w)
      (f := fun a => smoothToGeometric (T := 1) hp' (⟨f a, hsm a⟩ : SmoothPaths n))
      (continuous_incTAlg (n := n) (p := p') (T := 1) hp' zero_lt_one 0 1 w) hgeom_map
  have heq : (fun a : α => incTAlg (smoothToGeometric (T := 1) hp' (⟨f a, hsm a⟩ : SmoothPaths n)).val 0 1 w) =
      (fun a : α => lcoord (f a) 0 w 1) := by
    funext a
    exact incTAlg_lift le_rfl zero_le_one le_rfl w hw'
  rwa [heq] at hinc

lemma deriv_flat_left {x : Fin n → ℝ → ℝ} (hx : IsFlatPath x) (i : Fin n) {t : ℝ} (ht : t ≤ 0) :
    deriv (x i) t = 0 := by
  apply deriv_eq_zero_of_const_on (hx.smooth i) (a := t - 1) (b := 0) (by linarith)
  · intro r hr; rw [hx.zero_left i r hr.2, hx.zero_left i (t - 1) (by linarith)]
  · exact ⟨by linarith, ht⟩

lemma deriv_flat_right {x : Fin n → ℝ → ℝ} (hx : IsFlatPath x) (i : Fin n) {t : ℝ} (ht : 1 ≤ t) :
    deriv (x i) t = 0 := by
  apply deriv_eq_zero_of_const_on (hx.smooth i) (a := 1) (b := t + 1) (by linarith)
  · intro r hr; rw [hx.const_right i r hr.1, hx.const_right i 1 le_rfl]
  · exact ⟨ht, by linarith⟩

lemma deriv_concatPath_all {x y : Fin n → ℝ → ℝ}
    (hx : ∀ i, ContDiff ℝ ∞ (x i)) (hy : ∀ i, ContDiff ℝ ∞ (y i)) (i : Fin n) (t : ℝ) :
    deriv (concatPath x y i) t = 2 * deriv (x i) (2 * t) + 2 * deriv (y i) (2 * t - 1) := by
  have hd1 : HasDerivAt (fun τ : ℝ => x i (2 * τ)) (deriv (x i) (2 * t) * 2) t :=
    ((hx i).differentiable (by simp) (2 * t)).hasDerivAt.comp t
      (by simpa using (hasDerivAt_id t).const_mul (2 : ℝ))
  have hd2 : HasDerivAt (fun τ : ℝ => y i (2 * τ - 1)) (deriv (y i) (2 * t - 1) * 2) t :=
    ((hy i).differentiable (by simp) (2 * t - 1)).hasDerivAt.comp t
      (by simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (1 : ℝ))
  have hsum : HasDerivAt (concatPath x y i) (deriv (x i) (2 * t) * 2 + deriv (y i) (2 * t - 1) * 2) t :=
    hd1.add hd2
  rw [hsum.deriv]; ring

lemma deriv_signedGammaPath_all (w : List (Fin n)) (hw : w ≠ []) (c : ℝ) (i : Fin n) (t : ℝ) :
    deriv (signedGammaPath w c i) t =
      (max 0 c) ^ ((w.length : ℝ)⁻¹) * deriv (gammaPath w 1 i) t +
      (max 0 (-c)) ^ ((w.length : ℝ)⁻¹) * deriv (revPath (gammaPath w 1) i) t := by
  have hinv_ne : ((w.length : ℝ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (List.length_pos_iff.mpr hw).ne')
  have hsm1 := (isFlatPath_gammaPath w 1).smooth i
  have hsm2 := (isFlatPath_rev (isFlatPath_gammaPath w 1)).smooth i
  unfold signedGammaPath
  split_ifs with hc
  · have heq : gammaPath w (c ^ ((w.length : ℝ)⁻¹)) i =
        fun τ => (c ^ ((w.length : ℝ)⁻¹)) * gammaPath w 1 i τ := by
      funext τ; exact gammaPath_eq_smul w _ i τ
    rw [heq, ((hsm1.differentiable (by simp) t).hasDerivAt.const_mul _).deriv,
      max_eq_right hc, max_eq_left (by linarith : -c ≤ 0), Real.zero_rpow hinv_ne, zero_mul, add_zero]
  · have hneg : 0 ≤ -c := by linarith
    have heq : revPath (gammaPath w ((-c) ^ ((w.length : ℝ)⁻¹))) i =
        fun τ => ((-c) ^ ((w.length : ℝ)⁻¹)) * revPath (gammaPath w 1) i τ := by
      funext τ
      have hg : gammaPath w ((-c) ^ ((w.length : ℝ)⁻¹)) = fun j r => ((-c) ^ ((w.length : ℝ)⁻¹)) * gammaPath w 1 j r := by
        funext j r; exact gammaPath_eq_smul w _ j r
      rw [hg, revPath_eq_smul]
    rw [heq, ((hsm2.differentiable (by simp) t).hasDerivAt.const_mul _).deriv,
      max_eq_left (by linarith : c ≤ 0), max_eq_right hneg, Real.zero_rpow hinv_ne, zero_mul, zero_add]

lemma concatList_smooth : ∀ (xs : List (Fin n → ℝ → ℝ)),
    (∀ x ∈ xs, ∀ i, ContDiff ℝ ∞ (x i)) →
    ∀ i, ContDiff ℝ ∞ (concatList xs i)
  | [], _, _ => contDiff_const
  | x :: xs, h, i =>
    ((h x (by simp) i).comp (contDiff_const.mul contDiff_id)).add
      ((concatList_smooth xs (fun y hy => h y (by simp [hy])) i).comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const))

lemma joint_deriv_concatList {α : Type*} [TopologicalSpace α] :
    ∀ (fs : List (α → Fin n → ℝ → ℝ)),
      (∀ f ∈ fs, ∀ a i, ContDiff ℝ ∞ (f a i)) →
      (∀ f ∈ fs, ∀ i, Continuous (fun p : α × ℝ => deriv (f p.1 i) p.2)) →
      ∀ i, Continuous (fun p : α × ℝ => deriv (concatList (fs.map fun f => f p.1) i) p.2)
  | [], _, _, i => by
    simp only [List.map_nil]
    have heq : (fun p : α × ℝ => deriv (concatList ([] : List (Fin n → ℝ → ℝ)) i) p.2) = fun _ => 0 := by
      funext p
      change deriv (fun _ : ℝ => (0 : ℝ)) p.2 = 0
      simp
    rw [heq]; exact continuous_const
  | f :: fs, hsm, hj, i => by
    have hsm_tail : ∀ a j, ContDiff ℝ ∞ (concatList (fs.map fun g => g a) j) := fun a j =>
      concatList_smooth _ (fun y hy => by
        rcases List.mem_map.mp hy with ⟨g, hg, rfl⟩
        exact hsm g (by simp [hg]) a) j
    have hj_tail := joint_deriv_concatList fs (fun g hg => hsm g (by simp [hg]))
      (fun g hg => hj g (by simp [hg])) i
    have heq : (fun p : α × ℝ => deriv (concatList ((f :: fs).map fun g => g p.1) i) p.2) =
        fun p : α × ℝ =>
          2 * deriv (f p.1 i) (2 * p.2) +
          2 * deriv (concatList (fs.map fun g => g p.1) i) (2 * p.2 - 1) := by
      funext p
      simp only [List.map_cons, concatList]
      exact deriv_concatPath_all (hsm f (by simp) p.1) (hsm_tail p.1) i p.2
    rw [heq]
    exact (continuous_const.mul ((hj f (by simp) i).comp (continuous_fst.prodMk (continuous_const.mul continuous_snd)))).add
      (continuous_const.mul (hj_tail.comp (continuous_fst.prodMk ((continuous_const.mul continuous_snd).sub continuous_const))))

lemma joint_deriv_buildStep : ∀ (k : ℕ) (i : Fin n),
    Continuous (fun p : TAlg n × ℝ => deriv (buildStep k p.1 i) p.2)
  | 0, i => by
    have heq : (fun p : TAlg n × ℝ => deriv (buildStep 0 p.1 i) p.2) = fun _ => 0 := by
      funext p
      change deriv (fun _ : ℝ => (0 : ℝ)) p.2 = 0
      simp
    rw [heq]; exact continuous_const
  | k + 1, i => by
    have ih : ∀ j, Continuous (fun p : TAlg n × ℝ => deriv (buildStep k p.1 j) p.2) :=
      fun j => joint_deriv_buildStep k j
    have hSprev_cont : ∀ z : List (Fin n), Continuous (fun g : TAlg n => lcoord (buildStep k g) 0 z 1) :=
      fun z => continuous_lcoord_at_one_of_joint (buildStep k) (fun g => (isFlatPath_buildStep k g).smooth) ih z
    have htPow_cont : ∀ (m : ℕ) (v : List (Fin n)),
        Continuous (fun g : TAlg n => tPow ((fun z => lcoord (buildStep k g) 0 z 1) - tOne) m v) := by
      intro m
      induction m with
      | zero => intro v; exact continuous_const
      | succ m ihm =>
        intro v
        simp only [tPow, tMul, Pi.sub_apply]
        exact continuous_finset_sum _ fun idx _ =>
          (ihm (v.take idx)).mul ((hSprev_cont (v.drop idx)).sub continuous_const)
    have htInv_cont : ∀ v : List (Fin n),
        Continuous (fun g : TAlg n => tInv (fun z => lcoord (buildStep k g) 0 z 1) v) := by
      intro v
      simp only [tInv]
      exact continuous_finset_sum _ fun m _ => continuous_const.mul (htPow_cont m v)
    have hR_cont : ∀ w : List (Fin n),
        Continuous (fun g : TAlg n => tMul (tInv (fun z => lcoord (buildStep k g) 0 z 1)) g w) := by
      intro w
      simp only [tMul]
      exact continuous_finset_sum _ fun idx _ =>
        (htInv_cont (w.take idx)).mul (continuous_apply (w.drop idx))
    -- Now stepPath (k + 1) (R g) = concatList ((allWords n (k + 1)).map fun w => signedGammaPath w (R g w / (k + 1)))
    let fs : List (TAlg n → Fin n → ℝ → ℝ) :=
      (allWords n (k + 1)).map fun w => fun g =>
        signedGammaPath w (tMul (tInv (fun z => lcoord (buildStep k g) 0 z 1)) g w / ((k + 1 : ℕ) : ℝ))
    have hfs_eq : ∀ g : TAlg n,
        stepPath (k + 1) (tMul (tInv (fun z => lcoord (buildStep k g) 0 z 1)) g) =
        concatList (fs.map fun f => f g) := by
      intro g; simp [stepPath, fs, List.map_map, Function.comp_def]
    have hj_step : Continuous (fun p : TAlg n × ℝ =>
        deriv (stepPath (k + 1) (tMul (tInv (fun z => lcoord (buildStep k p.1) 0 z 1)) p.1) i) p.2) := by
      have heq : (fun p : TAlg n × ℝ =>
          deriv (stepPath (k + 1) (tMul (tInv (fun z => lcoord (buildStep k p.1) 0 z 1)) p.1) i) p.2) =
          (fun p : TAlg n × ℝ => deriv (concatList (fs.map fun f => f p.1) i) p.2) := by
        funext p; rw [hfs_eq]
      rw [heq]
      refine joint_deriv_concatList fs ?_ ?_ i
      · intro f hf g j
        rcases List.mem_map.mp hf with ⟨w, _, rfl⟩
        exact (isFlatPath_signedGammaPath w _).smooth j
      · intro f hf j
        rcases List.mem_map.mp hf with ⟨w, hw, rfl⟩
        have hw_ne : w ≠ [] := by
          intro h0; subst h0
          have := (mem_allWords n (k + 1) []).mp hw
          simp at this
        have hpos_exp : 0 ≤ ((w.length : ℝ)⁻¹) := by positivity
        have hc_fn : Continuous (fun p : TAlg n × ℝ =>
            tMul (tInv (fun z => lcoord (buildStep k p.1) 0 z 1)) p.1 w / ((k + 1 : ℕ) : ℝ)) :=
          ((hR_cont w).comp continuous_fst).div_const _
        have hsg : (fun p : TAlg n × ℝ =>
            deriv (signedGammaPath w (tMul (tInv (fun z => lcoord (buildStep k p.1) 0 z 1)) p.1 w / ((k + 1 : ℕ) : ℝ)) j) p.2) =
            fun p : TAlg n × ℝ =>
              (max 0 (tMul (tInv (fun z => lcoord (buildStep k p.1) 0 z 1)) p.1 w / ((k + 1 : ℕ) : ℝ))) ^ ((w.length : ℝ)⁻¹) *
                deriv (gammaPath w 1 j) p.2 +
              (max 0 (- (tMul (tInv (fun z => lcoord (buildStep k p.1) 0 z 1)) p.1 w / ((k + 1 : ℕ) : ℝ)))) ^ ((w.length : ℝ)⁻¹) *
                deriv (revPath (gammaPath w 1) j) p.2 := by
          funext p
          exact deriv_signedGammaPath_all w hw_ne _ j p.2
        rw [hsg]
        have hd1 : Continuous (fun p : TAlg n × ℝ => deriv (gammaPath w 1 j) p.2) :=
          (((isFlatPath_gammaPath w 1).smooth j).continuous_deriv (by simp)).comp continuous_snd
        have hd2 : Continuous (fun p : TAlg n × ℝ => deriv (revPath (gammaPath w 1) j) p.2) :=
          (((isFlatPath_rev (isFlatPath_gammaPath w 1)).smooth j).continuous_deriv (by simp)).comp continuous_snd
        exact (((continuous_const.max hc_fn).rpow_const fun _ => Or.inr hpos_exp).mul hd1).add
          (((continuous_const.max hc_fn.neg).rpow_const fun _ => Or.inr hpos_exp).mul hd2)
    have heq_main : (fun p : TAlg n × ℝ => deriv (buildStep (k + 1) p.1 i) p.2) =
        fun p : TAlg n × ℝ =>
          2 * deriv (buildStep k p.1 i) (2 * p.2) +
          2 * deriv (stepPath (k + 1) (tMul (tInv (fun z => lcoord (buildStep k p.1) 0 z 1)) p.1) i) (2 * p.2 - 1) := by
      funext p
      dsimp [buildStep]
      exact deriv_concatPath_all (isFlatPath_buildStep k p.1).smooth (isFlatPath_stepPath (k + 1) _).smooth i p.2
    rw [heq_main]
    exact (continuous_const.mul ((ih i).comp (continuous_fst.prodMk (continuous_const.mul continuous_snd)))).add
      (continuous_const.mul (hj_step.comp (continuous_fst.prodMk ((continuous_const.mul continuous_snd).sub continuous_const))))

end BuildStepBoundsAndContinuity

section SampledConstruction

variable {n : ℕ} {p T : ℝ}

def gridTime (T : ℝ) (m r : ℕ) : ℝ := (r : ℝ) * T / ((m : ℝ) + 1)

lemma gridTime_zero (T : ℝ) (m : ℕ) : gridTime T m 0 = 0 := by simp [gridTime]

lemma gridTime_last (T : ℝ) (m : ℕ) : gridTime T m (m + 1) = T := by
  unfold gridTime
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  push_cast; field_simp

lemma gridTime_strictMono {T : ℝ} (hT : 0 < T) (m : ℕ) : StrictMono (gridTime T m) := by
  intro r₁ r₂ hlt
  unfold gridTime
  have h1 : (r₁ : ℝ) < (r₂ : ℝ) := by exact_mod_cast hlt
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h1 hT) (by positivity)

lemma gridTime_mono {T : ℝ} (hT : 0 < T) (m : ℕ) : Monotone (gridTime T m) :=
  (gridTime_strictMono hT m).monotone

lemma gridTime_sub (T : ℝ) (m r : ℕ) :
    gridTime T m (r + 1) - gridTime T m r = T / ((m : ℝ) + 1) := by
  unfold gridTime
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  push_cast; field_simp; ring

abbrev WordPair (n : ℕ) (p : ℝ) := Σ j : Fin ⌊p⌋₊, (Fin (j.val + 1) → Fin n)

abbrev GridIdx (n : ℕ) (p : ℝ) (m : ℕ) := Fin (m + 1) × WordPair n p

def gridEquiv (n : ℕ) (p : ℝ) (m : ℕ) : GridIdx n p m ≃ Fin (Fintype.card (GridIdx n p m)) :=
  Fintype.equivFin (GridIdx n p m)

def cellSeg {T : ℝ} (hT : 0 < T) (m : ℕ) (r : Fin (m + 1)) : Segment T :=
  ⟨(gridTime T m r.val, gridTime T m (r.val + 1)),
    ⟨(gridTime_zero T m).symm.le.trans (gridTime_mono hT m (Nat.zero_le _)),
     gridTime_strictMono hT m (Nat.lt_succ_self _),
     (gridTime_mono hT m r.isLt).trans (gridTime_last T m).le⟩⟩

def geomRead (hT : 0 < T) (m : ℕ) (X : Geometric n p T) (idx : ℕ) : ℝ :=
  if h : idx < Fintype.card (GridIdx n p m) then
    let q := (gridEquiv n p m).symm ⟨idx, h⟩
    X.val q.2.1 q.2.2 (cellSeg hT m q.1)
  else 0

lemma continuous_geomRead (hp : 1 ≤ p) (hT : 0 < T) (m : ℕ) :
    @Continuous (Geometric n p T) (ℕ → ℝ)
      (geometricMetric n p T hp hT).toUniformSpace.toTopologicalSpace inferInstance
      (geomRead hT m) := by
  let mInst : MetricSpace (Geometric n p T) := geometricMetric n p T hp hT
  letI : MetricSpace (Geometric n p T) := mInst
  letI : UniformSpace (Geometric n p T) := mInst.toUniformSpace
  letI : TopologicalSpace (Geometric n p T) := mInst.toUniformSpace.toTopologicalSpace
  refine continuous_pi fun idx => ?_
  by_cases h : idx < Fintype.card (GridIdx n p m)
  · let q := (gridEquiv n p m).symm ⟨idx, h⟩
    have heq : (fun X : Geometric n p T => geomRead hT m X idx) =
        fun X : Geometric n p T =>
          incTAlg X.val (cellSeg hT m q.1).val.1 (cellSeg hT m q.1).val.2 (List.ofFn q.2.2) := by
      funext X
      simp only [geomRead, dif_pos h, incTAlg_ofFn, q]
    rw [heq]
    exact continuous_incTAlg hp hT _ _ _
  · have heq : (fun X : Geometric n p T => geomRead hT m X idx) = fun _ => 0 := by
      funext X; simp only [geomRead, dif_neg h]
    rw [heq]; exact continuous_const

def decodeCell (n : ℕ) (p : ℝ) (m : ℕ) (r : Fin (m + 1)) (seq : ℕ → ℝ) : TAlg n := fun w =>
  if hw0 : w = [] then 1
  else if hlen : w.length - 1 < ⌊p⌋₊ then
    have hk : w.length = (w.length - 1) + 1 := by
      have := List.length_pos_iff.mpr hw0; omega
    seq ((gridEquiv n p m (r, ⟨⟨w.length - 1, hlen⟩, listToFin w hk⟩)).val)
  else 0

lemma continuous_decodeCell (n : ℕ) (p : ℝ) (m : ℕ) (r : Fin (m + 1)) :
    Continuous (decodeCell n p m r) := by
  refine continuous_pi fun w => ?_
  by_cases hw0 : w = []
  · subst hw0; simpa [decodeCell] using continuous_const
  · by_cases hlen : w.length - 1 < ⌊p⌋₊
    · simp only [decodeCell, dif_neg hw0, dif_pos hlen]
      exact continuous_apply _
    · simp only [decodeCell, dif_neg hw0, dif_neg hlen]
      exact continuous_const

lemma decodeCell_geomRead (hT : 0 < T) (m : ℕ) (r : Fin (m + 1))
    (X : Geometric n p T) (w : List (Fin n)) (hw : w.length ≤ ⌊p⌋₊) :
    decodeCell n p m r (geomRead hT m X) w =
      incTAlg X.val (gridTime T m r.val) (gridTime T m (r.val + 1)) w := by
  by_cases hw0 : w = []
  · subst hw0; simp [decodeCell, incTAlg_nil]
  · have hpos : 1 ≤ w.length := Nat.one_le_iff_ne_zero.mpr (List.length_pos_iff.mpr hw0).ne'
    have hlen : w.length - 1 < ⌊p⌋₊ := by omega
    have hk : w.length = (w.length - 1) + 1 := by omega
    have hseg : 0 ≤ gridTime T m r.val ∧ gridTime T m r.val < gridTime T m (r.val + 1) ∧
        gridTime T m (r.val + 1) ≤ T := (cellSeg hT m r).property
    let q0 : GridIdx n p m := (r, ⟨⟨w.length - 1, hlen⟩, listToFin w hk⟩)
    have hq : (gridEquiv n p m).symm ⟨(gridEquiv n p m q0).val, (gridEquiv n p m q0).isLt⟩ = q0 := by
      simp
    simp only [decodeCell, dif_neg hw0, dif_pos hlen, geomRead, Fin.is_lt, dif_pos]
    change X.val ((gridEquiv n p m).symm ⟨(gridEquiv n p m q0).val, (gridEquiv n p m q0).isLt⟩).2.1
        ((gridEquiv n p m).symm ⟨(gridEquiv n p m q0).val, (gridEquiv n p m q0).isLt⟩).2.2
        (cellSeg hT m ((gridEquiv n p m).symm ⟨(gridEquiv n p m q0).val, (gridEquiv n p m q0).isLt⟩).1) =
      incTAlg X.val (gridTime T m r.val) (gridTime T m (r.val + 1)) w
    rw [hq]
    simp only [incTAlg, dif_neg hw0, dif_pos hseg, dif_pos hlen, q0]
    rfl

def gridSmoothPath (T : ℝ) (m : ℕ) (ps : Fin (m + 1) → Fin n → ℝ → ℝ) : Fin n → ℝ → ℝ :=
  fun i t => ∑ r : Fin (m + 1), ps r i (((m : ℝ) + 1) * t / T - (r.val : ℝ))

lemma gridSmoothPath_smooth (T : ℝ) (m : ℕ) {ps : Fin (m + 1) → Fin n → ℝ → ℝ}
    (hps : ∀ r i, ContDiff ℝ ∞ (ps r i)) (i : Fin n) :
    ContDiff ℝ ∞ (gridSmoothPath T m ps i) := by
  have hfin : ∀ (s : Finset (Fin (m + 1))),
      ContDiff ℝ ∞ (fun t : ℝ => ∑ r ∈ s, ps r i (((m : ℝ) + 1) * t / T - (r.val : ℝ))) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      simpa only [Finset.sum_empty] using (contDiff_const (c := (0 : ℝ)))
    | cons r s hr ih =>
      have hstep : (fun t : ℝ => ∑ q ∈ Finset.cons r s hr, ps q i (((m : ℝ) + 1) * t / T - (q.val : ℝ))) =
          (fun t : ℝ => ps r i (((m : ℝ) + 1) * t / T - (r.val : ℝ)) +
            ∑ q ∈ s, ps q i (((m : ℝ) + 1) * t / T - (q.val : ℝ))) := by
        funext t
        exact Finset.sum_cons hr
      rw [hstep]
      exact ((hps r i).comp ((((contDiff_const (c := ((m : ℝ) + 1))).mul contDiff_id).div_const T).sub
        (contDiff_const (c := (r.val : ℝ))))).add ih
  exact hfin Finset.univ

lemma deriv_gridSmoothPath_all {T : ℝ} (m : ℕ) {ps : Fin (m + 1) → Fin n → ℝ → ℝ}
    (hps : ∀ r i, ContDiff ℝ ∞ (ps r i)) (i : Fin n) (t : ℝ) :
    deriv (gridSmoothPath T m ps i) t =
      ∑ r : Fin (m + 1), (((m : ℝ) + 1) / T) *
        deriv (ps r i) (((m : ℝ) + 1) * t / T - (r.val : ℝ)) := by
  have hd : HasDerivAt (gridSmoothPath T m ps i)
      (∑ r : Fin (m + 1), deriv (ps r i) (((m : ℝ) + 1) * t / T - (r.val : ℝ)) * (((m : ℝ) + 1) / T)) t := by
    have hfin : ∀ (s : Finset (Fin (m + 1))),
        HasDerivAt (fun τ : ℝ => ∑ r ∈ s, ps r i (((m : ℝ) + 1) * τ / T - (r.val : ℝ)))
          (∑ r ∈ s, deriv (ps r i) (((m : ℝ) + 1) * t / T - (r.val : ℝ)) * (((m : ℝ) + 1) / T)) t := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        simpa only [Finset.sum_empty] using (hasDerivAt_const t (0 : ℝ))
      | cons r s hr ih =>
        have hstep : (fun τ : ℝ => ∑ q ∈ Finset.cons r s hr, ps q i (((m : ℝ) + 1) * τ / T - (q.val : ℝ))) =
            (fun τ : ℝ => ps r i (((m : ℝ) + 1) * τ / T - (r.val : ℝ)) +
              ∑ q ∈ s, ps q i (((m : ℝ) + 1) * τ / T - (q.val : ℝ))) := by
          funext τ
          exact Finset.sum_cons hr
        rw [hstep, Finset.sum_cons hr]
        have haff : HasDerivAt (fun τ : ℝ => ((m : ℝ) + 1) * τ / T - (r.val : ℝ)) (((m : ℝ) + 1) / T) t := by
          have h1 : (fun τ : ℝ => ((m : ℝ) + 1) * τ / T - (r.val : ℝ)) =
              (fun τ : ℝ => (((m : ℝ) + 1) / T) * τ - (r.val : ℝ)) := by funext τ; ring
          rw [h1]
          simpa using ((hasDerivAt_id t).const_mul (((m : ℝ) + 1) / T)).sub_const (r.val : ℝ)
        have hdr : HasDerivAt (ps r i) (deriv (ps r i) (((m : ℝ) + 1) * t / T - (r.val : ℝ)))
            (((m : ℝ) + 1) * t / T - (r.val : ℝ)) :=
          ((hps r i).differentiable (by simp) _).hasDerivAt
        exact (HasDerivAt.comp t hdr haff).add ih
    exact hfin Finset.univ
  rw [hd.deriv]
  refine Finset.sum_congr rfl fun r _ => by ring

def geomDraw (hp : 1 ≤ p) (T : ℝ) (m : ℕ) (seq : ℕ → ℝ) : Geometric n p T :=
  smoothToGeometric hp
    ⟨gridSmoothPath T m (fun r => buildStep ⌊p⌋₊ (decodeCell n p m r seq)),
     gridSmoothPath_smooth T m fun r => (isFlatPath_buildStep ⌊p⌋₊ (decodeCell n p m r seq)).smooth⟩

lemma continuous_geomDraw (hp : 1 ≤ p) (hT : 0 < T) (m : ℕ) :
    @Continuous (ℕ → ℝ) (Geometric n p T) inferInstance
      (geometricMetric n p T hp hT).toUniformSpace.toTopologicalSpace
      (geomDraw hp T m) := by
  letI : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  refine cont_comp_explicit inferInstance (smoothPathTopology n T)
    (geometricMetric n p T hp hT).toUniformSpace.toTopologicalSpace
    (g := smoothToGeometric hp)
    (f := fun seq => (⟨gridSmoothPath T m (fun r => buildStep ⌊p⌋₊ (decodeCell n p m r seq)),
      gridSmoothPath_smooth T m fun r => (isFlatPath_buildStep ⌊p⌋₊ (decodeCell n p m r seq)).smooth⟩ : SmoothPaths n))
    (continuous_smoothToGeometric_metric (n := n) (p := p) (T := T) hp hT) ?_
  unfold smoothPathTopology
  refine continuous_induced_rng.mpr ?_
  refine continuous_derivativeData_of_joint T
    (fun seq => gridSmoothPath T m (fun r => buildStep ⌊p⌋₊ (decodeCell n p m r seq)))
    (fun seq => gridSmoothPath_smooth T m fun r => (isFlatPath_buildStep ⌊p⌋₊ _).smooth)
    fun i => ?_
  have heq : (fun q : (ℕ → ℝ) × ℝ =>
      deriv (gridSmoothPath T m (fun r => buildStep ⌊p⌋₊ (decodeCell n p m r q.1)) i) q.2) =
      fun q : (ℕ → ℝ) × ℝ =>
        ∑ r : Fin (m + 1), (((m : ℝ) + 1) / T) *
          deriv (buildStep ⌊p⌋₊ (decodeCell n p m r q.1) i)
            (((m : ℝ) + 1) * q.2 / T - (r.val : ℝ)) := by
    funext q
    exact deriv_gridSmoothPath_all m (fun r => (isFlatPath_buildStep ⌊p⌋₊ _).smooth) i q.2
  rw [heq]
  refine continuous_finset_sum _ fun r _ => continuous_const.mul ?_
  exact (joint_deriv_buildStep ⌊p⌋₊ i).comp
    (((continuous_decodeCell n p m r).comp continuous_fst).prodMk
      ((((continuous_const.mul continuous_snd).div_const T).sub continuous_const)))

lemma deriv_gridSmoothPath_on_cell {T : ℝ} (hT : 0 < T) (m : ℕ)
    {ps : Fin (m + 1) → Fin n → ℝ → ℝ} (hps : ∀ r, IsFlatPath (ps r))
    (r₀ : Fin (m + 1)) (i : Fin n) {t : ℝ}
    (ht : t ∈ Set.Icc (gridTime T m r₀.val) (gridTime T m (r₀.val + 1))) :
    deriv (gridSmoothPath T m ps i) t =
      (((m : ℝ) + 1) / T) * deriv (ps r₀ i) (((m : ℝ) + 1) * t / T - (r₀.val : ℝ)) := by
  rw [deriv_gridSmoothPath_all m (fun r => (hps r).smooth) i t]
  rw [Finset.sum_eq_single r₀]
  · intro r _ hne
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have ht_lo : (r₀.val : ℝ) ≤ ((m : ℝ) + 1) * t / T := by
      have h1 := ht.1
      unfold gridTime at h1
      have h2 : (r₀.val : ℝ) * T ≤ t * ((m : ℝ) + 1) := (div_le_iff₀ hm_pos).mp h1
      exact (le_div_iff₀ hT).mpr (by linarith)
    have ht_hi : ((m : ℝ) + 1) * t / T ≤ (r₀.val : ℝ) + 1 := by
      have h1 := ht.2
      unfold gridTime at h1
      have h2 : t * ((m : ℝ) + 1) ≤ ((r₀.val : ℝ) + 1) * T := by
        have := (le_div_iff₀ hm_pos).mp (by simpa [Nat.cast_add, Nat.cast_one] using h1)
        linarith
      exact (div_le_iff₀ hT).mpr (by linarith)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hr_le : (r.val : ℝ) + 1 ≤ (r₀.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [deriv_flat_right (hps r) i (by linarith), mul_zero]
    · have hr_ge : (r₀.val : ℝ) + 1 ≤ (r.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      rw [deriv_flat_left (hps r) i (by linarith), mul_zero]
  · simp

lemma lcoord_gridSmoothPath_cell {T : ℝ} (hT : 0 < T) (m : ℕ)
    {ps : Fin (m + 1) → Fin n → ℝ → ℝ} (hps : ∀ r, IsFlatPath (ps r))
    (r₀ : Fin (m + 1)) (w : List (Fin n)) :
    lcoord (gridSmoothPath T m ps) (gridTime T m r₀.val) w (gridTime T m (r₀.val + 1)) =
      lcoord (ps r₀) 0 w 1 := by
  let φ : ℝ → ℝ := fun t => ((m : ℝ) + 1) * t / T - (r₀.val : ℝ)
  have hφ_sm : ContDiff ℝ ∞ φ :=
    (((contDiff_const.mul contDiff_id).div_const T).sub contDiff_const)
  have hcomp_sm : ∀ i, ContDiff ℝ ∞ (fun t => ps r₀ i (φ t)) :=
    fun i => ((hps r₀).smooth i).comp hφ_sm
  have hle : gridTime T m r₀.val ≤ gridTime T m (r₀.val + 1) :=
    gridTime_mono hT m (Nat.le_succ _)
  have hcongr := lcoord_deriv_congr (gridSmoothPath_smooth T m fun r => (hps r).smooth) hcomp_sm hle
    (fun i t ht => by
      rw [deriv_gridSmoothPath_on_cell hT m hps r₀ i ht]
      have haff : HasDerivAt φ (((m : ℝ) + 1) / T) t := by
        have h1 : φ = fun τ : ℝ => (((m : ℝ) + 1) / T) * τ - (r₀.val : ℝ) := by funext τ; dsimp [φ]; ring
        rw [h1]
        simpa using ((hasDerivAt_id t).const_mul (((m : ℝ) + 1) / T)).sub_const (r₀.val : ℝ)
      have hd : HasDerivAt (fun τ => ps r₀ i (φ τ)) (deriv (ps r₀ i) (φ t) * (((m : ℝ) + 1) / T)) t :=
        (((hps r₀).smooth i).differentiable (by simp) (φ t)).hasDerivAt.comp t haff
      rw [hd.deriv]
      dsimp [φ]; ring)
    w (gridTime T m r₀.val) (gridTime T m (r₀.val + 1)) ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩
  rw [hcongr, lcoord_comp (hps r₀).smooth hφ_sm]
  have hφ0 : φ (gridTime T m r₀.val) = 0 := by
    dsimp [φ, gridTime]
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hT0 : T ≠ 0 := hT.ne'
    field_simp; ring
  have hφ1 : φ (gridTime T m (r₀.val + 1)) = 1 := by
    dsimp [φ, gridTime]
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hT0 : T ≠ 0 := hT.ne'
    push_cast; field_simp; ring
  rw [hφ0, hφ1]

lemma pathVar1_gridSmoothPath_cell {T : ℝ} (hT : 0 < T) (m : ℕ)
    {ps : Fin (m + 1) → Fin n → ℝ → ℝ} (hps : ∀ r, IsFlatPath (ps r))
    (r₀ : Fin (m + 1)) :
    pathVar1 (gridSmoothPath T m ps) (gridTime T m r₀.val) (gridTime T m (r₀.val + 1)) =
      pathVar1 (ps r₀) 0 1 := by
  let a := gridTime T m r₀.val
  let b := gridTime T m (r₀.val + 1)
  have hab : a ≤ b := gridTime_mono hT m (Nat.le_succ _)
  let c := ((m : ℝ) + 1) / T
  have hc_pos : 0 < c := by dsimp [c]; positivity
  unfold pathVar1
  have hint : ∫ t in a..b, ∑ i : Fin n, |deriv (gridSmoothPath T m ps i) t| =
      c * ∫ t in a..b, ∑ i : Fin n, |deriv (ps r₀ i) (c * t - (r₀.val : ℝ))| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht' : t ∈ Set.Icc a b := by simpa [Set.uIcc_of_le hab] using ht
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [deriv_gridSmoothPath_on_cell hT m hps r₀ i ht', abs_mul, abs_of_pos hc_pos]
    have heq : ((m : ℝ) + 1) * t / T - (r₀.val : ℝ) = c * t - (r₀.val : ℝ) := by dsimp [c]; ring
    rw [heq]
  rw [hint]
  have hsub := intervalIntegral.smul_integral_comp_mul_sub
    (f := fun u => ∑ i : Fin n, |deriv (ps r₀ i) u|) (a := a) (b := b) c (r₀.val : ℝ)
  simp only [smul_eq_mul] at hsub
  rw [hsub]
  have ha0 : c * a - (r₀.val : ℝ) = 0 := by
    dsimp [c, a, gridTime]
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hT0 : T ≠ 0 := hT.ne'
    field_simp; ring
  have hb1 : c * b - (r₀.val : ℝ) = 1 := by
    dsimp [c, b, gridTime]
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hT0 : T ≠ 0 := hT.ne'
    push_cast; field_simp; ring
  rw [ha0, hb1]

lemma draw_read_grid_eq (hp : 1 ≤ p) (hT : 0 < T) (m : ℕ) (z : Geometric n p T)
    {r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂) (h2 : r₂ ≤ m + 1)
    (w : List (Fin n)) (hw : w.length ≤ ⌊p⌋₊) :
    incTAlg (geomDraw hp T m (geomRead hT m z)).val (gridTime T m r₁) (gridTime T m r₂) w =
      incTAlg z.val (gridTime T m r₁) (gridTime T m r₂) w := by
  let mInst : MetricSpace (Geometric n p T) := geometricMetric n p T hp hT
  letI : MetricSpace (Geometric n p T) := mInst
  letI : UniformSpace (Geometric n p T) := mInst.toUniformSpace
  letI : TopologicalSpace (Geometric n p T) := mInst.toUniformSpace.toTopologicalSpace
  have hsingle : ∀ (r : Fin (m + 1)) (Z : Geometric n p T) (v : List (Fin n)), v.length ≤ ⌊p⌋₊ →
      incTAlg (geomDraw hp T m (geomRead hT m Z)).val (gridTime T m r.val) (gridTime T m (r.val + 1)) v =
        incTAlg Z.val (gridTime T m r.val) (gridTime T m (r.val + 1)) v := by
    intro r Z v hv
    let lhs : Geometric n p T → ℝ := fun Y =>
      incTAlg (geomDraw hp T m (geomRead hT m Y)).val (gridTime T m r.val) (gridTime T m (r.val + 1)) v
    let rhs : Geometric n p T → ℝ := fun Y =>
      incTAlg Y.val (gridTime T m r.val) (gridTime T m (r.val + 1)) v
    have hlhs : Continuous lhs :=
      (continuous_incTAlg (n := n) hp hT _ _ v).comp
        ((continuous_geomDraw (n := n) hp hT m).comp (continuous_geomRead (n := n) hp hT m))
    have hrhs : Continuous rhs := continuous_incTAlg (n := n) hp hT _ _ v
    have hd : DenseRange (smoothToGeometric (n := n) (T := T) hp) := by
      intro Y
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := (geometric_approx hp Y.val).1 Y.property (ENNReal.ofReal ε)
        (ENNReal.ofReal_pos.2 hε)
      refine ⟨smoothToGeometric hp (⟨x, hx⟩ : SmoothPaths n), ⟨(⟨x, hx⟩ : SmoothPaths n), rfl⟩, ?_⟩
      rw [← (ENNReal.ofReal_lt_ofReal_iff hε), geometricMetric_ofReal_dist hp hT]
      exact hlt
    have hEq : lhs = rhs := by
      apply hd.equalizer hlhs hrhs
      funext (xs : SmoothPaths n)
      have hseg : 0 ≤ gridTime T m r.val ∧ gridTime T m r.val < gridTime T m (r.val + 1) ∧
          gridTime T m (r.val + 1) ≤ T := (cellSeg hT m r).property
      change incTAlg (lift p T (gridSmoothPath T m (fun s => buildStep ⌊p⌋₊ (decodeCell n p m s (geomRead hT m (smoothToGeometric hp xs))))))
          (gridTime T m r.val) (gridTime T m (r.val + 1)) v =
        incTAlg (lift p T xs.val) (gridTime T m r.val) (gridTime T m (r.val + 1)) v
      rw [incTAlg_lift hseg.1 hseg.2.1.le hseg.2.2 v hv,
        incTAlg_lift hseg.1 hseg.2.1.le hseg.2.2 v hv,
        lcoord_gridSmoothPath_cell hT m (fun s => isFlatPath_buildStep ⌊p⌋₊ _) r v]
      have hb_congr : buildStep ⌊p⌋₊ (decodeCell n p m r (geomRead hT m (smoothToGeometric hp xs))) =
          buildStep ⌊p⌋₊ (fun u => lcoord xs.val (gridTime T m r.val) u (gridTime T m (r.val + 1))) := by
        refine buildStep_congr ⌊p⌋₊ fun u hu => ?_
        rw [decodeCell_geomRead hT m r _ u hu]
        exact incTAlg_lift hseg.1 hseg.2.1.le hseg.2.2 u hu
      rw [hb_congr]
      exact lcoord_buildStep_exact xs.property (gridTime T m r.val) (gridTime T m (r.val + 1)) ⌊p⌋₊ v hv
    exact congr_fun hEq Z
  suffices hgen : ∀ (d : ℕ), r₁ + d ≤ m + 1 → ∀ (v : List (Fin n)), v.length ≤ ⌊p⌋₊ →
      incTAlg (geomDraw hp T m (geomRead hT m z)).val (gridTime T m r₁) (gridTime T m (r₁ + d)) v =
        incTAlg z.val (gridTime T m r₁) (gridTime T m (r₁ + d)) v by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
    exact hgen d h2 w hw
  intro d
  induction d with
  | zero =>
    intro _ v _
    simp [incTAlg_self]
  | succ d ih =>
    intro h2' v hv
    have hr1_lt : r₁ + d < m + 1 := by omega
    have h0_a : 0 ≤ gridTime T m r₁ :=
      (gridTime_zero T m).symm.le.trans (gridTime_mono hT m (Nat.zero_le _))
    have ha_u : gridTime T m r₁ ≤ gridTime T m (r₁ + d) := gridTime_mono hT m (by omega)
    have hu_b : gridTime T m (r₁ + d) ≤ gridTime T m (r₁ + (d + 1)) := gridTime_mono hT m (by omega)
    have hb_T : gridTime T m (r₁ + (d + 1)) ≤ T :=
      (gridTime_mono hT m h2').trans (gridTime_last T m).le
    rw [geometric_chen hp hT (geomDraw (n := n) hp T m (geomRead hT m z)) h0_a ha_u hu_b hb_T v hv,
      geometric_chen hp hT z h0_a ha_u hu_b hb_T v hv]
    simp only [tMul]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have htk : (v.take idx).length ≤ ⌊p⌋₊ := by simp; omega
    have hdk : (v.drop idx).length ≤ ⌊p⌋₊ := by simp; omega
    rw [ih (by omega) (v.take idx) htk]
    have hstep := hsingle ⟨r₁ + d, hr1_lt⟩ z (v.drop idx) hdk
    have hadd : r₁ + (d + 1) = r₁ + d + 1 := by omega
    rw [hadd]
    simp only at hstep
    rw [hstep]

lemma draw_read_cell_locDist_le (hp : 1 ≤ p) (hT : 0 < T)
    {C_build : ℝ}
    (hCb : ∀ (g : TAlg n) (H : ℝ), 0 ≤ H → g [] = 1 →
      (∀ z : List (Fin n), z.length ≤ ⌊p⌋₊ → |g z| ≤ H ^ z.length) →
      pathVar1 (buildStep ⌊p⌋₊ g) 0 1 ≤ C_build * H)
    (m : ℕ) (r : Fin (m + 1)) (z : Geometric n p T) :
    locDist (gridTime T m r.val) (gridTime T m (r.val + 1))
      (geomDraw (n := n) hp T m (geomRead hT m z)).val (0 : Increments n p T) ≤
      C_build * locDist (gridTime T m r.val) (gridTime T m (r.val + 1)) z.val (0 : Increments n p T) := by
  let a := gridTime T m r.val
  let b := gridTime T m (r.val + 1)
  have hseg : 0 ≤ a ∧ a < b ∧ b ≤ T := (cellSeg hT m r).property
  let ps := fun s : Fin (m + 1) => buildStep ⌊p⌋₊ (decodeCell n p m s (geomRead hT m z))
  have hps_flat : ∀ s, IsFlatPath (ps s) := fun s => isFlatPath_buildStep ⌊p⌋₊ _
  calc locDist a b (geomDraw (n := n) hp T m (geomRead hT m z)).val (0 : Increments n p T)
      ≤ pathVar1 (gridSmoothPath T m ps) a b :=
        locDist_lift_le_pathVar1 hp (gridSmoothPath_smooth T m fun s => (hps_flat s).smooth) hseg.2.1.le
    _ = pathVar1 (ps r) 0 1 := pathVar1_gridSmoothPath_cell hT m hps_flat r
    _ ≤ C_build * locDist a b z.val (0 : Increments n p T) := by
        refine hCb (decodeCell n p m r (geomRead hT m z)) (locDist a b z.val 0)
          (locDist_nonneg a b z.val 0) (by simp [decodeCell]) fun w hw => ?_
        rw [decodeCell_geomRead hT m r z w hw]
        by_cases hw0 : w = []
        · subst hw0; simp [incTAlg_nil]
        · have hw1 : 1 ≤ w.length := Nat.one_le_iff_ne_zero.mpr (List.length_pos_iff.mpr hw0).ne'
          have hsub := incTAlg_sub_le_locDist hp (geometric_finite hp hT z)
            (variationEDist_zero_self (n := n) (T := T) hp) hseg.1 le_rfl hseg.2.1.le le_rfl hseg.2.2 w hw1 hw
          have h0 : incTAlg (0 : Increments n p T) a b w = 0 := by
            simp only [incTAlg, dif_neg hw0]; split_ifs <;> rfl
          simpa [h0] using hsub



lemma abs_sum_rpow_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) {q : ℝ} (hq : 0 < q) :
    |∑ i ∈ s, f i| ^ q ≤ ((s.card : ℝ) ^ q) * ∑ i ∈ s, |f i| ^ q := by
  by_cases hs : s.Nonempty
  · obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun i => |f i|) hs
    calc |∑ i ∈ s, f i| ^ q
        ≤ (∑ i ∈ s, |f i|) ^ q :=
          Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs f s) hq.le
      _ ≤ ((s.card : ℝ) * |f i₀|) ^ q :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => abs_nonneg _)
            (by simpa using Finset.sum_le_card_nsmul s (fun i => |f i|) |f i₀| hmax) hq.le
      _ = ((s.card : ℝ) ^ q) * |f i₀| ^ q :=
          Real.mul_rpow (Nat.cast_nonneg _) (abs_nonneg _)
      _ ≤ ((s.card : ℝ) ^ q) * ∑ i ∈ s, |f i| ^ q :=
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun i _ => Real.rpow_nonneg (abs_nonneg _) _) hi₀)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [Real.zero_rpow hq.ne']

lemma abs_add_rpow_le (a b : ℝ) {q : ℝ} (hq : 0 < q) :
    |a + b| ^ q ≤ (2 : ℝ) ^ q * (|a| ^ q + |b| ^ q) := by
  have h := abs_sum_rpow_le (Finset.univ : Finset (Fin 2)) (![a, b]) hq
  simpa [Fin.sum_univ_two] using h

def appendSeg {T : ℝ} {m₁ m₂ : ℕ} (I₁ : Fin m₁ → Segment T) (I₂ : Fin m₂ → Segment T)
    (a : Fin (m₁ + m₂)) : Segment T :=
  if h : a.val < m₁ then I₁ ⟨a.val, h⟩
  else I₂ ⟨a.val - m₁, by omega⟩

lemma concat_two_tests {m₁ m₂ : ℕ} (I₁ : Fin m₁ → Segment T) (I₂ : Fin m₂ → Segment T)
    {c : ℝ}
    (hord₁ : ∀ a b, a < b → (I₁ a).val.2 ≤ (I₁ b).val.1)
    (hord₂ : ∀ a b, a < b → (I₂ a).val.2 ≤ (I₂ b).val.1)
    (hc₁ : ∀ a, (I₁ a).val.2 ≤ c)
    (hc₂ : ∀ b, c ≤ (I₂ b).val.1) :
    ∀ a b : Fin (m₁ + m₂), a < b →
      (appendSeg I₁ I₂ a).val.2 ≤ (appendSeg I₁ I₂ b).val.1 := by
  intro a b hab
  have hab_val : a.val < b.val := hab
  unfold appendSeg
  split_ifs with ha hb
  · exact hord₁ ⟨a.val, ha⟩ ⟨b.val, hb⟩ hab_val
  · exact (hc₁ ⟨a.val, ha⟩).trans (hc₂ ⟨b.val - m₁, by omega⟩)
  · omega
  · exact hord₂ ⟨a.val - m₁, by omega⟩ ⟨b.val - m₁, by omega⟩ (by simp [Fin.lt_def]; omega)

lemma join_all_cells_le (hp : 1 ≤ p) (hT : 0 < T) {X Y : Increments n p T}
    (hX : variationEDist X 0 ≠ ⊤) (hY : variationEDist Y 0 ≠ ⊤)
    (m : ℕ) (j : Fin ⌊p⌋₊) (w : Fin (j.val + 1) → Fin n)
    (len : Fin (m + 1) → ℕ)
    (seg : ∀ r : Fin (m + 1), Fin (len r) → Segment T)
    (hord : ∀ r, ∀ a b, a < b → (seg r a).val.2 ≤ (seg r b).val.1)
    (hcell : ∀ r a, gridTime T m r.val ≤ (seg r a).val.1 ∧
      (seg r a).val.2 ≤ gridTime T m (r.val + 1)) :
    ∑ r : Fin (m + 1), ∑ a : Fin (len r), |X j w (seg r a) - Y j w (seg r a)| ^ exponent j ≤
      (locDist 0 T X Y) ^ p := by
  -- Build combined partition on [0, gridTime T m K] by induction on K ≤ m + 1
  have hind : ∀ (K : ℕ) (hK : K ≤ m + 1),
      ∃ (M : ℕ) (I : Fin M → Segment T),
        (∀ a b, a < b → (I a).val.2 ≤ (I b).val.1) ∧
        (∀ a, (I a).val.2 ≤ gridTime T m K) ∧
        ∑ r ∈ (Finset.univ : Finset (Fin (m + 1))).filter (fun r => r.val < K),
          ∑ a : Fin (len r), |X j w (seg r a) - Y j w (seg r a)| ^ exponent j =
        ∑ i : Fin M, |X j w (I i) - Y j w (I i)| ^ exponent j := by
    intro K
    induction K with
    | zero =>
      intro _
      refine ⟨0, Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a, ?_⟩
      have hemp : (Finset.univ : Finset (Fin (m + 1))).filter (fun r => r.val < 0) = ∅ := by
        ext r; simp
      rw [hemp]; simp
    | succ K ih =>
      intro hK
      obtain ⟨M₁, I₁, hord₁, hright₁, hsum₁⟩ := ih (Nat.le_of_succ_le hK)
      let rK : Fin (m + 1) := ⟨K, hK⟩
      let I₂ := seg rK
      refine ⟨M₁ + len rK, appendSeg I₁ I₂,
        concat_two_tests I₁ I₂ hord₁ (hord rK) hright₁ (fun b => (hcell rK b).1),
        fun a => by
          unfold appendSeg
          split_ifs with ha
          · exact (hright₁ ⟨a.val, ha⟩).trans (gridTime_mono hT m (Nat.le_succ K))
          · exact (hcell rK ⟨a.val - M₁, by omega⟩).2, ?_⟩
      have hfilt : (Finset.univ : Finset (Fin (m + 1))).filter (fun r => r.val < K + 1) =
          insert rK ((Finset.univ : Finset (Fin (m + 1))).filter (fun r => r.val < K)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, rK]
        omega
      have hnotmem : rK ∉ (Finset.univ : Finset (Fin (m + 1))).filter (fun r => r.val < K) := by
        simp [rK]
      rw [hfilt, Finset.sum_insert hnotmem, hsum₁, Fin.sum_univ_add]
      have hleft_sum : ∑ i : Fin M₁, |X j w (appendSeg I₁ I₂ (Fin.castAdd (len rK) i)) - Y j w (appendSeg I₁ I₂ (Fin.castAdd (len rK) i))| ^ exponent j =
          ∑ i : Fin M₁, |X j w (I₁ i) - Y j w (I₁ i)| ^ exponent j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [appendSeg, i.isLt]
      have hright_sum : ∑ i : Fin (len rK), |X j w (appendSeg I₁ I₂ (Fin.natAdd M₁ i)) - Y j w (appendSeg I₁ I₂ (Fin.natAdd M₁ i))| ^ exponent j =
          ∑ i : Fin (len rK), |X j w (I₂ i) - Y j w (I₂ i)| ^ exponent j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hnot : ¬ ((Fin.natAdd M₁ i).val < M₁) := by simp
        simp [appendSeg, hnot]
      rw [hleft_sum, hright_sum]; dsimp [I₂]; ring
  obtain ⟨M, I, hordM, _, hsumM⟩ := hind (m + 1) le_rfl
  have hfilt_all : (Finset.univ : Finset (Fin (m + 1))).filter (fun r => r.val < m + 1) = Finset.univ := by
    ext r; simp; omega
  rw [hfilt_all] at hsumM
  rw [hsumM]
  let test : TestOn n p T 0 T :=
    ⟨⟨j, w, M, ⟨I, hordM⟩⟩, fun i => ⟨(I i).property.1, (I i).property.2.2⟩⟩
  exact sum_le_locDist_rpow hp hX hY 0 T test

lemma cell_locDist_sum_small (hp2 : 2 ≤ p) (hT : 0 < T) (x : Geometric n p T)
    {σ : ℝ} (hσ : 0 < σ) :
    let mInst : MetricSpace (Geometric n p T) := geometricMetric n p T (by linarith) hT
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ m ≥ N, ∀ z : Geometric n p T,
      @dist _ mInst.toDist z x < δ →
      ∑ r : Fin (m + 1), (locDist (gridTime T m r.val) (gridTime T m (r.val + 1)) z.val 0) ^ p < σ := by
  have hp : 1 ≤ p := by linarith
  let mInst : MetricSpace (Geometric n p T) := geometricMetric n p T hp hT
  letI : MetricSpace (Geometric n p T) := mInst
  letI : UniformSpace (Geometric n p T) := mInst.toUniformSpace
  letI : TopologicalSpace (Geometric n p T) := mInst.toUniformSpace.toTopologicalSpace
  let F : ℝ := (Fintype.card (WordPair n p) : ℝ) + 1
  have hF_pos : 0 < F := by dsimp [F]; positivity
  -- Choose η > 0 so F * 2^p * (2 * η)^p < σ / 3
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := Real.rpow_pos_of_pos two_pos p
  let η : ℝ := ((σ / (6 * F * (2 : ℝ) ^ p)) ^ (1 / p)) / 2
  have hη_pos : 0 < η := div_pos (Real.rpow_pos_of_pos (div_pos hσ (by positivity)) _) two_pos
  obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hxx₀⟩ := (geometric_approx hp x.val).1 x.property
    (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη_pos)
  have hx_x₀ : dist x (smoothToGeometric hp (⟨x₀, hx₀⟩ : SmoothPaths n)) < η := by
    rw [← (ENNReal.ofReal_lt_ofReal_iff hη_pos), geometricMetric_ofReal_dist hp hT]
    exact hxx₀
  have hcont : Continuous (fun t : ℝ => fun i : Fin n => deriv (x₀ i) t) :=
    continuous_pi fun i => (hx₀ i).continuous_deriv (by simp)
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) T) hcont.continuousOn
  let C : ℝ := max 1 ((n : ℝ) * max 0 C₀ * T)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  -- For smooth x₀ on cell r of width T / (m + 1), locDist ≤ C / (m + 1), so sum over cells of (locDist)^p ≤ (m + 1) * (C / (m + 1))^p = C^p / (m + 1)^(p - 1) ≤ C^p / (m + 1)!
  obtain ⟨N, hN⟩ := exists_nat_gt (6 * F * (2 : ℝ) ^ p * C ^ p / σ)
  refine ⟨η, hη_pos, N, fun m hm z hzx => ?_⟩
  have hz_x₀ : locDist 0 T z.val (lift p T x₀) < 2 * η := by
    have hd : dist z (smoothToGeometric hp (⟨x₀, hx₀⟩ : SmoothPaths n)) < 2 * η := by
      have := dist_triangle z x (smoothToGeometric hp (⟨x₀, hx₀⟩ : SmoothPaths n))
      linarith
    have heq_d : locDist 0 T z.val (lift p T x₀) = dist z (smoothToGeometric hp (⟨x₀, hx₀⟩ : SmoothPaths n)) :=
      locDist_zero_T_geometric hp hT z (smoothToGeometric hp (⟨x₀, hx₀⟩ : SmoothPaths n))
    rwa [heq_d]
  have hz0 := geometric_finite hp hT z
  have hx0_fin := smooth_finite (n := n) hp hT (lift p T x₀) ⟨x₀, hx₀, rfl⟩
  have h00 := variationEDist_zero_self (n := n) (T := T) hp
  -- Smooth bound on each cell r:
  have hsmooth_cell : ∀ r : Fin (m + 1),
      locDist (gridTime T m r.val) (gridTime T m (r.val + 1)) (lift p T x₀) 0 ≤
        C / ((m : ℝ) + 1) := by
    intro r
    have hseg := (cellSeg hT m r).property
    refine (locDist_lift_le_pathVar1 hp hx₀ hseg.2.1.le).trans ?_
    have hder : ∀ i t, t ∈ Set.Icc (gridTime T m r.val) (gridTime T m (r.val + 1)) →
        |deriv (x₀ i) t| ≤ max 0 C₀ := by
      intro i t ht
      refine le_max_of_le_right ?_
      simpa [Real.norm_eq_abs] using
        (norm_le_pi_norm (fun j => deriv (x₀ j) t) i).trans
          (hC₀ t ⟨hseg.1.trans ht.1, ht.2.trans hseg.2.2⟩)
    calc pathVar1 x₀ (gridTime T m r.val) (gridTime T m (r.val + 1))
        ≤ (n : ℝ) * max 0 C₀ * (gridTime T m (r.val + 1) - gridTime T m r.val) :=
          pathVar1_le_bound hx₀ hseg.2.1.le (le_max_left _ _) hder
      _ = ((n : ℝ) * max 0 C₀ * T) / ((m : ℝ) + 1) := by
          rw [gridTime_sub]; ring
      _ ≤ C / ((m : ℝ) + 1) :=
          div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  -- For each cell r, pick a test realizing d_r^p - τ (when d_r^p > τ)
  let τ : ℝ := σ / (3 * ((m : ℝ) + 1))
  have hτ_pos : 0 < τ := div_pos hσ (by positivity)
  let d : Fin (m + 1) → ℝ := fun r =>
    locDist (gridTime T m r.val) (gridTime T m (r.val + 1)) z.val 0
  have hex_test : ∀ r : Fin (m + 1),
      (d r) ^ p ≤ τ ∨
      ∃ a : TestOn n p T (gridTime T m r.val) (gridTime T m (r.val + 1)),
        (d r) ^ p - τ < ∑ i : Fin a.1.2.2.1,
          |z.val a.1.1 a.1.2.1 (a.1.2.2.2.val i)| ^ exponent a.1.1 := by
    intro r
    by_cases hle : (d r) ^ p ≤ τ
    · exact Or.inl hle
    · right
      have hgt : τ < (d r) ^ p := not_le.mp hle
      have hsub_pos : 0 < (d r) ^ p - τ := by linarith
      by_contra! hall
      have hbound : localEDist (gridTime T m r.val) (gridTime T m (r.val + 1)) z.val 0 ≤
          ENNReal.ofReal ((d r) ^ p - τ) ^ (1 / p) := by
        rw [localEDist_le hp _ _ _ _ hsub_pos.le]
        intro a
        simpa using hall a
      have hdr_nn : 0 ≤ d r := locDist_nonneg _ _ _ _
      rw [← ofReal_locDist hp hz0 h00 _ _,
        ENNReal.ofReal_rpow_of_nonneg hsub_pos.le (by positivity)] at hbound
      have hdr_le : d r ≤ ((d r) ^ p - τ) ^ (1 / p) :=
        (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hsub_pos.le _)).mp hbound
      have hp_le : (d r) ^ p ≤ (d r) ^ p - τ := by
        calc (d r) ^ p ≤ (((d r) ^ p - τ) ^ (1 / p)) ^ p :=
              Real.rpow_le_rpow hdr_nn hdr_le (by linarith)
          _ = (d r) ^ p - τ := by
              rw [← Real.rpow_mul hsub_pos.le, one_div_mul_cancel (by linarith : p ≠ 0), Real.rpow_one]
      linarith
  -- Extract witness tests on active cells S_act = {r | τ < (d r)^p}
  let S_act : Finset (Fin (m + 1)) := Finset.univ.filter (fun r => τ < (d r) ^ p)
  have hact_ex : ∀ r : Fin (m + 1), r ∈ S_act →
      ∃ a : TestOn n p T (gridTime T m r.val) (gridTime T m (r.val + 1)),
        (d r) ^ p - τ < ∑ i : Fin a.1.2.2.1,
          |z.val a.1.1 a.1.2.1 (a.1.2.2.2.val i)| ^ exponent a.1.1 := by
    intro r hr
    have hgt := (Finset.mem_filter.mp hr).2
    rcases hex_test r with hle | hex
    · linarith
    · exact hex
  choose a_wit ha_wit using hact_ex
  -- Bound ∑_{r ∈ S_act} ((d r)^p - τ) by grouping r ∈ S_act by WordPair ⟨(a_wit r hr).1.1, (a_wit r hr).1.2.1⟩!
  let wpOf : ∀ r : Fin (m + 1), r ∈ S_act → WordPair n p :=
    fun r hr => ⟨(a_wit r hr).1.1, (a_wit r hr).1.2.1⟩
  have hbucket_bound : ∀ jw : WordPair n p,
      ∑ r ∈ S_act.attach.filter (fun r => wpOf r.1 r.2 = jw), ((d r.1) ^ p - τ) ≤
        (2 : ℝ) ^ p * (2 * η) ^ p + (2 : ℝ) ^ p * (C ^ p / ((m : ℝ) + 1)) := by
    rintro ⟨j, w⟩
    let B : Finset {r // r ∈ S_act} := S_act.attach.filter (fun r => wpOf r.1 r.2 = ⟨j, w⟩)
    -- For each r : Fin (m + 1), define len_B r and seg_B r:
    let inB : Fin (m + 1) → Prop := fun r => ∃ hr : r ∈ S_act, wpOf r hr = ⟨j, w⟩
    let lenB : Fin (m + 1) → ℕ := fun r =>
      if h : inB r then (a_wit r h.choose).1.2.2.1 else 0
    let segB : ∀ r : Fin (m + 1), Fin (lenB r) → Segment T := fun r i =>
      if h : inB r then
        (a_wit r h.choose).1.2.2.2.val (i.cast (dif_pos h))
      else Fin.elim0 (i.cast (dif_neg h))
    have hordB : ∀ r, ∀ a b, a < b → (segB r a).val.2 ≤ (segB r b).val.1 := by
      intro r a b hab
      by_cases h : inB r
      · simp only [segB, dif_pos h]
        exact (a_wit r h.choose).1.2.2.2.property _ _ (by simpa using hab)
      · exact Fin.elim0 (a.cast (dif_neg h))
    have hcellB : ∀ r a, gridTime T m r.val ≤ (segB r a).val.1 ∧
        (segB r a).val.2 ≤ gridTime T m (r.val + 1) := by
      intro r a
      by_cases h : inB r
      · simp only [segB, dif_pos h]
        exact (a_wit r h.choose).2 _
      · exact Fin.elim0 (a.cast (dif_neg h))
    have hB_le_all : ∑ r ∈ B, ((d r.1) ^ p - τ) ≤
        ∑ r : Fin (m + 1), ∑ i : Fin (lenB r), |z.val j w (segB r i)| ^ exponent j := by
      -- Map B injectively into Finset.univ : Finset (Fin (m + 1)) via Subtype.val
      have hmap : ∑ r ∈ B, ((d r.1) ^ p - τ) =
          ∑ r ∈ B.map ⟨Subtype.val, Subtype.val_injective⟩, ((d r) ^ p - τ) := by
        rw [Finset.sum_map]; rfl
      rw [hmap]
      refine (Finset.sum_le_sum fun r hr => ?_).trans
        (Finset.sum_le_univ_sum_of_nonneg fun r => Finset.sum_nonneg fun _ _ =>
          Real.rpow_nonneg (abs_nonneg _) _)
      rcases Finset.mem_map.mp hr with ⟨⟨r', hr_act⟩, hrB, rfl⟩
      have hwp : wpOf r' hr_act = ⟨j, w⟩ := (Finset.mem_filter.mp hrB).2
      have hin : inB r' := ⟨hr_act, hwp⟩
      have hlt := (ha_wit r' hin.choose).le
      refine hlt.trans (le_of_eq ?_)
      have hwp' : wpOf r' hin.choose = ⟨j, w⟩ := hin.choose_spec
      -- Rewrite a_wit r' hin.choose using hwp' : ⟨a.1.1, a.1.2.1⟩ = ⟨j, w⟩!
      set aw := a_wit r' hin.choose
      have hjw_eq : (⟨aw.1.1, aw.1.2.1⟩ : WordPair n p) = ⟨j, w⟩ := hwp'
      have hsum_cast : ∑ i : Fin aw.1.2.2.1, |z.val aw.1.1 aw.1.2.1 (aw.1.2.2.2.val i)| ^ exponent aw.1.1 =
          ∑ i : Fin aw.1.2.2.1, |z.val j w (aw.1.2.2.2.val i)| ^ exponent j := by
        rcases aw with ⟨⟨j', w', m', I'⟩, prop'⟩
        dsimp at hjw_eq ⊢
        cases hjw_eq
        rfl
      rw [hsum_cast]
      refine Fintype.sum_equiv (finCongr (dif_pos hin).symm)
        (fun i : Fin aw.1.2.2.1 => |z.val j w (aw.1.2.2.2.val i)| ^ exponent j)
        (fun i : Fin (lenB r') => |z.val j w (segB r' i)| ^ exponent j)
        fun i => ?_
      simp only [finCongr_apply, segB, dif_pos hin]
      exact congr_arg (fun idx => |z.val j w (aw.1.2.2.2.val idx)| ^ exponent j) (Fin.ext rfl)
    refine hB_le_all.trans ?_
    have hq_pos : 0 < exponent j := lt_of_lt_of_le zero_lt_one (exponent_one_le hp j)
    have h2q_le_2p : (2 : ℝ) ^ exponent j ≤ (2 : ℝ) ^ p :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        unfold exponent; exact div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) j.val]))
    calc ∑ r : Fin (m + 1), ∑ i : Fin (lenB r), |z.val j w (segB r i)| ^ exponent j
        ≤ ∑ r : Fin (m + 1), ∑ i : Fin (lenB r),
            (2 : ℝ) ^ p * (|z.val j w (segB r i) - lift p T x₀ j w (segB r i)| ^ exponent j +
              |lift p T x₀ j w (segB r i)| ^ exponent j) := by
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun i _ => ?_
          have hsplit : z.val j w (segB r i) =
              (z.val j w (segB r i) - lift p T x₀ j w (segB r i)) + lift p T x₀ j w (segB r i) := by ring
          calc |z.val j w (segB r i)| ^ exponent j
              = |(z.val j w (segB r i) - lift p T x₀ j w (segB r i)) + lift p T x₀ j w (segB r i)| ^ exponent j := by
                rw [← hsplit]
            _ ≤ (2 : ℝ) ^ exponent j * (|z.val j w (segB r i) - lift p T x₀ j w (segB r i)| ^ exponent j +
                |lift p T x₀ j w (segB r i)| ^ exponent j) := abs_add_rpow_le _ _ hq_pos
            _ ≤ _ := mul_le_mul_of_nonneg_right h2q_le_2p
                (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
      _ = (2 : ℝ) ^ p * (∑ r : Fin (m + 1), ∑ i : Fin (lenB r),
            |z.val j w (segB r i) - lift p T x₀ j w (segB r i)| ^ exponent j) +
          (2 : ℝ) ^ p * (∑ r : Fin (m + 1), ∑ i : Fin (lenB r),
            |lift p T x₀ j w (segB r i)| ^ exponent j) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ p * (2 * η) ^ p + (2 : ℝ) ^ p * (C ^ p / ((m : ℝ) + 1)) := by
          apply add_le_add
          · apply mul_le_mul_of_nonneg_left _ h2p_pos.le
            exact (join_all_cells_le hp hT hz0 hx0_fin m j w lenB segB hordB hcellB).trans
              (Real.rpow_le_rpow (locDist_nonneg _ _ _ _) hz_x₀.le (by linarith))
          · apply mul_le_mul_of_nonneg_left _ h2p_pos.le
            calc ∑ r : Fin (m + 1), ∑ i : Fin (lenB r), |lift p T x₀ j w (segB r i)| ^ exponent j
                ≤ ∑ _ : Fin (m + 1), (C / ((m : ℝ) + 1)) ^ p := by
                  refine Finset.sum_le_sum fun r _ => ?_
                  let t_r : TestOn n p T (gridTime T m r.val) (gridTime T m (r.val + 1)) :=
                    ⟨⟨j, w, lenB r, ⟨segB r, hordB r⟩⟩, hcellB r⟩
                  have h1 := sum_le_locDist_rpow hp hx0_fin h00 _ _ t_r
                  simp only [Pi.zero_apply, sub_zero] at h1
                  exact h1.trans (Real.rpow_le_rpow (locDist_nonneg _ _ _ _) (hsmooth_cell r) (by linarith))
              _ = ((m : ℝ) + 1) * (C ^ p / ((m : ℝ) + 1) ^ p) := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
                  rw [Real.div_rpow hC_pos.le (by positivity)]
              _ ≤ C ^ p / ((m : ℝ) + 1) := by
                  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
                  have hpow2 : ((m : ℝ) + 1) ^ (2 : ℝ) ≤ ((m : ℝ) + 1) ^ p :=
                    Real.rpow_le_rpow_of_exponent_le hm1 hp2
                  rw [Real.rpow_two] at hpow2
                  have hpos_mp : (0 : ℝ) < ((m : ℝ) + 1) ^ p := Real.rpow_pos_of_pos (by positivity) p
                  rw [mul_div_assoc', div_le_div_iff₀ hpos_mp (by positivity)]
                  nlinarith [Real.rpow_pos_of_pos hC_pos p]
  -- Sum over all cells r : Fin (m + 1)!
  have hpart_act : ∑ r ∈ S_act, ((d r) ^ p - τ) ≤
      (Fintype.card (WordPair n p) : ℝ) *
        ((2 : ℝ) ^ p * (2 * η) ^ p + (2 : ℝ) ^ p * (C ^ p / ((m : ℝ) + 1))) := by
    have hattach : ∑ r ∈ S_act, ((d r) ^ p - τ) = ∑ r ∈ S_act.attach, ((d r.1) ^ p - τ) :=
      (Finset.sum_attach S_act (fun r => (d r) ^ p - τ)).symm
    rw [hattach, ← Finset.sum_fiberwise_of_maps_to (g := fun r => wpOf r.1 r.2)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    calc ∑ jw ∈ (Finset.univ : Finset (WordPair n p)),
          ∑ r ∈ S_act.attach.filter (fun r => wpOf r.1 r.2 = jw), ((d r.1) ^ p - τ)
        ≤ ∑ _ ∈ (Finset.univ : Finset (WordPair n p)),
          ((2 : ℝ) ^ p * (2 * η) ^ p + (2 : ℝ) ^ p * (C ^ p / ((m : ℝ) + 1))) :=
          Finset.sum_le_sum fun jw _ => hbucket_bound jw
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have htotal_le : ∑ r : Fin (m + 1), (d r) ^ p ≤
      ((m : ℝ) + 1) * τ + ∑ r ∈ S_act, ((d r) ^ p - τ) := by
    have hpt : ∀ r : Fin (m + 1), (d r) ^ p ≤ τ + if r ∈ S_act then ((d r) ^ p - τ) else 0 := by
      intro r
      split_ifs with hr
      · linarith
      · have hle : (d r) ^ p ≤ τ := not_lt.mp (by simpa [S_act] using hr)
        linarith
    calc ∑ r : Fin (m + 1), (d r) ^ p
        ≤ ∑ r : Fin (m + 1), (τ + if r ∈ S_act then ((d r) ^ p - τ) else 0) :=
          Finset.sum_le_sum fun r _ => hpt r
      _ = ((m : ℝ) + 1) * τ + ∑ r ∈ S_act, ((d r) ^ p - τ) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter]
          simp [Finset.filter_mem_eq_inter]
  have ht1 : ((m : ℝ) + 1) * τ = σ / 3 := by
    dsimp [τ]
    have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hm_ne]
  have ht2 : (Fintype.card (WordPair n p) : ℝ) * ((2 : ℝ) ^ p * (2 * η) ^ p) < σ / 3 := by
    have h2η : (2 * η) ^ p = σ / (6 * F * (2 : ℝ) ^ p) := by
      dsimp [η]
      rw [mul_div_cancel₀ _ two_ne_zero,
        ← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : p ≠ 0), Real.rpow_one]
    rw [h2η]
    have hcard_lt : (Fintype.card (WordPair n p) : ℝ) < F := by dsimp [F]; linarith
    calc (Fintype.card (WordPair n p) : ℝ) * ((2 : ℝ) ^ p * (σ / (6 * F * (2 : ℝ) ^ p)))
        ≤ F * ((2 : ℝ) ^ p * (σ / (6 * F * (2 : ℝ) ^ p))) :=
          mul_le_mul_of_nonneg_right hcard_lt.le (by positivity)
      _ = σ / 6 := by
          have hFn : F ≠ 0 := hF_pos.ne'
          have h2n : (2 : ℝ) ^ p ≠ 0 := h2p_pos.ne'
          field_simp [hFn, h2n]
      _ < σ / 3 := by linarith
  have ht3 : (Fintype.card (WordPair n p) : ℝ) * ((2 : ℝ) ^ p * (C ^ p / ((m : ℝ) + 1))) < σ / 3 := by
    have hmN : (6 * F * (2 : ℝ) ^ p * C ^ p / σ) < (m : ℝ) + 1 := by
      have h1 : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hcard_le : (Fintype.card (WordPair n p) : ℝ) ≤ F := by dsimp [F]; linarith
    calc (Fintype.card (WordPair n p) : ℝ) * ((2 : ℝ) ^ p * (C ^ p / ((m : ℝ) + 1)))
        ≤ F * ((2 : ℝ) ^ p * (C ^ p / ((m : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (F * (2 : ℝ) ^ p * C ^ p) / ((m : ℝ) + 1) := by ring
      _ ≤ σ / 6 := by
          rw [div_le_iff₀ (by positivity)]
          have hmul := (div_lt_iff₀ hσ).mp hmN
          nlinarith
      _ < σ / 3 := by linarith
  calc ∑ r : Fin (m + 1), (d r) ^ p
      ≤ ((m : ℝ) + 1) * τ +
        ((Fintype.card (WordPair n p) : ℝ) * ((2 : ℝ) ^ p * (2 * η) ^ p) +
         (Fintype.card (WordPair n p) : ℝ) * ((2 : ℝ) ^ p * (C ^ p / ((m : ℝ) + 1)))) := by
        linarith [htotal_le, hpart_act]
    _ < σ / 3 + (σ / 3 + σ / 3) := by linarith [ht1, ht2, ht3]
    _ = σ := by ring



lemma holder3_finset {ι : Type*} (s : Finset ι) (u₁ u₂ u₃ : ι → ℝ)
    {θ₁ θ₂ θ₃ K₁ K₂ K₃ : ℝ}
    (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (hθ₃ : 0 ≤ θ₃) (hθ : θ₁ + θ₂ + θ₃ = 1)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    (hu₁ : ∀ l ∈ s, 0 ≤ u₁ l) (hu₂ : ∀ l ∈ s, 0 ≤ u₂ l) (hu₃ : ∀ l ∈ s, 0 ≤ u₃ l)
    (hS₁ : ∑ l ∈ s, u₁ l ≤ K₁) (hS₂ : ∑ l ∈ s, u₂ l ≤ K₂) (hS₃ : ∑ l ∈ s, u₃ l ≤ K₃) :
    ∑ l ∈ s, (u₁ l) ^ θ₁ * (u₂ l) ^ θ₂ * (u₃ l) ^ θ₃ ≤
      K₁ ^ θ₁ * K₂ ^ θ₂ * K₃ ^ θ₃ := by
  set P := K₁ ^ θ₁ * K₂ ^ θ₂ * K₃ ^ θ₃
  have hP_pos : 0 < P := by dsimp [P]; positivity
  calc ∑ l ∈ s, (u₁ l) ^ θ₁ * (u₂ l) ^ θ₂ * (u₃ l) ^ θ₃
      = ∑ l ∈ s, P * ((u₁ l / K₁) ^ θ₁ * (u₂ l / K₂) ^ θ₂ * (u₃ l / K₃) ^ θ₃) := by
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [Real.div_rpow (hu₁ l hl) hK₁.le, Real.div_rpow (hu₂ l hl) hK₂.le,
          Real.div_rpow (hu₃ l hl) hK₃.le]
        dsimp [P]
        have h1 : K₁ ^ θ₁ ≠ 0 := (Real.rpow_pos_of_pos hK₁ _).ne'
        have h2 : K₂ ^ θ₂ ≠ 0 := (Real.rpow_pos_of_pos hK₂ _).ne'
        have h3 : K₃ ^ θ₃ ≠ 0 := (Real.rpow_pos_of_pos hK₃ _).ne'
        field_simp
    _ ≤ ∑ l ∈ s, P * (θ₁ * (u₁ l / K₁) + θ₂ * (u₂ l / K₂) + θ₃ * (u₃ l / K₃)) := by
        refine Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left ?_ hP_pos.le
        exact Real.geom_mean_le_arith_mean3_weighted hθ₁ hθ₂ hθ₃
          (div_nonneg (hu₁ l hl) hK₁.le) (div_nonneg (hu₂ l hl) hK₂.le) (div_nonneg (hu₃ l hl) hK₃.le) hθ
    _ = P * (θ₁ * ((∑ l ∈ s, u₁ l) / K₁) + θ₂ * ((∑ l ∈ s, u₂ l) / K₂) + θ₃ * ((∑ l ∈ s, u₃ l) / K₃)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div]
    _ ≤ P * (θ₁ * 1 + θ₂ * 1 + θ₃ * 1) := by
        apply mul_le_mul_of_nonneg_left _ hP_pos.le
        apply add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left ((div_le_one hK₁).mpr hS₁) hθ₁)
          (mul_le_mul_of_nonneg_left ((div_le_one hK₂).mpr hS₂) hθ₂))
          (mul_le_mul_of_nonneg_left ((div_le_one hK₃).mpr hS₃) hθ₃)
    _ = P := by rw [mul_one, mul_one, mul_one, hθ, mul_one]

/-- Helper: every segment I = (a, b) with no grid point in [a, b] lies strictly inside some cell r. -/
lemma segment_in_cell_of_no_grid {T : ℝ} (hT : 0 < T) (m : ℕ) (I : Segment T)
    (hno : ∀ r : Fin (m + 2), ¬ (I.val.1 ≤ gridTime T m r.val ∧ gridTime T m r.val ≤ I.val.2)) :
    ∃ r : Fin (m + 1), gridTime T m r.val ≤ I.val.1 ∧ I.val.2 ≤ gridTime T m (r.val + 1) := by
  let below : Finset (Fin (m + 1)) :=
    Finset.univ.filter (fun r : Fin (m + 1) => gridTime T m r.val ≤ I.val.1)
  have hne : below.Nonempty := ⟨⟨0, Nat.zero_lt_succ m⟩, by
    simp [below, gridTime_zero, I.property.1]⟩
  let r₀ := below.max' hne
  have hr₀_lo : gridTime T m r₀.val ≤ I.val.1 := (Finset.mem_filter.mp (below.max'_mem hne)).2
  refine ⟨r₀, hr₀_lo, ?_⟩
  have ha_lt_next : I.val.1 < gridTime T m (r₀.val + 1) := by
    by_cases hlast : r₀.val + 1 = m + 1
    · rw [hlast, gridTime_last]
      exact lt_of_lt_of_le I.property.2.1 I.property.2.2
    · have hlt : r₀.val + 1 < m + 1 := by omega
      by_contra! hge
      have hmem : (⟨r₀.val + 1, hlt⟩ : Fin (m + 1)) ∈ below := by
        simp [below, hge]
      have hle_max := below.le_max' ⟨r₀.val + 1, hlt⟩ hmem
      have hval : r₀.val + 1 ≤ r₀.val := Fin.le_iff_val_le_val.mp hle_max
      omega
  by_contra! hb_gt
  exact hno ⟨r₀.val + 1, Nat.succ_lt_succ r₀.isLt⟩ ⟨ha_lt_next.le, hb_gt.le⟩

theorem geometric_sampled_exists (hp2 : 2 ≤ p) (hT : 0 < T) :
    let mInst : MetricSpace (Geometric n p T) := geometricMetric n p T (by linarith) hT
    ∃ (read : ℕ → Geometric n p T → ℕ → ℝ)
      (draw : ℕ → (ℕ → ℝ) → Geometric n p T),
      (∀ m, @Continuous (Geometric n p T) (ℕ → ℝ)
        mInst.toUniformSpace.toTopologicalSpace inferInstance (read m)) ∧
      (∀ m, @Continuous (ℕ → ℝ) (Geometric n p T)
        inferInstance mInst.toUniformSpace.toTopologicalSpace (draw m)) ∧
      (∀ x : Geometric n p T, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
        ∀ m ≥ N, ∀ z, @dist _ mInst.toDist z x < δ →
          @dist _ mInst.toDist (draw m (read m z)) x < ε) := by
  have hp : 1 ≤ p := by linarith
  let mInst : MetricSpace (Geometric n p T) := geometricMetric n p T hp hT
  letI : MetricSpace (Geometric n p T) := mInst
  letI : UniformSpace (Geometric n p T) := mInst.toUniformSpace
  letI : TopologicalSpace (Geometric n p T) := mInst.toUniformSpace.toTopologicalSpace
  have hN2 : 2 ≤ ⌊p⌋₊ := Nat.le_floor hp2
  have hNpos : (0 : ℝ) < ⌊p⌋₊ := by exact_mod_cast (show 0 < ⌊p⌋₊ by omega)
  obtain ⟨Cb, hCb1, hCb⟩ := exists_buildStep_var_const n ⌊p⌋₊
  refine ⟨geomRead (n := n) (p := p) hT, geomDraw (n := n) hp T,
    fun m => continuous_geomRead hp hT m,
    fun m => continuous_geomDraw hp hT m, ?_⟩
  intro x ε hε
  let Z0 : Geometric n p T := zeroGeometric n p T hp
  let B : ℝ := 2 + dist x Z0
  have hBp_pos : 0 < B ^ p := Real.rpow_pos_of_pos (by dsimp [B]; have := dist_nonneg (x := x) (y := Z0); positivity) p
  -- Constants for intra-cell + 3-fold Chen expansion:
  -- Intra-cell sum ≤ 2^p * (1 + Cb^p) * S_m(z)
  -- Crossing sum has at most (⌊p⌋₊ + 1)^2 pairs (i₁, i₃), each contributing ≤ 2^p * K_bnd^(θ₁+θ₃) * (B^p)^θ₂ ≤ 2^p * K_bnd^(1/N) * B^p
  -- where K_bnd = (1 + Cb)^p * S_m(z)!
  let C_intra : ℝ := (2 : ℝ) ^ p * (1 + Cb ^ p)
  let M_pairs : ℝ := (((⌊p⌋₊ + 1) * (⌊p⌋₊ + 1) : ℕ) : ℝ)
  have hMp_pos : 0 < M_pairs := by dsimp [M_pairs]; positivity
  let C_cross : ℝ := (2 : ℝ) ^ p * (M_pairs ^ (p + 1)) * (2 : ℝ) ^ p * (B ^ p)
  have hCc_pos : 0 < C_cross := by dsimp [C_cross]; positivity
  -- Target bound on (dist (draw m (read m z)) z) < ε / 2 (and dist z x < ε / 2 -> dist (draw m (read m z)) x < ε!)
  let target_p : ℝ := (ε / 2) ^ p
  have htp_pos : 0 < target_p := Real.rpow_pos_of_pos (by linarith) p
  -- Pick K_bnd ≤ min 1 ((target_p / (4 * C_cross)) ^ ⌊p⌋₊), and σ ≤ min (target_p / (4 * C_intra)) (K_bnd / ((1 + Cb) ^ p))!
  let K_target : ℝ := min 1 ((target_p / (4 * C_cross)) ^ (⌊p⌋₊ : ℝ))
  have hKt_pos : 0 < K_target := lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos htp_pos (by positivity)) _)
  have hCi_pos : 0 < C_intra := by
    have : 0 ≤ Cb ^ p := Real.rpow_nonneg (zero_le_one.trans hCb1) p
    dsimp [C_intra]; positivity
  let σ : ℝ := min (target_p / (4 * C_intra)) (K_target / ((1 + Cb) ^ p))
  have hσ_pos : 0 < σ := by
    have : 0 < (1 + Cb) ^ p := Real.rpow_pos_of_pos (by linarith) p
    exact lt_min (div_pos htp_pos (by positivity)) (div_pos hKt_pos this)
  obtain ⟨δ₀, hδ₀_pos, N, hcell_small⟩ := cell_locDist_sum_small hp2 hT x hσ_pos
  let δ : ℝ := min 1 (min (ε / 2) δ₀)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min (by linarith) hδ₀_pos)
  refine ⟨δ, hδ_pos, N, fun m hm z hzx => ?_⟩
  have hzx_1 : dist z x < 1 := lt_of_lt_of_le hzx (min_le_left _ _)
  have hzx_ε2 : dist z x < ε / 2 := lt_of_lt_of_le hzx ((min_le_right _ _).trans (min_le_left _ _))
  have hzx_δ₀ : dist z x < δ₀ := lt_of_lt_of_le hzx ((min_le_right _ _).trans (min_le_right _ _))
  let Z : Geometric n p T := geomDraw (n := n) hp T m (geomRead hT m z)
  suffices hZz : dist Z z ≤ ε / 2 by
    calc dist Z x ≤ dist Z z + dist z x := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hZz hzx_ε2
      _ = ε := by ring
  rw [← locDist_zero_T_geometric hp hT Z z]
  refine locDist_le_of_sum_le hp 0 T Z.val z.val (by linarith) fun a => ?_
  -- Unpack test `a : TestOn n p T 0 T`
  let j := a.1.1
  let w := a.1.2.1
  let k := j.val + 1
  let q := exponent j
  have hq1 : 1 ≤ q := exponent_one_le hp j
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hq_le_p : q ≤ p := by
    dsimp [q, exponent]; exact div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) j.val])
  have h2q_le_2p : (2 : ℝ) ^ q ≤ (2 : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq_le_p
  let L := a.1.2.2.1
  let I := a.1.2.2.2.val
  have hI_ord := a.1.2.2.2.property
  have hz0 := geometric_finite hp hT z
  have hZ0_fin := geometric_finite hp hT Z
  have h00 := variationEDist_zero_self (n := n) (T := T) hp
  have hz_B : locDist 0 T z.val 0 ≤ B := by
    have hzZ0 : locDist 0 T z.val 0 = dist z Z0 := locDist_zero_T_geometric hp hT z Z0
    rw [hzZ0]
    have := dist_triangle z x Z0
    dsimp [B]; linarith [hzx_1.le]
  let dz : Fin (m + 1) → ℝ := fun r => locDist (gridTime T m r.val) (gridTime T m (r.val + 1)) z.val 0
  let dZ : Fin (m + 1) → ℝ := fun r => locDist (gridTime T m r.val) (gridTime T m (r.val + 1)) Z.val 0
  have hdZ_le : ∀ r, dZ r ≤ Cb * dz r := fun r => draw_read_cell_locDist_le hp hT hCb m r z
  have hSm_lt : ∑ r : Fin (m + 1), (dz r) ^ p < σ := hcell_small m hm z hzx_δ₀
  -- Split Fin L into S_cross (segments containing at least one grid point) and S_intra (no grid point in segment)
  let gridPts : Fin L → Finset (Fin (m + 2)) := fun l =>
    Finset.univ.filter (fun r : Fin (m + 2) => (I l).val.1 ≤ gridTime T m r.val ∧ gridTime T m r.val ≤ (I l).val.2)
  let S_cross : Finset (Fin L) := Finset.univ.filter (fun l => (gridPts l).Nonempty)
  let S_intra : Finset (Fin L) := Finset.univ.filter (fun l => ¬ (gridPts l).Nonempty)
  let f_diff : Fin L → ℝ := fun l => |Z.val j w (I l) - z.val j w (I l)| ^ q
  have hsplit_L : ∑ l : Fin L, f_diff l = ∑ l ∈ S_intra, f_diff l + ∑ l ∈ S_cross, f_diff l := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l => (gridPts l).Nonempty)]
    ring
  -- Part 1: Bound ∑ l ∈ S_intra, f_diff l ≤ target_p / 2
  have hintra_le : ∑ l ∈ S_intra, f_diff l ≤ target_p / 2 := by
    -- Every l ∈ S_intra lies in some cell cellOf l : Fin (m + 1)
    have hex_cell : ∀ l : Fin L, l ∈ S_intra →
        ∃ r : Fin (m + 1), gridTime T m r.val ≤ (I l).val.1 ∧ (I l).val.2 ≤ gridTime T m (r.val + 1) := by
      intro l hl
      have hemp : ¬ (gridPts l).Nonempty := (Finset.mem_filter.mp hl).2
      refine segment_in_cell_of_no_grid hT m (I l) fun r hr => hemp ⟨r, ?_⟩
      simp [gridPts, hr]
    choose cellOf hcellOf using hex_cell
    have hattach : ∑ l ∈ S_intra, f_diff l = ∑ l ∈ S_intra.attach, f_diff l.1 :=
      (Finset.sum_attach S_intra f_diff).symm
    rw [hattach, ← Finset.sum_fiberwise_of_maps_to (g := fun l => cellOf l.1 l.2)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hper_cell : ∀ r : Fin (m + 1),
        ∑ l ∈ S_intra.attach.filter (fun l => cellOf l.1 l.2 = r), f_diff l.1 ≤
          (2 : ℝ) ^ p * ((dZ r) ^ p + (dz r) ^ p) := by
      intro r
      let Sr : Finset (Fin L) := (S_intra.attach.filter (fun l => cellOf l.1 l.2 = r)).map
        ⟨Subtype.val, Subtype.val_injective⟩
      have hmap : ∑ l ∈ S_intra.attach.filter (fun l => cellOf l.1 l.2 = r), f_diff l.1 =
          ∑ l ∈ Sr, f_diff l := by rw [Finset.sum_map]; rfl
      rw [hmap]
      have hSr_cell : ∀ l ∈ Sr, gridTime T m r.val ≤ (I l).val.1 ∧ (I l).val.2 ≤ gridTime T m (r.val + 1) := by
        intro l hl
        rcases Finset.mem_map.mp hl with ⟨⟨l', hl_in⟩, hl_filt, rfl⟩
        have heq_r : cellOf l' hl_in = r := (Finset.mem_filter.mp hl_filt).2
        rw [← heq_r]; exact hcellOf l' hl_in
      calc ∑ l ∈ Sr, |Z.val j w (I l) - z.val j w (I l)| ^ q
          ≤ ∑ l ∈ Sr, (2 : ℝ) ^ p * (|Z.val j w (I l) - (0 : Increments n p T) j w (I l)| ^ q +
              |z.val j w (I l) - (0 : Increments n p T) j w (I l)| ^ q) := by
            refine Finset.sum_le_sum fun l _ => ?_
            simp only [Pi.zero_apply, sub_zero]
            have h1 : |Z.val j w (I l) - z.val j w (I l)| ^ q =
                |Z.val j w (I l) + (- z.val j w (I l))| ^ q := by ring_nf
            rw [h1]
            refine (abs_add_rpow_le _ _ hq_pos).trans ?_
            rw [abs_neg]
            exact mul_le_mul_of_nonneg_right h2q_le_2p
              (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
        _ = (2 : ℝ) ^ p * ((∑ l ∈ Sr, |Z.val j w (I l) - (0 : Increments n p T) j w (I l)| ^ q) +
              (∑ l ∈ Sr, |z.val j w (I l) - (0 : Increments n p T) j w (I l)| ^ q)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ (2 : ℝ) ^ p * ((dZ r) ^ p + (dz r) ^ p) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (sum_subpartition_le hp hZ0_fin h00 j w I hI_ord Sr hSr_cell)
                (sum_subpartition_le hp hz0 h00 j w I hI_ord Sr hSr_cell))
              (by positivity)
    calc ∑ r : Fin (m + 1), ∑ l ∈ S_intra.attach.filter (fun l => cellOf l.1 l.2 = r), f_diff l.1
        ≤ ∑ r : Fin (m + 1), (2 : ℝ) ^ p * ((dZ r) ^ p + (dz r) ^ p) :=
          Finset.sum_le_sum fun r _ => hper_cell r
      _ ≤ ∑ r : Fin (m + 1), (2 : ℝ) ^ p * (Cb ^ p * (dz r) ^ p + (dz r) ^ p) := by
          refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
          rw [← Real.mul_rpow (zero_le_one.trans hCb1) (locDist_nonneg _ _ _ _)]
          exact Real.rpow_le_rpow (locDist_nonneg _ _ _ _) (hdZ_le r) (by linarith)
      _ = C_intra * ∑ r : Fin (m + 1), (dz r) ^ p := by
          dsimp [C_intra]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ C_intra * (target_p / (4 * C_intra)) :=
          mul_le_mul_of_nonneg_left (hSm_lt.le.trans (min_le_left _ _)) hCi_pos.le
      _ = target_p / 4 := mul_div_cancel_factor C_intra target_p 4 hCi_pos.ne'
      _ ≤ target_p / 2 := by linarith
  -- Part 2: Bound ∑ l ∈ S_cross, f_diff l ≤ target_p / 2 via 3-fold Chen + holder3_finset!
  have hcross_le : ∑ l ∈ S_cross, f_diff l ≤ target_p / 2 := by
    let wl := List.ofFn w
    have hwl : wl.length = k := List.length_ofFn
    have hk_le_N : k ≤ ⌊p⌋₊ := j.isLt
    -- For each l ∈ S_cross, define uIdx l ≤ vIdx l in Fin (m + 2)
    let uIdx : ∀ l ∈ S_cross, Fin (m + 2) := fun l hl =>
      (gridPts l).min' (Finset.mem_filter.mp hl).2
    let vIdx : ∀ l ∈ S_cross, Fin (m + 2) := fun l hl =>
      (gridPts l).max' (Finset.mem_filter.mp hl).2
    let uTime : ∀ l ∈ S_cross, ℝ := fun l hl => gridTime T m (uIdx l hl).val
    let vTime : ∀ l ∈ S_cross, ℝ := fun l hl => gridTime T m (vIdx l hl).val
    have huv_idx : ∀ l (hl : l ∈ S_cross), uIdx l hl ≤ vIdx l hl := fun l hl =>
      (gridPts l).min'_le _ ((gridPts l).max'_mem _)
    have huv_bounds : ∀ l (hl : l ∈ S_cross),
        (I l).val.1 ≤ uTime l hl ∧ uTime l hl ≤ vTime l hl ∧ vTime l hl ≤ (I l).val.2 := by
      intro l hl
      have hu := (Finset.mem_filter.mp ((gridPts l).min'_mem (Finset.mem_filter.mp hl).2)).2
      have hv := (Finset.mem_filter.mp ((gridPts l).max'_mem (Finset.mem_filter.mp hl).2)).2
      exact ⟨hu.1, gridTime_mono hT m (huv_idx l hl), hv.2⟩
    -- Left cell witness when (I l).val.1 < uTime l hl:
    have hleft_cell : ∀ l (hl : l ∈ S_cross), (I l).val.1 < uTime l hl →
        0 < (uIdx l hl).val ∧
        gridTime T m ((uIdx l hl).val - 1) < (I l).val.1 ∧
        uTime l hl = gridTime T m (((uIdx l hl).val - 1) + 1) := by
      intro l hl hlt
      have hpos : 0 < (uIdx l hl).val := by
        by_contra! h0
        have heq0 : (uIdx l hl).val = 0 := by omega
        dsimp [uTime] at hlt
        rw [heq0, gridTime_zero] at hlt
        linarith [(I l).property.1]
      refine ⟨hpos, ?_, ?_⟩
      · let prev : Fin (m + 2) := ⟨(uIdx l hl).val - 1, by omega⟩
        have hnot : prev ∉ gridPts l := fun hmem => by
          have hle := (gridPts l).min'_le prev hmem
          have hval : (uIdx l hl).val ≤ (uIdx l hl).val - 1 := Fin.le_iff_val_le_val.mp hle
          omega
        have hprev_le_b : gridTime T m prev.val ≤ (I l).val.2 :=
          (gridTime_mono hT m (show prev.val ≤ (uIdx l hl).val by dsimp [prev]; omega)).trans
            ((huv_bounds l hl).2.1.trans (huv_bounds l hl).2.2)
        by_contra! hge
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge, hprev_le_b⟩)
      · dsimp [uTime]; congr 1; omega
    -- Right cell witness when vTime l hl < (I l).val.2:
    have hright_cell : ∀ l (hl : l ∈ S_cross), vTime l hl < (I l).val.2 →
        (vIdx l hl).val < m + 1 ∧
        (I l).val.2 < gridTime T m ((vIdx l hl).val + 1) := by
      intro l hl hlt
      have hlt_m : (vIdx l hl).val < m + 1 := by
        by_contra! hge
        have heqm : (vIdx l hl).val = m + 1 := by omega
        dsimp [vTime] at hlt
        rw [heqm, gridTime_last] at hlt
        linarith [(I l).property.2.2]
      refine ⟨hlt_m, ?_⟩
      let nxt : Fin (m + 2) := ⟨(vIdx l hl).val + 1, Nat.succ_lt_succ hlt_m⟩
      have hnot : nxt ∉ gridPts l := fun hmem => by
        have hle := (gridPts l).le_max' nxt hmem
        have hval : (vIdx l hl).val + 1 ≤ (vIdx l hl).val := Fin.le_iff_val_le_val.mp hle
        omega
      have ha_le_nxt : (I l).val.1 ≤ gridTime T m nxt.val :=
        (huv_bounds l hl).1.trans ((huv_bounds l hl).2.1.trans
          (gridTime_mono hT m (Nat.le_succ _)))
      by_contra! hge
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_le_nxt, hge⟩)
    -- 3-fold Chen expansion on S_cross!
    let Pairs : Finset (ℕ × ℕ) :=
      ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
        (fun ac => ac.1 + ac.2 ≤ k ∧ (0 < ac.1 ∨ 0 < ac.2)))
    have hPairs_card : (Pairs.card : ℝ) ≤ M_pairs := by
      have hle : Pairs.card ≤ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).card :=
        Finset.card_filter_le _ _
      simp only [Finset.card_product, Finset.card_range] at hle
      have hk1 : k + 1 ≤ ⌊p⌋₊ + 1 := Nat.succ_le_succ hk_le_N
      have hmul : (k + 1) * (k + 1) ≤ (⌊p⌋₊ + 1) * (⌊p⌋₊ + 1) := Nat.mul_le_mul hk1 hk1
      dsimp [M_pairs]
      exact_mod_cast hle.trans hmul
    -- Express Z.val j w (I l) - z.val j w (I l) as sum over (i₁, i₃) ∈ Pairs!
    have hchen3_diff : ∀ l (hl : l ∈ S_cross),
        Z.val j w (I l) - z.val j w (I l) =
        ∑ ac ∈ Pairs,
          let i₁ := ac.1; let i₃ := ac.2; let i₂ := k - i₁ - i₃
          let w₁ := wl.take i₁
          let w₂ := (wl.drop i₁).take i₂
          let w₃ := (wl.drop i₁).drop i₂
          (incTAlg Z.val (I l).val.1 (uTime l hl) w₁ *
            incTAlg z.val (uTime l hl) (vTime l hl) w₂ *
            incTAlg Z.val (vTime l hl) (I l).val.2 w₃ -
           incTAlg z.val (I l).val.1 (uTime l hl) w₁ *
            incTAlg z.val (uTime l hl) (vTime l hl) w₂ *
            incTAlg z.val (vTime l hl) (I l).val.2 w₃) := by
      intro l hl
      have hb := huv_bounds l hl
      have ha0 := (I l).property.1
      have hbT := (I l).property.2.2
      have expand3 : ∀ W : Geometric n p T,
          W.val j w (I l) =
          ∑ ac ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun ac => ac.1 + ac.2 ≤ k),
            incTAlg W.val (I l).val.1 (uTime l hl) (wl.take ac.1) *
            incTAlg W.val (uTime l hl) (vTime l hl) ((wl.drop ac.1).take (k - ac.1 - ac.2)) *
            incTAlg W.val (vTime l hl) (I l).val.2 ((wl.drop ac.1).drop (k - ac.1 - ac.2)) := by
        intro W
        rw [← incTAlg_ofFn W.val j w (I l)]
        change incTAlg W.val (I l).val.1 (I l).val.2 wl = _
        rw [geometric_chen hp hT W ha0 hb.1 (hb.2.1.trans hb.2.2) hbT wl (by rw [hwl]; exact hk_le_N)]
        simp only [tMul, hwl]
        have hinner : ∀ i₁ ∈ Finset.range (k + 1),
            incTAlg W.val (I l).val.1 (uTime l hl) (wl.take i₁) *
              incTAlg W.val (uTime l hl) (I l).val.2 (wl.drop i₁) =
            ∑ i₃ ∈ (Finset.range (k + 1)).filter (fun i₃ => i₁ + i₃ ≤ k),
              incTAlg W.val (I l).val.1 (uTime l hl) (wl.take i₁) *
              incTAlg W.val (uTime l hl) (vTime l hl) ((wl.drop i₁).take (k - i₁ - i₃)) *
              incTAlg W.val (vTime l hl) (I l).val.2 ((wl.drop i₁).drop (k - i₁ - i₃)) := by
          intro i₁ hi₁
          have hi₁_le : i₁ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₁)
          have hdl : (wl.drop i₁).length = k - i₁ := by simp [hwl]
          rw [geometric_chen hp hT W (ha0.trans hb.1) hb.2.1 hb.2.2 hbT (wl.drop i₁) (by omega)]
          simp only [tMul, hdl, Finset.mul_sum]
          -- Reindex i₂ ∈ range (k - i₁ + 1) by i₃ = k - i₁ - i₂!
          refine Finset.sum_bij (fun i₂ _ => k - i₁ - i₂) ?_ ?_ ?_ ?_
          · intro i₂ hi₂
            have := Finset.mem_range.mp hi₂
            simp only [Finset.mem_filter, Finset.mem_range]; omega
          · intro a₁ ha₁ a₂ ha₂ heq
            have := Finset.mem_range.mp ha₁; have := Finset.mem_range.mp ha₂; omega
          · intro i₃ hi₃
            simp only [Finset.mem_filter, Finset.mem_range] at hi₃
            exact ⟨k - i₁ - i₃, Finset.mem_range.mpr (by omega), by omega⟩
          · intro i₂ hi₂
            have hi₂_le : i₂ ≤ k - i₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₂)
            have hsub_eq : k - i₁ - (k - i₁ - i₂) = i₂ := by omega
            rw [hsub_eq]; ring
        rw [Finset.sum_congr rfl hinner, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_filter]
      rw [expand3 Z, expand3 z, ← Finset.sum_sub_distrib]
      -- Match middle factor Z(uTime, vTime) = z(uTime, vTime) by draw_read_grid_eq!
      have hmid_eq : ∀ ac ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun ac => ac.1 + ac.2 ≤ k),
          incTAlg Z.val (uTime l hl) (vTime l hl) ((wl.drop ac.1).take (k - ac.1 - ac.2)) =
          incTAlg z.val (uTime l hl) (vTime l hl) ((wl.drop ac.1).take (k - ac.1 - ac.2)) := by
        intro ac _
        exact draw_read_grid_eq hp hT m z (huv_idx l hl)
          (Nat.le_of_lt_succ (vIdx l hl).isLt) _ (by simp [hwl]; omega)
      have hcongr_all :
          ∑ ac ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun ac => ac.1 + ac.2 ≤ k),
            (incTAlg Z.val (I l).val.1 (uTime l hl) (wl.take ac.1) *
              incTAlg Z.val (uTime l hl) (vTime l hl) ((wl.drop ac.1).take (k - ac.1 - ac.2)) *
              incTAlg Z.val (vTime l hl) (I l).val.2 ((wl.drop ac.1).drop (k - ac.1 - ac.2)) -
             incTAlg z.val (I l).val.1 (uTime l hl) (wl.take ac.1) *
              incTAlg z.val (uTime l hl) (vTime l hl) ((wl.drop ac.1).take (k - ac.1 - ac.2)) *
              incTAlg z.val (vTime l hl) (I l).val.2 ((wl.drop ac.1).drop (k - ac.1 - ac.2))) =
          ∑ ac ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun ac => ac.1 + ac.2 ≤ k),
            (incTAlg Z.val (I l).val.1 (uTime l hl) (wl.take ac.1) *
              incTAlg z.val (uTime l hl) (vTime l hl) ((wl.drop ac.1).take (k - ac.1 - ac.2)) *
              incTAlg Z.val (vTime l hl) (I l).val.2 ((wl.drop ac.1).drop (k - ac.1 - ac.2)) -
             incTAlg z.val (I l).val.1 (uTime l hl) (wl.take ac.1) *
              incTAlg z.val (uTime l hl) (vTime l hl) ((wl.drop ac.1).take (k - ac.1 - ac.2)) *
              incTAlg z.val (vTime l hl) (I l).val.2 ((wl.drop ac.1).drop (k - ac.1 - ac.2))) := by
        refine Finset.sum_congr rfl fun ac hac => by rw [hmid_eq ac hac]
      rw [hcongr_all]
      symm
      refine Finset.sum_subset (fun ac hac => by
        simp only [Finset.mem_filter, Pairs] at hac ⊢
        exact ⟨hac.1, hac.2.1⟩) fun ac hac hnot => ?_
      simp only [Finset.mem_filter, Pairs] at hac hnot
      have hno_pos : ¬ (0 < ac.1 ∨ 0 < ac.2) := fun h => hnot ⟨hac.1, hac.2, h⟩
      have h00_ac : ac.1 = 0 ∧ ac.2 = 0 := by omega
      rcases ac with ⟨i₁, i₃⟩
      rcases h00_ac with ⟨rfl, rfl⟩
      have hdrop_nil : wl.drop k = [] := by simp [hwl]
      simp [hdrop_nil, incTAlg_nil]
    -- Apply abs_sum_rpow_le over Pairs, then exchange sums over S_cross.attach and Pairs!
    have hattach_c : ∑ l ∈ S_cross, f_diff l = ∑ l ∈ S_cross.attach, f_diff l.1 :=
      (Finset.sum_attach S_cross f_diff).symm
    rw [hattach_c]
    have hMp_rpow : (Pairs.card : ℝ) ^ q ≤ M_pairs ^ p := by
      calc (Pairs.card : ℝ) ^ q
          ≤ M_pairs ^ q := Real.rpow_le_rpow (Nat.cast_nonneg _) hPairs_card hq_pos.le
        _ ≤ M_pairs ^ p := Real.rpow_le_rpow_of_exponent_le
            (by dsimp [M_pairs]; exact_mod_cast (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _) : 1 ≤ (⌊p⌋₊ + 1) * (⌊p⌋₊ + 1)))
            hq_le_p
    -- Bound each fixed pair ac = (i₁, i₃) ∈ Pairs summed over l ∈ S_cross.attach via holder3_finset!
    let K_bnd : ℝ := ((1 + Cb) ^ p) * σ
    have hKbnd_pos : 0 < K_bnd := mul_pos (Real.rpow_pos_of_pos (by linarith) p) hσ_pos
    have hKbnd_le_Kt : K_bnd ≤ K_target := by
      dsimp [K_bnd]
      have h1 : σ ≤ K_target / ((1 + Cb) ^ p) := min_le_right _ _
      have hpos1 : 0 < (1 + Cb) ^ p := Real.rpow_pos_of_pos (by linarith) p
      calc ((1 + Cb) ^ p) * σ ≤ ((1 + Cb) ^ p) * (K_target / ((1 + Cb) ^ p)) :=
            mul_le_mul_of_nonneg_left h1 hpos1.le
        _ = K_target := mul_div_cancel₀ _ hpos1.ne'
    have hKbnd_le1 : K_bnd ≤ 1 := hKbnd_le_Kt.trans (min_le_left _ _)
    -- Note ∑ r, (dZ r + dz r)^p ≤ ∑ r, ((1 + Cb) * dz r)^p = (1 + Cb)^p * ∑ r, (dz r)^p < K_bnd!
    let μ : Fin (m + 1) → ℝ := fun r => dZ r + dz r
    have hμ_sum : ∑ r : Fin (m + 1), (μ r) ^ p ≤ K_bnd := by
      calc ∑ r : Fin (m + 1), (dZ r + dz r) ^ p
          ≤ ∑ r : Fin (m + 1), ((1 + Cb) * dz r) ^ p := by
            refine Finset.sum_le_sum fun r _ => ?_
            refine Real.rpow_le_rpow (add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)) ?_ (by linarith)
            linarith [hdZ_le r]
        _ = ((1 + Cb) ^ p) * ∑ r : Fin (m + 1), (dz r) ^ p := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ =>
              Real.mul_rpow (by linarith) (locDist_nonneg _ _ _ _)
        _ ≤ K_bnd := mul_le_mul_of_nonneg_left hSm_lt.le (Real.rpow_nonneg (by linarith) p)
    -- Bound for ONE choice W ∈ {Z, z} of boundary increments and any ac ∈ Pairs:
    have hsingle_pair : ∀ (W : Geometric n p T) (hW_fin : variationEDist W.val 0 ≠ ⊤)
        (hW_μ : ∀ r : Fin (m + 1), locDist (gridTime T m r.val) (gridTime T m (r.val + 1)) W.val 0 ≤ μ r)
        (ac : ℕ × ℕ) (hac : ac ∈ Pairs),
        let i₁ := ac.1; let i₃ := ac.2; let i₂ := k - i₁ - i₃
        let w₁ := wl.take i₁
        let w₂ := (wl.drop i₁).take i₂
        let w₃ := (wl.drop i₁).drop i₂
        ∑ l ∈ S_cross.attach,
          |incTAlg W.val (I l.1).val.1 (uTime l.1 l.2) w₁ *
            incTAlg z.val (uTime l.1 l.2) (vTime l.1 l.2) w₂ *
            incTAlg W.val (vTime l.1 l.2) (I l.1).val.2 w₃| ^ q ≤
          K_bnd ^ (1 / (⌊p⌋₊ : ℝ)) * (B ^ p) := by
      intro W hW_fin hW_μ ⟨i₁, i₃⟩ hac
      dsimp only
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Pairs] at hac
      have hi_sum : i₁ + (k - i₁ - i₃) + i₃ = k := by omega
      let i₂ := k - i₁ - i₃
      let w₁ := wl.take i₁
      let w₂ := (wl.drop i₁).take i₂
      let w₃ := (wl.drop i₁).drop i₂
      have hw1_len : w₁.length = i₁ := by simp [w₁, hwl]; omega
      have hw2_len : w₂.length = i₂ := by simp [w₂, hwl, i₂]
      have hw3_len : w₃.length = i₃ := by simp [w₃, hwl, i₂]; omega
      let θ₁ : ℝ := (i₁ : ℝ) / (k : ℝ)
      let θ₂ : ℝ := (i₂ : ℝ) / (k : ℝ)
      let θ₃ : ℝ := (i₃ : ℝ) / (k : ℝ)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by dsimp [k]; positivity
      have hθ₁ : 0 ≤ θ₁ := div_nonneg (Nat.cast_nonneg _) hk_pos.le
      have hθ₂ : 0 ≤ θ₂ := div_nonneg (Nat.cast_nonneg _) hk_pos.le
      have hθ₃ : 0 ≤ θ₃ := div_nonneg (Nat.cast_nonneg _) hk_pos.le
      have hθ_sum : θ₁ + θ₂ + θ₃ = 1 := by
        dsimp [θ₁, θ₂, θ₃]
        rw [← add_div, ← add_div, div_eq_one_iff_eq hk_pos.ne']
        exact_mod_cast hi_sum
      -- Define U₁, U₂, U₃ on {l // l ∈ S_cross}:
      let U₁ : {l // l ∈ S_cross} → ℝ := fun l =>
        if i₁ = 0 then 0 else |incTAlg W.val (I l.1).val.1 (uTime l.1 l.2) w₁| ^ (p / (i₁ : ℝ))
      let U₂ : {l // l ∈ S_cross} → ℝ := fun l =>
        if i₂ = 0 then 0 else |incTAlg z.val (uTime l.1 l.2) (vTime l.1 l.2) w₂| ^ (p / (i₂ : ℝ))
      let U₃ : {l // l ∈ S_cross} → ℝ := fun l =>
        if i₃ = 0 then 0 else |incTAlg W.val (vTime l.1 l.2) (I l.1).val.2 w₃| ^ (p / (i₃ : ℝ))
      let K₁ : ℝ := if i₁ = 0 then 1 else K_bnd
      let K₂ : ℝ := if i₂ = 0 then 1 else B ^ p
      let K₃ : ℝ := if i₃ = 0 then 1 else K_bnd
      have hterm_eq : ∀ l : {l // l ∈ S_cross},
          |incTAlg W.val (I l.1).val.1 (uTime l.1 l.2) w₁ *
            incTAlg z.val (uTime l.1 l.2) (vTime l.1 l.2) w₂ *
            incTAlg W.val (vTime l.1 l.2) (I l.1).val.2 w₃| ^ q =
          (U₁ l) ^ θ₁ * (U₂ l) ^ θ₂ * (U₃ l) ^ θ₃ := by
        intro l
        rw [abs_mul, abs_mul, Real.mul_rpow (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _),
          Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
        congr 1; congr 1
        · by_cases h1 : i₁ = 0
          · have hnil : w₁ = [] := List.eq_nil_of_length_eq_zero (hw1_len.trans h1)
            subst h1; simp [U₁, θ₁, hnil, incTAlg_nil]
          · have hi1_pos : (0 : ℝ) < (i₁ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h1)
            simp only [U₁, if_neg h1, ← Real.rpow_mul (abs_nonneg _)]
            congr 1; dsimp [θ₁, q, exponent, k]; push_cast; field_simp
        · by_cases h2 : i₂ = 0
          · have hnil : w₂ = [] := List.eq_nil_of_length_eq_zero (hw2_len.trans h2)
            simp [U₂, θ₂, h2, hnil, incTAlg_nil]
          · have hi2_pos : (0 : ℝ) < (i₂ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h2)
            simp only [U₂, if_neg h2, ← Real.rpow_mul (abs_nonneg _)]
            congr 1; dsimp [θ₂, q, exponent, k]; push_cast; field_simp
        · by_cases h3 : i₃ = 0
          · have hnil : w₃ = [] := List.eq_nil_of_length_eq_zero (hw3_len.trans h3)
            subst h3; simp [U₃, θ₃, hnil, incTAlg_nil]
          · have hi3_pos : (0 : ℝ) < (i₃ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h3)
            simp only [U₃, if_neg h3, ← Real.rpow_mul (abs_nonneg _)]
            congr 1; dsimp [θ₃, q, exponent, k]; push_cast; field_simp
      refine (le_of_eq (Finset.sum_congr rfl fun l _ => hterm_eq l)).trans ?_
      -- Check ∑ U₁ ≤ K₁ (by injective map into Fin (m + 1) on non-degenerate left tails!)
      have hSU₁ : ∑ l ∈ S_cross.attach, U₁ l ≤ K₁ := by
        by_cases h1 : i₁ = 0
        · simp [U₁, K₁, h1]
        · simp only [U₁, K₁, if_neg h1]
          have hi1_1 : 1 ≤ i₁ := Nat.one_le_iff_ne_zero.mpr h1
          have hi1_pos_r : (0 : ℝ) < (i₁ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h1)
          -- Filter to active left tails (I l.1).val.1 < uTime l.1 l.2
          let S₁ := S_cross.attach.filter (fun l => (I l.1).val.1 < uTime l.1 l.2)
          have hfilter1 : ∑ l ∈ S_cross.attach, |incTAlg W.val (I l.1).val.1 (uTime l.1 l.2) w₁| ^ (p / (i₁ : ℝ)) =
              ∑ l ∈ S₁, |incTAlg W.val (I l.1).val.1 (uTime l.1 l.2) w₁| ^ (p / (i₁ : ℝ)) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hnot => ?_
            have hge : uTime l.1 l.2 ≤ (I l.1).val.1 := not_lt.mp (by simpa [S₁] using hnot)
            have heq_t : (I l.1).val.1 = uTime l.1 l.2 := le_antisymm (huv_bounds l.1 l.2).1 hge
            have hwn : w₁ ≠ [] := by intro h; rw [h] at hw1_len; simp at hw1_len; omega
            rw [heq_t, incTAlg_self, tOne, if_neg hwn, abs_zero,
              Real.zero_rpow (div_pos (by linarith) hi1_pos_r).ne']
          rw [hfilter1]
          -- Map l ∈ S₁ to cL l : Fin (m + 1) := ⟨(uIdx l.1 l.2).val - 1, ...⟩
          let cL : ∀ l ∈ S₁, Fin (m + 1) := fun l hl =>
            have hlt := (Finset.mem_filter.mp hl).2
            have hpos := (hleft_cell l.1 l.2 hlt).1
            ⟨(uIdx l.1 l.2).val - 1, by have := (uIdx l.1 l.2).isLt; omega⟩
          have hcL_inj : ∀ a (ha : a ∈ S₁) b (hb : b ∈ S₁), cL a ha = cL b hb → a = b := by
            intro a ha b hb heq
            have ha_lt := (Finset.mem_filter.mp ha).2
            have hb_lt := (Finset.mem_filter.mp hb).2
            have ha_c := hleft_cell a.1 a.2 ha_lt
            have hb_c := hleft_cell b.1 b.2 hb_lt
            rcases lt_trichotomy a.1 b.1 with hlt | heq_v | hgt
            · have hord_ab := hI_ord a.1 b.1 hlt
              have hu_le_b : uTime a.1 a.2 ≤ (I a.1).val.2 :=
                (huv_bounds a.1 a.2).2.1.trans (huv_bounds a.1 a.2).2.2
              have heq_idx : (uIdx a.1 a.2).val - 1 = (uIdx b.1 b.2).val - 1 := congr_arg Fin.val heq
              have hu_eq : uTime a.1 a.2 = uTime b.1 b.2 := by
                rw [ha_c.2.2, hb_c.2.2, heq_idx]
              have hbad : uTime b.1 b.2 ≤ (I b.1).val.1 := by linarith
              linarith
            · exact Subtype.ext heq_v
            · have hord_ba := hI_ord b.1 a.1 hgt
              have hu_le_b : uTime b.1 b.2 ≤ (I b.1).val.2 :=
                (huv_bounds b.1 b.2).2.1.trans (huv_bounds b.1 b.2).2.2
              have heq_idx : (uIdx a.1 a.2).val - 1 = (uIdx b.1 b.2).val - 1 := congr_arg Fin.val heq
              have hu_eq : uTime a.1 a.2 = uTime b.1 b.2 := by
                rw [ha_c.2.2, hb_c.2.2, heq_idx]
              linarith
          have hterm1 : ∀ l (hl : l ∈ S₁),
              |incTAlg W.val (I l.1).val.1 (uTime l.1 l.2) w₁| ^ (p / (i₁ : ℝ)) ≤ (μ (cL l hl)) ^ p := by
            intro l hl
            have hlt := (Finset.mem_filter.mp hl).2
            have hc := hleft_cell l.1 l.2 hlt
            let r := cL l hl
            have hr_lo : gridTime T m r.val ≤ (I l.1).val.1 := hc.2.1.le
            have hr_hi : uTime l.1 l.2 ≤ gridTime T m (r.val + 1) := le_of_eq hc.2.2
            have hseg_r := (cellSeg hT m r).property
            have hsub := incTAlg_sub_le_locDist hp hW_fin h00 hseg_r.1 hr_lo hlt.le hr_hi hseg_r.2.2
              w₁ (by rw [hw1_len]; exact hi1_1) (by rw [hw1_len]; omega)
            have hwn : w₁ ≠ [] := by intro h; rw [h] at hw1_len; simp at hw1_len; omega
            have h0 : incTAlg (0 : Increments n p T) (I l.1).val.1 (uTime l.1 l.2) w₁ = 0 := by
              simp only [incTAlg, dif_neg hwn]; split_ifs <;> rfl
            rw [h0, sub_zero, hw1_len] at hsub
            calc |incTAlg W.val (I l.1).val.1 (uTime l.1 l.2) w₁| ^ (p / (i₁ : ℝ))
                ≤ ((μ r) ^ i₁) ^ (p / (i₁ : ℝ)) :=
                  Real.rpow_le_rpow (abs_nonneg _)
                    (hsub.trans (pow_le_pow_left₀ (locDist_nonneg _ _ _ _) (hW_μ r) i₁)) (by positivity)
              _ = (μ r) ^ p := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)),
                    mul_div_cancel₀ _ hi1_pos_r.ne']
          calc ∑ l ∈ S₁, |incTAlg W.val (I l.1).val.1 (uTime l.1 l.2) w₁| ^ (p / (i₁ : ℝ))
              = ∑ l ∈ S₁.attach, |incTAlg W.val (I l.1.1).val.1 (uTime l.1.1 l.1.2) w₁| ^ (p / (i₁ : ℝ)) :=
                (Finset.sum_attach S₁ _).symm
            _ ≤ ∑ l ∈ S₁.attach, (μ (cL l.1 l.2)) ^ p :=
                Finset.sum_le_sum fun l _ => hterm1 l.1 l.2
            _ ≤ ∑ r : Fin (m + 1), (μ r) ^ p := by
                let g1 : {l // l ∈ S₁} → Fin (m + 1) := fun l => cL l.1 l.2
                have hg1_inj : Set.InjOn g1 (S₁.attach : Set {l // l ∈ S₁}) := by
                  intro x _ y _ heq
                  exact Subtype.ext (hcL_inj x.1 x.2 y.1 y.2 heq)
                exact (le_of_eq (Finset.sum_image (f := fun r => (μ r) ^ p) hg1_inj).symm).trans
                  (Finset.sum_le_univ_sum_of_nonneg fun r =>
                    Real.rpow_nonneg (add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)) p)
            _ ≤ K_bnd := hμ_sum
      -- Check ∑ U₂ ≤ K₂ (pairwise disjoint middle grid segments!)
      have hSU₂ : ∑ l ∈ S_cross.attach, U₂ l ≤ K₂ := by
        by_cases h2 : i₂ = 0
        · simp [U₂, K₂, h2]
        · simp only [U₂, K₂, if_neg h2]
          have hi2_1 : 1 ≤ i₂ := Nat.one_le_iff_ne_zero.mpr h2
          have hi2_pos_r : (0 : ℝ) < (i₂ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h2)
          have hi2_lt : i₂ - 1 < ⌊p⌋₊ := by omega
          let j₂ : Fin ⌊p⌋₊ := ⟨i₂ - 1, hi2_lt⟩
          have hw2_eq : w₂.length = j₂.val + 1 := by dsimp [j₂]; omega
          let f₂ : Fin (j₂.val + 1) → Fin n := listToFin w₂ hw2_eq
          let S₂ := S_cross.attach.filter (fun l => uTime l.1 l.2 < vTime l.1 l.2)
          have hfilter2 : ∑ l ∈ S_cross.attach, |incTAlg z.val (uTime l.1 l.2) (vTime l.1 l.2) w₂| ^ (p / (i₂ : ℝ)) =
              ∑ l ∈ S₂, |incTAlg z.val (uTime l.1 l.2) (vTime l.1 l.2) w₂| ^ (p / (i₂ : ℝ)) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hnot => ?_
            have hge : vTime l.1 l.2 ≤ uTime l.1 l.2 := not_lt.mp (by simpa [S₂] using hnot)
            have heq_t : uTime l.1 l.2 = vTime l.1 l.2 := le_antisymm (huv_bounds l.1 l.2).2.1 hge
            have hwn : w₂ ≠ [] := by intro h; rw [h] at hw2_len; simp at hw2_len; omega
            rw [heq_t, incTAlg_self, tOne, if_neg hwn, abs_zero,
              Real.zero_rpow (div_pos (by linarith) hi2_pos_r).ne']
          rw [hfilter2]
          -- Order S₂ by LinearOrder on {l // l ∈ S_cross} (induced from Fin L)!
          let e₂ := S₂.orderEmbOfFin rfl
          let midSeg : Fin S₂.card → Segment T := fun s =>
            let l := e₂ s
            have hlt : uTime l.1 l.2 < vTime l.1 l.2 := (Finset.mem_filter.mp (S₂.orderEmbOfFin_mem rfl s)).2
            have hb := huv_bounds l.1 l.2
            ⟨(uTime l.1 l.2, vTime l.1 l.2), ⟨(I l.1).property.1.trans hb.1, hlt, hb.2.2.trans (I l.1).property.2.2⟩⟩
          have hmid_ord : ∀ s₁ s₂ : Fin S₂.card, s₁ < s₂ → (midSeg s₁).val.2 ≤ (midSeg s₂).val.1 := by
            intro s₁ s₂ hlt
            have hl_lt : (e₂ s₁).1 < (e₂ s₂).1 := e₂.strictMono hlt
            exact ((huv_bounds (e₂ s₁).1 (e₂ s₁).2).2.2).trans
              ((hI_ord (e₂ s₁).1 (e₂ s₂).1 hl_lt).trans (huv_bounds (e₂ s₂).1 (e₂ s₂).2).1)
          let midTest : TestOn n p T 0 T :=
            ⟨⟨j₂, f₂, S₂.card, ⟨midSeg, hmid_ord⟩⟩, fun s => ⟨(midSeg s).property.1, (midSeg s).property.2.2⟩⟩
          have htest_bd := sum_le_locDist_rpow hp hz0 h00 0 T midTest
          simp only [Pi.zero_apply, sub_zero] at htest_bd
          have hsum_eq : ∑ l ∈ S₂, |incTAlg z.val (uTime l.1 l.2) (vTime l.1 l.2) w₂| ^ (p / (i₂ : ℝ)) =
              ∑ s : Fin S₂.card, |z.val j₂ f₂ (midSeg s)| ^ exponent j₂ := by
            rw [← Finset.sum_coe_sort S₂]
            refine Fintype.sum_equiv (S₂.orderIsoOfFin rfl).symm.toEquiv _ _ fun x => ?_
            let s : Fin S₂.card := (S₂.orderIsoOfFin rfl).symm x
            have hs_eq : e₂ s = x.1 := congr_arg Subtype.val ((S₂.orderIsoOfFin rfl).apply_symm_apply x)
            have hof := incTAlg_ofFn z.val j₂ f₂ (midSeg s)
            have hfn_eq : List.ofFn f₂ = w₂ := ofFn_listToFin w₂ hw2_eq
            have hexp_eq : exponent j₂ = p / (i₂ : ℝ) := by
              unfold exponent; congr 1
              have : j₂.val + 1 = i₂ := by dsimp [j₂]; omega
              exact_mod_cast this
            rw [hfn_eq] at hof
            have hmid_val : (midSeg s).val = (uTime x.1.1 x.1.2, vTime x.1.1 x.1.2) := by
              dsimp [midSeg]; rw [hs_eq]
            change |incTAlg z.val (uTime x.1.1 x.1.2) (vTime x.1.1 x.1.2) w₂| ^ (p / (i₂ : ℝ)) =
              |z.val j₂ f₂ (midSeg s)| ^ exponent j₂
            rw [← hof, hexp_eq, hmid_val]
          rw [hsum_eq]
          exact htest_bd.trans (Real.rpow_le_rpow (locDist_nonneg _ _ _ _) hz_B (by linarith))
      -- Check ∑ U₃ ≤ K₃ (by injective map into Fin (m + 1) on non-degenerate right tails!)
      have hSU₃ : ∑ l ∈ S_cross.attach, U₃ l ≤ K₃ := by
        by_cases h3 : i₃ = 0
        · simp [U₃, K₃, h3]
        · simp only [U₃, K₃, if_neg h3]
          have hi3_1 : 1 ≤ i₃ := Nat.one_le_iff_ne_zero.mpr h3
          have hi3_pos_r : (0 : ℝ) < (i₃ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h3)
          let S₃ := S_cross.attach.filter (fun l => vTime l.1 l.2 < (I l.1).val.2)
          have hfilter3 : ∑ l ∈ S_cross.attach, |incTAlg W.val (vTime l.1 l.2) (I l.1).val.2 w₃| ^ (p / (i₃ : ℝ)) =
              ∑ l ∈ S₃, |incTAlg W.val (vTime l.1 l.2) (I l.1).val.2 w₃| ^ (p / (i₃ : ℝ)) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hnot => ?_
            have hle : (I l.1).val.2 ≤ vTime l.1 l.2 := not_lt.mp (by simpa [S₃] using hnot)
            have heq_t : vTime l.1 l.2 = (I l.1).val.2 := le_antisymm (huv_bounds l.1 l.2).2.2 hle
            have hwn : w₃ ≠ [] := by intro h; rw [h] at hw3_len; simp at hw3_len; omega
            rw [heq_t, incTAlg_self, tOne, if_neg hwn, abs_zero,
              Real.zero_rpow (div_pos (by linarith) hi3_pos_r).ne']
          rw [hfilter3]
          let cR : ∀ l ∈ S₃, Fin (m + 1) := fun l hl =>
            have hlt := (Finset.mem_filter.mp hl).2
            ⟨(vIdx l.1 l.2).val, (hright_cell l.1 l.2 hlt).1⟩
          have hcR_inj : ∀ a (ha : a ∈ S₃) b (hb : b ∈ S₃), cR a ha = cR b hb → a = b := by
            intro a ha b hb heq
            have ha_lt := (Finset.mem_filter.mp ha).2
            have hb_lt := (Finset.mem_filter.mp hb).2
            have heq_idx : (vIdx a.1 a.2).val = (vIdx b.1 b.2).val := by
              simpa only [cR] using congr_arg (@Fin.val (m + 1)) heq
            have hv_eq : vTime a.1 a.2 = vTime b.1 b.2 := by dsimp [vTime]; rw [heq_idx]
            rcases lt_trichotomy a.1 b.1 with hlt | heq_v | hgt
            · have hord_ab := hI_ord a.1 b.1 hlt
              have ha_le_v : (I b.1).val.1 ≤ vTime b.1 b.2 :=
                (huv_bounds b.1 b.2).1.trans (huv_bounds b.1 b.2).2.1
              linarith
            · exact Subtype.ext heq_v
            · have hord_ba := hI_ord b.1 a.1 hgt
              have hb_le_v : (I a.1).val.1 ≤ vTime a.1 a.2 :=
                (huv_bounds a.1 a.2).1.trans (huv_bounds a.1 a.2).2.1
              linarith
          have hterm3 : ∀ l (hl : l ∈ S₃),
              |incTAlg W.val (vTime l.1 l.2) (I l.1).val.2 w₃| ^ (p / (i₃ : ℝ)) ≤ (μ (cR l hl)) ^ p := by
            intro l hl
            have hlt := (Finset.mem_filter.mp hl).2
            have hc := hright_cell l.1 l.2 hlt
            let r := cR l hl
            have hr_lo : gridTime T m r.val ≤ vTime l.1 l.2 := le_rfl
            have hr_hi : (I l.1).val.2 ≤ gridTime T m (r.val + 1) := hc.2.le
            have hseg_r := (cellSeg hT m r).property
            have hsub := incTAlg_sub_le_locDist hp hW_fin h00 hseg_r.1 hr_lo hlt.le hr_hi hseg_r.2.2
              w₃ (by rw [hw3_len]; exact hi3_1) (by rw [hw3_len]; omega)
            have hwn : w₃ ≠ [] := by intro h; rw [h] at hw3_len; simp at hw3_len; omega
            have h0 : incTAlg (0 : Increments n p T) (vTime l.1 l.2) (I l.1).val.2 w₃ = 0 := by
              simp only [incTAlg, dif_neg hwn]; split_ifs <;> rfl
            rw [h0, sub_zero, hw3_len] at hsub
            calc |incTAlg W.val (vTime l.1 l.2) (I l.1).val.2 w₃| ^ (p / (i₃ : ℝ))
                ≤ ((μ r) ^ i₃) ^ (p / (i₃ : ℝ)) :=
                  Real.rpow_le_rpow (abs_nonneg _)
                    (hsub.trans (pow_le_pow_left₀ (locDist_nonneg _ _ _ _) (hW_μ r) i₃)) (by positivity)
              _ = (μ r) ^ p := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)),
                    mul_div_cancel₀ _ hi3_pos_r.ne']
          calc ∑ l ∈ S₃, |incTAlg W.val (vTime l.1 l.2) (I l.1).val.2 w₃| ^ (p / (i₃ : ℝ))
              = ∑ l ∈ S₃.attach, |incTAlg W.val (vTime l.1.1 l.1.2) (I l.1.1).val.2 w₃| ^ (p / (i₃ : ℝ)) :=
                (Finset.sum_attach S₃ _).symm
            _ ≤ ∑ l ∈ S₃.attach, (μ (cR l.1 l.2)) ^ p :=
                Finset.sum_le_sum fun l _ => hterm3 l.1 l.2
            _ ≤ ∑ r : Fin (m + 1), (μ r) ^ p := by
                let g3 : {l // l ∈ S₃} → Fin (m + 1) := fun l => cR l.1 l.2
                have hg3_inj : Set.InjOn g3 (S₃.attach : Set {l // l ∈ S₃}) := by
                  intro x _ y _ heq
                  exact Subtype.ext (hcR_inj x.1 x.2 y.1 y.2 heq)
                exact (le_of_eq (Finset.sum_image (f := fun r => (μ r) ^ p) hg3_inj).symm).trans
                  (Finset.sum_le_univ_sum_of_nonneg fun r =>
                    Real.rpow_nonneg (add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)) p)
            _ ≤ K_bnd := hμ_sum
      -- Apply holder3_finset!
      have hK1_pos : 0 < K₁ := by dsimp [K₁]; split_ifs <;> positivity
      have hK2_pos : 0 < K₂ := by dsimp [K₂]; split_ifs <;> positivity
      have hK3_pos : 0 < K₃ := by dsimp [K₃]; split_ifs <;> positivity
      have hU1_nn : ∀ l ∈ S_cross.attach, 0 ≤ U₁ l := fun l _ => by
        dsimp [U₁]
        split_ifs
        · exact le_rfl
        · exact Real.rpow_nonneg (abs_nonneg _) _
      have hU2_nn : ∀ l ∈ S_cross.attach, 0 ≤ U₂ l := fun l _ => by
        dsimp [U₂]
        split_ifs
        · exact le_rfl
        · exact Real.rpow_nonneg (abs_nonneg _) _
      have hU3_nn : ∀ l ∈ S_cross.attach, 0 ≤ U₃ l := fun l _ => by
        dsimp [U₃]
        split_ifs
        · exact le_rfl
        · exact Real.rpow_nonneg (abs_nonneg _) _
      refine (holder3_finset S_cross.attach U₁ U₂ U₃ hθ₁ hθ₂ hθ₃ hθ_sum
        hK1_pos hK2_pos hK3_pos hU1_nn hU2_nn hU3_nn hSU₁ hSU₂ hSU₃).trans ?_
      -- Bound K₁^θ₁ * K₂^θ₂ * K₃^θ₃ ≤ K_bnd^(1/N) * B^p!
      have hK2_le : K₂ ^ θ₂ ≤ B ^ p := by
        have hBp1 : 1 ≤ B ^ p :=
          Real.one_le_rpow (by dsimp [B]; have := dist_nonneg (x := x) (y := Z0); linarith) (by linarith)
        dsimp [K₂]
        split_ifs with h2
        · rw [Real.one_rpow]; exact hBp1
        · have hθ2_le1 : θ₂ ≤ 1 := by linarith
          calc (B ^ p) ^ θ₂ ≤ (B ^ p) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hBp1 hθ2_le1
            _ = B ^ p := Real.rpow_one _
      have hK13_eq : K₁ ^ θ₁ * K₃ ^ θ₃ = K_bnd ^ (θ₁ + θ₃) := by
        dsimp [K₁, K₃]
        by_cases h1 : i₁ = 0 <;> by_cases h3 : i₃ = 0
        · exfalso; rcases hac.2.2 with h | h <;> omega
        · simp [θ₁, h1, h3]
        · simp [θ₃, h1, h3]
        · simp only [if_neg h1, if_neg h3, Real.rpow_add hKbnd_pos]
      have hθ13_ge : 1 / (⌊p⌋₊ : ℝ) ≤ θ₁ + θ₃ := by
        have h13 : (1 : ℝ) ≤ (i₁ : ℝ) + (i₃ : ℝ) := by
          have : 1 ≤ i₁ + i₃ := by rcases hac.2.2 with h | h <;> omega
          exact_mod_cast this
        have hkN : (k : ℝ) ≤ (⌊p⌋₊ : ℝ) := by exact_mod_cast hk_le_N
        calc 1 / (⌊p⌋₊ : ℝ) ≤ 1 / (k : ℝ) := one_div_le_one_div_of_le hk_pos hkN
          _ ≤ ((i₁ : ℝ) + (i₃ : ℝ)) / (k : ℝ) := div_le_div_of_nonneg_right h13 hk_pos.le
          _ = θ₁ + θ₃ := by dsimp [θ₁, θ₃]; ring
      have hK13_le : K₁ ^ θ₁ * K₃ ^ θ₃ ≤ K_bnd ^ (1 / (⌊p⌋₊ : ℝ)) := by
        rw [hK13_eq]
        exact Real.rpow_le_rpow_of_exponent_ge hKbnd_pos hKbnd_le1 hθ13_ge
      calc K₁ ^ θ₁ * K₂ ^ θ₂ * K₃ ^ θ₃
          = (K₁ ^ θ₁ * K₃ ^ θ₃) * K₂ ^ θ₂ := by ring
        _ ≤ K_bnd ^ (1 / (⌊p⌋₊ : ℝ)) * (B ^ p) :=
            mul_le_mul hK13_le hK2_le (Real.rpow_nonneg hK2_pos.le _) (Real.rpow_nonneg hKbnd_pos.le _)
    -- Combine Z and z terms across all ac ∈ Pairs and all l ∈ S_cross.attach!
    calc ∑ l ∈ S_cross.attach, f_diff l.1
        ≤ ∑ l ∈ S_cross.attach,
            (M_pairs ^ p) *
              ∑ ac ∈ Pairs,
                |incTAlg Z.val (I l.1).val.1 (uTime l.1 l.2) (wl.take ac.1) *
                  incTAlg z.val (uTime l.1 l.2) (vTime l.1 l.2) ((wl.drop ac.1).take (k - ac.1 - ac.2)) *
                  incTAlg Z.val (vTime l.1 l.2) (I l.1).val.2 ((wl.drop ac.1).drop (k - ac.1 - ac.2)) -
                 incTAlg z.val (I l.1).val.1 (uTime l.1 l.2) (wl.take ac.1) *
                  incTAlg z.val (uTime l.1 l.2) (vTime l.1 l.2) ((wl.drop ac.1).take (k - ac.1 - ac.2)) *
                  incTAlg z.val (vTime l.1 l.2) (I l.1).val.2 ((wl.drop ac.1).drop (k - ac.1 - ac.2))| ^ q := by
          refine Finset.sum_le_sum fun l _ => ?_
          dsimp [f_diff]
          rw [hchen3_diff l.1 l.2]
          exact (abs_sum_rpow_le Pairs _ hq_pos).trans
            (mul_le_mul_of_nonneg_right hMp_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))
      _ = (M_pairs ^ p) * ∑ ac ∈ Pairs, ∑ l ∈ S_cross.attach,
            |incTAlg Z.val (I l.1).val.1 (uTime l.1 l.2) (wl.take ac.1) *
              incTAlg z.val (uTime l.1 l.2) (vTime l.1 l.2) ((wl.drop ac.1).take (k - ac.1 - ac.2)) *
              incTAlg Z.val (vTime l.1 l.2) (I l.1).val.2 ((wl.drop ac.1).drop (k - ac.1 - ac.2)) -
             incTAlg z.val (I l.1).val.1 (uTime l.1 l.2) (wl.take ac.1) *
              incTAlg z.val (uTime l.1 l.2) (vTime l.1 l.2) ((wl.drop ac.1).take (k - ac.1 - ac.2)) *
              incTAlg z.val (vTime l.1 l.2) (I l.1).val.2 ((wl.drop ac.1).drop (k - ac.1 - ac.2))| ^ q := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (M_pairs ^ p) * ∑ ac ∈ Pairs,
            (2 : ℝ) ^ p * (2 * (K_bnd ^ (1 / (⌊p⌋₊ : ℝ)) * (B ^ p))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine Finset.sum_le_sum fun ac hac => ?_
          calc ∑ l ∈ S_cross.attach, _
              ≤ ∑ l ∈ S_cross.attach, (2 : ℝ) ^ p *
                  (|incTAlg Z.val (I l.1).val.1 (uTime l.1 l.2) (wl.take ac.1) *
                      incTAlg z.val (uTime l.1 l.2) (vTime l.1 l.2) ((wl.drop ac.1).take (k - ac.1 - ac.2)) *
                      incTAlg Z.val (vTime l.1 l.2) (I l.1).val.2 ((wl.drop ac.1).drop (k - ac.1 - ac.2))| ^ q +
                   |incTAlg z.val (I l.1).val.1 (uTime l.1 l.2) (wl.take ac.1) *
                      incTAlg z.val (uTime l.1 l.2) (vTime l.1 l.2) ((wl.drop ac.1).take (k - ac.1 - ac.2)) *
                      incTAlg z.val (vTime l.1 l.2) (I l.1).val.2 ((wl.drop ac.1).drop (k - ac.1 - ac.2))| ^ q) := by
                refine Finset.sum_le_sum fun l _ => ?_
                have hsub_add : ∀ u v : ℝ, |u - v| ^ q = |u + (-v)| ^ q := fun u v => by ring_nf
                rw [hsub_add]
                refine (abs_add_rpow_le _ _ hq_pos).trans ?_
                rw [abs_neg]
                exact mul_le_mul_of_nonneg_right h2q_le_2p
                  (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
            _ = (2 : ℝ) ^ p *
                  ((∑ l ∈ S_cross.attach, |incTAlg Z.val (I l.1).val.1 (uTime l.1 l.2) (wl.take ac.1) *
                      incTAlg z.val (uTime l.1 l.2) (vTime l.1 l.2) ((wl.drop ac.1).take (k - ac.1 - ac.2)) *
                      incTAlg Z.val (vTime l.1 l.2) (I l.1).val.2 ((wl.drop ac.1).drop (k - ac.1 - ac.2))| ^ q) +
                   (∑ l ∈ S_cross.attach, |incTAlg z.val (I l.1).val.1 (uTime l.1 l.2) (wl.take ac.1) *
                      incTAlg z.val (uTime l.1 l.2) (vTime l.1 l.2) ((wl.drop ac.1).take (k - ac.1 - ac.2)) *
                      incTAlg z.val (vTime l.1 l.2) (I l.1).val.2 ((wl.drop ac.1).drop (k - ac.1 - ac.2))| ^ q)) := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib]
            _ ≤ (2 : ℝ) ^ p * (2 * (K_bnd ^ (1 / (⌊p⌋₊ : ℝ)) * (B ^ p))) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                have h1 := hsingle_pair Z hZ0_fin (fun r => le_add_of_nonneg_right (locDist_nonneg _ _ _ _)) ac hac
                have h2 := hsingle_pair z hz0 (fun r => le_add_of_nonneg_left (locDist_nonneg _ _ _ _)) ac hac
                linarith
      _ ≤ C_cross * K_bnd ^ (1 / (⌊p⌋₊ : ℝ)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          have h2_le_2p : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
            calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
              _ ≤ (2 : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp
          have hMp_mul : (M_pairs ^ p) * (Pairs.card : ℝ) ≤ M_pairs ^ (p + 1) := by
            rw [Real.rpow_add hMp_pos, Real.rpow_one]
            exact mul_le_mul_of_nonneg_left hPairs_card (by positivity)
          have h1 : (M_pairs ^ p) * ((Pairs.card : ℝ) * ((2 : ℝ) ^ p * (2 * (K_bnd ^ (1 / (⌊p⌋₊ : ℝ)) * (B ^ p))))) =
              ((M_pairs ^ p) * (Pairs.card : ℝ)) * ((2 : ℝ) ^ p * 2 * (B ^ p) * K_bnd ^ (1 / (⌊p⌋₊ : ℝ))) := by ring
          rw [h1]
          have h2 : (2 : ℝ) ^ p * 2 * (B ^ p) * K_bnd ^ (1 / (⌊p⌋₊ : ℝ)) ≤
              (2 : ℝ) ^ p * (2 : ℝ) ^ p * (B ^ p) * K_bnd ^ (1 / (⌊p⌋₊ : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h2_le_2p (Real.rpow_nonneg zero_le_two p))
                hBp_pos.le)
              (Real.rpow_nonneg hKbnd_pos.le _)
          calc ((M_pairs ^ p) * (Pairs.card : ℝ)) * ((2 : ℝ) ^ p * 2 * (B ^ p) * K_bnd ^ (1 / (⌊p⌋₊ : ℝ)))
              ≤ (M_pairs ^ (p + 1)) * ((2 : ℝ) ^ p * (2 : ℝ) ^ p * (B ^ p) * K_bnd ^ (1 / (⌊p⌋₊ : ℝ))) :=
                mul_le_mul hMp_mul h2 (by positivity) (by positivity)
            _ = C_cross * K_bnd ^ (1 / (⌊p⌋₊ : ℝ)) := by dsimp [C_cross]; ring
      _ ≤ target_p / 2 := by
          have hK_pow : K_bnd ^ (1 / (⌊p⌋₊ : ℝ)) ≤ target_p / (4 * C_cross) := by
            calc K_bnd ^ (1 / (⌊p⌋₊ : ℝ))
                ≤ ((target_p / (4 * C_cross)) ^ (⌊p⌋₊ : ℝ)) ^ (1 / (⌊p⌋₊ : ℝ)) :=
                  Real.rpow_le_rpow hKbnd_pos.le (hKbnd_le_Kt.trans (min_le_right _ _)) (by positivity)
              _ = target_p / (4 * C_cross) := by
                  rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hNpos.ne', Real.rpow_one]
          calc C_cross * K_bnd ^ (1 / (⌊p⌋₊ : ℝ))
              ≤ C_cross * (target_p / (4 * C_cross)) := mul_le_mul_of_nonneg_left hK_pow hCc_pos.le
            _ = target_p / 4 := mul_div_cancel_factor C_cross target_p 4 hCc_pos.ne'
            _ ≤ target_p / 2 := by linarith
  calc ∑ l : Fin L, f_diff l
      = ∑ l ∈ S_intra, f_diff l + ∑ l ∈ S_cross, f_diff l := hsplit_L
    _ ≤ target_p / 2 + target_p / 2 := add_le_add hintra_le hcross_le
    _ = (ε / 2) ^ p := by dsimp [target_p]; ring

end SampledConstruction
end
end AnalyticCore


namespace TorunczykCriteria
open Set Filter Function Metric Topology
open scoped Classical
noncomputable section

section Defs
variable {X : Type} [MetricSpace X]

def sampled (read : ℕ → X → ℕ → ℝ) (draw : ℕ → (ℕ → ℝ) → X) : Prop :=
  (∀ n, Continuous (read n)) ∧ (∀ n, Continuous (draw n)) ∧
    ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
      ∀ n ≥ N, ∀ z, dist z x < δ → dist (draw n (read n z)) x < ε

def splicing (s : X → X → ℝ → X) : Prop :=
  Continuous (fun z : X × X × ℝ => s z.1 z.2.1 z.2.2) ∧
  (∀ x y t, t ≤ 0 → s x y t = x) ∧ (∀ x y t, 1 ≤ t → s x y t = y) ∧
  ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ u v, dist u x < δ → dist v x < δ → ∀ t, dist (s u v t) x < ε

def pulses (put : ℕ → X → ℝ → X) (level : ℕ → X → ℝ) : Prop :=
  (∀ m, Continuous (fun z : X × ℝ => put m z.1 z.2)) ∧
  (∀ m x r, 0 < r → r ≤ 1 →
    level m (put m x r) = 0 ∧
    (∀ k > m, 0 < level k (put m x r)) ∧
    (dist (put m x r) x ≤ 1 → r ≤ level (m+1) (put m x r))) ∧
  ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ m ≥ N, ∀ y, dist y x < δ →
      level m y < ε ∧
      ∀ r : ℝ, 0 < r → r ≤ 1 → dist (put m y r) y ≤ r/4 + ε

def absoluteRetract (X : Type) [MetricSpace X] : Prop :=
  ∀ (Y : Type) [MetricSpace Y] (e : X → Y), IsClosedEmbedding e →
    ∃ r : Y → X, Continuous r ∧ LeftInverse r e

def discreteApprox (X : Type) [MetricSpace X] : Prop :=
  ∀ (K : ℕ → Type) [∀ n, TopologicalSpace (K n)] [∀ n, CompactSpace (K n)]
    (f : ∀ n, K n → X), (∀ n, Continuous (f n)) →
    ∀ ε : X → ℝ, Continuous ε → (∀ x, 0 < ε x) →
      ∃ g : ∀ n, K n → X, (∀ n, Continuous (g n)) ∧
        (∀ n z, dist (g n z) (f n z) < ε (f n z)) ∧
        ∀ x : X, ∃ δ : ℝ, 0 < δ ∧ ∀ i j, ∀ u : K i, ∀ v : K j,
          dist (g i u) x < δ → dist (g j v) x < δ → i = j

end Defs

section

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

def graphDist (e : X → Y) (F : ℕ → Y → X) (n : ℕ) (y : Y) : ℝ :=
  infDist (y, F n y, F (n+1) y)
    (range fun x => (e x, F n (e x), F (n+1) (e x)))

def gauge (e : X → Y) (F : ℕ → Y → X) : ℕ → Y → ℝ
  | 0, y => graphDist e F 0 y
  | n+1, y => 2 * gauge e F n y + ((n:ℝ)+2) * graphDist e F (n+1) y

variable {e : X → Y} {F : ℕ → Y → X}

lemma continuousGraph (hF : ∀ n, Continuous (F n)) (n : ℕ) :
    Continuous (graphDist e F n) :=
  (continuous_infDist_pt _).comp (continuous_id.prodMk ((hF n).prodMk (hF (n+1))))

lemma continuousGauge (hF : ∀ n, Continuous (F n)) (n : ℕ) :
    Continuous (gauge e F n) := by
  induction n with
  | zero => exact continuousGraph hF 0
  | succ n ih =>
    simp only [gauge]
    exact (continuous_const.mul ih).add (continuous_const.mul (continuousGraph hF _))

lemma gaugeOn (e : X → Y) (F : ℕ → Y → X) (n : ℕ) (x : X) : gauge e F n (e x) = 0 := by
  have hh : ∀ m, graphDist e F m (e x) = 0 := fun m =>
    infDist_zero_of_mem (mem_range_self x)
  induction n with
  | zero => exact hh 0
  | succ n ih => simp [gauge, ih, hh]

lemma gaugeNonneg (e : X → Y) (F : ℕ → Y → X) (n : ℕ) (y : Y) : 0 ≤ gauge e F n y := by
  have h : ∀ m, 0 ≤ graphDist e F m y := fun _ => infDist_nonneg
  induction n with
  | zero => exact h 0
  | succ n ih =>
    rw [gauge]
    exact add_nonneg (by positivity) (mul_nonneg (by positivity) (h _))

lemma gaugeLower (e : X → Y) (F : ℕ → Y → X) (n : ℕ) (y : Y) :
    ((n:ℝ)+1) * graphDist e F n y ≤ gauge e F n y := by
  cases n with
  | zero => simp [gauge]
  | succ n =>
    rw [gauge]
    push_cast
    rw [show (n:ℝ) + 1 + 1 = n + 2 by ring]
    exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (gaugeNonneg _ _ _ _))

lemma gaugeDouble (e : X → Y) (F : ℕ → Y → X) (n : ℕ) (y : Y) :
    2 * gauge e F n y ≤ gauge e F (n+1) y := by
  rw [gauge]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (show 0 ≤ graphDist e F (n+1) y from
    infDist_nonneg))

end



section

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]
variable [Nonempty X] {e : X → Y} {F : ℕ → Y → X}

lemma largeGauge (he : IsClosedEmbedding e) {y : Y} (hy : y ∉ range e) (F : ℕ → Y → X) :
    ∃ n, 2 < gauge e F n y := by
  have hpos := (he.isClosed_range.notMem_iff_infDist_pos (range_nonempty e)).mp hy
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / infDist y (range e))
  have hg : infDist y (range e) ≤ graphDist e F n y := by
    apply (le_infDist (range_nonempty _)).mpr
    rintro _ ⟨x, rfl⟩
    rw [Prod.dist_eq]
    exact (infDist_le_dist_of_mem (mem_range_self x)).trans (le_max_left _ _)
  refine ⟨n, lt_of_lt_of_le ?_ (gaugeLower _ _ _ _)⟩
  have hl : 2 < ((n:ℝ)+1) * infDist y (range e) := by
    exact (div_lt_iff₀ hpos).mp (hn.trans (by linarith))
  exact hl.trans_le (mul_le_mul_of_nonneg_left hg (by positivity))

lemma nearGraph {y : Y} {n : ℕ} (h : gauge e F n y < 2) {r : ℝ} (hr : 0 < r)
    (hn : 2 / r < (n:ℝ)) :
    ∃ z, dist y (e z) < r ∧ dist (F n y) (F n (e z)) < r ∧
      dist (F (n+1) y) (F (n+1) (e z)) < r := by
  have hu : graphDist e F n y < r := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (n:ℝ) + 1 by positivity)
    exact ((gaugeLower _ _ _ _).trans_lt h).trans
      ((div_lt_iff₀ hr).mp (hn.trans (by linarith)))
  unfold graphDist at hu
  obtain ⟨_, ⟨z, rfl⟩, hdist⟩ := (infDist_lt_iff (range_nonempty _)).mp hu
  simp only [Prod.dist_eq, max_lt_iff] at hdist
  exact ⟨z,hdist⟩

lemma crossing {a : ℕ → ℝ} {N : ℕ} (hN : a N < 2) (hu : ∃ k, N ≤ k ∧ 2 ≤ a k) :
    ∃ m ≥ N, a m < 2 ∧ 2 ≤ a (m+1) := by
  let k := Nat.find hu
  have hk : N ≤ k ∧ 2 ≤ a k := Nat.find_spec hu
  have hn : N < k := lt_of_le_of_ne hk.1 (fun hh => (not_le_of_gt hN) (hh.symm ▸ hk.2))
  refine ⟨k-1, by omega, ?_, by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]; exact hk.2⟩
  by_contra! hle
  exact Nat.find_min hu (by change k-1 < k; omega) ⟨by omega, hle⟩

end



section

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

def patch (e : X → Y) (F : ℕ → Y → X) (s : X → X → ℝ → X) : ℕ → Y → X
  | 0, y => F 0 y
  | n+1, y => s (patch e F s n y) (F (n+1) y) (2 - gauge e F n y)

variable {e : X → Y} {F : ℕ → Y → X} {s : X → X → ℝ → X}

lemma patchContinuous (hs : splicing s) (hF : ∀ n, Continuous (F n)) (n : ℕ) :
    Continuous (patch e F s n) := by
  induction n with
  | zero => exact hF 0
  | succ n ih =>
    exact hs.1.comp (ih.prodMk ((hF _).prodMk (continuous_const.sub (continuousGauge hF n))))

lemma patchActive (hs : splicing s) {y : Y} {n : ℕ} (ha : gauge e F n y < 2) :
    patch e F s n y = F n y := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [patch]
    apply hs.2.2.1
    linarith [gaugeDouble e F n y]

lemma gaugeMono (e : X → Y) (F : ℕ → Y → X) (y : Y) :
    Monotone (fun n => gauge e F n y) := by
  apply monotone_nat_of_le_succ
  intro n
  exact (show gauge e F n y ≤ 2 * gauge e F n y by
    linarith [gaugeNonneg e F n y]).trans (gaugeDouble _ _ _ _)

lemma patchStable (hs : splicing s) {y : Y} {n : ℕ} (ha : 2 ≤ gauge e F n y)
    {k : ℕ} (hk : n ≤ k) : patch e F s k y = patch e F s n y := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hh : 2 ≤ gauge e F k y := ha.trans (gaugeMono e F y hk)
    rw [patch, hs.2.1 _ _ _ (by linarith), ih]

lemma stitch [Nonempty X] (he : IsClosedEmbedding e) (F : ℕ → Y → X)
    (hs : splicing s) :
    ∃ r : Y → X, LeftInverse r e ∧
      ∀ y n, 2 ≤ gauge e F n y → r y = patch e F s n y := by
  have h : ∀ y, ∃ x, (∀ z, e z = y → x = z) ∧
      (∀ n, 2 ≤ gauge e F n y → x = patch e F s n y) := by
    intro y
    by_cases hy : y ∈ range e
    · obtain ⟨z, rfl⟩ := hy
      refine ⟨z, fun t ht => he.injective ht.symm, fun n hn => ?_⟩
      rw [gaugeOn] at hn
      norm_num at hn
    · obtain ⟨m, hm⟩ := largeGauge he hy F
      refine ⟨patch e F s m y, fun z hz => (hy ⟨z,hz⟩).elim, fun n hn => ?_⟩
      rcases le_total m n with hh|hh
      · exact (patchStable hs hm.le hh).symm
      · exact patchStable hs hn hh
  choose r hr using h
  exact ⟨r, fun x => (hr (e x)).1 x rfl, fun y => (hr y).2⟩

end



section

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]
variable {e : X → Y} {F : ℕ → Y → X} {s : X → X → ℝ → X}
    {r : Y → X}

lemma inverseRadius (he : IsClosedEmbedding e) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ b > 0, ∀ z, dist (e z) (e x) < b → dist z x < ε := by
  have h : ∀ᶠ z in 𝓝 x, dist z x < ε := ball_mem_nhds x hε
  rw [he.isInducing.nhds_eq_comap x, eventually_comap, Metric.eventually_nhds_iff] at h
  obtain ⟨b, hb, hu⟩ := h
  exact ⟨b,hb,fun z hz => hu hz z rfl⟩

lemma patchNear [Nonempty X] (he : IsClosedEmbedding e) (hF : ∀ n, Continuous (F n))
    (hs : splicing s) (hir : LeftInverse r e)
    (hr : ∀ y n, 2 ≤ gauge e F n y → r y = patch e F s n y)
    (x : X) (hconv : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
      ∀ n ≥ N, ∀ z, dist z x < δ → dist (F n (e z)) x < ε) :
    ContinuousAt r (e x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  rw [hir x]
  obtain ⟨a, ha, hmix⟩ := hs.2.2.2 x ε hε
  obtain ⟨δ, hδ, k, hk⟩ := hconv (a/2) (half_pos ha)
  obtain ⟨b, hb, hb'⟩ := inverseRadius he x (lt_min hδ hε)
  let t := min (a/2) (b/2)
  have ht : 0 < t := lt_min (half_pos ha) (half_pos hb)
  obtain ⟨j, hj⟩ := exists_nat_gt (2/t)
  let N := max k j
  have hg : ∀ᶠ y in 𝓝 (e x), gauge e F N y < 2 :=
    (isOpen_lt (continuousGauge hF N) continuous_const).mem_nhds
      (show gauge e F N (e x) < 2 by simp [gaugeOn])
  have hy : ∀ᶠ y in 𝓝 (e x), dist y (e x) < b/2 := ball_mem_nhds _ (half_pos hb)
  filter_upwards [hg,hy] with y hgy hdy
  by_cases hey : y ∈ range e
  · obtain ⟨z, rfl⟩ := hey
    rw [hir z]
    exact lt_of_lt_of_le (hb' z (by linarith)) (min_le_right _ _)
  obtain ⟨p, hp⟩ := largeGauge he hey F
  have hcross : ∃ n, N ≤ n ∧ 2 ≤ gauge e F n y :=
    ⟨max N p, le_max_left _ _, hp.le.trans (gaugeMono e F y (le_max_right _ _))⟩
  obtain ⟨m, hm, hlow, hhigh⟩ := crossing (a := fun i => gauge e F i y) hgy hcross
  have hjm : j ≤ m := (le_max_right k j).trans hm
  have hkm : k ≤ m := (le_max_left k j).trans hm
  obtain ⟨z, hz, h₁, h₂⟩ := nearGraph hlow ht (hj.trans_le (by exact_mod_cast hjm))
  have hzx : dist z x < δ := by
    have hz' := hz.trans_le (min_le_right _ _)
    apply lt_of_lt_of_le (hb' z ?_) (min_le_left _ _)
    exact lt_of_le_of_lt (dist_triangle_left _ _ y) (by linarith)
  rw [hr y (m+1) hhigh, patch, patchActive hs hlow]
  apply hmix
  · exact (dist_triangle _ (F m (e z)) _).trans_lt (by
      linarith [h₁.trans_le (min_le_left _ _), hk m hkm z hzx])
  · exact (dist_triangle _ (F (m+1) (e z)) _).trans_lt (by
      linarith [h₂.trans_le (min_le_left _ _), hk (m+1) (by omega) z hzx])

end



section

variable {X : Type} [MetricSpace X] [Nonempty X]

lemma retractOfSampling {read : ℕ → X → ℕ → ℝ} {draw : ℕ → (ℕ → ℝ) → X}
    {s : X → X → ℝ → X} (h : sampled read draw) (hs : splicing s) :
    absoluteRetract X := by
  intro Y _ e he
  have ext : ∀ n : ℕ, ∃ g : C(Y, ℕ → ℝ), ∀ x, g (e x) = read n x := by
    intro n
    obtain ⟨g,hg⟩ := ContinuousMap.exists_extension' he
      (⟨read n, h.1 n⟩ : C(X, ℕ → ℝ))
    exact ⟨g, fun x => congrFun hg x⟩
  choose g hg using ext
  let F := fun (n : ℕ) (y : Y) => draw n (g n y)
  have hF : ∀ n, Continuous (F n) := fun n => (h.2.1 n).comp (g n).continuous
  obtain ⟨r, hir, hr⟩ := stitch he F hs
  refine ⟨r, continuous_iff_continuousAt.mpr ?_, hir⟩
  intro y
  by_cases hy : y ∈ range e
  · obtain ⟨x,rfl⟩ := hy
    apply patchNear he hF hs hir hr
    simpa only [F, hg] using h.2.2 x
  obtain ⟨n, hn⟩ := largeGauge he hy F
  apply (patchContinuous (e := e) hs hF n).continuousAt.congr
  have hu : ∀ᶠ z in 𝓝 y, 2 < gauge e F n z :=
    (isOpen_lt continuous_const (continuousGauge hF n)).mem_nhds hn
  filter_upwards [hu] with z hz
  exact (hr z n hz.le).symm

end



section

variable {X : Type} [MetricSpace X]

lemma positiveControl {ε : X → ℝ} (he : Continuous ε) (hp : ∀ x, 0 < ε x) :
    ∃ r : X → ℝ, Continuous r ∧ (∀ x, 0 < r x) ∧ (∀ x, r x ≤ 1) ∧
      (∀ x, r x ≤ ε x) ∧ ∀ x y, r x ≤ r y + dist x y := by
  let S := {p : X × ℝ | p.2 = ε p.1}
  have hS : IsClosed S := isClosed_eq continuous_snd (he.comp continuous_fst)
  have hin : ∀ x, (x, ε x) ∈ S := fun _ => rfl
  let r := fun x => min 1 (infDist (x,(0:ℝ)) S)
  have hc : Continuous r :=
    continuous_const.min ((continuous_infDist_pt S).comp (continuous_id.prodMk continuous_const))
  refine ⟨r,hc,?_,fun _ => min_le_left _ _,?_,?_⟩
  · intro x
    apply lt_min (by norm_num)
    apply (hS.notMem_iff_infDist_pos ⟨_,hin x⟩).mp
    exact fun hh => (hp x).ne hh
  · intro x
    refine (min_le_right _ _).trans ((infDist_le_dist_of_mem (hin x)).trans ?_)
    simpa only [Prod.dist_eq, dist_self, Real.dist_eq, zero_sub, abs_neg,
      abs_of_pos (hp x), max_eq_right (hp x).le] using le_refl (ε x)
  intro x y
  have hh : infDist (x,(0:ℝ)) S ≤ infDist (y,0) S + dist x y := by
    simpa [Prod.dist_eq] using
      (infDist_le_infDist_add_dist (s := S) (x := (x, (0:ℝ))) (y := (y,0)))
  dsimp [r]
  rcases le_total 1 (infDist (y,(0:ℝ)) S) with ht|ht
  · rw [min_eq_left ht]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right dist_nonneg)
  · rw [min_eq_right ht]
    exact (min_le_right _ _).trans hh

end



section

variable {X : Type} [MetricSpace X] {put : ℕ → X → ℝ → X} {level : ℕ → X → ℝ}
  {r : X → ℝ}

lemma compactSmall (h : pulses put level) (hc : Continuous r) (hp : ∀ x, 0 < r x)
    (hb : ∀ x, r x ≤ 1) {S : Set X} (hS : IsCompact S) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ x ∈ S, dist (put m x (r x)) x < r x / 2 := by
  apply hS.induction_on (p := fun T =>
    ∃ N : ℕ, ∀ m ≥ N, ∀ x ∈ T, dist (put m x (r x)) x < r x / 2)
  · exact ⟨0,fun _ _ _ hx => (notMem_empty _ hx).elim⟩
  · intro s t hst ht
    obtain ⟨N,hN⟩ := ht
    exact ⟨N,fun m hm x hx => hN m hm x (hst hx)⟩
  · rintro s t ⟨N,hN⟩ ⟨M,hM⟩
    refine ⟨max N M,fun m hm z hz => ?_⟩
    exact hz.elim (hN m ((le_max_left _ _).trans hm) z)
      (hM m ((le_max_right _ _).trans hm) z)
  intro x _
  obtain ⟨d,hd,N,hN⟩ := h.2.2 x (r x/8) (by linarith [hp x])
  let V := ball x d ∩ {y | r x / 2 < r y}
  have hv : V ∈ 𝓝[S] x := mem_nhdsWithin_of_mem_nhds
    (inter_mem (ball_mem_nhds _ hd) ((isOpen_lt continuous_const hc).mem_nhds
    (show r x / 2 < r x from half_lt_self (hp x))))
  refine ⟨V,hv,N,fun m hm y hy => ?_⟩
  have hxy : r x / 2 < r y := hy.2
  exact ((hN m hm y hy.1).2 (r y) (hp y) (hb y)).trans_lt (by linarith)

lemma differentPulses (h : pulses put level) (hp : ∀ x, 0 < r x) (hb : ∀ x, r x ≤ 1)
    {m n : ℕ} (x y : X) (heq : put m x (r x) = put n y (r y)) : m = n := by
  have hx := h.2.1 m x _ (hp x) (hb x)
  have hy := h.2.1 n y _ (hp y) (hb y)
  rcases lt_trichotomy m n with hlt|he|hgt
  · have hpos := hx.2.1 n hlt
    rw [heq, hy.1] at hpos
    exact (lt_irrefl _ hpos).elim
  · exact he
  · have hpos := hy.2.1 m hgt
    rw [← heq, hx.1] at hpos
    exact (lt_irrefl _ hpos).elim

end



section

variable {X : Type} [MetricSpace X] {put : ℕ → X → ℝ → X} {level : ℕ → X → ℝ}
  {r : X → ℝ}

lemma pulseEscape (h : pulses put level) (hp : ∀ x, 0 < r x) (hb : ∀ x, r x ≤ 1)
    (hlip : ∀ x y, r x ≤ r y + dist x y) (x : X) :
    ∃ b > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ y, dist (put m y (r y)) y < r y / 2 →
      b ≤ dist (put m y (r y)) x := by
  obtain ⟨d,hd,N,hN⟩ := h.2.2 x (r x/4) (by linarith [hp x])
  refine ⟨min d (r x/4),lt_min hd (by linarith [hp x]),N,?_⟩
  intro m hm y hclose
  by_contra! hnear
  let z := put m y (r y)
  have hzx : dist z x < d := hnear.trans_le (min_le_left _ _)
  have hzx' : dist z x < r x/4 := hnear.trans_le (min_le_right _ _)
  have hpeak : r y ≤ level (m+1) z := (h.2.1 m y _ (hp y) (hb y)).2.2 (by linarith [hb y])
  have hlow := (hN (m+1) (by omega) z hzx).1
  have hy : dist z y < r y / 2 := hclose
  linarith [hlip x y, dist_triangle_left x y z, hp x]

lemma discreteImages {K : ℕ → Type} [∀ n, TopologicalSpace (K n)]
    [∀ n, CompactSpace (K n)] (g : ∀ n, K n → X) (hg : ∀ n, Continuous (g n))
    (hd : ∀ i j, ∀ u : K i, ∀ v : K j, g i u = g j v → i = j)
    (ht : ∀ x, ∃ b > 0, ∃ N : ℕ, ∀ i ≥ N, ∀ u : K i, b ≤ dist (g i u) x) :
    ∀ x : X, ∃ δ : ℝ, 0 < δ ∧ ∀ i j, ∀ u : K i, ∀ v : K j,
      dist (g i u) x < δ → dist (g j v) x < δ → i = j := by
  intro x
  obtain ⟨b,hb,N,hN⟩ := ht x
  have hfin : ∀ᶠ y in 𝓝 x, ∀ i ∈ Finset.range N, y ∈ range (g i) → x ∈ range (g i) := by
    rw [Finset.eventually_all]
    intro i _
    by_cases hx : x ∈ range (g i)
    · exact Eventually.of_forall fun _ _ => hx
    have hy : ∀ᶠ y in 𝓝 x, y ∉ range (g i) :=
      (isCompact_range (hg i)).isClosed.isOpen_compl.mem_nhds hx
    exact hy.mono (fun _ hy hh => (hy hh).elim)
  obtain ⟨a,ha,hu⟩ := Metric.eventually_nhds_iff.mp hfin
  have hhit : ∀ i, ∀ u : K i, dist (g i u) x < min b a → x ∈ range (g i) := by
    intro i u hi
    have hil : i < N := lt_of_not_ge fun hge =>
      (not_lt_of_ge (hN i hge u)) (hi.trans_le (min_le_left _ _))
    exact hu (hi.trans_le (min_le_right _ _)) i (Finset.mem_range.mpr hil) (mem_range_self _)
  refine ⟨min b a,lt_min hb ha,fun i j u v hi hj => ?_⟩
  obtain ⟨u',hu'⟩ := hhit i u hi
  obtain ⟨v',hv'⟩ := hhit j v hj
  exact hd i j u' v' (hu'.trans hv'.symm)

end



section

variable {X : Type} [MetricSpace X] {put : ℕ → X → ℝ → X} {level : ℕ → X → ℝ}
  {r : X → ℝ}

lemma approximateByPulses (h : pulses put level) : discreteApprox X := by
  intro K _ _ f hf ε he hε
  obtain ⟨r,hc,hp,hb,hr,hlip⟩ := positiveControl he hε
  choose N hN using fun i => compactSmall h hc hp hb (isCompact_range (hf i))
  let m := fun i => Nat.pair (N i) i
  let g := fun i (u : K i) => put (m i) (f i u) (r (f i u))
  have hg : ∀ i, Continuous (g i) := fun i =>
    (h.1 (m i)).comp ((hf i).prodMk (hc.comp (hf i)))
  have hsmall : ∀ i, ∀ u : K i, dist (g i u) (f i u) < r (f i u) / 2 :=
    fun i u => hN i (m i) (Nat.left_le_pair _ _) _ (mem_range_self u)
  refine ⟨g, hg, fun i u =>
    ((hsmall i u).trans (half_lt_self (hp _))).trans_le (hr _), ?_⟩
  apply discreteImages g hg
  · intro i j u v hij
    have hsame : m i = m j := differentPulses h hp hb (f i u) (f j v) hij
    exact (Nat.pair_eq_pair.mp hsame).2
  intro x
  obtain ⟨b,hb',M,hM⟩ := pulseEscape h hp hb hlip x
  exact ⟨b,hb',M,fun i hi u => hM (m i) (hi.trans (Nat.right_le_pair _ _)) _ (hsmall i u)⟩

end

end
end TorunczykCriteria


noncomputable section
section FinalSolution
open OMA.S_mo_337031_c2
open OMA.P_mo_337031_c2
open AnalyticCore

private structure GeomCarrier (n : ℕ) (p T : ℝ) : Type where
  raw : Geometric n p T

private def geomCarrierEquiv (n : ℕ) (p T : ℝ) : Geometric n p T ≃ GeomCarrier n p T where
  toFun := GeomCarrier.mk
  invFun := GeomCarrier.raw
  left_inv _ := rfl
  right_inv x := by cases x; rfl

private def geomCarrierMetric (n : ℕ) (p T : ℝ) (hp : 1 ≤ p) (hT : 0 < T) :
    MetricSpace (GeomCarrier n p T) :=
  MetricSpace.induced GeomCarrier.raw (fun x y h => by cases x; cases y; cases h; rfl)
    (geometricMetric n p T hp hT)

theorem OMA.solution : OMA.R_mo_337031_c2_R1.H1 := by
  intro n p T hn hp2 hT
  have hp : 1 ≤ p := by linarith
  let m0 : MetricSpace (Geometric n p T) := geometricMetric n p T hp hT
  let t0 : TopologicalSpace (Geometric n p T) := m0.toUniformSpace.toTopologicalSpace
  let mX : MetricSpace (GeomCarrier n p T) := geomCarrierMetric n p T hp hT
  let tX : TopologicalSpace (GeomCarrier n p T) := mX.toUniformSpace.toTopologicalSpace
  letI : MetricSpace (GeomCarrier n p T) := mX
  have hiso_raw : @Isometry (GeomCarrier n p T) (Geometric n p T)
      mX.toPseudoMetricSpace.toPseudoEMetricSpace m0.toPseudoMetricSpace.toPseudoEMetricSpace
      GeomCarrier.raw := fun _ _ => rfl
  have hiso_mk : @Isometry (Geometric n p T) (GeomCarrier n p T)
      m0.toPseudoMetricSpace.toPseudoEMetricSpace mX.toPseudoMetricSpace.toPseudoEMetricSpace
      GeomCarrier.mk := fun _ _ => rfl
  have hto_cont : @Continuous (Geometric n p T) (GeomCarrier n p T) t0 tX GeomCarrier.mk :=
    @Isometry.continuous _ _ m0.toPseudoMetricSpace.toPseudoEMetricSpace
      mX.toPseudoMetricSpace.toPseudoEMetricSpace _ hiso_mk
  have hraw_cont : @Continuous (GeomCarrier n p T) (Geometric n p T) tX t0 GeomCarrier.raw :=
    @Isometry.continuous _ _ mX.toPseudoMetricSpace.toPseudoEMetricSpace
      m0.toPseudoMetricSpace.toPseudoEMetricSpace _ hiso_raw
  let isoEquiv : @IsometryEquiv (Geometric n p T) (GeomCarrier n p T)
      m0.toPseudoMetricSpace.toPseudoEMetricSpace mX.toPseudoMetricSpace.toPseudoEMetricSpace :=
    { toEquiv := geomCarrierEquiv n p T
      isometry_toFun := hiso_mk }
  let homeo_t0 : @Homeomorph (Geometric n p T) (GeomCarrier n p T) t0 tX :=
    { toEquiv := geomCarrierEquiv n p T
      continuous_toFun := hto_cont
      continuous_invFun := hraw_cont }
  have htop0 : t0 = variationTopology n p T := geometricMetric_top_eq hp hT
  let homeo_var : @Homeomorph (Geometric n p T) (GeomCarrier n p T)
      (variationTopology n p T) tX := by
    rw [← htop0]
    exact homeo_t0
  have hne : Nonempty (GeomCarrier n p T) := ⟨⟨zeroGeometric n p T hp⟩⟩
  have hcomp : CompleteSpace (GeomCarrier n p T) :=
    (@IsometryEquiv.completeSpace_iff (Geometric n p T) (GeomCarrier n p T)
      m0.toPseudoMetricSpace.toPseudoEMetricSpace mX.toPseudoMetricSpace.toPseudoEMetricSpace
      isoEquiv).mp (geometricComplete n p T hp)
  have hsc : SecondCountableTopology (GeomCarrier n p T) := by
    have hsc0 : @SecondCountableTopology (Geometric n p T) t0 := by
      rw [htop0]
      exact geometric_secondCountable n p T hp hT
    exact @Homeomorph.secondCountableTopology (GeomCarrier n p T) (Geometric n p T)
      tX t0 hsc0 homeo_t0.symm
  obtain ⟨read0, draw0, hread0, hdraw0, hconv0⟩ :=
    geometric_sampled_exists (n := n) (p := p) (T := T) hp2 hT
  let readX : ℕ → GeomCarrier n p T → ℕ → ℝ := fun k x => read0 k x.raw
  let drawX : ℕ → (ℕ → ℝ) → GeomCarrier n p T := fun k seq => ⟨draw0 k seq⟩
  have hsampled : TorunczykCriteria.sampled readX drawX := by
    refine ⟨fun k => cont_comp_explicit tX t0 inferInstance (hread0 k) hraw_cont,
      fun k => cont_comp_explicit inferInstance t0 tX hto_cont (hdraw0 k), ?_⟩
    intro x ε hε
    obtain ⟨δ, hδ, N, hN⟩ := hconv0 x.raw ε hε
    exact ⟨δ, hδ, N, fun k hk z hzx => hN k hk z.raw hzx⟩
  let spliceX : GeomCarrier n p T → GeomCarrier n p T → ℝ → GeomCarrier n p T :=
    fun x y t => ⟨geomSplice hp2 hT x.raw y.raw t⟩
  have hs0 := geometric_splicing_props (n := n) (p := p) (T := T) hp2 hT
  have hsplicing : TorunczykCriteria.splicing spliceX := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hprod1 := cont_prodMap_explicit tX t0 inferInstance inferInstance
        hraw_cont (@continuous_id ℝ inferInstance)
      have hprod2 := cont_prodMap_explicit tX t0
        (@instTopologicalSpaceProd _ _ tX inferInstance)
        (@instTopologicalSpaceProd _ _ t0 inferInstance)
        hraw_cont hprod1
      exact cont_comp_explicit
        (@instTopologicalSpaceProd _ _ tX (@instTopologicalSpaceProd _ _ tX inferInstance))
        t0 tX hto_cont
        (cont_comp_explicit
          (@instTopologicalSpaceProd _ _ tX (@instTopologicalSpaceProd _ _ tX inferInstance))
          (@instTopologicalSpaceProd _ _ t0 (@instTopologicalSpaceProd _ _ t0 inferInstance))
          t0 hs0.1 hprod2)
    · intro x y t ht; cases x; exact congr_arg GeomCarrier.mk (hs0.2.1 _ y.raw t ht)
    · intro x y t ht; cases y; exact congr_arg GeomCarrier.mk (hs0.2.2.1 x.raw _ t ht)
    · intro x ε hε
      obtain ⟨δ, hδ, h⟩ := hs0.2.2.2 x.raw ε hε
      exact ⟨δ, hδ, fun u v hu hv t => h u.raw v.raw hu hv t⟩
  obtain ⟨put0, level0, hput_c0, hput_m0, hput_s0⟩ :=
    geometric_pulses_exists (n := n) (p := p) (T := T) hn hp2 hT
  let putX : ℕ → GeomCarrier n p T → ℝ → GeomCarrier n p T := fun k x r => ⟨put0 k x.raw r⟩
  let levelX : ℕ → GeomCarrier n p T → ℝ := fun k x => level0 k x.raw
  have hpulses : TorunczykCriteria.pulses putX levelX := by
    refine ⟨fun k => ?_, fun k x r hr0 hr1 => hput_m0 k x.raw r hr0 hr1, fun x ε hε => ?_⟩
    · have hprod := cont_prodMap_explicit tX t0 inferInstance inferInstance
        hraw_cont (@continuous_id ℝ inferInstance)
      exact cont_comp_explicit
        (@instTopologicalSpaceProd _ _ tX inferInstance) t0 tX hto_cont
        (cont_comp_explicit
          (@instTopologicalSpaceProd _ _ tX inferInstance)
          (@instTopologicalSpaceProd _ _ t0 inferInstance)
          t0 (hput_c0 k) hprod)
    · obtain ⟨δ, hδ, N, hN⟩ := hput_s0 x.raw ε hε
      exact ⟨δ, hδ, N, fun k hk y hyx => hN k hk y.raw hyx⟩
  haveI : CompleteSpace (GeomCarrier n p T) := hcomp
  haveI : SecondCountableTopology (GeomCarrier n p T) := hsc
  haveI : Nonempty (GeomCarrier n p T) := hne
  refine ⟨GeomCarrier n p T, mX, ⟨homeo_var⟩, hne, hcomp, hsc,
    TorunczykCriteria.retractOfSampling hsampled hsplicing,
    TorunczykCriteria.approximateByPulses hpulses⟩

end FinalSolution
end
