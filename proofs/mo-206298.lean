import OMAStatements.S_mo_206298

/-!
# Stage AB: `PiecewiseC1` calculus, `60°`-`120°` rhombus (Part 2), and Hilbert space projections
-/

namespace OMA.P_mo_206298

open MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace
open OMA.S_mo_206298

/-! ### Section 1: `PiecewiseC1` calculus and calibration -/

/-- Straight line segment from `p` to `q` inside a convex set `Ω`. -/
noncomputable def lineSegment {Ω : Set ℂ} (hΩ : Convex ℝ Ω) {p q : ℂ}
    (hp : p ∈ Ω) (hq : q ∈ Ω) : PiecewiseC1 Ω where
  toFun t := (1 - t) • p + t • q
  mapsTo t ht := by
    have h0 : 0 ≤ t := ht.1
    have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hsum : (1 - t) + t = 1 := sub_add_cancel 1 t
    exact hΩ hp hq h1 h0 hsum
  continuousOn := by
    fun_prop
  nSeg := 1
  nSeg_pos := Nat.one_pos
  nodes := ![0, 1]
  nodes_zero := rfl
  nodes_last := rfl
  nodes_strictMono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  segDeriv _ _ := q - p
  hasDerivWithin i t _ := by
    have h : HasDerivAt (fun s : ℝ => (1 - s) • p + s • q) (q - p) t := by
      have h1 : HasDerivAt (fun s : ℝ => (1 - s) • p) ((-1 : ℝ) • p) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const p
      have h2 : HasDerivAt (fun s : ℝ => s • q) ((1 : ℝ) • q) t := by
        simpa using (hasDerivAt_id t).smul_const q
      have hsum : ((-1 : ℝ) • p) + ((1 : ℝ) • q) = q - p := by
        rw [neg_smul, one_smul, one_smul]; abel
      rw [← hsum]
      exact h1.add h2
    exact h.hasDerivWithinAt
  derivContinuous _ := continuousOn_const

lemma curveLength_lineSegment {Ω : Set ℂ} (hΩ : Convex ℝ Ω) {p q : ℂ}
    (hp : p ∈ Ω) (hq : q ∈ Ω) (ρ : ℂ → ENNReal) :
    curveLength ρ (lineSegment hΩ hp hq) =
      ∫⁻ t in Set.Ioo (0 : ℝ) 1, ρ ((1 - t) • p + t • q) * ENNReal.ofReal ‖q - p‖ := by
  unfold curveLength lineSegment
  simp

/-- Telescoping sum over `Fin n`. -/
lemma fin_sum_sub {G : Type*} [AddCommGroup G] :
    ∀ (n : ℕ) (f : Fin (n + 1) → G),
      ∑ i : Fin n, (f i.succ - f i.castSucc) = f ⟨n, Nat.lt_succ_self n⟩ - f 0
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := fin_sum_sub n (fun j : Fin (n + 1) => f j.castSucc)
    simp only [Fin.succ_castSucc] at ih ⊢
    rw [ih]
    have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := Fin.castSucc_zero
    have h1 : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).castSucc = (Fin.last n).castSucc := rfl
    have h2 : (Fin.last n).succ = (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)) := rfl
    rw [h0, h1, h2]
    abel

/-- Fundamental Theorem of Calculus for `PiecewiseC1` curves. -/
lemma ftc_piecewiseC1 {Ω : Set ℂ} (γ : PiecewiseC1 Ω) :
    γ.toFun 1 - γ.toFun 0 =
      ∑ i : Fin γ.nSeg, ∫ t in γ.nodes i.castSucc..γ.nodes i.succ, γ.segDeriv i t := by
  have hseg : ∀ i : Fin γ.nSeg,
      ∫ t in γ.nodes i.castSucc..γ.nodes i.succ, γ.segDeriv i t =
        γ.toFun (γ.nodes i.succ) - γ.toFun (γ.nodes i.castSucc) := by
    intro i
    have hle : γ.nodes i.castSucc ≤ γ.nodes i.succ :=
      (γ.nodes_strictMono Fin.castSucc_lt_succ).le
    have hsub : Set.Icc (γ.nodes i.castSucc) (γ.nodes i.succ) ⊆ Set.Icc 0 1 := by
      intro t ht
      refine ⟨?_, ?_⟩
      · calc (0 : ℝ) = γ.nodes 0 := γ.nodes_zero.symm
          _ ≤ γ.nodes i.castSucc := γ.nodes_strictMono.monotone (Fin.zero_le _)
          _ ≤ t := ht.1
      · calc t ≤ γ.nodes i.succ := ht.2
          _ ≤ γ.nodes ⟨γ.nSeg, Nat.lt_succ_self _⟩ :=
              γ.nodes_strictMono.monotone (Fin.le_last _)
          _ = 1 := γ.nodes_last
    have hcont_f : ContinuousOn γ.toFun (Set.Icc (γ.nodes i.castSucc) (γ.nodes i.succ)) :=
      γ.continuousOn.mono hsub
    have hderiv : ∀ t ∈ Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ),
        HasDerivAt γ.toFun (γ.segDeriv i t) t := fun t ht =>
      (γ.hasDerivWithin i t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hint : IntervalIntegrable (γ.segDeriv i) volume (γ.nodes i.castSucc) (γ.nodes i.succ) := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
      exact (γ.derivContinuous i).integrableOn_Icc
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcont_f hderiv hint
  simp_rw [hseg]
  rw [fin_sum_sub γ.nSeg (fun j => γ.toFun (γ.nodes j)), γ.nodes_zero, γ.nodes_last]

/-- Inner product calibration: for any unit vector `n`, `⟪γ 1 - γ 0, n⟫ ≤ curveLength 1 γ`. -/
lemma inner_sub_le_curveLength_one {Ω : Set ℂ} (γ : PiecewiseC1 Ω) (n : ℂ) (hn : ‖n‖ ≤ 1) :
    ENNReal.ofReal (inner ℝ (γ.toFun 1 - γ.toFun 0) n) ≤ curveLength (fun _ => 1) γ := by
  have hle_sum : inner ℝ (γ.toFun 1 - γ.toFun 0) n ≤
      ∑ i : Fin γ.nSeg, ∫ t in γ.nodes i.castSucc..γ.nodes i.succ, ‖γ.segDeriv i t‖ := by
    calc inner ℝ (γ.toFun 1 - γ.toFun 0) n
        ≤ ‖γ.toFun 1 - γ.toFun 0‖ * ‖n‖ := real_inner_le_norm _ _
      _ ≤ ‖γ.toFun 1 - γ.toFun 0‖ * 1 := by gcongr
      _ = ‖γ.toFun 1 - γ.toFun 0‖ := mul_one _
      _ = ‖∑ i : Fin γ.nSeg,
            ∫ t in γ.nodes i.castSucc..γ.nodes i.succ, γ.segDeriv i t‖ := by
          rw [ftc_piecewiseC1]
      _ ≤ ∑ i : Fin γ.nSeg,
            ‖∫ t in γ.nodes i.castSucc..γ.nodes i.succ, γ.segDeriv i t‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i : Fin γ.nSeg,
            ∫ t in γ.nodes i.castSucc..γ.nodes i.succ, ‖γ.segDeriv i t‖ := by
          gcongr with i
          have hle : γ.nodes i.castSucc ≤ γ.nodes i.succ :=
            (γ.nodes_strictMono Fin.castSucc_lt_succ).le
          exact intervalIntegral.norm_integral_le_integral_norm hle
  calc ENNReal.ofReal (inner ℝ (γ.toFun 1 - γ.toFun 0) n)
      ≤ ENNReal.ofReal (∑ i : Fin γ.nSeg,
          ∫ t in γ.nodes i.castSucc..γ.nodes i.succ, ‖γ.segDeriv i t‖) :=
        ENNReal.ofReal_le_ofReal hle_sum
    _ = ∑ i : Fin γ.nSeg,
          ENNReal.ofReal (∫ t in γ.nodes i.castSucc..γ.nodes i.succ, ‖γ.segDeriv i t‖) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro i _
        have hle : γ.nodes i.castSucc ≤ γ.nodes i.succ :=
          (γ.nodes_strictMono Fin.castSucc_lt_succ).le
        exact intervalIntegral.integral_nonneg hle (fun _ _ => norm_nonneg _)
    _ = curveLength (fun _ => 1) γ := by
        simp only [curveLength, one_mul]
        congr 1; ext i
        have hle : γ.nodes i.castSucc ≤ γ.nodes i.succ :=
          (γ.nodes_strictMono Fin.castSucc_lt_succ).le
        rw [intervalIntegral.integral_of_le hle]
        have hint : IntegrableOn (fun t => ‖γ.segDeriv i t‖)
            (Set.Ioc (γ.nodes i.castSucc) (γ.nodes i.succ)) volume := by
          have hc : ContinuousOn (fun t => ‖γ.segDeriv i t‖)
              (Set.Icc (γ.nodes i.castSucc) (γ.nodes i.succ)) :=
            (γ.derivContinuous i).norm
          exact (hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
        rw [ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ (fun _ => norm_nonneg _))]
        exact setLIntegral_congr Ioo_ae_eq_Ioc.symm

lemma norm_sub_le_curveLength_one {Ω : Set ℂ} (γ : PiecewiseC1 Ω) :
    ENNReal.ofReal ‖γ.toFun 1 - γ.toFun 0‖ ≤ curveLength (fun _ => 1) γ := by
  by_cases h0 : γ.toFun 1 - γ.toFun 0 = 0
  · simp [h0]
  · have hpos : 0 < ‖γ.toFun 1 - γ.toFun 0‖ := norm_pos_iff.mpr h0
    let n : ℂ := (‖γ.toFun 1 - γ.toFun 0‖⁻¹ : ℝ) • (γ.toFun 1 - γ.toFun 0)
    have hn : ‖n‖ ≤ 1 := by
      simp [n, inv_mul_cancel₀ hpos.ne']
    have hinner : inner ℝ (γ.toFun 1 - γ.toFun 0) n = ‖γ.toFun 1 - γ.toFun 0‖ := by
      simp only [n, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hpos.ne']
    simpa [hinner] using inner_sub_le_curveLength_one γ n hn

/-! ### Section 2: Symmetric case — `60°`-`120°` rhombus -/

lemma rhombus_convex : Convex ℝ rhombus := by
  intro x hx y hy a b ha hb hab
  simp only [rhombus, Set.mem_ofPred_eq] at hx hy ⊢
  have hre : |(a • x + b • y).re| ≤ a * |x.re| + b * |y.re| := by
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    calc |a * x.re + b * y.re| ≤ |a * x.re| + |b * y.re| := abs_add_le _ _
      _ = a * |x.re| + b * |y.re| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have him : |(a • x + b • y).im| ≤ a * |x.im| + b * |y.im| := by
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    calc |a * x.im + b * y.im| ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
      _ = a * |x.im| + b * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  calc |(a • x + b • y).re| / Real.sqrt 3 + |(a • x + b • y).im|
      ≤ (a * |x.re| + b * |y.re|) / Real.sqrt 3 + (a * |x.im| + b * |y.im|) := by gcongr
    _ = a * (|x.re| / Real.sqrt 3 + |x.im|) + b * (|y.re| / Real.sqrt 3 + |y.im|) := by ring
    _ ≤ a * (1 / 2) + b * (1 / 2) := by gcongr
    _ = (a + b) * (1 / 2) := by ring
    _ = 1 / 2 := by rw [hab, one_mul]

lemma rhombus_isClosed : IsClosed rhombus := by
  have hc : Continuous (fun z : ℂ => |z.re| / Real.sqrt 3 + |z.im|) := by fun_prop
  exact isClosed_le hc continuous_const

/-- Calibration lower bound: every H-graph in the `60°`-`120°` rhombus has Euclidean length `≥ √3`. -/
lemma rhombus_hGraphLength_one_ge (Γ : HGraph rhombus rhombusSide) :
    ENNReal.ofReal (Real.sqrt 3) ≤ hGraphLength (fun _ => 1) Γ := by
  let n1 : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩
  let n2 : ℂ := ⟨1 / 2, -(Real.sqrt 3 / 2)⟩
  let n0 : ℂ := 1
  have hn1 : ‖n1‖ ≤ 1 := by
    rw [Complex.norm_def, Real.sqrt_le_one]
    simp [n1, Complex.normSq_apply]
    ring_nf; norm_num
  have hn2 : ‖n2‖ ≤ 1 := by
    rw [Complex.norm_def, Real.sqrt_le_one]
    simp [n2, Complex.normSq_apply]
    ring_nf; norm_num
  have hn0 : ‖n0‖ ≤ 1 := by simp [n0]
  have h1 := inner_sub_le_curveLength_one Γ.e1 n1 hn1
  have h2 := inner_sub_le_curveLength_one Γ.e2 n2 hn2
  have h0 := inner_sub_le_curveLength_one Γ.e0 n0 hn0
  have h3 := inner_sub_le_curveLength_one Γ.e3 n1 hn1
  have h4 := inner_sub_le_curveLength_one Γ.e4 n2 hn2
  have hsum_inner :
      inner ℝ (Γ.e0.toFun 1 - Γ.e0.toFun 0) n0 +
      inner ℝ (Γ.e1.toFun 1 - Γ.e1.toFun 0) n1 +
      inner ℝ (Γ.e2.toFun 1 - Γ.e2.toFun 0) n2 +
      inner ℝ (Γ.e3.toFun 1 - Γ.e3.toFun 0) n1 +
      inner ℝ (Γ.e4.toFun 1 - Γ.e4.toFun 0) n2 = Real.sqrt 3 := by
    rw [Γ.e0_start, Γ.e0_end, Γ.e1_end, Γ.e2_end, Γ.e3_start, Γ.e4_start]
    have hp1 := Γ.e1_start
    have hp2 := Γ.e2_start
    have hp3 := Γ.e3_end
    have hp4 := Γ.e4_end
    simp only [rhombusSide, Set.mem_ofPred_eq] at hp1 hp2 hp3 hp4
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hsne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h_eq1 : (Γ.e1.toFun 0).re * (1 / 2) + (Γ.e1.toFun 0).im * (Real.sqrt 3 / 2) =
        -(Real.sqrt 3 / 4) := by
      have := hp1.2.2.2
      field_simp [hsne] at this ⊢
      nlinarith
    have h_eq2 : (Γ.e2.toFun 0).re * (1 / 2) + (Γ.e2.toFun 0).im * (-(Real.sqrt 3 / 2)) =
        -(Real.sqrt 3 / 4) := by
      have := hp2.2.2.2
      field_simp [hsne] at this ⊢
      nlinarith
    have h_eq3 : (Γ.e3.toFun 1).re * (1 / 2) + (Γ.e3.toFun 1).im * (Real.sqrt 3 / 2) =
        Real.sqrt 3 / 4 := by
      have := hp3.2.2.2
      field_simp [hsne] at this ⊢
      nlinarith
    have h_eq4 : (Γ.e4.toFun 1).re * (1 / 2) + (Γ.e4.toFun 1).im * (-(Real.sqrt 3 / 2)) =
        Real.sqrt 3 / 4 := by
      have := hp4.2.2.2
      field_simp [hsne] at this ⊢
      nlinarith
    simp only [Complex.inner, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.one_re, Complex.one_im, n0, n1, n2]
    linarith
  have hofReal5 : ∀ a b c d e : ℝ,
      ENNReal.ofReal (a + b + c + d + e) ≤
        ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal c +
          ENNReal.ofReal d + ENNReal.ofReal e := fun a b c d e => by
    calc ENNReal.ofReal (a + b + c + d + e)
        ≤ ENNReal.ofReal (a + b + c + d) + ENNReal.ofReal e := ENNReal.ofReal_add_le
      _ ≤ (ENNReal.ofReal (a + b + c) + ENNReal.ofReal d) + ENNReal.ofReal e := by
          gcongr; exact ENNReal.ofReal_add_le
      _ ≤ ((ENNReal.ofReal (a + b) + ENNReal.ofReal c) + ENNReal.ofReal d) + ENNReal.ofReal e := by
          gcongr; exact ENNReal.ofReal_add_le
      _ ≤ (((ENNReal.ofReal a + ENNReal.ofReal b) + ENNReal.ofReal c) + ENNReal.ofReal d) +
            ENNReal.ofReal e := by
          gcongr; exact ENNReal.ofReal_add_le
  calc ENNReal.ofReal (Real.sqrt 3)
      = ENNReal.ofReal (
          inner ℝ (Γ.e0.toFun 1 - Γ.e0.toFun 0) n0 +
          inner ℝ (Γ.e1.toFun 1 - Γ.e1.toFun 0) n1 +
          inner ℝ (Γ.e2.toFun 1 - Γ.e2.toFun 0) n2 +
          inner ℝ (Γ.e3.toFun 1 - Γ.e3.toFun 0) n1 +
          inner ℝ (Γ.e4.toFun 1 - Γ.e4.toFun 0) n2) := by rw [hsum_inner]
    _ ≤ ENNReal.ofReal (inner ℝ (Γ.e0.toFun 1 - Γ.e0.toFun 0) n0) +
        ENNReal.ofReal (inner ℝ (Γ.e1.toFun 1 - Γ.e1.toFun 0) n1) +
        ENNReal.ofReal (inner ℝ (Γ.e2.toFun 1 - Γ.e2.toFun 0) n2) +
        ENNReal.ofReal (inner ℝ (Γ.e3.toFun 1 - Γ.e3.toFun 0) n1) +
        ENNReal.ofReal (inner ℝ (Γ.e4.toFun 1 - Γ.e4.toFun 0) n2) := hofReal5 _ _ _ _ _
    _ ≤ hGraphLength (fun _ => 1) Γ := by
        unfold hGraphLength
        gcongr

lemma rhombus_familyLength_one_ge :
    ENNReal.ofReal (Real.sqrt 3) ≤ familyLength rhombus rhombusSide (fun _ => 1) :=
  le_iInf rhombus_hGraphLength_one_ge

/-- Volume of the `60°`-`120°` rhombus is `√3 / 2`. -/
lemma volume_rhombus : volume rhombus = ENNReal.ofReal (Real.sqrt 3 / 2) := by
  have hmp := Complex.volume_preserving_equiv_real_prod
  let S : Set (ℝ × ℝ) := {p | |p.1| / Real.sqrt 3 + |p.2| ≤ 1 / 2}
  have hpre : Complex.measurableEquivRealProd ⁻¹' S = rhombus := rfl
  rw [← hpre, hmp.measure_preimage (by
    have hc : Continuous (fun p : ℝ × ℝ => |p.1| / Real.sqrt 3 + |p.2|) := by fun_prop
    exact (isClosed_le hc continuous_const).measurableSet.nullMeasurableSet)]
  rw [Measure.volume_eq_prod, Measure.prod_apply (by
    have hc : Continuous (fun p : ℝ × ℝ => |p.1| / Real.sqrt 3 + |p.2|) := by fun_prop
    exact (isClosed_le hc continuous_const).measurableSet)]
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) =
      ENNReal.ofReal (max 0 (1 - 2 * (|x| / Real.sqrt 3))) := by
    intro x
    have hset : Prod.mk x ⁻¹' S = Set.Icc (-(1 / 2 - |x| / Real.sqrt 3)) (1 / 2 - |x| / Real.sqrt 3) := by
      ext y
      simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · intro h
        have hy : |y| ≤ 1 / 2 - |x| / Real.sqrt 3 := by linarith
        exact abs_le.mp hy
      · intro ⟨h1, h2⟩
        have hy : |y| ≤ 1 / 2 - |x| / Real.sqrt 3 := abs_le.mpr ⟨h1, h2⟩
        linarith
    rw [hset, Real.volume_Icc]
    have heq : 1 / 2 - |x| / Real.sqrt 3 - -(1 / 2 - |x| / Real.sqrt 3) =
        1 - 2 * (|x| / Real.sqrt 3) := by ring
    rw [heq]
    by_cases h : |x| / Real.sqrt 3 ≤ 1 / 2
    · rw [max_eq_right (by linarith)]
    · push Not at h
      rw [max_eq_left (by linarith), ENNReal.ofReal_eq_zero.mpr (by linarith), ENNReal.ofReal_zero]
  simp_rw [hslice]
  have hsupp : ∀ x : ℝ, x ∉ Set.Icc (-(Real.sqrt 3 / 2)) (Real.sqrt 3 / 2) →
      ENNReal.ofReal (max 0 (1 - 2 * (|x| / Real.sqrt 3))) = 0 := by
    intro x hx
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    have habs : Real.sqrt 3 / 2 < |x| := by
      rcases hx with h | h
      · exact lt_of_lt_of_le (by linarith) (neg_le_abs x)
      · exact lt_of_lt_of_le h (le_abs_self x)
    have hle : 1 - 2 * (|x| / Real.sqrt 3) ≤ 0 := by
      have : 1 / 2 < |x| / Real.sqrt 3 := by
        rw [lt_div_iff₀ hs]; linarith
      linarith
    simp [max_eq_left hle]
  rw [← setLIntegral_eq_of_support_subset (s := Set.Icc (-(Real.sqrt 3 / 2)) (Real.sqrt 3 / 2))
    (fun x hx => by
      by_contra hnot
      exact hx (hsupp x hnot))]
  have hc : ContinuousOn (fun x : ℝ => max 0 (1 - 2 * (|x| / Real.sqrt 3)))
      (Set.Icc (-(Real.sqrt 3 / 2)) (Real.sqrt 3 / 2)) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc
    (ae_of_all _ (fun _ => le_max_left _ _))]
  congr 1
  rw [MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le (by linarith)]
  have hsplit : ∫ x in -(Real.sqrt 3 / 2)..(Real.sqrt 3 / 2),
      max 0 (1 - 2 * (|x| / Real.sqrt 3)) =
      (∫ x in -(Real.sqrt 3 / 2)..0, (1 + 2 * x / Real.sqrt 3)) +
      (∫ x in (0 : ℝ)..(Real.sqrt 3 / 2), (1 - 2 * x / Real.sqrt 3)) := by
    have hi1 : IntervalIntegrable (fun x => max 0 (1 - 2 * (|x| / Real.sqrt 3))) volume
        (-(Real.sqrt 3 / 2)) 0 :=
      (by fun_prop : Continuous (fun x : ℝ => max 0 (1 - 2 * (|x| / Real.sqrt 3)))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x => max 0 (1 - 2 * (|x| / Real.sqrt 3))) volume
        0 (Real.sqrt 3 / 2) :=
      (by fun_prop : Continuous (fun x : ℝ => max 0 (1 - 2 * (|x| / Real.sqrt 3)))).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    congr 1
    · apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      have habs : |x| = -x := abs_of_nonpos hx.2
      have hnn : 0 ≤ 1 + 2 * x / Real.sqrt 3 := by
        have h1 : -(2 * x) ≤ Real.sqrt 3 := by linarith [hx.1]
        have h2 : -(2 * x) / Real.sqrt 3 ≤ 1 := (div_le_one hs).mpr h1
        linarith [neg_div (Real.sqrt 3) (2 * x)]
      dsimp only
      rw [habs]
      have heq : 1 - 2 * (-x / Real.sqrt 3) = 1 + 2 * x / Real.sqrt 3 := by ring
      rw [heq, max_eq_right hnn]
    · apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      have habs : |x| = x := abs_of_nonneg hx.1
      have hnn : 0 ≤ 1 - 2 * x / Real.sqrt 3 := by
        have : 2 * x / Real.sqrt 3 ≤ 1 := by
          rw [div_le_one hs]; linarith [hx.2]
        linarith
      dsimp only
      rw [habs]
      have heq : 1 - 2 * (x / Real.sqrt 3) = 1 - 2 * x / Real.sqrt 3 := by ring
      rw [heq, max_eq_right hnn]
  rw [hsplit]
  have h1 : ∫ x in -(Real.sqrt 3 / 2)..0, (1 + 2 * x / Real.sqrt 3) = Real.sqrt 3 / 4 := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := -(Real.sqrt 3 / 2)) (b := 0)
      (f := fun x => x + x ^ 2 / Real.sqrt 3)
      (f' := fun x => 1 + 2 * x / Real.sqrt 3)
      (fun x _ => by
        have hpow : HasDerivAt (fun x : ℝ => x ^ 2 / Real.sqrt 3) (2 * x / Real.sqrt 3) x := by
          simpa [pow_one] using (hasDerivAt_pow 2 x).div_const (Real.sqrt 3)
        exact (hasDerivAt_id x).add hpow)
      ((by fun_prop : Continuous (fun x => 1 + 2 * x / Real.sqrt 3)).intervalIntegrable _ _)
    rw [this]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [hs.ne']; nlinarith
  have h2 : ∫ x in (0 : ℝ)..(Real.sqrt 3 / 2), (1 - 2 * x / Real.sqrt 3) = Real.sqrt 3 / 4 := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := Real.sqrt 3 / 2)
      (f := fun x => x - x ^ 2 / Real.sqrt 3)
      (f' := fun x => 1 - 2 * x / Real.sqrt 3)
      (fun x _ => by
        have hpow : HasDerivAt (fun x : ℝ => x ^ 2 / Real.sqrt 3) (2 * x / Real.sqrt 3) x := by
          simpa [pow_one] using (hasDerivAt_pow 2 x).div_const (Real.sqrt 3)
        exact (hasDerivAt_id x).sub hpow)
      ((by fun_prop : Continuous (fun x => 1 - 2 * x / Real.sqrt 3)).intervalIntegrable _ _)
    rw [this]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [hs.ne']; nlinarith
  linarith

/-- 1D scaling change of variable for Lebesgue `lintegral` on `ℝ`. -/
lemma lintegral_comp_mul_left_real {a : ℝ} (ha : a ≠ 0) {g : ℝ → ENNReal} (hg : Measurable g) :
    ∫⁻ x : ℝ, g (a * x) = ENNReal.ofReal |a|⁻¹ * ∫⁻ x : ℝ, g x := by
  have h := lintegral_map (μ := (volume : Measure ℝ)) hg
    (show Measurable (fun x : ℝ => a * x) from measurable_const.mul measurable_id)
  rw [Real.map_volume_mul_left ha, lintegral_smul_measure] at h
  simpa [ENNReal.smul_def, abs_inv] using h.symm

/-- Linear change of variable for `curveLength` of a straight segment of length `L ≥ 0` in unit direction `dir`. -/
lemma curveLength_lineSegment_arclength {Ω : Set ℂ} (hΩ : Convex ℝ Ω) {p dir : ℂ} {L : ℝ}
    (hL : 0 ≤ L) (hdir : ‖dir‖ = 1) (hp : p ∈ Ω) (hq : p + L • dir ∈ Ω)
    {ρ : ℂ → ENNReal} (hρ : Measurable ρ) :
    curveLength ρ (lineSegment hΩ hp hq) = ∫⁻ s in Set.Ioo (0 : ℝ) L, ρ (p + s • dir) := by
  rw [curveLength_lineSegment]
  have hdiff : (p + L • dir) - p = L • dir := add_sub_cancel_left p (L • dir)
  have hnorm : ‖(p + L • dir) - p‖ = L := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg hL, hdir, mul_one]
  rw [hnorm]
  have hpt : ∀ t : ℝ, (1 - t) • p + t • (p + L • dir) = p + (L * t) • dir := fun t => by
    rw [sub_smul, one_smul, smul_add, smul_smul, mul_comm t L]; abel
  simp_rw [hpt]
  rcases eq_or_lt_of_le hL with rfl | hLpos
  · simp
  · rw [MeasureTheory.lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    have hg_meas : Measurable ((Set.Ioo (0 : ℝ) L).indicator (fun s => ρ (p + s • dir))) :=
      (hρ.comp (measurable_const.add (measurable_id.smul_const dir))).indicator measurableSet_Ioo
    have hcomp := lintegral_comp_mul_left_real hLpos.ne' hg_meas
    have hind : ∀ t : ℝ,
        (Set.Ioo (0 : ℝ) L).indicator (fun s => ρ (p + s • dir)) (L * t) =
          (Set.Ioo (0 : ℝ) 1).indicator (fun t => ρ (p + (L * t) • dir)) t := by
      intro t
      by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
      · have hLt : L * t ∈ Set.Ioo (0 : ℝ) L := ⟨mul_pos hLpos ht.1, by nlinarith [ht.2]⟩
        simp [ht, hLt]
      · have hLt : L * t ∉ Set.Ioo (0 : ℝ) L := by
          intro h; apply ht
          exact ⟨(mul_pos_iff_of_pos_left hLpos).mp h.1, by nlinarith [h.2]⟩
        simp [ht, hLt]
    simp_rw [hind] at hcomp
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo, hcomp]
    rw [abs_of_pos hLpos, mul_comm (ENNReal.ofReal L⁻¹), mul_assoc,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hLpos.le), inv_mul_cancel₀ hLpos.ne',
      ENNReal.ofReal_one, mul_one]

/-- Reverse of `curveLength_lineSegment_arclength`: segment from `p - L • dir` to `p`. -/
lemma curveLength_lineSegment_arclength_rev {Ω : Set ℂ} (hΩ : Convex ℝ Ω) {p dir : ℂ} {L : ℝ}
    (hL : 0 ≤ L) (hdir : ‖dir‖ = 1) (hp : p - L • dir ∈ Ω) (hq : p ∈ Ω)
    {ρ : ℂ → ENNReal} (hρ : Measurable ρ) :
    curveLength ρ (lineSegment hΩ hp hq) = ∫⁻ s in Set.Ioo (0 : ℝ) L, ρ (p - s • dir) := by
  have h1 : (p - L • dir) + L • dir = p := sub_add_cancel p (L • dir)
  have hq' : (p - L • dir) + L • dir ∈ Ω := h1.symm ▸ hq
  have h2 := curveLength_lineSegment_arclength hΩ hL hdir hp hq' hρ
  have hrew : curveLength ρ (lineSegment hΩ hp hq) = curveLength ρ (lineSegment hΩ hp hq') := by
    simp only [curveLength_lineSegment, h1]
  rw [hrew, h2]
  have hsub := MeasureTheory.lintegral_sub_left_eq_self (μ := (volume : Measure ℝ))
    ((Set.Ioo (0 : ℝ) L).indicator (fun s => ρ (p - s • dir))) L
  have hind : ∀ s : ℝ,
      (Set.Ioo (0 : ℝ) L).indicator (fun s => ρ (p - s • dir)) (L - s) =
        (Set.Ioo (0 : ℝ) L).indicator (fun s => ρ (p - L • dir + s • dir)) s := by
    intro s
    by_cases hs : s ∈ Set.Ioo (0 : ℝ) L
    · have hLs : L - s ∈ Set.Ioo (0 : ℝ) L := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      simp only [Set.indicator_of_mem hs, Set.indicator_of_mem hLs]
      congr 1; rw [sub_smul]; abel
    · have hLs : L - s ∉ Set.Ioo (0 : ℝ) L := by
        intro h; apply hs; exact ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [hs, hLs]
  simp_rw [hind] at hsub
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo, ← hsub]

/-- Left equilateral triangle of the `60°`-`120°` rhombus. -/
def leftTri : Set ℂ := {z ∈ rhombus | z.re ≤ 0}

/-- Right equilateral triangle of the `60°`-`120°` rhombus. -/
def rightTri : Set ℂ := {z ∈ rhombus | 0 ≤ z.re}

private noncomputable def rhN1 : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩
private noncomputable def rhN2 : ℂ := ⟨1 / 2, -(Real.sqrt 3 / 2)⟩

private lemma rhN1_norm : ‖rhN1‖ = 1 := by
  rw [Complex.norm_def, Real.sqrt_eq_one]
  simp [rhN1, Complex.normSq_apply]; ring_nf; norm_num

private lemma rhN2_norm : ‖rhN2‖ = 1 := by
  rw [Complex.norm_def, Real.sqrt_eq_one]
  simp [rhN2, Complex.normSq_apply]; ring_nf; norm_num

/-- For `u ∈ leftTri`, construct the extremal H-graph `Γ(u)` in `rhombus`. -/
noncomputable def rhombusHGraph (u : ℂ) (hu : u ∈ leftTri) : HGraph rhombus rhombusSide :=
  let s3 := Real.sqrt 3
  let v : ℂ := ⟨-u.re, u.im⟩
  let d1 : ℝ := (u.re + s3 * u.im) / 2 + s3 / 4
  let d2 : ℝ := (u.re - s3 * u.im) / 2 + s3 / 4
  let p1 : ℂ := u - d1 • rhN1
  let p2 : ℂ := u - d2 • rhN2
  let p3 : ℂ := v + d2 • rhN1
  let p4 : ℂ := v + d1 • rhN2
  have hs : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : s3 * s3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hu_rh : |u.re| / s3 + |u.im| ≤ 1 / 2 := hu.1
  have hu_re : u.re ≤ 0 := hu.2
  have hu_abs : |u.re| = -u.re := abs_of_nonpos hu_re
  have hu_im_le : u.im ≤ 1 / 2 + u.re / s3 := by
    have := le_abs_self u.im; rw [hu_abs] at hu_rh; linarith [neg_div s3 u.re]
  have hu_im_ge : -(1 / 2 + u.re / s3) ≤ u.im := by
    have := neg_le_abs u.im; rw [hu_abs] at hu_rh; linarith [neg_div s3 u.re]
  have hu_re_ge : -(s3 / 2) ≤ u.re := by
    have h1 : -u.re / s3 ≤ 1 / 2 := by rw [hu_abs] at hu_rh; linarith [abs_nonneg u.im]
    rw [div_le_iff₀ hs] at h1; linarith
  have hv_rh : v ∈ rhombus := by
    simp only [rhombus, Set.mem_ofPred_eq, v, abs_neg]; exact hu_rh
  have hp1_mem : p1 ∈ rhombusSide 0 := by
    have hre : p1.re = (3 * u.re - s3 * u.im - s3 / 2) / 4 := by
      simp only [p1, d1, rhN1, Complex.sub_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
    have him : p1.im = (u.im - s3 * u.re - 3 / 2) / 4 := by
      simp only [p1, d1, rhN1, Complex.sub_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      nlinarith [hsq]
    have hp1_re_le : p1.re ≤ 0 := by
      rw [hre]; have : s3 * u.im ≥ -(s3 / 2) - u.re := by
        have h := mul_le_mul_of_nonneg_left hu_im_ge hs.le
        have : s3 * (u.re / s3) = u.re := mul_div_cancel₀ u.re hs.ne'
        nlinarith
      nlinarith
    have hp1_im_le : p1.im ≤ 0 := by
      rw [him]; have : u.im ≤ 1 / 2 + u.re / s3 := hu_im_le
      have : s3 * u.im ≤ s3 / 2 + u.re := by
        have h := mul_le_mul_of_nonneg_left hu_im_le hs.le
        have : s3 * (u.re / s3) = u.re := mul_div_cancel₀ u.re hs.ne'
        nlinarith
      nlinarith
    have hp1_eq : -p1.re / s3 - p1.im = 1 / 2 := by
      rw [hre, him]; field_simp [hs.ne']; nlinarith [hsq]
    refine ⟨?_, hp1_re_le, hp1_im_le, hp1_eq⟩
    simp only [rhombus, Set.mem_ofPred_eq, abs_of_nonpos hp1_re_le, abs_of_nonpos hp1_im_le]
    linarith [hp1_eq]
  have hp2_mem : p2 ∈ rhombusSide 1 := by
    have hre : p2.re = (3 * u.re + s3 * u.im - s3 / 2) / 4 := by
      simp only [p2, d2, rhN2, Complex.sub_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
    have him : p2.im = (u.im + s3 * u.re + 3 / 2) / 4 := by
      simp only [p2, d2, rhN2, Complex.sub_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      nlinarith [hsq]
    have hp2_re_le : p2.re ≤ 0 := by
      rw [hre]; have : s3 * u.im ≤ s3 / 2 + u.re := by
        have h := mul_le_mul_of_nonneg_left hu_im_le hs.le
        have : s3 * (u.re / s3) = u.re := mul_div_cancel₀ u.re hs.ne'
        nlinarith
      nlinarith
    have hp2_im_ge : 0 ≤ p2.im := by
      rw [him]; have : s3 * u.im ≥ -(s3 / 2) - u.re := by
        have h := mul_le_mul_of_nonneg_left hu_im_ge hs.le
        have : s3 * (u.re / s3) = u.re := mul_div_cancel₀ u.re hs.ne'
        nlinarith
      nlinarith
    have hp2_eq : -p2.re / s3 + p2.im = 1 / 2 := by
      rw [hre, him]; field_simp [hs.ne']; nlinarith [hsq]
    refine ⟨?_, hp2_re_le, hp2_im_ge, hp2_eq⟩
    simp only [rhombus, Set.mem_ofPred_eq, abs_of_nonpos hp2_re_le, abs_of_nonneg hp2_im_ge]
    linarith [hp2_eq]
  have hp3_mem : p3 ∈ rhombusSide 2 := by
    have hre : p3.re = -p2.re := by
      simp only [p3, p2, v, d2, rhN1, rhN2, Complex.add_re, Complex.sub_re, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
    have him : p3.im = p2.im := by
      simp only [p3, p2, v, d2, rhN1, rhN2, Complex.add_im, Complex.sub_im, Complex.real_smul,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; ring
    rcases hp2_mem with ⟨h2rh, h2re, h2im, h2eq⟩
    refine ⟨?_, by linarith, by linarith, by rw [hre, him]; linarith⟩
    simp only [rhombus, Set.mem_ofPred_eq, hre, him, abs_neg]; exact h2rh
  have hp4_mem : p4 ∈ rhombusSide 3 := by
    have hre : p4.re = -p1.re := by
      simp only [p4, p1, v, d1, rhN1, rhN2, Complex.add_re, Complex.sub_re, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
    have him : p4.im = p1.im := by
      simp only [p4, p1, v, d1, rhN1, rhN2, Complex.add_im, Complex.sub_im, Complex.real_smul,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; ring
    rcases hp1_mem with ⟨h1rh, h1re, h1im, h1eq⟩
    refine ⟨?_, by linarith, by linarith, by rw [hre, him]; linarith⟩
    simp only [rhombus, Set.mem_ofPred_eq, hre, him, abs_neg]; exact h1rh
  { u := u
    v := v
    e0 := lineSegment rhombus_convex hu.1 hv_rh
    e1 := lineSegment rhombus_convex hp1_mem.1 hu.1
    e2 := lineSegment rhombus_convex hp2_mem.1 hu.1
    e3 := lineSegment rhombus_convex hv_rh hp3_mem.1
    e4 := lineSegment rhombus_convex hv_rh hp4_mem.1
    e1_start := by simpa [lineSegment] using hp1_mem
    e1_end := by simp [lineSegment]
    e2_start := by simpa [lineSegment] using hp2_mem
    e2_end := by simp [lineSegment]
    e0_start := by simp [lineSegment]
    e0_end := by simp [lineSegment]
    e3_start := by simp [lineSegment]
    e3_end := by simpa [lineSegment] using hp3_mem
    e4_start := by simp [lineSegment]
    e4_end := by simpa [lineSegment] using hp4_mem }

/-- Horizontal sweep on `leftTri`: integrating horizontal segments from the two slanted sides
`S₁, S₂` to `x = 0` is bounded by `2 * ∫_{leftTri} ρ`. -/
lemma horizSweep_leftTri_le (ρ : ℂ → ENNReal) (hρ : Measurable ρ) :
    (∫⁻ t in Set.Ioo (0 : ℝ) 1,
      ∫⁻ s in Set.Ioo (0 : ℝ) (Real.sqrt 3 / 2 * t),
        ρ (⟨-(Real.sqrt 3 / 2) * t, (t - 1) / 2⟩ + (s : ℂ))) +
    (∫⁻ t in Set.Ioo (0 : ℝ) 1,
      ∫⁻ s in Set.Ioo (0 : ℝ) (Real.sqrt 3 / 2 * t),
        ρ (⟨-(Real.sqrt 3 / 2) * t, (1 - t) / 2⟩ + (s : ℂ))) ≤
      2 * ∫⁻ z in leftTri, ρ z := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hbot :
      (∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ∫⁻ s in Set.Ioo (0 : ℝ) (Real.sqrt 3 / 2 * t),
          ρ (⟨-(Real.sqrt 3 / 2) * t, (t - 1) / 2⟩ + (s : ℂ))) ≤
        2 * ∫⁻ z in (leftTri ∩ {z : ℂ | z.im < 0}), ρ z := by
    have hinner : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (∫⁻ s in Set.Ioo (0 : ℝ) (Real.sqrt 3 / 2 * t),
          ρ (⟨-(Real.sqrt 3 / 2) * t, (t - 1) / 2⟩ + (s : ℂ))) =
        ∫⁻ x in Set.Ioo (-(Real.sqrt 3 / 2) * t) 0, ρ ⟨x, (t - 1) / 2⟩ := by
      intro t ht
      have htr := MeasureTheory.lintegral_add_left_eq_self (μ := (volume : Measure ℝ))
        ((Set.Ioo (-(Real.sqrt 3 / 2) * t) 0).indicator (fun x => ρ ⟨x, (t - 1) / 2⟩))
        (-(Real.sqrt 3 / 2) * t)
      have hind : ∀ s : ℝ,
          (Set.Ioo (-(Real.sqrt 3 / 2) * t) 0).indicator (fun x => ρ ⟨x, (t - 1) / 2⟩)
            (-(Real.sqrt 3 / 2) * t + s) =
          (Set.Ioo (0 : ℝ) (Real.sqrt 3 / 2 * t)).indicator
            (fun s => ρ (⟨-(Real.sqrt 3 / 2) * t, (t - 1) / 2⟩ + (s : ℂ))) s := by
        intro s
        have hpt : (⟨-(Real.sqrt 3 / 2) * t + s, (t - 1) / 2⟩ : ℂ) =
            ⟨-(Real.sqrt 3 / 2) * t, (t - 1) / 2⟩ + (s : ℂ) := by
          apply Complex.ext <;> simp
        by_cases hs' : s ∈ Set.Ioo (0 : ℝ) (Real.sqrt 3 / 2 * t)
        · have hx : -(Real.sqrt 3 / 2) * t + s ∈ Set.Ioo (-(Real.sqrt 3 / 2) * t) 0 :=
            ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hs', hpt]
        · have hx : -(Real.sqrt 3 / 2) * t + s ∉ Set.Ioo (-(Real.sqrt 3 / 2) * t) 0 := by
            intro h; apply hs'; exact ⟨by linarith [h.1], by linarith [h.2]⟩
          rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hs']
      simp_rw [hind] at htr
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo, ← htr]
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
    let F : ℝ → ENNReal := fun y =>
      (Set.Ioo (-(1 / 2 : ℝ)) 0).indicator
        (fun y => ∫⁻ x in Set.Ioo (-(Real.sqrt 3 / 2) * (2 * y + 1)) 0, ρ ⟨x, y⟩) y
    have hF_meas : Measurable F := by
      refine Measurable.indicator ?_ measurableSet_Ioo
      have hprod_meas : Measurable (fun p : ℝ × ℝ =>
          (Set.Ioo (-(Real.sqrt 3 / 2) * (2 * p.1 + 1)) 0).indicator (fun x => ρ ⟨x, p.1⟩) p.2) := by
        have hset : MeasurableSet {p : ℝ × ℝ | -(Real.sqrt 3 / 2) * (2 * p.1 + 1) < p.2 ∧ p.2 < 0} :=
          (measurableSet_lt (by fun_prop) measurable_snd).inter
            (measurableSet_lt measurable_snd measurable_const)
        have hfun : Measurable (fun p : ℝ × ℝ => ρ (Complex.measurableEquivRealProd.symm (p.2, p.1))) :=
          hρ.comp (Complex.measurableEquivRealProd.symm.measurable.comp (measurable_snd.prodMk measurable_fst))
        convert hfun.indicator hset using 1
        ext ⟨y, x⟩
        by_cases h : -(Real.sqrt 3 / 2) * (2 * y + 1) < x ∧ x < 0
        · have hmem : (y, x) ∈ {p : ℝ × ℝ | -(Real.sqrt 3 / 2) * (2 * p.1 + 1) < p.2 ∧ p.2 < 0} := h
          have hmem2 : x ∈ Set.Ioo (-(Real.sqrt 3 / 2) * (2 * y + 1)) 0 := h
          rw [Set.indicator_of_mem hmem2, Set.indicator_of_mem hmem]
          rfl
        · have hmem : (y, x) ∉ {p : ℝ × ℝ | -(Real.sqrt 3 / 2) * (2 * p.1 + 1) < p.2 ∧ p.2 < 0} := h
          have hmem2 : x ∉ Set.Ioo (-(Real.sqrt 3 / 2) * (2 * y + 1)) 0 := h
          rw [Set.indicator_of_notMem hmem2, Set.indicator_of_notMem hmem]
      simpa [lintegral_indicator measurableSet_Ioo] using hprod_meas.lintegral_prod_right'
    have hsub_y :
        (∫⁻ t in Set.Ioo (0 : ℝ) 1,
          ∫⁻ x in Set.Ioo (-(Real.sqrt 3 / 2) * t) 0, ρ ⟨x, (t - 1) / 2⟩) =
        2 * ∫⁻ y in Set.Ioo (-(1 / 2 : ℝ)) 0,
          ∫⁻ x in Set.Ioo (-(Real.sqrt 3 / 2) * (2 * y + 1)) 0, ρ ⟨x, y⟩ := by
      have h1 := lintegral_comp_mul_left_real (a := (1 / 2 : ℝ)) (by norm_num) hF_meas
      have h2 := MeasureTheory.lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun t => F (1 / 2 * t)) (-1 : ℝ)
      have heq_f : ∀ t : ℝ, F (1 / 2 * (t + -1)) =
          (Set.Ioo (0 : ℝ) 1).indicator
            (fun t => ∫⁻ x in Set.Ioo (-(Real.sqrt 3 / 2) * t) 0, ρ ⟨x, (t - 1) / 2⟩) t := by
        intro t
        have hy : 1 / 2 * (t + -1) = (t - 1) / 2 := by ring
        have h2y : 2 * ((t - 1) / 2) + 1 = t := by ring
        rw [hy]; simp only [F, h2y]
        by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
        · have hy' : (t - 1) / 2 ∈ Set.Ioo (-(1 / 2 : ℝ)) 0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
          rw [Set.indicator_of_mem hy', Set.indicator_of_mem ht]
          simp only [h2y]
        · have hy' : (t - 1) / 2 ∉ Set.Ioo (-(1 / 2 : ℝ)) 0 := by
            intro h; apply ht; exact ⟨by linarith [h.1], by linarith [h.2]⟩
          rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem ht]
      rw [← lintegral_indicator measurableSet_Ioo]
      simp_rw [← heq_f]
      rw [h2, h1]
      have hinv : ENNReal.ofReal |(1 / 2 : ℝ)|⁻¹ = 2 := by norm_num
      rw [hinv, lintegral_indicator measurableSet_Ioo]
    rw [hsub_y]
    gcongr
    have hmp := Complex.volume_preserving_equiv_real_prod
    have hmeas_bot : MeasurableSet (leftTri ∩ {z : ℂ | z.im < 0}) :=
      (rhombus_isClosed.measurableSet.inter (measurableSet_le Complex.measurable_re measurable_const)).inter
        (measurableSet_lt Complex.measurable_im measurable_const)
    let Sbot : Set (ℝ × ℝ) := Complex.measurableEquivRealProd.symm ⁻¹' (leftTri ∩ {z : ℂ | z.im < 0})
    have hpre : Complex.measurableEquivRealProd ⁻¹' Sbot = leftTri ∩ {z : ℂ | z.im < 0} := by
      ext z; simp [Sbot]
    rw [← hpre]
    have hmp_int := hmp.setLIntegral_comp_preimage_emb
      (f := fun p : ℝ × ℝ => ρ (Complex.measurableEquivRealProd.symm p))
      Complex.measurableEquivRealProd.measurableEmbedding Sbot
    have hcomp_eq : (fun z : ℂ => ρ (Complex.measurableEquivRealProd.symm (Complex.measurableEquivRealProd z))) = ρ := by
      ext z; simp
    rw [hcomp_eq] at hmp_int
    rw [hmp_int, Measure.volume_eq_prod]
    rw [← lintegral_indicator (Complex.measurableEquivRealProd.symm.measurable hmeas_bot)]
    have hm_ind : AEMeasurable
        (Sbot.indicator (fun b : ℝ × ℝ => ρ (Complex.measurableEquivRealProd.symm b)))
        (volume.prod volume) :=
      ((hρ.comp Complex.measurableEquivRealProd.symm.measurable).indicator
        (Complex.measurableEquivRealProd.symm.measurable hmeas_bot)).aemeasurable
    rw [lintegral_prod_symm _ hm_ind]
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ Set.Ioo (-(1 / 2 : ℝ)) 0
    · rw [Set.indicator_of_mem hy, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ Set.Ioo (-(Real.sqrt 3 / 2) * (2 * y + 1)) 0
      · have hmem : (x, y) ∈ Sbot := by
          simp only [Sbot, Set.mem_preimage, Complex.measurableEquivRealProd_symm_apply,
            Set.mem_inter_iff, leftTri, rhombus, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
            Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
          have h1 : |x| = -x := abs_of_neg hx.2
          have h2 : |y| = -y := abs_of_neg hy.2
          refine ⟨⟨?_, hx.2.le⟩, hy.2⟩
          rw [h1, h2]
          have h3 : -x < Real.sqrt 3 / 2 * (2 * y + 1) := by linarith [hx.1]
          have h4 : -x / Real.sqrt 3 ≤ (2 * y + 1) / 2 := by
            rw [div_le_iff₀ hs]; linarith
          linarith
        have hpt : (⟨x, y⟩ : ℂ) = Complex.measurableEquivRealProd.symm (x, y) := by
          apply Complex.ext <;> simp [Complex.measurableEquivRealProd_symm_apply]
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hmem, hpt]
      · rw [Set.indicator_of_notMem hx]; exact zero_le'
    · rw [Set.indicator_of_notMem hy]; exact zero_le'
  have htop :
      (∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ∫⁻ s in Set.Ioo (0 : ℝ) (Real.sqrt 3 / 2 * t),
          ρ (⟨-(Real.sqrt 3 / 2) * t, (1 - t) / 2⟩ + (s : ℂ))) ≤
        2 * ∫⁻ z in (leftTri ∩ {z : ℂ | 0 < z.im}), ρ z := by
    have hinner : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (∫⁻ s in Set.Ioo (0 : ℝ) (Real.sqrt 3 / 2 * t),
          ρ (⟨-(Real.sqrt 3 / 2) * t, (1 - t) / 2⟩ + (s : ℂ))) =
        ∫⁻ x in Set.Ioo (-(Real.sqrt 3 / 2) * t) 0, ρ ⟨x, (1 - t) / 2⟩ := by
      intro t ht
      have htr := MeasureTheory.lintegral_add_left_eq_self (μ := (volume : Measure ℝ))
        ((Set.Ioo (-(Real.sqrt 3 / 2) * t) 0).indicator (fun x => ρ ⟨x, (1 - t) / 2⟩))
        (-(Real.sqrt 3 / 2) * t)
      have hind : ∀ s : ℝ,
          (Set.Ioo (-(Real.sqrt 3 / 2) * t) 0).indicator (fun x => ρ ⟨x, (1 - t) / 2⟩)
            (-(Real.sqrt 3 / 2) * t + s) =
          (Set.Ioo (0 : ℝ) (Real.sqrt 3 / 2 * t)).indicator
            (fun s => ρ (⟨-(Real.sqrt 3 / 2) * t, (1 - t) / 2⟩ + (s : ℂ))) s := by
        intro s
        have hpt : (⟨-(Real.sqrt 3 / 2) * t + s, (1 - t) / 2⟩ : ℂ) =
            ⟨-(Real.sqrt 3 / 2) * t, (1 - t) / 2⟩ + (s : ℂ) := by
          apply Complex.ext <;> simp
        by_cases hs' : s ∈ Set.Ioo (0 : ℝ) (Real.sqrt 3 / 2 * t)
        · have hx : -(Real.sqrt 3 / 2) * t + s ∈ Set.Ioo (-(Real.sqrt 3 / 2) * t) 0 :=
            ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hs', hpt]
        · have hx : -(Real.sqrt 3 / 2) * t + s ∉ Set.Ioo (-(Real.sqrt 3 / 2) * t) 0 := by
            intro h; apply hs'; exact ⟨by linarith [h.1], by linarith [h.2]⟩
          rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hs']
      simp_rw [hind] at htr
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo, ← htr]
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
    let F : ℝ → ENNReal := fun y =>
      (Set.Ioo (0 : ℝ) (1 / 2)).indicator
        (fun y => ∫⁻ x in Set.Ioo (-(Real.sqrt 3 / 2) * (1 - 2 * y)) 0, ρ ⟨x, y⟩) y
    have hF_meas : Measurable F := by
      refine Measurable.indicator ?_ measurableSet_Ioo
      have hprod_meas : Measurable (fun p : ℝ × ℝ =>
          (Set.Ioo (-(Real.sqrt 3 / 2) * (1 - 2 * p.1)) 0).indicator (fun x => ρ ⟨x, p.1⟩) p.2) := by
        have hset : MeasurableSet {p : ℝ × ℝ | -(Real.sqrt 3 / 2) * (1 - 2 * p.1) < p.2 ∧ p.2 < 0} :=
          (measurableSet_lt (by fun_prop) measurable_snd).inter
            (measurableSet_lt measurable_snd measurable_const)
        have hfun : Measurable (fun p : ℝ × ℝ => ρ (Complex.measurableEquivRealProd.symm (p.2, p.1))) :=
          hρ.comp (Complex.measurableEquivRealProd.symm.measurable.comp (measurable_snd.prodMk measurable_fst))
        convert hfun.indicator hset using 1
        ext ⟨y, x⟩
        by_cases h : -(Real.sqrt 3 / 2) * (1 - 2 * y) < x ∧ x < 0
        · have hmem : (y, x) ∈ {p : ℝ × ℝ | -(Real.sqrt 3 / 2) * (1 - 2 * p.1) < p.2 ∧ p.2 < 0} := h
          have hmem2 : x ∈ Set.Ioo (-(Real.sqrt 3 / 2) * (1 - 2 * y)) 0 := h
          rw [Set.indicator_of_mem hmem2, Set.indicator_of_mem hmem]
          rfl
        · have hmem : (y, x) ∉ {p : ℝ × ℝ | -(Real.sqrt 3 / 2) * (1 - 2 * p.1) < p.2 ∧ p.2 < 0} := h
          have hmem2 : x ∉ Set.Ioo (-(Real.sqrt 3 / 2) * (1 - 2 * y)) 0 := h
          rw [Set.indicator_of_notMem hmem2, Set.indicator_of_notMem hmem]
      simpa [lintegral_indicator measurableSet_Ioo] using hprod_meas.lintegral_prod_right'
    have hsub_y :
        (∫⁻ t in Set.Ioo (0 : ℝ) 1,
          ∫⁻ x in Set.Ioo (-(Real.sqrt 3 / 2) * t) 0, ρ ⟨x, (1 - t) / 2⟩) =
        2 * ∫⁻ y in Set.Ioo (0 : ℝ) (1 / 2),
          ∫⁻ x in Set.Ioo (-(Real.sqrt 3 / 2) * (1 - 2 * y)) 0, ρ ⟨x, y⟩ := by
      have h1 := lintegral_comp_mul_left_real (a := (1 / 2 : ℝ)) (by norm_num) hF_meas
      have h2 := MeasureTheory.lintegral_sub_left_eq_self (μ := (volume : Measure ℝ))
        (fun t => F (1 / 2 * t)) (1 : ℝ)
      have heq_f : ∀ t : ℝ, F (1 / 2 * (1 - t)) =
          (Set.Ioo (0 : ℝ) 1).indicator
            (fun t => ∫⁻ x in Set.Ioo (-(Real.sqrt 3 / 2) * t) 0, ρ ⟨x, (1 - t) / 2⟩) t := by
        intro t
        have hy : 1 / 2 * (1 - t) = (1 - t) / 2 := by ring
        have h2y : 1 - 2 * ((1 - t) / 2) = t := by ring
        rw [hy]; simp only [F, h2y]
        by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
        · have hy' : (1 - t) / 2 ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
          rw [Set.indicator_of_mem hy', Set.indicator_of_mem ht]
          simp only [h2y]
        · have hy' : (1 - t) / 2 ∉ Set.Ioo (0 : ℝ) (1 / 2) := by
            intro h; apply ht; exact ⟨by linarith [h.2], by linarith [h.1]⟩
          rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem ht]
      rw [← lintegral_indicator measurableSet_Ioo]
      simp_rw [← heq_f]
      rw [h2, h1]
      have hinv : ENNReal.ofReal |(1 / 2 : ℝ)|⁻¹ = 2 := by norm_num
      rw [hinv, lintegral_indicator measurableSet_Ioo]
    rw [hsub_y]
    gcongr
    have hmp := Complex.volume_preserving_equiv_real_prod
    have hmeas_top : MeasurableSet (leftTri ∩ {z : ℂ | 0 < z.im}) :=
      (rhombus_isClosed.measurableSet.inter (measurableSet_le Complex.measurable_re measurable_const)).inter
        (measurableSet_lt measurable_const Complex.measurable_im)
    let Stop : Set (ℝ × ℝ) := Complex.measurableEquivRealProd.symm ⁻¹' (leftTri ∩ {z : ℂ | 0 < z.im})
    have hpre : Complex.measurableEquivRealProd ⁻¹' Stop = leftTri ∩ {z : ℂ | 0 < z.im} := by
      ext z; simp [Stop]
    rw [← hpre]
    have hmp_int := hmp.setLIntegral_comp_preimage_emb
      (f := fun p : ℝ × ℝ => ρ (Complex.measurableEquivRealProd.symm p))
      Complex.measurableEquivRealProd.measurableEmbedding Stop
    have hcomp_eq : (fun z : ℂ => ρ (Complex.measurableEquivRealProd.symm (Complex.measurableEquivRealProd z))) = ρ := by
      ext z; simp
    rw [hcomp_eq] at hmp_int
    rw [hmp_int, Measure.volume_eq_prod]
    rw [← lintegral_indicator (Complex.measurableEquivRealProd.symm.measurable hmeas_top)]
    have hm_ind : AEMeasurable
        (Stop.indicator (fun b : ℝ × ℝ => ρ (Complex.measurableEquivRealProd.symm b)))
        (volume.prod volume) :=
      ((hρ.comp Complex.measurableEquivRealProd.symm.measurable).indicator
        (Complex.measurableEquivRealProd.symm.measurable hmeas_top)).aemeasurable
    rw [lintegral_prod_symm _ hm_ind]
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ Set.Ioo (0 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem hy, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ Set.Ioo (-(Real.sqrt 3 / 2) * (1 - 2 * y)) 0
      · have hmem : (x, y) ∈ Stop := by
          simp only [Stop, Set.mem_preimage, Complex.measurableEquivRealProd_symm_apply,
            Set.mem_inter_iff, leftTri, rhombus, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
            Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
          have h1 : |x| = -x := abs_of_neg hx.2
          have h2 : |y| = y := abs_of_pos hy.1
          refine ⟨⟨?_, hx.2.le⟩, hy.1⟩
          rw [h1, h2]
          have h3 : -x < Real.sqrt 3 / 2 * (1 - 2 * y) := by linarith [hx.1]
          have h4 : -x / Real.sqrt 3 ≤ (1 - 2 * y) / 2 := by
            rw [div_le_iff₀ hs]; linarith
          linarith
        have hpt : (⟨x, y⟩ : ℂ) = Complex.measurableEquivRealProd.symm (x, y) := by
          apply Complex.ext <;> simp [Complex.measurableEquivRealProd_symm_apply]
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hmem, hpt]
      · rw [Set.indicator_of_notMem hx]; exact zero_le'
    · rw [Set.indicator_of_notMem hy]; exact zero_le'
  calc _ ≤ (2 * ∫⁻ z in (leftTri ∩ {z : ℂ | z.im < 0}), ρ z) +
            (2 * ∫⁻ z in (leftTri ∩ {z : ℂ | 0 < z.im}), ρ z) := add_le_add hbot htop
    _ = 2 * ((∫⁻ z in (leftTri ∩ {z : ℂ | z.im < 0}), ρ z) +
              (∫⁻ z in (leftTri ∩ {z : ℂ | 0 < z.im}), ρ z)) := by rw [mul_add]
    _ = 2 * ∫⁻ z in ((leftTri ∩ {z : ℂ | z.im < 0}) ∪ (leftTri ∩ {z : ℂ | 0 < z.im})), ρ z := by
          congr 1
          rw [lintegral_union]
          · exact (rhombus_isClosed.measurableSet.inter
              (measurableSet_le Complex.measurable_re measurable_const)).inter
              (measurableSet_lt measurable_const Complex.measurable_im)
          · exact Set.disjoint_left.mpr fun z h1 h2 => lt_asymm (show z.im < 0 from h1.2) (show 0 < z.im from h2.2)
    _ ≤ 2 * ∫⁻ z in leftTri, ρ z := by
          gcongr
          exact Set.union_subset Set.inter_subset_left Set.inter_subset_left

/-- Cauchy-Schwarz in `ENNReal`: `(∫_Ω ρ)² ≤ volume Ω * ∫_Ω ρ²`. -/
lemma lintegral_sq_le_volume_mul_metricArea {Ω : Set ℂ} {ρ : ℂ → ENNReal}
    (hρ : Measurable ρ) (hΩ_fin : volume Ω ≠ ⊤) :
    (∫⁻ z in Ω, ρ z) ^ 2 ≤ volume Ω * metricArea Ω ρ := by
  unfold metricArea
  by_cases hV0 : volume Ω = 0
  · simp [hV0, Measure.restrict_eq_zero.mpr hV0]
  by_cases hAtop : ∫⁻ z in Ω, (ρ z) ^ 2 = ⊤
  · rw [hAtop, ENNReal.mul_top hV0]; exact le_top
  by_cases hA0 : ∫⁻ z in Ω, (ρ z) ^ 2 = 0
  · have hae : ∀ᵐ z ∂(volume.restrict Ω), (ρ z) ^ 2 = 0 :=
      (lintegral_eq_zero_iff (hρ.pow_const 2)).mp hA0
    have hae0 : ∀ᵐ z ∂(volume.restrict Ω), ρ z = 0 := by
      filter_upwards [hae] with z hz
      exact sq_eq_zero_iff.mp hz
    have hI0 : ∫⁻ z in Ω, ρ z = 0 := by
      rw [lintegral_congr_ae hae0]; simp
    simp [hI0]
  -- Now `0 < volume Ω < ⊤` and `0 < ∫ ρ² < ⊤`
  have hVpos : 0 < (volume Ω).toReal := ENNReal.toReal_pos hV0 hΩ_fin
  have hApos : 0 < (∫⁻ z in Ω, (ρ z) ^ 2).toReal := ENNReal.toReal_pos hA0 hAtop
  set t : ℝ := Real.sqrt ((∫⁻ z in Ω, (ρ z) ^ 2).toReal / (volume Ω).toReal)
  have htpos : 0 < t := Real.sqrt_pos.mpr (div_pos hApos hVpos)
  set tE : ENNReal := ENNReal.ofReal t
  have htE_ne0 : tE ≠ 0 := (ENNReal.ofReal_pos.mpr htpos).ne'
  have htE_netop : tE ≠ ⊤ := ENNReal.ofReal_ne_top
  -- Pointwise: `2 * tE * ρ z ≤ tE ^ 2 + (ρ z) ^ 2`
  have hpw : ∀ z : ℂ, 2 * tE * ρ z ≤ tE ^ 2 + (ρ z) ^ 2 := by
    intro z
    by_cases htop : ρ z = ⊤
    · rw [htop]; simp
    · have hx : 0 ≤ (ρ z).toReal := ENNReal.toReal_nonneg
      have hreal : 2 * t * (ρ z).toReal ≤ t ^ 2 + (ρ z).toReal ^ 2 := by nlinarith [sq_nonneg (t - (ρ z).toReal)]
      have hlhs : 2 * tE * ρ z = ENNReal.ofReal (2 * t * (ρ z).toReal) := by
        rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal htop]
      have hrhs : tE ^ 2 + (ρ z) ^ 2 = ENNReal.ofReal (t ^ 2 + (ρ z).toReal ^ 2) := by
        rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ENNReal.ofReal_pow htpos.le,
          ENNReal.ofReal_pow hx, ENNReal.ofReal_toReal htop]
      rw [hlhs, hrhs]
      exact ENNReal.ofReal_le_ofReal hreal
  have hint : 2 * tE * ∫⁻ z in Ω, ρ z ≤ tE ^ 2 * volume Ω + ∫⁻ z in Ω, (ρ z) ^ 2 := by
    calc 2 * tE * ∫⁻ z in Ω, ρ z
        = ∫⁻ z in Ω, 2 * tE * ρ z := (lintegral_const_mul' (2 * tE) _ (by finiteness)).symm
      _ ≤ ∫⁻ z in Ω, (tE ^ 2 + (ρ z) ^ 2) := lintegral_mono hpw
      _ = (∫⁻ _ in Ω, tE ^ 2) + ∫⁻ z in Ω, (ρ z) ^ 2 := lintegral_add_left (measurable_const) _
      _ = tE ^ 2 * volume Ω + ∫⁻ z in Ω, (ρ z) ^ 2 := by
          rw [setLIntegral_const]
  have ht2V : tE ^ 2 * volume Ω = ∫⁻ z in Ω, (ρ z) ^ 2 := by
    have ht2 : t ^ 2 = (∫⁻ z in Ω, (ρ z) ^ 2).toReal / (volume Ω).toReal :=
      Real.sq_sqrt (div_pos hApos hVpos).le
    calc tE ^ 2 * volume Ω
        = ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (volume Ω).toReal := by
            rw [← ENNReal.ofReal_pow htpos.le 2, ENNReal.ofReal_toReal hΩ_fin]
      _ = ENNReal.ofReal (t ^ 2 * (volume Ω).toReal) :=
            (ENNReal.ofReal_mul (sq_nonneg t)).symm
      _ = ∫⁻ z in Ω, (ρ z) ^ 2 := by
            rw [ht2, div_mul_cancel₀ _ hVpos.ne', ENNReal.ofReal_toReal hAtop]
  rw [ht2V, ← two_mul] at hint
  have hle_tI : tE * ∫⁻ z in Ω, ρ z ≤ ∫⁻ z in Ω, (ρ z) ^ 2 := by
    rw [mul_assoc] at hint
    exact (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num)).mp hint
  have hsq : tE ^ 2 * (∫⁻ z in Ω, ρ z) ^ 2 ≤ (∫⁻ z in Ω, (ρ z) ^ 2) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left' hle_tI 2
  have hmul : tE ^ 2 * (∫⁻ z in Ω, ρ z) ^ 2 ≤ tE ^ 2 * (volume Ω * ∫⁻ z in Ω, (ρ z) ^ 2) := by
    calc tE ^ 2 * (∫⁻ z in Ω, ρ z) ^ 2
        ≤ (∫⁻ z in Ω, (ρ z) ^ 2) ^ 2 := hsq
      _ = (∫⁻ z in Ω, (ρ z) ^ 2) * (∫⁻ z in Ω, (ρ z) ^ 2) := sq _
      _ = (tE ^ 2 * volume Ω) * (∫⁻ z in Ω, (ρ z) ^ 2) := by rw [← ht2V]
      _ = tE ^ 2 * (volume Ω * ∫⁻ z in Ω, (ρ z) ^ 2) := mul_assoc _ _ _
  exact (ENNReal.mul_le_mul_iff_right (pow_ne_zero 2 htE_ne0) (ENNReal.pow_ne_top htE_netop)).mp hmul

/-- `120°` rotation about the centroid `(-√3/6, 0)` of `leftTri`. -/
private noncomputable def rhR120 (z : ℂ) : ℂ :=
  let ω : ℂ := ⟨-(1 / 2), Real.sqrt 3 / 2⟩
  let c : ℂ := ⟨-(Real.sqrt 3 / 6), 0⟩
  ω * (z - c) + c

private lemma rhR120_mp : MeasurePreserving rhR120 volume volume := by
  let ω : ℂ := ⟨-(1 / 2), Real.sqrt 3 / 2⟩
  let c : ℂ := ⟨-(Real.sqrt 3 / 6), 0⟩
  have hω : ‖ω‖ = 1 := by
    rw [Complex.norm_def, Real.sqrt_eq_one]
    simp [ω, Complex.normSq_apply]; ring_nf; norm_num
  let rot : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toLinearEquiv :=
        { toFun := fun z => ω * z
          invFun := fun z => starRingEnd ℂ ω * z
          map_add' := fun x y => mul_add ω x y
          map_smul' := fun r x => by simp [Complex.real_smul]; ring
          left_inv := fun z => by
            have : starRingEnd ℂ ω * ω = 1 := by
              have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
              apply Complex.ext <;> simp [ω] <;> nlinarith
            dsimp only; rw [← mul_assoc, this, one_mul]
          right_inv := fun z => by
            have : ω * starRingEnd ℂ ω = 1 := by
              have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
              apply Complex.ext <;> simp [ω] <;> nlinarith
            dsimp only; rw [← mul_assoc, this, one_mul] }
      norm_map' := fun z => show ‖ω * z‖ = ‖z‖ by rw [norm_mul, hω, one_mul] }
  have h1 : MeasurePreserving (fun z : ℂ => z - c) volume volume :=
    measurePreserving_sub_right volume c
  have h2 : MeasurePreserving rot volume volume := rot.measurePreserving
  have h3 : MeasurePreserving (fun z : ℂ => z + c) volume volume :=
    measurePreserving_add_right volume c
  exact h3.comp (h2.comp h1)

private lemma rhR120_preimage_leftTri : rhR120 ⁻¹' leftTri = leftTri := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hchar : ∀ z : ℂ, z ∈ leftTri ↔
      z.re ≤ 0 ∧ -z.re - Real.sqrt 3 * z.im ≤ Real.sqrt 3 / 2 ∧
        -z.re + Real.sqrt 3 * z.im ≤ Real.sqrt 3 / 2 := by
    intro z
    simp only [leftTri, rhombus, Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · intro ⟨h1, h2⟩
      rw [abs_of_nonpos h2] at h1
      have h3 : -z.re + Real.sqrt 3 * |z.im| ≤ Real.sqrt 3 / 2 := by
        have := mul_le_mul_of_nonneg_left h1 hs.le
        have hdiv : Real.sqrt 3 * (-z.re / Real.sqrt 3) = -z.re := mul_div_cancel₀ (-z.re) hs.ne'
        nlinarith
      exact ⟨h2, by nlinarith [neg_le_abs z.im], by nlinarith [le_abs_self z.im]⟩
    · intro ⟨h0, h1, h2⟩
      refine ⟨?_, h0⟩
      rw [abs_of_nonpos h0]
      have habs : Real.sqrt 3 * |z.im| ≤ Real.sqrt 3 / 2 + z.re := by
        rcases le_or_gt 0 z.im with h | h
        · rw [abs_of_nonneg h]; linarith
        · rw [abs_of_neg h]; linarith
      have hdiv : -z.re / Real.sqrt 3 + |z.im| ≤ 1 / 2 := by
        have := (div_le_iff₀ hs).mpr (show -z.re + Real.sqrt 3 * |z.im| ≤ (1 / 2) * Real.sqrt 3 by linarith)
        have heq : (-z.re + Real.sqrt 3 * |z.im|) / Real.sqrt 3 = -z.re / Real.sqrt 3 + |z.im| := by
          rw [add_div, mul_div_cancel_left₀ _ hs.ne']
        linarith
      exact hdiv
  ext z
  rw [Set.mem_preimage, hchar, hchar]
  have hre : (rhR120 z).re = -(1 / 2) * z.re - (Real.sqrt 3 / 2) * z.im - Real.sqrt 3 / 4 := by
    simp only [rhR120, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im]; ring
  have him : (rhR120 z).im = (Real.sqrt 3 / 2) * z.re - (1 / 2) * z.im + 1 / 4 := by
    simp only [rhR120, Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.sub_im]
    nlinarith [hsq]
  rw [hre, him]
  constructor
  · intro ⟨a, b, c⟩
    refine ⟨by nlinarith [hsq], by nlinarith [hsq], by nlinarith [hsq]⟩
  · intro ⟨a, b, c⟩
    refine ⟨by nlinarith [hsq], by nlinarith [hsq], by nlinarith [hsq]⟩

/-- Boundary-sweep upper bound on the `60°`-`120°` rhombus: `ℓ_ρ(H) ≤ 2 ∫_R ρ dA`. -/
lemma rhombus_familyLength_le_two_integral (ρ : ℂ → ENNReal) (hρ : Measurable ρ) :
    familyLength rhombus rhombusSide ρ ≤ 2 * ∫⁻ z in rhombus, ρ z := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  let u0 : ℝ → ℂ := fun t => ⟨0, t - 1 / 2⟩
  let u1 : ℝ → ℂ := fun t => ⟨-(Real.sqrt 3 / 2) * t, (t - 1) / 2⟩
  let u2 : ℝ → ℂ := fun t => ⟨-(Real.sqrt 3 / 2) * t, (1 - t) / 2⟩
  have hu0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, u0 t ∈ leftTri := fun t ht => by
    refine ⟨?_, le_rfl⟩
    simp only [rhombus, Set.mem_ofPred_eq, u0, abs_zero, zero_div, zero_add]
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hu1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, u1 t ∈ leftTri := fun t ht => by
    refine ⟨?_, show -(Real.sqrt 3 / 2) * t ≤ 0 by nlinarith [ht.1]⟩
    simp only [rhombus, Set.mem_ofPred_eq, u1]
    rw [abs_of_nonpos (by nlinarith [ht.1]), abs_of_nonpos (by linarith [ht.2])]
    field_simp [hs.ne']; nlinarith [hsq]
  have hu2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, u2 t ∈ leftTri := fun t ht => by
    refine ⟨?_, show -(Real.sqrt 3 / 2) * t ≤ 0 by nlinarith [ht.1]⟩
    simp only [rhombus, Set.mem_ofPred_eq, u2]
    rw [abs_of_nonpos (by nlinarith [ht.1]), abs_of_nonneg (by linarith [ht.2])]
    field_simp [hs.ne']; nlinarith [hsq]
  -- Decompose `hGraphLength ρ (rhombusHGraph u hu)` into 6 directional segments:
  -- 3 in `leftTri` (`horiz`, `-n1`, `-n2`) + 3 in `rightTri` (mirror via `reflX`)
  let reflX : ℂ → ℂ := fun z => -(starRingEnd ℂ z)
  have hreflX_mp : MeasurePreserving reflX volume volume :=
    (Measure.measurePreserving_neg volume).comp Complex.conjLIE.measurePreserving
  have hreflX_apply : ∀ z : ℂ, reflX z = ⟨-z.re, z.im⟩ := fun z => by
    apply Complex.ext <;> simp [reflX]
  have hreflX_left : reflX ⁻¹' rightTri = leftTri := by
    ext z; simp [reflX, rightTri, leftTri, rhombus, abs_neg]
  have hlen_decomp : ∀ (u : ℂ) (hu : u ∈ leftTri),
      let d1 : ℝ := (u.re + Real.sqrt 3 * u.im) / 2 + Real.sqrt 3 / 4
      let d2 : ℝ := (u.re - Real.sqrt 3 * u.im) / 2 + Real.sqrt 3 / 4
      hGraphLength ρ (rhombusHGraph u hu) =
        (∫⁻ s in Set.Ioo (0 : ℝ) (-u.re), ρ (u + (s : ℂ))) +
        (∫⁻ s in Set.Ioo (0 : ℝ) d1, ρ (u - s • rhN1)) +
        (∫⁻ s in Set.Ioo (0 : ℝ) d2, ρ (u - s • rhN2)) +
        (∫⁻ s in Set.Ioo (0 : ℝ) (-u.re), ρ (reflX (u + (s : ℂ)))) +
        (∫⁻ s in Set.Ioo (0 : ℝ) d1, ρ (reflX (u - s • rhN1))) +
        (∫⁻ s in Set.Ioo (0 : ℝ) d2, ρ (reflX (u - s • rhN2))) := by
    intro u hu d1 d2
    have hu_re : u.re ≤ 0 := hu.2
    have hu_rh : |u.re| / Real.sqrt 3 + |u.im| ≤ 1 / 2 := hu.1
    rw [abs_of_nonpos hu_re] at hu_rh
    have hmul : -u.re + Real.sqrt 3 * |u.im| ≤ Real.sqrt 3 / 2 := by
      have := mul_le_mul_of_nonneg_left hu_rh hs.le
      have hdiv : Real.sqrt 3 * (-u.re / Real.sqrt 3) = -u.re := mul_div_cancel₀ (-u.re) hs.ne'
      nlinarith
    have hd1 : 0 ≤ d1 := by dsimp only [d1]; nlinarith [neg_le_abs u.im]
    have hd2 : 0 ≤ d2 := by dsimp only [d2]; nlinarith [le_abs_self u.im]
    unfold hGraphLength rhombusHGraph
    dsimp only
    -- `e0`: segment from `u` to `⟨-u.re, u.im⟩ = u + (-2 * u.re) • 1`
    have he0_eq : (⟨-u.re, u.im⟩ : ℂ) = u + (-2 * u.re) • (1 : ℂ) := by
      apply Complex.ext <;> simp [Complex.real_smul]; ring
    have hv_rh : (⟨-u.re, u.im⟩ : ℂ) ∈ rhombus := by simpa [rhombus, abs_neg] using hu.1
    have he0 : curveLength ρ (lineSegment rhombus_convex hu.1 hv_rh) =
        (∫⁻ s in Set.Ioo (0 : ℝ) (-u.re), ρ (u + (s : ℂ))) +
        (∫⁻ s in Set.Ioo (0 : ℝ) (-u.re), ρ (reflX (u + (s : ℂ)))) := by
      have h0 := curveLength_lineSegment_arclength rhombus_convex (by linarith : 0 ≤ -2 * u.re)
        (by simp : ‖(1 : ℂ)‖ = 1) hu.1 (he0_eq ▸ hv_rh) hρ
      have hrew : curveLength ρ (lineSegment rhombus_convex hu.1 hv_rh) =
          ∫⁻ s in Set.Ioo (0 : ℝ) (-2 * u.re), ρ (u + (s : ℂ)) := by
        simpa [curveLength_lineSegment, he0_eq, Complex.real_smul] using h0
      rw [hrew]
      -- Split `Ioo 0 (-2 * u.re)` at `-u.re`
      rcases eq_or_lt_of_le hu_re with h0' | hlt
      · simp [h0']
      · have hunion : Set.Ioo (0 : ℝ) (-u.re) ∪ Set.Ico (-u.re) (-2 * u.re) = Set.Ioo (0 : ℝ) (-2 * u.re) :=
          Set.Ioo_union_Ico_eq_Ioo (by linarith) (by linarith)
        rw [← hunion, lintegral_union measurableSet_Ico
          (Set.disjoint_left.mpr fun s h1 h2 => by linarith [h1.2, h2.1]),
          setLIntegral_congr Ioo_ae_eq_Ico.symm]
        congr 1
        have hsub := MeasureTheory.lintegral_sub_left_eq_self (μ := (volume : Measure ℝ))
          ((Set.Ioo (-u.re) (-2 * u.re)).indicator (fun s => ρ (u + (s : ℂ)))) (-2 * u.re)
        have hind : ∀ s : ℝ,
            (Set.Ioo (-u.re) (-2 * u.re)).indicator (fun s => ρ (u + (s : ℂ))) (-2 * u.re - s) =
            (Set.Ioo (0 : ℝ) (-u.re)).indicator (fun s => ρ (reflX (u + (s : ℂ)))) s := by
          intro s
          have hpt : u + ((-2 * u.re - s : ℝ) : ℂ) = reflX (u + (s : ℂ)) := by
            rw [hreflX_apply]; apply Complex.ext <;> simp; ring
          by_cases hs' : s ∈ Set.Ioo (0 : ℝ) (-u.re)
          · have hs2 : -2 * u.re - s ∈ Set.Ioo (-u.re) (-2 * u.re) := ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
            rw [Set.indicator_of_mem hs2, Set.indicator_of_mem hs', hpt]
          · have hs2 : -2 * u.re - s ∉ Set.Ioo (-u.re) (-2 * u.re) := by
              intro h; apply hs'; exact ⟨by linarith [h.2], by linarith [h.1]⟩
            rw [Set.indicator_of_notMem hs2, Set.indicator_of_notMem hs']
        simp_rw [hind] at hsub
        rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo, ← hsub]
    have hpt3 : ∀ s : ℝ, (⟨-u.re, u.im⟩ : ℂ) + s • rhN1 = reflX (u - s • rhN2) := fun s => by
      rw [hreflX_apply]; apply Complex.ext <;> simp [rhN1, rhN2, Complex.real_smul] <;> ring
    have hpt4 : ∀ s : ℝ, (⟨-u.re, u.im⟩ : ℂ) + s • rhN2 = reflX (u - s • rhN1) := fun s => by
      rw [hreflX_apply]; apply Complex.ext <;> simp [rhN1, rhN2, Complex.real_smul] <;> ring
    rw [he0,
      curveLength_lineSegment_arclength_rev rhombus_convex hd1 rhN1_norm _ hu.1 hρ,
      curveLength_lineSegment_arclength_rev rhombus_convex hd2 rhN2_norm _ hu.1 hρ,
      curveLength_lineSegment_arclength rhombus_convex hd2 rhN1_norm _ _ hρ,
      curveLength_lineSegment_arclength rhombus_convex hd1 rhN2_norm _ _ hρ]
    simp_rw [hpt3, hpt4]
    ring
  let u0' : ℝ → HGraph rhombus rhombusSide := fun t =>
    if ht : t ∈ Set.Ioo (0 : ℝ) 1 then rhombusHGraph (u0 t) (hu0 t ht)
    else rhombusHGraph (u0 (1 / 2)) (hu0 (1 / 2) (by norm_num))
  let u1' : ℝ → HGraph rhombus rhombusSide := fun t =>
    if ht : t ∈ Set.Ioo (0 : ℝ) 1 then rhombusHGraph (u1 t) (hu1 t ht)
    else rhombusHGraph (u1 (1 / 2)) (hu1 (1 / 2) (by norm_num))
  let u2' : ℝ → HGraph rhombus rhombusSide := fun t =>
    if ht : t ∈ Set.Ioo (0 : ℝ) 1 then rhombusHGraph (u2 t) (hu2 t ht)
    else rhombusHGraph (u2 (1 / 2)) (hu2 (1 / 2) (by norm_num))
  have hlow : 3 * familyLength rhombus rhombusSide ρ ≤
      (∫⁻ t in Set.Ioo (0 : ℝ) 1, hGraphLength ρ (u0' t)) +
      (∫⁻ t in Set.Ioo (0 : ℝ) 1, hGraphLength ρ (u1' t)) +
      (∫⁻ t in Set.Ioo (0 : ℝ) 1, hGraphLength ρ (u2' t)) := by
    have hIoo1 : volume (Set.Ioo (0 : ℝ) 1) = 1 := by simp [Real.volume_Ioo]
    have hle_each : ∀ (f : ℝ → HGraph rhombus rhombusSide),
        familyLength rhombus rhombusSide ρ ≤ ∫⁻ t in Set.Ioo (0 : ℝ) 1, hGraphLength ρ (f t) := fun f => by
      calc familyLength rhombus rhombusSide ρ
          = ∫⁻ _ in Set.Ioo (0 : ℝ) 1, familyLength rhombus rhombusSide ρ := by
              rw [setLIntegral_const, hIoo1, mul_one]
        _ ≤ ∫⁻ t in Set.Ioo (0 : ℝ) 1, hGraphLength ρ (f t) :=
              lintegral_mono fun t => iInf_le _ (f t)
    calc 3 * familyLength rhombus rhombusSide ρ
        = familyLength rhombus rhombusSide ρ + familyLength rhombus rhombusSide ρ +
            familyLength rhombus rhombusSide ρ := by ring
      _ ≤ _ := add_le_add (add_le_add (hle_each _) (hle_each _)) (hle_each _)
  -- Helper: sum of the 3 directional sweeps over `u0, u1, u2` for any measurable `g : ℂ → ENNReal` is `≤ 6 * ∫_{leftTri} g`
  have htrip_le : ∀ (g : ℂ → ENNReal), Measurable g →
      (∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ((∫⁻ s in Set.Ioo (0 : ℝ) (-(u0 t).re), g (u0 t + (s : ℂ))) +
         (∫⁻ s in Set.Ioo (0 : ℝ) (((u0 t).re + Real.sqrt 3 * (u0 t).im) / 2 + Real.sqrt 3 / 4), g (u0 t - s • rhN1)) +
         (∫⁻ s in Set.Ioo (0 : ℝ) (((u0 t).re - Real.sqrt 3 * (u0 t).im) / 2 + Real.sqrt 3 / 4), g (u0 t - s • rhN2)))) +
      (∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ((∫⁻ s in Set.Ioo (0 : ℝ) (-(u1 t).re), g (u1 t + (s : ℂ))) +
         (∫⁻ s in Set.Ioo (0 : ℝ) (((u1 t).re + Real.sqrt 3 * (u1 t).im) / 2 + Real.sqrt 3 / 4), g (u1 t - s • rhN1)) +
         (∫⁻ s in Set.Ioo (0 : ℝ) (((u1 t).re - Real.sqrt 3 * (u1 t).im) / 2 + Real.sqrt 3 / 4), g (u1 t - s • rhN2)))) +
      (∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ((∫⁻ s in Set.Ioo (0 : ℝ) (-(u2 t).re), g (u2 t + (s : ℂ))) +
         (∫⁻ s in Set.Ioo (0 : ℝ) (((u2 t).re + Real.sqrt 3 * (u2 t).im) / 2 + Real.sqrt 3 / 4), g (u2 t - s • rhN1)) +
         (∫⁻ s in Set.Ioo (0 : ℝ) (((u2 t).re - Real.sqrt 3 * (u2 t).im) / 2 + Real.sqrt 3 / 4), g (u2 t - s • rhN2)))) ≤
      6 * ∫⁻ z in leftTri, g z := by
    intro g hg
    -- Simplify the upper limits for `u0, u1, u2`
    have hu0_re : ∀ t, -(u0 t).re = 0 := fun _ => by simp [u0]
    have hu0_d1 : ∀ t, ((u0 t).re + Real.sqrt 3 * (u0 t).im) / 2 + Real.sqrt 3 / 4 = Real.sqrt 3 / 2 * t := fun t => by
      simp [u0]; ring
    have hu0_d2 : ∀ t, ((u0 t).re - Real.sqrt 3 * (u0 t).im) / 2 + Real.sqrt 3 / 4 = Real.sqrt 3 / 2 * (1 - t) := fun t => by
      simp [u0]; ring
    have hu1_re : ∀ t, -(u1 t).re = Real.sqrt 3 / 2 * t := fun t => by simp [u1]
    have hu1_d1 : ∀ t, ((u1 t).re + Real.sqrt 3 * (u1 t).im) / 2 + Real.sqrt 3 / 4 = 0 := fun t => by
      simp [u1]; ring
    have hu1_d2 : ∀ t, ((u1 t).re - Real.sqrt 3 * (u1 t).im) / 2 + Real.sqrt 3 / 4 = Real.sqrt 3 / 2 * (1 - t) := fun t => by
      simp [u1]; ring
    have hu2_re : ∀ t, -(u2 t).re = Real.sqrt 3 / 2 * t := fun t => by simp [u2]
    have hu2_d1 : ∀ t, ((u2 t).re + Real.sqrt 3 * (u2 t).im) / 2 + Real.sqrt 3 / 4 = Real.sqrt 3 / 2 * (1 - t) := fun t => by
      simp [u2]; ring
    have hu2_d2 : ∀ t, ((u2 t).re - Real.sqrt 3 * (u2 t).im) / 2 + Real.sqrt 3 / 4 = 0 := fun t => by
      simp [u2]; ring
    simp_rw [hu0_re, hu0_d1, hu0_d2, hu1_re, hu1_d1, hu1_d2, hu2_re, hu2_d1, hu2_d2]
    simp only [Set.Ioo_self, Measure.restrict_empty, lintegral_zero_measure, zero_add, add_zero]
    -- Split each `lintegral` of a sum into sum of `lintegral`s using `lintegral_add_left'` (or `lintegral_add_left`)
    have hsplit_sum : ∀ (f1 f2 : ℝ → ENNReal), AEMeasurable f1 (volume.restrict (Set.Ioo 0 1)) →
        (∫⁻ t in Set.Ioo (0 : ℝ) 1, (f1 t + f2 t)) =
          (∫⁻ t in Set.Ioo (0 : ℝ) 1, f1 t) + ∫⁻ t in Set.Ioo (0 : ℝ) 1, f2 t :=
      fun f1 f2 hf1 => lintegral_add_left' hf1 f2
    have hmeas_int : ∀ (a b : ℂ) (dir : ℂ) (c0 c1 : ℝ),
        AEMeasurable (fun t : ℝ => ∫⁻ s in Set.Ioo (0 : ℝ) (c0 + c1 * t), g (a + t • b + s • dir))
          (volume.restrict (Set.Ioo 0 1)) := by
      intro a b dir c0 c1
      have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < c0 + c1 * p.1} :=
        (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd (by fun_prop))
      have hfun : Measurable (fun p : ℝ × ℝ => g (a + p.1 • b + p.2 • dir)) :=
        hg.comp (by fun_prop)
      have hm := (hfun.indicator hset).lintegral_prod_right' (ν := (volume : Measure ℝ))
      refine hm.aemeasurable.congr (ae_of_all _ fun t => ?_)
      dsimp only; rw [← lintegral_indicator measurableSet_Ioo]
      rfl
    -- Rewrite the 3 integrals of sums into 6 integrals, grouped by direction:
    have hm_u0_n1 : AEMeasurable
        (fun t : ℝ => ∫⁻ s in Set.Ioo (0 : ℝ) (Real.sqrt 3 / 2 * t), g (u0 t - s • rhN1))
        (volume.restrict (Set.Ioo 0 1)) := by
      refine (hmeas_int ⟨0, -(1/2)⟩ ⟨0, 1⟩ (-rhN1) 0 (Real.sqrt 3 / 2)).congr (ae_of_all _ fun t => ?_)
      dsimp only; rw [zero_add]; congr 1; ext s; congr 1
      apply Complex.ext <;> simp [u0, rhN1, Complex.real_smul] <;> ring
    have hm_u1_h : AEMeasurable
        (fun t : ℝ => ∫⁻ s in Set.Ioo (0 : ℝ) (Real.sqrt 3 / 2 * t), g (u1 t + (s : ℂ)))
        (volume.restrict (Set.Ioo 0 1)) := by
      refine (hmeas_int ⟨0, -(1/2)⟩ ⟨-(Real.sqrt 3 / 2), 1/2⟩ 1 0 (Real.sqrt 3 / 2)).congr (ae_of_all _ fun t => ?_)
      dsimp only; rw [zero_add]; congr 1; ext s; congr 1
      apply Complex.ext <;> simp [u1, Complex.real_smul] <;> ring
    have hm_u2_h : AEMeasurable
        (fun t : ℝ => ∫⁻ s in Set.Ioo (0 : ℝ) (Real.sqrt 3 / 2 * t), g (u2 t + (s : ℂ)))
        (volume.restrict (Set.Ioo 0 1)) := by
      refine (hmeas_int ⟨0, 1/2⟩ ⟨-(Real.sqrt 3 / 2), -(1/2)⟩ 1 0 (Real.sqrt 3 / 2)).congr (ae_of_all _ fun t => ?_)
      dsimp only; rw [zero_add]; congr 1; ext s; congr 1
      apply Complex.ext <;> simp [u2, Complex.real_smul] <;> ring
    rw [lintegral_add_left' hm_u0_n1 _, lintegral_add_left' hm_u1_h _, lintegral_add_left' hm_u2_h _]
    -- Direction 0 (horizontal): `horizSweep_leftTri_le g hg`
    have hdir0 :
        (∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ s in Set.Ioo (0 : ℝ) (Real.sqrt 3 / 2 * t), g (u1 t + (s : ℂ))) +
        (∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ s in Set.Ioo (0 : ℝ) (Real.sqrt 3 / 2 * t), g (u2 t + (s : ℂ))) ≤
        2 * ∫⁻ z in leftTri, g z := horizSweep_leftTri_le g hg
    have hR120_cube : ∀ z : ℂ, rhR120 (rhR120 (rhR120 z)) = z := by
      intro z
      let ω : ℂ := ⟨-(1 / 2), Real.sqrt 3 / 2⟩
      let c : ℂ := ⟨-(Real.sqrt 3 / 6), 0⟩
      have hω3 : ω * (ω * ω) = 1 := by
        apply Complex.ext <;> simp [ω] <;> nlinarith [hsq]
      change ω * ((ω * ((ω * (z - c) + c) - c) + c) - c) + c = z
      simp only [add_sub_cancel_right]
      calc ω * (ω * (ω * (z - c))) + c
          = (ω * (ω * ω)) * (z - c) + c := by ring
        _ = 1 * (z - c) + c := by rw [hω3]
        _ = z := by ring
    have hR120_u1 : ∀ t s : ℝ, rhR120 (⟨-(Real.sqrt 3 / 2) * t, (t - 1) / 2⟩ + (s : ℂ)) =
        u0 (1 - t) - s • rhN2 := fun t s => by
      have hsq2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      apply Complex.ext <;> simp [rhR120, u0, rhN2, Complex.real_smul] <;>
        (ring_nf; try rw [hsq2]; ring)
    have hR120_u2 : ∀ t s : ℝ, rhR120 (⟨-(Real.sqrt 3 / 2) * t, (1 - t) / 2⟩ + (s : ℂ)) =
        u1 (1 - t) - s • rhN2 := fun t s => by
      have hsq2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      apply Complex.ext <;> simp [rhR120, u1, rhN2, Complex.real_smul] <;>
        (ring_nf; try rw [hsq2]; ring)
    have hflip : ∀ (F : ℝ → ENNReal),
        (∫⁻ t in Set.Ioo (0 : ℝ) 1, F (1 - t)) = ∫⁻ t in Set.Ioo (0 : ℝ) 1, F t := fun F => by
      have hs1 := MeasureTheory.lintegral_sub_left_eq_self (μ := (volume : Measure ℝ))
        ((Set.Ioo (0 : ℝ) 1).indicator F) 1
      have hind : ∀ t : ℝ, (Set.Ioo (0 : ℝ) 1).indicator F (1 - t) =
          (Set.Ioo (0 : ℝ) 1).indicator (fun t => F (1 - t)) t := by
        intro t; by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
        · have h1t : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
          simp [ht, h1t]
        · have h1t : 1 - t ∉ Set.Ioo (0 : ℝ) 1 := fun h => ht ⟨by linarith [h.2], by linarith [h.1]⟩
          simp [ht, h1t]
      simp_rw [hind] at hs1
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo, hs1]
    have hdir2 :
        (∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ s in Set.Ioo (0 : ℝ) (Real.sqrt 3 / 2 * (1 - t)), g (u0 t - s • rhN2)) +
        (∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ s in Set.Ioo (0 : ℝ) (Real.sqrt 3 / 2 * (1 - t)), g (u1 t - s • rhN2)) ≤
        2 * ∫⁻ z in leftTri, g z := by
      have hsw := horizSweep_leftTri_le (g ∘ rhR120) (hg.comp (by unfold rhR120; fun_prop))
      simp only [Function.comp_apply, hR120_u1, hR120_u2] at hsw
      have hmp_int : ∫⁻ z in leftTri, g (rhR120 z) = ∫⁻ z in leftTri, g z := by
        have hcont : Continuous rhR120 := by unfold rhR120; fun_prop
        have := rhR120_mp.setLIntegral_comp_preimage_emb (f := g)
          (Homeomorph.mk ⟨rhR120, rhR120 ∘ rhR120, hR120_cube, hR120_cube⟩
            hcont (hcont.comp hcont)).measurableEmbedding leftTri
        rwa [rhR120_preimage_leftTri] at this
      rw [hmp_int] at hsw
      have hA := hflip (fun t => ∫⁻ s in Set.Ioo (0 : ℝ) (Real.sqrt 3 / 2 * (1 - t)), g (u0 t - s • rhN2))
      have hB := hflip (fun t => ∫⁻ s in Set.Ioo (0 : ℝ) (Real.sqrt 3 / 2 * (1 - t)), g (u1 t - s • rhN2))
      simp only [sub_sub_cancel] at hA hB
      rw [← hA, ← hB]
      exact hsw
    -- Direction 1 (`-n1`): apply `horizSweep_leftTri_le (g ∘ rhR120 ∘ rhR120)`!
    have hR240_u1 : ∀ t s : ℝ, rhR120 (rhR120 (⟨-(Real.sqrt 3 / 2) * t, (t - 1) / 2⟩ + (s : ℂ))) =
        u2 (1 - t) - s • rhN1 := fun t s => by
      rw [hR120_u1]
      have hsq2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      apply Complex.ext <;> simp [rhR120, u0, u2, rhN1, rhN2, Complex.real_smul] <;>
        (ring_nf; rw [hsq2]; ring)
    have hR240_u2 : ∀ t s : ℝ, rhR120 (rhR120 (⟨-(Real.sqrt 3 / 2) * t, (1 - t) / 2⟩ + (s : ℂ))) =
        u0 t - s • rhN1 := fun t s => by
      rw [hR120_u2]
      have hsq2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      apply Complex.ext <;> simp [rhR120, u1, u0, rhN1, rhN2, Complex.real_smul] <;>
        (ring_nf; rw [hsq2]; ring)
    have hdir1 :
        (∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ s in Set.Ioo (0 : ℝ) (Real.sqrt 3 / 2 * t), g (u0 t - s • rhN1)) +
        (∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ s in Set.Ioo (0 : ℝ) (Real.sqrt 3 / 2 * (1 - t)), g (u2 t - s • rhN1)) ≤
        2 * ∫⁻ z in leftTri, g z := by
      have hsw := horizSweep_leftTri_le (g ∘ rhR120 ∘ rhR120)
        (hg.comp ((by unfold rhR120; fun_prop : Measurable rhR120).comp (by unfold rhR120; fun_prop)))
      simp only [Function.comp_apply, hR240_u1, hR240_u2] at hsw
      have hmp_int : ∫⁻ z in leftTri, g (rhR120 (rhR120 z)) = ∫⁻ z in leftTri, g z := by
        have hmp2 := rhR120_mp.comp rhR120_mp
        have hpre2 : (rhR120 ∘ rhR120) ⁻¹' leftTri = leftTri := by
          rw [Set.preimage_comp, rhR120_preimage_leftTri, rhR120_preimage_leftTri]
        have hcont : Continuous rhR120 := by unfold rhR120; fun_prop
        have := hmp2.setLIntegral_comp_preimage_emb (f := g)
          (Homeomorph.mk ⟨rhR120 ∘ rhR120, rhR120, hR120_cube, hR120_cube⟩
            (hcont.comp hcont) hcont).measurableEmbedding leftTri
        rwa [hpre2] at this
      rw [hmp_int] at hsw
      have hA := hflip (fun t => ∫⁻ s in Set.Ioo (0 : ℝ) (Real.sqrt 3 / 2 * (1 - t)), g (u2 t - s • rhN1))
      simp only [sub_sub_cancel] at hA
      rw [add_comm, ← hA]
      exact hsw
    calc _ = ((∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ s in Set.Ioo (0 : ℝ) (Real.sqrt 3 / 2 * t), g (u1 t + (s : ℂ))) +
              (∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ s in Set.Ioo (0 : ℝ) (Real.sqrt 3 / 2 * t), g (u2 t + (s : ℂ)))) +
             ((∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ s in Set.Ioo (0 : ℝ) (Real.sqrt 3 / 2 * t), g (u0 t - s • rhN1)) +
              (∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ s in Set.Ioo (0 : ℝ) (Real.sqrt 3 / 2 * (1 - t)), g (u2 t - s • rhN1))) +
             ((∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ s in Set.Ioo (0 : ℝ) (Real.sqrt 3 / 2 * (1 - t)), g (u0 t - s • rhN2)) +
              (∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ s in Set.Ioo (0 : ℝ) (Real.sqrt 3 / 2 * (1 - t)), g (u1 t - s • rhN2))) := by
              ring
      _ ≤ (2 * ∫⁻ z in leftTri, g z) + (2 * ∫⁻ z in leftTri, g z) + (2 * ∫⁻ z in leftTri, g z) :=
            add_le_add (add_le_add hdir0 hdir1) hdir2
      _ = 6 * ∫⁻ z in leftTri, g z := by ring
  -- Apply `htrip_le` to `ρ` and `ρ ∘ reflX`!
  have hcomb :
      (∫⁻ t in Set.Ioo (0 : ℝ) 1, hGraphLength ρ (u0' t)) +
      (∫⁻ t in Set.Ioo (0 : ℝ) 1, hGraphLength ρ (u1' t)) +
      (∫⁻ t in Set.Ioo (0 : ℝ) 1, hGraphLength ρ (u2' t)) ≤
      (6 * ∫⁻ z in leftTri, ρ z) + (6 * ∫⁻ z in leftTri, ρ (reflX z)) := by
    have hcongr : ∀ (u : ℝ → ℂ) (hu_meas : Measurable u)
        (hu : ∀ t ∈ Set.Ioo (0 : ℝ) 1, u t ∈ leftTri)
        (u' : ℝ → HGraph rhombus rhombusSide)
        (hu' : ∀ t (ht : t ∈ Set.Ioo (0 : ℝ) 1), u' t = rhombusHGraph (u t) (hu t ht)),
        (∫⁻ t in Set.Ioo (0 : ℝ) 1, hGraphLength ρ (u' t)) =
        (∫⁻ t in Set.Ioo (0 : ℝ) 1,
          ((∫⁻ s in Set.Ioo (0 : ℝ) (-(u t).re), ρ (u t + (s : ℂ))) +
           (∫⁻ s in Set.Ioo (0 : ℝ) (((u t).re + Real.sqrt 3 * (u t).im) / 2 + Real.sqrt 3 / 4), ρ (u t - s • rhN1)) +
           (∫⁻ s in Set.Ioo (0 : ℝ) (((u t).re - Real.sqrt 3 * (u t).im) / 2 + Real.sqrt 3 / 4), ρ (u t - s • rhN2)))) +
        (∫⁻ t in Set.Ioo (0 : ℝ) 1,
          ((∫⁻ s in Set.Ioo (0 : ℝ) (-(u t).re), ρ (reflX (u t + (s : ℂ)))) +
           (∫⁻ s in Set.Ioo (0 : ℝ) (((u t).re + Real.sqrt 3 * (u t).im) / 2 + Real.sqrt 3 / 4), ρ (reflX (u t - s • rhN1))) +
           (∫⁻ s in Set.Ioo (0 : ℝ) (((u t).re - Real.sqrt 3 * (u t).im) / 2 + Real.sqrt 3 / 4), ρ (reflX (u t - s • rhN2))))) := by
      intro u hu_meas hu u' hu'
      have hrew : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          hGraphLength ρ (u' t) =
          ((∫⁻ s in Set.Ioo (0 : ℝ) (-(u t).re), ρ (u t + (s : ℂ))) +
           (∫⁻ s in Set.Ioo (0 : ℝ) (((u t).re + Real.sqrt 3 * (u t).im) / 2 + Real.sqrt 3 / 4), ρ (u t - s • rhN1)) +
           (∫⁻ s in Set.Ioo (0 : ℝ) (((u t).re - Real.sqrt 3 * (u t).im) / 2 + Real.sqrt 3 / 4), ρ (u t - s • rhN2))) +
          ((∫⁻ s in Set.Ioo (0 : ℝ) (-(u t).re), ρ (reflX (u t + (s : ℂ)))) +
           (∫⁻ s in Set.Ioo (0 : ℝ) (((u t).re + Real.sqrt 3 * (u t).im) / 2 + Real.sqrt 3 / 4), ρ (reflX (u t - s • rhN1))) +
           (∫⁻ s in Set.Ioo (0 : ℝ) (((u t).re - Real.sqrt 3 * (u t).im) / 2 + Real.sqrt 3 / 4), ρ (reflX (u t - s • rhN2)))) := by
        intro t ht
        rw [hu' t ht, hlen_decomp (u t) (hu t ht)]
        ring
      rw [setLIntegral_congr_fun measurableSet_Ioo hrew]
      have hmeas_seg : ∀ (L : ℝ → ℝ) (dir : ℂ), Measurable L →
          Measurable (fun t : ℝ => ∫⁻ s in Set.Ioo (0 : ℝ) (L t), ρ (u t + s • dir)) := by
        intro L dir hL
        have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < L p.1} :=
          (measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_lt measurable_snd (hL.comp measurable_fst))
        have hfun : Measurable (fun p : ℝ × ℝ => ρ (u p.1 + p.2 • dir)) :=
          hρ.comp ((hu_meas.comp measurable_fst).add (measurable_snd.smul_const dir))
        have hm := (hfun.indicator hset).lintegral_prod_right' (ν := (volume : Measure ℝ))
        have heq : (fun t : ℝ => ∫⁻ s in Set.Ioo (0 : ℝ) (L t), ρ (u t + s • dir)) =
            (fun x : ℝ => ∫⁻ y : ℝ, {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < L p.1}.indicator
              (fun p : ℝ × ℝ => ρ (u p.1 + p.2 • dir)) (x, y)) := by
          ext t; rw [← lintegral_indicator measurableSet_Ioo]
          rfl
        exact heq ▸ hm
      have hm1 : Measurable (fun t : ℝ => ∫⁻ s in Set.Ioo (0 : ℝ) (-(u t).re), ρ (u t + (s : ℂ))) := by
        convert hmeas_seg (fun t => -(u t).re) 1 ((Complex.measurable_re.comp hu_meas).neg) using 1
        ext t; congr 1; ext s; simp [Complex.real_smul]
      have hm2 : Measurable (fun t : ℝ =>
          ∫⁻ s in Set.Ioo (0 : ℝ) (((u t).re + Real.sqrt 3 * (u t).im) / 2 + Real.sqrt 3 / 4), ρ (u t - s • rhN1)) := by
        convert hmeas_seg (fun t => ((u t).re + Real.sqrt 3 * (u t).im) / 2 + Real.sqrt 3 / 4) (-rhN1)
          (by fun_prop) using 1
        ext t; congr 1; ext s; congr 1; simp [sub_eq_add_neg]
      have hm3 : Measurable (fun t : ℝ =>
          ∫⁻ s in Set.Ioo (0 : ℝ) (((u t).re - Real.sqrt 3 * (u t).im) / 2 + Real.sqrt 3 / 4), ρ (u t - s • rhN2)) := by
        convert hmeas_seg (fun t => ((u t).re - Real.sqrt 3 * (u t).im) / 2 + Real.sqrt 3 / 4) (-rhN2)
          (by fun_prop) using 1
        ext t; congr 1; ext s; congr 1; simp [sub_eq_add_neg]
      exact lintegral_add_left ((hm1.add hm2).add hm3) _
    have hu0_m : Measurable u0 := by
      have : u0 = fun t => Complex.measurableEquivRealProd.symm (0, t - 1 / 2) := by
        ext t <;> simp [u0, Complex.measurableEquivRealProd_symm_apply]
      rw [this]; exact Complex.measurableEquivRealProd.symm.measurable.comp (measurable_const.prodMk (by fun_prop))
    have hu1_m : Measurable u1 := by
      have : u1 = fun t => Complex.measurableEquivRealProd.symm (-(Real.sqrt 3 / 2) * t, (t - 1) / 2) := by
        ext t <;> simp [u1, Complex.measurableEquivRealProd_symm_apply]
      rw [this]
      exact Complex.measurableEquivRealProd.symm.measurable.comp
        ((show Measurable (fun t : ℝ => -(Real.sqrt 3 / 2) * t) by fun_prop).prodMk
         (show Measurable (fun t : ℝ => (t - 1) / 2) by fun_prop))
    have hu2_m : Measurable u2 := by
      have : u2 = fun t => Complex.measurableEquivRealProd.symm (-(Real.sqrt 3 / 2) * t, (1 - t) / 2) := by
        ext t <;> simp [u2, Complex.measurableEquivRealProd_symm_apply]
      rw [this]
      exact Complex.measurableEquivRealProd.symm.measurable.comp
        ((show Measurable (fun t : ℝ => -(Real.sqrt 3 / 2) * t) by fun_prop).prodMk
         (show Measurable (fun t : ℝ => (1 - t) / 2) by fun_prop))
    rw [hcongr u0 hu0_m hu0 u0' (fun t ht => dif_pos ht),
        hcongr u1 hu1_m hu1 u1' (fun t ht => dif_pos ht),
        hcongr u2 hu2_m hu2 u2' (fun t ht => dif_pos ht)]
    have hL := htrip_le ρ hρ
    have hR := htrip_le (ρ ∘ reflX) (hρ.comp (by unfold reflX; fun_prop))
    simp only [Function.comp_apply] at hR
    calc _ = ((∫⁻ t in Set.Ioo (0 : ℝ) 1,
                ((∫⁻ s in Set.Ioo (0 : ℝ) (-(u0 t).re), ρ (u0 t + (s : ℂ))) +
                 (∫⁻ s in Set.Ioo (0 : ℝ) (((u0 t).re + Real.sqrt 3 * (u0 t).im) / 2 + Real.sqrt 3 / 4), ρ (u0 t - s • rhN1)) +
                 (∫⁻ s in Set.Ioo (0 : ℝ) (((u0 t).re - Real.sqrt 3 * (u0 t).im) / 2 + Real.sqrt 3 / 4), ρ (u0 t - s • rhN2)))) +
              (∫⁻ t in Set.Ioo (0 : ℝ) 1,
                ((∫⁻ s in Set.Ioo (0 : ℝ) (-(u1 t).re), ρ (u1 t + (s : ℂ))) +
                 (∫⁻ s in Set.Ioo (0 : ℝ) (((u1 t).re + Real.sqrt 3 * (u1 t).im) / 2 + Real.sqrt 3 / 4), ρ (u1 t - s • rhN1)) +
                 (∫⁻ s in Set.Ioo (0 : ℝ) (((u1 t).re - Real.sqrt 3 * (u1 t).im) / 2 + Real.sqrt 3 / 4), ρ (u1 t - s • rhN2)))) +
              (∫⁻ t in Set.Ioo (0 : ℝ) 1,
                ((∫⁻ s in Set.Ioo (0 : ℝ) (-(u2 t).re), ρ (u2 t + (s : ℂ))) +
                 (∫⁻ s in Set.Ioo (0 : ℝ) (((u2 t).re + Real.sqrt 3 * (u2 t).im) / 2 + Real.sqrt 3 / 4), ρ (u2 t - s • rhN1)) +
                 (∫⁻ s in Set.Ioo (0 : ℝ) (((u2 t).re - Real.sqrt 3 * (u2 t).im) / 2 + Real.sqrt 3 / 4), ρ (u2 t - s • rhN2))))) +
             ((∫⁻ t in Set.Ioo (0 : ℝ) 1,
                ((∫⁻ s in Set.Ioo (0 : ℝ) (-(u0 t).re), ρ (reflX (u0 t + (s : ℂ)))) +
                 (∫⁻ s in Set.Ioo (0 : ℝ) (((u0 t).re + Real.sqrt 3 * (u0 t).im) / 2 + Real.sqrt 3 / 4), ρ (reflX (u0 t - s • rhN1))) +
                 (∫⁻ s in Set.Ioo (0 : ℝ) (((u0 t).re - Real.sqrt 3 * (u0 t).im) / 2 + Real.sqrt 3 / 4), ρ (reflX (u0 t - s • rhN2))))) +
              (∫⁻ t in Set.Ioo (0 : ℝ) 1,
                ((∫⁻ s in Set.Ioo (0 : ℝ) (-(u1 t).re), ρ (reflX (u1 t + (s : ℂ)))) +
                 (∫⁻ s in Set.Ioo (0 : ℝ) (((u1 t).re + Real.sqrt 3 * (u1 t).im) / 2 + Real.sqrt 3 / 4), ρ (reflX (u1 t - s • rhN1))) +
                 (∫⁻ s in Set.Ioo (0 : ℝ) (((u1 t).re - Real.sqrt 3 * (u1 t).im) / 2 + Real.sqrt 3 / 4), ρ (reflX (u1 t - s • rhN2))))) +
              (∫⁻ t in Set.Ioo (0 : ℝ) 1,
                ((∫⁻ s in Set.Ioo (0 : ℝ) (-(u2 t).re), ρ (reflX (u2 t + (s : ℂ)))) +
                 (∫⁻ s in Set.Ioo (0 : ℝ) (((u2 t).re + Real.sqrt 3 * (u2 t).im) / 2 + Real.sqrt 3 / 4), ρ (reflX (u2 t - s • rhN1))) +
                 (∫⁻ s in Set.Ioo (0 : ℝ) (((u2 t).re - Real.sqrt 3 * (u2 t).im) / 2 + Real.sqrt 3 / 4), ρ (reflX (u2 t - s • rhN2)))))) := by
              ring
      _ ≤ (6 * ∫⁻ z in leftTri, ρ z) + (6 * ∫⁻ z in leftTri, ρ (reflX z)) := add_le_add hL hR
  -- `∫_{leftTri} ρ (reflX z) = ∫_{rightTri} ρ z`, and `leftTri ∪ rightTri = rhombus` with `volume (leftTri ∩ rightTri) = 0`!
  have hrefl_int : ∫⁻ z in leftTri, ρ (reflX z) = ∫⁻ z in rightTri, ρ z := by
    have hcont : Continuous reflX := by unfold reflX; fun_prop
    have := hreflX_mp.setLIntegral_comp_preimage_emb (f := ρ)
      (Homeomorph.mk ⟨reflX, reflX, fun z => by simp [reflX], fun z => by simp [reflX]⟩ hcont hcont).measurableEmbedding
      rightTri
    rwa [hreflX_left] at this
  have hsum_tri : (∫⁻ z in leftTri, ρ z) + (∫⁻ z in rightTri, ρ z) = ∫⁻ z in rhombus, ρ z := by
    have hline0 : volume {z : ℂ | z.re = 0} = 0 := by
      have hmp := Complex.volume_preserving_equiv_real_prod
      let L : Set (ℝ × ℝ) := {(0 : ℝ)} ×ˢ Set.univ
      have hpre : Complex.measurableEquivRealProd ⁻¹' L = {z : ℂ | z.re = 0} := by
        ext z; simp [L]
      rw [← hpre, hmp.measure_preimage (by exact (MeasurableSet.singleton 0 |>.prod MeasurableSet.univ).nullMeasurableSet)]
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      simp
    have hlt_ae : (leftTri : Set ℂ) =ᵐ[volume] {z ∈ rhombus | z.re < 0} := by
      apply Filter.EventuallyEq.symm
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun z hz => by
        simp only [Set.mem_diff, leftTri, Set.mem_ofPred_eq] at hz
        exact (hz.2 ⟨hz.1.1, hz.1.2.le⟩).elim) measure_empty,
        measure_mono_null (fun z hz => by
          simp only [Set.mem_diff, leftTri, Set.mem_ofPred_eq, not_and, not_lt] at hz
          exact le_antisymm hz.1.2 (hz.2 hz.1.1)) hline0⟩
    have hunion_eq : {z ∈ rhombus | z.re < 0} ∪ rightTri = rhombus := by
      ext z
      simp only [Set.mem_union, rightTri, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases lt_or_ge z.re 0 with hlt | hge
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, hge⟩
    rw [setLIntegral_congr hlt_ae, ← lintegral_union, hunion_eq]
    · exact rhombus_isClosed.measurableSet.inter (measurableSet_le measurable_const Complex.measurable_re)
    · exact Set.disjoint_left.mpr fun z h1 h2 => not_lt_of_ge h2.2 h1.2
  have h3le : 3 * familyLength rhombus rhombusSide ρ ≤ 6 * ∫⁻ z in rhombus, ρ z := by
    calc 3 * familyLength rhombus rhombusSide ρ
        ≤ (6 * ∫⁻ z in leftTri, ρ z) + (6 * ∫⁻ z in leftTri, ρ (reflX z)) := hlow.trans hcomb
      _ = 6 * ((∫⁻ z in leftTri, ρ z) + (∫⁻ z in rightTri, ρ z)) := by rw [hrefl_int, mul_add]
      _ = 6 * ∫⁻ z in rhombus, ρ z := by rw [hsum_tri]
  have h36 : (6 : ENNReal) = 3 * 2 := by norm_num
  rw [h36, mul_assoc] at h3le
  exact (ENNReal.mul_le_mul_iff_right (by norm_num : (3 : ENNReal) ≠ 0) (by norm_num)).mp h3le

/-- Part 2 of `OMA.S_mo_206298.main`: on the `60°`-`120°` rhombus, the constant metric `ρ ≡ 1`
realizes `extremalLength = 2√3`. -/
lemma rhombus_part2 :
    extremalLength rhombus rhombusSide = ENNReal.ofReal (2 * Real.sqrt 3) ∧
      (familyLength rhombus rhombusSide (fun _ => 1)) ^ 2 / metricArea rhombus (fun _ => 1) =
        extremalLength rhombus rhombusSide := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have harea1 : metricArea rhombus (fun _ => 1) = ENNReal.ofReal (Real.sqrt 3 / 2) := by
    simp [metricArea, volume_rhombus]
  have harea1_pos : 0 < metricArea rhombus (fun _ => 1) := by
    rw [harea1]; exact ENNReal.ofReal_pos.mpr (by positivity)
  have harea1_lt : metricArea rhombus (fun _ => 1) < ⊤ := by
    rw [harea1]; exact ENNReal.ofReal_lt_top
  have hval_ge : ENNReal.ofReal (2 * Real.sqrt 3) ≤
      (familyLength rhombus rhombusSide (fun _ => 1)) ^ 2 / metricArea rhombus (fun _ => 1) := by
    rw [harea1]
    have hsq : ENNReal.ofReal (Real.sqrt 3) ^ 2 ≤ (familyLength rhombus rhombusSide (fun _ => 1)) ^ 2 :=
      pow_le_pow_left' rhombus_familyLength_one_ge 2
    have hnum : ENNReal.ofReal (Real.sqrt 3) ^ 2 = ENNReal.ofReal 3 := by
      rw [← ENNReal.ofReal_pow hs.le, Real.sq_sqrt (by norm_num)]
    rw [hnum] at hsq
    calc ENNReal.ofReal (2 * Real.sqrt 3)
        = ENNReal.ofReal 3 / ENNReal.ofReal (Real.sqrt 3 / 2) := by
            rw [← ENNReal.ofReal_div_of_pos (by positivity)]
            congr 1
            have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
            field_simp [hs.ne']; nlinarith
      _ ≤ (familyLength rhombus rhombusSide (fun _ => 1)) ^ 2 / ENNReal.ofReal (Real.sqrt 3 / 2) :=
            ENNReal.div_le_div_right hsq _
  have hle_el : (familyLength rhombus rhombusSide (fun _ => 1)) ^ 2 / metricArea rhombus (fun _ => 1) ≤
      extremalLength rhombus rhombusSide := by
    unfold extremalLength
    exact le_iSup_of_le (fun _ => 1) (le_iSup_of_le measurable_const
      (le_iSup_of_le harea1_pos (le_iSup_of_le harea1_lt le_rfl)))
  have hel_le : extremalLength rhombus rhombusSide ≤ ENNReal.ofReal (2 * Real.sqrt 3) := by
    unfold extremalLength
    refine iSup_le fun ρ => iSup_le fun hρ => iSup_le fun hpos => iSup_le fun hlt => ?_
    have h1 : (familyLength rhombus rhombusSide ρ) ^ 2 ≤
        4 * (∫⁻ z in rhombus, ρ z) ^ 2 := by
      calc (familyLength rhombus rhombusSide ρ) ^ 2
          ≤ (2 * ∫⁻ z in rhombus, ρ z) ^ 2 :=
              pow_le_pow_left' (rhombus_familyLength_le_two_integral ρ hρ) 2
        _ = 4 * (∫⁻ z in rhombus, ρ z) ^ 2 := by rw [mul_pow]; norm_num
    have h2 : (∫⁻ z in rhombus, ρ z) ^ 2 ≤ volume rhombus * metricArea rhombus ρ :=
      lintegral_sq_le_volume_mul_metricArea hρ (by rw [volume_rhombus]; exact ENNReal.ofReal_ne_top)
    have h3 : (familyLength rhombus rhombusSide ρ) ^ 2 ≤
        ENNReal.ofReal (2 * Real.sqrt 3) * metricArea rhombus ρ := by
      calc (familyLength rhombus rhombusSide ρ) ^ 2
          ≤ 4 * (volume rhombus * metricArea rhombus ρ) := h1.trans (by gcongr)
        _ = (4 * volume rhombus) * metricArea rhombus ρ := (mul_assoc _ _ _).symm
        _ = ENNReal.ofReal (2 * Real.sqrt 3) * metricArea rhombus ρ := by
            rw [volume_rhombus]
            have h4 : (4 : ENNReal) = ENNReal.ofReal 4 := by norm_num
            rw [h4, ← ENNReal.ofReal_mul (by norm_num)]
            congr 2; ring
    exact ENNReal.div_le_of_le_mul h3
  have hel_eq : extremalLength rhombus rhombusSide = ENNReal.ofReal (2 * Real.sqrt 3) :=
    le_antisymm hel_le (hval_ge.trans hle_el)
  exact ⟨hel_eq, le_antisymm hle_el (hel_eq.symm ▸ hval_ge)⟩

/-! ### Section 3: Hilbert space projection, Beurling characterization, and strong convergence -/

/-- Nonnegativity in `L²` is equivalent to nonnegativity against all nonnegative `L²` functions. -/
lemma nonnegL2_iff_inner (Ω : Set ℂ) (f : Lp ℝ 2 (volume.restrict Ω)) :
    0 ≤ᵐ[volume.restrict Ω] f ↔
      ∀ g : Lp ℝ 2 (volume.restrict Ω), 0 ≤ᵐ[volume.restrict Ω] g →
        (0 : ℝ) ≤ @inner ℝ _ _ f g := by
  constructor
  · intro hf g hg
    rw [L2.inner_def]
    apply integral_nonneg_of_ae
    filter_upwards [hf, hg] with z hfz hgz
    exact mul_nonneg hgz hfz
  · intro h
    let gFun : ℂ → ℝ := fun z => max (-f z) 0
    have hg_mem : MemLp gFun 2 (volume.restrict Ω) := by
      have hf_mem : MemLp f 2 (volume.restrict Ω) := Lp.memLp f
      refine MemLp.mono' hf_mem.norm ?_ ?_
      · exact ((Lp.aestronglyMeasurable f).neg).sup aestronglyMeasurable_const
      · filter_upwards with z
        have hnn : 0 ≤ gFun z := le_max_right _ _
        simp only [Real.norm_eq_abs, abs_of_nonneg hnn]
        exact max_le (neg_le_abs (f z)) (abs_nonneg (f z))
    let g : Lp ℝ 2 (volume.restrict Ω) := hg_mem.toLp gFun
    have hg_nn : 0 ≤ᵐ[volume.restrict Ω] g := by
      filter_upwards [hg_mem.coeFn_toLp] with z hz
      rw [hz]; exact le_max_right _ _
    have hinner : 0 ≤ @inner ℝ _ _ f g := h g hg_nn
    rw [L2.inner_def] at hinner
    have hprod_eq : (fun z => inner ℝ (f z) (g z)) =ᵐ[volume.restrict Ω]
        fun z => -(gFun z) ^ 2 := by
      filter_upwards [hg_mem.coeFn_toLp] with z hz
      rw [hz]
      change gFun z * f z = -(gFun z) ^ 2
      simp only [gFun]
      by_cases hfz : 0 ≤ f z
      · rw [max_eq_right (by linarith)]; ring
      · rw [max_eq_left (by linarith)]; ring
    have hint_neg : 0 ≤ ∫ z, -(gFun z) ^ 2 ∂(volume.restrict Ω) := by
      rwa [integral_congr_ae hprod_eq] at hinner
    rw [integral_neg] at hint_neg
    have hsq_int : Integrable (fun z => (gFun z) ^ 2) (volume.restrict Ω) :=
      hg_mem.integrable_sq
    have hsq_zero : ∫ z, (gFun z) ^ 2 ∂(volume.restrict Ω) = 0 :=
      le_antisymm (by linarith) (integral_nonneg fun _ => sq_nonneg _)
    have hsq_ae : (fun z => (gFun z) ^ 2) =ᵐ[volume.restrict Ω] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hsq_int).mp hsq_zero
    filter_upwards [hsq_ae] with z hz
    simp only [Pi.zero_apply, sq_eq_zero_iff, gFun] at hz
    have hle : -f z ≤ 0 := by
      have : max (-f z) 0 = 0 := hz
      linarith [le_max_left (-f z) 0]
    show (0 : ℝ) ≤ f z
    linarith

lemma nonnegL2_isClosed (Ω : Set ℂ) :
    IsClosed {f : Lp ℝ 2 (volume.restrict Ω) | 0 ≤ᵐ[volume.restrict Ω] f} := by
  have heq : {f : Lp ℝ 2 (volume.restrict Ω) | 0 ≤ᵐ[volume.restrict Ω] f} =
      ⋂ (g : Lp ℝ 2 (volume.restrict Ω)) (_ : 0 ≤ᵐ[volume.restrict Ω] g),
        {f : Lp ℝ 2 (volume.restrict Ω) | (0 : ℝ) ≤ @inner ℝ _ _ f g} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact nonnegL2_iff_inner Ω f
  rw [heq]
  refine isClosed_biInter fun g _ => ?_
  exact isClosed_le continuous_const
    ((continuous_id (X := Lp ℝ 2 (volume.restrict Ω))).inner continuous_const)

lemma nonnegL2_convex (Ω : Set ℂ) :
    Convex ℝ {f : Lp ℝ 2 (volume.restrict Ω) | 0 ≤ᵐ[volume.restrict Ω] f} := by
  intro f hf g hg a b ha hb _
  have hadd := Lp.coeFn_add (a • f) (b • g)
  have hsm1 := Lp.coeFn_smul a f
  have hsm2 := Lp.coeFn_smul b g
  filter_upwards [hf, hg, hadd, hsm1, hsm2] with z hfz hgz h1 h2 h3
  show 0 ≤ (a • f + b • g) z
  rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha hfz) (mul_nonneg hb hgz)

lemma finiteConstraint_isClosed (Ω : Set ℂ) (F : Finset (Lp ℝ 2 (volume.restrict Ω))) :
    IsClosed (finiteConstraint Ω F) := by
  have heq : finiteConstraint Ω F =
      {f : Lp ℝ 2 (volume.restrict Ω) | 0 ≤ᵐ[volume.restrict Ω] f} ∩
        ⋂ g ∈ F, {f : Lp ℝ 2 (volume.restrict Ω) | (1 : ℝ) ≤ @inner ℝ _ _ f g} := by
    ext f; simp [finiteConstraint]
  rw [heq]
  refine (nonnegL2_isClosed Ω).inter (isClosed_biInter fun g _ => ?_)
  exact isClosed_le continuous_const
    ((continuous_id (X := Lp ℝ 2 (volume.restrict Ω))).inner continuous_const)

lemma finiteConstraint_convex (Ω : Set ℂ) (F : Finset (Lp ℝ 2 (volume.restrict Ω))) :
    Convex ℝ (finiteConstraint Ω F) := by
  intro f hf g hg a b ha hb hab
  refine ⟨nonnegL2_convex Ω hf.1 hg.1 ha hb hab, fun w hw => ?_⟩
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  calc (1 : ℝ) = a * 1 + b * 1 := by linarith
    _ ≤ a * @inner ℝ _ _ f w + b * @inner ℝ _ _ g w := by
        gcongr
        · exact hf.2 w hw
        · exact hg.2 w hw

lemma admissibleL2_isClosed (Ω : Set ℂ) (A : Fin 4 → Set ℂ) :
    IsClosed (admissibleL2 Ω A) := by
  have heq : admissibleL2 Ω A =
      {f : Lp ℝ 2 (volume.restrict Ω) | 0 ≤ᵐ[volume.restrict Ω] f} ∩
        ⋂ (g : Lp ℝ 2 (volume.restrict Ω)) (_ : IsMeanLengthDensity Ω A g),
          {f : Lp ℝ 2 (volume.restrict Ω) | (1 : ℝ) ≤ @inner ℝ _ _ f g} := by
    ext f; simp [admissibleL2]
  rw [heq]
  refine (nonnegL2_isClosed Ω).inter (isClosed_biInter fun g _ => ?_)
  exact isClosed_le continuous_const
    ((continuous_id (X := Lp ℝ 2 (volume.restrict Ω))).inner continuous_const)

lemma admissibleL2_convex (Ω : Set ℂ) (A : Fin 4 → Set ℂ) :
    Convex ℝ (admissibleL2 Ω A) := by
  intro f hf g hg a b ha hb hab
  refine ⟨nonnegL2_convex Ω hf.1 hg.1 ha hb hab, fun w hw => ?_⟩
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  calc (1 : ℝ) = a * 1 + b * 1 := by linarith
    _ ≤ a * @inner ℝ _ _ f w + b * @inner ℝ _ _ g w := by
        gcongr
        · exact hf.2 w hw
        · exact hg.2 w hw

/-- Existence and uniqueness of the minimum-norm element of a nonempty closed convex set in `L²`. -/
lemma existsUnique_isMinNorm {Ω : Set ℂ} {K : Set (Lp ℝ 2 (volume.restrict Ω))}
    (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K) :
    ∃! ρ : Lp ℝ 2 (volume.restrict Ω), IsMinNorm K ρ := by
  obtain ⟨ρ, hρK, hρmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hconv 0
  have hbdd : BddBelow (Set.range (fun w : K => ‖(0 : Lp ℝ 2 (volume.restrict Ω)) - (w : Lp ℝ 2 (volume.restrict Ω))‖)) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
  have hρmin' : ∀ f ∈ K, ‖ρ‖ ≤ ‖f‖ := fun f hf => by
    have h1 : ‖(0 : Lp ℝ 2 (volume.restrict Ω)) - ρ‖ ≤ ‖(0 : Lp ℝ 2 (volume.restrict Ω)) - f‖ := by
      rw [hρmin]
      exact ciInf_le hbdd ⟨f, hf⟩
    simpa only [zero_sub, norm_neg] using h1
  refine ⟨ρ, ⟨hρK, hρmin'⟩, ?_⟩
  intro ρ' ⟨hρ'K, hρ'min⟩
  have heq_norm : ‖ρ'‖ = ‖ρ‖ := le_antisymm (hρ'min ρ hρK) (hρmin' ρ' hρ'K)
  have hmid : (2⁻¹ : ℝ) • ρ' + (2⁻¹ : ℝ) • ρ ∈ K :=
    hconv hρ'K hρK (by norm_num) (by norm_num) (by norm_num)
  have hge : ‖ρ‖ ≤ ‖(2⁻¹ : ℝ) • ρ' + (2⁻¹ : ℝ) • ρ‖ := hρmin' _ hmid
  have hpara := parallelogram_law_with_norm (𝕜 := ℝ) ρ' ρ
  have hmid_eq : (2⁻¹ : ℝ) • ρ' + (2⁻¹ : ℝ) • ρ = (2⁻¹ : ℝ) • (ρ' + ρ) := by
    rw [smul_add]
  rw [hmid_eq, norm_smul, Real.norm_of_nonneg (by norm_num)] at hge
  have hle2 : 2 * ‖ρ‖ ≤ ‖ρ' + ρ‖ := by linarith
  have hsq : (2 * ‖ρ‖) ^ 2 ≤ ‖ρ' + ρ‖ ^ 2 := by nlinarith [norm_nonneg ρ]
  have hpara' : ‖ρ' + ρ‖ ^ 2 + ‖ρ' - ρ‖ ^ 2 = 4 * ‖ρ‖ ^ 2 := by
    rw [heq_norm] at hpara; linarith
  have hdiff_sq : ‖ρ' - ρ‖ ^ 2 ≤ 0 := by linarith
  have hdiff : ‖ρ' - ρ‖ = 0 := by nlinarith [norm_nonneg (ρ' - ρ)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hdiff)

/-- Beurling variational inequality for the minimum-norm element of a convex set. -/
lemma isMinNorm_inner_ge {Ω : Set ℂ} {K : Set (Lp ℝ 2 (volume.restrict Ω))}
    (hconv : Convex ℝ K) {ρ : Lp ℝ 2 (volume.restrict Ω)} (hρ : IsMinNorm K ρ) :
    ∀ f ∈ K, ‖ρ‖ ^ 2 ≤ @inner ℝ _ _ ρ f := by
  intro f hf
  by_contra hlt
  push Not at hlt
  set d := ‖ρ‖ ^ 2 - @inner ℝ _ _ ρ f
  have hd : 0 < d := sub_pos.mpr hlt
  by_cases hdiff : f - ρ = 0
  · have : f = ρ := sub_eq_zero.mp hdiff
    subst this
    rw [real_inner_self_eq_norm_sq] at hlt
    exact lt_irrefl _ hlt
  · have hnsq : 0 < ‖f - ρ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdiff)
    set t := min (1 : ℝ) (d / ‖f - ρ‖ ^ 2)
    have ht0 : 0 < t := lt_min one_pos (div_pos hd hnsq)
    have ht1 : t ≤ 1 := min_le_left _ _
    have htd : t * ‖f - ρ‖ ^ 2 ≤ d := by
      calc t * ‖f - ρ‖ ^ 2 ≤ (d / ‖f - ρ‖ ^ 2) * ‖f - ρ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hnsq.le
        _ = d := div_mul_cancel₀ d hnsq.ne'
    have hmem : (1 - t) • ρ + t • f ∈ K :=
      hconv hρ.1 hf (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
    have hrewrite : (1 - t) • ρ + t • f = ρ + t • (f - ρ) := by
      module
    have hmin_sq : ‖ρ‖ ^ 2 ≤ ‖ρ + t • (f - ρ)‖ ^ 2 := by
      rw [← hrewrite]
      exact pow_le_pow_left₀ (norm_nonneg _) (hρ.2 _ hmem) 2
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le, mul_pow,
      inner_sub_right, real_inner_self_eq_norm_sq] at hmin_sq
    have : 2 * (t * (@inner ℝ _ _ ρ f - ‖ρ‖ ^ 2)) + t ^ 2 * ‖f - ρ‖ ^ 2 =
        t * (t * ‖f - ρ‖ ^ 2 - 2 * d) := by
      simp only [d]; ring
    have hneg : t * (t * ‖f - ρ‖ ^ 2 - 2 * d) < 0 :=
      mul_neg_of_pos_of_neg ht0 (by linarith)
    linarith

/-- Finite approximation error bound from the projection variational inequality. -/
lemma isMinNorm_approx_bound {Ω : Set ℂ} {K K' : Set (Lp ℝ 2 (volume.restrict Ω))}
    (hsub : K ⊆ K') (hconv' : Convex ℝ K')
    {ρStar ρF : Lp ℝ 2 (volume.restrict Ω)}
    (hStar : IsMinNorm K ρStar) (hF : IsMinNorm K' ρF) :
    ‖ρStar - ρF‖ ^ 2 ≤ ‖ρStar‖ ^ 2 - ‖ρF‖ ^ 2 := by
  have hinner : ‖ρF‖ ^ 2 ≤ @inner ℝ _ _ ρF ρStar :=
    isMinNorm_inner_ge hconv' hF ρStar (hsub hStar.1)
  rw [norm_sub_sq_real, real_inner_comm]
  linarith

/-- Strong `L²` convergence of finite Euclidean mean-length projections to `ρ*`. -/
lemma exists_seq_proj_tendsto
    (θ : Fin 4 → ℝ)
    {ρStar : Lp ℝ 2 (volume.restrict closedUnitDisk)}
    (hStar : IsMinNorm (admissibleL2 closedUnitDisk (boundaryArc θ)) ρStar) :
    ∃ (F : ℕ → Finset (Lp ℝ 2 (volume.restrict closedUnitDisk)))
      (ρ : ℕ → Lp ℝ 2 (volume.restrict closedUnitDisk)),
      (∀ n, ∀ g ∈ F n, IsMeanLengthDensity closedUnitDisk (boundaryArc θ) g) ∧
      (∀ n, IsMinNorm (finiteConstraint closedUnitDisk (F n)) (ρ n)) ∧
      Filter.Tendsto ρ Filter.atTop (nhds ρStar) := by
  classical
  let Ω := closedUnitDisk
  let A := boundaryArc θ
  let W : Set (Lp ℝ 2 (volume.restrict Ω)) := {g | IsMeanLengthDensity Ω A g}
  have _ : MeasureTheory.IsSeparable (volume.restrict Ω) := inferInstance
  have _ : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have _ : SecondCountableTopology (Lp ℝ 2 (volume.restrict Ω)) := Lp.SecondCountableTopology
  by_cases hWne : W.Nonempty
  · have : Nonempty W := hWne.to_subtype
    have : SecondCountableTopology W := inferInstance
    obtain ⟨seqSub, hseqSub_dense⟩ := TopologicalSpace.exists_dense_seq W
    let seq : ℕ → Lp ℝ 2 (volume.restrict Ω) := fun k => (seqSub k).1
    have hseq_mem : ∀ k, IsMeanLengthDensity Ω A (seq k) := fun k => (seqSub k).2
    have hseq_dense : W ⊆ closure (Set.range seq) := by
      intro g hg
      have h1 : (⟨g, hg⟩ : W) ∈ closure (Set.range seqSub) := by
        rw [hseqSub_dense.closure_eq]; trivial
      have h2 : Subtype.val '' closure (Set.range seqSub) ⊆ closure (Subtype.val '' Set.range seqSub) :=
        image_closure_subset_closure_image continuous_subtype_val
      have h3 : Subtype.val '' Set.range seqSub = Set.range seq := by
        ext x; simp [seq]
      rw [← h3]
      exact h2 ⟨⟨g, hg⟩, h1, rfl⟩
    let F : ℕ → Finset (Lp ℝ 2 (volume.restrict Ω)) := fun n => (Finset.range n).image seq
    have hFW : ∀ n, ∀ g ∈ F n, IsMeanLengthDensity Ω A g := by
      intro n g hg
      rw [Finset.mem_image] at hg
      rcases hg with ⟨k, _, rfl⟩
      exact hseq_mem k
    have hsub : ∀ n, admissibleL2 Ω A ⊆ finiteConstraint Ω (F n) := by
      intro n f hf
      exact ⟨hf.1, fun g hg => hf.2 g (hFW n g hg)⟩
    have hproj : ∀ n, ∃! r, IsMinNorm (finiteConstraint Ω (F n)) r := fun n =>
      existsUnique_isMinNorm ⟨ρStar, hsub n hStar.1⟩
        (finiteConstraint_isClosed Ω (F n)) (finiteConstraint_convex Ω (F n))
    choose ρ hρ_min _ using hproj
    refine ⟨F, ρ, hFW, hρ_min, ?_⟩
    have hmono_sub : ∀ {m n}, m ≤ n →
        finiteConstraint Ω (F n) ⊆ finiteConstraint Ω (F m) := by
      intro m n hmn f hf
      refine ⟨hf.1, fun g hg => hf.2 g ?_⟩
      exact Finset.image_subset_image (Finset.range_mono hmn) hg
    have hmono_norm : Monotone (fun n => ‖ρ n‖ ^ 2) := by
      intro m n hmn
      have hle : ‖ρ m‖ ≤ ‖ρ n‖ := (hρ_min m).2 (ρ n) (hmono_sub hmn (hρ_min n).1)
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hbdd : ∀ n, ‖ρ n‖ ^ 2 ≤ ‖ρStar‖ ^ 2 := fun n =>
      pow_le_pow_left₀ (norm_nonneg _) ((hρ_min n).2 ρStar (hsub n hStar.1)) 2
    have hnorm_conv : ∃ L, Tendsto (fun n => ‖ρ n‖ ^ 2) atTop (nhds L) :=
      ⟨_, tendsto_atTop_ciSup hmono_norm ⟨‖ρStar‖ ^ 2, Set.forall_mem_range.mpr hbdd⟩⟩
    obtain ⟨L, hL⟩ := hnorm_conv
    have hcauchy_norm : CauchySeq (fun n => ‖ρ n‖ ^ 2) := hL.cauchySeq
    have hcauchy : CauchySeq ρ := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      rw [Metric.cauchySeq_iff] at hcauchy_norm
      obtain ⟨N, hN⟩ := hcauchy_norm (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      wlog hle : m ≤ n generalizing m n
      · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hle)
      have hbound : ‖ρ n - ρ m‖ ^ 2 ≤ ‖ρ n‖ ^ 2 - ‖ρ m‖ ^ 2 :=
        isMinNorm_approx_bound (hmono_sub hle) (finiteConstraint_convex Ω (F m))
          (hρ_min n) (hρ_min m)
      have hdist_sq : dist (‖ρ n‖ ^ 2) (‖ρ m‖ ^ 2) < ε ^ 2 := hN n hn m hm
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono_norm hle))] at hdist_sq
      have hlt : ‖ρ m - ρ n‖ ^ 2 < ε ^ 2 := by
        rw [norm_sub_rev]; linarith
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (ρ m - ρ n)]
    obtain ⟨ρInf, hρInf⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hρInf_nn : 0 ≤ᵐ[volume.restrict Ω] ρInf :=
      (nonnegL2_isClosed Ω).mem_of_tendsto hρInf (Eventually.of_forall fun n => (hρ_min n).1.1)
    have hρInf_mem : ρInf ∈ admissibleL2 Ω A := by
      refine ⟨hρInf_nn, fun g hg => ?_⟩
      have hseq_ge : ∀ k, (1 : ℝ) ≤ @inner ℝ _ _ ρInf (seq k) := by
        intro k
        have hev : ∀ᶠ n in atTop, (1 : ℝ) ≤ @inner ℝ _ _ (ρ n) (seq k) := by
          filter_upwards [eventually_gt_atTop k] with n hn
          exact (hρ_min n).1.2 (seq k) (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hn, rfl⟩)
        exact ge_of_tendsto (hρInf.inner tendsto_const_nhds) hev
      have hcl : g ∈ closure (Set.range seq) := hseq_dense hg
      have hclosed : IsClosed {w : Lp ℝ 2 (volume.restrict Ω) | (1 : ℝ) ≤ @inner ℝ _ _ ρInf w} :=
        isClosed_le continuous_const (continuous_const.inner continuous_id)
      have hsub_range : Set.range seq ⊆ {w | (1 : ℝ) ≤ @inner ℝ _ _ ρInf w} := by
        rintro _ ⟨k, rfl⟩; exact hseq_ge k
      exact hclosed.closure_subset_iff.mpr hsub_range hcl
    have hnorm_le : ‖ρInf‖ ≤ ‖ρStar‖ := by
      have htn : Tendsto (fun n => ‖ρ n‖) atTop (nhds ‖ρInf‖) := hρInf.norm
      exact le_of_tendsto htn (Eventually.of_forall fun n => (hρ_min n).2 ρStar (hsub n hStar.1))
    have hminInf : IsMinNorm (admissibleL2 Ω A) ρInf :=
      ⟨hρInf_mem, fun f hf => hnorm_le.trans (hStar.2 f hf)⟩
    have heq : ρInf = ρStar := by
      obtain ⟨_, _, huniq⟩ := existsUnique_isMinNorm ⟨ρStar, hStar.1⟩
        (admissibleL2_isClosed Ω A) (admissibleL2_convex Ω A)
      exact (huniq ρInf hminInf).trans (huniq ρStar hStar).symm
    rwa [← heq]
  · have hWempty : ∀ g, ¬ IsMeanLengthDensity Ω A g := fun g hg => hWne ⟨g, hg⟩
    have h0K : (0 : Lp ℝ 2 (volume.restrict Ω)) ∈ admissibleL2 Ω A := by
      refine ⟨?_, fun g hg => (hWempty g hg).elim⟩
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with z hz
      show 0 ≤ (0 : Lp ℝ 2 (volume.restrict Ω)) z
      rw [hz]; exact le_rfl
    have h0_eq : ρStar = 0 := by
      have hle : ‖ρStar‖ ≤ ‖(0 : Lp ℝ 2 (volume.restrict Ω))‖ := hStar.2 0 h0K
      simp only [norm_zero] at hle
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    refine ⟨fun _ => ∅, fun _ => 0, fun _ _ h => (Finset.notMem_empty _ h).elim, ?_, ?_⟩
    · intro n
      refine ⟨⟨h0K.1, fun _ h => (Finset.notMem_empty _ h).elim⟩, fun f _ => by simp⟩
    · rw [h0_eq]; exact tendsto_const_nhds

open MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace
open OMA.S_mo_206298

/-! ### Section 4: Nonemptiness of `admissibleL2 closedUnitDisk (boundaryArc θ)` -/

lemma closedUnitDisk_convex : Convex ℝ closedUnitDisk :=
  convex_closedBall (0 : ℂ) 1

lemma volume_closedUnitDisk_ne_top : volume closedUnitDisk ≠ ⊤ :=
  (measure_closedBall_lt_top (x := (0 : ℂ)) (r := 1)).ne

lemma boundaryArc_subset_closedUnitDisk (θ : Fin 4 → ℝ) (k : Fin 4) :
    boundaryArc θ k ⊆ closedUnitDisk := by
  rintro z ⟨t, _, rfl⟩
  simp [closedUnitDisk, Metric.mem_closedBall, Complex.norm_exp_ofReal_mul_I]

lemma boundaryArc_norm_eq_one {θ : Fin 4 → ℝ} {k : Fin 4} {z : ℂ} (hz : z ∈ boundaryArc θ k) :
    ‖z‖ = 1 := by
  rcases hz with ⟨t, _, rfl⟩
  exact Complex.norm_exp_ofReal_mul_I t

lemma boundaryArc_isCompact (θ : Fin 4 → ℝ) (k : Fin 4) : IsCompact (boundaryArc θ k) := by
  unfold boundaryArc
  dsimp only
  have heq : {z : ℂ | ∃ t ∈ Set.Icc (θ k)
      (if h : k.val < 3 then θ ⟨k.val + 1, by omega⟩ else θ 0 + 2 * Real.pi),
      z = Complex.exp (↑t * Complex.I)} =
      (fun t : ℝ => Complex.exp (↑t * Complex.I)) ''
        Set.Icc (θ k) (if h : k.val < 3 then θ ⟨k.val + 1, by omega⟩ else θ 0 + 2 * Real.pi) := by
    ext z; simp [eq_comm]
  rw [heq]
  exact isCompact_Icc.image (by fun_prop)

lemma boundaryArc_nonempty {θ : Fin 4 → ℝ} (hθ : ValidAngles θ) (k : Fin 4) :
    (boundaryArc θ k).Nonempty := by
  refine ⟨Complex.exp (↑(θ k) * Complex.I), θ k, ?_, rfl⟩
  fin_cases k <;> simp [Set.mem_Icc] <;> linarith [hθ.1, hθ.2.1, hθ.2.2.1, hθ.2.2.2]

lemma boundaryArc_disjoint_02 {θ : Fin 4 → ℝ} (hθ : ValidAngles θ) :
    Disjoint (boundaryArc θ 0) (boundaryArc θ 2) := by
  rw [Set.disjoint_left]
  rintro z ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
  simp only [Fin.val_zero, Fin.val_two, show (0 : ℕ) < 3 by omega,
    show (2 : ℕ) < 3 by omega, ↓reduceDIte] at hs ht
  change s ∈ Set.Icc (θ 0) (θ 1) at hs
  change t ∈ Set.Icc (θ 2) (θ 3) at ht
  have hexp : Complex.exp ((↑(t - s) : ℂ) * Complex.I) = 1 := by
    have h1 : (↑(t - s) : ℂ) * Complex.I = ↑t * Complex.I - ↑s * Complex.I := by push_cast; ring
    rw [h1, Complex.exp_sub, ← hst, div_self (Complex.exp_ne_zero _)]
  rw [Complex.exp_eq_one_iff] at hexp
  rcases hexp with ⟨k, hk⟩
  have hts : t - s = (k : ℝ) * (2 * Real.pi) := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have h2 : (↑(t - s) : ℂ) = ↑((k : ℝ) * (2 * Real.pi)) := by
      apply mul_right_cancel₀ hI
      simpa [mul_assoc, mul_comm, mul_left_comm] using hk
    exact Complex.ofReal_injective h2
  have hpos : 0 < t - s := by linarith [hs.2, ht.1, hθ.2.1]
  have hlt : t - s < 2 * Real.pi := by linarith [hs.1, ht.2, hθ.2.2.2]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hkpos : (0 : ℝ) < (k : ℝ) := by nlinarith
  have hklt : (k : ℝ) < 1 := by nlinarith
  have hk1 : (0 : ℤ) < k := Int.cast_pos.mp hkpos
  have hk2 : k < 1 := Int.cast_lt.mp (by simpa using hklt)
  omega

lemma dist_opposite_arcs_pos {θ : Fin 4 → ℝ} (hθ : ValidAngles θ) :
    ∃ c > 0, ∀ z ∈ boundaryArc θ 0, ∀ w ∈ boundaryArc θ 2, c ≤ ‖z - w‖ := by
  have hcomp : IsCompact (boundaryArc θ 0 ×ˢ boundaryArc θ 2) :=
    (boundaryArc_isCompact θ 0).prod (boundaryArc_isCompact θ 2)
  have hne : (boundaryArc θ 0 ×ˢ boundaryArc θ 2).Nonempty :=
    (boundaryArc_nonempty hθ 0).prod (boundaryArc_nonempty hθ 2)
  have hcont : ContinuousOn (fun p : ℂ × ℂ => ‖p.1 - p.2‖) (boundaryArc θ 0 ×ˢ boundaryArc θ 2) :=
    (continuous_fst.sub continuous_snd).norm.continuousOn
  obtain ⟨⟨z0, w0⟩, ⟨hz0, hw0⟩, hmin⟩ := hcomp.exists_isMinOn hne hcont
  have hne_zw : z0 ≠ w0 := fun h => Set.disjoint_left.mp (boundaryArc_disjoint_02 hθ) hz0 (h ▸ hw0)
  refine ⟨‖z0 - w0‖, norm_pos_iff.mpr (sub_ne_zero.mpr hne_zw), fun z hz w hw => ?_⟩
  exact hmin (show (z, w) ∈ boundaryArc θ 0 ×ˢ boundaryArc θ 2 from ⟨hz, hw⟩)

lemma hGraphLength_one_ge_dist {θ : Fin 4 → ℝ} (hθ : ValidAngles θ) :
    ∃ c > 0, ∀ Γ : HGraph closedUnitDisk (boundaryArc θ),
      ENNReal.ofReal c ≤ hGraphLength (fun _ => 1) Γ := by
  obtain ⟨c, hcpos, hc⟩ := dist_opposite_arcs_pos hθ
  refine ⟨c, hcpos, fun Γ => ?_⟩
  have htri : c ≤ ‖Γ.e1.toFun 1 - Γ.e1.toFun 0‖ + ‖Γ.e0.toFun 1 - Γ.e0.toFun 0‖ +
      ‖Γ.e3.toFun 1 - Γ.e3.toFun 0‖ := by
    have h1 := hc (Γ.e1.toFun 0) Γ.e1_start (Γ.e3.toFun 1) Γ.e3_end
    have hrew : Γ.e1.toFun 0 - Γ.e3.toFun 1 =
        -((Γ.e1.toFun 1 - Γ.e1.toFun 0) + (Γ.e0.toFun 1 - Γ.e0.toFun 0) +
          (Γ.e3.toFun 1 - Γ.e3.toFun 0)) := by
      rw [Γ.e1_end, Γ.e0_start, Γ.e0_end, Γ.e3_start]; ring
    rw [hrew, norm_neg] at h1
    exact h1.trans ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
  calc ENNReal.ofReal c
      ≤ ENNReal.ofReal (‖Γ.e1.toFun 1 - Γ.e1.toFun 0‖ + ‖Γ.e0.toFun 1 - Γ.e0.toFun 0‖ +
          ‖Γ.e3.toFun 1 - Γ.e3.toFun 0‖) := ENNReal.ofReal_le_ofReal htri
    _ ≤ ENNReal.ofReal ‖Γ.e1.toFun 1 - Γ.e1.toFun 0‖ +
        ENNReal.ofReal ‖Γ.e0.toFun 1 - Γ.e0.toFun 0‖ +
        ENNReal.ofReal ‖Γ.e3.toFun 1 - Γ.e3.toFun 0‖ :=
          ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl)
    _ ≤ curveLength (fun _ => 1) Γ.e1 + curveLength (fun _ => 1) Γ.e0 +
        curveLength (fun _ => 1) Γ.e3 := by
          gcongr
          · exact norm_sub_le_curveLength_one Γ.e1
          · exact norm_sub_le_curveLength_one Γ.e0
          · exact norm_sub_le_curveLength_one Γ.e3
    _ ≤ hGraphLength (fun _ => 1) Γ := by
          unfold hGraphLength
          calc curveLength (fun _ => 1) Γ.e1 + curveLength (fun _ => 1) Γ.e0 +
                curveLength (fun _ => 1) Γ.e3
              = curveLength (fun _ => 1) Γ.e0 + curveLength (fun _ => 1) Γ.e1 + 0 +
                curveLength (fun _ => 1) Γ.e3 + 0 := by ring
            _ ≤ curveLength (fun _ => 1) Γ.e0 + curveLength (fun _ => 1) Γ.e1 +
                curveLength (fun _ => 1) Γ.e2 + curveLength (fun _ => 1) Γ.e3 +
                curveLength (fun _ => 1) Γ.e4 := by gcongr <;> exact zero_le'

lemma admissibleL2_nonempty {θ : Fin 4 → ℝ} (hθ : ValidAngles θ) :
    (admissibleL2 closedUnitDisk (boundaryArc θ)).Nonempty := by
  obtain ⟨c, hcpos, hc⟩ := hGraphLength_one_ge_dist hθ
  have hfin : IsFiniteMeasure (volume.restrict closedUnitDisk) :=
    ⟨by simpa [closedUnitDisk] using measure_closedBall_lt_top (x := (0 : ℂ)) (r := 1)⟩
  have hmem : MemLp (fun _ : ℂ => c⁻¹) 2 (volume.restrict closedUnitDisk) := memLp_const c⁻¹
  let f : Lp ℝ 2 (volume.restrict closedUnitDisk) := hmem.toLp (fun _ => c⁻¹)
  refine ⟨f, ?_, fun g hg => ?_⟩
  · filter_upwards [hmem.coeFn_toLp] with z hz
    rw [hz]; exact inv_nonneg.mpr hcpos.le
  · have hfam : (1 : ENNReal) ≤ familyLength closedUnitDisk (boundaryArc θ) (fun _ => ENNReal.ofReal c⁻¹) := by
      refine le_iInf fun Γ => ?_
      have hscale : ∀ (γ : PiecewiseC1 closedUnitDisk),
          curveLength (fun _ => ENNReal.ofReal c⁻¹) γ =
            ENNReal.ofReal c⁻¹ * curveLength (fun _ => 1) γ := fun γ => by
        unfold curveLength
        rw [Finset.mul_sum]
        congr 1; ext i
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1; ext t; rw [one_mul]
      have hG : hGraphLength (fun _ => ENNReal.ofReal c⁻¹) Γ =
          ENNReal.ofReal c⁻¹ * hGraphLength (fun _ => 1) Γ := by
        unfold hGraphLength
        simp only [hscale]; ring
      rw [hG]
      calc (1 : ENNReal) = ENNReal.ofReal c⁻¹ * ENNReal.ofReal c := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hcpos.le), inv_mul_cancel₀ hcpos.ne', ENNReal.ofReal_one]
        _ ≤ ENNReal.ofReal c⁻¹ * hGraphLength (fun _ => 1) Γ := by gcongr; exact hc Γ
    have hpair := hfam.trans (hg.2 (fun _ => ENNReal.ofReal c⁻¹) measurable_const)
    -- Relate `∫⁻ z in closedUnitDisk, ENNReal.ofReal c⁻¹ * ENNReal.ofReal (g z)` to `ENNReal.ofReal ⟪f, g⟫_ℝ`
    have hint : Integrable (fun z => inner ℝ (f z) (g z)) (volume.restrict closedUnitDisk) :=
      L2.integrable_inner f g
    have hae_eq : (fun z => ENNReal.ofReal c⁻¹ * ENNReal.ofReal (g z)) =ᵐ[volume.restrict closedUnitDisk]
        fun z => ENNReal.ofReal (inner ℝ (f z) (g z)) := by
      filter_upwards [hmem.coeFn_toLp, hg.1] with z hfz hgz
      rw [hfz, ← ENNReal.ofReal_mul (inv_nonneg.mpr hcpos.le)]
      congr 1
      change c⁻¹ * g z = g z * c⁻¹
      ring
    have hae_nn : 0 ≤ᵐ[volume.restrict closedUnitDisk] fun z => inner ℝ (f z) (g z) := by
      filter_upwards [hmem.coeFn_toLp, hg.1] with z hfz hgz
      rw [hfz]; change 0 ≤ g z * c⁻¹; exact mul_nonneg hgz (inv_nonneg.mpr hcpos.le)
    rw [lintegral_congr_ae hae_eq, ← ofReal_integral_eq_lintegral_ofReal hint hae_nn,
      ← L2.inner_def] at hpair
    exact (ENNReal.ofReal_le_ofReal_iff (by
      rw [L2.inner_def]; exact integral_nonneg_of_ae hae_nn)).mp (by simpa using hpair)

/-! ### Section 5a: `PiecewiseC1` operations & fixed-direction-`p` stub window averages -/

/-- Affine image `t ↦ a • γ(t) + w` (`a > 0`) of a `PiecewiseC1` curve. -/
noncomputable def affinePC1 {Ω : Set ℂ} (a : ℝ) (w : ℂ) (γ : PiecewiseC1 Ω)
    (hmap : ∀ z ∈ Ω, a • z + w ∈ Ω) : PiecewiseC1 Ω where
  toFun t := a • γ.toFun t + w
  mapsTo t ht := hmap _ (γ.mapsTo t ht)
  continuousOn := (γ.continuousOn.const_smul a).add continuousOn_const
  nSeg := γ.nSeg
  nSeg_pos := γ.nSeg_pos
  nodes := γ.nodes
  nodes_zero := γ.nodes_zero
  nodes_last := γ.nodes_last
  nodes_strictMono := γ.nodes_strictMono
  segDeriv i t := a • γ.segDeriv i t
  hasDerivWithin i t ht := by
    have h1 : HasDerivWithinAt (fun s => (a : ℂ) * γ.toFun s + w) ((a : ℂ) * γ.segDeriv i t)
        (Set.Icc (γ.nodes i.castSucc) (γ.nodes i.succ)) t :=
      ((γ.hasDerivWithin i t ht).const_mul (a : ℂ)).add_const w
    simpa [Complex.real_smul] using h1
  derivContinuous i := by
    have h := (γ.derivContinuous i).const_smul a
    exact h

lemma curveLength_affinePC1 {Ω : Set ℂ} {a : ℝ} (ha : 0 < a) (w : ℂ) (γ : PiecewiseC1 Ω)
    (hmap : ∀ z ∈ Ω, a • z + w ∈ Ω) (ρ : ℂ → ENNReal) :
    curveLength ρ (affinePC1 a w γ hmap) =
      ENNReal.ofReal a * curveLength (fun z => ρ (a • z + w)) γ := by
  unfold curveLength affinePC1
  dsimp only
  rw [Finset.mul_sum]
  congr 1; ext i
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1; ext t
  rw [norm_smul, Real.norm_of_nonneg ha.le, ENNReal.ofReal_mul ha.le]
  ring

/-- Prepend a straight segment from `p` to `γ.toFun 0` onto `γ`. -/
noncomputable def prependSegment {Ω : Set ℂ} (hΩ : Convex ℝ Ω) (p : ℂ) (hp : p ∈ Ω)
    (γ : PiecewiseC1 Ω) : PiecewiseC1 Ω where
  toFun t := if t ≤ 1 / 2 then (1 - 2 * t) • p + (2 * t) • γ.toFun 0 else γ.toFun (2 * t - 1)
  mapsTo t ht := by
    by_cases h : t ≤ 1 / 2
    · rw [if_pos h]
      exact hΩ hp (γ.mapsTo 0 ⟨le_rfl, zero_le_one⟩) (by linarith) (by linarith [ht.1]) (by ring)
    · rw [if_neg h]
      exact γ.mapsTo (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
  continuousOn := by
    have h1 : ContinuousOn (fun t : ℝ => (1 - 2 * t) • p + (2 * t) • γ.toFun 0) (Set.Icc 0 (1 / 2)) := by
      fun_prop
    have h2 : ContinuousOn (fun t : ℝ => γ.toFun (2 * t - 1)) (Set.Icc (1 / 2) 1) :=
      γ.continuousOn.comp (by fun_prop) (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    intro t ht
    rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
    · have hev : (fun s : ℝ => if s ≤ 1 / 2 then (1 - 2 * s) • p + (2 * s) • γ.toFun 0 else γ.toFun (2 * s - 1))
          =ᶠ[𝓝[Set.Icc 0 1] t] fun s => (1 - 2 * s) • p + (2 * s) • γ.toFun 0 := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s hs
        exact if_pos (le_of_lt hs)
      exact (Continuous.continuousWithinAt (by fun_prop)).congr_of_eventuallyEq hev (if_pos hlt.le)
    · rw [continuousWithinAt_iff_continuousAt_restrict _ ht]
      have hleft : ContinuousWithinAt
          (fun s : ℝ => if s ≤ 1 / 2 then (1 - 2 * s) • p + (2 * s) • γ.toFun 0 else γ.toFun (2 * s - 1))
          (Set.Icc 0 (1 / 2)) (1 / 2) := by
        refine (h1 (1 / 2) (by norm_num)).congr (fun s hs => if_pos hs.2) (if_pos le_rfl)
      have hright : ContinuousWithinAt
          (fun s : ℝ => if s ≤ 1 / 2 then (1 - 2 * s) • p + (2 * s) • γ.toFun 0 else γ.toFun (2 * s - 1))
          (Set.Icc (1 / 2) 1) (1 / 2) := by
        refine (h2 (1 / 2) (by norm_num)).congr (fun s hs => ?_) (by simp)
        by_cases h : s ≤ 1 / 2
        · have hs' : s = 1 / 2 := le_antisymm h hs.1
          subst hs'; simp
        · exact if_neg h
      have hunion : Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Icc (1 / 2) 1 = Set.Icc 0 1 :=
        Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
      rw [← continuousWithinAt_iff_continuousAt_restrict _ ht, ← hunion]
      exact hleft.union hright
    · have hev : (fun s : ℝ => if s ≤ 1 / 2 then (1 - 2 * s) • p + (2 * s) • γ.toFun 0 else γ.toFun (2 * s - 1))
          =ᶠ[𝓝[Set.Icc 0 1] t] fun s => γ.toFun (2 * s - 1) := by
        have hmem : Set.Ioi (1 / 2 : ℝ) ∈ 𝓝[Set.Icc 0 1] t := nhdsWithin_le_nhds (Ioi_mem_nhds hgt)
        filter_upwards [hmem] with s hs
        exact if_neg (not_le_of_gt hs)
      have h2' : ContinuousWithinAt (fun s : ℝ => γ.toFun (2 * s - 1)) (Set.Icc 0 1) t := by
        have hnhds : Set.Icc (1 / 2 : ℝ) 1 ∈ 𝓝[Set.Icc 0 1] t := by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with s hs1 hs2
          exact ⟨le_of_lt hs2, hs1.2⟩
        exact (h2 t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin hnhds
      exact h2'.congr_of_eventuallyEq hev (if_neg (not_le_of_gt hgt))
  nSeg := γ.nSeg + 1
  nSeg_pos := Nat.succ_pos _
  nodes j := Fin.cases 0 (fun k => (1 + γ.nodes k) / 2) j
  nodes_zero := rfl
  nodes_last := by
    have : (⟨γ.nSeg + 1, Nat.lt_succ_self _⟩ : Fin (γ.nSeg + 2)) =
        Fin.succ ⟨γ.nSeg, Nat.lt_succ_self _⟩ := rfl
    rw [this]; simp [γ.nodes_last]
  nodes_strictMono := by
    intro i j
    refine Fin.cases (fun hij => ?_) (fun i' hij => ?_) i
    · refine Fin.cases (fun hij => (lt_irrefl _ hij).elim) (fun j' _ => ?_) j hij
      simp only [Fin.cases_zero, Fin.cases_succ]
      have h0 : 0 ≤ γ.nodes j' := γ.nodes_zero ▸ γ.nodes_strictMono.monotone (Fin.zero_le j')
      linarith
    · refine Fin.cases (fun hij => (not_lt_of_ge (Fin.zero_le _) hij).elim) (fun j' hij => ?_) j hij
      simp only [Fin.cases_succ]
      have hij' : i' < j' := Fin.succ_lt_succ_iff.mp hij
      linarith [γ.nodes_strictMono hij']
  segDeriv i t := Fin.cases ((2 : ℝ) • (γ.toFun 0 - p)) (fun k => (2 : ℝ) • γ.segDeriv k (2 * t - 1)) i
  hasDerivWithin i t := by
    refine Fin.cases (fun ht => ?_) (fun k ht => ?_) i
    · simp only [Fin.cases_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one] at ht ⊢
      have hnode1 : (Fin.cases 0 (fun k => (1 + γ.nodes k) / 2) (1 : Fin (γ.nSeg + 2)) : ℝ) = 1 / 2 := by
        change (1 + γ.nodes 0) / 2 = 1 / 2; rw [γ.nodes_zero]; ring
      rw [hnode1] at ht ⊢
      have hd : HasDerivAt (fun s : ℝ => (1 - 2 * s) • p + (2 * s) • γ.toFun 0)
          ((2 : ℝ) • (γ.toFun 0 - p)) t := by
        have h1 : HasDerivAt (fun s : ℝ => (1 - 2 * s) • p) ((-2 : ℝ) • p) t := by
          have := ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul 2)).smul_const p
          simpa using this
        have h2 : HasDerivAt (fun s : ℝ => (2 * s) • γ.toFun 0) ((2 : ℝ) • γ.toFun 0) t := by
          simpa using ((hasDerivAt_id t).const_mul 2).smul_const (γ.toFun 0)
        have hsum : (-2 : ℝ) • p + (2 : ℝ) • γ.toFun 0 = (2 : ℝ) • (γ.toFun 0 - p) := by
          rw [smul_sub, neg_smul]; abel
        rw [← hsum]; exact h1.add h2
      exact hd.hasDerivWithinAt.congr (fun s hs => if_pos hs.2) (if_pos ht.2)
    · simp only [Fin.cases_succ, Fin.castSucc_succ] at ht ⊢
      have hmaps : Set.MapsTo (fun s : ℝ => 2 * s - 1)
          (Set.Icc ((1 + γ.nodes k.castSucc) / 2) ((1 + γ.nodes k.succ) / 2))
          (Set.Icc (γ.nodes k.castSucc) (γ.nodes k.succ)) := fun s hs =>
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hd1 : HasDerivWithinAt (fun s : ℝ => 2 * s - 1) 2
          (Set.Icc ((1 + γ.nodes k.castSucc) / 2) ((1 + γ.nodes k.succ) / 2)) t := by
        simpa using ((hasDerivAt_id t).const_mul 2 |>.sub_const 1).hasDerivWithinAt
      have hd2 := γ.hasDerivWithin k (2 * t - 1) (hmaps ht)
      have hcomp := HasDerivWithinAt.scomp t hd2 hd1 hmaps
      have hcomp' : HasDerivWithinAt (fun s : ℝ => γ.toFun (2 * s - 1))
          ((2 : ℝ) • γ.segDeriv k (2 * t - 1))
          (Set.Icc ((1 + γ.nodes k.castSucc) / 2) ((1 + γ.nodes k.succ) / 2)) t := by
        simpa [Function.comp_def] using hcomp
      have hge_half : ∀ s ∈ Set.Icc ((1 + γ.nodes k.castSucc) / 2) ((1 + γ.nodes k.succ) / 2),
          1 / 2 ≤ s := fun s hs => by
        have h0 : 0 ≤ γ.nodes k.castSucc := γ.nodes_zero ▸ γ.nodes_strictMono.monotone (Fin.zero_le _)
        linarith [hs.1]
      refine hcomp'.congr (fun s hs => ?_) ?_
      · by_cases h : s ≤ 1 / 2
        · have hs' : s = 1 / 2 := le_antisymm h (hge_half s hs)
          subst hs'; simp
        · exact if_neg h
      · by_cases h : t ≤ 1 / 2
        · have ht' : t = 1 / 2 := le_antisymm h (hge_half t ht)
          subst ht'; simp
        · exact if_neg h
  derivContinuous i := by
    refine Fin.cases ?_ (fun k => ?_) i
    · exact continuousOn_const
    · simp only [Fin.cases_succ, Fin.castSucc_succ]
      change ContinuousOn (fun t => (2 : ℝ) • γ.segDeriv k (2 * t - 1))
        (Set.Icc ((1 + γ.nodes k.castSucc) / 2) ((1 + γ.nodes k.succ) / 2))
      have hmaps : Set.MapsTo (fun s : ℝ => 2 * s - 1)
          (Set.Icc ((1 + γ.nodes k.castSucc) / 2) ((1 + γ.nodes k.succ) / 2))
          (Set.Icc (γ.nodes k.castSucc) (γ.nodes k.succ)) := fun s hs =>
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      simp only [Complex.real_smul]
      exact continuousOn_const.mul ((γ.derivContinuous k).comp (by fun_prop) hmaps)

/-- 1D scaling change of variable for ANY `g : ℝ → ENNReal` (no measurability needed!). -/
lemma lintegral_comp_mul_left_any {a : ℝ} (ha : a ≠ 0) (g : ℝ → ENNReal) :
    ∫⁻ x : ℝ, g (a * x) = ENNReal.ofReal |a|⁻¹ * ∫⁻ x : ℝ, g x := by
  have h := lintegral_map_equiv g (MeasurableEquiv.mulLeft₀ a ha) (μ := (volume : Measure ℝ))
  have hmap : Measure.map (MeasurableEquiv.mulLeft₀ a ha) (volume : Measure ℝ) =
      ENNReal.ofReal |a|⁻¹ • (volume : Measure ℝ) := by
    simpa [abs_inv] using Real.map_volume_mul_left ha
  rw [hmap, lintegral_smul_measure] at h
  simpa [ENNReal.smul_def] using h.symm

lemma curveLength_prependSegment {Ω : Set ℂ} (hΩ : Convex ℝ Ω) (p : ℂ) (hp : p ∈ Ω)
    (γ : PiecewiseC1 Ω) (ρ : ℂ → ENNReal) :
    curveLength ρ (prependSegment hΩ p hp γ) =
      curveLength ρ (lineSegment hΩ hp (γ.mapsTo 0 ⟨le_rfl, zero_le_one⟩)) + curveLength ρ γ := by
  rw [curveLength_lineSegment]
  unfold curveLength prependSegment
  rw [Fin.sum_univ_succ]
  have h2inv : (2 : ENNReal) * ENNReal.ofReal |(2 : ℝ)|⁻¹ = 1 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num), mul_inv_cancel₀ (by norm_num), ENNReal.ofReal_one]
  congr 1
  · simp only [Fin.cases_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one]
    have hnode1 : (Fin.cases 0 (fun k => (1 + γ.nodes k) / 2) (1 : Fin (γ.nSeg + 2)) : ℝ) = 1 / 2 := by
      change (1 + γ.nodes 0) / 2 = 1 / 2; rw [γ.nodes_zero]; ring
    rw [hnode1]
    have hcongr : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
        ρ (if t ≤ 1 / 2 then (1 - 2 * t) • p + (2 * t) • γ.toFun 0 else γ.toFun (2 * t - 1)) *
          ENNReal.ofReal ‖(2 : ℝ) • (γ.toFun 0 - p)‖ =
        2 * (ρ ((1 - 2 * t) • p + (2 * t) • γ.toFun 0) * ENNReal.ofReal ‖γ.toFun 0 - p‖) := by
      intro t ht
      rw [if_pos ht.2.le, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, lintegral_const_mul' _ _ (by norm_num)]
    let g : ℝ → ENNReal := (Set.Ioo (0 : ℝ) 1).indicator
      (fun u => ρ ((1 - u) • p + u • γ.toFun 0) * ENNReal.ofReal ‖γ.toFun 0 - p‖)
    have hsc := lintegral_comp_mul_left_any (a := (2 : ℝ)) (by norm_num) g
    have hind : ∀ t : ℝ, g (2 * t) = (Set.Ioo (0 : ℝ) (1 / 2)).indicator
        (fun t => ρ ((1 - 2 * t) • p + (2 * t) • γ.toFun 0) * ENNReal.ofReal ‖γ.toFun 0 - p‖) t := by
      intro t; simp only [g]
      by_cases ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)
      · have h2t : 2 * t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [Set.indicator_of_mem h2t, Set.indicator_of_mem ht]
      · have h2t : 2 * t ∉ Set.Ioo (0 : ℝ) 1 := fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [Set.indicator_of_notMem h2t, Set.indicator_of_notMem ht]
    simp_rw [hind] at hsc
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo, hsc,
      ← mul_assoc, h2inv, one_mul]
  · congr 1; ext k
    simp only [Fin.cases_succ, Fin.castSucc_succ]
    change ∫⁻ t in Set.Ioo ((1 + γ.nodes k.castSucc) / 2) ((1 + γ.nodes k.succ) / 2),
        ρ (if t ≤ 1 / 2 then (1 - 2 * t) • p + (2 * t) • γ.toFun 0 else γ.toFun (2 * t - 1)) *
          ENNReal.ofReal ‖(2 : ℝ) • γ.segDeriv k (2 * t - 1)‖ =
      ∫⁻ t in Set.Ioo (γ.nodes k.castSucc) (γ.nodes k.succ),
        ρ (γ.toFun t) * ENNReal.ofReal ‖γ.segDeriv k t‖
    have hcongr : ∀ t ∈ Set.Ioo ((1 + γ.nodes k.castSucc) / 2) ((1 + γ.nodes k.succ) / 2),
        ρ (if t ≤ 1 / 2 then (1 - 2 * t) • p + (2 * t) • γ.toFun 0 else γ.toFun (2 * t - 1)) *
          ENNReal.ofReal ‖(2 : ℝ) • γ.segDeriv k (2 * t - 1)‖ =
        2 * (ρ (γ.toFun (2 * t - 1)) * ENNReal.ofReal ‖γ.segDeriv k (2 * t - 1)‖) := by
      intro t ht
      have h0 : 0 ≤ γ.nodes k.castSucc := γ.nodes_zero ▸ γ.nodes_strictMono.monotone (Fin.zero_le _)
      rw [if_neg (by linarith [ht.1]), norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, lintegral_const_mul' _ _ (by norm_num)]
    let g : ℝ → ENNReal := (Set.Ioo (γ.nodes k.castSucc) (γ.nodes k.succ)).indicator
      (fun u => ρ (γ.toFun u) * ENNReal.ofReal ‖γ.segDeriv k u‖)
    have hsc := lintegral_comp_mul_left_any (a := (2 : ℝ)) (by norm_num) (fun u => g (u - 1))
    have htr := MeasureTheory.lintegral_sub_right_eq_self (μ := (volume : Measure ℝ)) g 1
    have hind : ∀ t : ℝ, g (2 * t - 1) =
        (Set.Ioo ((1 + γ.nodes k.castSucc) / 2) ((1 + γ.nodes k.succ) / 2)).indicator
          (fun t => ρ (γ.toFun (2 * t - 1)) * ENNReal.ofReal ‖γ.segDeriv k (2 * t - 1)‖) t := by
      intro t; simp only [g]
      by_cases ht : t ∈ Set.Ioo ((1 + γ.nodes k.castSucc) / 2) ((1 + γ.nodes k.succ) / 2)
      · have h2t : 2 * t - 1 ∈ Set.Ioo (γ.nodes k.castSucc) (γ.nodes k.succ) :=
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [Set.indicator_of_mem h2t, Set.indicator_of_mem ht]
      · have h2t : 2 * t - 1 ∉ Set.Ioo (γ.nodes k.castSucc) (γ.nodes k.succ) :=
          fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [Set.indicator_of_notMem h2t, Set.indicator_of_notMem ht]
    simp_rw [hind] at hsc
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo, hsc, htr,
      ← mul_assoc, h2inv, one_mul]

/-- Reverse a `PiecewiseC1` curve `t ↦ γ(1 - t)`. -/
noncomputable def reversePC1 {Ω : Set ℂ} (γ : PiecewiseC1 Ω) : PiecewiseC1 Ω where
  toFun t := γ.toFun (1 - t)
  mapsTo t ht := γ.mapsTo (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  continuousOn := γ.continuousOn.comp (by fun_prop) (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  nSeg := γ.nSeg
  nSeg_pos := γ.nSeg_pos
  nodes j := 1 - γ.nodes j.rev
  nodes_zero := by
    have hrev0 : (0 : Fin (γ.nSeg + 1)).rev = ⟨γ.nSeg, Nat.lt_succ_self _⟩ := by
      ext; simp [Fin.rev]
    simp [hrev0, γ.nodes_last]
  nodes_last := by
    have hrev : (⟨γ.nSeg, Nat.lt_succ_self _⟩ : Fin (γ.nSeg + 1)).rev = 0 := by
      ext; simp [Fin.rev]
    simp [hrev, γ.nodes_zero]
  nodes_strictMono := by
    intro i j hij
    have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
    linarith [γ.nodes_strictMono hrev]
  segDeriv i t := -(γ.segDeriv i.rev (1 - t))
  hasDerivWithin i t ht := by
    have hcast : i.castSucc.rev = i.rev.succ := Fin.rev_castSucc i
    have hsucc : i.succ.rev = i.rev.castSucc := Fin.rev_succ i
    rw [hcast, hsucc] at ht ⊢
    have hmaps : Set.MapsTo (fun s : ℝ => 1 - s)
        (Set.Icc (1 - γ.nodes i.rev.succ) (1 - γ.nodes i.rev.castSucc))
        (Set.Icc (γ.nodes i.rev.castSucc) (γ.nodes i.rev.succ)) := fun s hs =>
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hd1 : HasDerivWithinAt (fun s : ℝ => 1 - s) (-1 : ℝ)
        (Set.Icc (1 - γ.nodes i.rev.succ) (1 - γ.nodes i.rev.castSucc)) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have heq : (0 : ℝ) - 1 = -1 := by norm_num
      rw [heq] at h
      exact h.hasDerivWithinAt
    have hd2 := γ.hasDerivWithin i.rev (1 - t) (hmaps ht)
    have hcomp := HasDerivWithinAt.scomp t hd2 hd1 hmaps
    simpa [Function.comp_def] using hcomp
  derivContinuous i := by
    have hcast : i.castSucc.rev = i.rev.succ := Fin.rev_castSucc i
    have hsucc : i.succ.rev = i.rev.castSucc := Fin.rev_succ i
    rw [hcast, hsucc]
    have hmaps : Set.MapsTo (fun s : ℝ => 1 - s)
        (Set.Icc (1 - γ.nodes i.rev.succ) (1 - γ.nodes i.rev.castSucc))
        (Set.Icc (γ.nodes i.rev.castSucc) (γ.nodes i.rev.succ)) := fun s hs =>
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    exact ((γ.derivContinuous i.rev).comp (by fun_prop) hmaps).neg

lemma curveLength_reversePC1 {Ω : Set ℂ} (γ : PiecewiseC1 Ω) (ρ : ℂ → ENNReal) :
    curveLength ρ (reversePC1 γ) = curveLength ρ γ := by
  unfold curveLength reversePC1
  dsimp only
  rw [← Equiv.sum_comp Fin.revPerm]
  congr 1; ext i
  simp only [Fin.revPerm_apply, Fin.rev_rev, norm_neg, Fin.rev_castSucc, Fin.rev_succ]
  have hsub := MeasureTheory.lintegral_sub_left_eq_self (μ := (volume : Measure ℝ))
    ((Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ)).indicator
      (fun u => ρ (γ.toFun u) * ENNReal.ofReal ‖γ.segDeriv i u‖)) 1
  have hind : ∀ t : ℝ,
      (Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ)).indicator
        (fun u => ρ (γ.toFun u) * ENNReal.ofReal ‖γ.segDeriv i u‖) (1 - t) =
      (Set.Ioo (1 - γ.nodes i.succ) (1 - γ.nodes i.castSucc)).indicator
        (fun t => ρ (γ.toFun (1 - t)) * ENNReal.ofReal ‖γ.segDeriv i (1 - t)‖) t := by
    intro t; by_cases ht : t ∈ Set.Ioo (1 - γ.nodes i.succ) (1 - γ.nodes i.castSucc)
    · have h1t : 1 - t ∈ Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ) :=
        ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [Set.indicator_of_mem h1t, Set.indicator_of_mem ht]
    · have h1t : 1 - t ∉ Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ) :=
        fun h => ht ⟨by linarith [h.2], by linarith [h.1]⟩
      rw [Set.indicator_of_notMem h1t, Set.indicator_of_notMem ht]
  simp_rw [hind] at hsub
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo, hsub]

/-- Append a straight segment from `γ.toFun 1` to `q` onto `γ` (defined via `reversePC1` + `prependSegment`). -/
noncomputable def appendSegment {Ω : Set ℂ} (hΩ : Convex ℝ Ω) (γ : PiecewiseC1 Ω)
    (q : ℂ) (hq : q ∈ Ω) : PiecewiseC1 Ω :=
  reversePC1 (prependSegment hΩ q hq (reversePC1 γ))

lemma curveLength_appendSegment {Ω : Set ℂ} (hΩ : Convex ℝ Ω) (γ : PiecewiseC1 Ω)
    (q : ℂ) (hq : q ∈ Ω) (ρ : ℂ → ENNReal) :
    curveLength ρ (appendSegment hΩ γ q hq) =
      curveLength ρ γ + curveLength ρ (lineSegment hΩ (γ.mapsTo 1 ⟨zero_le_one, le_rfl⟩) hq) := by
  unfold appendSegment
  rw [curveLength_reversePC1, curveLength_prependSegment, curveLength_reversePC1, add_comm]
  congr 1
  -- `lineSegment q (γ 1)` has the same `curveLength` as `lineSegment (γ 1) q`
  rw [curveLength_lineSegment, curveLength_lineSegment]
  have hsub := MeasureTheory.lintegral_sub_left_eq_self (μ := (volume : Measure ℝ))
    ((Set.Ioo (0 : ℝ) 1).indicator
      (fun u => ρ ((1 - u) • γ.toFun 1 + u • q) * ENNReal.ofReal ‖q - γ.toFun 1‖)) 1
  have hind : ∀ t : ℝ,
      (Set.Ioo (0 : ℝ) 1).indicator
        (fun u => ρ ((1 - u) • γ.toFun 1 + u • q) * ENNReal.ofReal ‖q - γ.toFun 1‖) (1 - t) =
      (Set.Ioo (0 : ℝ) 1).indicator
        (fun t => ρ ((1 - t) • q + t • (reversePC1 γ).toFun 0) * ENNReal.ofReal ‖(reversePC1 γ).toFun 0 - q‖) t := by
    intro t
    have hpt : (1 - (1 - t)) • γ.toFun 1 + (1 - t) • q = (1 - t) • q + t • (reversePC1 γ).toFun 0 := by
      simp only [reversePC1, sub_zero, sub_sub_cancel]; abel
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
    · have h1t : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [Set.indicator_of_mem h1t, Set.indicator_of_mem ht, hpt, norm_sub_rev]
      simp [reversePC1]
    · have h1t : 1 - t ∉ Set.Ioo (0 : ℝ) 1 := fun h => ht ⟨by linarith [h.2], by linarith [h.1]⟩
      rw [Set.indicator_of_notMem h1t, Set.indicator_of_notMem ht]
  simp_rw [hind] at hsub
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo, hsub]

/-! ### Section 5b: Fixed-direction-`p` stub and window-average mean-length density -/

/-- Chord distance on the unit circle equals `2 |sin ((x - y) / 2)|`. -/
lemma norm_exp_sub_exp_eq (x y : ℝ) :
    ‖Complex.exp (↑x * Complex.I) - Complex.exp (↑y * Complex.I)‖ = 2 * |Real.sin ((x - y) / 2)| := by
  have h1 : Complex.exp (↑x * Complex.I) - Complex.exp (↑y * Complex.I) =
      Complex.exp (↑y * Complex.I) * (Complex.exp (↑(x - y) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [Complex.norm_def]
  have hns : Complex.normSq (Complex.exp (↑(x - y) * Complex.I) - 1) =
      (2 * Real.sin ((x - y) / 2)) ^ 2 := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_zero]
    have hcos : Real.cos (x - y) = 1 - 2 * Real.sin ((x - y) / 2) ^ 2 := by
      have := Real.cos_two_mul ((x - y) / 2)
      have h2 : 2 * ((x - y) / 2) = x - y := by ring
      rw [h2] at this
      nlinarith [Real.sin_sq_add_cos_sq ((x - y) / 2)]
    have hsin : Real.sin (x - y) = 2 * Real.sin ((x - y) / 2) * Real.cos ((x - y) / 2) := by
      have := Real.sin_two_mul ((x - y) / 2)
      have h2 : 2 * ((x - y) / 2) = x - y := by ring
      rwa [h2] at this
    rw [hcos, hsin]
    nlinarith [Real.sin_sq_add_cos_sq ((x - y) / 2)]
  rw [hns, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- If `p ∈ boundaryArc θ k` is at distance `≥ r` from all four corners `exp (i θ_j)`,
then any unit circle point `p'` with `‖p' - p‖ < r` also lies in `boundaryArc θ k`. -/
lemma mem_boundaryArc_of_close {θ : Fin 4 → ℝ} (hθ : ValidAngles θ) {k : Fin 4}
    {p p' : ℂ} {r : ℝ} (hp : p ∈ boundaryArc θ k) (hp' : ‖p'‖ = 1)
    (hfar : ∀ j : Fin 4, r ≤ ‖p - Complex.exp (↑(θ j) * Complex.I)‖)
    (hclose : ‖p' - p‖ < r) :
    p' ∈ boundaryArc θ k := by
  let a := θ k
  let b := if h : k.val < 3 then θ ⟨k.val + 1, by omega⟩ else θ 0 + 2 * Real.pi
  rcases hp with ⟨t, ht, rfl⟩
  change t ∈ Set.Icc a b at ht
  -- Write `p' = exp (i (t + α))` with `α = arg (p' / exp (i t)) ∈ (-π, π]`
  let w : ℂ := p' * Complex.exp (-(↑t * Complex.I))
  have hw_norm : ‖w‖ = 1 := by
    have hneg : -(↑t * Complex.I) = ↑(-t) * Complex.I := by push_cast; ring
    rw [norm_mul, hp', one_mul, hneg, Complex.norm_exp_ofReal_mul_I]
  let α : ℝ := Complex.arg w
  have hα_range : -Real.pi < α ∧ α ≤ Real.pi := ⟨Complex.neg_pi_lt_arg w, Complex.arg_le_pi w⟩
  have hw_eq : w = Complex.exp (↑α * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I w
    rw [hw_norm, Complex.ofReal_one, one_mul] at this
    exact this.symm
  have hp'_eq : p' = Complex.exp (↑(t + α) * Complex.I) := by
    have h1 : p' = w * Complex.exp (↑t * Complex.I) := by
      simp only [w, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    rw [h1, hw_eq, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hdist_α : ‖p' - Complex.exp (↑t * Complex.I)‖ = 2 * Real.sin (|α| / 2) := by
    rw [hp'_eq, norm_exp_sub_exp_eq]
    have hsub : (t + α - t) / 2 = α / 2 := by ring
    rw [hsub]
    rcases le_or_gt 0 α with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
    · rw [abs_of_neg h0, show α / 2 = -(-α / 2) by ring, Real.sin_neg, abs_neg]
      have hmem : -α / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hmem.1 hmem.2)]
  -- Show `t + α ∈ Icc a b` by ruling out `t + α < a` and `b < t + α`
  have ha_far : r ≤ ‖Complex.exp (↑t * Complex.I) - Complex.exp (↑a * Complex.I)‖ := hfar k
  have hb_far : r ≤ ‖Complex.exp (↑t * Complex.I) - Complex.exp (↑b * Complex.I)‖ := by
    by_cases hk : k.val < 3
    · have hb_eq : b = θ ⟨k.val + 1, by omega⟩ := dif_pos hk
      rw [hb_eq]; exact hfar ⟨k.val + 1, by omega⟩
    · have hb_eq : b = θ 0 + 2 * Real.pi := dif_neg hk
      rw [hb_eq]
      have hexp2 : Complex.exp (↑(θ 0 + 2 * Real.pi) * Complex.I) = Complex.exp (↑(θ 0) * Complex.I) := by
        have hadd : (↑(θ 0 + 2 * Real.pi) : ℂ) * Complex.I = ↑(θ 0) * Complex.I + 2 * Real.pi * Complex.I := by
          push_cast; ring
        rw [hadd, Complex.exp_add_mul_I]
        simp [Complex.exp_two_pi_mul_I]
      rw [hexp2]; exact hfar 0
  have hge_a : a ≤ t + α := by
    by_contra hlt
    push Not at hlt
    have hα_neg : α < 0 := by linarith [ht.1]
    have h1 : 0 < (t - a) / 2 := by
      have : a < t := by
        by_contra hle; push Not at hle
        have hta : t = a := le_antisymm hle ht.1
        rw [hta, sub_self, norm_zero] at ha_far
        linarith [norm_nonneg (p' - Complex.exp (↑t * Complex.I))]
      linarith
    have h2 : (t - a) / 2 < |α| / 2 := by rw [abs_of_neg hα_neg]; linarith
    have h3 : |α| / 2 ≤ Real.pi / 2 := by rw [abs_of_neg hα_neg]; linarith [hα_range.1]
    have hsin : Real.sin ((t - a) / 2) < Real.sin (|α| / 2) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) h3 h2
    rw [norm_exp_sub_exp_eq] at ha_far
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h1.le (by linarith))] at ha_far
    linarith
  have hle_b : t + α ≤ b := by
    by_contra hlt
    push Not at hlt
    have hα_pos : 0 < α := by linarith [ht.2]
    have h1 : 0 < (b - t) / 2 := by
      have : t < b := by
        by_contra hle; push Not at hle
        have htb : t = b := le_antisymm ht.2 hle
        rw [htb, sub_self, norm_zero] at hb_far
        linarith [norm_nonneg (p' - Complex.exp (↑t * Complex.I))]
      linarith
    have h2 : (b - t) / 2 < |α| / 2 := by rw [abs_of_pos hα_pos]; linarith
    have h3 : |α| / 2 ≤ Real.pi / 2 := by rw [abs_of_pos hα_pos]; linarith [hα_range.2]
    have hsin : Real.sin ((b - t) / 2) < Real.sin (|α| / 2) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) h3 h2
    rw [norm_exp_sub_exp_eq] at hb_far
    have hneg_sin : |Real.sin ((t - b) / 2)| = Real.sin ((b - t) / 2) := by
      have : (t - b) / 2 = -((b - t) / 2) := by ring
      rw [this, Real.sin_neg, abs_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h1.le (by linarith))]
    rw [hneg_sin] at hb_far
    linarith
  exact ⟨t + α, ⟨hge_a, hle_b⟩, hp'_eq⟩

/-- Length of the fixed-direction-`p` stub from `(1 - 2ε) p + w` to the unit circle. -/
noncomputable def stubLen (ε : ℝ) (p w : ℂ) : ℝ :=
  Real.sqrt (1 - (inner ℝ w (Complex.I * p)) ^ 2) - (1 - 2 * ε + inner ℝ w p)

/-- Endpoint on the unit circle of the fixed-direction-`p` stub. -/
noncomputable def stubEndpoint (ε : ℝ) (p w : ℂ) : ℂ :=
  ((1 - 2 * ε) • p + w) + (stubLen ε p w) • p

lemma stub_properties {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε < 1 / 8)
    {p w : ℂ} (hp : ‖p‖ = 1) (hw : ‖w‖ < ε) :
    0 < stubLen ε p w ∧ stubLen ε p w ≤ 3 * ε ∧
      ‖stubEndpoint ε p w‖ = 1 ∧ ‖stubEndpoint ε p w - p‖ < 6 * ε := by
  let a : ℝ := inner ℝ w p
  let b : ℝ := inner ℝ w (Complex.I * p)
  have ha_abs : |a| < ε := by
    calc |a| ≤ ‖w‖ * ‖p‖ := abs_real_inner_le_norm w p
      _ = ‖w‖ := by rw [hp, mul_one]
      _ < ε := hw
  have hb_abs : |b| < ε := by
    calc |b| ≤ ‖w‖ * ‖Complex.I * p‖ := abs_real_inner_le_norm w (Complex.I * p)
      _ = ‖w‖ := by rw [norm_mul, Complex.norm_I, hp, one_mul, mul_one]
      _ < ε := hw
  have hb2 : b ^ 2 < ε ^ 2 := by
    rw [← sq_abs b]; exact sq_lt_sq' (by linarith [abs_nonneg b]) hb_abs
  have h1mb2_pos : 0 < 1 - b ^ 2 := by nlinarith
  have hsqrt_gt : 1 - ε < Real.sqrt (1 - b ^ 2) := by
    rw [Real.lt_sqrt (by linarith)]
    nlinarith
  have hsqrt_le : Real.sqrt (1 - b ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith [sq_nonneg b]
  have hs_pos : 0 < stubLen ε p w := by
    simp only [stubLen]; linarith [(abs_lt.mp ha_abs).2]
  have hs_le : stubLen ε p w ≤ 3 * ε := by
    simp only [stubLen]; linarith [(abs_lt.mp ha_abs).1]
  -- Orthogonal decomposition `w = a • p + b • (I * p)` since `{p, I * p}` is an orthonormal basis of `ℂ`
  have hw_decomp : w = a • p + b • (Complex.I * p) := by
    have hnormSq : p.re ^ 2 + p.im ^ 2 = 1 := by
      have := congrArg (· ^ 2) hp
      rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg p), Complex.normSq_apply] at this
      linarith
    have ha_eq : a = w.re * p.re + w.im * p.im := by
      simp [a, Complex.inner, Complex.mul_re]; ring
    have hb_eq : b = -w.re * p.im + w.im * p.re := by
      simp [b, Complex.inner, Complex.mul_re]; ring
    apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero, zero_sub]
      rw [ha_eq, hb_eq]
      calc w.re = w.re * (p.re ^ 2 + p.im ^ 2) := by rw [hnormSq, mul_one]
        _ = (w.re * p.re + w.im * p.im) * p.re + (-w.re * p.im + w.im * p.re) * -p.im := by ring
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, add_zero, zero_add]
      rw [ha_eq, hb_eq]
      calc w.im = w.im * (p.re ^ 2 + p.im ^ 2) := by rw [hnormSq, mul_one]
        _ = (w.re * p.re + w.im * p.im) * p.im + (-w.re * p.im + w.im * p.re) * p.re := by ring
  have hend_norm : ‖stubEndpoint ε p w‖ = 1 := by
    have hrew : stubEndpoint ε p w =
        (Real.sqrt (1 - b ^ 2)) • p + b • (Complex.I * p) := by
      unfold stubEndpoint stubLen
      change (1 - 2 * ε) • p + w + (Real.sqrt (1 - b ^ 2) - (1 - 2 * ε + a)) • p =
        (Real.sqrt (1 - b ^ 2)) • p + b • (Complex.I * p)
      rw [hw_decomp]; module
    rw [hrew, show (Real.sqrt (1 - b ^ 2)) • p + b • (Complex.I * p) =
        (⟨Real.sqrt (1 - b ^ 2), b⟩ : ℂ) * p by
      apply Complex.ext <;> simp [Complex.real_smul] <;> ring]
    rw [norm_mul, hp, mul_one, Complex.norm_def, Real.sqrt_eq_one]
    simp only [Complex.normSq_apply]
    nlinarith [Real.mul_self_sqrt h1mb2_pos.le]
  have hend_close : ‖stubEndpoint ε p w - p‖ < 6 * ε := by
    have hrew : stubEndpoint ε p w - p = (stubLen ε p w - 2 * ε) • p + w := by
      unfold stubEndpoint; module
    rw [hrew]
    calc ‖(stubLen ε p w - 2 * ε) • p + w‖
        ≤ ‖(stubLen ε p w - 2 * ε) • p‖ + ‖w‖ := norm_add_le _ _
      _ = |stubLen ε p w - 2 * ε| + ‖w‖ := by rw [norm_smul, Real.norm_eq_abs, hp, mul_one]
      _ < 2 * ε + ε := by
          have habs : |stubLen ε p w - 2 * ε| ≤ 2 * ε := abs_le.mpr ⟨by linarith, by linarith⟩
          linarith
      _ < 6 * ε := by linarith
  exact ⟨hs_pos, hs_le, hend_norm, hend_close⟩

/-- Shifted-shrunk H-graph `Γ_w` with fixed-direction-`p` stubs for `w ∈ B(0, ε)`. -/
noncomputable def windowHGraph {θ : Fin 4 → ℝ} (hθ : ValidAngles θ)
    (Γ : HGraph closedUnitDisk (boundaryArc θ)) {r ε : ℝ}
    (hε0 : 0 < ε) (hε8 : ε < 1 / 8) (h6ε : 6 * ε ≤ r)
    (hfar1 : ∀ j : Fin 4, r ≤ ‖Γ.e1.toFun 0 - Complex.exp (↑(θ j) * Complex.I)‖)
    (hfar2 : ∀ j : Fin 4, r ≤ ‖Γ.e2.toFun 0 - Complex.exp (↑(θ j) * Complex.I)‖)
    (hfar3 : ∀ j : Fin 4, r ≤ ‖Γ.e3.toFun 1 - Complex.exp (↑(θ j) * Complex.I)‖)
    (hfar4 : ∀ j : Fin 4, r ≤ ‖Γ.e4.toFun 1 - Complex.exp (↑(θ j) * Complex.I)‖)
    (w : ℂ) (hw : ‖w‖ < ε) : HGraph closedUnitDisk (boundaryArc θ) :=
  have hmap : ∀ z ∈ closedUnitDisk, (1 - 2 * ε) • z + w ∈ closedUnitDisk := fun z hz => by
    simp only [closedUnitDisk, Metric.mem_closedBall, dist_zero_right] at hz ⊢
    calc ‖(1 - 2 * ε) • z + w‖
        ≤ ‖(1 - 2 * ε) • z‖ + ‖w‖ := norm_add_le _ _
      _ = (1 - 2 * ε) * ‖z‖ + ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      _ ≤ (1 - 2 * ε) * 1 + ε := by nlinarith
      _ ≤ 1 := by linarith
  have hs1 := stub_properties hε0 hε8 (boundaryArc_norm_eq_one Γ.e1_start) hw
  have hs2 := stub_properties hε0 hε8 (boundaryArc_norm_eq_one Γ.e2_start) hw
  have hs3 := stub_properties hε0 hε8 (boundaryArc_norm_eq_one Γ.e3_end) hw
  have hs4 := stub_properties hε0 hε8 (boundaryArc_norm_eq_one Γ.e4_end) hw
  have hp1_arc : stubEndpoint ε (Γ.e1.toFun 0) w ∈ boundaryArc θ 0 :=
    mem_boundaryArc_of_close hθ Γ.e1_start hs1.2.2.1 hfar1 (lt_of_lt_of_le hs1.2.2.2 h6ε)
  have hp2_arc : stubEndpoint ε (Γ.e2.toFun 0) w ∈ boundaryArc θ 1 :=
    mem_boundaryArc_of_close hθ Γ.e2_start hs2.2.2.1 hfar2 (lt_of_lt_of_le hs2.2.2.2 h6ε)
  have hp3_arc : stubEndpoint ε (Γ.e3.toFun 1) w ∈ boundaryArc θ 2 :=
    mem_boundaryArc_of_close hθ Γ.e3_end hs3.2.2.1 hfar3 (lt_of_lt_of_le hs3.2.2.2 h6ε)
  have hp4_arc : stubEndpoint ε (Γ.e4.toFun 1) w ∈ boundaryArc θ 3 :=
    mem_boundaryArc_of_close hθ Γ.e4_end hs4.2.2.1 hfar4 (lt_of_lt_of_le hs4.2.2.2 h6ε)
  { u := (1 - 2 * ε) • Γ.u + w
    v := (1 - 2 * ε) • Γ.v + w
    e0 := affinePC1 (1 - 2 * ε) w Γ.e0 hmap
    e1 := prependSegment closedUnitDisk_convex (stubEndpoint ε (Γ.e1.toFun 0) w)
      (boundaryArc_subset_closedUnitDisk θ 0 hp1_arc) (affinePC1 (1 - 2 * ε) w Γ.e1 hmap)
    e2 := prependSegment closedUnitDisk_convex (stubEndpoint ε (Γ.e2.toFun 0) w)
      (boundaryArc_subset_closedUnitDisk θ 1 hp2_arc) (affinePC1 (1 - 2 * ε) w Γ.e2 hmap)
    e3 := appendSegment closedUnitDisk_convex (affinePC1 (1 - 2 * ε) w Γ.e3 hmap)
      (stubEndpoint ε (Γ.e3.toFun 1) w) (boundaryArc_subset_closedUnitDisk θ 2 hp3_arc)
    e4 := appendSegment closedUnitDisk_convex (affinePC1 (1 - 2 * ε) w Γ.e4 hmap)
      (stubEndpoint ε (Γ.e4.toFun 1) w) (boundaryArc_subset_closedUnitDisk θ 3 hp4_arc)
    e1_start := by simp [prependSegment, hp1_arc]
    e1_end := by
      simp only [prependSegment, affinePC1]
      rw [if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]
      norm_num; exact Or.inl Γ.e1_end
    e2_start := by simp [prependSegment, hp2_arc]
    e2_end := by
      simp only [prependSegment, affinePC1]
      rw [if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]
      norm_num; exact Or.inl Γ.e2_end
    e0_start := by simp [affinePC1, Γ.e0_start]
    e0_end := by simp [affinePC1, Γ.e0_end]
    e3_start := by
      simp only [appendSegment, reversePC1, prependSegment, affinePC1, sub_zero]
      rw [if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]
      norm_num; exact Or.inl Γ.e3_start
    e3_end := by simp [appendSegment, reversePC1, prependSegment, hp3_arc]
    e4_start := by
      simp only [appendSegment, reversePC1, prependSegment, affinePC1, sub_zero]
      rw [if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]
      norm_num; exact Or.inl Γ.e4_start
    e4_end := by simp [appendSegment, reversePC1, prependSegment, hp4_arc] }

/-- Window-averaged density of a single `PiecewiseC1` curve `γ` in `closedUnitDisk`. -/
noncomputable def edgeWinDensity (ε : ℝ) (γ : PiecewiseC1 closedUnitDisk) (ζ : ℂ) : ℝ :=
  (volume (Metric.ball (0 : ℂ) ε)).toReal⁻¹ * (1 - 2 * ε) *
    ∑ i : Fin γ.nSeg,
      ∫ t in Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ),
        if ‖ζ - (1 - 2 * ε) • γ.toFun t‖ < ε then ‖γ.segDeriv i t‖ else 0

/-- Window-averaged density of a fixed-direction-`p` stub of length `≤ 3ε`. -/
noncomputable def stubWinDensity (ε : ℝ) (p ζ : ℂ) : ℝ :=
  (volume (Metric.ball (0 : ℂ) ε)).toReal⁻¹ *
    ∫ s in Set.Ioo (0 : ℝ) (3 * ε),
      if ‖ζ - (1 - 2 * ε + s) • p‖ < ε then (1 : ℝ) else 0

lemma volume_ball_complex_pos {ε : ℝ} (hε : 0 < ε) :
    0 < volume (Metric.ball (0 : ℂ) ε) ∧ volume (Metric.ball (0 : ℂ) ε) < ⊤ :=
  ⟨Metric.measure_ball_pos volume (0 : ℂ) hε, measure_ball_lt_top⟩

lemma edgeWinDensity_nonneg {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε < 1 / 8)
    (γ : PiecewiseC1 closedUnitDisk) (ζ : ℂ) :
    0 ≤ edgeWinDensity ε γ ζ := by
  unfold edgeWinDensity
  refine mul_nonneg (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (by linarith)) ?_
  refine Finset.sum_nonneg fun i _ => integral_nonneg fun t => ?_
  split_ifs <;> positivity

lemma edgeWinDensity_le_const {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε < 1 / 8)
    (γ : PiecewiseC1 closedUnitDisk) (ζ : ℂ) :
    edgeWinDensity ε γ ζ ≤
      (volume (Metric.ball (0 : ℂ) ε)).toReal⁻¹ * (1 - 2 * ε) *
        ∑ i : Fin γ.nSeg, ∫ t in Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ), ‖γ.segDeriv i t‖ := by
  unfold edgeWinDensity
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
    (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (by linarith))
  have hint_norm : IntegrableOn (fun t => ‖γ.segDeriv i t‖)
      (Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ)) volume :=
    ((γ.derivContinuous i).norm.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hsub : Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ) ⊆ Set.Icc 0 1 := fun t ht =>
    ⟨(γ.nodes_zero.symm.trans_le (γ.nodes_strictMono.monotone (Fin.zero_le i.castSucc))).trans ht.1.le,
      ht.2.le.trans ((γ.nodes_strictMono.monotone (Fin.le_last i.succ)).trans γ.nodes_last.le)⟩
  have hmeas_ind : AEMeasurable
      (fun t => if ‖ζ - (1 - 2 * ε) • γ.toFun t‖ < ε then ‖γ.segDeriv i t‖ else 0)
      (volume.restrict (Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ))) := by
    have hc_g : ContinuousOn (fun t => ‖ζ - (1 - 2 * ε) • γ.toFun t‖)
        (Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ)) :=
      (continuousOn_const.sub ((γ.continuousOn.mono hsub).const_smul (1 - 2 * ε))).norm
    have hset : MeasurableSet ({t | ‖ζ - (1 - 2 * ε) • γ.toFun t‖ < ε} ∩
        Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ)) := by
      have ho := hc_g.isOpen_inter_preimage isOpen_Ioo (isOpen_Iio (a := ε))
      rw [Set.inter_comm]
      exact ho.measurableSet
    have hm_n : AEStronglyMeasurable (fun t => ‖γ.segDeriv i t‖)
        (volume.restrict (Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ))) :=
      hint_norm.aestronglyMeasurable
    have hind_eq : (fun t => if ‖ζ - (1 - 2 * ε) • γ.toFun t‖ < ε then ‖γ.segDeriv i t‖ else 0)
        =ᵐ[volume.restrict (Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ))]
        ({t | ‖ζ - (1 - 2 * ε) • γ.toFun t‖ < ε} ∩
          Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ)).indicator (fun t => ‖γ.segDeriv i t‖) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      by_cases h : ‖ζ - (1 - 2 * ε) • γ.toFun t‖ < ε
      · have hmem : t ∈ {t | ‖ζ - (1 - 2 * ε) • γ.toFun t‖ < ε} ∩
            Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ) := ⟨h, ht⟩
        rw [if_pos h, Set.indicator_of_mem hmem]
      · rw [if_neg h, Set.indicator_of_notMem (fun hx => h hx.1)]
    exact (hm_n.indicator hset).aemeasurable.congr hind_eq.symm
  have hint_ind : IntegrableOn
      (fun t => if ‖ζ - (1 - 2 * ε) • γ.toFun t‖ < ε then ‖γ.segDeriv i t‖ else 0)
      (Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ)) volume := by
    refine hint_norm.mono' hmeas_ind.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    split_ifs <;> simp
  exact integral_mono hint_ind hint_norm (fun t => by split_ifs <;> simp)

lemma edgeWinDensity_aestronglyMeasurable {ε : ℝ} (γ : PiecewiseC1 closedUnitDisk) :
    AEStronglyMeasurable (edgeWinDensity ε γ) (volume.restrict closedUnitDisk) := by
  unfold edgeWinDensity
  refine aestronglyMeasurable_const.mul ?_
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => ?_
  have hsub : Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ) ⊆ Set.Icc 0 1 := fun t ht =>
    ⟨(γ.nodes_zero.symm.trans_le (γ.nodes_strictMono.monotone (Fin.zero_le i.castSucc))).trans ht.1.le,
      ht.2.le.trans ((γ.nodes_strictMono.monotone (Fin.le_last i.succ)).trans γ.nodes_last.le)⟩
  let S : Set (ℂ × ℝ) := {p | ‖p.1 - (1 - 2 * ε) • γ.toFun p.2‖ < ε} ∩
    (Set.univ ×ˢ Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ))
  have hS_open : IsOpen S := by
    have hcont : ContinuousOn (fun p : ℂ × ℝ => ‖p.1 - (1 - 2 * ε) • γ.toFun p.2‖)
        (Set.univ ×ˢ Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ)) := by
      have h1 : ContinuousOn (fun p : ℂ × ℝ => p.1) (Set.univ ×ˢ Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ)) :=
        continuous_fst.continuousOn
      have h2 : ContinuousOn (fun p : ℂ × ℝ => (1 - 2 * ε) • γ.toFun p.2)
          (Set.univ ×ˢ Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ)) :=
        ((γ.continuousOn.mono hsub).comp continuous_snd.continuousOn (fun p hp => hp.2)).const_smul (1 - 2 * ε)
      exact (h1.sub h2).norm
    have ho := hcont.isOpen_inter_preimage (isOpen_univ.prod isOpen_Ioo) (isOpen_Iio (a := ε))
    dsimp only [S]
    rw [Set.inter_comm]
    exact ho
  have hind_m : StronglyMeasurable
      (fun p : ℂ × ℝ => S.indicator (fun p : ℂ × ℝ => ‖γ.segDeriv i p.2‖) p) := by
    classical
    have hcont : ContinuousOn (fun p : ℂ × ℝ => ‖γ.segDeriv i p.2‖) S :=
      ((γ.derivContinuous i).mono Set.Ioo_subset_Icc_self).norm.comp continuous_snd.continuousOn
        (fun p hp => hp.2.2)
    refine Measurable.stronglyMeasurable (measurable_of_isOpen fun U hU => ?_)
    have hpre : (S.indicator (fun p : ℂ × ℝ => ‖γ.segDeriv i p.2‖)) ⁻¹' U =
        ((fun p : ℂ × ℝ => ‖γ.segDeriv i p.2‖) ⁻¹' U ∩ S) ∪ (if (0 : ℝ) ∈ U then Sᶜ else ∅) := by
      ext p
      by_cases hp : p ∈ S
      · simp [Set.indicator_of_mem hp, hp]
      · by_cases h0 : (0 : ℝ) ∈ U <;> simp [Set.indicator_of_notMem hp, hp, h0]
    rw [hpre]
    have h1 : IsOpen (S ∩ (fun p : ℂ × ℝ => ‖γ.segDeriv i p.2‖) ⁻¹' U) :=
      hcont.isOpen_inter_preimage hS_open hU
    rw [Set.inter_comm]
    refine h1.measurableSet.union ?_
    by_cases h0 : (0 : ℝ) ∈ U
    · rw [if_pos h0]; exact hS_open.measurableSet.compl
    · rw [if_neg h0]; exact MeasurableSet.empty
  have hint_m := hind_m.integral_prod_right' (ν := volume.restrict (Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ)))
  refine hint_m.aestronglyMeasurable.congr (ae_of_all _ fun ζ => ?_)
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  by_cases h : ‖ζ - (1 - 2 * ε) • γ.toFun t‖ < ε
  · rw [if_pos h, Set.indicator_of_mem (show (ζ, t) ∈ S from ⟨h, trivial, ht⟩)]
  · rw [if_neg h, Set.indicator_of_notMem (fun hx => h hx.1)]

lemma edgeWinDensity_memLp {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε < 1 / 8)
    (γ : PiecewiseC1 closedUnitDisk) :
    MemLp (edgeWinDensity ε γ) 2 (volume.restrict closedUnitDisk) := by
  have hfin : IsFiniteMeasure (volume.restrict closedUnitDisk) :=
    ⟨by simpa [closedUnitDisk] using measure_closedBall_lt_top (x := (0 : ℂ)) (r := 1)⟩
  let C : ℝ := (volume (Metric.ball (0 : ℂ) ε)).toReal⁻¹ * (1 - 2 * ε) *
    ∑ i : Fin γ.nSeg, ∫ t in Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ), ‖γ.segDeriv i t‖
  refine MemLp.mono' (memLp_const C) (edgeWinDensity_aestronglyMeasurable γ) (ae_of_all _ fun ζ => ?_)
  rw [Real.norm_of_nonneg (edgeWinDensity_nonneg hε0 hε8 γ ζ)]
  exact edgeWinDensity_le_const hε0 hε8 γ ζ

lemma stubWinDensity_nonneg {ε : ℝ} (p ζ : ℂ) : 0 ≤ stubWinDensity ε p ζ := by
  unfold stubWinDensity
  refine mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg fun s => ?_)
  split_ifs <;> norm_num

lemma stubWinDensity_le {ε : ℝ} (hε0 : 0 < ε) (p ζ : ℂ) :
    stubWinDensity ε p ζ ≤ (volume (Metric.ball (0 : ℂ) ε)).toReal⁻¹ * (3 * ε) := by
  unfold stubWinDensity
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ENNReal.toReal_nonneg)
  have h1 : (∫ s in Set.Ioo (0 : ℝ) (3 * ε),
      if ‖ζ - (1 - 2 * ε + s) • p‖ < ε then (1 : ℝ) else 0) ≤
      ∫ _ in Set.Ioo (0 : ℝ) (3 * ε), (1 : ℝ) := by
    have hmeas : Measurable (fun s : ℝ => if ‖ζ - (1 - 2 * ε + s) • p‖ < ε then (1 : ℝ) else 0) :=
      measurable_const.ite (isOpen_lt (by fun_prop) continuous_const).measurableSet measurable_const
    have hvol_lt : volume (Set.Ioo (0 : ℝ) (3 * ε)) < ⊤ := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
    have hconst_int : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (0 : ℝ) (3 * ε)) volume :=
      integrableOn_const hvol_lt.ne
    refine integral_mono ?_ hconst_int (fun s => by split_ifs <;> norm_num)
    exact hconst_int.mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun s => by split_ifs <;> simp)
  refine h1.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ 3 * ε)]

lemma stubWinDensity_memLp {ε : ℝ} (hε0 : 0 < ε) (p : ℂ) :
    MemLp (stubWinDensity ε p) 2 (volume.restrict closedUnitDisk) := by
  have hfin : IsFiniteMeasure (volume.restrict closedUnitDisk) :=
    ⟨by simpa [closedUnitDisk] using measure_closedBall_lt_top (x := (0 : ℂ)) (r := 1)⟩
  have hsm : StronglyMeasurable (stubWinDensity ε p) := by
    unfold stubWinDensity
    refine stronglyMeasurable_const.mul ?_
    have hopen : IsOpen {q : ℂ × ℝ | ‖q.1 - (1 - 2 * ε + q.2) • p‖ < ε} :=
      isOpen_lt (by fun_prop) continuous_const
    have hm : StronglyMeasurable (fun q : ℂ × ℝ =>
        if ‖q.1 - (1 - 2 * ε + q.2) • p‖ < ε then (1 : ℝ) else 0) :=
      stronglyMeasurable_const.ite hopen.measurableSet stronglyMeasurable_const
    exact hm.integral_prod_right' (ν := volume.restrict (Set.Ioo (0 : ℝ) (3 * ε)))
  refine MemLp.mono' (memLp_const ((volume (Metric.ball (0 : ℂ) ε)).toReal⁻¹ * (3 * ε)))
    hsm.aestronglyMeasurable (ae_of_all _ fun ζ => ?_)
  rw [Real.norm_of_nonneg (stubWinDensity_nonneg p ζ)]
  exact stubWinDensity_le hε0 p ζ

/-- Uniform `L²` tail bound for `stubWinDensity` (the `ε` cancels completely!). -/
lemma stubWinDensity_inner_le {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε < 1 / 8)
    {p : ℂ} (hp : ‖p‖ = 1) (f : Lp ℝ 2 (volume.restrict closedUnitDisk))
    (hf : 0 ≤ᵐ[volume.restrict closedUnitDisk] f) :
    @inner ℝ _ _ f ((stubWinDensity_memLp hε0 p).toLp (stubWinDensity ε p)) ≤
      9 * Real.sqrt (∫ ζ in closedUnitDisk \ Metric.ball (0 : ℂ) (1 - 3 * ε), (f ζ) ^ 2) := by
  let g := (stubWinDensity_memLp hε0 p).toLp (stubWinDensity ε p)
  rw [L2.inner_def]
  have hsupp : ∀ ζ : ℂ, stubWinDensity ε p ζ ≠ 0 →
      ζ ∈ Metric.ball p (3 * ε) ∧ ζ ∉ Metric.ball (0 : ℂ) (1 - 3 * ε) := by
    intro ζ hne
    have hex : ∃ s ∈ Set.Ioo (0 : ℝ) (3 * ε), ‖ζ - (1 - 2 * ε + s) • p‖ < ε := by
      by_contra h
      push Not at h
      apply hne
      unfold stubWinDensity
      have h0 : ∫ s in Set.Ioo (0 : ℝ) (3 * ε),
          (if ‖ζ - (1 - 2 * ε + s) • p‖ < ε then (1 : ℝ) else 0) = 0 := by
        rw [setIntegral_eq_zero_of_forall_eq_zero]
        intro s hs; rw [if_neg (not_lt_of_ge (h s hs))]
      rw [h0, mul_zero]
    rcases hex with ⟨s, hs, hlt⟩
    constructor
    · rw [Metric.mem_ball, dist_eq_norm]
      have hrew : ζ - p = (ζ - (1 - 2 * ε + s) • p) + (s - 2 * ε) • p := by module
      rw [hrew]
      calc ‖(ζ - (1 - 2 * ε + s) • p) + (s - 2 * ε) • p‖
          ≤ ‖ζ - (1 - 2 * ε + s) • p‖ + ‖(s - 2 * ε) • p‖ := norm_add_le _ _
        _ = ‖ζ - (1 - 2 * ε + s) • p‖ + |s - 2 * ε| := by rw [norm_smul, Real.norm_eq_abs, hp, mul_one]
        _ < ε + 2 * ε := by
            have : |s - 2 * ε| ≤ 2 * ε := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
            linarith
        _ = 3 * ε := by ring
    · rw [Metric.mem_ball, dist_zero_right, not_lt]
      have htri := norm_sub_norm_le ((1 - 2 * ε + s) • p) ζ
      rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg (by linarith [hs.1]), hp, mul_one] at htri
      linarith [hs.1]
  let S : Set ℂ := (closedUnitDisk \ Metric.ball (0 : ℂ) (1 - 3 * ε)) ∩ Metric.ball p (3 * ε)
  have hS_meas : MeasurableSet S :=
    (measurableSet_closedBall.diff measurableSet_ball).inter measurableSet_ball
  have hS_sub : S ⊆ closedUnitDisk := Set.inter_subset_left.trans Set.diff_subset
  have hS_sub_tail : S ⊆ closedUnitDisk \ Metric.ball (0 : ℂ) (1 - 3 * ε) := Set.inter_subset_left
  have hS_sub_ball : S ⊆ Metric.ball p (3 * ε) := Set.inter_subset_right
  have hae_eq : (fun ζ => inner ℝ (f ζ) (g ζ)) =ᵐ[volume.restrict closedUnitDisk]
      S.indicator (fun ζ => f ζ * stubWinDensity ε p ζ) := by
    filter_upwards [(stubWinDensity_memLp hε0 p).coeFn_toLp,
      ae_restrict_mem measurableSet_closedBall] with ζ hgz hζD
    rw [hgz]
    change stubWinDensity ε p ζ * f ζ = S.indicator (fun ζ => f ζ * stubWinDensity ε p ζ) ζ
    by_cases h0 : stubWinDensity ε p ζ = 0
    · simp [Set.indicator, h0]
    · have hmem : ζ ∈ S := ⟨⟨hζD, (hsupp ζ h0).2⟩, (hsupp ζ h0).1⟩
      rw [Set.indicator_of_mem hmem, mul_comm]
  rw [integral_congr_ae hae_eq, integral_indicator hS_meas, Measure.restrict_restrict hS_meas,
    Set.inter_eq_left.mpr hS_sub]
  -- Bound `stubWinDensity ≤ C` and apply Cauchy-Schwarz on `S`
  set C : ℝ := (volume (Metric.ball (0 : ℂ) ε)).toReal⁻¹ * (3 * ε)
  have hC_nn : 0 ≤ C := mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (by linarith)
  have hS_lt_top : volume S < ⊤ :=
    lt_of_le_of_lt (measure_mono hS_sub) (by simpa [closedUnitDisk] using measure_closedBall_lt_top (x := (0 : ℂ)) (r := 1))
  have hf_int : IntegrableOn (fun ζ => (f ζ) ^ 2) S volume :=
    (Lp.memLp f).integrable_sq.mono_measure (Measure.restrict_mono hS_sub le_rfl)
  have hf1_int : IntegrableOn (fun ζ => f ζ) S volume := by
    have hfinS : IsFiniteMeasure (volume.restrict S) :=
      ⟨by simpa [Measure.restrict_apply_univ] using hS_lt_top⟩
    exact ((Lp.memLp f).mono_measure (Measure.restrict_mono hS_sub le_rfl)).integrable one_le_two
  have hle1 : ∫ ζ in S, f ζ * stubWinDensity ε p ζ ≤ C * ∫ ζ in S, f ζ := by
    rw [← integral_const_mul]
    refine integral_mono_ae ?_ (hf1_int.const_mul C) ?_
    · refine ((Lp.memLp f).mono_measure (Measure.restrict_mono hS_sub le_rfl)).integrable_mul
        ((stubWinDensity_memLp hε0 p).mono_measure (Measure.restrict_mono hS_sub le_rfl))
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset hS_sub hf] with ζ hfz
      have hleC : stubWinDensity ε p ζ ≤ C := stubWinDensity_le hε0 p ζ
      have hfz' : 0 ≤ f ζ := hfz
      nlinarith
  -- Cauchy-Schwarz: `(∫_S f)² ≤ (volume S).toReal * ∫_S f²`
  have hcs : ∫ ζ in S, f ζ ≤ Real.sqrt (volume S).toReal * Real.sqrt (∫ ζ in S, (f ζ) ^ 2) := by
    have hnn_int : 0 ≤ ∫ ζ in S, f ζ :=
      integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset hS_sub hf)
    have hsq_le : (∫ ζ in S, f ζ) ^ 2 ≤ (volume S).toReal * ∫ ζ in S, (f ζ) ^ 2 := by
      by_cases hV0 : (volume S).toReal = 0
      · have hS0 : volume S = 0 := (ENNReal.toReal_eq_zero_iff (volume S)).mp hV0 |>.resolve_right hS_lt_top.ne
        simp [Measure.restrict_eq_zero.mpr hS0]
      · have hVpos : 0 < (volume S).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hV0)
        set t : ℝ := (∫ ζ in S, f ζ) / (volume S).toReal
        have h0 : 0 ≤ ∫ ζ in S, (f ζ - t) ^ 2 := integral_nonneg fun _ => sq_nonneg _
        have hexp : ∫ ζ in S, (f ζ - t) ^ 2 =
            (∫ ζ in S, (f ζ) ^ 2) - 2 * t * (∫ ζ in S, f ζ) + t ^ 2 * (volume S).toReal := by
          have h1 : ∀ ζ, (f ζ - t) ^ 2 = ((f ζ) ^ 2 - 2 * t * f ζ) + t ^ 2 := fun ζ => by ring
          simp_rw [h1]
          have hsub_int : IntegrableOn (fun ζ => (f ζ) ^ 2 - 2 * t * f ζ) S volume :=
            hf_int.sub (hf1_int.const_mul (2 * t))
          rw [integral_add hsub_int (integrableOn_const hS_lt_top.ne),
            integral_sub hf_int (hf1_int.const_mul (2 * t)), integral_const_mul, setIntegral_const,
            smul_eq_mul, Measure.real_def, mul_comm (volume S).toReal]
        rw [hexp] at h0
        have ht2 : t ^ 2 * (volume S).toReal = (∫ ζ in S, f ζ) ^ 2 / (volume S).toReal := by
          simp only [t]; field_simp [hVpos.ne']
        have h2t : 2 * t * (∫ ζ in S, f ζ) = 2 * ((∫ ζ in S, f ζ) ^ 2 / (volume S).toReal) := by
          simp only [t]; field_simp [hVpos.ne']
        rw [ht2, h2t] at h0
        have hdiv : (∫ ζ in S, f ζ) ^ 2 / (volume S).toReal ≤ ∫ ζ in S, (f ζ) ^ 2 := by linarith
        rwa [div_le_iff₀ hVpos, mul_comm] at hdiv
    rw [← Real.sqrt_mul ENNReal.toReal_nonneg]
    exact Real.le_sqrt_of_sq_le hsq_le
  -- Bound `C * √(volume S).toReal ≤ 9` using `volume (ball p (3ε)) = 9 * volume (ball 0 ε)`!
  have hvol_ball : ∀ (c : ℂ) (r : ℝ), 0 ≤ r →
      (volume (Metric.ball c r)).toReal = Real.pi * r ^ 2 := fun c r hr => by
    rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr]
    simp [mul_comm]
  have hV_eps : (volume (Metric.ball (0 : ℂ) ε)).toReal = Real.pi * ε ^ 2 :=
    hvol_ball 0 ε hε0.le
  have hV_S : (volume S).toReal ≤ 9 * (Real.pi * ε ^ 2) := by
    have h1 : volume S ≤ volume (Metric.ball p (3 * ε)) := measure_mono hS_sub_ball
    have h2 : (volume S).toReal ≤ (volume (Metric.ball p (3 * ε))).toReal :=
      ENNReal.toReal_mono measure_ball_lt_top.ne h1
    rw [hvol_ball p (3 * ε) (by linarith)] at h2
    linarith
  have hC_sqrt : C * Real.sqrt (volume S).toReal ≤ 9 := by
    have hpi1 : 1 ≤ Real.sqrt Real.pi := by
      rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
    have hsq_bound : Real.sqrt (volume S).toReal ≤ 3 * Real.sqrt Real.pi * ε := by
      have h1 : Real.sqrt (volume S).toReal ≤ Real.sqrt (9 * (Real.pi * ε ^ 2)) :=
        Real.sqrt_le_sqrt hV_S
      have h2 : Real.sqrt (9 * (Real.pi * ε ^ 2)) = 3 * Real.sqrt Real.pi * ε := by
        rw [show 9 * (Real.pi * ε ^ 2) = (3 * ε) ^ 2 * Real.pi by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
        ring
      linarith
    have hC_eq : C = 3 / (Real.pi * ε) := by
      simp only [C, hV_eps]; field_simp [Real.pi_pos.ne', hε0.ne']
    rw [hC_eq]
    calc (3 / (Real.pi * ε)) * Real.sqrt (volume S).toReal
        ≤ (3 / (Real.pi * ε)) * (3 * Real.sqrt Real.pi * ε) := by
            gcongr
      _ = 9 / Real.sqrt Real.pi := by
            have hsp : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
              Real.mul_self_sqrt Real.pi_pos.le
            have hsp_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
            field_simp [Real.pi_pos.ne', hε0.ne', hsp_ne]
            nlinarith [hsp]
      _ ≤ 9 := div_le_self (by norm_num) hpi1
  have htail_mono : Real.sqrt (∫ ζ in S, (f ζ) ^ 2) ≤
      Real.sqrt (∫ ζ in closedUnitDisk \ Metric.ball (0 : ℂ) (1 - 3 * ε), (f ζ) ^ 2) := by
    refine Real.sqrt_le_sqrt (setIntegral_mono_set ?_ (ae_of_all _ fun _ => sq_nonneg _)
      (Eventually.of_forall hS_sub_tail))
    exact (Lp.memLp f).integrable_sq.mono_measure (Measure.restrict_mono Set.diff_subset le_rfl)
  calc ∫ ζ in S, f ζ * stubWinDensity ε p ζ
      ≤ C * ∫ ζ in S, f ζ := hle1
    _ ≤ C * (Real.sqrt (volume S).toReal * Real.sqrt (∫ ζ in S, (f ζ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs hC_nn
    _ = (C * Real.sqrt (volume S).toReal) * Real.sqrt (∫ ζ in S, (f ζ) ^ 2) := (mul_assoc _ _ _).symm
    _ ≤ 9 * Real.sqrt (∫ ζ in closedUnitDisk \ Metric.ball (0 : ℂ) (1 - 3 * ε), (f ζ) ^ 2) :=
        mul_le_mul hC_sqrt htail_mono (Real.sqrt_nonneg _) (by norm_num)

/-- Tonelli pairing identity for `edgeWinDensity`: averaging `curveLength` of the shrunk-translated
curve over `w ∈ B(0, ε)` equals pairing `ρ` against `edgeWinDensity ε γ`. -/
lemma edgeWinDensity_pairing {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε < 1 / 8)
    (γ : PiecewiseC1 closedUnitDisk) {ρ : ℂ → ENNReal} (hρ : Measurable ρ) :
    (volume (Metric.ball (0 : ℂ) ε))⁻¹ *
      ∫⁻ w in Metric.ball (0 : ℂ) ε,
        ENNReal.ofReal (1 - 2 * ε) * curveLength (fun z => ρ ((1 - 2 * ε) • z + w)) γ =
      ∫⁻ ζ in closedUnitDisk, ρ ζ * ENNReal.ofReal (edgeWinDensity ε γ ζ) := by
  have hVpos : 0 < volume (Metric.ball (0 : ℂ) ε) := (volume_ball_complex_pos hε0).1
  have hVfin : volume (Metric.ball (0 : ℂ) ε) ≠ ⊤ := (volume_ball_complex_pos hε0).2.ne
  have hV_inv : (volume (Metric.ball (0 : ℂ) ε))⁻¹ =
      ENNReal.ofReal (volume (Metric.ball (0 : ℂ) ε)).toReal⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hVpos.ne' hVfin), ENNReal.ofReal_toReal hVfin]
  have hsub : ∀ i : Fin γ.nSeg, Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ) ⊆ Set.Icc 0 1 :=
    fun i t ht =>
      ⟨(γ.nodes_zero.symm.trans_le (γ.nodes_strictMono.monotone (Fin.zero_le i.castSucc))).trans ht.1.le,
        ht.2.le.trans ((γ.nodes_strictMono.monotone (Fin.le_last i.succ)).trans γ.nodes_last.le)⟩
  -- For each segment `i`, prove the Tonelli swap + translation `ζ = (1 - 2ε) γ(t) + w`
  have hseg : ∀ i : Fin γ.nSeg,
      (∫⁻ w in Metric.ball (0 : ℂ) ε,
        ∫⁻ t in Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ),
          ρ ((1 - 2 * ε) • γ.toFun t + w) * ENNReal.ofReal ‖γ.segDeriv i t‖) =
      ∫⁻ ζ in closedUnitDisk,
        ρ ζ * ENNReal.ofReal (∫ t in Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ),
          if ‖ζ - (1 - 2 * ε) • γ.toFun t‖ < ε then ‖γ.segDeriv i t‖ else 0) := by
    intro i
    let Ii := Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ)
    have hm_prod : AEMeasurable
        (fun p : ℂ × ℝ => ρ ((1 - 2 * ε) • γ.toFun p.2 + p.1) * ENNReal.ofReal ‖γ.segDeriv i p.2‖)
        ((volume.restrict (Metric.ball (0 : ℂ) ε)).prod (volume.restrict Ii)) := by
      have hm1 : AEMeasurable (fun p : ℂ × ℝ => (1 - 2 * ε) • γ.toFun p.2 + p.1)
          ((volume.restrict (Metric.ball (0 : ℂ) ε)).prod (volume.restrict Ii)) := by
        have hcont : ContinuousOn (fun p : ℂ × ℝ => (1 - 2 * ε) • γ.toFun p.2 + p.1)
            (Metric.ball (0 : ℂ) ε ×ˢ Ii) :=
          (((γ.continuousOn.mono (hsub i)).comp continuous_snd.continuousOn (fun p hp => hp.2)).const_smul (1 - 2 * ε)).add
            continuous_fst.continuousOn
        have hopen : IsOpen (Metric.ball (0 : ℂ) ε ×ˢ Ii) := Metric.isOpen_ball.prod isOpen_Ioo
        rw [Measure.prod_restrict]
        exact hcont.aemeasurable hopen.measurableSet
      have hm2 : AEMeasurable (fun p : ℂ × ℝ => ENNReal.ofReal ‖γ.segDeriv i p.2‖)
          ((volume.restrict (Metric.ball (0 : ℂ) ε)).prod (volume.restrict Ii)) := by
        have hcont : ContinuousOn (fun p : ℂ × ℝ => ENNReal.ofReal ‖γ.segDeriv i p.2‖)
            (Metric.ball (0 : ℂ) ε ×ˢ Ii) :=
          ENNReal.continuous_ofReal.comp_continuousOn
            (((γ.derivContinuous i).mono Set.Ioo_subset_Icc_self).norm.comp continuous_snd.continuousOn
              (fun p hp => hp.2))
        have hopen : IsOpen (Metric.ball (0 : ℂ) ε ×ˢ Ii) := Metric.isOpen_ball.prod isOpen_Ioo
        rw [Measure.prod_restrict]
        exact hcont.aemeasurable hopen.measurableSet
      exact (hρ.comp_aemeasurable hm1).mul hm2
    rw [lintegral_lintegral_swap hm_prod]
    -- Translate `w ↦ ζ = (1 - 2ε) γ(t) + w` for each `t ∈ Ii`
    have htr : ∀ t ∈ Ii,
        (∫⁻ w in Metric.ball (0 : ℂ) ε,
          ρ ((1 - 2 * ε) • γ.toFun t + w) * ENNReal.ofReal ‖γ.segDeriv i t‖) =
        ∫⁻ ζ in closedUnitDisk,
          ρ ζ * ENNReal.ofReal (if ‖ζ - (1 - 2 * ε) • γ.toFun t‖ < ε then ‖γ.segDeriv i t‖ else 0) := by
      intro t ht
      have hγt : γ.toFun t ∈ closedUnitDisk := γ.mapsTo t (hsub i ht)
      have hadd := MeasureTheory.lintegral_add_left_eq_self (μ := (volume : Measure ℂ))
        ((Metric.ball ((1 - 2 * ε) • γ.toFun t) ε).indicator
          (fun ζ => ρ ζ * ENNReal.ofReal ‖γ.segDeriv i t‖)) ((1 - 2 * ε) • γ.toFun t)
      have hind1 : ∀ w : ℂ,
          (Metric.ball ((1 - 2 * ε) • γ.toFun t) ε).indicator
            (fun ζ => ρ ζ * ENNReal.ofReal ‖γ.segDeriv i t‖) ((1 - 2 * ε) • γ.toFun t + w) =
          (Metric.ball (0 : ℂ) ε).indicator
            (fun w => ρ ((1 - 2 * ε) • γ.toFun t + w) * ENNReal.ofReal ‖γ.segDeriv i t‖) w := by
        intro w
        have hmem : (1 - 2 * ε) • γ.toFun t + w ∈ Metric.ball ((1 - 2 * ε) • γ.toFun t) ε ↔
            w ∈ Metric.ball (0 : ℂ) ε := by
          simp [Metric.mem_ball, dist_eq_norm]
        by_cases hw : w ∈ Metric.ball (0 : ℂ) ε
        · rw [Set.indicator_of_mem (hmem.mpr hw), Set.indicator_of_mem hw]
        · rw [Set.indicator_of_notMem (mt hmem.mp hw), Set.indicator_of_notMem hw]
      simp_rw [hind1] at hadd
      have hD_meas : MeasurableSet closedUnitDisk := measurableSet_closedBall
      rw [← lintegral_indicator measurableSet_ball, hadd, ← lintegral_indicator hD_meas]
      congr 1; ext ζ
      by_cases hball : ‖ζ - (1 - 2 * ε) • γ.toFun t‖ < ε
      · have hmem_b : ζ ∈ Metric.ball ((1 - 2 * ε) • γ.toFun t) ε := by
          rwa [Metric.mem_ball, dist_eq_norm]
        have hmem_D : ζ ∈ closedUnitDisk := by
          simp only [closedUnitDisk, Metric.mem_closedBall, dist_zero_right] at hγt ⊢
          have hrew : ζ = (1 - 2 * ε) • γ.toFun t + (ζ - (1 - 2 * ε) • γ.toFun t) := by abel
          rw [hrew]
          calc ‖(1 - 2 * ε) • γ.toFun t + (ζ - (1 - 2 * ε) • γ.toFun t)‖
              ≤ ‖(1 - 2 * ε) • γ.toFun t‖ + ‖ζ - (1 - 2 * ε) • γ.toFun t‖ := norm_add_le _ _
            _ = (1 - 2 * ε) * ‖γ.toFun t‖ + ‖ζ - (1 - 2 * ε) • γ.toFun t‖ := by
                rw [norm_smul, Real.norm_of_nonneg (by linarith)]
            _ ≤ (1 - 2 * ε) * 1 + ε := by nlinarith
            _ ≤ 1 := by linarith
        rw [Set.indicator_of_mem hmem_b, Set.indicator_of_mem hmem_D, if_pos hball]
      · have hnot_b : ζ ∉ Metric.ball ((1 - 2 * ε) • γ.toFun t) ε := by
          rwa [Metric.mem_ball, dist_eq_norm]
        rw [Set.indicator_of_notMem hnot_b]
        by_cases hmem_D : ζ ∈ closedUnitDisk
        · rw [Set.indicator_of_mem hmem_D, if_neg hball, ENNReal.ofReal_zero, mul_zero]
        · rw [Set.indicator_of_notMem hmem_D]
    rw [setLIntegral_congr_fun measurableSet_Ioo htr]
    -- Swap `t` and `ζ` back!
    let S : Set (ℝ × ℂ) := {p | ‖p.2 - (1 - 2 * ε) • γ.toFun p.1‖ < ε} ∩ (Ii ×ˢ closedUnitDisk)
    have hm_prod2 : AEMeasurable
        (fun p : ℝ × ℂ => ρ p.2 * ENNReal.ofReal (if ‖p.2 - (1 - 2 * ε) • γ.toFun p.1‖ < ε then ‖γ.segDeriv i p.1‖ else 0))
        ((volume.restrict Ii).prod (volume.restrict closedUnitDisk)) := by
      have hm_ρ : AEMeasurable (fun p : ℝ × ℂ => ρ p.2)
          ((volume.restrict Ii).prod (volume.restrict closedUnitDisk)) :=
        (hρ.comp measurable_snd).aemeasurable
      have hm_g : AEMeasurable
          (fun p : ℝ × ℂ => ENNReal.ofReal (if ‖p.2 - (1 - 2 * ε) • γ.toFun p.1‖ < ε then ‖γ.segDeriv i p.1‖ else 0))
          ((volume.restrict Ii).prod (volume.restrict closedUnitDisk)) := by
        have hopen_set : IsOpen ({p : ℝ × ℂ | ‖p.2 - (1 - 2 * ε) • γ.toFun p.1‖ < ε} ∩ (Ii ×ˢ Set.univ)) := by
          have hcont : ContinuousOn (fun p : ℝ × ℂ => ‖p.2 - (1 - 2 * ε) • γ.toFun p.1‖) (Ii ×ˢ Set.univ) :=
            (continuous_snd.continuousOn.sub
              (((γ.continuousOn.mono (hsub i)).comp continuous_fst.continuousOn (fun p hp => hp.1)).const_smul (1 - 2 * ε))).norm
          rw [Set.inter_comm]
          exact hcont.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_univ) isOpen_Iio
        have hcont_n : ContinuousOn (fun p : ℝ × ℂ => ENNReal.ofReal ‖γ.segDeriv i p.1‖)
            (Ii ×ˢ closedUnitDisk) :=
          ENNReal.continuous_ofReal.comp_continuousOn
            (((γ.derivContinuous i).mono Set.Ioo_subset_Icc_self).norm.comp continuous_fst.continuousOn
              (fun p hp => hp.1))
        rw [Measure.prod_restrict]
        have hm_n := hcont_n.aemeasurable (μ := volume.prod volume) (measurableSet_Ioo.prod measurableSet_closedBall)
        refine (hm_n.indicator hopen_set.measurableSet).congr ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_closedBall)] with p hp
        by_cases h : ‖p.2 - (1 - 2 * ε) • γ.toFun p.1‖ < ε
        · have hmem : p ∈ {p : ℝ × ℂ | ‖p.2 - (1 - 2 * ε) • γ.toFun p.1‖ < ε} ∩ (Ii ×ˢ Set.univ) :=
            ⟨h, hp.1, trivial⟩
          rw [Set.indicator_of_mem hmem, if_pos h]
        · rw [Set.indicator_of_notMem (fun hx => h hx.1), if_neg h, ENNReal.ofReal_zero]
      exact hm_ρ.mul hm_g
    rw [lintegral_lintegral_swap hm_prod2]
    congr 1; ext ζ
    have hm_t : AEMeasurable
        (fun t : ℝ => ENNReal.ofReal (if ‖ζ - (1 - 2 * ε) • γ.toFun t‖ < ε then ‖γ.segDeriv i t‖ else 0))
        (volume.restrict Ii) := by
      have hc_g : ContinuousOn (fun t => ‖ζ - (1 - 2 * ε) • γ.toFun t‖) Ii :=
        (continuousOn_const.sub ((γ.continuousOn.mono (hsub i)).const_smul (1 - 2 * ε))).norm
      have ho := hc_g.isOpen_inter_preimage isOpen_Ioo (isOpen_Iio (a := ε))
      have hm_n : AEMeasurable (fun t => ENNReal.ofReal ‖γ.segDeriv i t‖) (volume.restrict Ii) :=
        (ENNReal.continuous_ofReal.comp_continuousOn
          ((γ.derivContinuous i).mono Set.Ioo_subset_Icc_self).norm).aemeasurable measurableSet_Ioo
      refine (hm_n.indicator ho.measurableSet).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      by_cases h : ‖ζ - (1 - 2 * ε) • γ.toFun t‖ < ε
      · have hmem : t ∈ Ii ∩ (fun t => ‖ζ - (1 - 2 * ε) • γ.toFun t‖) ⁻¹' Set.Iio ε := ⟨ht, h⟩
        rw [Set.indicator_of_mem hmem, if_pos h]
      · rw [Set.indicator_of_notMem (fun hx => h hx.2), if_neg h, ENNReal.ofReal_zero]
    rw [lintegral_const_mul'' (ρ ζ) hm_t]
    congr 1
    have hint_t : IntegrableOn
        (fun t => if ‖ζ - (1 - 2 * ε) • γ.toFun t‖ < ε then ‖γ.segDeriv i t‖ else 0) Ii volume := by
      have hint_norm : IntegrableOn (fun t => ‖γ.segDeriv i t‖) Ii volume :=
        ((γ.derivContinuous i).norm.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
      have hm_r : AEStronglyMeasurable
          (fun t => if ‖ζ - (1 - 2 * ε) • γ.toFun t‖ < ε then ‖γ.segDeriv i t‖ else 0)
          (volume.restrict Ii) := by
        have hc_g : ContinuousOn (fun t => ‖ζ - (1 - 2 * ε) • γ.toFun t‖) Ii :=
          (continuousOn_const.sub ((γ.continuousOn.mono (hsub i)).const_smul (1 - 2 * ε))).norm
        have ho := hc_g.isOpen_inter_preimage isOpen_Ioo (isOpen_Iio (a := ε))
        refine (hint_norm.aestronglyMeasurable.indicator ho.measurableSet).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        by_cases h : ‖ζ - (1 - 2 * ε) • γ.toFun t‖ < ε
        · have hmem : t ∈ Ii ∩ (fun t => ‖ζ - (1 - 2 * ε) • γ.toFun t‖) ⁻¹' Set.Iio ε := ⟨ht, h⟩
          rw [Set.indicator_of_mem hmem, if_pos h]
        · rw [Set.indicator_of_notMem (fun hx => h hx.2), if_neg h]
      exact hint_norm.mono' hm_r (ae_of_all _ fun t => by split_ifs <;> simp)
    refine (ofReal_integral_eq_lintegral_ofReal hint_t (ae_of_all _ fun t => ?_)).symm
    change 0 ≤ if ‖ζ - (1 - 2 * ε) • γ.toFun t‖ < ε then ‖γ.segDeriv i t‖ else 0
    split_ifs <;> positivity
  -- Now sum `hseg` over `i : Fin γ.nSeg` and multiply by `(volume B(0, ε))⁻¹ * (1 - 2ε)`
  have hsum_w :
      (∫⁻ w in Metric.ball (0 : ℂ) ε,
        ENNReal.ofReal (1 - 2 * ε) * curveLength (fun z => ρ ((1 - 2 * ε) • z + w)) γ) =
      ENNReal.ofReal (1 - 2 * ε) *
        ∑ i : Fin γ.nSeg, ∫⁻ w in Metric.ball (0 : ℂ) ε,
          ∫⁻ t in Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ),
            ρ ((1 - 2 * ε) • γ.toFun t + w) * ENNReal.ofReal ‖γ.segDeriv i t‖ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    unfold curveLength
    rw [lintegral_finset_sum']
    intro i _
    have hm_prod : AEMeasurable
        (fun p : ℂ × ℝ => ρ ((1 - 2 * ε) • γ.toFun p.2 + p.1) * ENNReal.ofReal ‖γ.segDeriv i p.2‖)
        ((volume.restrict (Metric.ball (0 : ℂ) ε)).prod
          (volume.restrict (Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ)))) := by
      let Ii := Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ)
      have hopen : IsOpen (Metric.ball (0 : ℂ) ε ×ˢ Ii) := Metric.isOpen_ball.prod isOpen_Ioo
      have hcont1 : ContinuousOn (fun p : ℂ × ℝ => (1 - 2 * ε) • γ.toFun p.2 + p.1)
          (Metric.ball (0 : ℂ) ε ×ˢ Ii) :=
        (((γ.continuousOn.mono (hsub i)).comp continuous_snd.continuousOn (fun p hp => hp.2)).const_smul (1 - 2 * ε)).add
          continuous_fst.continuousOn
      have hcont2 : ContinuousOn (fun p : ℂ × ℝ => ENNReal.ofReal ‖γ.segDeriv i p.2‖)
          (Metric.ball (0 : ℂ) ε ×ˢ Ii) :=
        ENNReal.continuous_ofReal.comp_continuousOn
          (((γ.derivContinuous i).mono Set.Ioo_subset_Icc_self).norm.comp continuous_snd.continuousOn
            (fun p hp => hp.2))
      rw [Measure.prod_restrict]
      exact (hρ.comp_aemeasurable (hcont1.aemeasurable hopen.measurableSet)).mul
        (hcont2.aemeasurable hopen.measurableSet)
    exact hm_prod.lintegral_prod_right'
  rw [hsum_w]
  simp_rw [hseg]
  rw [← lintegral_finset_sum']
  swap
  · intro i _
    have hsm : StronglyMeasurable (fun ζ : ℂ =>
        ∫ t in Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ),
          if ‖ζ - (1 - 2 * ε) • γ.toFun t‖ < ε then ‖γ.segDeriv i t‖ else 0) := by
      let Ii := Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ)
      let S : Set (ℂ × ℝ) := {p | ‖p.1 - (1 - 2 * ε) • γ.toFun p.2‖ < ε} ∩ (Set.univ ×ˢ Ii)
      have hS_open : IsOpen S := by
        have hcont : ContinuousOn (fun p : ℂ × ℝ => ‖p.1 - (1 - 2 * ε) • γ.toFun p.2‖) (Set.univ ×ˢ Ii) :=
          (continuous_fst.continuousOn.sub
            (((γ.continuousOn.mono (hsub i)).comp continuous_snd.continuousOn (fun p hp => hp.2)).const_smul (1 - 2 * ε))).norm
        dsimp only [S]
        rw [Set.inter_comm]
        exact hcont.isOpen_inter_preimage (isOpen_univ.prod isOpen_Ioo) isOpen_Iio
      have hind_m : StronglyMeasurable
          (fun p : ℂ × ℝ => S.indicator (fun p : ℂ × ℝ => ‖γ.segDeriv i p.2‖) p) := by
        classical
        have hcont : ContinuousOn (fun p : ℂ × ℝ => ‖γ.segDeriv i p.2‖) S :=
          ((γ.derivContinuous i).mono Set.Ioo_subset_Icc_self).norm.comp continuous_snd.continuousOn
            (fun p hp => hp.2.2)
        refine Measurable.stronglyMeasurable (measurable_of_isOpen fun U hU => ?_)
        have hpre : (S.indicator (fun p : ℂ × ℝ => ‖γ.segDeriv i p.2‖)) ⁻¹' U =
            ((fun p : ℂ × ℝ => ‖γ.segDeriv i p.2‖) ⁻¹' U ∩ S) ∪ (if (0 : ℝ) ∈ U then Sᶜ else ∅) := by
          ext p
          by_cases hp : p ∈ S
          · simp [Set.indicator_of_mem hp, hp]
          · by_cases h0 : (0 : ℝ) ∈ U <;> simp [Set.indicator_of_notMem hp, hp, h0]
        rw [hpre, Set.inter_comm]
        refine (hcont.isOpen_inter_preimage hS_open hU).measurableSet.union ?_
        by_cases h0 : (0 : ℝ) ∈ U
        · rw [if_pos h0]; exact hS_open.measurableSet.compl
        · rw [if_neg h0]; exact MeasurableSet.empty
      have hint_m := hind_m.integral_prod_right' (ν := volume.restrict Ii)
      have heq : (fun ζ : ℂ => ∫ t in Ii, if ‖ζ - (1 - 2 * ε) • γ.toFun t‖ < ε then ‖γ.segDeriv i t‖ else 0) =
          fun ζ : ℂ => ∫ t in Ii, S.indicator (fun p : ℂ × ℝ => ‖γ.segDeriv i p.2‖) (ζ, t) := by
        ext ζ; refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        by_cases h : ‖ζ - (1 - 2 * ε) • γ.toFun t‖ < ε <;> simp [S, Set.indicator, h, ht]
      exact heq ▸ hint_m
    exact hρ.aemeasurable.mul (ENNReal.continuous_ofReal.measurable.comp hsm.measurable).aemeasurable
  rw [← mul_assoc, hV_inv, ← lintegral_const_mul' _ _ (by finiteness)]
  congr 1; ext ζ
  unfold edgeWinDensity
  rw [ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (by linarith)),
    ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg fun t => by split_ifs <;> positivity),
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Tonelli domination for `stubWinDensity` applied to `closedUnitDisk.indicator ρ`. -/
lemma stubWinDensity_pairing {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε < 1 / 8)
    {p : ℂ} (hp : ‖p‖ = 1) {ρ : ℂ → ENNReal} (hρ : Measurable ρ) :
    (volume (Metric.ball (0 : ℂ) ε))⁻¹ *
      ∫⁻ w in Metric.ball (0 : ℂ) ε,
        ∫⁻ s in Set.Ioo (0 : ℝ) (3 * ε), closedUnitDisk.indicator ρ ((1 - 2 * ε + s) • p + w) ≤
      ∫⁻ ζ in closedUnitDisk, ρ ζ * ENNReal.ofReal (stubWinDensity ε p ζ) := by
  have hVpos : 0 < volume (Metric.ball (0 : ℂ) ε) := (volume_ball_complex_pos hε0).1
  have hVfin : volume (Metric.ball (0 : ℂ) ε) ≠ ⊤ := (volume_ball_complex_pos hε0).2.ne
  have hV_inv : (volume (Metric.ball (0 : ℂ) ε))⁻¹ =
      ENNReal.ofReal (volume (Metric.ball (0 : ℂ) ε)).toReal⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hVpos.ne' hVfin), ENNReal.ofReal_toReal hVfin]
  have hρD : Measurable (closedUnitDisk.indicator ρ) := hρ.indicator measurableSet_closedBall
  have hm_prod : AEMeasurable
      (fun q : ℂ × ℝ => closedUnitDisk.indicator ρ ((1 - 2 * ε + q.2) • p + q.1))
      ((volume.restrict (Metric.ball (0 : ℂ) ε)).prod (volume.restrict (Set.Ioo (0 : ℝ) (3 * ε)))) :=
    (hρD.comp (by fun_prop)).aemeasurable
  rw [lintegral_lintegral_swap hm_prod]
  have htr : ∀ s : ℝ,
      (∫⁻ w in Metric.ball (0 : ℂ) ε, closedUnitDisk.indicator ρ ((1 - 2 * ε + s) • p + w)) =
      ∫⁻ ζ in closedUnitDisk,
        ρ ζ * ENNReal.ofReal (if ‖ζ - (1 - 2 * ε + s) • p‖ < ε then (1 : ℝ) else 0) := by
    intro s
    have hadd := MeasureTheory.lintegral_add_left_eq_self (μ := (volume : Measure ℂ))
      ((Metric.ball ((1 - 2 * ε + s) • p) ε).indicator (closedUnitDisk.indicator ρ))
      ((1 - 2 * ε + s) • p)
    have hind1 : ∀ w : ℂ,
        (Metric.ball ((1 - 2 * ε + s) • p) ε).indicator (closedUnitDisk.indicator ρ)
          ((1 - 2 * ε + s) • p + w) =
        (Metric.ball (0 : ℂ) ε).indicator
          (fun w => closedUnitDisk.indicator ρ ((1 - 2 * ε + s) • p + w)) w := by
      intro w
      have hmem : (1 - 2 * ε + s) • p + w ∈ Metric.ball ((1 - 2 * ε + s) • p) ε ↔
          w ∈ Metric.ball (0 : ℂ) ε := by simp [Metric.mem_ball, dist_eq_norm]
      by_cases hw : w ∈ Metric.ball (0 : ℂ) ε
      · rw [Set.indicator_of_mem (hmem.mpr hw), Set.indicator_of_mem hw]
      · rw [Set.indicator_of_notMem (mt hmem.mp hw), Set.indicator_of_notMem hw]
    simp_rw [hind1] at hadd
    have hD_meas : MeasurableSet closedUnitDisk := measurableSet_closedBall
    rw [← lintegral_indicator measurableSet_ball, hadd, ← lintegral_indicator hD_meas]
    congr 1; ext ζ
    by_cases hD : ζ ∈ closedUnitDisk
    · by_cases hball : ‖ζ - (1 - 2 * ε + s) • p‖ < ε
      · have hmem_b : ζ ∈ Metric.ball ((1 - 2 * ε + s) • p) ε := by rwa [Metric.mem_ball, dist_eq_norm]
        rw [Set.indicator_of_mem hmem_b, Set.indicator_of_mem hD, Set.indicator_of_mem hD,
          if_pos hball, ENNReal.ofReal_one, mul_one]
      · have hnot_b : ζ ∉ Metric.ball ((1 - 2 * ε + s) • p) ε := by rwa [Metric.mem_ball, dist_eq_norm]
        rw [Set.indicator_of_notMem hnot_b, Set.indicator_of_mem hD, if_neg hball, ENNReal.ofReal_zero, mul_zero]
    · rw [Set.indicator_of_notMem hD]
      by_cases hmem_b : ζ ∈ Metric.ball ((1 - 2 * ε + s) • p) ε
      · rw [Set.indicator_of_mem hmem_b, Set.indicator_of_notMem hD]
      · rw [Set.indicator_of_notMem hmem_b]
  simp_rw [htr]
  have hm_prod2 : AEMeasurable
      (fun q : ℝ × ℂ => ρ q.2 * ENNReal.ofReal (if ‖q.2 - (1 - 2 * ε + q.1) • p‖ < ε then (1 : ℝ) else 0))
      ((volume.restrict (Set.Ioo (0 : ℝ) (3 * ε))).prod (volume.restrict closedUnitDisk)) := by
    have hopen : IsOpen {q : ℝ × ℂ | ‖q.2 - (1 - 2 * ε + q.1) • p‖ < ε} :=
      isOpen_lt (by fun_prop) continuous_const
    have hm_ind : Measurable (fun q : ℝ × ℂ =>
        ENNReal.ofReal (if ‖q.2 - (1 - 2 * ε + q.1) • p‖ < ε then (1 : ℝ) else 0)) :=
      ENNReal.continuous_ofReal.measurable.comp
        (measurable_const.ite hopen.measurableSet measurable_const)
    exact (hρ.comp measurable_snd).aemeasurable.mul hm_ind.aemeasurable
  rw [lintegral_lintegral_swap hm_prod2, hV_inv, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_of_eq (lintegral_congr fun ζ => ?_)
  have hopen_s : IsOpen {s : ℝ | ‖ζ - (1 - 2 * ε + s) • p‖ < ε} :=
    isOpen_lt (by fun_prop) continuous_const
  have hm_s : AEMeasurable
      (fun s : ℝ => ENNReal.ofReal (if ‖ζ - (1 - 2 * ε + s) • p‖ < ε then (1 : ℝ) else 0))
      (volume.restrict (Set.Ioo (0 : ℝ) (3 * ε))) :=
    (ENNReal.continuous_ofReal.measurable.comp
      (measurable_const.ite hopen_s.measurableSet measurable_const)).aemeasurable
  rw [lintegral_const_mul'' (ρ ζ) hm_s]
  have hint_s : IntegrableOn
      (fun s : ℝ => if ‖ζ - (1 - 2 * ε + s) • p‖ < ε then (1 : ℝ) else 0)
      (Set.Ioo (0 : ℝ) (3 * ε)) volume := by
    have hm : Measurable (fun s : ℝ => if ‖ζ - (1 - 2 * ε + s) • p‖ < ε then (1 : ℝ) else 0) :=
      measurable_const.ite hopen_s.measurableSet measurable_const
    have hvol_lt : volume (Set.Ioo (0 : ℝ) (3 * ε)) < ⊤ := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
    exact (integrableOn_const (C := (1 : ℝ)) hvol_lt.ne).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun s => by split_ifs <;> simp)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_s (ae_of_all _ fun s => by
    change 0 ≤ if ‖ζ - (1 - 2 * ε + s) • p‖ < ε then (1 : ℝ) else 0; split_ifs <;> norm_num)]
  unfold stubWinDensity
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg)]
  ring

/-- The full window-average density `g_Γ` of an H-graph `Γ` (whose 4 leaves are at distance `≥ r`
from the 4 corners) is a genuine `IsMeanLengthDensity` in `L²(closedUnitDisk)`. -/
noncomputable def hGraphWinDensity (ε : ℝ) (Γ : HGraph closedUnitDisk (boundaryArc θ)) (ζ : ℂ) : ℝ :=
  edgeWinDensity ε Γ.e0 ζ + edgeWinDensity ε Γ.e1 ζ + edgeWinDensity ε Γ.e2 ζ +
    edgeWinDensity ε Γ.e3 ζ + edgeWinDensity ε Γ.e4 ζ +
    stubWinDensity ε (Γ.e1.toFun 0) ζ + stubWinDensity ε (Γ.e2.toFun 0) ζ +
    stubWinDensity ε (Γ.e3.toFun 1) ζ + stubWinDensity ε (Γ.e4.toFun 1) ζ

lemma hGraphWinDensity_memLp {θ : Fin 4 → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε < 1 / 8)
    (Γ : HGraph closedUnitDisk (boundaryArc θ)) :
    MemLp (hGraphWinDensity ε Γ) 2 (volume.restrict closedUnitDisk) := by
  unfold hGraphWinDensity
  exact ((((((((edgeWinDensity_memLp hε0 hε8 Γ.e0).add (edgeWinDensity_memLp hε0 hε8 Γ.e1)).add
    (edgeWinDensity_memLp hε0 hε8 Γ.e2)).add (edgeWinDensity_memLp hε0 hε8 Γ.e3)).add
    (edgeWinDensity_memLp hε0 hε8 Γ.e4)).add (stubWinDensity_memLp hε0 _)).add
    (stubWinDensity_memLp hε0 _)).add (stubWinDensity_memLp hε0 _)).add
    (stubWinDensity_memLp hε0 _)

lemma windowAvg_isMeanLengthDensity {θ : Fin 4 → ℝ} (hθ : ValidAngles θ)
    (Γ : HGraph closedUnitDisk (boundaryArc θ)) {r ε : ℝ}
    (hε0 : 0 < ε) (hε8 : ε < 1 / 8) (h6ε : 6 * ε ≤ r)
    (hfar1 : ∀ j : Fin 4, r ≤ ‖Γ.e1.toFun 0 - Complex.exp (↑(θ j) * Complex.I)‖)
    (hfar2 : ∀ j : Fin 4, r ≤ ‖Γ.e2.toFun 0 - Complex.exp (↑(θ j) * Complex.I)‖)
    (hfar3 : ∀ j : Fin 4, r ≤ ‖Γ.e3.toFun 1 - Complex.exp (↑(θ j) * Complex.I)‖)
    (hfar4 : ∀ j : Fin 4, r ≤ ‖Γ.e4.toFun 1 - Complex.exp (↑(θ j) * Complex.I)‖) :
    IsMeanLengthDensity closedUnitDisk (boundaryArc θ)
      ((hGraphWinDensity_memLp hε0 hε8 Γ).toLp (hGraphWinDensity ε Γ)) := by
  have hVpos : 0 < volume (Metric.ball (0 : ℂ) ε) := (volume_ball_complex_pos hε0).1
  have hVfin : volume (Metric.ball (0 : ℂ) ε) ≠ ⊤ := (volume_ball_complex_pos hε0).2.ne
  refine ⟨?_, fun ρ hρ => ?_⟩
  · filter_upwards [(hGraphWinDensity_memLp hε0 hε8 Γ).coeFn_toLp] with ζ hζ
    show (0 : ℝ) ≤ ((hGraphWinDensity_memLp hε0 hε8 Γ).toLp (hGraphWinDensity ε Γ)) ζ
    rw [hζ]; unfold hGraphWinDensity
    linarith [edgeWinDensity_nonneg hε0 hε8 Γ.e0 ζ, edgeWinDensity_nonneg hε0 hε8 Γ.e1 ζ,
      edgeWinDensity_nonneg hε0 hε8 Γ.e2 ζ, edgeWinDensity_nonneg hε0 hε8 Γ.e3 ζ,
      edgeWinDensity_nonneg hε0 hε8 Γ.e4 ζ, stubWinDensity_nonneg (ε := ε) (Γ.e1.toFun 0) ζ,
      stubWinDensity_nonneg (ε := ε) (Γ.e2.toFun 0) ζ, stubWinDensity_nonneg (ε := ε) (Γ.e3.toFun 1) ζ,
      stubWinDensity_nonneg (ε := ε) (Γ.e4.toFun 1) ζ]
  · -- Average `hGraphLength ρ (windowHGraph ... w hw)` over `w ∈ B(0, ε)`!
    have hlow : familyLength closedUnitDisk (boundaryArc θ) ρ ≤
        (volume (Metric.ball (0 : ℂ) ε))⁻¹ *
          ∫⁻ w in Metric.ball (0 : ℂ) ε,
            (if hw : ‖w‖ < ε then
              hGraphLength ρ (windowHGraph hθ Γ hε0 hε8 h6ε hfar1 hfar2 hfar3 hfar4 w hw)
            else 0) := by
      have hconst : familyLength closedUnitDisk (boundaryArc θ) ρ =
          (volume (Metric.ball (0 : ℂ) ε))⁻¹ *
            ∫⁻ _ in Metric.ball (0 : ℂ) ε, familyLength closedUnitDisk (boundaryArc θ) ρ := by
        rw [setLIntegral_const, mul_comm (familyLength _ _ _), ← mul_assoc,
          ENNReal.inv_mul_cancel hVpos.ne' hVfin, one_mul]
      rw [hconst]
      refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_ball fun w hw => ?_)
      have hwn : ‖w‖ < ε := by simpa [Metric.mem_ball, dist_zero_right] using hw
      rw [dif_pos hwn]
      exact iInf_le _ _
    -- Bound the stub `curveLength` for each leaf `p` and `w ∈ B(0, ε)` by `∫⁻ s in Ioo 0 (3ε), closedUnitDisk.indicator ρ ((1 - 2ε + s) • p + w)`
    have hstub_le : ∀ {p : ℂ} (hp : ‖p‖ = 1) {w : ℂ} (hw : ‖w‖ < ε)
        (hq_mem : (1 - 2 * ε) • p + w ∈ closedUnitDisk)
        (he_mem : stubEndpoint ε p w ∈ closedUnitDisk),
        curveLength ρ (lineSegment closedUnitDisk_convex hq_mem he_mem) ≤
          ∫⁻ s in Set.Ioo (0 : ℝ) (3 * ε), closedUnitDisk.indicator ρ ((1 - 2 * ε + s) • p + w) := by
      intro p hp w hw hq_mem he_mem
      have hs := stub_properties hε0 hε8 hp hw
      have hlen_eq : curveLength ρ (lineSegment closedUnitDisk_convex hq_mem he_mem) =
          ∫⁻ s in Set.Ioo (0 : ℝ) (stubLen ε p w), ρ (((1 - 2 * ε) • p + w) + s • p) :=
        curveLength_lineSegment_arclength closedUnitDisk_convex hs.1.le hp hq_mem he_mem hρ
      rw [hlen_eq]
      calc ∫⁻ s in Set.Ioo (0 : ℝ) (stubLen ε p w), ρ (((1 - 2 * ε) • p + w) + s • p)
          = ∫⁻ s in Set.Ioo (0 : ℝ) (stubLen ε p w),
              closedUnitDisk.indicator ρ ((1 - 2 * ε + s) • p + w) := by
              refine setLIntegral_congr_fun measurableSet_Ioo fun s hs' => ?_
              have hpt : ((1 - 2 * ε) • p + w) + s • p = (1 - 2 * ε + s) • p + w := by module
              have hmemD : (1 - 2 * ε + s) • p + w ∈ closedUnitDisk := by
                rw [← hpt]
                have hconv := closedUnitDisk_convex hq_mem he_mem
                  (sub_nonneg.mpr (div_le_one_of_le₀ hs'.2.le hs.1.le))
                  (div_nonneg hs'.1.le hs.1.le) (sub_add_cancel 1 _)
                have heq_conv : (1 - s / stubLen ε p w) • ((1 - 2 * ε) • p + w) +
                    (s / stubLen ε p w) • stubEndpoint ε p w = ((1 - 2 * ε) • p + w) + s • p := by
                  unfold stubEndpoint
                  rw [smul_add, smul_add, smul_smul, smul_smul, div_mul_cancel₀ s hs.1.ne']
                  module
                rwa [heq_conv] at hconv
              rw [hpt, Set.indicator_of_mem hmemD]
        _ ≤ ∫⁻ s in Set.Ioo (0 : ℝ) (3 * ε),
              closedUnitDisk.indicator ρ ((1 - 2 * ε + s) • p + w) :=
            lintegral_mono_set (Set.Ioo_subset_Ioo_right hs.2.1)
    have hstub_rev_le : ∀ {p : ℂ} (hp : ‖p‖ = 1) {w : ℂ} (hw : ‖w‖ < ε)
        (hq_mem : (1 - 2 * ε) • p + w ∈ closedUnitDisk)
        (he_mem : stubEndpoint ε p w ∈ closedUnitDisk),
        curveLength ρ (lineSegment closedUnitDisk_convex he_mem hq_mem) ≤
          ∫⁻ s in Set.Ioo (0 : ℝ) (3 * ε), closedUnitDisk.indicator ρ ((1 - 2 * ε + s) • p + w) := by
      intro p hp w hw hq_mem he_mem
      have hsymm : curveLength ρ (lineSegment closedUnitDisk_convex he_mem hq_mem) =
          curveLength ρ (lineSegment closedUnitDisk_convex hq_mem he_mem) := by
        rw [curveLength_lineSegment, curveLength_lineSegment, norm_sub_rev]
        have hsub := MeasureTheory.lintegral_sub_left_eq_self (μ := (volume : Measure ℝ))
          ((Set.Ioo (0 : ℝ) 1).indicator
            (fun u => ρ ((1 - u) • ((1 - 2 * ε) • p + w) + u • stubEndpoint ε p w) *
              ENNReal.ofReal ‖stubEndpoint ε p w - ((1 - 2 * ε) • p + w)‖)) 1
        have hind : ∀ t : ℝ,
            (Set.Ioo (0 : ℝ) 1).indicator
              (fun u => ρ ((1 - u) • ((1 - 2 * ε) • p + w) + u • stubEndpoint ε p w) *
                ENNReal.ofReal ‖stubEndpoint ε p w - ((1 - 2 * ε) • p + w)‖) (1 - t) =
            (Set.Ioo (0 : ℝ) 1).indicator
              (fun t => ρ ((1 - t) • stubEndpoint ε p w + t • ((1 - 2 * ε) • p + w)) *
                ENNReal.ofReal ‖stubEndpoint ε p w - ((1 - 2 * ε) • p + w)‖) t := by
          intro t
          have hpt : (1 - (1 - t)) • ((1 - 2 * ε) • p + w) + (1 - t) • stubEndpoint ε p w =
              (1 - t) • stubEndpoint ε p w + t • ((1 - 2 * ε) • p + w) := by rw [sub_sub_cancel]; abel
          by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
          · have h1t : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
            rw [Set.indicator_of_mem h1t, Set.indicator_of_mem ht, hpt]
          · have h1t : 1 - t ∉ Set.Ioo (0 : ℝ) 1 := fun h => ht ⟨by linarith [h.2], by linarith [h.1]⟩
            rw [Set.indicator_of_notMem h1t, Set.indicator_of_notMem ht]
        simp_rw [hind] at hsub
        rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo, hsub]
      rw [hsymm]
      exact hstub_le hp hw hq_mem he_mem
    -- Pointwise upper bound on `hGraphLength ρ (windowHGraph ... w hw)`
    have hpt_le : ∀ w ∈ Metric.ball (0 : ℂ) ε,
        (if hw : ‖w‖ < ε then
          hGraphLength ρ (windowHGraph hθ Γ hε0 hε8 h6ε hfar1 hfar2 hfar3 hfar4 w hw)
        else 0) ≤
        ENNReal.ofReal (1 - 2 * ε) * curveLength (fun z => ρ ((1 - 2 * ε) • z + w)) Γ.e0 +
        ENNReal.ofReal (1 - 2 * ε) * curveLength (fun z => ρ ((1 - 2 * ε) • z + w)) Γ.e1 +
        ENNReal.ofReal (1 - 2 * ε) * curveLength (fun z => ρ ((1 - 2 * ε) • z + w)) Γ.e2 +
        ENNReal.ofReal (1 - 2 * ε) * curveLength (fun z => ρ ((1 - 2 * ε) • z + w)) Γ.e3 +
        ENNReal.ofReal (1 - 2 * ε) * curveLength (fun z => ρ ((1 - 2 * ε) • z + w)) Γ.e4 +
        (∫⁻ s in Set.Ioo (0 : ℝ) (3 * ε), closedUnitDisk.indicator ρ ((1 - 2 * ε + s) • Γ.e1.toFun 0 + w)) +
        (∫⁻ s in Set.Ioo (0 : ℝ) (3 * ε), closedUnitDisk.indicator ρ ((1 - 2 * ε + s) • Γ.e2.toFun 0 + w)) +
        (∫⁻ s in Set.Ioo (0 : ℝ) (3 * ε), closedUnitDisk.indicator ρ ((1 - 2 * ε + s) • Γ.e3.toFun 1 + w)) +
        (∫⁻ s in Set.Ioo (0 : ℝ) (3 * ε), closedUnitDisk.indicator ρ ((1 - 2 * ε + s) • Γ.e4.toFun 1 + w)) := by
      intro w hw
      have hwn : ‖w‖ < ε := by simpa [Metric.mem_ball, dist_zero_right] using hw
      rw [dif_pos hwn]
      unfold hGraphLength windowHGraph
      dsimp only
      rw [curveLength_affinePC1 (by linarith) w Γ.e0 _ ρ,
        curveLength_prependSegment, curveLength_affinePC1 (by linarith) w Γ.e1 _ ρ,
        curveLength_prependSegment, curveLength_affinePC1 (by linarith) w Γ.e2 _ ρ,
        curveLength_appendSegment, curveLength_affinePC1 (by linarith) w Γ.e3 _ ρ,
        curveLength_appendSegment, curveLength_affinePC1 (by linarith) w Γ.e4 _ ρ]
      have hrearr :
          ∀ a0 a1 a2 a3 a4 b1 b2 b3 b4 : ENNReal,
            a0 + (b1 + a1) + (b2 + a2) + (a3 + b3) + (a4 + b4) =
              a0 + a1 + a2 + a3 + a4 + b1 + b2 + b3 + b4 := fun _ _ _ _ _ _ _ _ _ => by ring
      rw [hrearr]
      gcongr
      · exact hstub_rev_le (boundaryArc_norm_eq_one Γ.e1_start) hwn _ _
      · exact hstub_rev_le (boundaryArc_norm_eq_one Γ.e2_start) hwn _ _
      · exact hstub_le (boundaryArc_norm_eq_one Γ.e3_end) hwn _ _
      · exact hstub_le (boundaryArc_norm_eq_one Γ.e4_end) hwn _ _
    -- Integrate `hpt_le` over `w ∈ B(0, ε)`, split sum, and apply `edgeWinDensity_pairing` + `stubWinDensity_pairing`!
    have hmeas_edge : ∀ (γ : PiecewiseC1 closedUnitDisk),
        AEMeasurable (fun w : ℂ => ENNReal.ofReal (1 - 2 * ε) *
          curveLength (fun z => ρ ((1 - 2 * ε) • z + w)) γ)
          (volume.restrict (Metric.ball (0 : ℂ) ε)) := by
      intro γ
      refine AEMeasurable.const_mul ?_ _
      unfold curveLength
      refine Finset.aemeasurable_fun_sum Finset.univ fun i _ => ?_
      let Ii := Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ)
      have hsub : Ii ⊆ Set.Icc 0 1 := fun t ht =>
        ⟨(γ.nodes_zero.symm.trans_le (γ.nodes_strictMono.monotone (Fin.zero_le i.castSucc))).trans ht.1.le,
          ht.2.le.trans ((γ.nodes_strictMono.monotone (Fin.le_last i.succ)).trans γ.nodes_last.le)⟩
      have hopen : IsOpen (Metric.ball (0 : ℂ) ε ×ˢ Ii) := Metric.isOpen_ball.prod isOpen_Ioo
      have hcont1 : ContinuousOn (fun p : ℂ × ℝ => (1 - 2 * ε) • γ.toFun p.2 + p.1)
          (Metric.ball (0 : ℂ) ε ×ˢ Ii) :=
        (((γ.continuousOn.mono hsub).comp continuous_snd.continuousOn (fun p hp => hp.2)).const_smul (1 - 2 * ε)).add
          continuous_fst.continuousOn
      have hcont2 : ContinuousOn (fun p : ℂ × ℝ => ENNReal.ofReal ‖γ.segDeriv i p.2‖)
          (Metric.ball (0 : ℂ) ε ×ˢ Ii) :=
        ENNReal.continuous_ofReal.comp_continuousOn
          (((γ.derivContinuous i).mono Set.Ioo_subset_Icc_self).norm.comp continuous_snd.continuousOn
            (fun p hp => hp.2))
      have hm_prod : AEMeasurable
          (fun p : ℂ × ℝ => ρ ((1 - 2 * ε) • γ.toFun p.2 + p.1) * ENNReal.ofReal ‖γ.segDeriv i p.2‖)
          ((volume.restrict (Metric.ball (0 : ℂ) ε)).prod (volume.restrict Ii)) := by
        rw [Measure.prod_restrict]
        exact (hρ.comp_aemeasurable (hcont1.aemeasurable hopen.measurableSet)).mul
          (hcont2.aemeasurable hopen.measurableSet)
      exact hm_prod.lintegral_prod_right'
    have hmeas_stub : ∀ (p : ℂ),
        AEMeasurable (fun w : ℂ => ∫⁻ s in Set.Ioo (0 : ℝ) (3 * ε),
          closedUnitDisk.indicator ρ ((1 - 2 * ε + s) • p + w))
          (volume.restrict (Metric.ball (0 : ℂ) ε)) := fun p => by
      have hm_map : Measurable (fun q : ℂ × ℝ => (1 - 2 * ε + q.2) • p + q.1) :=
        ((measurable_const.add measurable_snd).smul_const p).add measurable_fst
      have hm_prod : AEMeasurable
          (fun q : ℂ × ℝ => closedUnitDisk.indicator ρ ((1 - 2 * ε + q.2) • p + q.1))
          ((volume.restrict (Metric.ball (0 : ℂ) ε)).prod (volume.restrict (Set.Ioo (0 : ℝ) (3 * ε)))) :=
        ((hρ.indicator measurableSet_closedBall).comp hm_map).aemeasurable
      exact hm_prod.lintegral_prod_right'
    have hsum_int :
        (volume (Metric.ball (0 : ℂ) ε))⁻¹ *
          ∫⁻ w in Metric.ball (0 : ℂ) ε,
            (if hw : ‖w‖ < ε then
              hGraphLength ρ (windowHGraph hθ Γ hε0 hε8 h6ε hfar1 hfar2 hfar3 hfar4 w hw)
            else 0) ≤
        (∫⁻ ζ in closedUnitDisk, ρ ζ * ENNReal.ofReal (edgeWinDensity ε Γ.e0 ζ)) +
        (∫⁻ ζ in closedUnitDisk, ρ ζ * ENNReal.ofReal (edgeWinDensity ε Γ.e1 ζ)) +
        (∫⁻ ζ in closedUnitDisk, ρ ζ * ENNReal.ofReal (edgeWinDensity ε Γ.e2 ζ)) +
        (∫⁻ ζ in closedUnitDisk, ρ ζ * ENNReal.ofReal (edgeWinDensity ε Γ.e3 ζ)) +
        (∫⁻ ζ in closedUnitDisk, ρ ζ * ENNReal.ofReal (edgeWinDensity ε Γ.e4 ζ)) +
        (∫⁻ ζ in closedUnitDisk, ρ ζ * ENNReal.ofReal (stubWinDensity ε (Γ.e1.toFun 0) ζ)) +
        (∫⁻ ζ in closedUnitDisk, ρ ζ * ENNReal.ofReal (stubWinDensity ε (Γ.e2.toFun 0) ζ)) +
        (∫⁻ ζ in closedUnitDisk, ρ ζ * ENNReal.ofReal (stubWinDensity ε (Γ.e3.toFun 1) ζ)) +
        (∫⁻ ζ in closedUnitDisk, ρ ζ * ENNReal.ofReal (stubWinDensity ε (Γ.e4.toFun 1) ζ)) := by
      calc _ ≤ (volume (Metric.ball (0 : ℂ) ε))⁻¹ *
              ∫⁻ w in Metric.ball (0 : ℂ) ε,
                (ENNReal.ofReal (1 - 2 * ε) * curveLength (fun z => ρ ((1 - 2 * ε) • z + w)) Γ.e0 +
                 ENNReal.ofReal (1 - 2 * ε) * curveLength (fun z => ρ ((1 - 2 * ε) • z + w)) Γ.e1 +
                 ENNReal.ofReal (1 - 2 * ε) * curveLength (fun z => ρ ((1 - 2 * ε) • z + w)) Γ.e2 +
                 ENNReal.ofReal (1 - 2 * ε) * curveLength (fun z => ρ ((1 - 2 * ε) • z + w)) Γ.e3 +
                 ENNReal.ofReal (1 - 2 * ε) * curveLength (fun z => ρ ((1 - 2 * ε) • z + w)) Γ.e4 +
                 (∫⁻ s in Set.Ioo (0 : ℝ) (3 * ε), closedUnitDisk.indicator ρ ((1 - 2 * ε + s) • Γ.e1.toFun 0 + w)) +
                 (∫⁻ s in Set.Ioo (0 : ℝ) (3 * ε), closedUnitDisk.indicator ρ ((1 - 2 * ε + s) • Γ.e2.toFun 0 + w)) +
                 (∫⁻ s in Set.Ioo (0 : ℝ) (3 * ε), closedUnitDisk.indicator ρ ((1 - 2 * ε + s) • Γ.e3.toFun 1 + w)) +
                 (∫⁻ s in Set.Ioo (0 : ℝ) (3 * ε), closedUnitDisk.indicator ρ ((1 - 2 * ε + s) • Γ.e4.toFun 1 + w))) := by
              exact mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_ball hpt_le)
        _ ≤ _ := by
              rw [lintegral_add_right' _ (hmeas_stub _),
                lintegral_add_right' _ (hmeas_stub _),
                lintegral_add_right' _ (hmeas_stub _),
                lintegral_add_right' _ (hmeas_stub _),
                lintegral_add_right' _ (hmeas_edge Γ.e4),
                lintegral_add_right' _ (hmeas_edge Γ.e3),
                lintegral_add_right' _ (hmeas_edge Γ.e2),
                lintegral_add_right' _ (hmeas_edge Γ.e1)]
              simp only [mul_add]
              rw [edgeWinDensity_pairing hε0 hε8 Γ.e0 hρ, edgeWinDensity_pairing hε0 hε8 Γ.e1 hρ,
                edgeWinDensity_pairing hε0 hε8 Γ.e2 hρ, edgeWinDensity_pairing hε0 hε8 Γ.e3 hρ,
                edgeWinDensity_pairing hε0 hε8 Γ.e4 hρ]
              gcongr
              · exact stubWinDensity_pairing hε0 hε8 (boundaryArc_norm_eq_one Γ.e1_start) hρ
              · exact stubWinDensity_pairing hε0 hε8 (boundaryArc_norm_eq_one Γ.e2_start) hρ
              · exact stubWinDensity_pairing hε0 hε8 (boundaryArc_norm_eq_one Γ.e3_end) hρ
              · exact stubWinDensity_pairing hε0 hε8 (boundaryArc_norm_eq_one Γ.e4_end) hρ
    -- Recombine the 9 integrals on `closedUnitDisk` into `∫⁻ ζ in closedUnitDisk, ρ ζ * ENNReal.ofReal (toLp (hGraphWinDensity ε Γ) ζ)`
    have hrecomb :
        (∫⁻ ζ in closedUnitDisk, ρ ζ * ENNReal.ofReal (edgeWinDensity ε Γ.e0 ζ)) +
        (∫⁻ ζ in closedUnitDisk, ρ ζ * ENNReal.ofReal (edgeWinDensity ε Γ.e1 ζ)) +
        (∫⁻ ζ in closedUnitDisk, ρ ζ * ENNReal.ofReal (edgeWinDensity ε Γ.e2 ζ)) +
        (∫⁻ ζ in closedUnitDisk, ρ ζ * ENNReal.ofReal (edgeWinDensity ε Γ.e3 ζ)) +
        (∫⁻ ζ in closedUnitDisk, ρ ζ * ENNReal.ofReal (edgeWinDensity ε Γ.e4 ζ)) +
        (∫⁻ ζ in closedUnitDisk, ρ ζ * ENNReal.ofReal (stubWinDensity ε (Γ.e1.toFun 0) ζ)) +
        (∫⁻ ζ in closedUnitDisk, ρ ζ * ENNReal.ofReal (stubWinDensity ε (Γ.e2.toFun 0) ζ)) +
        (∫⁻ ζ in closedUnitDisk, ρ ζ * ENNReal.ofReal (stubWinDensity ε (Γ.e3.toFun 1) ζ)) +
        (∫⁻ ζ in closedUnitDisk, ρ ζ * ENNReal.ofReal (stubWinDensity ε (Γ.e4.toFun 1) ζ)) =
        ∫⁻ ζ in closedUnitDisk,
          ρ ζ * ENNReal.ofReal (((hGraphWinDensity_memLp hε0 hε8 Γ).toLp (hGraphWinDensity ε Γ)) ζ) := by
      have hm_e : ∀ γ, AEMeasurable (fun ζ => ρ ζ * ENNReal.ofReal (edgeWinDensity ε γ ζ))
          (volume.restrict closedUnitDisk) := fun γ =>
        hρ.aemeasurable.mul (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          (edgeWinDensity_aestronglyMeasurable γ).aemeasurable)
      have hm_s : ∀ p, AEMeasurable (fun ζ => ρ ζ * ENNReal.ofReal (stubWinDensity ε p ζ))
          (volume.restrict closedUnitDisk) := fun p =>
        hρ.aemeasurable.mul (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          (stubWinDensity_memLp hε0 p).aestronglyMeasurable.aemeasurable)
      rw [← lintegral_add_right' _ (hm_e Γ.e1),
        ← lintegral_add_right' _ (hm_e Γ.e2),
        ← lintegral_add_right' _ (hm_e Γ.e3),
        ← lintegral_add_right' _ (hm_e Γ.e4),
        ← lintegral_add_right' _ (hm_s (Γ.e1.toFun 0)),
        ← lintegral_add_right' _ (hm_s (Γ.e2.toFun 0)),
        ← lintegral_add_right' _ (hm_s (Γ.e3.toFun 1)),
        ← lintegral_add_right' _ (hm_s (Γ.e4.toFun 1))]
      refine lintegral_congr_ae ?_
      filter_upwards [(hGraphWinDensity_memLp hε0 hε8 Γ).coeFn_toLp] with ζ hζ
      rw [hζ]; unfold hGraphWinDensity
      have hn0 := edgeWinDensity_nonneg hε0 hε8 Γ.e0 ζ
      have hn1 := edgeWinDensity_nonneg hε0 hε8 Γ.e1 ζ
      have hn2 := edgeWinDensity_nonneg hε0 hε8 Γ.e2 ζ
      have hn3 := edgeWinDensity_nonneg hε0 hε8 Γ.e3 ζ
      have hn4 := edgeWinDensity_nonneg hε0 hε8 Γ.e4 ζ
      have hs1 := stubWinDensity_nonneg (ε := ε) (Γ.e1.toFun 0) ζ
      have hs2 := stubWinDensity_nonneg (ε := ε) (Γ.e2.toFun 0) ζ
      have hs3 := stubWinDensity_nonneg (ε := ε) (Γ.e3.toFun 1) ζ
      have hs4 := stubWinDensity_nonneg (ε := ε) (Γ.e4.toFun 1) ζ
      repeat rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      ring
    exact (hlow.trans hsum_int).trans_eq hrecomb

/-! ## Section 5c: Nonzero mean-length density, logarithmic collars, and extremal length identity -/

/-- The midpoint angle of the `k`-th boundary arc for `ValidAngles θ`. -/
noncomputable def arcMidAngle (θ : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  match k with
  | ⟨0, _⟩ => (θ 0 + θ 1) / 2
  | ⟨1, _⟩ => (θ 1 + θ 2) / 2
  | ⟨2, _⟩ => (θ 2 + θ 3) / 2
  | ⟨3, _⟩ => (θ 3 + (θ 0 + 2 * Real.pi)) / 2

lemma arcMidPoint_mem_boundaryArc {θ : Fin 4 → ℝ} (hθ : ValidAngles θ) (k : Fin 4) :
    Complex.exp (↑(arcMidAngle θ k) * Complex.I) ∈ boundaryArc θ k := by
  fin_cases k
  · refine ⟨(θ 0 + θ 1) / 2, ?_, rfl⟩
    simp only [boundaryArc, Fin.isValue]
    change (θ 0 + θ 1) / 2 ∈ Set.Icc (θ 0) (θ 1)
    exact ⟨by linarith [hθ.1], by linarith [hθ.1]⟩
  · refine ⟨(θ 1 + θ 2) / 2, ?_, rfl⟩
    change (θ 1 + θ 2) / 2 ∈ Set.Icc (θ 1) (θ 2)
    exact ⟨by linarith [hθ.2.1], by linarith [hθ.2.1]⟩
  · refine ⟨(θ 2 + θ 3) / 2, ?_, rfl⟩
    change (θ 2 + θ 3) / 2 ∈ Set.Icc (θ 2) (θ 3)
    exact ⟨by linarith [hθ.2.2.1], by linarith [hθ.2.2.1]⟩
  · refine ⟨(θ 3 + (θ 0 + 2 * Real.pi)) / 2, ?_, rfl⟩
    change (θ 3 + (θ 0 + 2 * Real.pi)) / 2 ∈ Set.Icc (θ 3) (θ 0 + 2 * Real.pi)
    exact ⟨by linarith [hθ.2.2.2], by linarith [hθ.2.2.2]⟩

lemma arcMidPoint_ne_corner {θ : Fin 4 → ℝ} (hθ : ValidAngles θ) (k j : Fin 4) :
    Complex.exp (↑(arcMidAngle θ k) * Complex.I) ≠ Complex.exp (↑(θ j) * Complex.I) := by
  intro heq
  have hdiff : 0 < ‖Complex.exp (↑(arcMidAngle θ k) * Complex.I) -
      Complex.exp (↑(θ j) * Complex.I)‖ := by
    rw [norm_exp_sub_exp_eq]
    have hsin_pos : ∀ {x : ℝ}, 0 < x → x < Real.pi → 0 < |Real.sin x| := fun hx1 hx2 =>
      abs_pos.mpr (Real.sin_pos_of_pos_of_lt_pi hx1 hx2).ne'
    have hsin_neg : ∀ {x : ℝ}, -Real.pi < x → x < 0 → 0 < |Real.sin x| := fun hx1 hx2 => by
      rw [← abs_neg, ← Real.sin_neg]
      exact hsin_pos (by linarith) (by linarith)
    rcases hθ with ⟨h01, h12, h23, h30⟩
    fin_cases k <;> fin_cases j <;>
      simp only [arcMidAngle, Fin.isValue, show (⟨0, by decide⟩ : Fin 4) = 0 from rfl,
        show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, show (⟨2, by decide⟩ : Fin 4) = 2 from rfl,
        show (⟨3, by decide⟩ : Fin 4) = 3 from rfl]
    · exact mul_pos two_pos (hsin_pos (by linarith) (by linarith))
    · exact mul_pos two_pos (hsin_neg (by linarith) (by linarith))
    · exact mul_pos two_pos (hsin_neg (by linarith) (by linarith))
    · exact mul_pos two_pos (hsin_neg (by linarith) (by linarith))
    · exact mul_pos two_pos (hsin_pos (by linarith) (by linarith))
    · exact mul_pos two_pos (hsin_pos (by linarith) (by linarith))
    · exact mul_pos two_pos (hsin_neg (by linarith) (by linarith))
    · exact mul_pos two_pos (hsin_neg (by linarith) (by linarith))
    · exact mul_pos two_pos (hsin_pos (by linarith) (by linarith))
    · exact mul_pos two_pos (hsin_pos (by linarith) (by linarith))
    · exact mul_pos two_pos (hsin_pos (by linarith) (by linarith))
    · exact mul_pos two_pos (hsin_neg (by linarith) (by linarith))
    · exact mul_pos two_pos (hsin_pos (by linarith) (by linarith))
    · exact mul_pos two_pos (hsin_pos (by linarith) (by linarith))
    · exact mul_pos two_pos (hsin_pos (by linarith) (by linarith))
    · exact mul_pos two_pos (hsin_pos (by linarith) (by linarith))
  rw [heq, sub_self, norm_zero] at hdiff
  exact lt_irrefl 0 hdiff

/-- Existence of a nonzero `IsMeanLengthDensity` in `L²(closedUnitDisk)` for any valid arcs. -/
lemma exists_nonzero_meanLengthDensity {θ : Fin 4 → ℝ} (hθ : ValidAngles θ) :
    ∃ g : Lp ℝ 2 (volume.restrict closedUnitDisk),
      IsMeanLengthDensity closedUnitDisk (boundaryArc θ) g ∧ g ≠ 0 := by
  let p : Fin 4 → ℂ := fun k => Complex.exp (↑(arcMidAngle θ k) * Complex.I)
  have hp_arc : ∀ k : Fin 4, p k ∈ boundaryArc θ k := arcMidPoint_mem_boundaryArc hθ
  have hp_D : ∀ k : Fin 4, p k ∈ closedUnitDisk := fun k =>
    boundaryArc_subset_closedUnitDisk θ k (hp_arc k)
  have h0_D : (0 : ℂ) ∈ closedUnitDisk := by simp [closedUnitDisk]
  -- Radial H-graph with `u = v = 0` and leaves at `p 0, p 1, p 2, p 3`
  let Γ₀ : HGraph closedUnitDisk (boundaryArc θ) :=
    { u := 0
      v := 0
      e0 := lineSegment closedUnitDisk_convex h0_D h0_D
      e1 := lineSegment closedUnitDisk_convex (hp_D 0) h0_D
      e2 := lineSegment closedUnitDisk_convex (hp_D 1) h0_D
      e3 := lineSegment closedUnitDisk_convex h0_D (hp_D 2)
      e4 := lineSegment closedUnitDisk_convex h0_D (hp_D 3)
      e1_start := by simpa [lineSegment] using hp_arc 0
      e1_end := by simp [lineSegment]
      e2_start := by simpa [lineSegment] using hp_arc 1
      e2_end := by simp [lineSegment]
      e0_start := by simp [lineSegment]
      e0_end := by simp [lineSegment]
      e3_start := by simp [lineSegment]
      e3_end := by simpa [lineSegment] using hp_arc 2
      e4_start := by simp [lineSegment]
      e4_end := by simpa [lineSegment] using hp_arc 3 }
  -- Positive distance from the 4 midpoints to the 4 corners
  let r : ℝ := Finset.inf' (Finset.univ : Finset (Fin 4 × Fin 4)) Finset.univ_nonempty
    (fun kj => ‖p kj.1 - Complex.exp (↑(θ kj.2) * Complex.I)‖)
  have hr_pos : 0 < r :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun kj _ =>
      norm_pos_iff.mpr (sub_ne_zero.mpr (arcMidPoint_ne_corner hθ kj.1 kj.2))
  have hr_le : ∀ k j : Fin 4, r ≤ ‖p k - Complex.exp (↑(θ j) * Complex.I)‖ := fun k j =>
    Finset.inf'_le (f := fun kj : Fin 4 × Fin 4 => ‖p kj.1 - Complex.exp (↑(θ kj.2) * Complex.I)‖)
      (Finset.mem_univ (k, j))
  let ε : ℝ := min (r / 6) (1 / 16)
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε8 : ε < 1 / 8 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have h6ε : 6 * ε ≤ r := by linarith [min_le_left (r / 6) (1 / 16)]
  have hg_mld : IsMeanLengthDensity closedUnitDisk (boundaryArc θ)
      ((hGraphWinDensity_memLp hε0 hε8 Γ₀).toLp (hGraphWinDensity ε Γ₀)) :=
    windowAvg_isMeanLengthDensity hθ Γ₀ hε0 hε8 h6ε
      (by simpa [Γ₀, lineSegment] using hr_le 0)
      (by simpa [Γ₀, lineSegment] using hr_le 1)
      (by simpa [Γ₀, lineSegment] using hr_le 2)
      (by simpa [Γ₀, lineSegment] using hr_le 3)
  refine ⟨(hGraphWinDensity_memLp hε0 hε8 Γ₀).toLp (hGraphWinDensity ε Γ₀), hg_mld, ?_⟩
  -- Show `g ≠ 0` by checking `edgeWinDensity ε Γ₀.e1 ζ > 0` on `Metric.ball 0 (ε / 2) ⊆ closedUnitDisk`
  intro hg0
  have hae0 : hGraphWinDensity ε Γ₀ =ᵐ[volume.restrict closedUnitDisk] 0 := by
    have h1 := (hGraphWinDensity_memLp hε0 hε8 Γ₀).coeFn_toLp
    rw [hg0] at h1
    exact h1.symm.trans (Lp.coeFn_zero ℝ 2 (volume.restrict closedUnitDisk))
  have hball_sub : Metric.ball (0 : ℂ) (ε / 2) ⊆ closedUnitDisk := fun z hz => by
    simp only [closedUnitDisk, Metric.mem_closedBall, dist_zero_right]
    simp only [Metric.mem_ball, dist_zero_right] at hz
    linarith
  have hball_pos : 0 < volume (Metric.ball (0 : ℂ) (ε / 2)) :=
    Metric.measure_ball_pos volume 0 (by linarith)
  have hae_ball : ∀ᵐ ζ ∂(volume.restrict (Metric.ball (0 : ℂ) (ε / 2))),
      hGraphWinDensity ε Γ₀ ζ = 0 :=
    ae_restrict_of_ae_restrict_of_subset hball_sub hae0
  have hex : ∃ ζ ∈ Metric.ball (0 : ℂ) (ε / 2), hGraphWinDensity ε Γ₀ ζ = 0 := by
    by_contra h
    push Not at h
    have h0 : volume (Metric.ball (0 : ℂ) (ε / 2)) = 0 := by
      have hae_false : ∀ᵐ ζ ∂(volume.restrict (Metric.ball (0 : ℂ) (ε / 2))), False := by
        filter_upwards [hae_ball, ae_restrict_mem measurableSet_ball] with ζ hζ0 hζB
        exact h ζ hζB hζ0
      simpa [ae_iff, Measure.restrict_apply_univ] using hae_false
    exact hball_pos.ne' h0
  rcases hex with ⟨ζ, hζB, hζ0⟩
  have hζ_norm : ‖ζ‖ < ε / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hζB
  -- Show `0 < edgeWinDensity ε Γ₀.e1 ζ`
  have hedge_pos : 0 < edgeWinDensity ε Γ₀.e1 ζ := by
    unfold edgeWinDensity
    have hVpos : 0 < (volume (Metric.ball (0 : ℂ) ε)).toReal :=
      ENNReal.toReal_pos (volume_ball_complex_pos hε0).1.ne' (volume_ball_complex_pos hε0).2.ne
    refine mul_pos (mul_pos (inv_pos.mpr hVpos) (by linarith)) ?_
    change 0 < ∑ i : Fin 1,
      ∫ t in Set.Ioo (Γ₀.e1.nodes i.castSucc) (Γ₀.e1.nodes i.succ),
        if ‖ζ - (1 - 2 * ε) • Γ₀.e1.toFun t‖ < ε then ‖Γ₀.e1.segDeriv i t‖ else 0
    rw [Fin.sum_univ_one]
    have hnodes : Set.Ioo (Γ₀.e1.nodes (0 : Fin 1).castSucc) (Γ₀.e1.nodes (0 : Fin 1).succ) =
        Set.Ioo (0 : ℝ) 1 := by simp [Γ₀, lineSegment]
    rw [hnodes]
    have hp0_norm : ‖p 0‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hfun_eq : ∀ t : ℝ,
        (if ‖ζ - (1 - 2 * ε) • Γ₀.e1.toFun t‖ < ε then ‖Γ₀.e1.segDeriv (0 : Fin 1) t‖ else 0) =
        (if ‖ζ - (1 - 2 * ε) • ((1 - t) • p 0)‖ < ε then (1 : ℝ) else 0) := fun t => by
      dsimp only [Γ₀, lineSegment]
      simp [hp0_norm]
    simp_rw [hfun_eq]
    have hsub_int : Set.Ioo (1 - ε / 4) 1 ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht =>
      ⟨by linarith [ht.1], ht.2⟩
    have hlow_on : ∀ t ∈ Set.Ioo (1 - ε / 4) 1,
        (1 : ℝ) ≤ if ‖ζ - (1 - 2 * ε) • ((1 - t) • p 0)‖ < ε then (1 : ℝ) else 0 := by
      intro t ht
      have hlt : ‖ζ - (1 - 2 * ε) • ((1 - t) • p 0)‖ < ε := by
        calc ‖ζ - (1 - 2 * ε) • ((1 - t) • p 0)‖
            ≤ ‖ζ‖ + ‖(1 - 2 * ε) • ((1 - t) • p 0)‖ := norm_sub_le _ _
          _ = ‖ζ‖ + (1 - 2 * ε) * (1 - t) := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                Real.norm_of_nonneg (by linarith [ht.2]), hp0_norm, mul_one]
          _ < ε / 2 + 1 * (ε / 4) := by nlinarith [ht.1, ht.2]
          _ < ε := by linarith
      rw [if_pos hlt]
    have hmeas_f : Measurable (fun t : ℝ =>
        if ‖ζ - (1 - 2 * ε) • ((1 - t) • p 0)‖ < ε then (1 : ℝ) else 0) :=
      measurable_const.ite (isOpen_lt (by fun_prop) continuous_const).measurableSet measurable_const
    have hvol1 : volume (Set.Ioo (0 : ℝ) 1) < ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
    have hint_f : IntegrableOn (fun t : ℝ =>
        if ‖ζ - (1 - 2 * ε) • ((1 - t) • p 0)‖ < ε then (1 : ℝ) else 0) (Set.Ioo (0 : ℝ) 1) volume :=
      (integrableOn_const (C := (1 : ℝ)) hvol1.ne).mono' hmeas_f.aestronglyMeasurable
        (ae_of_all _ fun t => by split_ifs <;> simp)
    have hvol2 : volume (Set.Ioo (1 - ε / 4) 1) < ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
    calc (0 : ℝ) < ε / 4 := by linarith
      _ = ∫ _ in Set.Ioo (1 - ε / 4) 1, (1 : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioo,
            show 1 - (1 - ε / 4) = ε / 4 by ring, ENNReal.toReal_ofReal (by linarith)]
      _ ≤ ∫ t in Set.Ioo (1 - ε / 4) 1,
            if ‖ζ - (1 - 2 * ε) • ((1 - t) • p 0)‖ < ε then (1 : ℝ) else 0 :=
          setIntegral_mono_on (integrableOn_const hvol2.ne) (hint_f.mono_set hsub_int)
            measurableSet_Ioo hlow_on
      _ ≤ ∫ t in Set.Ioo (0 : ℝ) 1,
            if ‖ζ - (1 - 2 * ε) • ((1 - t) • p 0)‖ < ε then (1 : ℝ) else 0 :=
          setIntegral_mono_set hint_f
            (ae_of_all _ fun t => by
              change (0 : ℝ) ≤ if ‖ζ - (1 - 2 * ε) • ((1 - t) • p 0)‖ < ε then (1 : ℝ) else 0
              split_ifs <;> norm_num)
            (Eventually.of_forall hsub_int)
  -- Contradicts `hGraphWinDensity ε Γ₀ ζ = 0`!
  unfold hGraphWinDensity at hζ0
  linarith [edgeWinDensity_nonneg hε0 hε8 Γ₀.e0 ζ, edgeWinDensity_nonneg hε0 hε8 Γ₀.e2 ζ,
    edgeWinDensity_nonneg hε0 hε8 Γ₀.e3 ζ, edgeWinDensity_nonneg hε0 hε8 Γ₀.e4 ζ,
    stubWinDensity_nonneg (ε := ε) (Γ₀.e1.toFun 0) ζ,
    stubWinDensity_nonneg (ε := ε) (Γ₀.e2.toFun 0) ζ,
    stubWinDensity_nonneg (ε := ε) (Γ₀.e3.toFun 1) ζ,
    stubWinDensity_nonneg (ε := ε) (Γ₀.e4.toFun 1) ζ]

lemma norm_sq_pos_of_mem_admissibleL2 {θ : Fin 4 → ℝ} (hθ : ValidAngles θ)
    {f : Lp ℝ 2 (volume.restrict closedUnitDisk)}
    (hf : f ∈ admissibleL2 closedUnitDisk (boundaryArc θ)) :
    0 < ‖f‖ ^ 2 := by
  rcases exists_nonzero_meanLengthDensity hθ with ⟨g, hg_mld, hg_ne⟩
  have h1 : (1 : ℝ) ≤ @inner ℝ _ _ f g := hf.2 g hg_mld
  have hcs : @inner ℝ _ _ f g ≤ ‖f‖ * ‖g‖ := real_inner_le_norm f g
  have hf_pos : 0 < ‖f‖ := by
    by_contra hle
    push Not at hle
    have hf0 : ‖f‖ = 0 := le_antisymm hle (norm_nonneg f)
    rw [hf0, zero_mul] at hcs
    linarith
  positivity

/-- Upper bound `extremalLength ≤ (‖ρStar‖ ^ 2)⁻¹` from `ρStar` minimizing `L²` norm on `admissibleL2`. -/
lemma extremalLength_le_inv_norm_sq {θ : Fin 4 → ℝ} (hθ : ValidAngles θ)
    {ρStar : Lp ℝ 2 (volume.restrict closedUnitDisk)}
    (hmin : IsMinNorm (admissibleL2 closedUnitDisk (boundaryArc θ)) ρStar) :
    extremalLength closedUnitDisk (boundaryArc θ) ≤ ENNReal.ofReal ((‖ρStar‖ ^ 2)⁻¹) := by
  have hnorm_pos : 0 < ‖ρStar‖ ^ 2 := norm_sq_pos_of_mem_admissibleL2 hθ hmin.1
  rcases exists_nonzero_meanLengthDensity hθ with ⟨g₀, hg₀_mld, _⟩
  unfold extremalLength
  refine iSup_le fun ρ => iSup_le fun hρ => iSup_le fun hA_pos => iSup_le fun hA_fin => ?_
  -- First show `familyLength ρ < ⊤` using `g₀`
  have hL_fin : familyLength closedUnitDisk (boundaryArc θ) ρ < ⊤ := by
    have h1 := hg₀_mld.2 ρ hρ
    have h2 : ∫⁻ ζ in closedUnitDisk, ρ ζ * ENNReal.ofReal (g₀ ζ) ≤
        ∫⁻ ζ in closedUnitDisk, ((ρ ζ) ^ 2 + (ENNReal.ofReal (g₀ ζ)) ^ 2) := by
      refine lintegral_mono fun ζ => ?_
      have hab : ∀ a b : ENNReal, a * b ≤ a ^ 2 + b ^ 2 := fun a b => by
        rcases le_total a b with h | h
        · calc a * b ≤ b * b := mul_le_mul' h le_rfl
            _ = b ^ 2 := (sq b).symm
            _ ≤ a ^ 2 + b ^ 2 := le_add_self
        · calc a * b ≤ a * a := mul_le_mul' le_rfl h
            _ = a ^ 2 := (sq a).symm
            _ ≤ a ^ 2 + b ^ 2 := le_self_add
      exact hab _ _
    have h3 : ∫⁻ ζ in closedUnitDisk, ((ρ ζ) ^ 2 + (ENNReal.ofReal (g₀ ζ)) ^ 2) =
        metricArea closedUnitDisk ρ + ∫⁻ ζ in closedUnitDisk, (ENNReal.ofReal (g₀ ζ)) ^ 2 := by
      rw [lintegral_add_left (hρ.pow_const 2)]
      rfl
    have hg₀_sq_fin : ∫⁻ ζ in closedUnitDisk, (ENNReal.ofReal (g₀ ζ)) ^ 2 < ⊤ := by
      have hle : ∫⁻ ζ in closedUnitDisk, (ENNReal.ofReal (g₀ ζ)) ^ 2 ≤
          ∫⁻ ζ in closedUnitDisk, ‖g₀ ζ‖ₑ ^ 2 := by
        refine lintegral_mono fun ζ => ?_
        have : ENNReal.ofReal (g₀ ζ) ≤ ‖g₀ ζ‖ₑ := by
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (le_abs_self _)
        gcongr
      have hmem := (Lp.memLp g₀).eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)] at hmem
      simp only [ENNReal.toReal_ofNat, one_div] at hmem
      have hfin : (∫⁻ ζ in closedUnitDisk, ‖g₀ ζ‖ₑ ^ (2 : ℝ)) < ⊤ := by
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hmem
        exact lt_irrefl _ hmem
      have hle' : ∫⁻ ζ in closedUnitDisk, (ENNReal.ofReal (g₀ ζ)) ^ 2 ≤
          ∫⁻ ζ in closedUnitDisk, ‖g₀ ζ‖ₑ ^ (2 : ℝ) :=
        hle.trans_eq (lintegral_congr fun ζ => by norm_cast)
      exact lt_of_le_of_lt hle' hfin
    exact lt_of_le_of_lt (h1.trans (h2.trans_eq h3)) (ENNReal.add_lt_top.mpr ⟨hA_fin, hg₀_sq_fin⟩)
  -- Case split on `familyLength ρ = 0` vs `0 < familyLength ρ`
  by_cases hL0 : familyLength closedUnitDisk (boundaryArc θ) ρ = 0
  · simp [hL0]
  have hL_pos : 0 < (familyLength closedUnitDisk (boundaryArc θ) ρ).toReal :=
    ENNReal.toReal_pos hL0 hL_fin.ne
  have hA_rpos : 0 < (metricArea closedUnitDisk ρ).toReal :=
    ENNReal.toReal_pos hA_pos.ne' hA_fin.ne
  -- Build `f₀ ∈ L²(D)` from `ρ.toReal`
  have hρ_ae_fin : ∀ᵐ ζ ∂(volume.restrict closedUnitDisk), ρ ζ < ⊤ := by
    have hsq_fin : ∀ᵐ ζ ∂(volume.restrict closedUnitDisk), (ρ ζ) ^ 2 < ⊤ :=
      ae_lt_top (hρ.pow_const 2) hA_fin.ne
    filter_upwards [hsq_fin] with ζ hζ
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, show (⊤ : ENNReal) ^ 2 = ⊤ by simp] at hζ
    exact lt_irrefl _ hζ
  have hf₀_memLp : MemLp (fun ζ => (ρ ζ).toReal) 2 (volume.restrict closedUnitDisk) := by
    refine ⟨hρ.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, one_div]
    have hEq : ∫⁻ ζ in closedUnitDisk, ‖(ρ ζ).toReal‖ₑ ^ (2 : ℝ) = metricArea closedUnitDisk ρ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hρ_ae_fin] with ζ hζ
      rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hζ.ne]
      norm_cast
    rw [hEq]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hA_fin.ne
  let f₀ : Lp ℝ 2 (volume.restrict closedUnitDisk) := hf₀_memLp.toLp (fun ζ => (ρ ζ).toReal)
  have hf₀_norm_sq : ‖f₀‖ ^ 2 = (metricArea closedUnitDisk ρ).toReal := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have heq : (fun ζ => inner ℝ (f₀ ζ) (f₀ ζ)) =ᵐ[volume.restrict closedUnitDisk]
        fun ζ => ((ρ ζ).toReal) ^ 2 := by
      filter_upwards [hf₀_memLp.coeFn_toLp] with ζ hζ
      rw [hζ, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [integral_congr_ae heq]
    have hint : IntegrableOn (fun ζ => ((ρ ζ).toReal) ^ 2) closedUnitDisk volume :=
      hf₀_memLp.integrable_sq
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _)]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hρ_ae_fin] with ζ hζ
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hζ.ne]
  -- Rescale `f := L⁻¹ • f₀` and show `f ∈ admissibleL2`
  set Lr : ℝ := (familyLength closedUnitDisk (boundaryArc θ) ρ).toReal
  let f : Lp ℝ 2 (volume.restrict closedUnitDisk) := Lr⁻¹ • f₀
  have hf_mem : f ∈ admissibleL2 closedUnitDisk (boundaryArc θ) := by
    refine ⟨?_, fun g hg => ?_⟩
    · filter_upwards [Lp.coeFn_smul Lr⁻¹ f₀, hf₀_memLp.coeFn_toLp] with ζ h1 h2
      show (0 : ℝ) ≤ f ζ
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
      exact mul_nonneg (inv_nonneg.mpr hL_pos.le) ENNReal.toReal_nonneg
    · rw [inner_smul_left, RCLike.conj_to_real]
      have hpair : Lr ≤ @inner ℝ _ _ f₀ g := by
        have hle := hg.2 ρ hρ
        rw [L2.inner_def]
        have hint : Integrable (fun ζ => inner ℝ (f₀ ζ) (g ζ)) (volume.restrict closedUnitDisk) :=
          L2.integrable_inner f₀ g
        have hnn : 0 ≤ᵐ[volume.restrict closedUnitDisk] fun ζ => inner ℝ (f₀ ζ) (g ζ) := by
          filter_upwards [hf₀_memLp.coeFn_toLp, hg.1] with ζ hfζ hgζ
          change (0 : ℝ) ≤ g ζ * f₀ ζ
          rw [hfζ]
          exact mul_nonneg hgζ ENNReal.toReal_nonneg
        have hEq_lint : ∫⁻ ζ in closedUnitDisk, ρ ζ * ENNReal.ofReal (g ζ) =
            ENNReal.ofReal (∫ ζ in closedUnitDisk, inner ℝ (f₀ ζ) (g ζ)) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
          refine lintegral_congr_ae ?_
          filter_upwards [hρ_ae_fin, hf₀_memLp.coeFn_toLp, hg.1] with ζ hζf hfζ hgζ
          change ρ ζ * ENNReal.ofReal (g ζ) = ENNReal.ofReal (g ζ * f₀ ζ)
          rw [hfζ, ENNReal.ofReal_mul hgζ, ENNReal.ofReal_toReal hζf.ne, mul_comm]
        rw [hEq_lint] at hle
        have hnn_int : 0 ≤ ∫ ζ in closedUnitDisk, inner ℝ (f₀ ζ) (g ζ) := integral_nonneg_of_ae hnn
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        rwa [ENNReal.toReal_ofReal hnn_int] at this
      calc (1 : ℝ) = Lr⁻¹ * Lr := (inv_mul_cancel₀ hL_pos.ne').symm
        _ ≤ Lr⁻¹ * @inner ℝ _ _ f₀ g := mul_le_mul_of_nonneg_left hpair (inv_nonneg.mpr hL_pos.le)
  -- Norm minimality of `ρStar` gives `‖ρStar‖² ≤ ‖f‖² = Lr⁻² * Area`
  have hle_norm : ‖ρStar‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    have := hmin.2 f hf_mem
    nlinarith [norm_nonneg ρStar, norm_nonneg f]
  have hf_norm_sq : ‖f‖ ^ 2 = Lr⁻¹ ^ 2 * (metricArea closedUnitDisk ρ).toReal := by
    simp only [f, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le), mul_pow, hf₀_norm_sq]
  rw [hf_norm_sq] at hle_norm
  have hratio : Lr ^ 2 / (metricArea closedUnitDisk ρ).toReal ≤ (‖ρStar‖ ^ 2)⁻¹ := by
    have h1 : Lr ^ 2 * ‖ρStar‖ ^ 2 ≤ (metricArea closedUnitDisk ρ).toReal := by
      have hmul := mul_le_mul_of_nonneg_left hle_norm (sq_nonneg Lr)
      have hcancel : Lr ^ 2 * (Lr⁻¹ ^ 2 * (metricArea closedUnitDisk ρ).toReal) =
          (metricArea closedUnitDisk ρ).toReal := by field_simp [hL_pos.ne']
      linarith
    rw [div_le_iff₀ hA_rpos, ← mul_le_mul_iff_left₀ hnorm_pos]
    calc Lr ^ 2 * ‖ρStar‖ ^ 2 ≤ (metricArea closedUnitDisk ρ).toReal := h1
      _ = (‖ρStar‖ ^ 2)⁻¹ * (metricArea closedUnitDisk ρ).toReal * ‖ρStar‖ ^ 2 := by
          rw [mul_comm (‖ρStar‖ ^ 2)⁻¹, mul_assoc, mul_comm (‖ρStar‖ ^ 2)⁻¹,
            mul_inv_cancel₀ hnorm_pos.ne', mul_one]
  calc (familyLength closedUnitDisk (boundaryArc θ) ρ) ^ 2 / metricArea closedUnitDisk ρ
      = ENNReal.ofReal (Lr ^ 2 / (metricArea closedUnitDisk ρ).toReal) := by
          rw [ENNReal.ofReal_div_of_pos hA_rpos, ENNReal.ofReal_pow hL_pos.le,
            ENNReal.ofReal_toReal hL_fin.ne, ENNReal.ofReal_toReal hA_fin.ne]
    _ ≤ ENNReal.ofReal ((‖ρStar‖ ^ 2)⁻¹) := ENNReal.ofReal_le_ofReal hratio

/-! ### Logarithmic collar around a boundary corner -/

/-- Logarithmic collar density around `c` on the annulus `r ≤ ‖z - c‖ ≤ R`. -/
noncomputable def logCollar (c : ℂ) (r R : ℝ) (z : ℂ) : ENNReal :=
  if r ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ R then
    ENNReal.ofReal ((‖z - c‖ * Real.log (R / r))⁻¹)
  else 0

lemma logCollar_measurable (c : ℂ) (r R : ℝ) : Measurable (logCollar c r R) := by
  unfold logCollar
  have hnorm_c : Continuous (fun z : ℂ => ‖z - c‖) := (continuous_id.sub continuous_const).norm
  have hs : MeasurableSet {z : ℂ | r ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ R} :=
    (isClosed_le continuous_const hnorm_c).measurableSet.inter
      (isClosed_le hnorm_c continuous_const).measurableSet
  exact Measurable.ite hs
    (ENNReal.continuous_ofReal.measurable.comp ((hnorm_c.measurable.mul measurable_const).inv))
    measurable_const

/-- Potential function `Φ(z) = log (min R (max r ‖z - c‖))` for telescoping logarithmic collars. -/
noncomputable def collarPot (c : ℂ) (r R : ℝ) (z : ℂ) : ℝ :=
  Real.log (min R (max r ‖z - c‖))

/-- On any `PiecewiseC1` curve `γ` in `closedUnitDisk`, the increase of `collarPot c r R` is
bounded by `log(R/r) * curveLength (logCollar c r R) γ`. -/
lemma collarPot_sub_le_curveLength {c : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (γ : PiecewiseC1 closedUnitDisk) :
    ENNReal.ofReal ((collarPot c r R (γ.toFun 1) - collarPot c r R (γ.toFun 0)) / Real.log (R / r)) ≤
      curveLength (logCollar c r R) γ := by
  have hlog_pos : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr).mpr hrR)
  by_cases hle : collarPot c r R (γ.toFun 1) ≤ collarPot c r R (γ.toFun 0)
  · have : (collarPot c r R (γ.toFun 1) - collarPot c r R (γ.toFun 0)) / Real.log (R / r) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hlog_pos.le
    rw [ENNReal.ofReal_of_nonpos this]
    exact bot_le
  push Not at hle
  -- Set `r' = min R (max r ‖γ 0 - c‖)` and `R' = min R (max r ‖γ 1 - c‖)`. Then `r ≤ r' < R' ≤ R`!
  let f : ℝ → ℝ := fun t => ‖γ.toFun t - c‖
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := (γ.continuousOn.sub continuousOn_const).norm
  set r' : ℝ := min R (max r (f 0))
  set R' : ℝ := min R (max r (f 1))
  have hr'_pos : 0 < r' := lt_min (hr.trans hrR) (lt_of_lt_of_le hr (le_max_left _ _))
  have hr'_ge : r ≤ r' := le_min hrR.le (le_max_left _ _)
  have hR'_le : R' ≤ R := min_le_left _ _
  have hr'R' : r' < R' := by
    by_contra h
    push Not at h
    have := Real.log_le_log (lt_min (hr.trans hrR) (lt_of_lt_of_le hr (le_max_left _ _))) h
    exact not_le_of_gt hle this
  have hf0_le : f 0 ≤ r' := by
    have hr'_lt : r' < R := lt_of_lt_of_le hr'R' hR'_le
    have hmax_lt : max r (f 0) < R := by
      by_contra hge
      push Not at hge
      have : r' = R := min_eq_left hge
      linarith
    rw [show r' = max r (f 0) from min_eq_right hmax_lt.le]
    exact le_max_right _ _
  have hR'_le_f1 : R' ≤ f 1 := by
    have hr_lt_R' : r < R' := lt_of_le_of_lt hr'_ge hr'R'
    have hr_lt_max : r < max r (f 1) := lt_of_lt_of_le hr_lt_R' (min_le_right _ _)
    have hmax_eq : max r (f 1) = f 1 := max_eq_right (by
      by_contra h; push Not at h; rw [max_eq_left h.le] at hr_lt_max; exact lt_irrefl _ hr_lt_max)
    exact (min_le_right _ _).trans_eq hmax_eq
  -- First time `t₂` with `f t ≥ R'`, and last time `t₁ ≤ t₂` with `f t ≤ r'`
  let S₂ : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | R' ≤ f t}
  have hS₂_ne : S₂.Nonempty := ⟨1, ⟨by norm_num, le_rfl⟩, hR'_le_f1⟩
  have hS₂_closed : IsClosed S₂ :=
    hf_cont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := R'))
  set t₂ : ℝ := sInf S₂
  have ht₂_mem : t₂ ∈ S₂ := hS₂_closed.csInf_mem hS₂_ne ⟨0, fun t ht => ht.1.1⟩
  have ht₂_Icc : t₂ ∈ Set.Icc (0 : ℝ) 1 := ht₂_mem.1
  have hft₂ : f t₂ = R' := by
    refine le_antisymm ?_ ht₂_mem.2
    by_contra hgt
    push Not at hgt
    have ht₂_pos : 0 < t₂ := by
      by_contra h0
      have : t₂ = 0 := le_antisymm (not_lt.mp h0) ht₂_Icc.1
      rw [this] at hgt; linarith [hf0_le, hr'R']
    have hcont_at := hf_cont.continuousWithinAt ht₂_Icc
    rw [Metric.continuousWithinAt_iff] at hcont_at
    rcases hcont_at (f t₂ - R') (sub_pos.mpr hgt) with ⟨δ, hδ, hball⟩
    set s : ℝ := max 0 (t₂ - δ / 2)
    have hs_lt : s < t₂ := max_lt ht₂_pos (by linarith)
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, hs_lt.le.trans ht₂_Icc.2⟩
    have hs_dist : dist s t₂ < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
      linarith [le_max_right (0 : ℝ) (t₂ - δ / 2)]
    have hfs : R' ≤ f s := by
      have := hball hs_Icc hs_dist
      rw [Real.dist_eq, abs_lt] at this
      linarith
    exact not_le_of_gt hs_lt (csInf_le ⟨0, fun t ht => ht.1.1⟩ ⟨hs_Icc, hfs⟩)
  let S₁ : Set ℝ := {t ∈ Set.Icc (0 : ℝ) t₂ | f t ≤ r'}
  have hS₁_ne : S₁.Nonempty := ⟨0, ⟨le_rfl, ht₂_Icc.1⟩, hf0_le⟩
  have hS₁_closed : IsClosed S₁ := by
    have hf_cont2 : ContinuousOn f (Set.Icc 0 t₂) :=
      hf_cont.mono (Set.Icc_subset_Icc_right ht₂_Icc.2)
    exact hf_cont2.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := r'))
  set t₁ : ℝ := sSup S₁
  have ht₁_mem : t₁ ∈ S₁ := hS₁_closed.csSup_mem hS₁_ne ⟨t₂, fun t ht => ht.1.2⟩
  have ht₁_le_t₂ : t₁ ≤ t₂ := ht₁_mem.1.2
  have ht₁_Icc : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₁_mem.1.1, ht₁_le_t₂.trans ht₂_Icc.2⟩
  have hft₁ : f t₁ = r' := by
    refine le_antisymm ht₁_mem.2 ?_
    by_contra hlt
    push Not at hlt
    have ht₁_lt_t₂ : t₁ < t₂ := lt_of_le_of_ne ht₁_le_t₂ fun h => by
      rw [h, hft₂] at hlt; linarith [hr'R']
    have hcont_at := hf_cont.continuousWithinAt ht₁_Icc
    rw [Metric.continuousWithinAt_iff] at hcont_at
    rcases hcont_at (r' - f t₁) (sub_pos.mpr hlt) with ⟨δ, hδ, hball⟩
    set s : ℝ := min t₂ (t₁ + δ / 2)
    have hs_gt : t₁ < s := lt_min ht₁_lt_t₂ (by linarith)
    have hs_Icc2 : s ∈ Set.Icc (0 : ℝ) t₂ := ⟨ht₁_Icc.1.trans hs_gt.le, min_le_left _ _⟩
    have hs_Icc1 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs_Icc2.1, hs_Icc2.2.trans ht₂_Icc.2⟩
    have hs_dist : dist s t₁ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
      linarith [min_le_right t₂ (t₁ + δ / 2)]
    have hfs : f s ≤ r' := by
      have := hball hs_Icc1 hs_dist
      rw [Real.dist_eq, abs_lt] at this
      linarith
    exact not_le_of_gt hs_gt (le_csSup ⟨t₂, fun t ht => ht.1.2⟩ ⟨hs_Icc2, hfs⟩)
  -- On `[t₁, t₂]`, `r ≤ r' ≤ f t ≤ R' ≤ R`!
  have hf_bounds : ∀ t ∈ Set.Icc t₁ t₂, r ≤ f t ∧ f t ≤ R := by
    intro t ht
    constructor
    · by_cases h1 : t = t₁
      · rw [h1, hft₁]; exact hr'_ge
      · have hgt : t₁ < t := lt_of_le_of_ne ht.1 (Ne.symm h1)
        have hnot : t ∉ S₁ := fun hm => not_le_of_gt hgt (le_csSup ⟨t₂, fun s hs => hs.1.2⟩ hm)
        have hgt_r' : r' < f t := by
          by_contra hle'
          exact hnot ⟨⟨ht₁_Icc.1.trans ht.1, ht.2⟩, not_lt.mp hle'⟩
        exact hr'_ge.trans hgt_r'.le
    · by_cases h2 : t = t₂
      · rw [h2, hft₂]; exact hR'_le
      · have hlt : t < t₂ := lt_of_le_of_ne ht.2 h2
        have hnot : t ∉ S₂ := fun hm => not_le_of_gt hlt (csInf_le ⟨0, fun s hs => hs.1.1⟩ hm)
        have hlt_R' : f t < R' := by
          by_contra hge'
          exact hnot ⟨⟨ht₁_Icc.1.trans ht.1, ht.2.trans ht₂_Icc.2⟩, not_lt.mp hge'⟩
        exact hlt_R'.le.trans hR'_le
  -- Now apply FTC to `h t = Real.log (f t)` on each clipped segment `[a_i, b_i] ⊆ [t₁, t₂]`
  let clip : Fin (γ.nSeg + 1) → ℝ := fun k => max t₁ (min t₂ (γ.nodes k))
  have hclip_mono : ∀ i : Fin γ.nSeg, clip i.castSucc ≤ clip i.succ := fun i =>
    max_le_max_left t₁ (min_le_min_left t₂ (γ.nodes_strictMono.monotone (Fin.castSucc_le_succ i)))
  have hclip_0 : clip 0 = t₁ := by
    simp only [clip, γ.nodes_zero, min_eq_right ht₂_Icc.1, max_eq_left ht₁_Icc.1]
  have hclip_last : clip (Fin.last γ.nSeg) = t₂ := by
    change max t₁ (min t₂ (γ.nodes ⟨γ.nSeg, Nat.lt_succ_self _⟩)) = t₂
    rw [γ.nodes_last, min_eq_left ht₂_Icc.2, max_eq_right ht₁_le_t₂]
  have hseg_ftc : ∀ i : Fin γ.nSeg,
      Real.log (f (clip i.succ)) - Real.log (f (clip i.castSucc)) ≤
        Real.log (R / r) *
          (∫⁻ t in Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ),
            logCollar c r R (γ.toFun t) * ENNReal.ofReal ‖γ.segDeriv i t‖).toReal ∨
      ∫⁻ t in Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ),
        logCollar c r R (γ.toFun t) * ENNReal.ofReal ‖γ.segDeriv i t‖ = ⊤ := by
    intro i
    by_cases htop : ∫⁻ t in Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ),
        logCollar c r R (γ.toFun t) * ENNReal.ofReal ‖γ.segDeriv i t‖ = ⊤
    · exact Or.inr htop
    left
    set a := clip i.castSucc
    set b := clip i.succ
    by_cases hab : a = b
    · rw [hab, sub_self]
      exact mul_nonneg hlog_pos.le ENNReal.toReal_nonneg
    have ha_lt_b : a < b := lt_of_le_of_ne (hclip_mono i) hab
    have ha_ge : γ.nodes i.castSucc ≤ a := by
      have : a < t₂ := lt_of_lt_of_le ha_lt_b (max_le ht₁_le_t₂ (min_le_left _ _))
      have hmin : min t₂ (γ.nodes i.castSucc) = γ.nodes i.castSucc := by
        by_contra h
        have hle_t2 : t₂ ≤ γ.nodes i.castSucc := by
          rcases le_total t₂ (γ.nodes i.castSucc) with h1 | h1
          · exact h1
          · exact absurd (min_eq_right h1) h
        have : a = t₂ := by simp only [a, clip, min_eq_left hle_t2, max_eq_right ht₁_le_t₂]
        linarith
      simp only [a, clip, hmin]
      exact le_max_right _ _
    have hb_le : b ≤ γ.nodes i.succ := by
      have : t₁ < b := lt_of_le_of_lt (le_max_left _ _) ha_lt_b
      have hmax : max t₁ (min t₂ (γ.nodes i.succ)) = min t₂ (γ.nodes i.succ) := by
        by_contra h
        have : b = t₁ := by
          rcases le_total t₁ (min t₂ (γ.nodes i.succ)) with h1 | h1
          · exact absurd (max_eq_right h1) h
          · exact max_eq_left h1
        linarith
      exact (show b = min t₂ (γ.nodes i.succ) from hmax).le.trans (min_le_right _ _)
    have hab_sub_t : Set.Icc a b ⊆ Set.Icc t₁ t₂ := fun t ht =>
      ⟨(le_max_left _ _).trans ht.1, ht.2.trans (max_le ht₁_le_t₂ (min_le_left _ _))⟩
    have hab_sub_node : Set.Icc a b ⊆ Set.Icc (γ.nodes i.castSucc) (γ.nodes i.succ) := fun t ht =>
      ⟨ha_ge.trans ht.1, ht.2.trans hb_le⟩
    have hab_sub_01 : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := fun t ht =>
      ⟨ht₁_Icc.1.trans (hab_sub_t ht).1, (hab_sub_t ht).2.trans ht₂_Icc.2⟩
    -- Derivative of `t ↦ Real.log (f t) = (1/2) * Real.log (‖γ.toFun t - c‖ ^ 2)` on `(a, b)`
    let g' : ℝ → ℝ := fun t => inner ℝ (γ.toFun t - c) (γ.segDeriv i t) / (f t) ^ 2
    have hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s => Real.log (f s)) (g' t) t := by
      intro t ht
      have ht_node : t ∈ Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ) :=
        ⟨ha_ge.trans_lt ht.1, ht.2.trans_le hb_le⟩
      have hft_pos : 0 < f t := hr.trans_le (hf_bounds t (Set.Ioo_subset_Icc_self ht |> hab_sub_t)).1
      have hγ_d : HasDerivAt (fun s => γ.toFun s - c) (γ.segDeriv i t) t :=
        ((γ.hasDerivWithin i t (Set.Ioo_subset_Icc_self ht_node)).hasDerivAt
          (Icc_mem_nhds ht_node.1 ht_node.2)).sub_const c
      have hsq_d : HasDerivAt (fun s => inner ℝ (γ.toFun s - c) (γ.toFun s - c))
          (inner ℝ (γ.toFun t - c) (γ.segDeriv i t) + inner ℝ (γ.segDeriv i t) (γ.toFun t - c)) t :=
        hγ_d.inner ℝ hγ_d
      have hsq_eq : (fun s => inner ℝ (γ.toFun s - c) (γ.toFun s - c)) = fun s => (f s) ^ 2 := by
        ext s; exact real_inner_self_eq_norm_sq _
      rw [hsq_eq, real_inner_comm (γ.segDeriv i t), ← two_mul] at hsq_d
      have hlog_d := (hsq_d.log (sq_pos_of_pos hft_pos).ne').const_mul (1 / 2 : ℝ)
      have hval_eq : (1 / 2 : ℝ) * (2 * inner ℝ (γ.segDeriv i t) (γ.toFun t - c) / (f t) ^ 2) = g' t := by
        simp only [g', real_inner_comm (γ.segDeriv i t)]; ring
      rw [hval_eq] at hlog_d
      have hev : (fun s => (1 / 2 : ℝ) * Real.log ((f s) ^ 2)) =ᶠ[𝓝 t] fun s => Real.log (f s) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        have hfs_pos : 0 < f s := hr.trans_le (hf_bounds s (Set.Ioo_subset_Icc_self hs |> hab_sub_t)).1
        rw [Real.log_pow, Nat.cast_ofNat]; ring
      exact hlog_d.congr_of_eventuallyEq hev.symm
    have hcont_log : ContinuousOn (fun t => Real.log (f t)) (Set.Icc a b) :=
      (hf_cont.mono hab_sub_01).log fun t ht => (hr.trans_le (hf_bounds t (hab_sub_t ht)).1).ne'
    have hg'_cont : ContinuousOn g' (Set.Icc a b) := by
      refine ContinuousOn.div ?_ ((hf_cont.mono hab_sub_01).pow 2) ?_
      · exact ((γ.continuousOn.mono hab_sub_01).sub continuousOn_const).inner
          ((γ.derivContinuous i).mono hab_sub_node)
      · intro t ht; exact (sq_pos_of_pos (hr.trans_le (hf_bounds t (hab_sub_t ht)).1)).ne'
    have hftc : ∫ t in a..b, g' t = Real.log (f b) - Real.log (f a) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha_lt_b.le hcont_log hderiv
        (hg'_cont.intervalIntegrable_of_Icc ha_lt_b.le)
    rw [← hftc, intervalIntegral.integral_of_le ha_lt_b.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hbound_pt : ∀ t ∈ Set.Ioo a b, g' t ≤ ‖γ.segDeriv i t‖ / f t := by
      intro t ht
      have hft_pos : 0 < f t := hr.trans_le (hf_bounds t (Set.Ioo_subset_Icc_self ht |> hab_sub_t)).1
      have hcs : inner ℝ (γ.toFun t - c) (γ.segDeriv i t) ≤ f t * ‖γ.segDeriv i t‖ :=
        real_inner_le_norm _ _
      simp only [g']
      rw [div_le_div_iff₀ (sq_pos_of_pos hft_pos) hft_pos]
      nlinarith
    have hint_rhs : IntegrableOn (fun t => ‖γ.segDeriv i t‖ / f t) (Set.Ioo a b) volume := by
      have hc : ContinuousOn (fun t => ‖γ.segDeriv i t‖ / f t) (Set.Icc a b) :=
        ((γ.derivContinuous i).mono hab_sub_node).norm.div (hf_cont.mono hab_sub_01)
          fun t ht => (hr.trans_le (hf_bounds t (hab_sub_t ht)).1).ne'
      exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hle1 : ∫ t in Set.Ioo a b, g' t ≤ ∫ t in Set.Ioo a b, ‖γ.segDeriv i t‖ / f t :=
      setIntegral_mono_on (hg'_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self) hint_rhs
        measurableSet_Ioo hbound_pt
    have hle2 : ∫ t in Set.Ioo a b, ‖γ.segDeriv i t‖ / f t ≤
        Real.log (R / r) *
          (∫⁻ t in Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ),
            logCollar c r R (γ.toFun t) * ENNReal.ofReal ‖γ.segDeriv i t‖).toReal := by
      have hmul_eq : ∫ t in Set.Ioo a b, ‖γ.segDeriv i t‖ / f t =
          Real.log (R / r) * ∫ t in Set.Ioo a b, (f t * Real.log (R / r))⁻¹ * ‖γ.segDeriv i t‖ := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        have hft_pos : 0 < f t := hr.trans_le (hf_bounds t (Set.Ioo_subset_Icc_self ht |> hab_sub_t)).1
        field_simp [hft_pos.ne', hlog_pos.ne']
      rw [hmul_eq]
      refine mul_le_mul_of_nonneg_left ?_ hlog_pos.le
      have hint_scaled : IntegrableOn (fun t => (f t * Real.log (R / r))⁻¹ * ‖γ.segDeriv i t‖)
          (Set.Ioo a b) volume := by
        have h1 : (fun t => (f t * Real.log (R / r))⁻¹ * ‖γ.segDeriv i t‖) =
            fun t => (Real.log (R / r))⁻¹ * (‖γ.segDeriv i t‖ / f t) := by
          ext t; ring
        rw [h1]
        exact hint_rhs.const_mul _
      have hnn_s : ∀ t ∈ Set.Ioo a b, 0 ≤ (f t * Real.log (R / r))⁻¹ * ‖γ.segDeriv i t‖ :=
        fun t ht => mul_nonneg (inv_nonneg.mpr (mul_nonneg (norm_nonneg _) hlog_pos.le)) (norm_nonneg _)
      rw [← ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo hnn_s),
        ofReal_integral_eq_lintegral_ofReal hint_scaled
          ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ hnn_s))]
      refine ENNReal.toReal_mono htop ?_
      calc ∫⁻ t in Set.Ioo a b, ENNReal.ofReal ((f t * Real.log (R / r))⁻¹ * ‖γ.segDeriv i t‖)
          = ∫⁻ t in Set.Ioo a b, logCollar c r R (γ.toFun t) * ENNReal.ofReal ‖γ.segDeriv i t‖ := by
              refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
              have hbd := hf_bounds t (Set.Ioo_subset_Icc_self ht |> hab_sub_t)
              rw [ENNReal.ofReal_mul (inv_nonneg.mpr (mul_nonneg (norm_nonneg _) hlog_pos.le))]
              simp only [logCollar, f] at hbd ⊢
              rw [if_pos hbd]
        _ ≤ ∫⁻ t in Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ),
              logCollar c r R (γ.toFun t) * ENNReal.ofReal ‖γ.segDeriv i t‖ :=
            lintegral_mono_set (Set.Ioo_subset_Ioo ha_ge hb_le)
    exact hle1.trans hle2
  -- Sum over `i : Fin γ.nSeg`
  by_cases htop_any : ∃ i : Fin γ.nSeg,
      ∫⁻ t in Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ),
        logCollar c r R (γ.toFun t) * ENNReal.ofReal ‖γ.segDeriv i t‖ = ⊤
  · rcases htop_any with ⟨i, hi⟩
    have hcur_top : curveLength (logCollar c r R) γ = ⊤ := by
      unfold curveLength
      rw [eq_top_iff, ← hi]
      exact Finset.single_le_sum (fun _ _ => show (0 : ENNReal) ≤ _ from bot_le) (Finset.mem_univ i)
    rw [hcur_top]; exact le_top
  push Not at htop_any
  have hsum_le : Real.log R' - Real.log r' ≤
      Real.log (R / r) * (curveLength (logCollar c r R) γ).toReal := by
    have htele : ∑ i : Fin γ.nSeg, (Real.log (f (clip i.succ)) - Real.log (f (clip i.castSucc))) =
        Real.log (f (clip (Fin.last γ.nSeg))) - Real.log (f (clip 0)) := by
      have hgen : ∀ (n : ℕ) (u : Fin (n + 1) → ℝ),
          ∑ i : Fin n, (u i.succ - u i.castSucc) = u (Fin.last n) - u 0 := by
        intro n
        induction n with
        | zero => intro u; simp
        | succ m ih =>
            intro u
            rw [Fin.sum_univ_castSucc]
            have hsucc : ∀ i : Fin m, i.castSucc.succ = i.succ.castSucc := fun _ => rfl
            simp_rw [hsucc]
            rw [ih (fun k => u k.castSucc)]
            change (u (Fin.last m).castSucc - u 0) + (u (Fin.last (m + 1)) - u (Fin.last m).castSucc) = _
            ring
      exact hgen γ.nSeg (fun k => Real.log (f (clip k)))
    rw [hclip_0, hclip_last, hft₁, hft₂] at htele
    rw [← htele]
    calc ∑ i : Fin γ.nSeg, (Real.log (f (clip i.succ)) - Real.log (f (clip i.castSucc)))
        ≤ ∑ i : Fin γ.nSeg, Real.log (R / r) *
            (∫⁻ t in Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ),
              logCollar c r R (γ.toFun t) * ENNReal.ofReal ‖γ.segDeriv i t‖).toReal :=
          Finset.sum_le_sum fun i _ => (hseg_ftc i).resolve_right (htop_any i)
      _ = Real.log (R / r) *
            ∑ i : Fin γ.nSeg,
              (∫⁻ t in Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ),
                logCollar c r R (γ.toFun t) * ENNReal.ofReal ‖γ.segDeriv i t‖).toReal :=
          (Finset.mul_sum _ _ _).symm
      _ = Real.log (R / r) * (curveLength (logCollar c r R) γ).toReal := by
          congr 1
          unfold curveLength
          exact (ENNReal.toReal_sum fun i _ => htop_any i).symm
  have hcur_fin : curveLength (logCollar c r R) γ ≠ ⊤ := by
    unfold curveLength
    exact ENNReal.sum_ne_top.mpr fun i _ => htop_any i
  have hdiv : (collarPot c r R (γ.toFun 1) - collarPot c r R (γ.toFun 0)) / Real.log (R / r) ≤
      (curveLength (logCollar c r R) γ).toReal := by
    rw [div_le_iff₀ hlog_pos, mul_comm]
    exact hsum_le
  calc ENNReal.ofReal ((collarPot c r R (γ.toFun 1) - collarPot c r R (γ.toFun 0)) / Real.log (R / r))
      ≤ ENNReal.ofReal (curveLength (logCollar c r R) γ).toReal := ENNReal.ofReal_le_ofReal hdiv
    _ = curveLength (logCollar c r R) γ := ENNReal.ofReal_toReal hcur_fin

/-- If a leaf of `Γ` is within `r` of `c` and the opposite leaf is at distance `≥ R` from `c`,
then `1 ≤ hGraphLength (logCollar c r R) Γ`. -/
lemma logCollar_hGraph_lower_bound {θ : Fin 4 → ℝ} {c : ℂ} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (Γ : HGraph closedUnitDisk (boundaryArc θ))
    (h1 : (‖Γ.e1.toFun 0 - c‖ ≤ r ∧ R ≤ ‖Γ.e3.toFun 1 - c‖) ∨
          (‖Γ.e2.toFun 0 - c‖ ≤ r ∧ R ≤ ‖Γ.e4.toFun 1 - c‖) ∨
          (‖Γ.e3.toFun 1 - c‖ ≤ r ∧ R ≤ ‖Γ.e1.toFun 0 - c‖) ∨
          (‖Γ.e4.toFun 1 - c‖ ≤ r ∧ R ≤ ‖Γ.e2.toFun 0 - c‖)) :
    1 ≤ hGraphLength (logCollar c r R) Γ := by
  have hlog_pos : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr).mpr hrR)
  have h3edge : ∀ (γ₁ γ₂ γ₃ : PiecewiseC1 closedUnitDisk),
      γ₁.toFun 1 = γ₂.toFun 0 → γ₂.toFun 1 = γ₃.toFun 0 →
      ‖γ₁.toFun 0 - c‖ ≤ r → R ≤ ‖γ₃.toFun 1 - c‖ →
      1 ≤ curveLength (logCollar c r R) γ₁ + curveLength (logCollar c r R) γ₂ +
          curveLength (logCollar c r R) γ₃ := by
    intro γ₁ γ₂ γ₃ h12 h23 hstart hend
    have hp0 : collarPot c r R (γ₁.toFun 0) = Real.log r := by
      simp [collarPot, max_eq_left hstart, min_eq_right hrR.le]
    have hp3 : collarPot c r R (γ₃.toFun 1) = Real.log R := by
      simp [collarPot, max_eq_right (hrR.le.trans hend), min_eq_left hend]
    have hc1 := collarPot_sub_le_curveLength (c := c) hr hrR γ₁
    have hc2 := collarPot_sub_le_curveLength (c := c) hr hrR γ₂
    have hc3 := collarPot_sub_le_curveLength (c := c) hr hrR γ₃
    have hsum_real : (1 : ℝ) =
        (collarPot c r R (γ₁.toFun 1) - collarPot c r R (γ₁.toFun 0)) / Real.log (R / r) +
        (collarPot c r R (γ₂.toFun 1) - collarPot c r R (γ₂.toFun 0)) / Real.log (R / r) +
        (collarPot c r R (γ₃.toFun 1) - collarPot c r R (γ₃.toFun 0)) / Real.log (R / r) := by
      rw [h12, h23, ← add_div, ← add_div]
      have hnum : collarPot c r R (γ₂.toFun 0) - collarPot c r R (γ₁.toFun 0) +
          (collarPot c r R (γ₃.toFun 0) - collarPot c r R (γ₂.toFun 0)) +
          (collarPot c r R (γ₃.toFun 1) - collarPot c r R (γ₃.toFun 0)) =
          Real.log (R / r) := by
        rw [Real.log_div (hr.trans hrR).ne' hr.ne', ← hp0, ← hp3]; ring
      rw [hnum, div_self hlog_pos.ne']
    calc (1 : ENNReal) = ENNReal.ofReal (
          (collarPot c r R (γ₁.toFun 1) - collarPot c r R (γ₁.toFun 0)) / Real.log (R / r) +
          (collarPot c r R (γ₂.toFun 1) - collarPot c r R (γ₂.toFun 0)) / Real.log (R / r) +
          (collarPot c r R (γ₃.toFun 1) - collarPot c r R (γ₃.toFun 0)) / Real.log (R / r)) := by
          rw [← hsum_real, ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal ((collarPot c r R (γ₁.toFun 1) - collarPot c r R (γ₁.toFun 0)) / Real.log (R / r)) +
          ENNReal.ofReal ((collarPot c r R (γ₂.toFun 1) - collarPot c r R (γ₂.toFun 0)) / Real.log (R / r)) +
          ENNReal.ofReal ((collarPot c r R (γ₃.toFun 1) - collarPot c r R (γ₃.toFun 0)) / Real.log (R / r)) :=
          ENNReal.ofReal_add_le.trans (add_le_add_left ENNReal.ofReal_add_le _)
      _ ≤ curveLength (logCollar c r R) γ₁ + curveLength (logCollar c r R) γ₂ +
          curveLength (logCollar c r R) γ₃ := add_le_add (add_le_add hc1 hc2) hc3
  unfold hGraphLength
  rcases h1 with ⟨hs, he⟩ | ⟨hs, he⟩ | ⟨hs, he⟩ | ⟨hs, he⟩
  · have h := h3edge Γ.e1 Γ.e0 Γ.e3 (Γ.e1_end.trans Γ.e0_start.symm)
      (Γ.e0_end.trans Γ.e3_start.symm) hs he
    exact h.trans (by
      have : ∀ a0 a1 a2 a3 a4 : ENNReal, a1 + a0 + a3 ≤ a0 + a1 + a2 + a3 + a4 := fun a0 a1 a2 a3 a4 => by
        calc a1 + a0 + a3 = a0 + a1 + 0 + a3 + 0 := by ring
          _ ≤ a0 + a1 + a2 + a3 + a4 := by gcongr <;> exact bot_le
      exact this _ _ _ _ _)
  · have h := h3edge Γ.e2 Γ.e0 Γ.e4 (Γ.e2_end.trans Γ.e0_start.symm)
      (Γ.e0_end.trans Γ.e4_start.symm) hs he
    exact h.trans (by
      have : ∀ a0 a1 a2 a3 a4 : ENNReal, a2 + a0 + a4 ≤ a0 + a1 + a2 + a3 + a4 := fun a0 a1 a2 a3 a4 => by
        calc a2 + a0 + a4 = a0 + 0 + a2 + 0 + a4 := by ring
          _ ≤ a0 + a1 + a2 + a3 + a4 := by gcongr <;> exact bot_le
      exact this _ _ _ _ _)
  · have h := h3edge (reversePC1 Γ.e3) (reversePC1 Γ.e0) (reversePC1 Γ.e1)
      (by simp [reversePC1, Γ.e3_start, Γ.e0_end])
      (by simp [reversePC1, Γ.e0_start, Γ.e1_end])
      (by simpa [reversePC1] using hs) (by simpa [reversePC1] using he)
    rw [curveLength_reversePC1, curveLength_reversePC1, curveLength_reversePC1] at h
    exact h.trans (by
      have : ∀ a0 a1 a2 a3 a4 : ENNReal, a3 + a0 + a1 ≤ a0 + a1 + a2 + a3 + a4 := fun a0 a1 a2 a3 a4 => by
        calc a3 + a0 + a1 = a0 + a1 + 0 + a3 + 0 := by ring
          _ ≤ a0 + a1 + a2 + a3 + a4 := by gcongr <;> exact bot_le
      exact this _ _ _ _ _)
  · have h := h3edge (reversePC1 Γ.e4) (reversePC1 Γ.e0) (reversePC1 Γ.e2)
      (by simp [reversePC1, Γ.e4_start, Γ.e0_end])
      (by simp [reversePC1, Γ.e0_start, Γ.e2_end])
      (by simpa [reversePC1] using hs) (by simpa [reversePC1] using he)
    rw [curveLength_reversePC1, curveLength_reversePC1, curveLength_reversePC1] at h
    exact h.trans (by
      have : ∀ a0 a1 a2 a3 a4 : ENNReal, a4 + a0 + a2 ≤ a0 + a1 + a2 + a3 + a4 := fun a0 a1 a2 a3 a4 => by
        calc a4 + a0 + a2 = a0 + 0 + a2 + 0 + a4 := by ring
          _ ≤ a0 + a1 + a2 + a3 + a4 := by gcongr <;> exact bot_le
      exact this _ _ _ _ _)

/-- Elementary dyadic-ring `L²` area bound for `logCollar c r R`: for `r = R * exp(-M)` with `M ≥ 2`,
the area is `≤ (M / log 2 + 2) * (4 * π / M²)`. -/
lemma logCollar_area_le {c : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 2 ≤ M) :
    let r := R * Real.exp (-M)
    metricArea closedUnitDisk (logCollar c r R) ≤
      ENNReal.ofReal ((M / Real.log 2 + 2) * (4 * Real.pi / M ^ 2)) := by
  intro r
  have hr : 0 < r := mul_pos hR (Real.exp_pos _)
  have hMpos : 0 < M := by linarith
  have hlog_eq : Real.log (R / r) = M := by
    have : R / r = Real.exp M := by
      simp only [r]
      rw [div_eq_iff hr.ne', mul_comm (Real.exp M), mul_assoc, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, mul_one]
    rw [this, Real.log_exp]
  set k : ℕ := Nat.ceil (M / Real.log 2) + 1
  -- Dyadic annuli `A j = {z | 2^j * r ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ 2^(j+1) * r}`
  let A : Fin k → Set ℂ := fun j =>
    {z : ℂ | (2 : ℝ) ^ (j : ℕ) * r ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ (2 : ℝ) ^ ((j : ℕ) + 1) * r}
  have hcover : {z : ℂ | r ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ R} ⊆ ⋃ j : Fin k, A j := by
    intro z ⟨hz1, hz2⟩
    have hratio_ge : 1 ≤ ‖z - c‖ / r := (one_le_div hr).mpr hz1
    have hlog_nn : 0 ≤ Real.log (‖z - c‖ / r) / Real.log 2 :=
      div_nonneg (Real.log_nonneg hratio_ge) (Real.log_pos (by norm_num)).le
    set m : ℕ := Nat.floor (Real.log (‖z - c‖ / r) / Real.log 2)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hm_lt_k : m < k := by
      have hm_le : (m : ℝ) ≤ Real.log (‖z - c‖ / r) / Real.log 2 := Nat.floor_le hlog_nn
      have hlog_le : Real.log (‖z - c‖ / r) ≤ M := by
        rw [← hlog_eq]
        exact Real.log_le_log (div_pos (hr.trans_le hz1) hr) (div_le_div_of_nonneg_right hz2 hr.le)
      have hle_ceil : (m : ℝ) ≤ (Nat.ceil (M / Real.log 2) : ℝ) :=
        hm_le.trans ((div_le_div_of_nonneg_right hlog_le hlog2_pos.le).trans (Nat.le_ceil _))
      exact Nat.lt_succ_of_le (Nat.cast_le.mp hle_ceil)
    refine Set.mem_iUnion.mpr ⟨⟨m, hm_lt_k⟩, ?_, ?_⟩
    · have h1 : Real.log 2 * (m : ℝ) ≤ Real.log (‖z - c‖ / r) := by
        rw [mul_comm]
        exact (le_div_iff₀ hlog2_pos).mp (Nat.floor_le hlog_nn)
      have h2 : (2 : ℝ) ^ m ≤ ‖z - c‖ / r := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact (Real.exp_le_exp.mpr h1).trans_eq (Real.exp_log (div_pos (hr.trans_le hz1) hr))
      exact (le_div_iff₀ hr).mp h2
    · have h1 : Real.log (‖z - c‖ / r) < Real.log 2 * ((m : ℝ) + 1) := by
        rw [mul_comm]
        exact (div_lt_iff₀ hlog2_pos).mp (Nat.lt_floor_add_one _)
      have h2 : ‖z - c‖ / r ≤ (2 : ℝ) ^ (m + 1) := by
        have : Real.exp (Real.log (‖z - c‖ / r)) ≤ Real.exp (Real.log 2 * ((m : ℝ) + 1)) :=
          Real.exp_le_exp.mpr h1.le
        rw [Real.exp_log (div_pos (hr.trans_le hz1) hr)] at this
        refine this.trans_eq ?_
        rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Nat.cast_add_one, Real.rpow_natCast]
      exact (div_le_iff₀ hr).mp h2
  -- Bound integral on each `A j`
  have hnorm_c : Continuous (fun z : ℂ => ‖z - c‖) := (continuous_id.sub continuous_const).norm
  have hring_le : ∀ j : Fin k,
      ∫⁻ z in A j, (logCollar c r R z) ^ 2 ≤ ENNReal.ofReal (4 * Real.pi / M ^ 2) := by
    intro j
    have hAj_meas : MeasurableSet (A j) :=
      (isClosed_le continuous_const hnorm_c).measurableSet.inter
        (isClosed_le hnorm_c continuous_const).measurableSet
    have hpt : ∀ z ∈ A j,
        (logCollar c r R z) ^ 2 ≤ ENNReal.ofReal ((((2 : ℝ) ^ (j : ℕ) * r) * M)⁻¹ ^ 2) := by
      intro z hz
      unfold logCollar
      split_ifs
      · rw [hlog_eq, ← ENNReal.ofReal_pow (inv_nonneg.mpr (mul_nonneg (norm_nonneg _) hMpos.le))]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpos : 0 < (2 : ℝ) ^ (j : ℕ) * r * M := mul_pos (mul_pos (by positivity) hr) hMpos
        have hle : (2 : ℝ) ^ (j : ℕ) * r * M ≤ ‖z - c‖ * M := mul_le_mul_of_nonneg_right hz.1 hMpos.le
        have hinv : (‖z - c‖ * M)⁻¹ ≤ ((2 : ℝ) ^ (j : ℕ) * r * M)⁻¹ :=
          inv_anti₀ hpos hle
        exact pow_le_pow_left₀ (inv_nonneg.mpr (mul_nonneg (norm_nonneg _) hMpos.le)) hinv 2
      · simp
    calc ∫⁻ z in A j, (logCollar c r R z) ^ 2
        ≤ ∫⁻ _ in A j, ENNReal.ofReal ((((2 : ℝ) ^ (j : ℕ) * r) * M)⁻¹ ^ 2) :=
          setLIntegral_mono' hAj_meas hpt
      _ = ENNReal.ofReal ((((2 : ℝ) ^ (j : ℕ) * r) * M)⁻¹ ^ 2) * volume (A j) :=
          setLIntegral_const (A j) _
      _ ≤ ENNReal.ofReal ((((2 : ℝ) ^ (j : ℕ) * r) * M)⁻¹ ^ 2) *
            volume (Metric.closedBall c ((2 : ℝ) ^ ((j : ℕ) + 1) * r)) :=
          mul_le_mul' le_rfl (measure_mono fun z hz => by simpa [A, Metric.mem_closedBall, dist_eq_norm] using hz.2)
      _ = ENNReal.ofReal (4 * Real.pi / M ^ 2) := by
          have hvol_eq : volume (Metric.closedBall c ((2 : ℝ) ^ ((j : ℕ) + 1) * r)) =
              ENNReal.ofReal (((2 : ℝ) ^ ((j : ℕ) + 1) * r) ^ 2 * Real.pi) := by
            rw [Complex.volume_closedBall, ENNReal.ofReal_mul (sq_nonneg _),
              ENNReal.ofReal_pow (by positivity), Real.pi_pos.le |> ENNReal.ofReal_eq_coe_nnreal]
            rfl
          rw [hvol_eq, ← ENNReal.ofReal_mul (sq_nonneg _)]
          congr 1
          have h2j : (2 : ℝ) ^ (j : ℕ) ≠ 0 := by positivity
          rw [pow_succ]
          field_simp [h2j, hr.ne', hMpos.ne']
          ring
  -- Sum over `j : Fin k`
  have hann_meas : MeasurableSet {z : ℂ | r ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ R} :=
    (isClosed_le continuous_const hnorm_c).measurableSet.inter
      (isClosed_le hnorm_c continuous_const).measurableSet
  calc metricArea closedUnitDisk (logCollar c r R)
      ≤ ∫⁻ z, (logCollar c r R z) ^ 2 := setLIntegral_le_lintegral _ _
    _ = ∫⁻ z in {z : ℂ | r ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ R}, (logCollar c r R z) ^ 2 := by
        rw [← lintegral_indicator hann_meas]
        refine lintegral_congr fun z => ?_
        by_cases h : r ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ R
        · have hmem : z ∈ {z : ℂ | r ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ R} := h
          rw [Set.indicator_of_mem hmem]
        · have hnot : z ∉ {z : ℂ | r ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ R} := h
          rw [Set.indicator_of_notMem hnot]; simp [logCollar, h]
    _ ≤ ∫⁻ z in ⋃ j : Fin k, A j, (logCollar c r R z) ^ 2 := lintegral_mono_set hcover
    _ ≤ ∑' j : Fin k, ∫⁻ z in A j, (logCollar c r R z) ^ 2 := lintegral_iUnion_le _ _
    _ = ∑ j : Fin k, ∫⁻ z in A j, (logCollar c r R z) ^ 2 := tsum_fintype _
    _ ≤ ∑ _j : Fin k, ENNReal.ofReal (4 * Real.pi / M ^ 2) := Finset.sum_le_sum fun j _ => hring_le j
    _ = (k : ENNReal) * ENNReal.ofReal (4 * Real.pi / M ^ 2) := by simp
    _ = ENNReal.ofReal ((k : ℝ) * (4 * Real.pi / M ^ 2)) := by
        rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
    _ ≤ ENNReal.ofReal ((M / Real.log 2 + 2) * (4 * Real.pi / M ^ 2)) := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
        have hceil : (Nat.ceil (M / Real.log 2) : ℝ) < M / Real.log 2 + 1 :=
          Nat.ceil_lt_add_one (div_nonneg hMpos.le (Real.log_pos (by norm_num)).le)
        push_cast [k]; linarith

/-! ### Mollification & `inv_norm_sq_le_extremalLength` -/

/-- Scaling of Lebesgue `lintegral` on `ℂ` under `z ↦ c • z + w` for `c > 0`. -/
lemma lintegral_comp_smul_add_complex {c : ℝ} (hc : 0 < c) (w : ℂ)
    {f : ℂ → ENNReal} (hf : Measurable f) :
    ∫⁻ z : ℂ, f (c • z + w) = ENNReal.ofReal ((c ^ 2)⁻¹) * ∫⁻ ζ : ℂ, f ζ := by
  -- First reduce to `w = 0` by translation invariance
  have htr : ∫⁻ ζ : ℂ, f (ζ + w) = ∫⁻ ζ : ℂ, f ζ :=
    MeasureTheory.lintegral_add_right_eq_self f w
  rw [← htr]
  let g : ℂ → ENNReal := fun ζ => f (ζ + w)
  have hg : Measurable g := hf.comp (measurable_id.add measurable_const)
  change ∫⁻ z : ℂ, g (c • z) = ENNReal.ofReal ((c ^ 2)⁻¹) * ∫⁻ ζ : ℂ, g ζ
  -- Transport along `Complex.measurableEquivRealProd : ℂ ≃ᵐ ℝ × ℝ` (measure-preserving!)
  have hmp : MeasurePreserving Complex.measurableEquivRealProd volume volume :=
    Complex.volume_preserving_equiv_real_prod
  have h1 : ∫⁻ z : ℂ, g (c • z) =
      ∫⁻ p : ℝ × ℝ, g (Complex.measurableEquivRealProd.symm (c * p.1, c * p.2)) := by
    rw [← hmp.lintegral_comp_emb Complex.measurableEquivRealProd.measurableEmbedding]
    refine lintegral_congr fun z => ?_
    congr 1
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd, Complex.equivRealProd]
  have h2 : ∫⁻ ζ : ℂ, g ζ =
      ∫⁻ p : ℝ × ℝ, g (Complex.measurableEquivRealProd.symm p) := by
    rw [← hmp.lintegral_comp_emb Complex.measurableEquivRealProd.measurableEmbedding]
    refine lintegral_congr fun ζ => ?_
    simp
  rw [h1, h2]
  have hg_prod : Measurable (fun p : ℝ × ℝ => g (Complex.measurableEquivRealProd.symm p)) :=
    hg.comp Complex.measurableEquivRealProd.symm.measurable
  have hg_scaled : Measurable (fun p : ℝ × ℝ => g (Complex.measurableEquivRealProd.symm (c * p.1, c * p.2))) :=
    hg_prod.comp ((measurable_const.mul measurable_fst).prodMk (measurable_const.mul measurable_snd))
  rw [Measure.volume_eq_prod, lintegral_prod _ hg_scaled.aemeasurable, lintegral_prod _ hg_prod.aemeasurable]
  have hinner : ∀ x : ℝ,
      ∫⁻ y : ℝ, g (Complex.measurableEquivRealProd.symm (c * x, c * y)) =
        ENNReal.ofReal c⁻¹ * ∫⁻ y : ℝ, g (Complex.measurableEquivRealProd.symm (c * x, y)) := fun x => by
    have := lintegral_comp_mul_left_any hc.ne' (fun y => g (Complex.measurableEquivRealProd.symm (c * x, y)))
    simpa [abs_of_pos hc] using this
  simp_rw [hinner]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have houter := lintegral_comp_mul_left_any hc.ne'
    (fun x => ∫⁻ y : ℝ, g (Complex.measurableEquivRealProd.symm (x, y)))
  rw [abs_of_pos hc] at houter
  rw [houter, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), ← mul_inv, sq]

/-- General Cauchy-Schwarz for `lintegral`: `(∫⁻ x in s, f x) ^ 2 ≤ volume s * ∫⁻ x in s, (f x) ^ 2`. -/
lemma sq_lintegral_le_volume_mul_lintegral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ENNReal} (hf : Measurable f) (hμ : μ Set.univ < ⊤) :
    (∫⁻ x, f x ∂μ) ^ 2 ≤ μ Set.univ * ∫⁻ x, (f x) ^ 2 ∂μ := by
  by_cases hI : ∫⁻ x, (f x) ^ 2 ∂μ = ⊤
  · by_cases hμ0 : μ Set.univ = 0
    · have h0 : μ = 0 := Measure.measure_univ_eq_zero.mp hμ0
      simp [h0]
    · rw [hI, ENNReal.mul_top hμ0]; exact le_top
  by_cases hμ0 : μ Set.univ = 0
  · have h0 : μ = 0 := Measure.measure_univ_eq_zero.mp hμ0
    simp [h0]
  have hfin : IsFiniteMeasure μ := ⟨hμ⟩
  have hf_ae_fin : ∀ᵐ x ∂μ, f x < ⊤ := by
    have hsq := ae_lt_top (hf.pow_const 2) hI
    filter_upwards [hsq] with x hx
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, show (⊤ : ENNReal) ^ 2 = ⊤ by simp] at hx
    exact lt_irrefl _ hx
  have hmemLp : MemLp (fun x => (f x).toReal) 2 μ := by
    refine ⟨hf.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, one_div]
    have hEq : ∫⁻ x, ‖(f x).toReal‖ₑ ^ (2 : ℝ) ∂μ = ∫⁻ x, (f x) ^ 2 ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hf_ae_fin] with x hx
      rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
      norm_cast
    rw [hEq]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hI
  have hf1 : Integrable (fun x => (f x).toReal) μ := hmemLp.integrable one_le_two
  have hf2 : Integrable (fun x => ((f x).toReal) ^ 2) μ := hmemLp.integrable_sq
  have hVpos : 0 < (μ Set.univ).toReal := ENNReal.toReal_pos hμ0 hμ.ne
  -- Quadratic discriminant: `0 ≤ ∫ (f - t)²` for `t = (∫ f) / μ(univ)`
  set t : ℝ := (∫ x, (f x).toReal ∂μ) / (μ Set.univ).toReal
  have h0 : 0 ≤ ∫ x, ((f x).toReal - t) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hexp : ∫ x, ((f x).toReal - t) ^ 2 ∂μ =
      (∫ x, ((f x).toReal) ^ 2 ∂μ) - 2 * t * (∫ x, (f x).toReal ∂μ) + t ^ 2 * (μ Set.univ).toReal := by
    have h1 : ∀ x, ((f x).toReal - t) ^ 2 = (((f x).toReal) ^ 2 - 2 * t * (f x).toReal) + t ^ 2 :=
      fun _ => by ring
    simp_rw [h1]
    have hsub : Integrable (fun x => ((f x).toReal) ^ 2 - 2 * t * (f x).toReal) μ :=
      hf2.sub (hf1.const_mul (2 * t))
    rw [integral_add hsub (integrable_const _),
      integral_sub hf2 (hf1.const_mul (2 * t)), integral_const_mul, integral_const,
      smul_eq_mul, Measure.real_def, mul_comm (μ Set.univ).toReal]
  rw [hexp] at h0
  have hsq_real : (∫ x, (f x).toReal ∂μ) ^ 2 ≤ (μ Set.univ).toReal * ∫ x, ((f x).toReal) ^ 2 ∂μ := by
    have ht2 : t ^ 2 * (μ Set.univ).toReal = (∫ x, (f x).toReal ∂μ) ^ 2 / (μ Set.univ).toReal := by
      simp only [t]; field_simp [hVpos.ne']
    have h2t : 2 * t * (∫ x, (f x).toReal ∂μ) = 2 * ((∫ x, (f x).toReal ∂μ) ^ 2 / (μ Set.univ).toReal) := by
      simp only [t]; field_simp [hVpos.ne']
    rw [ht2, h2t] at h0
    have hdiv : (∫ x, (f x).toReal ∂μ) ^ 2 / (μ Set.univ).toReal ≤ ∫ x, ((f x).toReal) ^ 2 ∂μ := by linarith
    rwa [div_le_iff₀ hVpos, mul_comm] at hdiv
  have hEq1 : ∫⁻ x, f x ∂μ = ENNReal.ofReal (∫ x, (f x).toReal ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf1 (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
    refine lintegral_congr_ae ?_
    filter_upwards [hf_ae_fin] with x hx
    exact (ENNReal.ofReal_toReal hx.ne).symm
  have hEq2 : ∫⁻ x, (f x) ^ 2 ∂μ = ENNReal.ofReal (∫ x, ((f x).toReal) ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf2 (ae_of_all _ fun _ => sq_nonneg _)]
    refine lintegral_congr_ae ?_
    filter_upwards [hf_ae_fin] with x hx
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
  rw [hEq1, hEq2, ← ENNReal.ofReal_pow (integral_nonneg fun _ => ENNReal.toReal_nonneg),
    ← ENNReal.ofReal_toReal hμ.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal hsq_real

/-- Weighted AM-GM Minkowski inequality for `metricArea` on `ENNReal`-valued functions. -/
lemma metricArea_add_le {Ω : Set ℂ} {f g : ℂ → ENNReal} (hf : Measurable f) (hg : Measurable g)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hfA : metricArea Ω f ≤ ENNReal.ofReal (A ^ 2))
    (hgB : metricArea Ω g ≤ ENNReal.ofReal (B ^ 2)) :
    metricArea Ω (fun z => f z + g z) ≤ ENNReal.ofReal ((A + B) ^ 2) := by
  have hpt : ∀ z : ℂ, (f z + g z) ^ 2 ≤
      ENNReal.ofReal (1 + B / A) * (f z) ^ 2 + ENNReal.ofReal (1 + A / B) * (g z) ^ 2 := by
    intro z
    by_cases hf_top : f z = ⊤
    · rw [hf_top, top_add, show (⊤ : ENNReal) ^ 2 = ⊤ by simp]
      rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne', top_add]
    by_cases hg_top : g z = ⊤
    · rw [hg_top, add_top, show (⊤ : ENNReal) ^ 2 = ⊤ by simp]
      rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne', add_top]
    set x := (f z).toReal
    set y := (g z).toReal
    have hx : ENNReal.ofReal x = f z := ENNReal.ofReal_toReal hf_top
    have hy : ENNReal.ofReal y = g z := ENNReal.ofReal_toReal hg_top
    rw [← hx, ← hy, ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_pow (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
      ← ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq : 0 ≤ (B * x - A * y) ^ 2 / (A * B) := div_nonneg (sq_nonneg _) (mul_pos hA hB).le
    have hiden : (1 + B / A) * x ^ 2 + (1 + A / B) * y ^ 2 - (x + y) ^ 2 =
        (B * x - A * y) ^ 2 / (A * B) := by field_simp [hA.ne', hB.ne']; ring
    linarith
  calc metricArea Ω (fun z => f z + g z)
      ≤ ∫⁻ z in Ω, (ENNReal.ofReal (1 + B / A) * (f z) ^ 2 +
          ENNReal.ofReal (1 + A / B) * (g z) ^ 2) := lintegral_mono hpt
    _ = ENNReal.ofReal (1 + B / A) * metricArea Ω f +
        ENNReal.ofReal (1 + A / B) * metricArea Ω g := by
        rw [lintegral_add_left ((hf.pow_const 2).const_mul _),
          lintegral_const_mul _ (hf.pow_const 2), lintegral_const_mul _ (hg.pow_const 2)]
        rfl
    _ ≤ ENNReal.ofReal (1 + B / A) * ENNReal.ofReal (A ^ 2) +
        ENNReal.ofReal (1 + A / B) * ENNReal.ofReal (B ^ 2) := by gcongr
    _ = ENNReal.ofReal ((A + B) ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; field_simp [hA.ne', hB.ne']; ring

/-- Dominated convergence: for any `f ∈ L²(closedUnitDisk)`, the tail integral
`∫_{D \ B(0, 1 - 3ε)} f²` tends to `0` as `ε → 0+`. -/
lemma tail_integral_small (f : Lp ℝ 2 (volume.restrict closedUnitDisk)) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∫ ζ in closedUnitDisk \ Metric.ball (0 : ℂ) (1 - 3 * ε), (f ζ) ^ 2 < η := by
  let F : ℕ → ℂ → ℝ := fun n =>
    (closedUnitDisk \ Metric.ball (0 : ℂ) (1 - 3 / (n + 1 : ℝ))).indicator (fun ζ => (f ζ) ^ 2)
  have hbound : Integrable (fun ζ => (f ζ) ^ 2) (volume.restrict closedUnitDisk) :=
    (Lp.memLp f).integrable_sq
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict closedUnitDisk) := fun n =>
    hbound.aestronglyMeasurable.indicator (measurableSet_closedBall.diff measurableSet_ball)
  have hF_le : ∀ n : ℕ, ∀ᵐ ζ ∂(volume.restrict closedUnitDisk), ‖F n ζ‖ ≤ (f ζ) ^ 2 := fun n =>
    ae_of_all _ fun ζ => by
      by_cases h : ζ ∈ closedUnitDisk \ Metric.ball (0 : ℂ) (1 - 3 / (n + 1 : ℝ))
      · simp [F, Set.indicator_of_mem h, Real.norm_of_nonneg (sq_nonneg _)]
      · simp [F, Set.indicator_of_notMem h, sq_nonneg]
  -- `volume (Metric.sphere (0 : ℂ) 1) = 0`, so a.e. `ζ ∈ closedUnitDisk` satisfies `‖ζ‖ < 1`
  have hae_ball : ∀ᵐ ζ ∂(volume.restrict closedUnitDisk), ‖ζ‖ < 1 := by
    have hsphere : volume (Metric.sphere (0 : ℂ) 1) = 0 :=
      Measure.addHaar_sphere volume 0 1
    have hD_meas : MeasurableSet closedUnitDisk := measurableSet_closedBall
    rw [ae_restrict_iff' hD_meas]
    have hsub : {ζ : ℂ | ¬ (ζ ∈ closedUnitDisk → ‖ζ‖ < 1)} ⊆ Metric.sphere (0 : ℂ) 1 := by
      intro ζ hζ
      simp only [Set.mem_setOf_eq, _root_.not_imp, not_lt, closedUnitDisk, Metric.mem_closedBall,
        dist_zero_right] at hζ
      simp only [Metric.mem_sphere, dist_zero_right]
      exact le_antisymm hζ.1 hζ.2
    exact measure_mono_null hsub hsphere
  have hF_lim : ∀ᵐ ζ ∂(volume.restrict closedUnitDisk),
      Tendsto (fun n : ℕ => F n ζ) atTop (nhds 0) := by
    filter_upwards [hae_ball] with ζ hζ
    have h1 : 0 < 1 - ‖ζ‖ := sub_pos.mpr hζ
    rcases exists_nat_gt (3 / (1 - ‖ζ‖)) with ⟨N, hN⟩
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
    have hnot : ζ ∉ closedUnitDisk \ Metric.ball (0 : ℂ) (1 - 3 / (n + 1 : ℝ)) := by
      intro hmem
      have hge : 1 - 3 / (n + 1 : ℝ) ≤ ‖ζ‖ := by
        simpa [Metric.mem_ball, dist_zero_right, not_lt] using hmem.2
      have hnpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hlt : 3 / (n + 1 : ℝ) < 1 - ‖ζ‖ := by
        rw [div_lt_iff₀ hnpos]
        have hN_lt : 3 / (1 - ‖ζ‖) < (n + 1 : ℝ) :=
          hN.trans_le (by exact_mod_cast (hn.trans (Nat.le_succ n)))
        rwa [div_lt_iff₀ h1, mul_comm] at hN_lt
      linarith
    exact Set.indicator_of_notMem hnot _
  have htend : Tendsto (fun n : ℕ => ∫ ζ in closedUnitDisk, F n ζ) atTop (nhds 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun ζ => (f ζ) ^ 2) hF_meas hbound hF_le hF_lim
  rw [Metric.tendsto_atTop] at htend
  rcases htend η hη with ⟨N, hN⟩
  refine ⟨1 / (N + 1 : ℝ), by positivity, fun ε hε0 hεN => ?_⟩
  have hsub : closedUnitDisk \ Metric.ball (0 : ℂ) (1 - 3 * ε) ⊆
      closedUnitDisk \ Metric.ball (0 : ℂ) (1 - 3 / (N + 1 : ℝ)) := by
    intro ζ ⟨hD, hnot⟩
    refine ⟨hD, fun hB => hnot ?_⟩
    simp only [Metric.mem_ball, dist_zero_right] at hB ⊢
    have : 3 * ε ≤ 3 / (N + 1 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hεN (by norm_num : (0 : ℝ) ≤ 3)
      rwa [mul_one_div] at this
    linarith
  have hFN_eq : ∫ ζ in closedUnitDisk, F N ζ =
      ∫ ζ in closedUnitDisk \ Metric.ball (0 : ℂ) (1 - 3 / (N + 1 : ℝ)), (f ζ) ^ 2 := by
    have hmeas : MeasurableSet (closedUnitDisk \ Metric.ball (0 : ℂ) (1 - 3 / (N + 1 : ℝ))) :=
      measurableSet_closedBall.diff measurableSet_ball
    rw [integral_indicator hmeas, Measure.restrict_restrict hmeas,
      Set.inter_eq_left.mpr Set.sdiff_subset]
  have hlt_η : ∫ ζ in closedUnitDisk \ Metric.ball (0 : ℂ) (1 - 3 / (N + 1 : ℝ)), (f ζ) ^ 2 < η := by
    have h := hN N le_rfl
    rw [hFN_eq, Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h
    exact h
  have hmono : ∫ ζ in closedUnitDisk \ Metric.ball (0 : ℂ) (1 - 3 * ε), (f ζ) ^ 2 ≤
      ∫ ζ in closedUnitDisk \ Metric.ball (0 : ℂ) (1 - 3 / (N + 1 : ℝ)), (f ζ) ^ 2 :=
    setIntegral_mono_set (hbound.mono_measure (Measure.restrict_mono Set.sdiff_subset le_rfl))
      (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall hsub)
  exact lt_of_le_of_lt hmono hlt_η

/-- Lower bound `ENNReal.ofReal ((‖ρStar‖ ^ 2)⁻¹) ≤ extremalLength` via mollification +
logarithmic collars around the four corners. -/
lemma inv_norm_sq_le_extremalLength {θ : Fin 4 → ℝ} (hθ : ValidAngles θ)
    {ρStar : Lp ℝ 2 (volume.restrict closedUnitDisk)}
    (hmin : IsMinNorm (admissibleL2 closedUnitDisk (boundaryArc θ)) ρStar) :
    ENNReal.ofReal ((‖ρStar‖ ^ 2)⁻¹) ≤ extremalLength closedUnitDisk (boundaryArc θ) := by
  have hnorm_sq_pos : 0 < ‖ρStar‖ ^ 2 := norm_sq_pos_of_mem_admissibleL2 hθ hmin.1
  have hnorm_pos : 0 < ‖ρStar‖ := by
    by_contra hle; push Not at hle
    have : ‖ρStar‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [this] at hnorm_sq_pos; norm_num at hnorm_sq_pos
  rcases exists_nonzero_meanLengthDensity hθ with ⟨g₀, hg₀_mld, _⟩
  rcases dist_opposite_arcs_pos hθ with ⟨d02, hd02_pos, hd02⟩
  -- Opposite distance for arcs 1 and 3 via cyclic shift `θ' = ![θ 1, θ 2, θ 3, θ 0 + 2π]`
  have hd13_ex : ∃ d13 > 0, ∀ z ∈ boundaryArc θ 1, ∀ w ∈ boundaryArc θ 3, d13 ≤ ‖z - w‖ := by
    let θ' : Fin 4 → ℝ := ![θ 1, θ 2, θ 3, θ 0 + 2 * Real.pi]
    have hθ' : ValidAngles θ' := ⟨hθ.2.1, hθ.2.2.1, hθ.2.2.2, by dsimp [θ']; linarith [hθ.1]⟩
    rcases dist_opposite_arcs_pos hθ' with ⟨d13, hd13_pos, hd13⟩
    refine ⟨d13, hd13_pos, fun z hz w hw => hd13 z ?_ w ?_⟩
    · rcases hz with ⟨t, ht, rfl⟩
      exact ⟨t, ht, rfl⟩
    · rcases hw with ⟨t, ht, rfl⟩
      exact ⟨t, ht, rfl⟩
  rcases hd13_ex with ⟨d13, hd13_pos, hd13⟩
  set d₀ : ℝ := min d02 d13
  have hd₀_pos : 0 < d₀ := lt_min hd02_pos hd13_pos
  have hd₀_02 : ∀ z ∈ boundaryArc θ 0, ∀ w ∈ boundaryArc θ 2, d₀ ≤ ‖z - w‖ :=
    fun z hz w hw => (min_le_left _ _).trans (hd02 z hz w hw)
  have hd₀_13 : ∀ z ∈ boundaryArc θ 1, ∀ w ∈ boundaryArc θ 3, d₀ ≤ ‖z - w‖ :=
    fun z hz w hw => (min_le_right _ _).trans (hd13 z hz w hw)
  -- For any `δ > 0`, construct `ρ_δ` with `1 ≤ familyLength ρ_δ` and `metricArea ρ_δ ≤ (‖ρStar‖ + δ)²`
  have happrox : ∀ δ : ℝ, 0 < δ →
      ENNReal.ofReal (((‖ρStar‖ + δ) ^ 2)⁻¹) ≤ extremalLength closedUnitDisk (boundaryArc θ) := by
    intro δ hδ
    set R : ℝ := d₀ / 2
    have hR : 0 < R := by positivity
    -- Choose `M ≥ 2` so that the 4 logarithmic collars have total `L²` norm `≤ δ / 2`
    set M : ℝ := max 2 (768 / (δ / 2) ^ 2)
    have hM2 : 2 ≤ M := le_max_left _ _
    have hM_pos : 0 < M := by linarith
    set r : ℝ := R * Real.exp (-M)
    have hr_pos : 0 < r := mul_pos hR (Real.exp_pos _)
    have hr_lt_R : r < R := by
      have hexp : Real.exp (-M) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      exact mul_lt_of_lt_one_right hR hexp
    -- Define the 4-corner collar sum `η`
    let c : Fin 4 → ℂ := fun j => Complex.exp (↑(θ j) * Complex.I)
    let η : ℂ → ENNReal := fun z => ∑ j : Fin 4, logCollar (c j) r R z
    have hη_meas : Measurable η := Finset.measurable_sum Finset.univ fun j _ => logCollar_measurable _ _ _
    have hη_area : metricArea closedUnitDisk η ≤ ENNReal.ofReal ((δ / 2) ^ 2) := by
      have hsq_sum : ∀ z : ℂ, (η z) ^ 2 ≤ 4 * ∑ j : Fin 4, (logCollar (c j) r R z) ^ 2 := by
        intro z
        have h4 : ∀ a b c d : ENNReal, (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
          intro a b c d
          have h2xy : ∀ x y : ENNReal, 2 * (x * y) ≤ x ^ 2 + y ^ 2 := fun x y => by
            by_cases hx : x = ⊤
            · rw [hx, show (⊤ : ENNReal) ^ 2 = ⊤ by simp, top_add]; exact le_top
            by_cases hy : y = ⊤
            · rw [hy, show (⊤ : ENNReal) ^ 2 = ⊤ by simp, add_top]; exact le_top
            rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_toReal hy,
              ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
              ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (x.toReal - y.toReal)])
          have hsq2 : ∀ x y : ENNReal, (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := fun x y => by
            calc (x + y) ^ 2 = x ^ 2 + y ^ 2 + 2 * (x * y) := by ring
              _ ≤ x ^ 2 + y ^ 2 + (x ^ 2 + y ^ 2) := add_le_add_right (h2xy x y) _
              _ = 2 * (x ^ 2 + y ^ 2) := by ring
          calc (a + b + c + d) ^ 2 = ((a + b) + (c + d)) ^ 2 := by ring
            _ ≤ 2 * ((a + b) ^ 2 + (c + d) ^ 2) := hsq2 _ _
            _ ≤ 2 * (2 * (a ^ 2 + b ^ 2) + 2 * (c ^ 2 + d ^ 2)) := by
                gcongr
                · exact hsq2 a b
                · exact hsq2 c d
            _ = 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by ring
        simpa [η, Fin.sum_univ_four, add_assoc] using h4 _ _ _ _
      have h1 : metricArea closedUnitDisk η ≤
          4 * ∑ j : Fin 4, metricArea closedUnitDisk (logCollar (c j) r R) := by
        calc metricArea closedUnitDisk η
            ≤ ∫⁻ z in closedUnitDisk, 4 * ∑ j : Fin 4, (logCollar (c j) r R z) ^ 2 :=
              lintegral_mono hsq_sum
          _ = 4 * ∫⁻ z in closedUnitDisk, ∑ j : Fin 4, (logCollar (c j) r R z) ^ 2 :=
              lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun j _ =>
                (logCollar_measurable _ _ _).pow_const 2)
          _ = 4 * ∑ j : Fin 4, metricArea closedUnitDisk (logCollar (c j) r R) := by
              congr 1
              exact lintegral_finset_sum Finset.univ fun j _ => (logCollar_measurable _ _ _).pow_const 2
      have h2 : ∀ j : Fin 4, metricArea closedUnitDisk (logCollar (c j) r R) ≤
          ENNReal.ofReal ((M / Real.log 2 + 2) * (4 * Real.pi / M ^ 2)) := fun j =>
        logCollar_area_le hR hM2
      have h3 : 4 * ∑ j : Fin 4, metricArea closedUnitDisk (logCollar (c j) r R) ≤
          ENNReal.ofReal (16 * ((M / Real.log 2 + 2) * (4 * Real.pi / M ^ 2))) := by
        calc 4 * ∑ j : Fin 4, metricArea closedUnitDisk (logCollar (c j) r R)
            ≤ 4 * ∑ _j : Fin 4, ENNReal.ofReal ((M / Real.log 2 + 2) * (4 * Real.pi / M ^ 2)) := by
              gcongr; exact h2 _
          _ = 16 * ENNReal.ofReal ((M / Real.log 2 + 2) * (4 * Real.pi / M ^ 2)) := by
              simp [Finset.sum_const, Finset.card_univ]; ring
          _ = ENNReal.ofReal (16 * ((M / Real.log 2 + 2) * (4 * Real.pi / M ^ 2))) := by
              rw [← ENNReal.ofReal_ofNat 16, ← ENNReal.ofReal_mul (by norm_num)]
      have h4 : 16 * ((M / Real.log 2 + 2) * (4 * Real.pi / M ^ 2)) ≤ (δ / 2) ^ 2 := by
        have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hpi : Real.pi < 4 := Real.pi_lt_four
        have hM_div : M / Real.log 2 ≤ 2 * M := by
          rw [div_le_iff₀ (by linarith : 0 < Real.log 2)]; nlinarith
        have hM_sum : M / Real.log 2 + 2 ≤ 3 * M := by linarith
        have hnum : 16 * ((M / Real.log 2 + 2) * (4 * Real.pi / M ^ 2)) ≤ 768 / M := by
          have h1 : (M / Real.log 2 + 2) * (4 * Real.pi / M ^ 2) ≤ (3 * M) * (16 / M ^ 2) :=
            mul_le_mul hM_sum (div_le_div_of_nonneg_right (by linarith) (sq_nonneg M))
              (div_nonneg (by positivity) (sq_nonneg M)) (by linarith)
          have h2 : 16 * ((3 * M) * (16 / M ^ 2)) = 768 / M := by field_simp [hM_pos.ne']; ring
          linarith
        have hM_ge : 768 / (δ / 2) ^ 2 ≤ M := le_max_right _ _
        have h768 : 768 / M ≤ (δ / 2) ^ 2 := by
          rw [div_le_iff₀ hM_pos]
          have := (div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < δ / 2))).mp hM_ge
          linarith
        exact hnum.trans h768
      exact h1.trans (h3.trans (ENNReal.ofReal_le_ofReal h4))
    -- Choose `ε > 0` small enough for the window stub tail bound
    set τ : ℝ := min (1 / 4) (δ / (4 * ‖ρStar‖))
    have hτ_pos : 0 < τ := lt_min (by norm_num) (by positivity)
    rcases tail_integral_small ρStar (sq_pos_of_pos (div_pos hτ_pos (by norm_num : (0 : ℝ) < 36))) with
      ⟨ε₀, hε₀_pos, hε₀_tail⟩
    set ε : ℝ := min (min (r / 6) (1 / 16)) ε₀
    have hε0 : 0 < ε := lt_min (lt_min (by positivity) (by norm_num)) hε₀_pos
    have hε8 : ε < 1 / 8 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
    have h6ε : 6 * ε ≤ r := by
      have : ε ≤ r / 6 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    have hε_le : ε ≤ ε₀ := min_le_right _ _
    set t_ε : ℝ := 36 * Real.sqrt (∫ ζ in closedUnitDisk \ Metric.ball (0 : ℂ) (1 - 3 * ε), (ρStar ζ) ^ 2)
    have ht_nn : 0 ≤ t_ε := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have ht_le_τ : t_ε ≤ τ := by
      have hsq := hε₀_tail ε hε0 hε_le
      have hrt : Real.sqrt (∫ ζ in closedUnitDisk \ Metric.ball (0 : ℂ) (1 - 3 * ε), (ρStar ζ) ^ 2) ≤ τ / 36 := by
        rw [Real.sqrt_le_left (by positivity)]
        exact hsq.le
      linarith
    have ht_lt_half : t_ε < 1 / 2 := lt_of_le_of_lt (ht_le_τ.trans (min_le_left _ _)) (by norm_num)
    have h1mt_pos : 0 < 1 - t_ε := by linarith
    have hscale_bound : (1 - t_ε)⁻¹ * ‖ρStar‖ ≤ ‖ρStar‖ + δ / 2 := by
      have h1' : t_ε * ‖ρStar‖ ≤ δ / 4 := by
        have ht2 : t_ε ≤ δ / (4 * ‖ρStar‖) := ht_le_τ.trans (min_le_right _ _)
        calc t_ε * ‖ρStar‖ ≤ (δ / (4 * ‖ρStar‖)) * ‖ρStar‖ := mul_le_mul_of_nonneg_right ht2 hnorm_pos.le
          _ = δ / 4 := by field_simp [hnorm_pos.ne']
      rw [inv_mul_le_iff₀ h1mt_pos]
      nlinarith
    -- Pick a measurable nonnegative representative `ρStar_m` of `ρStar`
    let f_m : ℂ → ℝ := fun z => max 0 ((Lp.aestronglyMeasurable ρStar).mk ρStar z)
    let ρStar_m : ℂ → ENNReal := fun z => ENNReal.ofReal (f_m z)
    have hf_m_meas : Measurable f_m :=
      measurable_const.max (Lp.aestronglyMeasurable ρStar).measurable_mk
    have hρStar_m_meas : Measurable ρStar_m := ENNReal.continuous_ofReal.measurable.comp hf_m_meas
    have hfm_ae : f_m =ᵐ[volume.restrict closedUnitDisk] ρStar := by
      filter_upwards [(Lp.aestronglyMeasurable ρStar).ae_eq_mk, hmin.1.1] with ζ hmk hnn
      have hnn' : 0 ≤ ρStar ζ := hnn
      simp only [f_m, ← hmk, max_eq_right hnn']
    have hρStar_m_area : metricArea closedUnitDisk ρStar_m = ENNReal.ofReal (‖ρStar‖ ^ 2) := by
      have hnorm_eq : ‖ρStar‖ ^ 2 = ∫ ζ in closedUnitDisk, (ρStar ζ) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
        dsimp only
        rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      rw [hnorm_eq, ofReal_integral_eq_lintegral_ofReal (Lp.memLp ρStar).integrable_sq
        (ae_of_all _ fun _ => sq_nonneg _)]
      refine lintegral_congr_ae ?_
      filter_upwards [hfm_ae, hmin.1.1] with ζ hζ hnn
      have hnn' : 0 ≤ ρStar ζ := hnn
      simp only [ρStar_m, hζ, ENNReal.ofReal_pow hnn']
    -- Define the mollified density `ρ_ε` and its rescaling `ρ̃_ε`
    let ρ_ε : ℂ → ENNReal := fun z =>
      (volume (Metric.ball (0 : ℂ) ε))⁻¹ *
        ∫⁻ w in Metric.ball (0 : ℂ) ε, closedUnitDisk.indicator ρStar_m ((1 - 2 * ε) • z + w)
    have hρ_ε_meas : Measurable ρ_ε := by
      refine Measurable.const_mul ?_ _
      have hm : Measurable (fun p : ℂ × ℂ =>
          closedUnitDisk.indicator ρStar_m ((1 - 2 * ε) • p.1 + p.2)) :=
        (hρStar_m_meas.indicator measurableSet_closedBall).comp
          ((measurable_fst.const_smul (1 - 2 * ε)).add measurable_snd)
      exact hm.lintegral_prod_right'
    have hVpos : 0 < volume (Metric.ball (0 : ℂ) ε) := (volume_ball_complex_pos hε0).1
    have hVfin : volume (Metric.ball (0 : ℂ) ε) < ⊤ := (volume_ball_complex_pos hε0).2
    have hρ_ε_area : metricArea closedUnitDisk ρ_ε ≤
        ENNReal.ofReal (((1 - 2 * ε) ^ 2)⁻¹ * ‖ρStar‖ ^ 2) := by
      have hpt_sq : ∀ z : ℂ, (ρ_ε z) ^ 2 ≤
          (volume (Metric.ball (0 : ℂ) ε))⁻¹ *
            ∫⁻ w in Metric.ball (0 : ℂ) ε,
              (closedUnitDisk.indicator ρStar_m ((1 - 2 * ε) • z + w)) ^ 2 := by
        intro z
        have hm_w : Measurable (fun w : ℂ =>
            closedUnitDisk.indicator ρStar_m ((1 - 2 * ε) • z + w)) :=
          (hρStar_m_meas.indicator measurableSet_closedBall).comp (measurable_const.add measurable_id)
        have hcs := sq_lintegral_le_volume_mul_lintegral_sq (μ := volume.restrict (Metric.ball (0 : ℂ) ε))
          hm_w (by simpa [Measure.restrict_apply_univ] using hVfin)
        simp only [Measure.restrict_apply_univ] at hcs
        unfold ρ_ε
        rw [mul_pow]
        calc (volume (Metric.ball (0 : ℂ) ε))⁻¹ ^ 2 *
              (∫⁻ w in Metric.ball (0 : ℂ) ε, closedUnitDisk.indicator ρStar_m ((1 - 2 * ε) • z + w)) ^ 2
            ≤ (volume (Metric.ball (0 : ℂ) ε))⁻¹ ^ 2 *
              (volume (Metric.ball (0 : ℂ) ε) *
                ∫⁻ w in Metric.ball (0 : ℂ) ε,
                  (closedUnitDisk.indicator ρStar_m ((1 - 2 * ε) • z + w)) ^ 2) :=
              mul_le_mul' le_rfl hcs
          _ = ((volume (Metric.ball (0 : ℂ) ε))⁻¹ *
                ((volume (Metric.ball (0 : ℂ) ε))⁻¹ * volume (Metric.ball (0 : ℂ) ε))) *
              ∫⁻ w in Metric.ball (0 : ℂ) ε,
                (closedUnitDisk.indicator ρStar_m ((1 - 2 * ε) • z + w)) ^ 2 := by ring
          _ = (volume (Metric.ball (0 : ℂ) ε))⁻¹ *
              ∫⁻ w in Metric.ball (0 : ℂ) ε,
                (closedUnitDisk.indicator ρStar_m ((1 - 2 * ε) • z + w)) ^ 2 := by
              rw [ENNReal.inv_mul_cancel hVpos.ne' hVfin.ne, mul_one]
      have hm_prod : Measurable (fun p : ℂ × ℂ =>
          (closedUnitDisk.indicator ρStar_m ((1 - 2 * ε) • p.1 + p.2)) ^ 2) :=
        ((hρStar_m_meas.indicator measurableSet_closedBall).comp
          ((measurable_fst.const_smul (1 - 2 * ε)).add measurable_snd)).pow_const 2
      calc metricArea closedUnitDisk ρ_ε
          ≤ ∫⁻ z in closedUnitDisk, (volume (Metric.ball (0 : ℂ) ε))⁻¹ *
              ∫⁻ w in Metric.ball (0 : ℂ) ε,
                (closedUnitDisk.indicator ρStar_m ((1 - 2 * ε) • z + w)) ^ 2 :=
            lintegral_mono hpt_sq
        _ = (volume (Metric.ball (0 : ℂ) ε))⁻¹ *
              ∫⁻ z in closedUnitDisk, ∫⁻ w in Metric.ball (0 : ℂ) ε,
                (closedUnitDisk.indicator ρStar_m ((1 - 2 * ε) • z + w)) ^ 2 :=
            lintegral_const_mul _ hm_prod.lintegral_prod_right'
        _ = (volume (Metric.ball (0 : ℂ) ε))⁻¹ *
              ∫⁻ w in Metric.ball (0 : ℂ) ε, ∫⁻ z in closedUnitDisk,
                (closedUnitDisk.indicator ρStar_m ((1 - 2 * ε) • z + w)) ^ 2 := by
            rw [lintegral_lintegral_swap hm_prod.aemeasurable]
        _ ≤ (volume (Metric.ball (0 : ℂ) ε))⁻¹ *
              ∫⁻ _w in Metric.ball (0 : ℂ) ε,
                ENNReal.ofReal (((1 - 2 * ε) ^ 2)⁻¹) * metricArea closedUnitDisk ρStar_m := by
            refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_ball fun w _ => ?_)
            calc ∫⁻ z in closedUnitDisk, (closedUnitDisk.indicator ρStar_m ((1 - 2 * ε) • z + w)) ^ 2
                ≤ ∫⁻ z : ℂ, (closedUnitDisk.indicator ρStar_m ((1 - 2 * ε) • z + w)) ^ 2 :=
                  setLIntegral_le_lintegral _ _
              _ = ENNReal.ofReal (((1 - 2 * ε) ^ 2)⁻¹) *
                    ∫⁻ ζ : ℂ, (closedUnitDisk.indicator ρStar_m ζ) ^ 2 :=
                  lintegral_comp_smul_add_complex (by linarith : 0 < 1 - 2 * ε) w
                    ((hρStar_m_meas.indicator measurableSet_closedBall).pow_const 2)
              _ = ENNReal.ofReal (((1 - 2 * ε) ^ 2)⁻¹) * metricArea closedUnitDisk ρStar_m := by
                  congr 1
                  have hD_meas : MeasurableSet closedUnitDisk := measurableSet_closedBall
                  rw [show metricArea closedUnitDisk ρStar_m = ∫⁻ ζ in closedUnitDisk, (ρStar_m ζ) ^ 2 from rfl,
                    ← lintegral_indicator hD_meas]
                  refine lintegral_congr fun ζ => ?_
                  by_cases hζ : ζ ∈ closedUnitDisk
                  · simp [Set.indicator_of_mem hζ]
                  · simp [Set.indicator_of_notMem hζ]
        _ = ENNReal.ofReal (((1 - 2 * ε) ^ 2)⁻¹) * metricArea closedUnitDisk ρStar_m := by
            rw [setLIntegral_const, mul_comm _ (volume _), ← mul_assoc,
              ENNReal.inv_mul_cancel hVpos.ne' hVfin.ne, one_mul]
        _ = ENNReal.ofReal (((1 - 2 * ε) ^ 2)⁻¹ * ‖ρStar‖ ^ 2) := by
            rw [hρStar_m_area, ← ENNReal.ofReal_mul (by positivity)]
    let ρT_ε : ℂ → ENNReal := fun z => ENNReal.ofReal ((1 - 2 * ε) / (1 - t_ε)) * ρ_ε z
    have hρT_ε_meas : Measurable ρT_ε := hρ_ε_meas.const_mul _
    have hρT_ε_area : metricArea closedUnitDisk ρT_ε ≤ ENNReal.ofReal ((‖ρStar‖ + δ / 2) ^ 2) := by
      calc metricArea closedUnitDisk ρT_ε
          = ENNReal.ofReal ((1 - 2 * ε) / (1 - t_ε)) ^ 2 * metricArea closedUnitDisk ρ_ε := by
              unfold metricArea ρT_ε
              simp_rw [mul_pow]
              exact lintegral_const_mul _ (hρ_ε_meas.pow_const 2)
        _ ≤ ENNReal.ofReal ((1 - 2 * ε) / (1 - t_ε)) ^ 2 *
              ENNReal.ofReal (((1 - 2 * ε) ^ 2)⁻¹ * ‖ρStar‖ ^ 2) :=
            mul_le_mul' le_rfl hρ_ε_area
        _ = ENNReal.ofReal (((1 - t_ε)⁻¹ * ‖ρStar‖) ^ 2) := by
            rw [← ENNReal.ofReal_pow (div_nonneg (by linarith) h1mt_pos.le), ← ENNReal.ofReal_mul (sq_nonneg _)]
            congr 1; field_simp [(by linarith : (1 - 2 * ε) ≠ 0), h1mt_pos.ne']
        _ ≤ ENNReal.ofReal ((‖ρStar‖ + δ / 2) ^ 2) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hnn : 0 ≤ (1 - t_ε)⁻¹ * ‖ρStar‖ := mul_nonneg (inv_nonneg.mpr h1mt_pos.le) hnorm_pos.le
            nlinarith [hscale_bound, hnorm_pos, hδ, hnn]
    -- Final competitor `ρ_δ := ρT_ε + η`
    let ρ_δ : ℂ → ENNReal := fun z => ρT_ε z + η z
    have hρ_δ_meas : Measurable ρ_δ := hρT_ε_meas.add hη_meas
    have hρ_δ_area_le : metricArea closedUnitDisk ρ_δ ≤ ENNReal.ofReal ((‖ρStar‖ + δ) ^ 2) := by
      have h := metricArea_add_le hρT_ε_meas hη_meas (by linarith : 0 < ‖ρStar‖ + δ / 2)
        (by linarith : 0 < δ / 2) hρT_ε_area hη_area
      have heq : (‖ρStar‖ + δ / 2) + δ / 2 = ‖ρStar‖ + δ := by ring
      rwa [heq] at h
    -- Show `1 ≤ familyLength closedUnitDisk (boundaryArc θ) ρ_δ`
    have hρ_δ_len : 1 ≤ familyLength closedUnitDisk (boundaryArc θ) ρ_δ := by
      refine le_iInf fun Γ => ?_
      by_cases hnear : (∃ j : Fin 4, ‖Γ.e1.toFun 0 - c j‖ < r) ∨
          (∃ j : Fin 4, ‖Γ.e2.toFun 0 - c j‖ < r) ∨
          (∃ j : Fin 4, ‖Γ.e3.toFun 1 - c j‖ < r) ∨
          (∃ j : Fin 4, ‖Γ.e4.toFun 1 - c j‖ < r)
      · -- Case 1: some leaf is within `r` of corner `c j` → collar `logCollar (c j) r R` gives `≥ 1`!
        have hcol_le : ∀ j : Fin 4,
            hGraphLength (logCollar (c j) r R) Γ ≤ hGraphLength ρ_δ Γ := fun j => by
          have hpt : ∀ z : ℂ, logCollar (c j) r R z ≤ ρ_δ z := fun z =>
            (Finset.single_le_sum (fun _ _ => show (0 : ENNReal) ≤ _ from bot_le) (Finset.mem_univ j)).trans le_add_self
          have hcur : ∀ γ : PiecewiseC1 closedUnitDisk,
              curveLength (logCollar (c j) r R) γ ≤ curveLength ρ_δ γ := fun γ =>
            Finset.sum_le_sum fun i _ => lintegral_mono fun t => mul_le_mul' (hpt _) le_rfl
          unfold hGraphLength
          exact add_le_add (add_le_add (add_le_add (add_le_add (hcur _) (hcur _)) (hcur _)) (hcur _)) (hcur _)
        have h2R : d₀ = 2 * R := by simp only [R]; ring
        rcases hnear with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
        · have hopp : R ≤ ‖Γ.e3.toFun 1 - c j‖ := by
            have hd := hd₀_02 _ Γ.e1_start _ Γ.e3_end
            have htri : ‖Γ.e1.toFun 0 - Γ.e3.toFun 1‖ ≤ ‖Γ.e1.toFun 0 - c j‖ + ‖Γ.e3.toFun 1 - c j‖ := by
              calc ‖Γ.e1.toFun 0 - Γ.e3.toFun 1‖
                  = ‖(Γ.e1.toFun 0 - c j) - (Γ.e3.toFun 1 - c j)‖ := by congr 1; ring
                _ ≤ ‖Γ.e1.toFun 0 - c j‖ + ‖Γ.e3.toFun 1 - c j‖ := norm_sub_le _ _
            linarith [hr_lt_R, h2R]
          exact (logCollar_hGraph_lower_bound hr_pos hr_lt_R Γ (Or.inl ⟨hj.le, hopp⟩)).trans (hcol_le j)
        · have hopp : R ≤ ‖Γ.e4.toFun 1 - c j‖ := by
            have hd := hd₀_13 _ Γ.e2_start _ Γ.e4_end
            have htri : ‖Γ.e2.toFun 0 - Γ.e4.toFun 1‖ ≤ ‖Γ.e2.toFun 0 - c j‖ + ‖Γ.e4.toFun 1 - c j‖ := by
              calc ‖Γ.e2.toFun 0 - Γ.e4.toFun 1‖
                  = ‖(Γ.e2.toFun 0 - c j) - (Γ.e4.toFun 1 - c j)‖ := by congr 1; ring
                _ ≤ ‖Γ.e2.toFun 0 - c j‖ + ‖Γ.e4.toFun 1 - c j‖ := norm_sub_le _ _
            linarith [hr_lt_R, h2R]
          exact (logCollar_hGraph_lower_bound hr_pos hr_lt_R Γ (Or.inr (Or.inl ⟨hj.le, hopp⟩))).trans (hcol_le j)
        · have hopp : R ≤ ‖Γ.e1.toFun 0 - c j‖ := by
            have hd := hd₀_02 _ Γ.e1_start _ Γ.e3_end
            have htri : ‖Γ.e1.toFun 0 - Γ.e3.toFun 1‖ ≤ ‖Γ.e1.toFun 0 - c j‖ + ‖Γ.e3.toFun 1 - c j‖ := by
              calc ‖Γ.e1.toFun 0 - Γ.e3.toFun 1‖
                  = ‖(Γ.e1.toFun 0 - c j) - (Γ.e3.toFun 1 - c j)‖ := by congr 1; ring
                _ ≤ ‖Γ.e1.toFun 0 - c j‖ + ‖Γ.e3.toFun 1 - c j‖ := norm_sub_le _ _
            linarith [hr_lt_R, h2R]
          exact (logCollar_hGraph_lower_bound hr_pos hr_lt_R Γ (Or.inr (Or.inr (Or.inl ⟨hj.le, hopp⟩)))).trans (hcol_le j)
        · have hopp : R ≤ ‖Γ.e2.toFun 0 - c j‖ := by
            have hd := hd₀_13 _ Γ.e2_start _ Γ.e4_end
            have htri : ‖Γ.e2.toFun 0 - Γ.e4.toFun 1‖ ≤ ‖Γ.e2.toFun 0 - c j‖ + ‖Γ.e4.toFun 1 - c j‖ := by
              calc ‖Γ.e2.toFun 0 - Γ.e4.toFun 1‖
                  = ‖(Γ.e2.toFun 0 - c j) - (Γ.e4.toFun 1 - c j)‖ := by congr 1; ring
                _ ≤ ‖Γ.e2.toFun 0 - c j‖ + ‖Γ.e4.toFun 1 - c j‖ := norm_sub_le _ _
            linarith [hr_lt_R, h2R]
          exact (logCollar_hGraph_lower_bound hr_pos hr_lt_R Γ (Or.inr (Or.inr (Or.inr ⟨hj.le, hopp⟩)))).trans (hcol_le j)
      · -- Case 2: all 4 leaves are at distance `≥ r` from all 4 corners → `ρ̃_ε` gives `≥ 1`!
        push Not at hnear
        rcases hnear with ⟨hfar1, hfar2, hfar3, hfar4⟩
        have hg_mld := windowAvg_isMeanLengthDensity hθ Γ hε0 hε8 h6ε hfar1 hfar2 hfar3 hfar4
        have hinner_ge : (1 : ℝ) ≤ @inner ℝ _ _ ρStar
            ((hGraphWinDensity_memLp hε0 hε8 Γ).toLp (hGraphWinDensity ε Γ)) :=
          hmin.1.2 _ hg_mld
        -- Split `inner ρStar g_Γ` into 5 edges + 4 stubs
        have hpair_edge : ∀ γ : PiecewiseC1 closedUnitDisk,
            ENNReal.ofReal (@inner ℝ _ _ ρStar ((edgeWinDensity_memLp hε0 hε8 γ).toLp (edgeWinDensity ε γ))) =
              ENNReal.ofReal (1 - 2 * ε) * curveLength ρ_ε γ := by
          intro γ
          have h1 : ENNReal.ofReal (@inner ℝ _ _ ρStar ((edgeWinDensity_memLp hε0 hε8 γ).toLp (edgeWinDensity ε γ))) =
              ∫⁻ ζ in closedUnitDisk, ρStar_m ζ * ENNReal.ofReal (edgeWinDensity ε γ ζ) := by
            rw [L2.inner_def]
            have hint : Integrable
                (fun ζ => inner ℝ (ρStar ζ) (((edgeWinDensity_memLp hε0 hε8 γ).toLp (edgeWinDensity ε γ)) ζ))
                (volume.restrict closedUnitDisk) :=
              L2.integrable_inner ρStar ((edgeWinDensity_memLp hε0 hε8 γ).toLp (edgeWinDensity ε γ))
            have hnn : 0 ≤ᵐ[volume.restrict closedUnitDisk]
                fun ζ => inner ℝ (ρStar ζ) (((edgeWinDensity_memLp hε0 hε8 γ).toLp (edgeWinDensity ε γ)) ζ) := by
              filter_upwards [hmin.1.1, (edgeWinDensity_memLp hε0 hε8 γ).coeFn_toLp] with ζ hρζ hgζ
              change (0 : ℝ) ≤ _ * ρStar ζ
              rw [hgζ]
              exact mul_nonneg (edgeWinDensity_nonneg hε0 hε8 γ ζ) hρζ
            rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
            refine lintegral_congr_ae ?_
            filter_upwards [hfm_ae, hmin.1.1, (edgeWinDensity_memLp hε0 hε8 γ).coeFn_toLp] with ζ hζ hρζ hgζ
            change ENNReal.ofReal (_ * ρStar ζ) = ρStar_m ζ * ENNReal.ofReal (edgeWinDensity ε γ ζ)
            rw [hgζ, ENNReal.ofReal_mul (edgeWinDensity_nonneg hε0 hε8 γ ζ), mul_comm]
            simp only [ρStar_m, hζ]
          rw [h1, ← edgeWinDensity_pairing hε0 hε8 γ hρStar_m_meas]
          -- Now swap `∫⁻ w in B(0, ε)` inside `curveLength ρ_ε γ`!
          unfold curveLength
          rw [Finset.mul_sum]
          have hsw : ∀ i : Fin γ.nSeg,
              (volume (Metric.ball (0 : ℂ) ε))⁻¹ *
                ∫⁻ w in Metric.ball (0 : ℂ) ε,
                  ENNReal.ofReal (1 - 2 * ε) *
                    ∫⁻ t in Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ),
                      ρStar_m ((1 - 2 * ε) • γ.toFun t + w) * ENNReal.ofReal ‖γ.segDeriv i t‖ =
              ENNReal.ofReal (1 - 2 * ε) *
                ∫⁻ t in Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ),
                  ρ_ε (γ.toFun t) * ENNReal.ofReal ‖γ.segDeriv i t‖ := by
            intro i
            let Ii := Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ)
            have hsub : Ii ⊆ Set.Icc 0 1 := fun t ht =>
              ⟨(γ.nodes_zero.symm.trans_le (γ.nodes_strictMono.monotone (Fin.zero_le i.castSucc))).trans ht.1.le,
                ht.2.le.trans ((γ.nodes_strictMono.monotone (Fin.le_last i.succ)).trans γ.nodes_last.le)⟩
            have hopen : IsOpen (Metric.ball (0 : ℂ) ε ×ˢ Ii) := Metric.isOpen_ball.prod isOpen_Ioo
            have hcont1 : ContinuousOn (fun p : ℂ × ℝ => (1 - 2 * ε) • γ.toFun p.2 + p.1)
                (Metric.ball (0 : ℂ) ε ×ˢ Ii) :=
              (((γ.continuousOn.mono hsub).comp continuous_snd.continuousOn (fun p hp => hp.2)).const_smul (1 - 2 * ε)).add
                continuous_fst.continuousOn
            have hcont2 : ContinuousOn (fun p : ℂ × ℝ => ENNReal.ofReal ‖γ.segDeriv i p.2‖)
                (Metric.ball (0 : ℂ) ε ×ˢ Ii) :=
              ENNReal.continuous_ofReal.comp_continuousOn
                (((γ.derivContinuous i).mono Set.Ioo_subset_Icc_self).norm.comp continuous_snd.continuousOn
                  (fun p hp => hp.2))
            have hm_prod : AEMeasurable
                (fun p : ℂ × ℝ => ρStar_m ((1 - 2 * ε) • γ.toFun p.2 + p.1) * ENNReal.ofReal ‖γ.segDeriv i p.2‖)
                ((volume.restrict (Metric.ball (0 : ℂ) ε)).prod (volume.restrict Ii)) := by
              rw [Measure.prod_restrict]
              exact (hρStar_m_meas.comp_aemeasurable (hcont1.aemeasurable hopen.measurableSet)).mul
                (hcont2.aemeasurable hopen.measurableSet)
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
              mul_comm (volume (Metric.ball (0 : ℂ) ε))⁻¹, mul_assoc]
            congr 1
            rw [lintegral_lintegral_swap hm_prod, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hVpos.ne')]
            refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
            have hγt : γ.toFun t ∈ closedUnitDisk := γ.mapsTo t (hsub ht)
            have hind_eq : ∀ w ∈ Metric.ball (0 : ℂ) ε,
                ρStar_m ((1 - 2 * ε) • γ.toFun t + w) =
                  closedUnitDisk.indicator ρStar_m ((1 - 2 * ε) • γ.toFun t + w) := fun w hw => by
              have hmemD : (1 - 2 * ε) • γ.toFun t + w ∈ closedUnitDisk := by
                simp only [closedUnitDisk, Metric.mem_closedBall, dist_zero_right] at hγt ⊢
                have hwn : ‖w‖ < ε := by simpa [Metric.mem_ball, dist_zero_right] using hw
                calc ‖(1 - 2 * ε) • γ.toFun t + w‖
                    ≤ ‖(1 - 2 * ε) • γ.toFun t‖ + ‖w‖ := norm_add_le _ _
                  _ = (1 - 2 * ε) * ‖γ.toFun t‖ + ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg (by linarith)]
                  _ ≤ (1 - 2 * ε) * 1 + ε := by nlinarith
                  _ ≤ 1 := by linarith
              exact (Set.indicator_of_mem hmemD _).symm
            have hm_w : Measurable (fun w : ℂ => ρStar_m ((1 - 2 * ε) • γ.toFun t + w)) :=
              hρStar_m_meas.comp (measurable_const.add measurable_id)
            rw [lintegral_mul_const _ hm_w, ← mul_assoc]
            congr 1
            unfold ρ_ε
            congr 1
            exact setLIntegral_congr_fun measurableSet_ball hind_eq
          -- Combine `hsw` across `Fin γ.nSeg`
          have hm_seg : ∀ i : Fin γ.nSeg, AEMeasurable (fun w : ℂ =>
              ENNReal.ofReal (1 - 2 * ε) *
                ∫⁻ t in Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ),
                  ρStar_m ((1 - 2 * ε) • γ.toFun t + w) * ENNReal.ofReal ‖γ.segDeriv i t‖)
              (volume.restrict (Metric.ball (0 : ℂ) ε)) := fun i => by
            refine AEMeasurable.const_mul ?_ _
            let Ii := Set.Ioo (γ.nodes i.castSucc) (γ.nodes i.succ)
            have hsub : Ii ⊆ Set.Icc 0 1 := fun t ht =>
              ⟨(γ.nodes_zero.symm.trans_le (γ.nodes_strictMono.monotone (Fin.zero_le i.castSucc))).trans ht.1.le,
                ht.2.le.trans ((γ.nodes_strictMono.monotone (Fin.le_last i.succ)).trans γ.nodes_last.le)⟩
            have hopen : IsOpen (Metric.ball (0 : ℂ) ε ×ˢ Ii) := Metric.isOpen_ball.prod isOpen_Ioo
            have hcont1 : ContinuousOn (fun p : ℂ × ℝ => (1 - 2 * ε) • γ.toFun p.2 + p.1)
                (Metric.ball (0 : ℂ) ε ×ˢ Ii) :=
              (((γ.continuousOn.mono hsub).comp continuous_snd.continuousOn (fun p hp => hp.2)).const_smul (1 - 2 * ε)).add
                continuous_fst.continuousOn
            have hcont2 : ContinuousOn (fun p : ℂ × ℝ => ENNReal.ofReal ‖γ.segDeriv i p.2‖)
                (Metric.ball (0 : ℂ) ε ×ˢ Ii) :=
              ENNReal.continuous_ofReal.comp_continuousOn
                (((γ.derivContinuous i).mono Set.Ioo_subset_Icc_self).norm.comp continuous_snd.continuousOn
                  (fun p hp => hp.2))
            have hm_prod : AEMeasurable
                (fun p : ℂ × ℝ => ρStar_m ((1 - 2 * ε) • γ.toFun p.2 + p.1) * ENNReal.ofReal ‖γ.segDeriv i p.2‖)
                ((volume.restrict (Metric.ball (0 : ℂ) ε)).prod (volume.restrict Ii)) := by
              rw [Measure.prod_restrict]
              exact (hρStar_m_meas.comp_aemeasurable (hcont1.aemeasurable hopen.measurableSet)).mul
                (hcont2.aemeasurable hopen.measurableSet)
            exact hm_prod.lintegral_prod_right'
          simp_rw [Finset.mul_sum]
          rw [lintegral_finsetSum' Finset.univ fun i _ => hm_seg i, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => hsw i
        -- Expand `inner ρStar g_Γ` as sum of 5 edges + 4 stubs
        have hsplit :
            @inner ℝ _ _ ρStar ((hGraphWinDensity_memLp hε0 hε8 Γ).toLp (hGraphWinDensity ε Γ)) =
            @inner ℝ _ _ ρStar ((edgeWinDensity_memLp hε0 hε8 Γ.e0).toLp (edgeWinDensity ε Γ.e0)) +
            @inner ℝ _ _ ρStar ((edgeWinDensity_memLp hε0 hε8 Γ.e1).toLp (edgeWinDensity ε Γ.e1)) +
            @inner ℝ _ _ ρStar ((edgeWinDensity_memLp hε0 hε8 Γ.e2).toLp (edgeWinDensity ε Γ.e2)) +
            @inner ℝ _ _ ρStar ((edgeWinDensity_memLp hε0 hε8 Γ.e3).toLp (edgeWinDensity ε Γ.e3)) +
            @inner ℝ _ _ ρStar ((edgeWinDensity_memLp hε0 hε8 Γ.e4).toLp (edgeWinDensity ε Γ.e4)) +
            @inner ℝ _ _ ρStar ((stubWinDensity_memLp hε0 (Γ.e1.toFun 0)).toLp (stubWinDensity ε (Γ.e1.toFun 0))) +
            @inner ℝ _ _ ρStar ((stubWinDensity_memLp hε0 (Γ.e2.toFun 0)).toLp (stubWinDensity ε (Γ.e2.toFun 0))) +
            @inner ℝ _ _ ρStar ((stubWinDensity_memLp hε0 (Γ.e3.toFun 1)).toLp (stubWinDensity ε (Γ.e3.toFun 1))) +
            @inner ℝ _ _ ρStar ((stubWinDensity_memLp hε0 (Γ.e4.toFun 1)).toLp (stubWinDensity ε (Γ.e4.toFun 1))) := by
          have htoLp_eq :
              (hGraphWinDensity_memLp hε0 hε8 Γ).toLp (hGraphWinDensity ε Γ) =
              (edgeWinDensity_memLp hε0 hε8 Γ.e0).toLp (edgeWinDensity ε Γ.e0) +
              (edgeWinDensity_memLp hε0 hε8 Γ.e1).toLp (edgeWinDensity ε Γ.e1) +
              (edgeWinDensity_memLp hε0 hε8 Γ.e2).toLp (edgeWinDensity ε Γ.e2) +
              (edgeWinDensity_memLp hε0 hε8 Γ.e3).toLp (edgeWinDensity ε Γ.e3) +
              (edgeWinDensity_memLp hε0 hε8 Γ.e4).toLp (edgeWinDensity ε Γ.e4) +
              (stubWinDensity_memLp hε0 (Γ.e1.toFun 0)).toLp (stubWinDensity ε (Γ.e1.toFun 0)) +
              (stubWinDensity_memLp hε0 (Γ.e2.toFun 0)).toLp (stubWinDensity ε (Γ.e2.toFun 0)) +
              (stubWinDensity_memLp hε0 (Γ.e3.toFun 1)).toLp (stubWinDensity ε (Γ.e3.toFun 1)) +
              (stubWinDensity_memLp hε0 (Γ.e4.toFun 1)).toLp (stubWinDensity ε (Γ.e4.toFun 1)) := by
            simp only [← MemLp.toLp_add]
            rfl
          rw [htoLp_eq]
          simp only [inner_add_right]
        -- Each of the 4 stubs is `≤ 9 * √(tail)`, so the 5 edges sum to `≥ 1 - t_ε`!
        have hs1 := stubWinDensity_inner_le hε0 hε8 (boundaryArc_norm_eq_one Γ.e1_start) ρStar hmin.1.1
        have hs2 := stubWinDensity_inner_le hε0 hε8 (boundaryArc_norm_eq_one Γ.e2_start) ρStar hmin.1.1
        have hs3 := stubWinDensity_inner_le hε0 hε8 (boundaryArc_norm_eq_one Γ.e3_end) ρStar hmin.1.1
        have hs4 := stubWinDensity_inner_le hε0 hε8 (boundaryArc_norm_eq_one Γ.e4_end) ρStar hmin.1.1
        have hedge_sum_ge : 1 - t_ε ≤
            @inner ℝ _ _ ρStar ((edgeWinDensity_memLp hε0 hε8 Γ.e0).toLp (edgeWinDensity ε Γ.e0)) +
            @inner ℝ _ _ ρStar ((edgeWinDensity_memLp hε0 hε8 Γ.e1).toLp (edgeWinDensity ε Γ.e1)) +
            @inner ℝ _ _ ρStar ((edgeWinDensity_memLp hε0 hε8 Γ.e2).toLp (edgeWinDensity ε Γ.e2)) +
            @inner ℝ _ _ ρStar ((edgeWinDensity_memLp hε0 hε8 Γ.e3).toLp (edgeWinDensity ε Γ.e3)) +
            @inner ℝ _ _ ρStar ((edgeWinDensity_memLp hε0 hε8 Γ.e4).toLp (edgeWinDensity ε Γ.e4)) := by
          linarith [hinner_ge, hsplit, hs1, hs2, hs3, hs4]
        have hlen_eps : ENNReal.ofReal (1 - t_ε) ≤ ENNReal.ofReal (1 - 2 * ε) * hGraphLength ρ_ε Γ := by
          calc ENNReal.ofReal (1 - t_ε)
              ≤ ENNReal.ofReal (
                  @inner ℝ _ _ ρStar ((edgeWinDensity_memLp hε0 hε8 Γ.e0).toLp (edgeWinDensity ε Γ.e0)) +
                  @inner ℝ _ _ ρStar ((edgeWinDensity_memLp hε0 hε8 Γ.e1).toLp (edgeWinDensity ε Γ.e1)) +
                  @inner ℝ _ _ ρStar ((edgeWinDensity_memLp hε0 hε8 Γ.e2).toLp (edgeWinDensity ε Γ.e2)) +
                  @inner ℝ _ _ ρStar ((edgeWinDensity_memLp hε0 hε8 Γ.e3).toLp (edgeWinDensity ε Γ.e3)) +
                  @inner ℝ _ _ ρStar ((edgeWinDensity_memLp hε0 hε8 Γ.e4).toLp (edgeWinDensity ε Γ.e4))) :=
                ENNReal.ofReal_le_ofReal hedge_sum_ge
            _ ≤ ENNReal.ofReal (@inner ℝ _ _ ρStar ((edgeWinDensity_memLp hε0 hε8 Γ.e0).toLp (edgeWinDensity ε Γ.e0))) +
                ENNReal.ofReal (@inner ℝ _ _ ρStar ((edgeWinDensity_memLp hε0 hε8 Γ.e1).toLp (edgeWinDensity ε Γ.e1))) +
                ENNReal.ofReal (@inner ℝ _ _ ρStar ((edgeWinDensity_memLp hε0 hε8 Γ.e2).toLp (edgeWinDensity ε Γ.e2))) +
                ENNReal.ofReal (@inner ℝ _ _ ρStar ((edgeWinDensity_memLp hε0 hε8 Γ.e3).toLp (edgeWinDensity ε Γ.e3))) +
                ENNReal.ofReal (@inner ℝ _ _ ρStar ((edgeWinDensity_memLp hε0 hε8 Γ.e4).toLp (edgeWinDensity ε Γ.e4))) := by
                exact ENNReal.ofReal_add_le.trans (add_le_add_left
                  (ENNReal.ofReal_add_le.trans (add_le_add_left
                    (ENNReal.ofReal_add_le.trans (add_le_add_left
                      ENNReal.ofReal_add_le _)) _)) _)
            _ = ENNReal.ofReal (1 - 2 * ε) * hGraphLength ρ_ε Γ := by
                rw [hpair_edge Γ.e0, hpair_edge Γ.e1, hpair_edge Γ.e2, hpair_edge Γ.e3, hpair_edge Γ.e4]
                unfold hGraphLength; ring
        have hlen_tilde : 1 ≤ hGraphLength ρT_ε Γ := by
          have hcur_scale : ∀ γ : PiecewiseC1 closedUnitDisk,
              curveLength ρT_ε γ = ENNReal.ofReal ((1 - 2 * ε) / (1 - t_ε)) * curveLength ρ_ε γ := fun γ => by
            unfold curveLength ρT_ε
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp_rw [mul_assoc]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          have hgr_scale : hGraphLength ρT_ε Γ =
              ENNReal.ofReal ((1 - 2 * ε) / (1 - t_ε)) * hGraphLength ρ_ε Γ := by
            unfold hGraphLength
            rw [hcur_scale, hcur_scale, hcur_scale, hcur_scale, hcur_scale]; ring
          rw [hgr_scale]
          calc (1 : ENNReal) = ENNReal.ofReal ((1 - t_ε)⁻¹) * ENNReal.ofReal (1 - t_ε) := by
                  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr h1mt_pos.le), inv_mul_cancel₀ h1mt_pos.ne',
                    ENNReal.ofReal_one]
            _ ≤ ENNReal.ofReal ((1 - t_ε)⁻¹) * (ENNReal.ofReal (1 - 2 * ε) * hGraphLength ρ_ε Γ) :=
                mul_le_mul' le_rfl hlen_eps
            _ = ENNReal.ofReal ((1 - 2 * ε) / (1 - t_ε)) * hGraphLength ρ_ε Γ := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr h1mt_pos.le),
                  inv_mul_eq_div]
        have hle_δ : hGraphLength ρT_ε Γ ≤ hGraphLength ρ_δ Γ := by
          have hcur : ∀ γ : PiecewiseC1 closedUnitDisk, curveLength ρT_ε γ ≤ curveLength ρ_δ γ := fun γ =>
            Finset.sum_le_sum fun i _ => lintegral_mono fun t => mul_le_mul' le_self_add le_rfl
          unfold hGraphLength
          exact add_le_add (add_le_add (add_le_add (add_le_add (hcur _) (hcur _)) (hcur _)) (hcur _)) (hcur _)
        exact hlen_tilde.trans hle_δ
    -- Show `0 < metricArea closedUnitDisk ρ_δ` (using `g₀`!)
    have hρ_δ_area_pos : 0 < metricArea closedUnitDisk ρ_δ := by
      by_contra h0
      have hA0 : metricArea closedUnitDisk ρ_δ = 0 := le_antisymm (not_lt.mp h0) bot_le
      have hae0 : ∀ᵐ ζ ∂(volume.restrict closedUnitDisk), ρ_δ ζ = 0 := by
        have hsq0 : (fun ζ => (ρ_δ ζ) ^ 2) =ᵐ[volume.restrict closedUnitDisk] 0 :=
          (lintegral_eq_zero_iff (hρ_δ_meas.pow_const 2)).mp hA0
        filter_upwards [hsq0] with ζ hζ
        have : (ρ_δ ζ) ^ 2 = 0 := hζ
        exact sq_eq_zero_iff.mp this
      have hpair0 : ∫⁻ ζ in closedUnitDisk, ρ_δ ζ * ENNReal.ofReal (g₀ ζ) = 0 := by
        have heq : (fun ζ => ρ_δ ζ * ENNReal.ofReal (g₀ ζ)) =ᵐ[volume.restrict closedUnitDisk]
            fun _ => (0 : ENNReal) := by
          filter_upwards [hae0] with ζ hζ; simp [hζ]
        rw [lintegral_congr_ae heq, lintegral_zero]
      have h1 : (1 : ENNReal) ≤ 0 := (hρ_δ_len.trans (hg₀_mld.2 ρ_δ hρ_δ_meas)).trans_eq hpair0
      exact not_le_of_gt zero_lt_one h1
    have hρ_δ_area_fin : metricArea closedUnitDisk ρ_δ < ⊤ :=
      lt_of_le_of_lt hρ_δ_area_le ENNReal.ofReal_lt_top
    -- Plug `ρ_δ` into `extremalLength`!
    calc ENNReal.ofReal (((‖ρStar‖ + δ) ^ 2)⁻¹)
        = (1 : ENNReal) ^ 2 / ENNReal.ofReal ((‖ρStar‖ + δ) ^ 2) := by
            rw [one_pow, one_div, ENNReal.ofReal_inv_of_pos (sq_pos_of_pos (by linarith))]
      _ ≤ (familyLength closedUnitDisk (boundaryArc θ) ρ_δ) ^ 2 / metricArea closedUnitDisk ρ_δ := by
            gcongr
      _ ≤ extremalLength closedUnitDisk (boundaryArc θ) := by
            unfold extremalLength
            exact le_iSup_of_le ρ_δ (le_iSup_of_le hρ_δ_meas
              (le_iSup_of_le hρ_δ_area_pos (le_iSup_of_le hρ_δ_area_fin le_rfl)))
  -- Take `δ_n = 1 / (n + 1) → 0+`
  have htend_real : Tendsto (fun n : ℕ => ((‖ρStar‖ + 1 / (n + 1 : ℝ)) ^ 2)⁻¹) atTop
      (nhds ((‖ρStar‖ ^ 2)⁻¹)) := by
    have h1 : Tendsto (fun n : ℕ => ‖ρStar‖ + 1 / (n + 1 : ℝ)) atTop (nhds (‖ρStar‖ + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h1
    exact (h1.pow 2).inv₀ (sq_pos_of_pos hnorm_pos).ne'
  have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (((‖ρStar‖ + 1 / (n + 1 : ℝ)) ^ 2)⁻¹)) atTop
      (nhds (ENNReal.ofReal ((‖ρStar‖ ^ 2)⁻¹))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp htend_real
  exact le_of_tendsto' htend fun n => happrox (1 / (n + 1 : ℝ)) (by positivity)

/-! ## Section 6: Final assembly of Part 1 and `OMA.solution` -/

theorem disk_part1 :
    ∀ θ : Fin 4 → ℝ, ValidAngles θ →
      let Ω := closedUnitDisk
      let A := boundaryArc θ
      let K := admissibleL2 Ω A
      ∃! ρStar : Lp ℝ 2 (volume.restrict Ω),
        IsMinNorm K ρStar ∧
        0 < ‖ρStar‖ ^ 2 ∧
        extremalLength Ω A = ENNReal.ofReal ((‖ρStar‖ ^ 2)⁻¹) ∧
        (∀ f ∈ K, ‖ρStar‖ ^ 2 ≤ @inner ℝ _ _ ρStar f) ∧
        (∀ (F : Finset (Lp ℝ 2 (volume.restrict Ω))),
          (∀ g ∈ F, IsMeanLengthDensity Ω A g) →
          ∃! ρF : Lp ℝ 2 (volume.restrict Ω),
            IsMinNorm (finiteConstraint Ω F) ρF ∧
            ‖ρStar - ρF‖ ^ 2 ≤ ‖ρStar‖ ^ 2 - ‖ρF‖ ^ 2) ∧
        (∃ (F : ℕ → Finset (Lp ℝ 2 (volume.restrict Ω)))
           (ρ : ℕ → Lp ℝ 2 (volume.restrict Ω)),
          (∀ n, ∀ g ∈ F n, IsMeanLengthDensity Ω A g) ∧
          (∀ n, IsMinNorm (finiteConstraint Ω (F n)) (ρ n)) ∧
          Filter.Tendsto ρ Filter.atTop (nhds ρStar)) := by
  intro θ hθ
  dsimp only
  have hK_closed : IsClosed (admissibleL2 closedUnitDisk (boundaryArc θ)) :=
    admissibleL2_isClosed closedUnitDisk (boundaryArc θ)
  have hK_convex : Convex ℝ (admissibleL2 closedUnitDisk (boundaryArc θ)) :=
    admissibleL2_convex closedUnitDisk (boundaryArc θ)
  have hK_ne : (admissibleL2 closedUnitDisk (boundaryArc θ)).Nonempty :=
    admissibleL2_nonempty hθ
  rcases existsUnique_isMinNorm hK_ne hK_closed hK_convex with ⟨ρStar, hmin, huniq⟩
  refine ⟨ρStar, ⟨hmin, norm_sq_pos_of_mem_admissibleL2 hθ hmin.1,
    le_antisymm (extremalLength_le_inv_norm_sq hθ hmin) (inv_norm_sq_le_extremalLength hθ hmin),
    fun f hf => isMinNorm_inner_ge hK_convex hmin f hf,
    fun F hF => ?_,
    exists_seq_proj_tendsto θ hmin⟩,
    fun f hf => huniq f hf.1⟩
  have hF_closed : IsClosed (finiteConstraint closedUnitDisk F) :=
    finiteConstraint_isClosed closedUnitDisk F
  have hF_convex : Convex ℝ (finiteConstraint closedUnitDisk F) :=
    finiteConstraint_convex closedUnitDisk F
  have hsubF : admissibleL2 closedUnitDisk (boundaryArc θ) ⊆ finiteConstraint closedUnitDisk F :=
    fun f hf => ⟨hf.1, fun g hg => hf.2 g (hF g hg)⟩
  have hρStar_in_F : ρStar ∈ finiteConstraint closedUnitDisk F := hsubF hmin.1
  rcases existsUnique_isMinNorm ⟨ρStar, hρStar_in_F⟩ hF_closed hF_convex with ⟨ρF, hminF, huniqF⟩
  exact ⟨ρF, ⟨hminF, isMinNorm_approx_bound hsubF hF_convex hmin hminF⟩, fun f hf => huniqF f hf.1⟩

end OMA.P_mo_206298

theorem OMA.solution : type_of% @OMA.S_mo_206298.main :=
  ⟨OMA.P_mo_206298.disk_part1, OMA.P_mo_206298.rhombus_part2⟩

