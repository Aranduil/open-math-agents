import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1_H2_R1_H2_R1
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-
# Unconditional Galilean Constant-Data Closure, Pressure Origin Pinning, and `D₄ × C₂` Axis-Preserving Reduction for `NavierStokes.navier_stokes_existence_and_smoothness_periodic.R1.H2.R1.H2.R1.H2.R1.H1`

Reduces `OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1_H2_R1_H2_R1.H1`
(periodic 3D Navier-Stokes sup-norm regularity for `‖u₀ 0‖ ≤ 1` with non-degeneracy hypotheses) via:
1. **Unconditional Spatially-Constant Initial Data Closure (`∀ x, u₀ x = c`):** applies an exact
   Galilean boost `w(x, t) = v(x + t • c, t) - c`, `q(x, t) = p(x + t • c, t)` to obtain a
   zero-initial-data periodic smooth solution, then proves `E'(t) ≤ 0 ⇒ E(t) = 0 ⇒ w ≡ 0 ⇒ v ≡ c`
   via the periodic kinetic energy divergence identity on `[0, 1]³`, discharging spatially constant
   data unconditionally with `M = ‖c‖` (so all remaining cases satisfy `∃ x : ℝ³, u₀ x ≠ u₀ 0`).
2. **Exact Pressure Origin Normalization (`∀ t ∈ Ico 0 T, p 0 t = 0`):** subtracts `p 0 t`,
   preserving periodicity, smoothness, `gradient (p · t)`, and every non-degeneracy hypothesis.
3. **Exact `D₄ × C₂` Axis-Preserving Signed-Permutation Symmetry:** applies an explicit lattice
   isometry `L ∈ B₃` fixing the `x₂`-axis setwise (`σ ∈ {id, swap 0 1}`, `ε : Fin 3 → {±1}`),
   preserving `‖u₀ 0‖ ≤ 1`, periodicity, the PDE, and all four non-degeneracy hypotheses while
   normalizing `0 ≤ u₀ 0 2 ∧ 0 ≤ u₀ 0 1 ∧ u₀ 0 1 ≤ u₀ 0 0`.

Splits the normalized non-constant problem into `H1` (short horizon `0 < T ∧ T ≤ 1`) and `H2`
(long horizon `1 < T`).

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1_H2_R1_H2_R1_H1_R1

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry Filter Topology
open scoped Laplacian RealInnerProductSpace

/- #### Part 1: Unit-Cube Parametrization and 1D `intervalIntegral` Helpers -/

private noncomputable abbrev eVec (i : Fin 3) : ℝ³ := EuclideanSpace.single i (1 : ℝ)

private noncomputable def pt (a b c : ℝ) : ℝ³ :=
  a • eVec 0 + b • eVec 1 + c • eVec 2

private lemma pt_continuous : Continuous (fun q : ℝ × ℝ × ℝ => pt q.1 q.2.1 q.2.2) := by
  unfold pt
  exact (((continuous_fst.smul continuous_const).add
    ((continuous_fst.comp continuous_snd).smul continuous_const)).add
    ((continuous_snd.comp continuous_snd).smul continuous_const))

private lemma ray_deriv (x e : ℝ³) (r : ℝ) : HasDerivAt (fun s : ℝ => x + s • e) e r := by
  simpa only [one_smul, zero_add, Pi.add_def] using
    (hasDerivAt_const r x).add ((hasDerivAt_id' r).smul_const e)

private lemma pt_add_e0 (a b c : ℝ) : pt (a + 1) b c = pt a b c + eVec 0 := by
  unfold pt; rw [add_smul, one_smul]; abel

private lemma pt_add_e1 (a b c : ℝ) : pt a (b + 1) c = pt a b c + eVec 1 := by
  unfold pt; rw [add_smul, one_smul]; abel

private lemma pt_add_e2 (a b c : ℝ) : pt a b (c + 1) = pt a b c + eVec 2 := by
  unfold pt; rw [add_smul, one_smul]; abel

private lemma hasDerivAt_pt_0 (a b c : ℝ) : HasDerivAt (fun s : ℝ => pt s b c) (eVec 0) a := by
  have heq : (fun s : ℝ => pt s b c) = fun s : ℝ => pt 0 b c + s • eVec 0 := by
    funext s; unfold pt; rw [zero_smul, zero_add]; abel
  rw [heq]; exact ray_deriv (pt 0 b c) (eVec 0) a

private lemma hasDerivAt_pt_1 (a b c : ℝ) : HasDerivAt (fun s : ℝ => pt a s c) (eVec 1) b := by
  have heq : (fun s : ℝ => pt a s c) = fun s : ℝ => pt a 0 c + s • eVec 1 := by
    funext s; unfold pt; rw [zero_smul, add_zero]; abel
  rw [heq]; exact ray_deriv (pt a 0 c) (eVec 1) b

private lemma hasDerivAt_pt_2 (a b c : ℝ) : HasDerivAt (fun s : ℝ => pt a b s) (eVec 2) c := by
  have heq : (fun s : ℝ => pt a b s) = fun s : ℝ => pt a b 0 + s • eVec 2 := by
    funext s; unfold pt; rw [zero_smul, add_zero]
  rw [heq]; exact ray_deriv (pt a b 0) (eVec 2) c

private lemma slice_x {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t : ℝ} {v : ℝ³ → ℝ → E} (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (ht : t ∈ Ico 0 T) : ContDiff ℝ ∞ (v · t) :=
  contDiffOn_univ.mp (hv.comp ((contDiff_id.prodMk contDiff_const).contDiffOn (s := univ))
    fun _ _ => ⟨mem_univ _, ht⟩)

private lemma time_deriv_at {T t : ℝ} {v : ℝ³ → ℝ → ℝ³}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T)) (ht : t ∈ Ioo 0 T) (x : ℝ³) :
    HasDerivAt (v x) (derivWithin (v x) (Ici 0) t) t := by
  have hh : ContDiffOn ℝ ∞ (v x) (Ico 0 T) :=
    hv.comp ((contDiff_const.prodMk contDiff_id).contDiffOn (s := Ico 0 T))
      fun _ h => ⟨mem_univ _, h⟩
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht.1)]
  exact ((hh.contDiffAt (Ico_mem_nhds ht.1 ht.2)).differentiableAt (by simp)).hasDerivAt

private lemma isOnePeriodic_int_shift {α : Type*} {w : ℝ³ → α} (hw : IsOnePeriodic w)
    (y : ℝ³) (i : Fin 3) (k : ℤ) :
    w (y + (k : ℝ) • eVec i) = w y := by
  have hnat : ∀ (m : ℕ) (z : ℝ³), w (z + (m : ℝ) • eVec i) = w z := by
    intro m
    induction m with
    | zero => intro z; simp
    | succ m ih =>
      intro z
      have hstep : z + ((m + 1 : ℕ) : ℝ) • eVec i = (z + (m : ℝ) • eVec i) + eVec i := by
        push_cast; rw [add_smul, one_smul, add_assoc]
      rw [hstep, hw (z + (m : ℝ) • eVec i) i, ih z]
  rcases k with m | m
  · simpa using hnat m y
  · have hcancel : (y + (Int.negSucc m : ℝ) • eVec i) + ((m + 1 : ℕ) : ℝ) • eVec i = y := by
      rw [add_assoc, ← add_smul]; simp
    calc w (y + (Int.negSucc m : ℝ) • eVec i)
        = w ((y + (Int.negSucc m : ℝ) • eVec i) + ((m + 1 : ℕ) : ℝ) • eVec i) :=
          (hnat (m + 1) _).symm
      _ = w y := by rw [hcancel]

private lemma isOnePeriodic_eq_pt {α : Type*} {w : ℝ³ → α} (hw : IsOnePeriodic w) (x : ℝ³) :
    ∃ a b c : ℝ, a ∈ Icc (0 : ℝ) 1 ∧ b ∈ Icc (0 : ℝ) 1 ∧ c ∈ Icc (0 : ℝ) 1 ∧
      w x = w (pt a b c) := by
  refine ⟨Int.fract (x 0), Int.fract (x 1), Int.fract (x 2),
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  have hev : ∀ i j : Fin 3, (eVec i) j = if j = i then 1 else 0 := fun i j => by
    change (EuclideanSpace.single i (1 : ℝ)).ofLp j = _
    rw [EuclideanSpace.single, PiLp.single_apply]
  have hx_eq : x = ((pt (Int.fract (x 0)) (Int.fract (x 1)) (Int.fract (x 2)) +
      (⌊x 0⌋ : ℝ) • eVec 0) + (⌊x 1⌋ : ℝ) • eVec 1) + (⌊x 2⌋ : ℝ) • eVec 2 := by
    ext j
    unfold pt
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hev]
    fin_cases j <;> simp [Int.fract_add_floor]
  conv_lhs => rw [hx_eq]
  rw [isOnePeriodic_int_shift hw _ 2 ⌊x 2⌋,
    isOnePeriodic_int_shift hw _ 1 ⌊x 1⌋, isOnePeriodic_int_shift hw _ 0 ⌊x 0⌋]

private lemma integral_01_swap {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f x y) =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, f x y := by
  simp_rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    exact (hf.continuousOn.integrableOn_compact hcomp).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

private lemma integral_01_eq_zero_imp {g : ℝ → ℝ} (hg : Continuous g) (hnn : ∀ x, 0 ≤ g x)
    (h0 : ∫ x in (0 : ℝ)..1, g x = 0) : ∀ x ∈ Icc (0 : ℝ) 1, g x = 0 := by
  intro x hx
  by_contra hne
  have hpos : 0 < g x := lt_of_le_of_ne (hnn x) (Ne.symm hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hg.continuousAt (g x / 2) (half_pos hpos)
  let a : ℝ := max 0 (x - δ / 2)
  let b : ℝ := min 1 (x + δ / 2)
  have ha0 : 0 ≤ a := le_max_left _ _
  have hb1 : b ≤ 1 := min_le_left _ _
  have hab : a < b := by
    dsimp only [a, b]
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    refine ⟨⟨zero_lt_one, by linarith [hx.1]⟩, ⟨by linarith [hx.2], by linarith⟩⟩
  have hsplit1 : (∫ s in (0 : ℝ)..a, g s) + (∫ s in a..b, g s) = ∫ s in (0 : ℝ)..b, g s :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable 0 a) (hg.intervalIntegrable a b)
  have hsplit2 : (∫ s in (0 : ℝ)..b, g s) + (∫ s in b..1, g s) = ∫ s in (0 : ℝ)..1, g s :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable 0 b) (hg.intervalIntegrable b 1)
  have hI1 : 0 ≤ ∫ s in (0 : ℝ)..a, g s :=
    intervalIntegral.integral_nonneg ha0 fun s _ => hnn s
  have hI3 : 0 ≤ ∫ s in b..1, g s :=
    intervalIntegral.integral_nonneg hb1 fun s _ => hnn s
  have hI2 : (b - a) * (g x / 2) ≤ ∫ s in a..b, g s := by
    have hlow : ∀ s ∈ Icc a b, g x / 2 ≤ g s := fun s hs => by
      have hdist : dist s x < δ := by
        rw [Real.dist_eq, abs_lt]
        have h1 : x - δ / 2 ≤ s := le_trans (le_max_right 0 (x - δ / 2)) hs.1
        have h2 : s ≤ x + δ / 2 := le_trans hs.2 (min_le_right 1 (x + δ / 2))
        constructor <;> linarith
      have hgx := hball hdist
      rw [Real.dist_eq, abs_lt] at hgx
      linarith
    have hmono := intervalIntegral.integral_mono_on hab.le
      (intervalIntegrable_const (μ := volume) (c := g x / 2)) (hg.intervalIntegrable a b) hlow
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono
  have hpos_int : 0 < (b - a) * (g x / 2) := mul_pos (sub_pos.mpr hab) (half_pos hpos)
  linarith

private lemma hasDerivAt_intervalIntegral_01 {F F' : ℝ → ℝ → ℝ} {t₀ δ : ℝ} (hδ : 0 < δ)
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc 0 1 ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) (Icc 0 1 ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Metric.ball t₀ δ, HasDerivAt (F x) (F' x t) t) :
    HasDerivAt (fun t => ∫ x in (0 : ℝ)..1, F x t) (∫ x in (0 : ℝ)..1, F' x t₀) t₀ := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (t₀ - δ) (t₀ + δ)) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF'_cont
  have hball_sub : Metric.ball t₀ δ ⊆ Icc (t₀ - δ) (t₀ + δ) := fun t ht => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    exact ⟨by linarith, by linarith⟩
  have ht0_mem : t₀ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 1) (x₀ := t₀) (s := Metric.ball t₀ δ)
    (F := fun t x => F x t) (F' := fun t x => F' x t) (bound := fun _ => M)
    (Metric.ball_mem_nhds t₀ hδ)
    (by
      filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
      have hc : ContinuousOn (fun x => F x t) (Icc 0 1) :=
        hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun x hx => ⟨hx, hball_sub ht⟩
      exact (hc.mono (by rw [Set.uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc)
    (by
      have hc : ContinuousOn (fun x => F x t₀) (Icc 0 1) :=
        hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun x hx => ⟨hx, ht0_mem⟩
      exact hc.intervalIntegrable_of_Icc zero_le_one)
    (by
      have hc : ContinuousOn (fun x => F' x t₀) (Icc 0 1) :=
        hF'_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun x hx => ⟨hx, ht0_mem⟩
      exact (hc.mono (by rw [Set.uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc)
    (Filter.Eventually.of_forall fun x hx t ht => by
      rw [Set.uIoc_of_le zero_le_one] at hx
      exact hM (x, t) ⟨Ioc_subset_Icc_self hx, hball_sub ht⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun x hx t ht => by
      rw [Set.uIoc_of_le zero_le_one] at hx
      exact hderiv x (Ioc_subset_Icc_self hx) t ht)
  exact hres.2

private lemma continuous_int3_c {f : ℝ → ℝ → ℝ → ℝ}
    (hf : Continuous (fun q : ℝ × ℝ × ℝ => f q.1 q.2.1 q.2.2)) :
    Continuous (fun p : ℝ × ℝ => ∫ c in (0 : ℝ)..1, f p.1 p.2 c) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : ℝ × ℝ) (c : ℝ) => f p.1 p.2 c)
    (hf.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))) 0 1

private lemma continuous_int3_bc {f : ℝ → ℝ → ℝ → ℝ}
    (hf : Continuous (fun q : ℝ × ℝ × ℝ => f q.1 q.2.1 q.2.2)) :
    Continuous (fun a : ℝ => ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1, f a b c) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun a b => ∫ c in (0 : ℝ)..1, f a b c) (continuous_int3_c hf) 0 1

/- #### Part 2: Unconditional Zero-Data Energy Closure on `𝕋³` -/

private lemma divergence_eq_sum_coords (u : ℝ³ → ℝ³) (x : ℝ³) :
    ∇⬝ u x = ∑ i : Fin 3, (fderiv ℝ u x (eVec i)) i := by
  unfold divergence
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis (fderiv ℝ u x : ℝ³ →ₗ[ℝ] ℝ³), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ u x : ℝ³ →ₗ[ℝ] ℝ³)) i i = _
  rw [LinearMap.toMatrix_apply]
  have hbi : b.toBasis i = eVec i := by
    ext j; simp [b, eVec, EuclideanSpace.basisFun_apply]
  rw [hbi]
  change (b.repr (fderiv ℝ u x (eVec i))) i = _
  rfl

private lemma isOnePeriodic_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ³ → E} (hf : IsOnePeriodic f) : IsOnePeriodic (fderiv ℝ f) := by
  intro x i
  have hshift : (fun y : ℝ³ => f (y + EuclideanSpace.single i (1 : ℝ))) = f := by
    funext y; exact hf y i
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (EuclideanSpace.single i (1 : ℝ)) (x := x)
  rw [hshift] at h
  exact h.symm

private lemma integral_partial_0 {F : ℝ³ → ℝ} (hF : ContDiff ℝ ∞ F) (hper : IsOnePeriodic F) :
    (∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1,
      fderiv ℝ F (pt a b c) (eVec 0)) = 0 := by
  have hFdiff : Differentiable ℝ F := hF.differentiable (by simp)
  have hcont : Continuous (fun q : ℝ × ℝ × ℝ => fderiv ℝ F (pt q.1 q.2.1 q.2.2) (eVec 0)) :=
    ((hF.continuous_fderiv (by simp)).comp pt_continuous).clm_apply continuous_const
  rw [integral_01_swap (f := fun a b => ∫ c in (0 : ℝ)..1, fderiv ℝ F (pt a b c) (eVec 0))
    (continuous_int3_c (f := fun a b c => fderiv ℝ F (pt a b c) (eVec 0)) hcont)]
  have hinner : ∀ b : ℝ,
      (∫ a in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1, fderiv ℝ F (pt a b c) (eVec 0)) = 0 := by
    intro b
    have hcont_ac : Continuous (fun p : ℝ × ℝ => fderiv ℝ F (pt p.1 b p.2) (eVec 0)) :=
      hcont.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    rw [integral_01_swap (f := fun a c => fderiv ℝ F (pt a b c) (eVec 0)) hcont_ac]
    have h0 : ∀ c : ℝ, (∫ a in (0 : ℝ)..1, fderiv ℝ F (pt a b c) (eVec 0)) = 0 := fun c => by
      have hderiv : ∀ a ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => F (pt s b c)) (fderiv ℝ F (pt a b c) (eVec 0)) a := fun a _ =>
        (hFdiff (pt a b c)).hasFDerivAt.comp_hasDerivAt a (hasDerivAt_pt_0 a b c)
      have hint : IntervalIntegrable (fun a : ℝ => fderiv ℝ F (pt a b c) (eVec 0)) volume 0 1 :=
        (hcont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
        show (1 : ℝ) = 0 + 1 by norm_num, pt_add_e0, hper (pt 0 b c) 0, sub_self]
    simp_rw [h0, intervalIntegral.integral_zero]
  simp_rw [hinner, intervalIntegral.integral_zero]

private lemma integral_partial_1 {F : ℝ³ → ℝ} (hF : ContDiff ℝ ∞ F) (hper : IsOnePeriodic F) :
    (∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1,
      fderiv ℝ F (pt a b c) (eVec 1)) = 0 := by
  have hFdiff : Differentiable ℝ F := hF.differentiable (by simp)
  have hcont : Continuous (fun q : ℝ × ℝ × ℝ => fderiv ℝ F (pt q.1 q.2.1 q.2.2) (eVec 1)) :=
    ((hF.continuous_fderiv (by simp)).comp pt_continuous).clm_apply continuous_const
  have hinner : ∀ a : ℝ,
      (∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1, fderiv ℝ F (pt a b c) (eVec 1)) = 0 := by
    intro a
    have hcont_bc : Continuous (fun p : ℝ × ℝ => fderiv ℝ F (pt a p.1 p.2) (eVec 1)) :=
      hcont.comp (continuous_const.prodMk continuous_id)
    rw [integral_01_swap (f := fun b c => fderiv ℝ F (pt a b c) (eVec 1)) hcont_bc]
    have h0 : ∀ c : ℝ, (∫ b in (0 : ℝ)..1, fderiv ℝ F (pt a b c) (eVec 1)) = 0 := fun c => by
      have hderiv : ∀ b ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => F (pt a s c)) (fderiv ℝ F (pt a b c) (eVec 1)) b := fun b _ =>
        (hFdiff (pt a b c)).hasFDerivAt.comp_hasDerivAt b (hasDerivAt_pt_1 a b c)
      have hint : IntervalIntegrable (fun b : ℝ => fderiv ℝ F (pt a b c) (eVec 1)) volume 0 1 :=
        (hcont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
        show (1 : ℝ) = 0 + 1 by norm_num, pt_add_e1, hper (pt a 0 c) 1, sub_self]
    simp_rw [h0, intervalIntegral.integral_zero]
  simp_rw [hinner, intervalIntegral.integral_zero]

private lemma integral_partial_2 {F : ℝ³ → ℝ} (hF : ContDiff ℝ ∞ F) (hper : IsOnePeriodic F) :
    (∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1,
      fderiv ℝ F (pt a b c) (eVec 2)) = 0 := by
  have hFdiff : Differentiable ℝ F := hF.differentiable (by simp)
  have hcont : Continuous (fun q : ℝ × ℝ × ℝ => fderiv ℝ F (pt q.1 q.2.1 q.2.2) (eVec 2)) :=
    ((hF.continuous_fderiv (by simp)).comp pt_continuous).clm_apply continuous_const
  have hinner : ∀ a b : ℝ,
      (∫ c in (0 : ℝ)..1, fderiv ℝ F (pt a b c) (eVec 2)) = 0 := by
    intro a b
    have hderiv : ∀ c ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => F (pt a b s)) (fderiv ℝ F (pt a b c) (eVec 2)) c := fun c _ =>
      (hFdiff (pt a b c)).hasFDerivAt.comp_hasDerivAt c (hasDerivAt_pt_2 a b c)
    have hint : IntervalIntegrable (fun c : ℝ => fderiv ℝ F (pt a b c) (eVec 2)) volume 0 1 :=
      (hcont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      show (1 : ℝ) = 0 + 1 by norm_num, pt_add_e2, hper (pt a b 0) 2, sub_self]
  simp_rw [hinner, intervalIntegral.integral_zero]

private lemma integral_partial_periodic_zero {F : ℝ³ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hper : IsOnePeriodic F) (i : Fin 3) :
    (∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1,
      fderiv ℝ F (pt a b c) (eVec i)) = 0 := by
  fin_cases i
  · exact integral_partial_0 hF hper
  · exact integral_partial_1 hF hper
  · exact integral_partial_2 hF hper

private noncomputable def energyFlux (u : ℝ³ → ℝ³) (q : ℝ³ → ℝ) (i : Fin 3) (y : ℝ³) : ℝ :=
  2 * ⟪u y, fderiv ℝ u y (eVec i)⟫ - 2 * (u y i) * q y - (u y i) * ‖u y‖ ^ 2

private lemma energyFlux_deriv {u : ℝ³ → ℝ³} {q : ℝ³ → ℝ}
    (hu : ContDiff ℝ ∞ u) (hq : ContDiff ℝ ∞ q) (i : Fin 3) (x : ℝ³) :
    fderiv ℝ (energyFlux u q i) x (eVec i) =
      2 * ‖fderiv ℝ u x (eVec i)‖ ^ 2 + 2 * ⟪u x, fderiv ℝ (fderiv ℝ u) x (eVec i) (eVec i)⟫ -
        2 * ((fderiv ℝ u x (eVec i)) i * q x + (u x i) * fderiv ℝ q x (eVec i)) -
        ((fderiv ℝ u x (eVec i)) i * ‖u x‖ ^ 2 + (u x i) * (2 * ⟪u x, fderiv ℝ u x (eVec i)⟫)) := by
  have hudiff : Differentiable ℝ u := hu.differentiable (by simp)
  have hqdiff : Differentiable ℝ q := hq.differentiable (by simp)
  have hfdiff : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).differentiable (by norm_num)
  let γ : ℝ → ℝ³ := fun s => x + s • eVec i
  have hγ : HasDerivAt γ (eVec i) 0 := ray_deriv x (eVec i) 0
  have hγ0 : γ 0 = x := by simp [γ]
  have huγ : HasDerivAt (fun s => u (γ s)) (fderiv ℝ u x (eVec i)) 0 := by
    have := (hudiff (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγ
    rwa [hγ0] at this
  have hqγ : HasDerivAt (fun s => q (γ s)) (fderiv ℝ q x (eVec i)) 0 := by
    have := (hqdiff (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγ
    rwa [hγ0] at this
  have hduγ : HasDerivAt (fun s => fderiv ℝ u (γ s) (eVec i))
      (fderiv ℝ (fderiv ℝ u) x (eVec i) (eVec i)) 0 := by
    have h1 := ((hfdiff (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγ).clm_apply (hasDerivAt_const 0 (eVec i))
    simpa [hγ0] using h1
  let coordCLM : ℝ³ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
      (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap
  have huiγ : HasDerivAt (fun s => u (γ s) i) ((fderiv ℝ u x (eVec i)) i) 0 :=
    coordCLM.hasFDerivAt.comp_hasDerivAt 0 huγ
  have hterm1 : HasDerivAt (fun s => 2 * ⟪u (γ s), fderiv ℝ u (γ s) (eVec i)⟫)
      (2 * (⟪u x, fderiv ℝ (fderiv ℝ u) x (eVec i) (eVec i)⟫ + ⟪fderiv ℝ u x (eVec i), fderiv ℝ u x (eVec i)⟫)) 0 := by
    have h := (huγ.inner ℝ hduγ).const_mul 2
    simpa [hγ0] using h
  have hterm2 : HasDerivAt (fun s => 2 * (u (γ s) i) * q (γ s))
      (2 * ((fderiv ℝ u x (eVec i)) i * q x + (u x i) * fderiv ℝ q x (eVec i))) 0 := by
    have h := (huiγ.const_mul 2).fun_mul hqγ
    have heq : 2 * ((fderiv ℝ u x (eVec i)) i) * q (γ 0) + (2 * (u (γ 0) i)) * fderiv ℝ q x (eVec i) =
        2 * ((fderiv ℝ u x (eVec i)) i * q x + (u x i) * fderiv ℝ q x (eVec i)) := by
      rw [hγ0]; ring
    rwa [heq] at h
  have hterm3 : HasDerivAt (fun s => (u (γ s) i) * ‖u (γ s)‖ ^ 2)
      ((fderiv ℝ u x (eVec i)) i * ‖u x‖ ^ 2 + (u x i) * (2 * ⟪u x, fderiv ℝ u x (eVec i)⟫)) 0 := by
    have h := huiγ.fun_mul huγ.norm_sq
    simpa [hγ0] using h
  have hcomb : HasDerivAt (fun s => energyFlux u q i (γ s)) _ 0 := (hterm1.sub hterm2).sub hterm3
  have hflux_diff : DifferentiableAt ℝ (energyFlux u q i) x := by
    have h1 : DifferentiableAt ℝ (fun y => 2 * ⟪u y, fderiv ℝ u y (eVec i)⟫) x :=
      ((hudiff x).inner ℝ ((hfdiff x).clm_apply (differentiableAt_const (eVec i)))).const_mul 2
    have hproj : DifferentiableAt ℝ (fun y : ℝ³ => u y i) x :=
      coordCLM.differentiableAt.comp x (hudiff x)
    have h2 : DifferentiableAt ℝ (fun y => 2 * (u y i) * q y) x :=
      (hproj.const_mul 2).mul (hqdiff x)
    have h3 : DifferentiableAt ℝ (fun y => (u y i) * ‖u y‖ ^ 2) x :=
      hproj.mul ((hudiff x).norm_sq ℝ)
    exact (h1.sub h2).sub h3
  have hfd_eq : HasDerivAt (fun s => energyFlux u q i (γ s)) (fderiv ℝ (energyFlux u q i) x (eVec i)) 0 := by
    have h0 : HasFDerivAt (energyFlux u q i) (fderiv ℝ (energyFlux u q i) x) (γ 0) := by
      rw [hγ0]; exact hflux_diff.hasFDerivAt
    exact h0.comp_hasDerivAt 0 hγ
  rw [hfd_eq.unique hcomb, real_inner_self_eq_norm_sq]
  ring

private lemma energy_flux_pointwise {u : ℝ³ → ℝ³} {q : ℝ³ → ℝ}
    (hu : ContDiff ℝ ∞ u) (hq : ContDiff ℝ ∞ q) (hdiv : ∀ x, ∇⬝ u x = 0) (x : ℝ³) :
    2 * ⟪u x, Δ u x - gradient q x - fderiv ℝ u x (u x)⟫ ≤
      ∑ i : Fin 3, fderiv ℝ (energyFlux u q i) x (eVec i) := by
  have hsum_flux : ∑ i : Fin 3, fderiv ℝ (energyFlux u q i) x (eVec i) =
      2 * (∑ i : Fin 3, ‖fderiv ℝ u x (eVec i)‖ ^ 2) +
      2 * (∑ i : Fin 3, ⟪u x, fderiv ℝ (fderiv ℝ u) x (eVec i) (eVec i)⟫) -
      2 * ((∑ i : Fin 3, (fderiv ℝ u x (eVec i)) i) * q x + ∑ i : Fin 3, (u x i) * fderiv ℝ q x (eVec i)) -
      ((∑ i : Fin 3, (fderiv ℝ u x (eVec i)) i) * ‖u x‖ ^ 2 +
        2 * ∑ i : Fin 3, (u x i) * ⟪u x, fderiv ℝ u x (eVec i)⟫) := by
    simp only [Fin.sum_univ_three, energyFlux_deriv hu hq]
    ring
  have hdiv0 : ∑ i : Fin 3, (fderiv ℝ u x (eVec i)) i = 0 := by
    rw [← divergence_eq_sum_coords u x]; exact hdiv x
  have hlap : ∑ i : Fin 3, ⟪u x, fderiv ℝ (fderiv ℝ u) x (eVec i) (eVec i)⟫ = ⟪u x, Δ u x⟫ := by
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u b) x, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hbi : b i = eVec i := by ext j; simp [b, eVec, EuclideanSpace.basisFun_apply]
    rw [iteratedFDeriv_two_apply, hbi]; rfl
  have hev : ∀ i j : Fin 3, (eVec i) j = if j = i then 1 else 0 := fun i j => by
    change (EuclideanSpace.single i (1 : ℝ)).ofLp j = _
    rw [EuclideanSpace.single, PiLp.single_apply]
  have hux_decomp : u x = ∑ i : Fin 3, (u x i) • eVec i := by
    ext j
    rw [Fin.sum_univ_three]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hev]
    fin_cases j <;> simp
  have hgrad : ∑ i : Fin 3, (u x i) * fderiv ℝ q x (eVec i) = ⟪u x, gradient q x⟫ := by
    rw [inner_gradient_right, conj_trivial]
    conv_rhs => rw [hux_decomp]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hadv : ∑ i : Fin 3, (u x i) * ⟪u x, fderiv ℝ u x (eVec i)⟫ = ⟪u x, fderiv ℝ u x (u x)⟫ := by
    have hfd : fderiv ℝ u x (u x) = ∑ i : Fin 3, (u x i) • fderiv ℝ u x (eVec i) := by
      conv_lhs => rw [hux_decomp]
      simp only [map_sum, map_smul]
    rw [hfd, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right]
  have hnn : 0 ≤ ∑ i : Fin 3, ‖fderiv ℝ u x (eVec i)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hsum_flux, hdiv0, hlap, hgrad, hadv, inner_sub_right, inner_sub_right]
  linarith

private noncomputable def energy3 (v : ℝ³ → ℝ → ℝ³) (t : ℝ) : ℝ :=
  ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1, ‖v (pt a b c) t‖ ^ 2

private lemma continuous_int3_param {X : Type*} [TopologicalSpace X] {f : X → ℝ → ℝ → ℝ → ℝ}
    (hf : Continuous (fun q : ((X × ℝ) × ℝ) × ℝ => f q.1.1.1 q.1.1.2 q.1.2 q.2)) :
    Continuous (fun x : X => ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1, f x a b c) := by
  have hc1 : Continuous (fun q : (X × ℝ) × ℝ => ∫ c in (0 : ℝ)..1, f q.1.1 q.1.2 q.2 c) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : (X × ℝ) × ℝ) (c : ℝ) => f q.1.1 q.1.2 q.2 c) hf 0 1
  have hc2 : Continuous (fun q : X × ℝ => ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1, f q.1 q.2 b c) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : X × ℝ) (b : ℝ) => ∫ c in (0 : ℝ)..1, f q.1 q.2 b c) hc1 0 1
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (x : X) (a : ℝ) => ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1, f x a b c) hc2 0 1

private lemma energy3_continuousOn {T t₀ : ℝ} {v : ℝ³ → ℝ → ℝ³} (ht₀ : t₀ ∈ Ioo 0 T)
    (hv_smooth : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T)) :
    ContinuousOn (energy3 v) (Icc 0 t₀) := by
  let clamp : ℝ → ℝ := fun t => max 0 (min t t₀)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  have hclamp_mem : ∀ t, clamp t ∈ Ico 0 T := fun t =>
    ⟨le_max_left 0 _, lt_of_le_of_lt (max_le ht₀.1.le (min_le_right _ _)) ht₀.2⟩
  let f : ℝ → ℝ → ℝ → ℝ → ℝ := fun t a b c => ‖v (pt a b c) (clamp t)‖ ^ 2
  have hf_cont : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => f q.1.1.1 q.1.1.2 q.1.2 q.2) := by
    have hpt : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => pt q.1.1.2 q.1.2 q.2) :=
      pt_continuous.comp ((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    have ht_c : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => clamp q.1.1.1) :=
      hclamp_cont.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))
    have hv_c : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => v (pt q.1.1.2 q.1.2 q.2) (clamp q.1.1.1)) :=
      hv_smooth.continuousOn.comp_continuous (hpt.prodMk ht_c) fun q => ⟨mem_univ _, hclamp_mem _⟩
    exact (hv_c.norm).pow 2
  refine (continuous_int3_param hf_cont).continuousOn.congr fun t ht => ?_
  have hct : clamp t = t := by dsimp only [clamp]; rw [min_eq_left ht.2, max_eq_right ht.1]
  simp only [energy3, f, hct]

private lemma hasDerivAt_int3_01 {g g' : ℝ → ℝ → ℝ → ℝ → ℝ} {t δ : ℝ} (hδ : 0 < δ)
    (hg_cont : ContinuousOn (fun q : (ℝ × ℝ × ℝ) × ℝ => g q.1.1 q.1.2.1 q.1.2.2 q.2)
      ((Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (t - δ) (t + δ)))
    (hg'_cont : ContinuousOn (fun q : (ℝ × ℝ × ℝ) × ℝ => g' q.1.1 q.1.2.1 q.1.2.2 q.2)
      ((Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (t - δ) (t + δ)))
    (hderiv : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1,
      ∀ s ∈ Metric.ball t δ, HasDerivAt (g a b c) (g' a b c s) s) :
    HasDerivAt (fun s => ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1, g a b c s)
      (∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1, g' a b c t) t := by
  let c01 : ℝ → ℝ := fun s => max 0 (min s 1)
  let cT : ℝ → ℝ := fun s => max (t - δ) (min s (t + δ))
  have hc01 : Continuous c01 := continuous_const.max (continuous_id.min continuous_const)
  have hcT : Continuous cT := continuous_const.max (continuous_id.min continuous_const)
  have hc01_mem : ∀ s, c01 s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hcT_mem : ∀ s, cT s ∈ Icc (t - δ) (t + δ) := fun s =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hc01_id : ∀ s ∈ Icc (0 : ℝ) 1, c01 s = s := fun s hs => by
    dsimp only [c01]; rw [min_eq_left hs.2, max_eq_right hs.1]
  have hcT_id : ∀ s ∈ Icc (t - δ) (t + δ), cT s = s := fun s hs => by
    dsimp only [cT]; rw [min_eq_left hs.2, max_eq_right hs.1]
  let gc : ((ℝ × ℝ) × ℝ) → ℝ → ℝ := fun p c => g (c01 p.1.1) (c01 p.1.2) (c01 c) (cT p.2)
  let gc' : ((ℝ × ℝ) × ℝ) → ℝ → ℝ := fun p c => g' (c01 p.1.1) (c01 p.1.2) (c01 c) (cT p.2)
  have hgc_cont : Continuous (Function.uncurry gc) :=
    hg_cont.comp_continuous
      ((((hc01.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))).prodMk
        ((hc01.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))).prodMk
          (hc01.comp continuous_snd))).prodMk
        (hcT.comp (continuous_snd.comp continuous_fst))))
      fun q => ⟨⟨hc01_mem _, hc01_mem _, hc01_mem _⟩, hcT_mem _⟩
  have hgc'_cont : Continuous (Function.uncurry gc') :=
    hg'_cont.comp_continuous
      ((((hc01.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))).prodMk
        ((hc01.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))).prodMk
          (hc01.comp continuous_snd))).prodMk
        (hcT.comp (continuous_snd.comp continuous_fst))))
      fun q => ⟨⟨hc01_mem _, hc01_mem _, hc01_mem _⟩, hcT_mem _⟩
  let G2 : ℝ → ℝ → ℝ → ℝ := fun a b s => ∫ c in (0 : ℝ)..1, g a b c s
  let G2' : ℝ → ℝ → ℝ → ℝ := fun a b s => ∫ c in (0 : ℝ)..1, g' a b c s
  have hG2_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => G2 q.1.1 q.1.2 q.2)
      ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (t - δ) (t + δ)) := by
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hgc_cont 0 1).continuousOn.congr ?_
    intro q hq
    refine intervalIntegral.integral_congr fun c hc => ?_
    rw [Set.uIcc_of_le zero_le_one] at hc
    dsimp only [gc]; rw [hc01_id _ hq.1.1, hc01_id _ hq.1.2, hc01_id _ hc, hcT_id _ hq.2]
  have hG2'_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => G2' q.1.1 q.1.2 q.2)
      ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (t - δ) (t + δ)) := by
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hgc'_cont 0 1).continuousOn.congr ?_
    intro q hq
    refine intervalIntegral.integral_congr fun c hc => ?_
    rw [Set.uIcc_of_le zero_le_one] at hc
    dsimp only [gc']; rw [hc01_id _ hq.1.1, hc01_id _ hq.1.2, hc01_id _ hc, hcT_id _ hq.2]
  let G1 : ℝ → ℝ → ℝ := fun a s => ∫ b in (0 : ℝ)..1, G2 a b s
  let G1' : ℝ → ℝ → ℝ := fun a s => ∫ b in (0 : ℝ)..1, G2' a b s
  have hG1_cont : ContinuousOn (fun q : ℝ × ℝ => G1 q.1 q.2) (Icc 0 1 ×ˢ Icc (t - δ) (t + δ)) := by
    have hcont_b : Continuous (Function.uncurry fun (q : ℝ × ℝ) (b : ℝ) =>
        ∫ c in (0 : ℝ)..1, gc ((q.1, b), q.2) c) :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hgc_cont 0 1).comp
        (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
          (continuous_snd.comp continuous_fst))
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hcont_b 0 1).continuousOn.congr ?_
    intro q hq
    refine intervalIntegral.integral_congr fun b hb => ?_
    rw [Set.uIcc_of_le zero_le_one] at hb
    refine intervalIntegral.integral_congr fun c hc => ?_
    rw [Set.uIcc_of_le zero_le_one] at hc
    dsimp only [gc]; rw [hc01_id _ hq.1, hc01_id _ hb, hc01_id _ hc, hcT_id _ hq.2]
  have hG1'_cont : ContinuousOn (fun q : ℝ × ℝ => G1' q.1 q.2) (Icc 0 1 ×ˢ Icc (t - δ) (t + δ)) := by
    have hcont_b : Continuous (Function.uncurry fun (q : ℝ × ℝ) (b : ℝ) =>
        ∫ c in (0 : ℝ)..1, gc' ((q.1, b), q.2) c) :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hgc'_cont 0 1).comp
        (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
          (continuous_snd.comp continuous_fst))
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hcont_b 0 1).continuousOn.congr ?_
    intro q hq
    refine intervalIntegral.integral_congr fun b hb => ?_
    rw [Set.uIcc_of_le zero_le_one] at hb
    refine intervalIntegral.integral_congr fun c hc => ?_
    rw [Set.uIcc_of_le zero_le_one] at hc
    dsimp only [gc']; rw [hc01_id _ hq.1, hc01_id _ hb, hc01_id _ hc, hcT_id _ hq.2]
  have hball_shrink : ∀ s ∈ Metric.ball t δ,
      ∃ δ' > 0, Icc (s - δ') (s + δ') ⊆ Icc (t - δ) (t + δ) ∧ Metric.ball s δ' ⊆ Metric.ball t δ := by
    intro s hs
    have hst : |s - t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    refine ⟨(δ - |s - t|) / 2, half_pos (sub_pos.mpr hst), ?_, ?_⟩
    · intro τ hτ
      have habs := abs_lt.mp hst
      rcases le_or_gt 0 (s - t) with h1 | h1
      · rw [abs_of_nonneg h1] at hτ; constructor <;> linarith [hτ.1, hτ.2]
      · rw [abs_of_neg h1] at hτ; constructor <;> linarith [hτ.1, hτ.2]
    · intro τ hτ
      rw [Metric.mem_ball, Real.dist_eq] at hτ ⊢
      have := dist_triangle τ s t
      rw [Real.dist_eq, Real.dist_eq, Real.dist_eq] at this
      linarith
  have hG2_deriv : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ∀ s ∈ Metric.ball t δ,
      HasDerivAt (G2 a b) (G2' a b s) s := by
    intro a ha b hb s hs
    obtain ⟨δ', hδ', hsub', hball'⟩ := hball_shrink s hs
    exact hasDerivAt_intervalIntegral_01 hδ'
      (hg_cont.comp ((continuous_const.prodMk (continuous_const.prodMk continuous_fst)).prodMk continuous_snd).continuousOn
        fun q hq => ⟨⟨ha, hb, hq.1⟩, hsub' hq.2⟩)
      (hg'_cont.comp ((continuous_const.prodMk (continuous_const.prodMk continuous_fst)).prodMk continuous_snd).continuousOn
        fun q hq => ⟨⟨ha, hb, hq.1⟩, hsub' hq.2⟩)
      fun c hc τ hτ => hderiv a ha b hb c hc τ (hball' hτ)
  have hG1_deriv : ∀ a ∈ Icc (0 : ℝ) 1, ∀ s ∈ Metric.ball t δ, HasDerivAt (G1 a) (G1' a s) s := by
    intro a ha s hs
    obtain ⟨δ', hδ', hsub', hball'⟩ := hball_shrink s hs
    exact hasDerivAt_intervalIntegral_01 hδ'
      (hG2_cont.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd).continuousOn
        fun q hq => ⟨⟨ha, hq.1⟩, hsub' hq.2⟩)
      (hG2'_cont.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd).continuousOn
        fun q hq => ⟨⟨ha, hq.1⟩, hsub' hq.2⟩)
      fun b hb τ hτ => hG2_deriv a ha b hb τ (hball' hτ)
  exact hasDerivAt_intervalIntegral_01 hδ hG1_cont hG1'_cont hG1_deriv

private lemma energy3_hasDerivAt_nonpos {T : ℝ} {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    (hsol : (∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
        Δ (v · t) x - gradient (p · t) x) ∧
      (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = 0) ∧
      ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧ (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t)))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt (energy3 v) d t := by
  have hv_smooth := hsol.2.2.2.1
  have hp_smooth := hsol.2.2.2.2.1
  have hv_per := hsol.2.2.2.2.2.1
  have hp_per := hsol.2.2.2.2.2.2
  let δ : ℝ := min (t / 2) ((T - t) / 2)
  have hδ : 0 < δ := lt_min (half_pos ht.1) (half_pos (sub_pos.mpr ht.2))
  have hIcc_sub : Icc (t - δ) (t + δ) ⊆ Ioo 0 T := fun s hs => by
    have h1 : δ ≤ t / 2 := min_le_left _ _
    have h2 : δ ≤ (T - t) / 2 := min_le_right _ _
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let dv_dt : ℝ³ → ℝ → ℝ³ := fun x s => fderiv ℝ (↿v) (x, s) (0, 1)
  have hdv_eq : ∀ (x : ℝ³) (s : ℝ), s ∈ Ioo 0 T → derivWithin (v x ·) (Ici 0) s = dv_dt x s := by
    intro x s hs
    have hopen : univ ×ˢ Ioo 0 T ∈ 𝓝 (x, s) :=
      (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ x, hs⟩
    have hv_at : DifferentiableAt ℝ (↿v) (x, s) :=
      (hv_smooth.contDiffAt (Filter.mem_of_superset hopen fun q hq =>
        ⟨mem_univ _, hq.2.1.le, hq.2.2⟩)).differentiableAt (by simp)
    have hpath : HasDerivAt (fun τ : ℝ => (x, τ)) (0, (1 : ℝ)) s :=
      (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
    exact (time_deriv_at hv_smooth hs x).unique (hv_at.hasFDerivAt.comp_hasDerivAt s hpath)
  have hdv_cont : ContinuousOn (fun q : ℝ³ × ℝ => dv_dt q.1 q.2) (univ ×ˢ Icc (t - δ) (t + δ)) := by
    have hcd_open : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ioo 0 T) :=
      hv_smooth.mono (Set.prod_mono Subset.rfl Ioo_subset_Ico_self)
    have hfd_cont : ContinuousOn (fderivWithin ℝ (↿v) (univ ×ˢ Ioo 0 T)) (univ ×ˢ Ioo 0 T) :=
      hcd_open.continuousOn_fderivWithin (isOpen_univ.prod isOpen_Ioo).uniqueDiffOn (by simp)
    have hfd_eq : ContinuousOn (fderiv ℝ (↿v)) (univ ×ˢ Ioo 0 T) :=
      hfd_cont.congr fun q hq => (fderivWithin_of_isOpen (isOpen_univ.prod isOpen_Ioo) hq).symm
    exact (hfd_eq.clm_apply continuousOn_const).mono (Set.prod_mono Subset.rfl hIcc_sub)
  let g' : ℝ → ℝ → ℝ → ℝ → ℝ := fun a b c s => 2 * ⟪v (pt a b c) s, dv_dt (pt a b c) s⟫
  have hv_c : ContinuousOn (fun q : (ℝ × ℝ × ℝ) × ℝ => v (pt q.1.1 q.1.2.1 q.1.2.2) q.2)
      ((Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (t - δ) (t + δ)) :=
    hv_smooth.continuousOn.comp
      ((pt_continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun q hq => ⟨mem_univ _, (hIcc_sub hq.2).1.le, (hIcc_sub hq.2).2⟩
  have hdv_c : ContinuousOn (fun q : (ℝ × ℝ × ℝ) × ℝ => dv_dt (pt q.1.1 q.1.2.1 q.1.2.2) q.2)
      ((Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (t - δ) (t + δ)) :=
    hdv_cont.comp ((pt_continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun q hq => ⟨mem_univ _, hq.2⟩
  have hg'_cont : ContinuousOn (fun q : (ℝ × ℝ × ℝ) × ℝ => g' q.1.1 q.1.2.1 q.1.2.2 q.2)
      ((Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (t - δ) (t + δ)) :=
    continuousOn_const.mul (hv_c.inner hdv_c)
  have hE_at : HasDerivAt (energy3 v)
      (∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1, g' a b c t) t :=
    hasDerivAt_int3_01 hδ ((hv_c.norm).pow 2) hg'_cont fun a _ b _ c _ s hs => by
      have hs_Ioo : s ∈ Ioo 0 T := hIcc_sub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs; exact ⟨by linarith, by linarith⟩)
      have h1 := (time_deriv_at hv_smooth hs_Ioo (pt a b c)).norm_sq
      rwa [hdv_eq (pt a b c) s hs_Ioo] at h1
  refine ⟨∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1, g' a b c t, ?_, hE_at⟩
  have ht_Ico : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
  let u := fun y : ℝ³ => v y t
  let q := fun y : ℝ³ => p y t
  have hu_cd : ContDiff ℝ ∞ u := slice_x hv_smooth ht_Ico
  have hq_cd : ContDiff ℝ ∞ q := slice_x hp_smooth ht_Ico
  have hflux_cd : ∀ i : Fin 3, ContDiff ℝ ∞ (energyFlux u q i) := fun i => by
    have hfd_cd : ContDiff ℝ ∞ (fun y => fderiv ℝ u y (eVec i)) :=
      (hu_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hproj_cd : ContDiff ℝ ∞ (fun y : ℝ³ => u y i) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
        (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap).contDiff.comp hu_cd
    have hnorm_cd : ContDiff ℝ ∞ (fun y : ℝ³ => ‖u y‖ ^ 2) := by
      simpa only [real_inner_self_eq_norm_sq] using hu_cd.inner ℝ hu_cd
    exact ((contDiff_const.mul (hu_cd.inner ℝ hfd_cd)).sub
      ((contDiff_const.mul hproj_cd).mul hq_cd)).sub (hproj_cd.mul hnorm_cd)
  have hflux_per : ∀ i : Fin 3, IsOnePeriodic (energyFlux u q i) := fun i y j => by
    dsimp only [energyFlux, u, q]
    have hvj : v (y + EuclideanSpace.single j (1 : ℝ)) t = v y t := hv_per t ht_Ico y j
    have hpj : p (y + EuclideanSpace.single j (1 : ℝ)) t = p y t := hp_per t ht_Ico y j
    have hfdj : fderiv ℝ (v · t) (y + EuclideanSpace.single j (1 : ℝ)) = fderiv ℝ (v · t) y :=
      isOnePeriodic_fderiv (hv_per t ht_Ico) y j
    rw [hvj, hpj, hfdj]
  have hflux_cont : ∀ i : Fin 3, Continuous (fun r : ℝ × ℝ × ℝ =>
      fderiv ℝ (energyFlux u q i) (pt r.1 r.2.1 r.2.2) (eVec i)) := fun i =>
    (((hflux_cd i).continuous_fderiv (by simp)).comp pt_continuous).clm_apply continuous_const
  have hpt_le : ∀ a b c : ℝ, g' a b c t ≤ ∑ i : Fin 3, fderiv ℝ (energyFlux u q i) (pt a b c) (eVec i) := by
    intro a b c
    dsimp only [g']
    rw [← hdv_eq (pt a b c) t ht]
    have hsub_eq : derivWithin (v (pt a b c) ·) (Ici 0) t =
        Δ u (pt a b c) - gradient q (pt a b c) - fderiv ℝ u (pt a b c) (u (pt a b c)) :=
      eq_sub_of_add_eq (hsol.1 (pt a b c) t ht_Ico)
    rw [hsub_eq]
    exact energy_flux_pointwise hu_cd hq_cd (fun y => hsol.2.1 y t ht_Ico) (pt a b c)
  have hsum_zero : (∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1,
      ∑ i : Fin 3, fderiv ℝ (energyFlux u q i) (pt a b c) (eVec i)) = 0 := by
    have h1 : ∀ a b : ℝ, (∫ c in (0 : ℝ)..1, ∑ i : Fin 3, fderiv ℝ (energyFlux u q i) (pt a b c) (eVec i)) =
        ∑ i : Fin 3, ∫ c in (0 : ℝ)..1, fderiv ℝ (energyFlux u q i) (pt a b c) (eVec i) := fun a b =>
      intervalIntegral.integral_finsetSum fun i _ =>
        ((hflux_cont i).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1
    have h2 : ∀ a : ℝ, (∫ b in (0 : ℝ)..1, ∑ i : Fin 3, ∫ c in (0 : ℝ)..1, fderiv ℝ (energyFlux u q i) (pt a b c) (eVec i)) =
        ∑ i : Fin 3, ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1, fderiv ℝ (energyFlux u q i) (pt a b c) (eVec i) := fun a =>
      intervalIntegral.integral_finsetSum fun i _ =>
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun b c => fderiv ℝ (energyFlux u q i) (pt a b c) (eVec i))
          ((hflux_cont i).comp (continuous_const.prodMk continuous_id)) 0 1).intervalIntegrable 0 1
    have h3 : (∫ a in (0 : ℝ)..1, ∑ i : Fin 3, ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1,
          fderiv ℝ (energyFlux u q i) (pt a b c) (eVec i)) =
        ∑ i : Fin 3, ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1,
          fderiv ℝ (energyFlux u q i) (pt a b c) (eVec i) :=
      intervalIntegral.integral_finsetSum fun i _ =>
        (continuous_int3_bc (f := fun a b c => fderiv ℝ (energyFlux u q i) (pt a b c) (eVec i))
          (hflux_cont i)).intervalIntegrable 0 1
    simp_rw [h1, h2, h3]
    exact Finset.sum_eq_zero fun i _ => integral_partial_periodic_zero (hflux_cd i) (hflux_per i) i
  have hsum_cont : Continuous (fun r : ℝ × ℝ × ℝ =>
      ∑ i : Fin 3, fderiv ℝ (energyFlux u q i) (pt r.1 r.2.1 r.2.2) (eVec i)) :=
    continuous_finsetSum Finset.univ fun i _ => hflux_cont i
  have hg't_cont : Continuous (fun r : ℝ × ℝ × ℝ => g' r.1 r.2.1 r.2.2 t) := by
    have h1 : Continuous (fun r : ℝ × ℝ × ℝ => v (pt r.1 r.2.1 r.2.2) t) :=
      hu_cd.continuous.comp pt_continuous
    have h2 : Continuous (fun r : ℝ × ℝ × ℝ => dv_dt (pt r.1 r.2.1 r.2.2) t) :=
      hdv_cont.comp_continuous (pt_continuous.prodMk continuous_const)
        fun r => ⟨mem_univ _, ⟨by linarith, by linarith⟩⟩
    exact continuous_const.mul (h1.inner h2)
  have hmono_c : ∀ a b : ℝ,
      (∫ c in (0 : ℝ)..1, g' a b c t) ≤
        ∫ c in (0 : ℝ)..1, ∑ i : Fin 3, fderiv ℝ (energyFlux u q i) (pt a b c) (eVec i) := fun a b =>
    intervalIntegral.integral_mono_on zero_le_one
      ((hg't_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1)
      ((hsum_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1)
      fun c _ => hpt_le a b c
  have hmono_b : ∀ a : ℝ,
      (∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1, g' a b c t) ≤
        ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1, ∑ i : Fin 3, fderiv ℝ (energyFlux u q i) (pt a b c) (eVec i) := fun a =>
    intervalIntegral.integral_mono_on zero_le_one
      (((continuous_int3_c (f := fun a' b' c' => g' a' b' c' t) hg't_cont).comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
      (((continuous_int3_c (f := fun a' b' c' => ∑ i : Fin 3, fderiv ℝ (energyFlux u q i) (pt a' b' c') (eVec i))
        hsum_cont).comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
      fun b _ => hmono_c a b
  have hmono_a : (∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1, g' a b c t) ≤
      ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1,
        ∑ i : Fin 3, fderiv ℝ (energyFlux u q i) (pt a b c) (eVec i) :=
    intervalIntegral.integral_mono_on zero_le_one
      ((continuous_int3_bc (f := fun a' b' c' => g' a' b' c' t) hg't_cont).intervalIntegrable 0 1)
      ((continuous_int3_bc (f := fun a' b' c' => ∑ i : Fin 3, fderiv ℝ (energyFlux u q i) (pt a' b' c') (eVec i))
        hsum_cont).intervalIntegrable 0 1)
      fun a _ => hmono_b a
  linarith

private lemma zero_data_solution_eq_zero {T : ℝ}
    {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    (hsol : (∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
        Δ (v · t) x - gradient (p · t) x) ∧
      (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = 0) ∧
      ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧ (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) :
    ∀ x : ℝ³, ∀ t ∈ Ico 0 T, v x t = 0 := by
  have hE0 : energy3 v 0 = 0 := by unfold energy3; simp [hsol.2.2.1]
  intro x t ht
  by_cases ht0 : t = 0
  · subst ht0; exact hsol.2.2.1 x
  · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have ht_Ioo : t ∈ Ioo 0 T := ⟨ht_pos, ht.2⟩
    have hE_deriv : ∀ s ∈ Ioo 0 T, ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt (energy3 v) d s :=
      fun _ hs => energy3_hasDerivAt_nonpos hsol hs
    choose E' hE'_nonpos hE'_deriv using hE_deriv
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (energy3 v)
      (fun s => if hs : s ∈ Ioo 0 T then E' s hs else 0) ht_pos
      (energy3_continuousOn ht_Ioo hsol.2.2.2.1)
      (fun s hs => by
        have hs' : s ∈ Ioo 0 T := ⟨hs.1, lt_trans hs.2 ht.2⟩
        rw [dif_pos hs']; exact hE'_deriv s hs')
    have hc' : c ∈ Ioo 0 T := ⟨hc.1, lt_trans hc.2 ht.2⟩
    rw [dif_pos hc', hE0, sub_zero, sub_zero, eq_div_iff ht_pos.ne'] at hslope
    have hEt_le : energy3 v t ≤ 0 := by
      have := mul_nonpos_of_nonpos_of_nonneg (hE'_nonpos c hc') ht_pos.le
      linarith
    have hEt_nn : 0 ≤ energy3 v t :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
        intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
          intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    have hEt0 : energy3 v t = 0 := le_antisymm hEt_le hEt_nn
    have hv_slice : ContDiff ℝ ∞ (v · t) := slice_x hsol.2.2.2.1 ht
    have hcont_t : Continuous (fun r : ℝ × ℝ × ℝ => ‖v (pt r.1 r.2.1 r.2.2) t‖ ^ 2) :=
      ((hv_slice.continuous.comp pt_continuous).norm).pow 2
    obtain ⟨a, b, c_pt, ha, hb, hc_mem, hxeq⟩ := isOnePeriodic_eq_pt (hsol.2.2.2.2.2.1 t ht) x
    have ha0 : (∫ b' in (0 : ℝ)..1, ∫ c' in (0 : ℝ)..1, ‖v (pt a b' c') t‖ ^ 2) = 0 :=
      integral_01_eq_zero_imp
        (continuous_int3_bc (f := fun a' b' c' => ‖v (pt a' b' c') t‖ ^ 2) hcont_t)
        (fun _ => intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
          intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _) hEt0 a ha
    have hb0 : (∫ c' in (0 : ℝ)..1, ‖v (pt a b c') t‖ ^ 2) = 0 :=
      integral_01_eq_zero_imp
        ((continuous_int3_c (f := fun a' b' c' => ‖v (pt a' b' c') t‖ ^ 2) hcont_t).comp
          (continuous_const.prodMk continuous_id))
        (fun _ => intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _) ha0 b hb
    have hc0 : ‖v (pt a b c_pt) t‖ ^ 2 = 0 :=
      integral_01_eq_zero_imp
        (hcont_t.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
        (fun _ => sq_nonneg _) hb0 c_pt hc_mem
    rw [hxeq]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hc0)

/- #### Part 3: Hyperoctahedral `B₃` Weyl-Chamber Alignment and Pressure Normalization -/

private noncomputable def b3LinearEquiv (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ)
    (hε : ∀ i, ε i * ε i = 1) : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
  let toFun : ℝ³ → ℝ³ := fun x => WithLp.toLp 2 (fun i => ε i * x (σ i))
  let invFun : ℝ³ → ℝ³ := fun y => WithLp.toLp 2 (fun j => ε (σ.symm j) * y (σ.symm j))
  let e : ℝ³ ≃ₗ[ℝ] ℝ³ :=
    { toFun := toFun
      invFun := invFun
      map_add' := fun x y => by ext i; dsimp [toFun]; ring
      map_smul' := fun c x => by ext i; dsimp [toFun]; ring
      left_inv := fun x => by
        ext j
        change ε (σ.symm j) * (ε (σ.symm j) * x (σ (σ.symm j))) = x j
        rw [σ.apply_symm_apply, ← mul_assoc, hε, one_mul]
      right_inv := fun y => by
        ext i
        change ε i * (ε (σ.symm (σ i)) * y (σ.symm (σ i))) = y i
        rw [σ.symm_apply_apply, ← mul_assoc, hε, one_mul] }
  LinearIsometryEquiv.mk e fun x => by
    have hsq : ‖e x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin 3, ‖(e x) i‖ ^ 2 = ‖x (σ i)‖ ^ 2 := fun i => by
        change ‖ε i * x (σ i)‖ ^ 2 = ‖x (σ i)‖ ^ 2
        rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow,
          show ε i ^ 2 = ε i * ε i by ring, hε i, one_mul]
      simp_rw [hterm]
      exact Equiv.sum_comp σ (fun j => ‖x j‖ ^ 2)
    nlinarith [norm_nonneg (e x), norm_nonneg x]

private lemma b3LinearEquiv_apply (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ)
    (hε : ∀ i, ε i * ε i = 1) (x : ℝ³) (i : Fin 3) :
    (b3LinearEquiv σ ε hε x) i = ε i * x (σ i) := rfl

private lemma b3LinearEquiv_symm_single (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ)
    (hε : ∀ i, ε i * ε i = 1) (i : Fin 3) :
    (b3LinearEquiv σ ε hε).symm (eVec i) = ε i • eVec (σ i) := by
  ext j
  change ε (σ.symm j) * (EuclideanSpace.single i (1 : ℝ)) (σ.symm j) =
    ε i * (EuclideanSpace.single (σ i) (1 : ℝ)) j
  rw [EuclideanSpace.single, EuclideanSpace.single, PiLp.single_apply, PiLp.single_apply]
  by_cases h : j = σ i
  · subst h; rw [σ.symm_apply_apply, if_pos rfl, if_pos rfl]
  · have h' : σ.symm j ≠ i := fun heq => h (by rw [← heq, σ.apply_symm_apply])
    rw [if_neg h', if_neg h, mul_zero, mul_zero]

private lemma isOnePeriodic_comp_b3_symm (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ)
    (hε : ∀ i, ε i * ε i = 1) {α : Type*} {f : ℝ³ → α} (hf : IsOnePeriodic f) :
    IsOnePeriodic (fun y => f ((b3LinearEquiv σ ε hε).symm y)) := by
  intro y i
  dsimp only
  change f ((b3LinearEquiv σ ε hε).symm (y + eVec i)) = _
  rw [map_add, b3LinearEquiv_symm_single]
  have hpm : ε i = 1 ∨ ε i = -1 := mul_self_eq_one_iff.mp (hε i)
  rcases hpm with h1 | hm1
  · rw [h1, one_smul]; exact hf _ (σ i)
  · rw [hm1]
    simpa using isOnePeriodic_int_shift hf ((b3LinearEquiv σ ε hε).symm y) (σ i) (-1)

private lemma exists_weyl_b3 (w : ℝ³) (hw : w ≠ 0) :
    ∃ (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ) (hε : ∀ i, ε i * ε i = 1),
      0 < (b3LinearEquiv σ ε hε w) 0 ∧ 0 ≤ (b3LinearEquiv σ ε hε w) 2 ∧
      (b3LinearEquiv σ ε hε w) 2 ≤ (b3LinearEquiv σ ε hε w) 1 ∧
      (b3LinearEquiv σ ε hε w) 1 ≤ (b3LinearEquiv σ ε hε w) 0 := by
  have hsort : ∃ σ : Equiv.Perm (Fin 3), |w (σ 2)| ≤ |w (σ 1)| ∧ |w (σ 1)| ≤ |w (σ 0)| := by
    by_cases h01 : |w 1| ≤ |w 0|
    · by_cases h12 : |w 2| ≤ |w 1|
      · exact ⟨Equiv.refl _, h12, h01⟩
      · push Not at h12
        by_cases h02 : |w 2| ≤ |w 0|
        · exact ⟨Equiv.swap 1 2, h12.le, h02⟩
        · push Not at h02
          exact ⟨Equiv.swap 0 2 * Equiv.swap 1 2, by simp; exact h01, by simp; exact h02.le⟩
    · push Not at h01
      by_cases h02 : |w 2| ≤ |w 0|
      · exact ⟨Equiv.swap 0 1, h02, h01.le⟩
      · push Not at h02
        by_cases h12 : |w 2| ≤ |w 1|
        · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by simp; exact h02.le, by simp; exact h12⟩
        · push Not at h12
          exact ⟨Equiv.swap 0 2, by simp; exact h01.le, by simp; exact h12.le⟩
  obtain ⟨σ, h21, h10⟩ := hsort
  let ε : Fin 3 → ℝ := fun i => if 0 ≤ w (σ i) then 1 else -1
  have hε : ∀ i, ε i * ε i = 1 := fun i => by dsimp only [ε]; split_ifs <;> norm_num
  have hval : ∀ i, (b3LinearEquiv σ ε hε w) i = |w (σ i)| := fun i => by
    rw [b3LinearEquiv_apply]
    dsimp only [ε]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · push Not at h; rw [neg_one_mul, abs_of_neg h]
  refine ⟨σ, ε, hε, ?_, ?_, ?_, ?_⟩
  · rw [hval 0]
    by_contra hle
    push Not at hle
    have h0 : |w (σ 0)| = 0 := le_antisymm hle (abs_nonneg _)
    have h1 : |w (σ 1)| = 0 := le_antisymm (le_trans h10 h0.le) (abs_nonneg _)
    have h2 : |w (σ 2)| = 0 := le_antisymm (le_trans h21 h1.le) (abs_nonneg _)
    apply hw
    ext j
    have hk : ∀ k : Fin 3, w (σ k) = 0 := fun k => by
      fin_cases k
      · exact abs_eq_zero.mp h0
      · exact abs_eq_zero.mp h1
      · exact abs_eq_zero.mp h2
    simpa using hk (σ.symm j)
  · rw [hval 2]; exact abs_nonneg _
  · rw [hval 2, hval 1]; exact h21
  · rw [hval 1, hval 0]; exact h10

private lemma fderiv_conj_isometry (L : ℝ³ ≃ₗᵢ[ℝ] ℝ³) {u : ℝ³ → ℝ³}
    (hu : Differentiable ℝ u) (x : ℝ³) :
    fderiv ℝ (fun y : ℝ³ => L (u (L.symm y))) x =
      L.toContinuousLinearMap.comp ((fderiv ℝ u (L.symm x)).comp L.symm.toContinuousLinearMap) := by
  have h1 : HasFDerivAt (fun y : ℝ³ => u (L.symm y))
      ((fderiv ℝ u (L.symm x)).comp L.symm.toContinuousLinearMap) x :=
    (hu (L.symm x)).hasFDerivAt.comp x L.symm.toContinuousLinearMap.hasFDerivAt
  have h2 : HasFDerivAt (fun y : ℝ³ => L (u (L.symm y)))
      (L.toContinuousLinearMap.comp ((fderiv ℝ u (L.symm x)).comp L.symm.toContinuousLinearMap)) x :=
    L.toContinuousLinearMap.hasFDerivAt.comp x h1
  exact h2.fderiv

private lemma divergence_conj_isometry (L : ℝ³ ≃ₗᵢ[ℝ] ℝ³) {u : ℝ³ → ℝ³}
    (hu : Differentiable ℝ u) (x : ℝ³) :
    ∇⬝ (fun y : ℝ³ => L (u (L.symm y))) x = ∇⬝ u (L.symm x) := by
  unfold divergence
  rw [fderiv_conj_isometry L hu x]
  have hconj : ((L.toContinuousLinearMap.comp ((fderiv ℝ u (L.symm x)).comp
      L.symm.toContinuousLinearMap)) : ℝ³ →ₗ[ℝ] ℝ³) =
      L.toLinearEquiv.conj (fderiv ℝ u (L.symm x) : ℝ³ →ₗ[ℝ] ℝ³) := by
    ext v; rfl
  rw [hconj, LinearMap.trace_conj']

private lemma gradient_comp_isometry (L : ℝ³ ≃ₗᵢ[ℝ] ℝ³) {p : ℝ³ → ℝ}
    (hp : Differentiable ℝ p) (x : ℝ³) :
    gradient (fun y : ℝ³ => p (L.symm y)) x = L (gradient p (L.symm x)) := by
  apply ext_inner_right ℝ
  intro h
  have h1 : fderiv ℝ (fun y : ℝ³ => p (L.symm y)) x =
      (fderiv ℝ p (L.symm x)).comp L.symm.toContinuousLinearMap :=
    ((hp (L.symm x)).hasFDerivAt.comp x L.symm.toContinuousLinearMap.hasFDerivAt).fderiv
  have hlhs : ⟪gradient (fun y : ℝ³ => p (L.symm y)) x, h⟫ =
      fderiv ℝ (fun y : ℝ³ => p (L.symm y)) x h := by
    unfold gradient; exact InnerProductSpace.toDual_symm_apply
  have hrhs : ⟪gradient p (L.symm x), L.symm h⟫ = fderiv ℝ p (L.symm x) (L.symm h) := by
    unfold gradient; exact InnerProductSpace.toDual_symm_apply
  rw [hlhs, h1, ContinuousLinearMap.comp_apply]
  change fderiv ℝ p (L.symm x) (L.symm h) = ⟪L (gradient p (L.symm x)), h⟫
  rw [← hrhs, ← L.inner_map_map (gradient p (L.symm x)) (L.symm h), L.apply_symm_apply]

private lemma laplacian_conj_isometry (L : ℝ³ ≃ₗᵢ[ℝ] ℝ³) {u : ℝ³ → ℝ³}
    (hu : ContDiff ℝ ∞ u) (x : ℝ³) :
    Δ (fun y : ℝ³ => L (u (L.symm y))) x = L (Δ u (L.symm x)) := by
  have hudiff : Differentiable ℝ u := (contDiff_infty.mp hu 1).differentiable (by norm_num)
  have hfdiff : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).differentiable (by norm_num)
  let Cconj : (ℝ³ →L[ℝ] ℝ³) →L[ℝ] (ℝ³ →L[ℝ] ℝ³) :=
    (ContinuousLinearMap.compL ℝ ℝ³ ℝ³ ℝ³ L.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℝ ℝ³ ℝ³ ℝ³).flip L.symm.toContinuousLinearMap)
  have hfd_fun : fderiv ℝ (fun y : ℝ³ => L (u (L.symm y))) =
      fun y : ℝ³ => Cconj (fderiv ℝ u (L.symm y)) := by
    funext y; exact fderiv_conj_isometry L hudiff y
  have hfd2 : fderiv ℝ (fderiv ℝ (fun y : ℝ³ => L (u (L.symm y)))) x =
      Cconj.comp ((fderiv ℝ (fderiv ℝ u) (L.symm x)).comp L.symm.toContinuousLinearMap) := by
    rw [hfd_fun]
    have h1 : HasFDerivAt (fun y : ℝ³ => fderiv ℝ u (L.symm y))
        ((fderiv ℝ (fderiv ℝ u) (L.symm x)).comp L.symm.toContinuousLinearMap) x :=
      (hfdiff (L.symm x)).hasFDerivAt.comp x L.symm.toContinuousLinearMap.hasFDerivAt
    exact (Cconj.hasFDerivAt.comp x h1).fderiv
  simp only [Laplacian.laplacian, tensorIteratedFDerivTwo, bilinearIteratedFDerivTwo,
    InnerProductSpace.canonicalCovariantTensor, map_sum, TensorProduct.lift.tmul,
    ContinuousLinearMap.toLinearMap₁₂_apply]
  rw [hfd2]
  set e := stdOrthonormalBasis ℝ ℝ³
  set B := fderiv ℝ (fderiv ℝ u) (L.symm x)
  have hterm : ∀ i, (Cconj.comp (B.comp L.symm.toContinuousLinearMap)) (e i) (e i) =
      L (B (L.symm (e i)) (L.symm (e i))) := fun _ => rfl
  have hsum_eq : ∑ i, (Cconj.comp (B.comp L.symm.toContinuousLinearMap)) (e i) (e i) =
      L (∑ i, B (L.symm (e i)) (L.symm (e i))) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => hterm i
  change ∑ i, (Cconj.comp (B.comp L.symm.toContinuousLinearMap)) (e i) (e i) =
      ∑ i, L (B (e i) (e i))
  rw [hsum_eq, ← map_sum]
  congr 1
  have hexp : ∀ i, B (L.symm (e i)) (L.symm (e i)) =
      ∑ j, ∑ k, (⟪e j, L.symm (e i)⟫ * ⟪e k, L.symm (e i)⟫) • B (e j) (e k) := fun i => by
    have hrep : L.symm (e i) = ∑ j, ⟪e j, L.symm (e i)⟫ • e j := by
      simpa [e.repr_apply_apply] using (e.sum_repr' (L.symm (e i))).symm
    conv_lhs => rw [hrep]
    simp only [map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  have hinner : ∀ k, ∑ i, (⟪e j, L.symm (e i)⟫ * ⟪e k, L.symm (e i)⟫) • B (e j) (e k) =
      (if j = k then (1 : ℝ) else 0) • B (e j) (e k) := fun k => by
    rw [← Finset.sum_smul]
    congr 1
    have htr : ∀ i, ⟪e j, L.symm (e i)⟫ * ⟪e k, L.symm (e i)⟫ =
        ⟪L (e j), e i⟫ * ⟪e i, L (e k)⟫ := fun i => by
      have h1 : ⟪e j, L.symm (e i)⟫ = ⟪L (e j), e i⟫ := by
        rw [← L.inner_map_map (e j) (L.symm (e i)), L.apply_symm_apply]
      have h2 : ⟪e k, L.symm (e i)⟫ = ⟪e i, L (e k)⟫ := by
        rw [← L.inner_map_map (e k) (L.symm (e i)), L.apply_symm_apply, real_inner_comm]
      rw [h1, h2]
    simp_rw [htr]
    rw [e.sum_inner_mul_inner (L (e j)) (L (e k)), L.inner_map_map]
    by_cases hjk : j = k
    · subst hjk; rw [if_pos rfl, real_inner_self_eq_norm_sq, e.orthonormal.1 j, one_pow]
    · rw [if_neg hjk, e.orthonormal.2 hjk]
  simp_rw [hinner]
  simp

/- #### Part 4: Galilean Boost Closure for Constant Initial Data and `D₄ × C₂` Normalization -/

private lemma const_data_solution_eq_const {T : ℝ} {c : ℝ³}
    {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    (hsol : (∀ x : ℝ³, ∀ t ∈ Ico 0 T,
        derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
      (∀ x : ℝ³, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x : ℝ³, v x 0 = c) ∧
      ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧ (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) :
    ∀ x : ℝ³, ∀ t ∈ Ico 0 T, v x t = c := by
  let w : ℝ³ → ℝ → ℝ³ := fun x t => v (x + t • c) t - c
  let q : ℝ³ → ℝ → ℝ := fun x t => p (x + t • c) t
  have hshift : ContDiffOn ℝ ∞ (fun z : ℝ³ × ℝ => (z.1 + z.2 • c, z.2)) (univ ×ˢ Ico 0 T) :=
    ((contDiff_fst.add (contDiff_snd.smul contDiff_const)).prodMk contDiff_snd).contDiffOn
  have hw_smooth : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ico 0 T) := by
    have hcomp := hsol.2.2.2.1.comp hshift fun z hz => ⟨mem_univ _, hz.2⟩
    exact hcomp.sub contDiffOn_const
  have hq_smooth : ContDiffOn ℝ ∞ (↿q) (univ ×ˢ Ico 0 T) :=
    hsol.2.2.2.2.1.comp hshift fun z hz => ⟨mem_univ _, hz.2⟩
  have hw_sol :
      (∀ x : ℝ³, ∀ t ∈ Ico 0 T,
          derivWithin (w x ·) (Ici 0) t + fderiv ℝ (w · t) x (w x t) =
            Δ (w · t) x - gradient (q · t) x) ∧
        (∀ x : ℝ³, ∀ t ∈ Ico 0 T, ∇⬝ (w · t) x = 0) ∧ (∀ x : ℝ³, w x 0 = 0) ∧
        ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿q) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (w · t)) ∧ (∀ t ∈ Ico 0 T, IsOnePeriodic (q · t)) := by
    refine ⟨?_, ?_, ?_, hw_smooth, hq_smooth, ?_, ?_⟩
    · intro x t ht
      let y : ℝ³ := x + t • c
      have hfd_w : fderiv ℝ (w · t) x = fderiv ℝ (v · t) y := by
        change fderiv ℝ (fun z => v (z + t • c) t - c) x = _
        rw [fderiv_sub_const c, fderiv_comp_add_right (𝕜 := ℝ) (f := fun z => v z t) (t • c)]
      have hlap_w : Δ (w · t) x = Δ (v · t) y := by
        simp only [Laplacian.laplacian, tensorIteratedFDerivTwo, bilinearIteratedFDerivTwo]
        have h1 : fderiv ℝ (w · t) = fun z => fderiv ℝ (v · t) (z + t • c) := by
          funext z
          change fderiv ℝ (fun u => v (u + t • c) t - c) z = _
          rw [fderiv_sub_const c, fderiv_comp_add_right (𝕜 := ℝ) (f := fun u => v u t) (t • c)]
        rw [h1, fderiv_comp_add_right (𝕜 := ℝ) (f := fderiv ℝ (fun u => v u t)) (t • c)]
      have hgrad_q : gradient (q · t) x = gradient (p · t) y := by
        unfold gradient
        change (toDual ℝ ℝ³).symm (fderiv ℝ (fun z => (fun u => p u t) (z + t • c)) x) = _
        rw [fderiv_comp_add_right (𝕜 := ℝ) (f := fun u => p u t) (t • c)]
      have hdt_w : derivWithin (w x ·) (Ici 0) t =
          derivWithin (v y ·) (Ici 0) t + fderiv ℝ (v · t) y c := by
        have hnhds_t : Ico 0 T ∈ 𝓝[Ici 0] t :=
          Filter.mem_of_superset
            (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds ht.2)))
            fun s hs => ⟨hs.1, hs.2⟩
        have hnhds_prod : univ ×ˢ Ico 0 T ∈ 𝓝[univ ×ˢ Ici 0] (y, t) := by
          have h1 : univ ×ˢ Iio T ∈ 𝓝 (y, t) :=
            (isOpen_univ.prod isOpen_Iio).mem_nhds ⟨mem_univ y, ht.2⟩
          exact Filter.mem_of_superset
            (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds h1))
            fun r hr => ⟨mem_univ _, hr.1.2, hr.2.2⟩
        have hv_diff_within : DifferentiableWithinAt ℝ (↿v) (univ ×ˢ Ici 0) (y, t) :=
          ((hsol.2.2.2.1 (y, t) ⟨mem_univ _, ht⟩).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin hnhds_prod
        let D : ℝ³ × ℝ →L[ℝ] ℝ³ := fderivWithin ℝ (↿v) (univ ×ˢ Ici 0) (y, t)
        have hD : HasFDerivWithinAt (↿v) D (univ ×ˢ Ici 0) (y, t) := hv_diff_within.hasFDerivWithinAt
        have hpath_all : HasDerivWithinAt (fun s : ℝ => (x + s • c, s)) (c, (1 : ℝ)) (Ici 0) t :=
          (ray_deriv x c t).hasDerivWithinAt.prodMk (hasDerivWithinAt_id t (Ici 0))
        have hcomp_all : HasDerivWithinAt (fun s : ℝ => v (x + s • c) s) (D (c, 1)) (Ici 0) t :=
          HasFDerivWithinAt.comp_hasDerivWithinAt t (f := fun s : ℝ => (x + s • c, s)) hD hpath_all
            (fun s hs => ⟨mem_univ _, hs⟩)
        have hcomp_w : HasDerivWithinAt (fun s : ℝ => w x s) (D (c, 1)) (Ici 0) t :=
          hcomp_all.sub_const c
        have hdw_eq : derivWithin (w x ·) (Ici 0) t = D (c, 1) :=
          hcomp_w.derivWithin (uniqueDiffOn_Ici 0 t ht.1)
        have hpath_t : HasDerivWithinAt (fun s : ℝ => (y, s)) (0, (1 : ℝ)) (Ici 0) t :=
          (hasDerivWithinAt_const t (Ici 0) y).prodMk (hasDerivWithinAt_id t (Ici 0))
        have hD01 : D (0, 1) = derivWithin (v y ·) (Ici 0) t :=
          ((hD.comp_hasDerivWithinAt t hpath_t fun s hs => ⟨mem_univ _, hs⟩).derivWithin
            (uniqueDiffOn_Ici 0 t ht.1)).symm
        have hpath_x : HasDerivAt (fun s : ℝ => (y + s • c, t)) (c, (0 : ℝ)) (0 : ℝ) :=
          (ray_deriv y c 0).prodMk (hasDerivAt_const (0 : ℝ) t)
        have hD_x : HasFDerivWithinAt (↿v) D (univ ×ˢ Ici 0) ((fun s : ℝ => (y + s • c, t)) (0 : ℝ)) := by
          simpa using hD
        have hcomp_x : HasDerivAt (fun s : ℝ => v (y + s • c) t) (D (c, 0)) (0 : ℝ) := by
          have h1 := HasFDerivWithinAt.comp_hasDerivWithinAt (0 : ℝ)
            (f := fun s : ℝ => (y + s • c, t)) hD_x (hpath_x.hasDerivWithinAt (s := univ))
            (fun _ _ => ⟨mem_univ _, ht.1⟩)
          exact hasDerivWithinAt_univ.mp h1
        have hcomp_x2 : HasDerivAt (fun s : ℝ => v (y + s • c) t) (fderiv ℝ (v · t) y c) 0 := by
          have hvd : Differentiable ℝ (v · t) := (slice_x hsol.2.2.2.1 ht).differentiable (by simp)
          have h0 : HasFDerivAt (v · t) (fderiv ℝ (v · t) y) (y + (0 : ℝ) • c) := by
            simpa using (hvd y).hasFDerivAt
          exact h0.comp_hasDerivAt 0 (ray_deriv y c 0)
        have hDc0 : D (c, 0) = fderiv ℝ (v · t) y c := hcomp_x.unique hcomp_x2
        have hsplit : (c, (1 : ℝ)) = ((0 : ℝ³), (1 : ℝ)) + (c, (0 : ℝ)) := by ext <;> simp
        rw [hdw_eq, hsplit, map_add, hD01, hDc0]
      rw [hdt_w, hfd_w, hlap_w, hgrad_q]
      dsimp only [w]
      rw [map_sub]
      have hns := hsol.1 y t ht
      change derivWithin (v y ·) (Ici 0) t + fderiv ℝ (v · t) y c +
          (fderiv ℝ (v · t) y (v y t) - fderiv ℝ (v · t) y c) =
        Δ (v · t) y - gradient (p · t) y
      rw [← hns]; abel
    · intro x t ht
      unfold divergence
      change (LinearMap.trace ℝ ℝ³) (fderiv ℝ (fun z => v (z + t • c) t - c) x : ℝ³ →ₗ[ℝ] ℝ³) = 0
      rw [fderiv_sub_const c, fderiv_comp_add_right (𝕜 := ℝ) (f := fun z => v z t) (t • c)]
      exact hsol.2.1 (x + t • c) t ht
    · intro x; dsimp only [w]; rw [zero_smul, add_zero, hsol.2.2.1 x, sub_self]
    · intro t ht x i
      dsimp only [w]
      rw [show x + EuclideanSpace.single i 1 + t • c = (x + t • c) + EuclideanSpace.single i 1 by abel]
      have hv_p : v ((x + t • c) + EuclideanSpace.single i 1) t = v (x + t • c) t :=
        hsol.2.2.2.2.2.1 t ht (x + t • c) i
      rw [hv_p]
    · intro t ht x i
      dsimp only [q]
      rw [show x + EuclideanSpace.single i 1 + t • c = (x + t • c) + EuclideanSpace.single i 1 by abel]
      exact hsol.2.2.2.2.2.2 t ht (x + t • c) i
  have hw0 := zero_data_solution_eq_zero hw_sol
  intro x t ht
  have h0 := hw0 (x - t • c) t ht
  dsimp only [w] at h0
  rw [sub_add_cancel] at h0
  exact sub_eq_zero.mp h0

private lemma exists_d4c2_chamber (w : ℝ³) :
    ∃ (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ) (hε : ∀ i, ε i * ε i = 1),
      σ 2 = 2 ∧
      0 ≤ (b3LinearEquiv σ ε hε w) 2 ∧ 0 ≤ (b3LinearEquiv σ ε hε w) 1 ∧
      (b3LinearEquiv σ ε hε w) 1 ≤ (b3LinearEquiv σ ε hε w) 0 := by
  let σ : Equiv.Perm (Fin 3) := if |w 1| ≤ |w 0| then Equiv.refl _ else Equiv.swap 0 1
  have hσ2 : σ 2 = 2 := by dsimp only [σ]; split_ifs <;> decide
  have h10 : |w (σ 1)| ≤ |w (σ 0)| := by
    dsimp only [σ]
    split_ifs with h
    · exact h
    · push Not at h; simp [h.le]
  let ε : Fin 3 → ℝ := fun i => if 0 ≤ w (σ i) then 1 else -1
  have hε : ∀ i, ε i * ε i = 1 := fun i => by dsimp only [ε]; split_ifs <;> norm_num
  have hval : ∀ i, (b3LinearEquiv σ ε hε w) i = |w (σ i)| := fun i => by
    rw [b3LinearEquiv_apply]
    dsimp only [ε]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · push Not at h; rw [neg_one_mul, abs_of_neg h]
  refine ⟨σ, ε, hε, hσ2, ?_, ?_, ?_⟩
  · rw [hval 2]; exact abs_nonneg _
  · rw [hval 1]; exact abs_nonneg _
  · rw [hval 1, hval 0]; exact h10

private lemma normalize_d4c2_pressure0
    {u₀ : ℝ³ → ℝ³} (hu₀ : InitialVelocityConditionPeriodic u₀) (hnc : ∃ x : ℝ³, u₀ x ≠ u₀ 0)
    {T : ℝ} {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    (hsol : (∀ x : ℝ³, ∀ t ∈ Ico 0 T,
        derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
      (∀ x : ℝ³, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x : ℝ³, v x 0 = u₀ x) ∧
      ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧ (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t)))
    (hnondec : ¬ ∃ t₀ : ℝ, t₀ ∈ Ico 0 T ∧ ∀ x : ℝ³, ∀ t ∈ Ico t₀ T, ‖v x t‖ ≤ ‖v x t₀‖)
    (hnonconst : ¬ ∀ t ∈ Ico 0 T, ∀ x : ℝ³, v x t = v 0 t)
    (hnon2d : ¬ ∀ t ∈ Ico 0 T, ∀ x : ℝ³, ∀ s : ℝ,
      v (x + s • EuclideanSpace.single (2 : Fin 3) 1) t = v x t)
    (hgrad_nd : ∀ a : ℝ³, a ≠ 0 → ∃ x : ℝ³, ∃ t ∈ Ico 0 T, ⟪a, gradient (p · t) x⟫_ℝ ≠ 0) :
    ∃ (u₂ : ℝ³ → ℝ³) (v₂ : ℝ³ → ℝ → ℝ³) (p₂ : ℝ³ → ℝ → ℝ),
      ‖u₂ 0‖ = ‖u₀ 0‖ ∧ InitialVelocityConditionPeriodic u₂ ∧
      (0 ≤ u₂ 0 2 ∧ 0 ≤ u₂ 0 1 ∧ u₂ 0 1 ≤ u₂ 0 0) ∧ (∃ x : ℝ³, u₂ x ≠ u₂ 0) ∧
      (∀ t ∈ Ico 0 T, p₂ 0 t = 0) ∧
      ((∀ x : ℝ³, ∀ t ∈ Ico 0 T,
          derivWithin (v₂ x ·) (Ici 0) t + fderiv ℝ (v₂ · t) x (v₂ x t) =
            Δ (v₂ · t) x - gradient (p₂ · t) x) ∧
        (∀ x : ℝ³, ∀ t ∈ Ico 0 T, ∇⬝ (v₂ · t) x = 0) ∧ (∀ x : ℝ³, v₂ x 0 = u₂ x) ∧
        ContDiffOn ℝ ∞ (↿v₂) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p₂) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v₂ · t)) ∧ (∀ t ∈ Ico 0 T, IsOnePeriodic (p₂ · t))) ∧
      (¬ ∃ t₀ : ℝ, t₀ ∈ Ico 0 T ∧ ∀ x : ℝ³, ∀ t ∈ Ico t₀ T, ‖v₂ x t‖ ≤ ‖v₂ x t₀‖) ∧
      (¬ ∀ t ∈ Ico 0 T, ∀ x : ℝ³, v₂ x t = v₂ 0 t) ∧
      (¬ ∀ t ∈ Ico 0 T, ∀ x : ℝ³, ∀ s : ℝ,
        v₂ (x + s • EuclideanSpace.single (2 : Fin 3) 1) t = v₂ x t) ∧
      (∀ a : ℝ³, a ≠ 0 → ∃ x : ℝ³, ∃ t ∈ Ico 0 T, ⟪a, gradient (p₂ · t) x⟫_ℝ ≠ 0) ∧
      (∀ M : ℝ, (∀ x : ℝ³, ∀ t ∈ Ico 0 T, ‖v₂ x t‖ ≤ M) →
        ∀ x : ℝ³, ∀ t ∈ Ico 0 T, ‖v x t‖ ≤ M) := by
  obtain ⟨σ, ε, hε, hσ2, hnn2, hnn1, h10⟩ := exists_d4c2_chamber (u₀ 0)
  let L : ℝ³ ≃ₗᵢ[ℝ] ℝ³ := b3LinearEquiv σ ε hε
  let u₂ : ℝ³ → ℝ³ := fun y => L (u₀ (L.symm y))
  let v₂ : ℝ³ → ℝ → ℝ³ := fun y t => L (v (L.symm y) t)
  let p₂ : ℝ³ → ℝ → ℝ := fun y t => p (L.symm y) t - p 0 t
  have hu₂ : InitialVelocityConditionPeriodic u₂ :=
    { div_free := fun y => by
        have hd : Differentiable ℝ u₀ := hu₀.smooth.differentiable (by simp)
        rw [divergence_conj_isometry L hd y, hu₀.div_free (L.symm y)]
      smooth := L.toContinuousLinearMap.contDiff.comp (hu₀.smooth.comp L.symm.toContinuousLinearMap.contDiff)
      isOnePeriodic := fun y i => by
        dsimp only [u₂]; exact congrArg L (isOnePeriodic_comp_b3_symm σ ε hε hu₀.isOnePeriodic y i) }
  have hu₂_0 : u₂ 0 = L (u₀ 0) := by dsimp only [u₂]; rw [map_zero]
  have hv_slice : ∀ t ∈ Ico 0 T, ContDiff ℝ ∞ (v · t) := fun t ht => slice_x hsol.2.2.2.1 ht
  have hp_slice : ∀ t ∈ Ico 0 T, ContDiff ℝ ∞ (p · t) := fun t ht => slice_x hsol.2.2.2.2.1 ht
  have hgrad_p2 : ∀ y, ∀ t ∈ Ico 0 T, gradient (p₂ · t) y = L (gradient (p · t) (L.symm y)) := by
    intro y t ht
    have hsub : gradient (p₂ · t) y = gradient (fun z => p (L.symm z) t) y := by
      unfold gradient; exact congrArg (toDual ℝ ℝ³).symm (fderiv_sub_const (p 0 t))
    rw [hsub, gradient_comp_isometry L ((hp_slice t ht).differentiable (by simp)) y]
  refine ⟨u₂, v₂, p₂, ?_, hu₂, ?_, ?_, fun t _ => by dsimp only [p₂]; rw [map_zero, sub_self],
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu₂_0, L.norm_map]
  · rw [hu₂_0]; exact ⟨hnn2, hnn1, h10⟩
  · obtain ⟨x₀, hx₀⟩ := hnc
    refine ⟨L x₀, fun heq => hx₀ ?_⟩
    dsimp only [u₂] at heq
    rw [L.symm_apply_apply, map_zero] at heq
    exact L.injective heq
  · intro y t ht
    have hv_diff : Differentiable ℝ (v · t) := (hv_slice t ht).differentiable (by simp)
    have hdt : derivWithin (fun s => v₂ y s) (Ici 0) t =
        L (derivWithin (fun s => v (L.symm y) s) (Ici 0) t) := by
      have hcomp : ContDiffOn ℝ ∞ (fun s => v (L.symm y) s) (Ico 0 T) :=
        hsol.2.2.2.1.comp ((contDiff_const.prodMk contDiff_id).contDiffOn (s := Ico 0 T))
          fun s hs => ⟨mem_univ _, hs⟩
      have hnhds : Ico 0 T ∈ 𝓝[Ici 0] t :=
        Filter.mem_of_superset
          (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds ht.2)))
          fun s hs => ⟨hs.1, hs.2⟩
      have hdiff1 : DifferentiableWithinAt ℝ (fun s => v (L.symm y) s) (Ici 0) t :=
        ((hcomp t ht).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin hnhds
      have hlin := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hdiff1.hasDerivWithinAt
      change derivWithin (L.toContinuousLinearMap ∘ fun s => v (L.symm y) s) (Ici 0) t = _
      exact hlin.derivWithin (uniqueDiffOn_Ici 0 t ht.1)
    have hadv : fderiv ℝ (v₂ · t) y (v₂ y t) = L (fderiv ℝ (v · t) (L.symm y) (v (L.symm y) t)) := by
      change fderiv ℝ (fun z => L (v (L.symm z) t)) y (L (v (L.symm y) t)) = _
      rw [fderiv_conj_isometry L hv_diff y]
      change L (fderiv ℝ (v · t) (L.symm y) (L.symm (L (v (L.symm y) t)))) = _
      rw [L.symm_apply_apply]
    have hlap : Δ (v₂ · t) y = L (Δ (v · t) (L.symm y)) := laplacian_conj_isometry L (hv_slice t ht) y
    rw [hdt, hadv, hlap, hgrad_p2 y t ht, ← map_add, ← map_sub, hsol.1 (L.symm y) t ht]
  · intro y t ht
    rw [divergence_conj_isometry L ((hv_slice t ht).differentiable (by simp)) y, hsol.2.1 (L.symm y) t ht]
  · intro y; dsimp only [v₂, u₂]; rw [hsol.2.2.1]
  · have hmap : ContDiffOn ℝ ∞ (fun q : ℝ³ × ℝ => (L.symm q.1, q.2)) (univ ×ˢ Ico 0 T) :=
      ((L.symm.toContinuousLinearMap.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    exact L.toContinuousLinearMap.contDiff.comp_contDiffOn
      (hsol.2.2.2.1.comp hmap fun q hq => ⟨mem_univ _, hq.2⟩)
  · have hmap1 : ContDiffOn ℝ ∞ (fun q : ℝ³ × ℝ => (L.symm q.1, q.2)) (univ ×ˢ Ico 0 T) :=
      ((L.symm.toContinuousLinearMap.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    have hmap0 : ContDiffOn ℝ ∞ (fun q : ℝ³ × ℝ => ((0 : ℝ³), q.2)) (univ ×ˢ Ico 0 T) :=
      (contDiff_const.prodMk contDiff_snd).contDiffOn
    exact (hsol.2.2.2.2.1.comp hmap1 fun q hq => ⟨mem_univ _, hq.2⟩).sub
      (hsol.2.2.2.2.1.comp hmap0 fun q hq => ⟨mem_univ _, hq.2⟩)
  · intro t ht y i
    exact congrArg L (isOnePeriodic_comp_b3_symm σ ε hε (hsol.2.2.2.2.2.1 t ht) y i)
  · intro t ht y i
    dsimp only [p₂]
    have h := isOnePeriodic_comp_b3_symm σ ε hε (hsol.2.2.2.2.2.2 t ht) y i
    dsimp only at h
    rw [h]
  · rintro ⟨t₀, ht₀, hle⟩
    apply hnondec
    refine ⟨t₀, ht₀, fun x t ht => ?_⟩
    have h := hle (L x) t ht
    dsimp only [v₂] at h
    rwa [L.norm_map, L.norm_map, L.symm_apply_apply] at h
  · intro hconst
    apply hnonconst
    intro t ht x
    have h := hconst t ht (L x)
    dsimp only [v₂] at h
    rw [L.symm_apply_apply, map_zero] at h
    exact L.injective h
  · intro h2d
    apply hnon2d
    intro t ht x s
    have h := h2d t ht (L x) (ε 2 * s)
    dsimp only [v₂] at h
    have harg : L.symm (L x + (ε 2 * s) • EuclideanSpace.single (2 : Fin 3) 1) =
        x + s • EuclideanSpace.single (2 : Fin 3) 1 := by
      rw [map_add, map_smul, L.symm_apply_apply]
      change x + (ε 2 * s) • L.symm (eVec 2) = x + s • eVec 2
      rw [b3LinearEquiv_symm_single σ ε hε 2, hσ2, smul_smul,
        show (ε 2 * s) * ε 2 = (ε 2 * ε 2) * s by ring, hε 2, one_mul]
    rw [harg, L.symm_apply_apply] at h
    exact L.injective h
  · intro a ha
    have ha' : L.symm a ≠ 0 := fun h0 => ha (by simpa using congrArg L h0)
    obtain ⟨x, t, ht, hne⟩ := hgrad_nd (L.symm a) ha'
    refine ⟨L x, t, ht, ?_⟩
    rw [hgrad_p2 (L x) t ht, L.symm_apply_apply]
    rwa [← L.symm.inner_map_map a (L (gradient (p · t) x)), L.symm_apply_apply]
  · intro M hM x t ht
    have h := hM (L x) t ht
    dsimp only [v₂] at h
    rwa [L.norm_map, L.symm_apply_apply] at h

/-- Short-horizon (`0 < T ≤ 1`) periodic 3D Navier-Stokes sup-norm regularity for non-constant
`D₄ × C₂`-normalized data (`‖u₀ 0‖ ≤ 1`, `0 ≤ u₀ 0 2`, `0 ≤ u₀ 0 1 ≤ u₀ 0 0`) and origin-pinned
pressure (`p 0 t = 0`). -/
def H1 : Prop :=
  ∀ (u₀ : ℝ³ → ℝ³), ‖u₀ 0‖ ≤ 1 → InitialVelocityConditionPeriodic u₀ →
    0 ≤ u₀ 0 2 ∧ 0 ≤ u₀ 0 1 ∧ u₀ 0 1 ≤ u₀ 0 0 → (∃ x : ℝ³, u₀ x ≠ u₀ 0) →
    ∀ T > (0 : ℝ), T ≤ 1 → ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x : ℝ³, ∀ t ∈ Ico 0 T,
          derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
            Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x : ℝ³, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x : ℝ³, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧ (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
      (∀ t ∈ Ico 0 T, p 0 t = 0) →
      (¬ ∃ t₀ : ℝ, t₀ ∈ Ico 0 T ∧ ∀ x : ℝ³, ∀ t ∈ Ico t₀ T, ‖v x t‖ ≤ ‖v x t₀‖) →
      (¬ ∀ t ∈ Ico 0 T, ∀ x : ℝ³, v x t = v 0 t) →
      (¬ ∀ t ∈ Ico 0 T, ∀ x : ℝ³, ∀ s : ℝ,
        v (x + s • EuclideanSpace.single (2 : Fin 3) 1) t = v x t) →
      (∀ a : ℝ³, a ≠ 0 → ∃ x : ℝ³, ∃ t ∈ Ico 0 T, ⟪a, gradient (p · t) x⟫_ℝ ≠ 0) →
      ∃ M : ℝ, ∀ x : ℝ³, ∀ t ∈ Ico 0 T, ‖v x t‖ ≤ M

/-- Long-horizon (`1 < T`) periodic 3D Navier-Stokes sup-norm regularity for non-constant
`D₄ × C₂`-normalized data (`‖u₀ 0‖ ≤ 1`, `0 ≤ u₀ 0 2`, `0 ≤ u₀ 0 1 ≤ u₀ 0 0`) and origin-pinned
pressure (`p 0 t = 0`). -/
def H2 : Prop :=
  ∀ (u₀ : ℝ³ → ℝ³), ‖u₀ 0‖ ≤ 1 → InitialVelocityConditionPeriodic u₀ →
    0 ≤ u₀ 0 2 ∧ 0 ≤ u₀ 0 1 ∧ u₀ 0 1 ≤ u₀ 0 0 → (∃ x : ℝ³, u₀ x ≠ u₀ 0) →
    ∀ T > (0 : ℝ), 1 < T → ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x : ℝ³, ∀ t ∈ Ico 0 T,
          derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
            Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x : ℝ³, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x : ℝ³, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧ (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
      (∀ t ∈ Ico 0 T, p 0 t = 0) →
      (¬ ∃ t₀ : ℝ, t₀ ∈ Ico 0 T ∧ ∀ x : ℝ³, ∀ t ∈ Ico t₀ T, ‖v x t‖ ≤ ‖v x t₀‖) →
      (¬ ∀ t ∈ Ico 0 T, ∀ x : ℝ³, v x t = v 0 t) →
      (¬ ∀ t ∈ Ico 0 T, ∀ x : ℝ³, ∀ s : ℝ,
        v (x + s • EuclideanSpace.single (2 : Fin 3) 1) t = v x t) →
      (∀ a : ℝ³, a ≠ 0 → ∃ x : ℝ³, ∃ t ∈ Ico 0 T, ⟪a, gradient (p · t) x⟫_ℝ ≠ 0) →
      ∃ M : ℝ, ∀ x : ℝ³, ∀ t ∈ Ico 0 T, ‖v x t‖ ≤ M

/-- Main reduction theorem: discharges spatially constant initial data unconditionally via Galilean
boost + periodic kinetic energy monotonicity, normalizes non-constant data via `D₄ × C₂`
axis-preserving symmetry + pressure pinning, and splits on `T ≤ 1` (`H1`) vs `1 < T` (`H2`). -/
theorem main : H1 → H2 →
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h₁ h₂ u₀ hnorm hu₀ T hT v p hsol hnondec hnonconst hnon2d hgrad_nd
  by_cases hconst : ∀ x : ℝ³, u₀ x = u₀ 0
  · have hvc : ∀ x : ℝ³, ∀ t ∈ Ico 0 T, v x t = u₀ 0 :=
      const_data_solution_eq_const
        ⟨hsol.1, hsol.2.1, fun x => (hsol.2.2.1 x).trans (hconst x), hsol.2.2.2⟩
    exact ⟨‖u₀ 0‖, fun x t ht => by rw [hvc x t ht]⟩
  · push Not at hconst
    obtain ⟨u₂, v₂, p₂, hnorm₂, hu₂, hch₂, hnc₂, hp₂0, hsol₂, hnd₂, hnc_v₂, h2d₂, hgr₂, hpull⟩ :=
      normalize_d4c2_pressure0 hu₀ hconst hsol hnondec hnonconst hnon2d hgrad_nd
    have hnorm₂_le : ‖u₂ 0‖ ≤ 1 := by rw [hnorm₂]; exact hnorm
    by_cases hT1 : T ≤ 1
    · obtain ⟨M, hM⟩ := h₁ u₂ hnorm₂_le hu₂ hch₂ hnc₂ T hT hT1 v₂ p₂ hsol₂ hp₂0 hnd₂ hnc_v₂ h2d₂ hgr₂
      exact ⟨M, hpull M hM⟩
    · push Not at hT1
      obtain ⟨M, hM⟩ := h₂ u₂ hnorm₂_le hu₂ hch₂ hnc₂ T hT hT1 v₂ p₂ hsol₂ hp₂0 hnd₂ hnc_v₂ h2d₂ hgr₂
      exact ⟨M, hpull M hM⟩

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1_H2_R1_H2_R1_H1_R1
