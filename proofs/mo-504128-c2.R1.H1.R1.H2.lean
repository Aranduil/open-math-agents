import OMAReductions.R_mo_504128_c2_R1_H1_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

/-!
# A holomorphic logarithm on a right half-plane

The Cayley map reduces the choice of branch to a disk. The disk argument
uses the primitive of the logarithmic derivative as in GLN's
Reciprocity.FontaineMazur.WeilPairing.Zeta.Hadamard.exists_log.
-/

noncomputable section
namespace GreenBranch
open Complex Set Metric

theorem diskLog {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hne : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0) :
    ∃ h, DifferentiableOn ℂ h (ball 0 1) ∧ EqOn (exp ∘ h) g (ball 0 1) := by
  obtain ⟨p,hp⟩ := ((hg.deriv isOpen_ball).div hg hne).isExactOn_ball
  have hd : DifferentiableOn ℂ p (ball 0 1) := fun z hz =>
    (hp z hz).differentiableAt.differentiableWithinAt
  obtain ⟨c,hc,he⟩ := (logDeriv_eqOn_iff hg hd.cexp isOpen_ball
    (convex_ball _ _).isPreconnected (fun _ _ => exp_ne_zero _) hne).mp
    fun z hz => by simp [logDeriv_apply, (hp z hz).cexp.deriv]
  exact ⟨fun z => log c + p z, hd.const_add _, fun z hz => by simp [he hz, exp_add, exp_log hc]⟩

def half (b : ℝ) := {s : ℂ | b < s.re}

private theorem cayley {w : ℂ} (hw : 0 < w.re) :
    (w - 1) / (w + 1) ∈ ball (0 : ℂ) 1 := by
  have hw1 : w + 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [add_re, one_re, zero_re] at hh
    linarith
  rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.mpr hw1)]
  have h : ‖w - 1‖ ^ 2 < ‖w + 1‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    simp only [normSq_apply, add_re, add_im, sub_re, sub_im, one_re, one_im]
    linarith
  nlinarith [norm_nonneg (w-1), norm_nonneg (w+1)]

private theorem inverseCayley {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    0 < ((1 + u)/(1 - u)).re := by
  have hn := mem_ball_zero_iff.mp hu
  have he : 1 - u ≠ 0 := sub_ne_zero.mpr (by intro h; rw [← h, norm_one] at hn; exact lt_irrefl _ hn)
  have hh : normSq u < 1 := by
    rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg u]
  rw [div_re, ← add_div]
  apply div_pos _ (normSq_pos.mpr he)
  simp only [normSq_apply, add_re, add_im, sub_re, sub_im, one_re, one_im] at hh ⊢
  linarith

theorem halfLog (b : ℝ) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (half b))
    (hne : ∀ z ∈ half b, g z ≠ 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (half b) ∧ EqOn (exp ∘ h) g (half b) := by
  let φ : ℂ → ℂ := fun z => (z - b - 1)/(z - b + 1)
  let ψ : ℂ → ℂ := fun u => b + (1 + u)/(1 - u)
  have hw (z : ℂ) (hz : z ∈ half b) : 0 < (z - b).re := by
    rw [sub_re, ofReal_re]
    exact sub_pos.mpr hz
  have hw1 (z : ℂ) (hz : z ∈ half b) : z - b + 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    rw [add_re, one_re, zero_re] at hh
    linarith [hw z hz]
  have hφ : MapsTo φ (half b) (ball 0 1) := fun z hz => cayley (hw z hz)
  have hψ : MapsTo ψ (ball 0 1) (half b) := by
    intro u hu
    change b < (ψ u).re
    simp only [ψ, add_re, ofReal_re]
    exact lt_add_of_pos_right _ (inverseCayley hu)
  have dφ : DifferentiableOn ℂ φ (half b) := by
    refine DifferentiableOn.div ?_ ?_ hw1 <;> fun_prop
  have dψ : DifferentiableOn ℂ ψ (ball 0 1) := by
    have nz : ∀ u ∈ ball (0 : ℂ) 1, 1 - u ≠ 0 := by
      intro u hu
      apply sub_ne_zero.mpr
      rintro rfl
      simp at hu
    apply DifferentiableOn.add (by fun_prop)
    exact DifferentiableOn.div (by fun_prop) (by fun_prop) nz
  obtain ⟨l,dl,hl⟩ := diskLog (hg.comp dψ hψ) (fun u hu => hne _ (hψ hu))
  refine ⟨l ∘ φ,dl.comp dφ hφ, fun z hz => ?_⟩
  have e : ψ (φ z) = z := by
    dsimp [ψ,φ]
    have h := hw1 z hz
    have hn : 1 - (z - b - 1)/(z - b + 1) ≠ 0 := by
      have hn := mem_ball_zero_iff.mp (hφ hz)
      apply sub_ne_zero.mpr
      intro hzero
      change 1 = φ z at hzero
      rw [← hzero, norm_one] at hn
      exact lt_irrefl _ hn
    field_simp
    ring
  exact (hl (hφ hz)).trans (congrArg g e)


end GreenBranch
end

/-!
# A uniform growth bound for a nonprincipal Dirichlet L-function

We continue the integral of the bounded step function from Re(s)>1.
The estimate is uniform in the modulus and does not use primitivity.
-/

noncomputable section
namespace GreenAnalytic
open Finset MeasureTheory Filter Topology Asymptotics Complex DirichletCharacter

variable {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}

theorem complete_period (hn : χ ≠ 1) : ∑ k ∈ range D, χ k = 0 := by
  rw [← MulChar.sum_eq_zero_of_ne_one hn]
  apply sum_nbij' (fun k : ℕ => (k : ZMod D)) ZMod.val
  · simp
  · exact fun k _ => mem_range.mpr k.val_lt
  · exact fun _ h => ZMod.val_natCast_of_lt (mem_range.mp h)
  · exact fun k _ => ZMod.natCast_zmod_val k
  · exact fun _ _ => rfl

theorem period_bound (hn : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ range n, χ k‖ ≤ D := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ D
    · refine (norm_sum_le _ _).trans ?_
      apply (sum_le_sum (g := fun _ => (1 : ℝ)) (fun (k : ℕ) _ => χ.norm_le_one (k : ZMod D))).trans
      simpa using h
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
      rw [sum_range_add,complete_period hn,zero_add]
      simp only [Nat.cast_add, ZMod.natCast_self, zero_add]
      exact ih t (by have := NeZero.pos D; omega)

theorem partial_bound (hn : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ Icc 1 n, χ k‖ ≤ D := by
  have hD : D ≠ 1 := by
    rintro rfl
    apply hn
    ext x
    rw [Subsingleton.elim x 1,Units.val_one,map_one,map_one]
  let : Nontrivial (ZMod D) := ZMod.nontrivial_iff.mpr hD
  have h := period_bound hn (n+1)
  rw [Nat.range_eq_Icc_zero_sub_one _ (by omega), Nat.add_sub_cancel,
    ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _), Nat.cast_zero, χ.map_zero, zero_add] at h
  exact h

def steps (χ : DirichletCharacter ℂ D) (x : ℝ) : ℂ := ∑ k ∈ Icc 1 ⌊x⌋₊, χ k

theorem steps_bound (hn : χ ≠ 1) (x : ℝ) : ‖steps χ x‖ ≤ D := partial_bound hn _

omit [NeZero D] in
theorem steps_zero (χ : DirichletCharacter ℂ D) {x : ℝ} (hx : x < 1) : steps χ x = 0 := by
  simp [steps,Nat.floor_eq_zero.mpr hx]

omit [NeZero D] in
lemma mellin_steps (χ : DirichletCharacter ℂ D) (s : ℂ) :
    mellin (steps χ) (-s) = ∫ t in Set.Ioi (1 : ℝ), steps χ t * t ^ (-(s+1)) := by
  unfold mellin
  simp only [smul_eq_mul, show -s - 1 = -(s+1) by ring]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
    rw [steps_zero χ (show t < 1 from (le_of_not_gt ht).trans_lt zero_lt_one),mul_zero]),
    ← integral_Ici_eq_integral_Ioi,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
      rw [steps_zero χ (not_le.mp ht),zero_mul])]
  exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _)

lemma reg_steps (hn : χ ≠ 1) {w : ℂ} (hw : w.re < 0) :
    DifferentiableAt ℂ (mellin (steps χ)) w := by
  have hm : Measurable (steps χ) :=
    (measurable_of_countable (fun n : ℕ => ∑ k ∈ Icc 1 n, χ k)).comp measurable_id.nat_floor
  have hloc : LocallyIntegrable (steps χ) := by
    refine (continuous_const (y := (D : ℝ))).locallyIntegrable.mono hm.aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => (steps_bound hn x).trans (by simp)
  apply mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := w.re - 1)
    (hloc.locallyIntegrableOn _) _ hw _ (by linarith)
  · refine isBigO_iff.mpr ⟨D, Eventually.of_forall fun x => ?_⟩
    simpa using steps_bound hn x
  · refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x hx
    rw [steps_zero χ (show x < 1 from hx),norm_zero,one_mul]
    exact norm_nonneg _

/-- The integral representation on the full open right half-plane. -/
theorem integral_formula (hn : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    LFunction χ s = s * ∫ t in Set.Ioi (1 : ℝ), steps χ t * t ^ (-(s+1)) := by
  rw [← mellin_steps]
  have op : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have dm : DifferentiableOn ℂ (fun z : ℂ => z * mellin (steps χ) (-z)) {z : ℂ | 0 < z.re} := by
    intro z hz
    have gd := reg_steps hn (show (-z).re < 0 by rw [neg_re]; exact neg_neg_of_pos hz)
    exact (differentiableAt_id.mul (gd.comp z differentiableAt_id.neg)).differentiableWithinAt
  have eq := ((differentiable_LFunction hn).differentiableOn.analyticOnNhd op).eqOn_of_preconnected_of_eventuallyEq
    (dm.analyticOnNhd op) (convex_halfSpace_re_gt 0).isPreconnected
    (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by simp)
  refine eq ?_ hs
  filter_upwards [continuous_re.continuousAt (x := (2 : ℂ))
    (lt_mem_nhds (show 1 < (2:ℂ).re by norm_num))] with w hw
  have hw' : 1 < w.re := hw
  have hu : (fun n : ℕ => ∑ k ∈ Icc 1 n, χ k) =O[atTop] (fun n => (n : ℝ) ^ (0 : ℝ)) := by
    refine isBigO_iff.mpr ⟨D, Eventually.of_forall fun n => ?_⟩
    simpa using partial_bound hn n
  rw [LFunction_eq_LSeries χ hw',
    LSeries_eq_mul_integral _ le_rfl (zero_lt_one.trans hw')
      (LSeriesSummable_of_one_lt_re χ hw') hu, mellin_steps]
  rfl

theorem grow (hn : χ ≠ 1) {s : ℂ} (hs : 1/2 ≤ s.re) :
    ‖LFunction χ s‖ ≤ ‖s‖ * (D * 2 : ℝ) := by
  have hsp : 0 < s.re := by linarith
  rw [integral_formula hn hsp,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have he : -(s + 1).re < -1 := by rw [add_re, one_re]; linarith
  have h := integrableOn_Ioi_rpow_of_lt he (show (0:ℝ) < 1 by norm_num)
  apply le_trans (norm_integral_le_of_norm_le (h.const_mul (D : ℝ)) _)
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt he zero_lt_one, Real.one_rpow,add_re,one_re]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [show -(s.re+1)+1 = -s.re by ring, neg_div_neg_eq]
    exact (div_le_iff₀ hsp).mpr (by linarith)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [norm_mul,norm_cpow_eq_rpow_re_of_pos ht0,neg_re]
    exact mul_le_mul_of_nonneg_right (steps_bound hn t) (by positivity)

end GreenAnalytic
end

/-! # A uniform lower bound to start a logarithm at real part three -/

namespace GreenAnalytic
open Finset MeasureTheory Filter Topology Asymptotics Complex DirichletCharacter
variable {D : ℕ} [NeZero D] (χ : DirichletCharacter ℂ D)

omit [NeZero D] in
private lemma small_term {s : ℂ} (hs : s.re = 3) {n : ℕ} (hn : 1 ≤ n) :
    ‖LSeries.term (fun j => χ j) s (n+1)‖ ≤ 1/(2*(n:ℝ)) - 1/(2*((n:ℝ)+1)) := by
  have h : (n : ℝ) ≥ 1 := by exact_mod_cast hn
  have h' : 0 < (n : ℝ) := by linarith
  rw [LSeries.norm_term_eq, if_neg (by omega), hs, Nat.cast_add,Nat.cast_one]
  have ep : ((n : ℝ)+1) ^ (3 : ℝ) = ((n : ℝ)+1) ^ (3 : ℕ) := by norm_cast
  rw [Nat.cast_add, Nat.cast_one, ep]
  apply le_trans (div_le_div_of_nonneg_right (χ.norm_le_one ((n:ZMod D)+1)) (by positivity))
  field_simp
  nlinarith

omit [NeZero D] in
private lemma right_sum {s : ℂ} (hs : s.re = 3) (n : ℕ) :
    ‖(∑ j ∈ range (n+2), LSeries.term (fun k => χ k) s j) - 1‖ ≤
      1/2 - 1/(2*((n:ℝ)+1)) := by
  induction n with
  | zero =>
    norm_num [sum_range_succ, LSeries.term_def]
  | succ n ih =>
    rw [show n+1+2=n+2+1 by omega,sum_range_succ,add_sub_right_comm]
    apply le_trans (norm_add_le _ _)
    have he := small_term χ hs (show 1 ≤ n+1 by omega)
    change ‖LSeries.term (fun j => χ j) s (n+2)‖ ≤ _ at he
    rw [Nat.cast_add, Nat.cast_one] at he ⊢
    linarith

theorem right_lower {s : ℂ} (hs : s.re = 3) : 1/2 ≤ ‖LFunction χ s‖ := by
  have hr : 1 < s.re := by linarith
  have ht : HasSum (LSeries.term (fun k => χ k) s) (LFunction χ s) := by
    rw [LFunction_eq_LSeries χ hr]
    exact (show Summable _ from LSeriesSummable_of_one_lt_re χ hr).hasSum
  have hm : ‖LFunction χ s - 1‖ ≤ 1/2 := by
    refine le_of_tendsto ((ht.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)).sub_const 1).norm ?_
    exact Eventually.of_forall fun n => (right_sum χ hs n).trans (sub_le_self _ (by positivity))
  have hd := norm_sub_norm_le (1 : ℂ) (LFunction χ s)
  rw [norm_sub_rev, norm_one] at hd
  linarith

end GreenAnalytic

/-!
# Borel–Carathéodory in a fixed vertical strip

Apply the disk bound at 3 + it and Cauchy's estimate on a circle of radius 1/32.
Only the zero exclusion for the open half-plane enters.
-/

noncomputable section
namespace GreenAnalytic
open Metric Complex DirichletCharacter GreenBranch Filter Topology

theorem interior_deriv {h : ℂ → ℂ} {c z : ℂ} {M : ℝ} (hp : 0 < M)
    (hd : DifferentiableOn ℂ h (ball c (5/2)))
    (hM : ∀ u ∈ ball c (5/2), (h u).re - (h c).re ≤ M)
    (hz : dist z c ≤ 39/16) : ‖deriv h z‖ ≤ 5120 * M := by
  let f : ℂ → ℂ := fun w => h w - h c
  have df : DifferentiableOn ℂ f (ball c (5/2)) := hd.sub_const _
  have hsub : closedBall z (1/32) ⊆ ball c (5/2) := closedBall_subset_ball' (by linarith)
  have db : DifferentiableOn ℂ (fun w : ℂ => f (c+w)) (ball (0 : ℂ) (5/2)) := by
    apply df.comp ((differentiable_const _).add differentiable_id).differentiableOn
    intro w hw
    simpa [mem_ball,dist_eq_norm] using hw
  have hreal : Set.MapsTo (fun w => f (c+w)) (ball 0 (5/2)) {u | u.re ≤ M} := by
    intro w hw
    exact hM _ (by simpa [mem_ball,dist_eq_norm] using hw)
  have hc : DiffContOnCl ℂ f (ball z (1/32)) := by
    apply DifferentiableOn.diffContOnCl
    exact df.mono ((closure_ball_subset_closedBall).trans hsub)
  have e : deriv f z = deriv h z := by
    have hdz := hd.differentiableAt (isOpen_ball.mem_nhds
      (hsub (mem_closedBall_self (by norm_num))))
    exact (hdz.hasDerivAt.sub_const (h c)).deriv
  rw [← e]
  have bnd (w : ℂ) (hw : w ∈ sphere z (1/32)) : ‖f w‖ ≤ 160*M := by
    have hu : ‖w - c‖ ≤ 79/32 := by
      rw [← dist_eq_norm]
      linarith [dist_triangle w z c, mem_sphere.mp hw]
    have wb : w-c ∈ ball (0:ℂ) (5/2) := mem_ball_zero_iff.mpr (by linarith)
    have hbc := borelCaratheodory_zero hp db hreal (by norm_num) wb
      (show f (c+0) = 0 by simp [f])
    rw [add_sub_cancel] at hbc
    apply hbc.trans
    apply (div_le_iff₀ (by linarith : 0 < (5:ℝ)/2 - ‖w-c‖)).mpr
    nlinarith
  apply (norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1/32) hc bnd).trans
  linarith

/-- Nonvanishing on the right of the critical line for all nonprincipal characters. -/
def ZeroFree : Prop :=
  ∀ {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}, χ ≠ 1 →
    ∀ s : ℂ, 1/2 < s.re → LFunction χ s ≠ 0

variable {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}

def height (D : ℕ) (t : ℝ) := Real.log (4 * D * (10 + |t|))

lemma height_pos (D : ℕ) [NeZero D] (t : ℝ) : 0 < height D t := by
  have he : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D from NeZero.one_le)
  exact Real.log_pos (by nlinarith [abs_nonneg t])

theorem logDeriv_bound (h : ZeroFree) (hn : χ ≠ 1) {s : ℂ}
    (hs : 9/16 ≤ s.re) (hs' : s.re ≤ 3) :
    ‖logDeriv (LFunction χ) s‖ ≤ 5120 * height D s.im := by
  let c : ℂ := ⟨3,s.im⟩
  have hc : c.re = 3 := rfl
  have ci : c.im = s.im := rfl
  have hz : dist s c ≤ 39/16 := by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [sub_re,sub_im,hc,ci, sub_self,abs_zero,abs_of_nonpos (by linarith : s.re - 3 ≤ 0)]
    linarith
  have op : IsOpen (half (1/2)) := isOpen_lt continuous_const continuous_re
  have hs0 : s ∈ half (1/2) := show 1/2 < s.re by linarith
  have hc0 : c ∈ half (1/2) := show 1/2 < c.re by linarith
  have hsub : ball c (5/2) ⊆ half (1/2) := by
    intro z hz'
    have hu := (abs_re_le_norm (z-c)).trans_lt (show ‖z-c‖ < 5/2 by
      rwa [← dist_eq_norm])
    rw [sub_re,hc] at hu
    exact show 1/2 < z.re by linarith [(abs_lt.mp hu).1]
  obtain ⟨g,dg,eg⟩ := halfLog (1/2) (differentiable_LFunction hn).differentiableOn (h hn)
  have elog (z : ℂ) (hu : z ∈ half (1/2)) : Real.exp (g z).re = ‖LFunction χ z‖ := by
    rw [← norm_exp]
    exact congrArg norm (eg hu)
  have hM (z : ℂ) (hzu : z ∈ ball c (5/2)) :
      (g z).re - (g c).re ≤ height D s.im := by
    have hz' : 1/2 < z.re := hsub hzu
    have hd : ‖z - c‖ < 5/2 := by rwa [← dist_eq_norm]
    have hnorm : ‖z‖ ≤ 10 + |s.im| := by
      have hu := Complex.norm_le_abs_re_add_abs_im c
      rw [hc,ci,abs_of_pos (by norm_num : (0:ℝ) < 3)] at hu
      linarith [norm_sub_norm_le z c]
    have hD : 0 < D := NeZero.pos D
    have hp : 0 < 4 * (D : ℝ) * (10 + |s.im|) := by positivity
    rw [← Real.exp_le_exp, Real.exp_sub, height, Real.exp_log hp, elog z hz', elog c hc0]
    have hlo := right_lower χ hc
    rw [div_le_iff₀ (by linarith : 0 < ‖LFunction χ c‖)]
    have hu := mul_le_mul_of_nonneg_left hlo hp.le
    have hu' := (grow hn hz'.le).trans (mul_le_mul_of_nonneg_right hnorm (by positivity))
    linarith
  have nz : LFunction χ s ≠ 0 := h hn s hs0
  have hder : deriv (LFunction χ) s = LFunction χ s * deriv g s := by
    have de := (dg.differentiableAt (op.mem_nhds hs0)).hasDerivAt.cexp
    have he : exp (g s) = LFunction χ s := eg hs0
    rw [he] at de
    exact (de.congr_of_eventuallyEq (by
      filter_upwards [op.mem_nhds hs0] with z hzs
      exact (eg hzs).symm)).deriv
  rw [logDeriv_apply,hder,mul_div_cancel_left₀ _ nz]
  exact interior_deriv (height_pos _ _) (dg.mono hsub) hM hz

end GreenAnalytic
end

/-! # The Mellin kernel of the triangular weight -/

noncomputable section
namespace GreenAnalytic
open Complex MeasureTheory Filter Topology Set

/-- Line parametrization. -/
def vert (σ t : ℝ) : ℂ := ↑σ + ↑t * I

@[simp] lemma vert_re (σ t : ℝ) : (vert σ t).re = σ := by simp [vert]
@[simp] lemma vert_im (σ t : ℝ) : (vert σ t).im = t := by simp [vert]

lemma cont_vert (σ : ℝ) : Continuous (vert σ) := by unfold vert; fun_prop

def kernel (s : ℂ) : ℂ := 1 / (s * (s + 1))

lemma pair_ne {s : ℂ} (hs : 0 < s.re) : s ≠ 0 ∧ s + 1 ≠ 0 := by
  constructor
  · exact ne_of_apply_ne Complex.re (by simpa using hs.ne')
  · apply ne_of_apply_ne Complex.re
    rw [add_re,one_re,zero_re]
    linarith

lemma diff_kernel {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ kernel s := by
  have h := pair_ne hs
  exact (differentiableAt_const _).div
    (differentiableAt_id.mul (differentiableAt_id.add_const _)) (mul_ne_zero h.1 h.2)

lemma norm_kernel {s : ℂ} (hs : 1/2 ≤ s.re) :
    ‖kernel s‖ ≤ 9 * (1 + |s.im|) ^ (-(2:ℝ)) := by
  have h : 1 + |s.im| ≤ 3 * ‖s‖ := by linarith [re_le_norm s,abs_im_le_norm s]
  have h' : 1 + |s.im| ≤ 3 * ‖s+1‖ := by
    have e := re_le_norm (s+1)
    have f := abs_im_le_norm (s+1)
    simp only [add_re,one_re,add_im,one_im,add_zero] at e f
    linarith
  have h0 := pair_ne (by linarith : 0 < s.re)
  have h1 := norm_pos_iff.mpr h0.1
  have h2 := norm_pos_iff.mpr h0.2
  rw [kernel,norm_div,norm_one,norm_mul,Real.rpow_neg (by positivity),Real.rpow_two,← div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul h h' (by positivity) (by positivity)]

def major (t : ℝ) : ℝ := (1 + |t|) ^ (-(3/2):ℝ)

lemma major_pos (t : ℝ) : 0 < major t := by unfold major; positivity

lemma major_int : Integrable major := by
  unfold major
  simpa only [Real.norm_eq_abs] using
    (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3/2) (by norm_num))

lemma kernel_major {s : ℂ} (hs : 1/2 ≤ s.re) : ‖kernel s‖ ≤ 9 * major s.im :=
  (norm_kernel hs).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg s.im]) (by norm_num)) (by norm_num))

lemma kernel_int {σ : ℝ} (hσ : 1/2 ≤ σ) : Integrable (fun t => kernel (vert σ t)) := by
  have hc : Continuous (fun t => kernel (vert σ t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (diff_kernel (show 0 < (vert σ t).re by rw [vert_re]; linarith)).continuousAt.comp
      (cont_vert σ).continuousAt
  refine (major_int.const_mul 9).mono' hc.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  simpa only [vert_im] using kernel_major (s := vert σ t) (by rwa [vert_re])

def hat (x : ℝ) : ℂ :=
  (Ioc (0:ℝ) 1).indicator (fun _ => (1:ℂ)) x -
  (Ioc (0:ℝ) 1).indicator (fun y => (y:ℂ) ^ (1:ℂ)) x

lemma hat_pos_eq {x : ℝ} (hx : 0 < x) : hat x = ((max (1-x) 0 : ℝ) : ℂ) := by
  by_cases h : x ≤ 1
  · simp [hat, Set.indicator_of_mem (show x ∈ Ioc (0:ℝ) 1 from ⟨hx,h⟩),
      max_eq_left (sub_nonneg.mpr h)]
  · simp [hat,Set.indicator_of_notMem (show x ∉ Ioc (0:ℝ) 1 from fun e => h e.2),
      max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]

lemma has_hat {s : ℂ} (hs : 0 < s.re) : HasMellin hat s (kernel s) := by
  have ha := hasMellin_one_Ioc hs
  have hb := hasMellin_cpow_Ioc 1 (s := s) (by simp; linarith)
  have e := hasMellin_sub ha.1 hb.1
  rw [ha.2,hb.2] at e
  refine ⟨e.1,e.2.trans ?_⟩
  obtain ⟨h₁,h₂⟩ := pair_ne hs
  unfold kernel
  field_simp
  ring

lemma invert_hat {u : ℝ} (hu : 0 < u) :
    (1 / (2 * Real.pi) : ℝ) •
      (∫ t : ℝ, (u:ℂ) ^ (-vert 3 t) * kernel (vert 3 t)) = hat u := by
  have he : (fun t => mellin hat (vert 3 t)) = fun t => kernel (vert 3 t) := by
    funext t
    exact (has_hat (by simp)).2
  have vi : VerticalIntegrable (mellin hat) 3 := by
    change Integrable (fun t => mellin hat (vert 3 t))
    rw [he]
    exact kernel_int (by norm_num)
  have hc : ContinuousAt hat u := by
    have hf : Continuous (fun x : ℝ => ((max (1-x) 0 : ℝ) : ℂ)) := by fun_prop
    apply hf.continuousAt.congr
    filter_upwards [Ioi_mem_nhds hu] with t ht
    exact (hat_pos_eq ht).symm
  rw [← mellinInv_mellin_eq 3 hat hu (has_hat (by norm_num)).1 vi hc]
  simp only [mellinInv, smul_eq_mul]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun t =>
    congrArg (fun z => (u:ℂ) ^ (-vert 3 t) * z) (congrFun he t).symm)

end GreenAnalytic
end

/-!
# Integrating a Dirichlet series term by term

Convergence on Re(s)=3 suffices. The kernel inversion includes integral values of X.
-/

noncomputable section
namespace GreenAnalytic
open Complex MeasureTheory Filter Topology Finset

def piece (f : ℕ → ℂ) (X : ℝ) (n : ℕ) (t : ℝ) :=
  LSeries.term f (vert 3 t) n * (X:ℂ) ^ vert 3 t * kernel (vert 3 t)

lemma piece_pos (f : ℕ → ℂ) {X : ℝ} (hx : 0 < X) {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    piece f X n t = f n * (((↑((n:ℝ)/X):ℂ) ^ (-vert 3 t)) * kernel (vert 3 t)) := by
  rw [piece,LSeries.term_of_ne_zero hn,cpow_neg,ofReal_div,div_cpow_ofReal_nonneg
    (by positivity) hx.le,ofReal_natCast,inv_div]
  ring

lemma piece_norm (f : ℕ → ℂ) {X : ℝ} (hx : 0 < X) (n : ℕ) (t : ℝ) :
    ‖piece f X n t‖ =
      (‖LSeries.term f 3 n‖ * X ^ (3:ℝ)) * ‖kernel (vert 3 t)‖ := by
  simp only [piece, norm_mul,norm_cpow_eq_rpow_re_of_pos hx,LSeries.norm_term_eq,vert_re]
  norm_num

lemma piece_int (f : ℕ → ℂ) {X : ℝ} (hx : 0 < X) (n : ℕ) :
    Integrable (piece f X n) := by
  have hi := (kernel_int (show (1:ℝ)/2 ≤ 3 by norm_num)).norm
  have hc : AEStronglyMeasurable (piece f X n) volume := by
    by_cases hn : n = 0
    · subst n
      simp [show piece f X 0 = fun _ => 0 by funext t; simp [piece]]
      exact aestronglyMeasurable_const
    · have e : piece f X n = fun t => f n * ((↑((n:ℝ)/X):ℂ) ^ (-vert 3 t) * kernel (vert 3 t)) :=
        funext (piece_pos f hx hn)
      rw [e]
      have hp : Continuous (fun t => (↑((n:ℝ)/X):ℂ) ^ (-vert 3 t)) :=
        (cont_vert 3).neg.const_cpow (Or.inl (ofReal_ne_zero.mpr (by positivity)))
      exact aestronglyMeasurable_const.mul (hp.aestronglyMeasurable.mul
        (kernel_int (by norm_num)).aestronglyMeasurable)
  exact (hi.const_mul (‖LSeries.term f 3 n‖ * X ^ (3:ℝ))).mono' hc
    (ae_of_all _ fun t => (piece_norm f hx n t).le)

lemma piece_sum {f : ℕ → ℂ} {X : ℝ} (hx : 0 < X) (hf : LSeriesSummable f 3) :
    Summable (fun n => ∫ t : ℝ, ‖piece f X n t‖) := by
  have hm : Summable (LSeries.term f 3) := hf
  apply ((hm.norm.mul_right (X ^ (3:ℝ))).mul_right
    (∫ t : ℝ, ‖kernel (vert 3 t)‖)).congr
  intro n
  simp only [piece_norm f hx, integral_const_mul]

lemma piece_value (f : ℕ → ℂ) {X : ℝ} (hx : 0 < X) {n : ℕ} (hn : n ≠ 0) :
    (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, piece f X n t) =
      f n * ((max (1 - (n:ℝ)/X) 0 : ℝ) : ℂ) := by
  have hp : 0 < (n:ℝ)/X := by positivity
  simp only [piece_pos f hx hn, integral_const_mul]
  rw [← hat_pos_eq hp,← invert_hat hp,mul_smul_comm]

theorem integrate_series {f : ℕ → ℂ} {X : ℝ} (hx : 0 < X) (hf : LSeriesSummable f 3)
    (he : ∀ t : ℝ, LSeriesSummable f (vert 3 t)) :
    (1 / (2 * Real.pi) : ℝ) •
      (∫ t : ℝ, LSeries f (vert 3 t) * (X:ℂ) ^ vert 3 t * kernel (vert 3 t)) =
      ∑ n ∈ Icc 1 ⌊X⌋₊, f n * ((1 - (n:ℝ)/X : ℝ) : ℂ) := by
  have eq : (fun t => LSeries f (vert 3 t) * (X:ℂ) ^ vert 3 t * kernel (vert 3 t)) =
      fun t => ∑' n, piece f X n t := by
    funext t
    have hs : HasSum (LSeries.term f (vert 3 t)) (LSeries f (vert 3 t)) :=
      (show Summable _ from he t).hasSum
    exact ((hs.mul_right _).mul_right _).tsum_eq.symm
  have ho (n : ℕ) (hn : n ∉ Icc 1 ⌊X⌋₊) : (∫ t : ℝ, piece f X n t) = 0 := by
    rcases eq_or_ne n 0 with rfl|h
    · simp [piece]
    have hle : X < (n : ℝ) := lt_of_not_ge fun hw =>
      hn (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h,(Nat.le_floor_iff hx.le).mpr hw⟩)
    have he' := piece_value f hx h
    rw [max_eq_right (sub_nonpos.mpr ((one_le_div hx).mpr hle.le)),ofReal_zero,mul_zero] at he'
    exact (smul_eq_zero.mp he').resolve_left (by positivity)
  rw [eq, ← integral_tsum_of_summable_integral_norm (piece_int f hx) (piece_sum hx hf),
    tsum_eq_sum ho,Finset.smul_sum]
  refine sum_congr rfl fun n hn => ?_
  have hd : (n : ℝ) ≤ X := (Nat.le_floor_iff hx.le).mp (mem_Icc.mp hn).2
  rw [piece_value f hx (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hn).1),
    max_eq_left (sub_nonneg.mpr ((div_le_one hx).mpr hd))]

end GreenAnalytic
end

/-!
# Shifting vertical integrals

The assumptions give a uniform, integrable majorant on the entire strip.
-/

noncomputable section
namespace GreenAnalytic
open Complex MeasureTheory Filter Topology Set

lemma major_decay {l : Filter ℝ} (hl : Tendsto abs l atTop) :
    Tendsto major l (𝓝 0) := by
  have he : Tendsto (fun x : ℝ => 1 + |x|) l atTop :=
    tendsto_atTop_mono (fun x => le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)) hl
  exact (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/2)).comp he

lemma horizontal_decay {a b C : ℝ} {F : ℂ → ℂ}
    (h : ∀ z : ℂ, z.re ∈ uIcc a b → ‖F z‖ ≤ C * major z.im)
    {l : Filter ℝ} (hl : Tendsto abs l atTop) :
    Tendsto (fun t : ℝ => ∫ x : ℝ in a..b, F (vert x t)) l (𝓝 0) := by
  have hk : Tendsto (fun t => C * major t * |b-a|) l (𝓝 0) := by
    simpa using ((major_decay hl).const_mul C).mul_const |b-a|
  refine squeeze_zero_norm (fun t => ?_) hk
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  simpa only [vert_im] using h (vert x t) (by rw [vert_re]; exact uIoc_subset_uIcc hx)

lemma shift {F : ℂ → ℂ} {a b C : ℝ}
    (hd : ∀ z : ℂ, z.re ∈ uIcc a b → DifferentiableAt ℂ F z)
    (hm : ∀ z : ℂ, z.re ∈ uIcc a b → ‖F z‖ ≤ C * major z.im) :
    (∫ t : ℝ, F (vert b t)) = ∫ t : ℝ, F (vert a t) := by
  have hi (σ : ℝ) (hσ : σ ∈ uIcc a b) :
      Integrable (fun t : ℝ => F (vert σ t)) := by
    have hc : Continuous (fun t => F (vert σ t)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      exact (hd _ (show (vert σ t).re ∈ uIcc a b by simpa)).continuousAt.comp
        (cont_vert σ).continuousAt
    apply (major_int.const_mul C).mono' hc.aestronglyMeasurable
    exact ae_of_all _ fun t => by simpa only [vert_im] using hm (vert σ t) (by simpa)
  have va := intervalIntegral_tendsto_integral (hi a left_mem_uIcc)
    tendsto_neg_atTop_atBot (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id)
  have vb := intervalIntegral_tendsto_integral (hi b right_mem_uIcc)
    tendsto_neg_atTop_atBot (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id)
  let W (t : ℝ) := ∫ x : ℝ in a..b, F (vert x t)
  have v := (((horizontal_decay hm tendsto_abs_atBot_atTop).comp tendsto_neg_atTop_atBot).sub
      (horizontal_decay hm tendsto_abs_atTop_atTop)).add (vb.const_smul I)
  have e : Tendsto (fun t : ℝ => W (-t) - W t +
      I • (∫ y : ℝ in -t..t, F (vert b y)) - I • (∫ y : ℝ in -t..t, F (vert a y)))
      atTop (𝓝 (0 - 0 + I • (∫ y : ℝ, F (vert b y)) - I • (∫ y : ℝ, F (vert a y)))) :=
    v.sub (va.const_smul I)
  have eq (t : ℝ) : W (-t) - W t + I • (∫ y : ℝ in -t..t, F (vert b y)) -
      I • (∫ y : ℝ in -t..t, F (vert a y)) = 0 := by
    have hn : DifferentiableOn ℂ F
        (uIcc (vert a (-t)).re (vert b t).re ×ℂ uIcc (vert a (-t)).im (vert b t).im) := by
      intro z hz
      apply DifferentiableAt.differentiableWithinAt
      exact hd _ (by simpa only [vert_re] using (mem_reProdIm.mp hz).1)
    have he := integral_boundary_rect_eq_zero_of_differentiableOn F _ _ hn
    simp only [vert_re, vert_im] at he
    exact he
  have ez := tendsto_nhds_unique e ((tendsto_const_nhds (x := (0:ℂ))).congr
    (fun t => (eq t).symm))
  simpa only [sub_self, zero_add, sub_eq_zero, smul_eq_mul, mul_right_inj' I_ne_zero] using ez

end GreenAnalytic
end

/-!
# Uniform estimate for the Mellin integral of the twisted Mangoldt function
-/

noncomputable section
namespace GreenAnalytic
open Complex MeasureTheory Filter Topology Set DirichletCharacter
variable {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}

def scale (D : ℕ) := Real.log (40 * D) + 2
def contourC : ℝ := 46080 * (∫ t : ℝ, major t)
def lineC : ℝ := (1 / (2 * Real.pi)) * contourC

lemma scale_pos (D : ℕ) [NeZero D] : 0 < scale D := by
  have h : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D from NeZero.one_le)
  have h' := Real.log_nonneg (show 1 ≤ 40 * (D:ℝ) by linarith)
  unfold scale
  linarith

lemma lineC_nonneg : 0 ≤ lineC := by
  have h : 0 ≤ ∫ t : ℝ, major t := integral_nonneg fun t => (major_pos t).le
  unfold lineC contourC
  positivity

lemma height_le (D : ℕ) [NeZero D] (t : ℝ) :
    height D t ≤ scale D * (1 + |t|) ^ ((1:ℝ)/2) := by
  have hD : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D from NeZero.one_le)
  have hpos : 0 < (D : ℝ) := by linarith
  have hlog := Real.log_nonneg (show 1 ≤ 40 * (D:ℝ) by linarith)
  have h1 := Real.one_le_rpow (show 1 ≤ 1 + |t| by linarith [abs_nonneg t])
    (show 0 ≤ (1:ℝ)/2 by norm_num)
  have hl := Real.log_le_rpow_div (show 0 ≤ 1 + |t| by positivity)
    (show 0 < (1:ℝ)/2 by norm_num)
  unfold height scale
  refine (Real.log_le_log (by positivity)
    (show 4 * (D:ℝ) * (10 + |t|) ≤ 40 * D * (1 + |t|) by nlinarith [abs_nonneg t])).trans ?_
  rw [Real.log_mul (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h1 hlog]

def integrand (χ : DirichletCharacter ℂ D) (X : ℝ) (s : ℂ) : ℂ :=
  -logDeriv (LFunction χ) s * (X:ℂ) ^ s * kernel s

lemma diff_integrand (h : ZeroFree) (hn : χ ≠ 1) {X : ℝ} (hx : 0 < X)
    {s : ℂ} (hs : 1/2 < s.re) : DifferentiableAt ℂ (integrand χ X) s := by
  have hd := differentiable_LFunction hn
  have he : DifferentiableAt ℂ (logDeriv (LFunction χ)) s :=
    (hd.deriv s).div (hd s) (h hn s hs)
  exact (he.neg.mul (differentiableAt_id.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne')))).mul
    (diff_kernel (by linarith))

lemma norm_integrand (h : ZeroFree) (hn : χ ≠ 1) {X : ℝ} (hx : 0 < X)
    {s : ℂ} (hs : 9/16 ≤ s.re) (hu : s.re ≤ 3) :
    ‖integrand χ X s‖ ≤ (46080 * scale D * X ^ s.re) * major s.im := by
  have hld := logDeriv_bound h hn hs hu
  have hhi := height_le D s.im
  have ht := norm_kernel (s := s) (by linarith)
  rw [integrand,norm_mul,norm_mul,norm_neg,norm_cpow_eq_rpow_re_of_pos hx]
  have hsp := scale_pos D
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right
    (hld.trans (mul_le_mul_of_nonneg_left hhi (by norm_num))) (by positivity)) ht
    (by positivity) (by positivity))
  have hpow : (1 + |s.im|) ^ ((1:ℝ)/2) * (1+|s.im|) ^ (-(2:ℝ)) = major s.im := by
    rw [← Real.rpow_add (by positivity)]
    norm_num [major]
  rw [← hpow]
  exact le_of_eq (by ring)

theorem contour_shift (h : ZeroFree) (hn : χ ≠ 1) {X : ℝ} (hx : 1 ≤ X) :
    (∫ t : ℝ, integrand χ X (vert 3 t)) = ∫ t : ℝ, integrand χ X (vert (9/16) t) := by
  have hx' : 0 < X := by linarith
  refine shift (C := 46080 * scale D * X ^ (3:ℝ)) ?_ ?_
  · intro z hz
    rw [uIcc_of_le (by norm_num)] at hz
    exact diff_integrand h hn hx' (by linarith [hz.1])
  · intro z hz
    rw [uIcc_of_le (by norm_num)] at hz
    have hsp := scale_pos D
    exact (norm_integrand h hn hx' hz.1 hz.2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx hz.2) (by positivity)) (major_pos _).le)

theorem weighted_bound (h : ZeroFree) (hn : χ ≠ 1) {X : ℝ} (hx : 1 ≤ X) :
    ‖(1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, integrand χ X (vert 3 t))‖ ≤
      lineC * scale D * X ^ ((9:ℝ)/16) := by
  have hx' : 0 < X := by linarith
  rw [contour_shift h hn hx,norm_smul,Real.norm_of_nonneg (by positivity)]
  have hb := major_int.const_mul (46080 * scale D * X ^ ((9:ℝ)/16))
  apply le_trans (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hb ?_) (by positivity))
  · rw [integral_const_mul,lineC,contourC]
    exact le_of_eq (by ring)
  · apply ae_of_all
    intro t
    simpa only [vert_re,vert_im] using norm_integrand h hn hx' (s := vert (9/16) t)
      (by simp) (by simp; norm_num)

end GreenAnalytic
end

/-! # A power-saving estimate for the first Riesz mean -/

noncomputable section
namespace GreenAnalytic
open Complex MeasureTheory Filter Topology Finset DirichletCharacter
open scoped ArithmeticFunction
variable {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}

def a (χ : DirichletCharacter ℂ D) (n : ℕ) : ℂ := χ n * (Λ n : ℂ)

omit [NeZero D] in
lemma a_le_log (χ : DirichletCharacter ℂ D) (n : ℕ) : ‖a χ n‖ ≤ Real.log n := by
  rw [a,norm_mul,Complex.norm_real,Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans
    ArithmeticFunction.vonMangoldt_le_log

lemma sum_right (χ : DirichletCharacter ℂ D) {s : ℂ} (hs : 1 < s.re) :
    LSeries (a χ) s = -logDeriv (LFunction χ) s := by
  rw [logDeriv_apply,deriv_LFunction_eq_deriv_LSeries χ hs,LFunction_eq_LSeries χ hs,← neg_div]
  exact LSeries_twist_vonMangoldt_eq χ hs

def triangular (χ : DirichletCharacter ℂ D) (X : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊X⌋₊, a χ n * ((X - n : ℝ) : ℂ)

lemma triangular_eq (χ : DirichletCharacter ℂ D) {X : ℝ} (hx : 0 < X) :
    triangular χ X = (X : ℂ) *
      ((1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, integrand χ X (vert 3 t))) := by
  have hf : LSeriesSummable (a χ) 3 := LSeriesSummable_twist_vonMangoldt χ (by norm_num)
  have he (t : ℝ) : LSeriesSummable (a χ) (vert 3 t) :=
    LSeriesSummable_twist_vonMangoldt χ (by simp)
  have h := integrate_series hx hf he
  have hp (t : ℝ) : LSeries (a χ) (vert 3 t) = -logDeriv (LFunction χ) (vert 3 t) :=
    sum_right χ (by simp)
  simp only [hp] at h
  unfold integrand triangular
  rw [h, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  push_cast
  have hx0 := ofReal_ne_zero.mpr hx.ne'
  field_simp

theorem triangular_bound (h : ZeroFree) (hn : χ ≠ 1) {X : ℝ} (hx : 1 ≤ X) :
    ‖triangular χ X‖ ≤ lineC * scale D * X ^ ((25:ℝ)/16) := by
  have hp : 0 < X := by linarith
  rw [triangular_eq χ hp,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le]
  apply le_trans (mul_le_mul_of_nonneg_left (weighted_bound h hn hx) hp.le)
  rw [show (25:ℝ)/16=9/16+1 by norm_num,Real.rpow_add hp,Real.rpow_one]
  exact le_of_eq (by ring)

end GreenAnalytic
end

/-! # Removing the triangular weight by a short forward difference -/

noncomputable section
namespace GreenAnalytic
open Complex Finset DirichletCharacter
open scoped ArithmeticFunction
variable {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}

def raw (χ : DirichletCharacter ℂ D) (t : ℕ) := ∑ n ∈ Icc 1 t, a χ n
def spill (χ : DirichletCharacter ℂ D) (t : ℕ) (H : ℝ) :=
  ∑ n ∈ Ioc t ⌊(t:ℝ)+H⌋₊, a χ n * (((t:ℝ)+H - n : ℝ) : ℂ)

omit [NeZero D] in
lemma forward (χ : DirichletCharacter ℂ D) (t : ℕ) {H : ℝ} (hh : 0 ≤ H) :
    triangular χ (t+H) = triangular χ t + (H:ℂ) * raw χ t + spill χ t H := by
  have h : t ≤ ⌊(t:ℝ)+H⌋₊ := Nat.le_floor (by linarith)
  have e : Icc 1 ⌊(t:ℝ)+H⌋₊ = Icc 1 t ∪ Ioc t ⌊(t:ℝ)+H⌋₊ := by
    ext n
    simp only [mem_Icc,mem_union,mem_Ioc]
    omega
  have hd : Disjoint (Icc 1 t) (Ioc t ⌊(t:ℝ)+H⌋₊) :=
    disjoint_left.mpr fun _ hu hv => (not_lt.mpr (mem_Icc.mp hu).2) (mem_Ioc.mp hv).1
  unfold triangular spill raw
  rw [Nat.floor_natCast,e,sum_union hd,mul_sum,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro n hn
  push_cast
  ring

omit [NeZero D] in
lemma spill_bound (χ : DirichletCharacter ℂ D) {t : ℕ} (ht : 1 ≤ (t:ℝ))
    {H : ℝ} (hh : 0 ≤ H) (hu : H ≤ t) :
    ‖spill χ t H‖ ≤ H * (H * Real.log (2*t)) := by
  have hp : 0 ≤ Real.log (2*t) := Real.log_nonneg (by linarith)
  have h : t ≤ ⌊(t:ℝ)+H⌋₊ := Nat.le_floor (by linarith)
  have hnum : (#(Ioc t ⌊(t:ℝ)+H⌋₊) : ℝ) ≤ H := by
    rw [Nat.card_Ioc,Nat.cast_sub h]
    linarith [Nat.floor_le (show 0 ≤ (t : ℝ) + H by positivity)]
  apply le_trans (norm_sum_le _ _)
  apply le_trans (b := ∑ _n ∈ Ioc t ⌊(t:ℝ)+H⌋₊, H * Real.log (2*t))
  · refine sum_le_sum fun n hn => ?_
    obtain ⟨hl,hk⟩ := mem_Ioc.mp hn
    have hj : (t:ℝ) < n := by exact_mod_cast hl
    have hm : (n:ℝ) ≤ (t:ℝ)+H := (Nat.le_floor_iff (by positivity)).mp hk
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hm),mul_comm]
    exact mul_le_mul (by linarith) ((a_le_log χ n).trans
      (Real.log_le_log (by linarith) (by linarith))) (norm_nonneg _) hh
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hnum (by positivity)

lemma unsmooth (h : ZeroFree) (hn : χ ≠ 1) {t : ℕ} (ht : 1 ≤ (t:ℝ))
    {H : ℝ} (hh : 0 < H) (hu : H ≤ t) :
    H * ‖raw χ t‖ ≤ 2 * (lineC * scale D * ((2:ℝ)*t) ^ ((25:ℝ)/16)) +
      H * (H * Real.log (2*t)) := by
  have hC := mul_nonneg lineC_nonneg (scale_pos D).le
  have hi (u : ℝ) (hu₁ : 1 ≤ u) (hu₂ : u ≤ 2*t) :
      ‖triangular χ u‖ ≤ lineC * scale D * ((2:ℝ)*t) ^ ((25:ℝ)/16) :=
    (triangular_bound h hn hu₁).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) hu₂ (by norm_num)) hC)
  have he : (H:ℂ) * raw χ t = (triangular χ (t+H) - triangular χ t) - spill χ t H := by
    rw [forward χ t hh.le]
    abel
  have he' : ‖(H:ℂ) * raw χ t‖ = H * ‖raw χ t‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hh.le]
  rw [← he',he]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (by
      rw [two_mul]
      exact add_le_add (hi _ (by linarith) (by linarith)) (hi _ ht (by linarith))))
    (spill_bound χ ht hh.le hu))

def rawC := 2 * lineC * (2:ℝ) ^ ((25:ℝ)/16)

lemma rawC_nonneg : 0 ≤ rawC := by
  have hc := lineC_nonneg
  unfold rawC
  positivity

theorem raw_bound (h : ZeroFree) (hn : χ ≠ 1) {t : ℕ} (ht : 1 ≤ (t:ℝ)) :
    ‖raw χ t‖ ≤ rawC * scale D * (t:ℝ) ^ ((35:ℝ)/48) +
      (t:ℝ) ^ ((5:ℝ)/6) * Real.log (2*t) := by
  have hp : 0 < (t:ℝ) := by linarith
  have he : 0 < (t:ℝ) ^ ((5:ℝ)/6) := by positivity
  rw [← mul_le_mul_iff_right₀ he, mul_add]
  apply (unsmooth h hn ht he (Real.rpow_le_self_of_one_le ht (by norm_num))).trans
  apply add_le_add_left
  rw [Real.mul_rpow (by norm_num) hp.le]
  have hm : (t:ℝ) ^ ((25:ℝ)/16) = (t:ℝ) ^ ((5:ℝ)/6) * (t:ℝ) ^ ((35:ℝ)/48) := by
    rw [← Real.rpow_add hp]
    norm_num
  rw [hm,rawC]
  exact le_of_eq (by ring)

end GreenAnalytic
end

open GreenAnalytic
theorem OMA.solution : OMA.R_mo_504128_c2_R1_H1_R1.H2 := by
  intro h
  refine ⟨rawC,rawC_nonneg,?_⟩
  intro D inst χ hn t ht
  exact raw_bound h hn ht
