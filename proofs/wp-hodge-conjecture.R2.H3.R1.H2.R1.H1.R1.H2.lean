import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R1_H1_R1
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/401599
/-!
# Finite monomial interpolation with error
The graph extension argument is suggested by @William7743 in the parent.
The factor of two controls both terms in the difference of products.
-/
noncomputable section
namespace GraphInterpolation
variable {j m : ℕ}

private def mon (w : List (Fin j)) (y : Fin j → ℂ) : ℂ :=
  (w.map fun i => y i / 2).prod

private lemma analytic_mon (w : List (Fin j)) (y : Fin j → ℂ) :
    AnalyticAt ℂ (mon w) y := by
  induction w with
  | nil => exact (analyticAt_const (𝕜 := ℂ) (v := (1:ℂ)) (x := y))
  | cons i w ih =>
    have hi : AnalyticAt ℂ (fun v : Fin j → ℂ => v i) y :=
      (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin j => ℂ) i).analyticAt y
    exact (hi.div_const (c:=(2:ℂ))).mul ih

private lemma word_bounds (w : List (Fin j)) (y z : Fin j → ℂ)
    (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖mon w y‖ ≤ 1 ∧ ‖mon w y - mon w z‖ ≤ ‖y-z‖ := by
  induction w with
  | nil => simp [mon]
  | cons i w ih =>
    have a := (norm_le_pi_norm y i).trans hy
    have b := (norm_le_pi_norm z i).trans hz
    have h : ‖y i - z i‖ ≤ ‖y-z‖ := norm_le_pi_norm (y-z) i
    change ‖y i / 2 * mon w y‖ ≤ 1 ∧ ‖y i / 2 * mon w y - z i / 2 * mon w z‖ ≤ _
    constructor
    · rw [norm_mul,norm_div,Complex.norm_two]
      exact mul_le_one₀ (by linarith) (norm_nonneg _) ih.1
    · rw [show y i / 2 * mon w y - z i / 2 * mon w z =
         (y i-z i) / 2 * mon w y + z i / 2 * (mon w y - mon w z) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_div,Complex.norm_two,norm_mul,norm_div,Complex.norm_two]
      have h₁ := mul_le_mul (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2))
        ih.1 (norm_nonneg _) (by positivity)
      have h₂ := mul_le_mul (div_le_div_of_nonneg_right b (by norm_num : (0:ℝ) ≤ 2))
        ih.2 (norm_nonneg _) (by norm_num)
      linarith

private lemma extend {U E : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (A : U →ₗ[ℂ] E)
    (V : U →ₗ[ℂ] ℂ) (inj : Function.Injective A) (B : ℝ) (hb : 0 < B)
    (bound : ∀ a, ‖V a‖ ≤ B * ‖A a‖) :
    ∃ g : E →L[ℂ] ℂ, ‖g‖ ≤ B ∧ ∀ a, g (A a) = V a := by
  let e := LinearEquiv.ofInjective A inj
  let f := V.comp e.symm.toLinearMap
  have h : ∀ x : A.range, ‖f x‖ ≤ B * ‖x‖ := by
    intro x
    have hx : A (e.symm x) = x.val := LinearEquiv.ofInjective_symm_apply A x
    exact (bound (e.symm x)).trans (by rw [hx]; exact le_rfl)
  obtain ⟨g, hg, ng⟩ := exists_extension_norm_eq A.range (f.mkContinuous B h)
  refine ⟨g,ng.le.trans (f.mkContinuous_norm_le hb.le h),fun a => ?_⟩
  change g (e a).val = _
  rw [hg]
  change V (e.symm (e a)) = _
  rw [e.symm_apply_apply]

end GraphInterpolation
open GraphInterpolation

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R1_H1_R1.H2 := by
  classical
  intro j m W x v B δ hb hd bound
  let F : (Fin j → ℂ) → (↥W → ℂ) := fun y w => mon w.val y
  let A : (Fin m → ℂ) →ₗ[ℂ] ((↥W → ℂ) × (Fin m → ℂ)) :=
    { toFun := fun a => (fun w => ∑ t, a t * F (x t) w, (δ : ℂ) • a)
      map_add' := by
        intro a b
        ext w <;> simp [add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := by
        intro r a
        ext w <;> simp [Finset.mul_sum, mul_assoc, mul_left_comm] }
  let V : (Fin m → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun a => ∑ t, a t * v t
      map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum, mul_assoc] }
  have inj : Function.Injective A := by
    intro a b h
    have eq : (δ : ℂ) • a = (δ : ℂ) • b := congrArg Prod.snd h
    exact smul_right_injective _ (by exact_mod_cast hd.ne' : (δ : ℂ) ≠ 0) eq
  obtain ⟨g,ng,hg⟩ := extend A V inj B hb bound
  have cont (p q : (↥W → ℂ) × (Fin m → ℂ)) :
      dist (g p) (g q) ≤ B * ‖p-q‖ := by
    rw [dist_eq_norm, ← map_sub]
    exact (g.le_opNorm _).trans (mul_le_mul_of_nonneg_right ng (norm_nonneg _))
  refine ⟨fun y => g (F y,0),fun y => ?_,fun y z hy hz => ?_,fun t => ?_⟩
  · have hf : AnalyticAt ℂ F y := analyticAt_pi_iff.mpr fun w => analytic_mon w.val y
    exact (g.analyticAt _).comp (hf.prod analyticAt_const)
  · apply (cont (F y,0) (F z,0)).trans
    apply mul_le_mul_of_nonneg_left _ hb.le
    rw [Prod.norm_def,dist_eq_norm]
    refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_) ?_
    · exact fun w => (word_bounds w.val y z hy hz).2
    · simp
  · let a : Fin m → ℂ := Pi.single t 1
    have eq : g (F (x t), (δ : ℂ) • a) = v t := by
      have h := hg a
      simpa [A,V,a,Pi.single_apply,ite_mul] using h
    rw [← eq]
    apply (cont (F (x t),0) (F (x t),(δ : ℂ) • a)).trans
    apply mul_le_mul_of_nonneg_left _ hb.le
    simp [Prod.norm_def, a, norm_smul, Pi.norm_single, Complex.norm_real, abs_of_pos hd, hd.le]
end
