import OMAReductions.R_mo_68094_R1
import Mathlib

-- Credit: @Qwert-ly
-- Reduction by @para1lel

open OMA.S_mo_68094
open scoped ContDiff Topology

namespace LocalGauss

noncomputable section

variable {n e p : ℕ} {z : Space n} {W : Set (Space n)}
variable {F : Space n → Space e} {G : Space n → Space p}

private def dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space n → E) (a x : Space n) : E :=
  fderiv ℝ f x a

private lemma dir_smooth (hF : ContDiffAt ℝ ∞ F z) (a : Space n) :
    ContDiffAt ℝ ∞ (dir F a) z := by
  have h : ContDiffAt ℝ ∞ (fderiv ℝ F) z := hF.fderiv_right (by simp)
  exact h.clm_apply (contDiffAt_const (c := a))

private lemma dir_twice (hF : ContDiffAt ℝ ∞ F z) (a b : Space n) :
    dir (dir F b) a z = fderiv ℝ (fderiv ℝ F) z a b := by
  have h : ContDiffAt ℝ ∞ (fderiv ℝ F) z := hF.fderiv_right (by simp)
  have hd := (h.differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ (fun w => fderiv ℝ F w b) z a = _
  rw [(hd.clm_apply (hasFDerivAt_const b z)).fderiv]
  simp

private lemma dir_comm (hF : ContDiffAt ℝ ∞ F z) (a b : Space n) :
    dir (dir F b) a z = dir (dir F a) b z := by
  rw [dir_twice hF, dir_twice hF]
  have h₂ : ContDiffAt ℝ 2 F z := by simpa using (contDiffAt_infty.mp hF) 2
  exact h₂.isSymmSndFDerivAt (by simp) a b

private lemma dir_inner {H : Space n → Space e}
    (hF : ContDiffAt ℝ ∞ F z) (hH : ContDiffAt ℝ ∞ H z) (a : Space n) :
    dir (fun w => inner ℝ (F w) (H w)) a z =
      inner ℝ (dir H a z) (F z) + inner ℝ (dir F a z) (H z) := by
  unfold dir
  rw [fderiv_inner_apply ℝ (hF.differentiableAt (by simp))
    (hH.differentiableAt (by simp)) a, real_inner_comm _ (F z)]

private lemma dir_congr {f g : Space n → ℝ} (hW : IsOpen W) (hz : z ∈ W)
    (h : ∀ w ∈ W, f w = g w) (a : Space n) : dir f a z = dir g a z := by
  have he : f =ᶠ[𝓝 z] g := (hW.eventually_mem hz).mono h
  have hd : fderiv ℝ f z = fderiv ℝ g z := he.fderiv_eq
  unfold dir
  rw [hd]

private def metricPair (F : Space n → Space e) (a b z : Space n) : ℝ :=
  inner ℝ (dir F a z) (dir F b z)

private def gamma (F : Space n → Space e) (a b c z : Space n) : ℝ :=
  inner ℝ (dir (dir F b) a z) (dir F c z)

private lemma metric_deriv (hF : ContDiffAt ℝ ∞ F z) (a b c : Space n) :
    dir (metricPair F b c) a z = gamma F a c b z + gamma F a b c z :=
  dir_inner (dir_smooth hF b) (dir_smooth hF c) a

-- The three cyclic product rules determine the Christoffel symbols of the first kind.
private lemma koszul (hF : ContDiffAt ℝ ∞ F z) (a b c : Space n) :
    2 * gamma F a b c z =
      dir (metricPair F b c) a z + dir (metricPair F a c) b z -
        dir (metricPair F a b) c z := by
  rw [metric_deriv hF, metric_deriv hF, metric_deriv hF]
  unfold gamma
  rw [dir_comm hF b a, dir_comm hF c a, dir_comm hF c b]
  ring

private lemma gamma_eq (hW : IsOpen W) (hz : z ∈ W)
    (hF : ContDiffOn ℝ ∞ F W) (hG : ContDiffOn ℝ ∞ G W)
    (hm : ∀ w ∈ W, ∀ a b, metricPair F a b w = metricPair G a b w)
    (a b c : Space n) : gamma F a b c z = gamma G a b c z := by
  have hd (u v t : Space n) :
      dir (metricPair F u v) t z = dir (metricPair G u v) t z :=
    dir_congr hW hz (fun w hw => hm w hw u v) t
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [koszul (hF.contDiffAt (hW.mem_nhds hz)), koszul (hG.contDiffAt (hW.mem_nhds hz)),
    hd, hd, hd]

-- Commuting the two outer derivatives of the vector field dir F b
-- cancels all third derivatives in this difference.
private lemma ambient (hF : ContDiffAt ℝ ∞ F z) (a b : Space n) :
    inner ℝ (dir (dir F a) a z) (dir (dir F b) b z) -
      inner ℝ (dir (dir F b) a z) (dir (dir F b) a z) =
    dir (gamma F b b a) a z - dir (gamma F a b a) b z := by
  have ha := dir_smooth hF a
  have hb := dir_smooth hF b
  unfold gamma
  rw [dir_inner (dir_smooth hb b) ha a, dir_inner (dir_smooth hb a) ha b,
    dir_comm hb a b, dir_comm hF b a]
  ring

private def tangent (F : Space n → Space e) (z : Space n) : Submodule ℝ (Space e) :=
  LinearMap.range (fderiv ℝ F z).toLinearMap

private lemma dir_mem (F : Space n → Space e) (z a : Space n) :
    dir F a z ∈ tangent F z :=
  ⟨a, rfl⟩

-- The same parameter vector realizes both tangent projections.
private lemma common_projection
    (hm : ∀ a b, metricPair F a b z = metricPair G a b z)
    (hg : ∀ a b c, gamma F a b c z = gamma G a b c z)
    (a b : Space n) :
    ∃ v : Space n,
      (tangent F z).starProjection (dir (dir F b) a z) = dir F v z ∧
      (tangent G z).starProjection (dir (dir G b) a z) = dir G v z := by
  obtain ⟨v, hv⟩ := (tangent F z).starProjection_apply_mem (dir (dir F b) a z)
  have hp : (tangent F z).starProjection (dir (dir F b) a z) = dir F v z := hv.symm
  refine ⟨v, hp, Submodule.eq_starProjection_of_mem_of_inner_eq_zero (dir_mem G z v) ?_⟩
  rintro _ ⟨w, rfl⟩
  have ho := Submodule.starProjection_inner_eq_zero (dir (dir F b) a z)
    (dir F w z) (dir_mem F z w)
  rw [hp, inner_sub_left] at ho
  change inner ℝ (dir (dir G b) a z - dir G v z) (dir G w z) = 0
  rw [inner_sub_left]
  change gamma G a b w z - metricPair G v w z = 0
  rw [← hg, ← hm]
  exact ho

private def correction (F : Space n → Space e) (a b c d z : Space n) : ℝ :=
  inner ℝ (dir (dir F b) a z) ((tangent F z).starProjection (dir (dir F d) c z))

private lemma normal_pair (F : Space n → Space e) (a b c d z : Space n) :
    inner ℝ (secondFundamentalForm F z a b) (secondFundamentalForm F z c d) =
      inner ℝ (dir (dir F b) a z) (dir (dir F d) c z) - correction F a b c d z := by
  let x := dir (dir F b) a z
  let y := dir (dir F d) c z
  let K := tangent F z
  change inner ℝ (x - K.starProjection x) (y - K.starProjection y) =
    inner ℝ x y - inner ℝ x (K.starProjection y)
  rw [inner_sub_right, Submodule.starProjection_inner_eq_zero x _ (K.starProjection_apply_mem y),
    sub_zero, inner_sub_left, K.inner_starProjection_left_eq_right]

private lemma gauss_term (hW : IsOpen W) (hz : z ∈ W)
    (hF : ContDiffOn ℝ ∞ F W) (hG : ContDiffOn ℝ ∞ G W)
    (hm : ∀ w ∈ W, ∀ a b, metricPair F a b w = metricPair G a b w)
    (a b : Space n) :
    inner ℝ (secondFundamentalForm F z a a) (secondFundamentalForm F z b b) -
        ‖secondFundamentalForm F z a b‖ ^ 2 =
      inner ℝ (secondFundamentalForm G z a a) (secondFundamentalForm G z b b) -
        ‖secondFundamentalForm G z a b‖ ^ 2 := by
  have hg (w : Space n) (hw : w ∈ W) := gamma_eq hW hw hF hG hm
  have hd (u v s t : Space n) :
      dir (gamma F u v s) t z = dir (gamma G u v s) t z :=
    dir_congr hW hz (fun w hw => hg w hw u v s) t
  have hc (u v s t : Space n) : correction F u v s t z = correction G u v s t z := by
    obtain ⟨w, h₁, h₂⟩ := common_projection (hm z hz) (hg z hz) s t
    unfold correction
    rw [h₁, h₂]
    exact hg z hz u v w
  have hA := ambient (hF.contDiffAt (hW.mem_nhds hz)) a b
  rw [hd, hd, ← ambient (hG.contDiffAt (hW.mem_nhds hz)) a b] at hA
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    normal_pair, normal_pair, normal_pair, normal_pair, hc, hc]
  linear_combination hA

end

end LocalGauss

theorem OMA.solution : OMA.R_mo_68094_R1.H3 := by
  intro n e₁ e₂ F G W z hW hz hF hG hm frame _ u
  apply Finset.sum_congr rfl
  intro i _
  exact LocalGauss.gauss_term hW hz hF hG hm (frame i) u
