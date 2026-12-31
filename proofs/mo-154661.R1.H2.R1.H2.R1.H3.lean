import OMAReductions.R_mo_154661_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
/-!
# A local reflection identity for a double zero

Write L for the completed zeta function and G for the real gamma factor.
If zeta has vanishing derivatives of orders 0, 1, 3 at s then
L''(s) = G(s) zeta''(s) and L'''(s) = 3 G'(s) zeta''(s).
Reflection preserves the second derivative of L and negates its third.
-/

noncomputable section
open Complex Filter Topology
namespace ReflectDouble

lemma pos_ne {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by intro e; simp [e] at hz

lemma not_one {z : ℂ} (hz : z.re ≠ 1) : z ≠ 1 := by intro e; simp [e] at hz

lemma gammaR_analytic {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ Gammaℝ z := by
  have e : (fun s : ℂ => (Gammaℝ s)⁻¹)⁻¹ = Gammaℝ := by funext s; simp
  rw [← e]
  exact (differentiable_Gammaℝ_inv.analyticAt z).inv
    (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hz))


lemma prod_near {s : ℂ} (ha : 0 < s.re) :
    completedRiemannZeta =ᶠ[𝓝 s] Gammaℝ * riemannZeta := by
  filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds ha)] with z hz
  rw [Pi.mul_apply,riemannZeta_def_of_ne_zero (pos_ne hz)]
  have h := Gammaℝ_ne_zero_of_re_pos hz
  field_simp

lemma second {s : ℂ} (ha : 0 < s.re) (hb : s.re < 1)
    (hz : riemannZeta s = 0) (hd : deriv riemannZeta s = 0) :
    iteratedDeriv 2 completedRiemannZeta s = Gammaℝ s * deriv (deriv riemannZeta) s := by
  have hζ := analyticOn_riemannZeta s (not_one hb.ne)
  rw [(prod_near ha).iteratedDeriv_eq 2,
    iteratedDeriv_mul (gammaR_analytic ha).contDiffAt hζ.contDiffAt]
  norm_num [Finset.sum_range_succ,Nat.choose,iteratedDeriv_succ,hd,hz]

lemma third {s : ℂ} (ha : 0 < s.re) (hb : s.re < 1)
    (hz : riemannZeta s = 0) (hd : deriv riemannZeta s = 0)
    (ht : deriv (deriv (deriv riemannZeta)) s = 0) :
    iteratedDeriv 3 completedRiemannZeta s =
      3 * logDeriv Gammaℝ s * iteratedDeriv 2 completedRiemannZeta s := by
  have hζ := analyticOn_riemannZeta s (not_one hb.ne)
  rw [second ha hb hz hd, (prod_near ha).iteratedDeriv_eq 3,
    iteratedDeriv_mul (gammaR_analytic ha).contDiffAt hζ.contDiffAt]
  have h := Gammaℝ_ne_zero_of_re_pos ha
  norm_num [Finset.sum_range_succ,Nat.choose,iteratedDeriv_succ,hd,hz,ht,logDeriv_apply]
  field_simp

lemma parity (n : ℕ) (s : ℂ) :
    iteratedDeriv n completedRiemannZeta s =
      (-1:ℂ)^n * iteratedDeriv n completedRiemannZeta (1-s) := by
  have he : (fun w => completedRiemannZeta (1-w)) = completedRiemannZeta :=
    funext completedRiemannZeta_one_sub
  have h := congrFun (iteratedDeriv_comp_const_sub n completedRiemannZeta 1) s
  rw [he] at h
  exact h

end ReflectDouble

open ReflectDouble

theorem OMA.solution : OMA.R_mo_154661_R1_H2_R1_H2_R1.H3 := by
  intro s ha hb hz hd hr hr' hdd ht ht'
  have hc : 0 < (1-s).re := by simp [hb]
  have he : (1-s).re < 1 := by simp [ha]
  have h₀ : iteratedDeriv 2 completedRiemannZeta s ≠ 0 := by
    rw [second ha hb hz hd]
    exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos ha) hdd
  have h₂ := parity 2 s
  have h₃ := parity 3 s
  norm_num at h₂ h₃
  rw [third ha hb hz hd ht, third hc he hr hr' ht', ← h₂] at h₃
  apply (mul_eq_zero.mp (show (logDeriv Gammaℝ s + logDeriv Gammaℝ (1-s)) *
    iteratedDeriv 2 completedRiemannZeta s = 0 from ?_)).resolve_right h₀
  linear_combination (1/3:ℂ) * h₃
