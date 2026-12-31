import OMAStatements.S_mo_60880
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- David Hansen, https://mathoverflow.net/questions/60880
-- The paper proof, with a stronger estimate, is at
-- https://github.com/mjkang-estrella/open-math-agents/blob/c5563ab5d8f153b015513fcb0a3672451f17c682/research/gln-applications/Newforms.md
-- Here a different analytic weight allows a reduction to just a uniform
-- Lindelöf upper bound, an application of the automorphic RH in gln.

namespace OMA.R_mo_60880_R1

open OMA.S_mo_60880 Filter MeasureTheory Set
open scoped MatrixGroups Topology

/-- A uniform lower bound far inside the half-plane of convergence.
The normalized argument here is 9/2. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (hk : 0 < (k : ℤ)) (f : CuspForm 𝒮ℒ (k : ℤ)),
    NormalizedEigenform k f →
    c ≤ ‖ModularForm.L (Γ := 𝒮ℒ) hk f ((k : ℂ)/2 + 4)‖

/-- Lindelöf in the weight aspect on a fixed closed half-strip box.
This is an upper bound, required only at bounded height. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop, ∀ (hk : 0 < (k : ℤ))
    (f : CuspForm 𝒮ℒ (k : ℤ)), NormalizedEigenform k f → ∀ z : ℂ,
    z.re ∈ Icc (0:ℝ) 5 → z.im ∈ Icc (-1:ℝ) 1 →
    ‖ModularForm.L (Γ := 𝒮ℒ) hk f ((k : ℂ)/2 + z)‖ ≤ (k:ℝ)^δ

/-- A rectangular Cauchy estimate with an integral on the left edge
and a uniform bound on the remaining three edges. -/
def H3 : Prop :=
  ∀ G : ℂ → ℂ, Differentiable ℂ G → ∀ B : ℝ, 0 ≤ B →
    (∀ z : ℂ, z.re ∈ Icc (0:ℝ) 5 → z.im ∈ Icc (-1:ℝ) 1 →
      z.re = 5 ∨ z.im = -1 ∨ z.im = 1 → ‖G z‖ ≤ B) →
    ‖G 4‖ ≤ 2 * ((∫ t : ℝ in (-1:ℝ)..1, ‖G (t * Complex.I)‖) + 7 * B)

open Complex in
theorem central_eq (k : ℕ) (hk : 0 < (k : ℤ)) (f : CuspForm 𝒮ℒ (k : ℤ)) (t : ℝ) :
    centralValue k f t = ModularForm.L (Γ := 𝒮ℒ) hk f ((k:ℂ)/2 + t * I) := by
  let s : ℂ := (k:ℂ)/2 + t * I
  have hm : mellin (vertical k f) s =
      mellin (fun y : ℝ => f (UpperHalfPlane.ofComplex (I * y))) s := by
    unfold mellin
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have h : 0 < y := hy
    have hv : vertical k f y = f (UpperHalfPlane.ofComplex (I * y)) := by
      rw [vertical,dif_pos h,mul_comm I,UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using h)]
    exact congrArg (fun x : ℂ => (y:ℂ) ^ (s - 1) • x) hv
  change (2 * (Real.pi:ℂ)) ^ s * mellin (vertical k f) s / Gamma s =
    ModularForm.Λ (Γ := 𝒮ℒ) hk f s * (2 / Gammaℂ s)
  rw [CuspForm.Λ_eq_mellin,hm,Gammaℂ_def,cpow_neg]
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev,mul_inv_rev,inv_inv]
  ring

/- Dampen the whole boundary except the segment where we seek a lower
bound. At the interior point 4 the weight grows as a positive power of k. -/
open Complex in
theorem weight_bound (x ε : ℝ) (hx : 1 ≤ x) (he : 0 < ε) (z : ℂ) :
    let L := Real.log x * ε
    let W := fun z : ℂ => exp ((L : ℂ) * (exp (-(Real.pi:ℂ)/2 * z) - Real.exp (-Real.pi/2 * 5)))
    (z.re = 0 → ‖W z‖ ≤ x^ε) ∧
    (z.re = 5 ∨ z.im = -1 ∨ z.im = 1 → ‖W z‖ ≤ 1) ∧
    ‖W 4‖ = x^(ε * (Real.exp (-Real.pi/2 * 4) - Real.exp (-Real.pi/2 * 5))) := by
  intro L W
  have hp : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hl : 0 ≤ L := mul_nonneg (Real.log_nonneg hx) he.le
  have hw (t : ℂ) : ‖W t‖ = Real.exp (L * (Real.exp (-Real.pi/2 * t.re) *
      Real.cos (-Real.pi/2 * t.im) - Real.exp (-Real.pi/2 * 5))) := by
    simp [W,norm_exp,exp_re,mul_re,mul_im,div_ofNat_re,div_ofNat_im]
  refine ⟨fun h => ?_,fun h => ?_,?_⟩
  · rw [hw,h,mul_zero,Real.exp_zero,one_mul,Real.rpow_def_of_pos hp]
    exact Real.exp_le_exp.mpr (mul_le_of_le_one_right hl
      ((sub_le_self _ (Real.exp_pos _).le).trans (Real.cos_le_one _)))
  · rw [hw,Real.exp_le_one_iff]
    apply mul_nonpos_of_nonneg_of_nonpos hl
    apply sub_nonpos.mpr
    rcases h with h|h|h
    · rw [h]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)
    · rw [h,mul_neg_one,neg_div,neg_neg,Real.cos_pi_div_two,mul_zero]
      exact (Real.exp_pos _).le
    · rw [h,mul_one,neg_div,Real.cos_neg,Real.cos_pi_div_two,mul_zero]
      exact (Real.exp_pos _).le
  · rw [hw,Real.rpow_def_of_pos hp]
    norm_num [L,mul_assoc]

theorem local_estimate (hr : H3) (ε : ℝ) (he : 0 < ε) (k : ℕ) (hk : 0 < (k:ℤ))
    (f : CuspForm 𝒮ℒ (k:ℤ)) (B : ℝ) (hb : 0 ≤ B)
    (hL : ∀ z : ℂ, z.re ∈ Icc (0:ℝ) 5 → z.im ∈ Icc (-1:ℝ) 1 →
      ‖ModularForm.L (Γ := 𝒮ℒ) hk f ((k:ℂ)/2 + z)‖ ≤ B) :
    ‖ModularForm.L (Γ := 𝒮ℒ) hk f ((k:ℂ)/2 + 4)‖ *
        (k:ℝ)^(ε * (Real.exp (-Real.pi/2 * 4) - Real.exp (-Real.pi/2 * 5))) ≤
      2 * ((∫ t : ℝ in (-1:ℝ)..1, ‖centralValue k f t‖) * (k:ℝ)^ε + 7 * B) := by
  let F (z : ℂ) := ModularForm.L (Γ := 𝒮ℒ) hk f ((k:ℂ)/2 + z)
  let L := Real.log k * ε
  let W (z : ℂ) := Complex.exp ((L : ℂ) * (Complex.exp (-(Real.pi:ℂ)/2 * z) -
    Real.exp (-Real.pi/2 * 5)))
  have hF : Differentiable ℂ F :=
    (CuspForm.differentiable_L (Γ := 𝒮ℒ) hk f).comp
      (differentiable_const _ |>.add differentiable_id)
  have hW : Differentiable ℂ W := by unfold W; fun_prop
  have hw := weight_bound k ε (by exact_mod_cast (show 1 ≤ k by omega)) he
  have h := hr (fun z => F z * W z) (hF.mul hW) B hb (by
    intro z hz ht h
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((hw z).2.1 h)).trans (hL z hz ht))
  have h4 : ‖W 4‖ = _ := (hw 4).2.2
  rw [norm_mul,h4] at h
  simp_rw [central_eq k hk f]
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by norm_num))
  rw [← intervalIntegral.integral_mul_const]
  have hc := hF.continuous
  have hc' := hW.continuous
  change (∫ t : ℝ in (-1:ℝ)..1, ‖F (t*Complex.I) * W (t*Complex.I)‖) ≤
    ∫ t : ℝ in (-1:ℝ)..1, ‖F (t*Complex.I)‖ * (k:ℝ)^ε
  apply intervalIntegral.integral_mono_on (by norm_num)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro t _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hw _).1 (by simp)) (norm_nonneg _)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_60880.main := by
  rintro ⟨c,hc,hfar⟩ hl hr ε he
  let d := ε * (Real.exp (-Real.pi/2*4) - Real.exp (-Real.pi/2*5)) / 2
  have hd : 0 < d := by
    have p : 0 < Real.exp (-Real.pi/2*4) - Real.exp (-Real.pi/2*5) :=
      sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith [Real.pi_pos]))
    exact div_pos (mul_pos he p) (by norm_num)
  have ht : Tendsto (fun k : ℕ => (k:ℝ)^d) atTop atTop :=
    (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
  refine ⟨1,zero_lt_one,eventually_atTop.1 ?_⟩
  filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (16/c)),hl d hd] with k hk hu hv h
  intro f hf
  have hk' : 0 < (k:ℤ) := by omega
  have heps : 0 < (k:ℝ)^ε := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < k by omega)) _
  have hb := local_estimate hr ε he k hk' f _ (by positivity) (h hk' f hf)
  rw [show ε * (Real.exp (-Real.pi/2*4) - Real.exp (-Real.pi/2*5)) = d+d by unfold d;ring,
    Real.rpow_add (Nat.cast_pos.mpr (show 0 < k by omega))] at hb
  have hbig : (16:ℝ) * (k:ℝ)^d ≤
      ‖ModularForm.L (Γ := 𝒮ℒ) hk' f ((k:ℂ)/2 + 4)‖ * ((k:ℝ)^d * (k:ℝ)^d) := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact ((div_le_iff₀ hc).mp hv).trans (by rw [mul_comm];gcongr;exact hfar k hk' f hf)
  rw [one_mul,Real.rpow_neg (by positivity),← one_div,div_le_iff₀ heps]
  linarith


end OMA.R_mo_60880_R1
