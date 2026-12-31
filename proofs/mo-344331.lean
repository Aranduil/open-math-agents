import OMAStatements.S_mo_344331
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecificLimits.RCLike
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Topology.Bornology.BoundedOperation
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_344331 Filter
open scoped ComplexConjugate Topology

namespace MO344331

lemma trunc_deriv (a c : ℂ) (F : Finset ℂ) (s : ℂ)
    (h₀ : ∀ ρ ∈ F, ρ ≠ 0) (hs : ∀ ρ ∈ F, s ≠ ρ) :
    HasDerivAt (truncLambda a c F) (truncLambda a c F s * logDerivSum c F s) s := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    unfold truncLambda logDerivSum
    simpa [mul_assoc] using
      ((hasDerivAt_const_mul (x := s) c).cexp.const_mul a)
  | @insert ρ F hρ ih =>
    have h := ih (fun r hr => h₀ r (Finset.mem_insert_of_mem hr))
      (fun r hr => hs r (Finset.mem_insert_of_mem hr))
    have hr := h₀ ρ (Finset.mem_insert_self _ _)
    have hsr := sub_ne_zero.mpr (hs ρ (Finset.mem_insert_self _ _))
    have hd : HasDerivAt (fun z : ℂ => 1 - z / ρ)
        ((1 - s / ρ) * (s - ρ)⁻¹) s := by
      rw [show (1 - s / ρ) * (s - ρ)⁻¹ = -(1 / ρ) by field_simp; ring]
      exact ((hasDerivAt_id' s).div_const ρ).const_sub 1
    have hp : truncLambda a c (insert ρ F) =
        fun z => (1 - z / ρ) * truncLambda a c F z := by
      funext z
      simp only [truncLambda, Finset.prod_insert hρ]
      ring
    rw [hp]
    convert hd.mul h using 1 <;> try rfl
    simp only [logDerivSum, Finset.sum_insert hρ]
    ring

lemma reflection (k : ℝ) (c : ℂ) (F : Finset ℂ) (s : ℂ)
    (h : ∀ ρ ∈ F, (k : ℂ) - conj ρ ∈ F) :
    conj (logDerivSum c F (conj s)) + logDerivSum c F (k - s) = 2 * (c.re : ℂ) := by
  have he : (∑ ρ ∈ F, (s - conj ρ)⁻¹) = ∑ ρ ∈ F, -((k : ℂ) - s - ρ)⁻¹ := by
    refine Finset.sum_bij' (fun ρ _ => (k : ℂ) - conj ρ)
      (fun ρ _ => (k : ℂ) - conj ρ) h h ?_ ?_ ?_
    · intro ρ _
      simp
    · intro ρ _
      simp
    · intro ρ _
      rw [show (k : ℂ) - s - (k - conj ρ) = -(s - conj ρ) by ring, inv_neg, neg_neg]
  simp only [logDerivSum, map_add, map_sum, map_inv₀, map_sub, starRingEnd_self_apply,
    he, Finset.sum_neg_distrib]
  calc
    _ = c + conj c := by ring
    _ = _ := by rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]

lemma limit_im (c : ℂ) (F : Finset ℂ) :
    Tendsto (fun σ : ℝ => (logDerivSum c F σ).im) atTop (𝓝 c.im) := by
  have h : Tendsto (fun σ : ℝ => ∑ ρ ∈ F, ((σ : ℂ) - ρ)⁻¹) atTop
      (𝓝 (∑ _ρ ∈ F, (0 : ℂ))) := by
    refine tendsto_finsetSum F fun ρ _ => ?_
    exact tendsto_inv₀_cobounded.comp ((tendsto_sub_const_cobounded ρ).comp
      (RCLike.tendsto_ofReal_atTop_cobounded ℂ))
  have hl : Tendsto (fun σ : ℝ => logDerivSum c F σ) atTop (𝓝 c) := by
    simpa [logDerivSum] using (tendsto_const_nhds (x := c)).add h
  exact (Complex.continuous_im.tendsto c).comp hl

lemma twist (k θ : ℝ) (z : ℂ) :
    Complex.exp (Complex.I * θ * (k - z)) =
      Complex.exp (Complex.I * θ * k) * conj (Complex.exp (Complex.I * θ * conj z)) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, starRingEnd_self_apply]
  congr 1
  ring

end MO344331

open MO344331

theorem OMA.solution : type_of% @OMA.S_mo_344331.main := by
  refine ⟨⟨?_, trunc_deriv⟩, ⟨reflection, ?_⟩, ⟨limit_im, ?_⟩, ⟨?_, ?_⟩⟩
  · intro a b F s
    unfold hadamardTrunc truncLambda
    rw [Finset.prod_mul_distrib, add_mul, Complex.exp_add, Finset.sum_mul, Complex.exp_sum]
    simp only [div_eq_mul_inv, mul_comm s]
    ring
  · intro Λ k ω c s L₁ L₂ F hω _ hfe h₁ h₂ hF t₁ t₂
    have d₁ := h₁.conj_conj.const_mul ω
    rw [starRingEnd_self_apply] at d₁
    have d₂ := h₂.comp_const_sub (k : ℂ) s
    simp only [hfe] at d₂
    have hL : L₂ = -(ω * conj L₁) := neg_eq_iff_eq_neg.mp (d₂.unique d₁)
    have ht := ((Complex.continuous_conj.tendsto _).comp t₁).add t₂
    have hlim : conj (L₁ / Λ (conj s)) + L₂ / Λ (k - s) = 2 * (c.re : ℂ) := by
      apply tendsto_nhds_unique ht
      exact tendsto_const_nhds.congr (fun n => (reflection k c (F n) s (hF n)).symm)
    rw [map_div₀, hL, hfe, neg_div, mul_div_mul_left _ _ hω, add_neg_cancel] at hlim
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hlim.symm).resolve_left two_ne_zero)
  · intro c F hr ht
    exact Complex.ext hr (tendsto_nhds_unique (limit_im c F) ht)
  · intro Λ k θ ω hfe
    constructor
    · intro z
      dsimp
      rw [twist, hfe, map_mul]
      ring
    · rw [norm_mul, mul_assoc Complex.I, ← Complex.ofReal_mul,
        Complex.norm_exp_I_mul_ofReal, one_mul]
  · intro k θ hθ
    refine ⟨by simp, mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hθ), ?_⟩
    intro z
    simpa [truncLambda] using twist k θ z
