import OMAReductions.R_mo_60880_R1_H2_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- Bound the completion on a symmetric strip by its absolute
-- convergence boundary. The gamma quotient costs a fixed power
-- of the weight, by compactness and the gamma recurrence.
namespace WeightStrip
open OMA.S_mo_60880 OMA.R_mo_60880_R1_H2_R1 Complex Filter Metric Set MeasureTheory ModularForm
open scoped MatrixGroups Topology

theorem gamma_nonzero {s : ℂ} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [Gammaℂ_def]
  exact mul_ne_zero (mul_ne_zero (by norm_num)
    (cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast (by positivity : (2:ℝ) * Real.pi ≠ 0)))))
    (Gamma_ne_zero_of_re_pos hs)

theorem gamma_le {s : ℂ} (hs : 0 < s.re) : ‖Gammaℂ s‖ ≤ ‖Gammaℂ (s.re : ℂ)‖ := by
  have hG : ‖Gamma s‖ ≤ Real.Gamma s.re := by
    rw [Gamma_eq_integral hs,Real.Gamma_eq_integral hs]
    refine norm_integral_le_of_norm_le (Real.GammaIntegral_convergent hs) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h : 0 < t := ht
    rw [norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le,
      norm_cpow_eq_rpow_re_of_pos h,sub_re,one_re]
  have hcp (w : ℂ) : ‖(2 * (Real.pi : ℂ)) ^ (-w)‖ = (2 * Real.pi) ^ (-w.re) := by
    simpa using norm_cpow_eq_rpow_re_of_pos (by positivity : (0:ℝ) < 2 * Real.pi) (-w)
  rw [Gammaℂ_def,Gammaℂ_def,norm_mul,norm_mul,norm_mul,norm_mul,hcp,hcp,ofReal_re,
    Gamma_ofReal,Complex.norm_of_nonneg (Real.Gamma_pos_of_pos hs).le]
  gcongr

variable {k : ℕ} (hk : 0 < (k : ℤ)) (f : CuspForm 𝒮ℒ (k : ℤ))

theorem reflect (s : ℂ) :
    ‖Λ (Γ := 𝒮ℒ) hk f ((k:ℂ)-s)‖ = ‖Λ (Γ := 𝒮ℒ) hk f s‖ := by
  have P := CuspForm.isStrongFEPair (Γ := 𝒮ℒ) hk f
  have hg : (weakFEPair (Γ := 𝒮ℒ) hk f).g = (weakFEPair (Γ := 𝒮ℒ) hk f).f := by
    have hS : (ModularGroup.S : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨ModularGroup.S,rfl⟩
    funext t
    simp only [weakFEPair_g,weakFEPair_f,coe_translate,SlashInvariantFormClass.slash_action_eq f _ hS]
  have eqn := (weakFEPair (Γ := 𝒮ℒ) hk f).functional_equation s
  rw [P.symm_Λ_eq,hg,← P.Λ_eq,weakFEPair_k,weakFEPair_ε] at eqn
  push_cast at eqn
  unfold Λ
  rw [eqn,norm_smul,norm_zpow,norm_I,one_zpow,one_mul]

theorem bounded (a b : ℝ) :
    BddAbove ((norm ∘ Λ (Γ := 𝒮ℒ) hk f) '' HadamardThreeLines.verticalClosedStrip a b) := by
  let P := weakFEPair (Γ := 𝒮ℒ) hk f
  have hP : IsStrongFEPair P := CuspForm.isStrongFEPair (Γ := 𝒮ℒ) hk f
  let major (c t : ℝ) := ‖(t:ℂ) ^ ((c:ℂ) - 1) • P.f t‖
  have h (c : ℝ) : IntegrableOn (major c) (Ioi 0) :=
    Integrable.norm (hP.hasMellin (c:ℂ)).1
  refine ⟨∫ t : ℝ in Ioi 0, major a t + major b t,?_⟩
  rintro _ ⟨s,hs,rfl⟩
  change s.re ∈ Icc a b at hs
  change ‖P.Λ s‖ ≤ _
  rw [hP.Λ_eq]
  refine norm_integral_le_of_norm_le ((h a).add (h b)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp : 0 < t := ht
  change ‖(t:ℂ) ^ (s-1) • P.f t‖ ≤ major a t + major b t
  simp only [major,norm_smul,norm_cpow_eq_rpow_re_of_pos hp,sub_re,ofReal_re,one_re]
  rcases le_total t 1 with h' | h'
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hp h' (by linarith [hs.1, hs.2]))
      (norm_nonneg _)) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le h' (by linarith [hs.1, hs.2])) (norm_nonneg _))
end WeightStrip

namespace WeightStrip
open OMA.S_mo_60880 OMA.R_mo_60880_R1_H2_R1 Complex Filter Metric Set MeasureTheory ModularForm
open scoped MatrixGroups Topology

theorem strip_estimate (k : ℕ) (hk : 0 < (k:ℤ)) (f : CuspForm 𝒮ℒ (k:ℤ))
    (hf : NormalizedEigenform k f) (s : ℂ) (hs : s.re ∈ Icc ((k:ℝ)/2 - 22) ((k:ℝ)/2 + 22)) :
    ‖Λ (Γ := 𝒮ℒ) hk f s‖ ≤ ‖Gammaℂ ((k:ℂ)/2+22)‖ := by
  let B := ‖Gammaℂ ((k:ℂ)/2+22)‖
  have hp : 0 < B := norm_pos_iff.mpr (gamma_nonzero (by
    simp
    linarith [Nat.cast_nonneg (α := ℝ) k]))
  have right (z : ℂ) (hz : z.re = (k:ℝ)/2 + 22) : ‖Λ (Γ := 𝒮ℒ) hk f z‖ ≤ B := by
    have hr : 0 < z.re := by rw [hz];positivity
    have ht := (far_right k hk f hf z (by linarith)).2
    unfold L at ht
    rw [norm_mul,norm_div,← mul_div_assoc,Complex.norm_ofNat] at ht
    have hu := (div_le_iff₀ (norm_pos_iff.mpr (gamma_nonzero hr))).mp ht
    have he := gamma_le hr
    rw [hz] at he
    push_cast at he
    unfold B
    linarith
  have left (z : ℂ) (hz : z.re = (k:ℝ)/2 - 22) : ‖Λ (Γ := 𝒮ℒ) hk f z‖ ≤ B := by
    rw [← reflect hk f z]
    apply right
    rw [sub_re,natCast_re,hz]
    ring
  have h := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (l := (k:ℝ)/2-22) (u := (k:ℝ)/2+22) (a := B) (b := B)
    (z := s) (f := Λ (Γ := 𝒮ℒ) hk f) (by linarith) hs
    (CuspForm.differentiable_Λ (Γ := 𝒮ℒ) hk f).diffContOnCl (bounded hk f _ _)
    (fun z hz => left z hz) (fun z hz => right z hz)
  rwa [← Real.rpow_add hp,sub_add_cancel,Real.rpow_one] at h

end WeightStrip

namespace WeightStrip
open Complex Metric Set

theorem step_power {x : ℝ} (hx : 12 ≤ x) :
    (x/2+22) / (x/2-2) ≤ ((x+2)/x)^36 := by
  have hx' : 0 < x := by linarith
  have hx'' : 0 < x/2-2 := by linarith
  have h : -2 ≤ 2/x := by linarith [show 0 < 2/x by positivity]
  rw [show (x+2)/x = 1 + 2/x by field_simp]
  refine le_trans ?_ (one_add_mul_le_pow h 36)
  norm_num
  rw [div_le_iff₀ hx'']
  field_simp
  nlinarith

theorem gamma_step {x : ℝ} (hx : 12 ≤ x) (z : ℂ) (hz : -2 ≤ z.re) :
    ‖Gammaℂ (((x+2:ℝ):ℂ)/2+22)‖ / ‖Gammaℂ (((x+2:ℝ):ℂ)/2+z)‖ ≤
      (‖Gammaℂ ((x:ℂ)/2+22)‖ / ‖Gammaℂ ((x:ℂ)/2+z)‖) * (((x+2)/x)^36) := by
  let a := (x:ℂ)/2+22
  let b := (x:ℂ)/2+z
  have ha : a ≠ 0 := by
    have : 0 < a.re := by simp [a];linarith
    exact fun h => by rw [h,zero_re] at this;exact this.false
  have hb : x/2-2 ≤ b.re := by simp [b];linarith
  have hb' : b ≠ 0 := by intro h; rw [h,zero_re] at hb; linarith
  have ra : ‖a‖ = x/2+22 := by
    simpa [a] using (Complex.norm_of_nonneg (by linarith : (0:ℝ) ≤ x/2 + 22))
  have rb : x/2-2 ≤ ‖b‖ := hb.trans (re_le_norm b)
  have aa : ((x+2:ℝ):ℂ)/2+22 = a+1 := by dsimp [a];push_cast;ring
  have bb : ((x+2:ℝ):ℂ)/2+z = b+1 := by dsimp [b];push_cast;ring
  rw [aa,bb,Gammaℂ_add_one ha,Gammaℂ_add_one hb',norm_div,norm_div,norm_mul,norm_div,norm_div,
    norm_mul,div_div_div_cancel_right₀ (by simp [Real.pi_ne_zero] : ‖(Real.pi:ℂ)‖ ≠ 0),
    div_div_div_cancel_right₀ (by norm_num : ‖(2:ℂ)‖ ≠ 0),mul_div_mul_comm,ra]
  exact mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_left (by linarith) (by linarith) rb).trans (step_power hx)) (by positivity)

theorem gamma_ratio :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), 12 ≤ k → ∀ z : ℂ, -2 ≤ z.re → ‖z‖ ≤ 35 →
      ‖Gammaℂ ((k:ℂ)/2+22)‖ / ‖Gammaℂ ((k:ℂ)/2+z)‖ ≤ C * (k:ℝ)^36 := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) 42).exists_bound_of_continuousOn
    differentiable_Gammaℂ_inv.continuous.continuousOn
  let Q := ‖Gammaℂ ((12:ℂ)/2+22)‖ + ‖Gammaℂ ((13:ℂ)/2+22)‖
  let C := Q * |B| + 1
  have hp : 0 < C := by unfold C Q; positivity
  refine ⟨C,hp,?_⟩
  intro k hk z hz hz'
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k ≤ 13
    · have hb : ‖Gammaℂ ((k:ℂ)/2+22)‖ ≤ Q := by
        unfold Q
        rcases (by omega : k = 12 ∨ k = 13) with rfl|rfl <;>
          push_cast <;> linarith [norm_nonneg (Gammaℂ ((12:ℂ)/2+22)),
            norm_nonneg (Gammaℂ ((13:ℂ)/2+22))]
      have hz0 : (k:ℂ)/2+z ∈ closedBall (0:ℂ) 42 := by
        rw [mem_closedBall_zero_iff]
        refine (norm_add_le _ _).trans ?_
        rw [norm_div,norm_natCast,Complex.norm_ofNat]
        have he : (k:ℝ) ≤ 13 := by exact_mod_cast h
        linarith
      have hz1 := (hB _ hz0).trans (le_abs_self B)
      rw [div_eq_mul_inv,← norm_inv]
      have h1 : 1 ≤ (k:ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      calc
        _ ≤ Q * |B| := mul_le_mul hb hz1 (norm_nonneg _) (by unfold Q;positivity)
        _ ≤ C := le_add_of_nonneg_right zero_le_one
        _ ≤ C * (k:ℝ)^36 := le_mul_of_one_le_right hp.le (one_le_pow₀ h1)
    · let m := k-2
      have hm : 12 ≤ m := by unfold m;omega
      have hm' : 12 ≤ (m:ℝ) := by exact_mod_cast hm
      have h2 : k = m + 2 := by unfold m;omega
      have hi := ih m (by omega) hm
      rw [h2]
      push_cast
      have hs := gamma_step hm' z hz
      push_cast at hs
      refine hs.trans ?_
      calc
        _ ≤ C * (m:ℝ)^36 * (((m:ℝ)+2)/m)^36 :=
          mul_le_mul_of_nonneg_right hi (by positivity)
        _ = _ := by
          rw [mul_assoc,← mul_pow,mul_div_cancel₀ _ (by linarith : (m:ℝ) ≠ 0)]
end WeightStrip

open WeightStrip OMA.S_mo_60880 OMA.R_mo_60880_R1_H2_R1 Complex Filter Metric Set
open scoped MatrixGroups Topology

theorem OMA.solution : OMA.R_mo_60880_R1_H2_R1.H2 := by
  obtain ⟨C,hC,h⟩ := gamma_ratio
  refine ⟨37,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop 12,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2*C))]
    with k hk0 hk1
  intro hk f hf z hr hi
  have hz : ‖z‖ ≤ 35 := by
    refine (norm_le_abs_re_add_abs_im z).trans ?_
    exact (add_le_add (abs_le.mpr ⟨by linarith [hr.1],hr.2⟩)
      (abs_le.mpr hi)).trans (by norm_num)
  have hv : ((k:ℂ)/2+z).re ∈ Icc ((k:ℝ)/2 - 22) ((k:ℝ)/2 + 22) := by
    simp
    constructor <;> linarith [hr.1,hr.2]
  have hΛ := strip_estimate k hk f hf _ hv
  rw [ModularForm.L,norm_mul,norm_div,Complex.norm_ofNat]
  calc
    _ ≤ ‖Gammaℂ ((k:ℂ)/2 + 22)‖ * (2 / ‖Gammaℂ ((k:ℂ)/2 + z)‖) :=
      mul_le_mul_of_nonneg_right hΛ (by positivity)
    _ = 2 * (‖Gammaℂ ((k:ℂ)/2 + 22)‖ / ‖Gammaℂ ((k:ℂ)/2 + z)‖) := by ring
    _ ≤ 2 * (C * (k:ℝ)^36) := mul_le_mul_of_nonneg_left (h k hk0 z hr.1 hz) (by norm_num)
    _ ≤ (k:ℝ) * (k:ℝ)^36 := by rw [← mul_assoc];gcongr
    _ = (k:ℝ)^(37:ℝ) := by
      rw [show (37:ℝ) = (↑(36+1:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      exact (pow_succ' (k:ℝ) 36).symm
