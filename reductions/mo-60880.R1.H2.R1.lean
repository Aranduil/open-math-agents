import OMAReductions.R_mo_60880_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- https://mathoverflow.net/questions/60880
-- Only a zero-free half-plane (H1) is needed from automorphic RH.
-- We use the disk estimate of constantterm/gln, rescaled in the
-- weight aspect. A single disk includes the critical line in its closure.
namespace OMA.R_mo_60880_R1_H2_R1
open OMA.S_mo_60880 Complex Filter Metric Set
open scoped MatrixGroups Topology

/-- The zero-free half-plane for level-one Hecke eigenforms. -/
def H1 : Prop :=
  ∀ (k : ℕ) (hk : 0 < (k:ℤ)) (f : CuspForm 𝒮ℒ (k:ℤ)), NormalizedEigenform k f →
    ∀ s : ℂ, (k:ℝ)/2 < s.re → ModularForm.L (Γ := 𝒮ℒ) hk f s ≠ 0

/-- A polynomial weight bound, uniform in a fixed box. -/
def H2 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ k : ℕ in atTop, ∀ (hk : 0 < (k : ℤ))
    (f : CuspForm 𝒮ℒ (k : ℤ)), NormalizedEigenform k f → ∀ z : ℂ,
    z.re ∈ Icc (-2:ℝ) 22 → z.im ∈ Icc (-13:ℝ) 13 →
    ‖ModularForm.L (Γ := 𝒮ℒ) hk f ((k:ℂ)/2 + z)‖ ≤ (k:ℝ)^A

/-- A local analytic estimate with a zero-free open disk, a bound on
a smaller disk, and a crude bound on a larger one. -/
def H3 : Prop :=
  ∀ m η : ℝ, 1 ≤ m → 0 < η → ∃ K : ℝ, ∀ (f : ℂ → ℂ) (X : ℝ), m ≤ X →
    DifferentiableOn ℂ f (ball 0 4) → (∀ z ∈ ball (0 : ℂ) (5 / 2), f z ≠ 0) →
    Real.exp (-m) ≤ ‖f 0‖ → (∀ z, ‖z‖ ≤ 1 → ‖f z‖ ≤ Real.exp m) →
    (∀ z, ‖z‖ ≤ 3 → ‖f z‖ ≤ Real.exp X) →
    ∀ z, ‖z‖ ≤ 5 / 2 → ‖f z‖ ≤ Real.exp (K + 2 * η * X)

theorem uniform_coeff (k : ℕ) (hk : 0 < (k:ℤ)) (f : CuspForm 𝒮ℒ (k:ℤ))
    (hf : NormalizedEigenform k f) (n : ℕ) :
    ‖coeff k n f / (n:ℂ)^((k:ℂ)/2+2)‖ ≤ 6/5 := by
  let s := (k:ℂ)/2 + 2
  let b (i : ℕ) := coeff k i f / (i:ℂ)^s
  have hs : HasSum b (ModularForm.L (Γ := 𝒮ℒ) hk f s) := by
    simpa [b,coeff,Subgroup.strictWidthInfty_SL2Z] using
      CuspForm.hasSum_L (Γ := 𝒮ℒ) hk f (s := s) (by simp [s])
  let M := sSup (Set.range fun i => ‖b i‖)
  have hs' := hs.summable.norm
  have hm : IsLUB (Set.range fun i => ‖b i‖) M := by
    refine isLUB_csSup (Set.range_nonempty _) ?_
    refine ⟨∑' i, ‖b i‖, ?_⟩
    rintro _ ⟨i,rfl⟩
    exact hs'.le_tsum i (fun _ _ => norm_nonneg _)
  have ub (i : ℕ) : ‖b i‖ ≤ M := hm.1 (Set.mem_range_self i)
  have hp : 1 ≤ M := by simpa [b,hf.1] using ub 1
  have hp' : 0 ≤ M := by linarith
  have sq (i : ℕ) : ‖b i‖^2 ≤ M * (6/5) := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have sn : s ≠ 0 := by
        intro h
        have := congrArg re h
        simp [s] at this
        linarith [Nat.cast_nonneg (α := ℝ) k]
      simp only [b,Nat.cast_zero,zero_cpow sn,div_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
        not_false_eq_true,zero_pow]
      positivity
    have hh := hf.2 i i hi hi
    rw [Nat.gcd_self] at hh
    unfold b
    rw [← norm_pow,div_pow,pow_two (coeff _ _ _),hh,Finset.sum_div]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ d ∈ i.divisors, M * (1/(d:ℝ)^4) := by
        apply Finset.sum_le_sum
        intro d hd
        have dv := (Nat.mem_divisors.mp hd).1
        have hd' : 0 < d := Nat.pos_of_dvd_of_pos dv hi
        have hd0 : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd'.ne'
        let j := i * i / d^2
        have he : ((i:ℂ)^s)^2 = (d:ℂ)^(k-1) * (d:ℂ)^5 * (j:ℂ)^s := by
          have hj : d^2 * j = i * i := Nat.mul_div_cancel' (by rw [sq];exact mul_dvd_mul dv dv)
          rw [pow_two,← natCast_mul_natCast_cpow,← Nat.cast_mul,← hj,Nat.cast_mul,
            natCast_mul_natCast_cpow,Nat.cast_pow,← natCast_cpow_natCast_mul]
          rw [← pow_add,← cpow_natCast,show k-1+5 = k+4 by omega]
          push_cast
          congr 2
          unfold s
          ring
        have he' : (d:ℂ)^(k-1) * coeff k j f / ((i:ℂ)^s)^2 = b j / (d:ℂ)^5 := by
          rw [he]
          unfold b
          have hd1 : (d:ℂ)^(k-1) ≠ 0 := pow_ne_zero _ hd0
          rw [mul_assoc, mul_div_mul_left _ _ hd1, mul_comm,← div_div]
        rw [he',norm_div,norm_pow,Complex.norm_natCast,mul_one_div]
        exact div_le_div₀ hp' (ub j) (by positivity)
          (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ d from hd')) (by norm_num))
      _ = M * ∑ d ∈ i.divisors, 1/(d:ℝ)^4 := (Finset.mul_sum ..).symm
      _ ≤ M * (6/5) := by
        refine mul_le_mul_of_nonneg_left ((hasSum_zeta_four.summable.sum_le_tsum _
          (fun _ _ => by positivity)).trans ?_) hp'
        rw [hasSum_zeta_four.tsum_eq]
        have hx := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 4
        linarith
  have hM : M ≤ Real.sqrt (M * (6/5)) := by
    apply hm.2
    rintro _ ⟨i,rfl⟩
    exact Real.le_sqrt_of_sq_le (sq i)
  have hsq := Real.sq_sqrt (show 0 ≤ M * (6/5) by positivity)
  exact (ub n).trans (by nlinarith [pow_le_pow_left₀ hp' hM 2])

theorem far_right (k : ℕ) (hk : 0 < (k:ℤ)) (f : CuspForm 𝒮ℒ (k:ℤ))
    (hf : NormalizedEigenform k f) (s : ℂ) (hs : (k:ℝ)/2 + 4 ≤ s.re) :
    1/5 ≤ ‖ModularForm.L (Γ := 𝒮ℒ) hk f s‖ ∧ ‖ModularForm.L (Γ := 𝒮ℒ) hk f s‖ ≤ 2 := by
  have sn : s ≠ 0 := by
    intro h
    rw [h,zero_re] at hs
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hd : HasSum (fun i : ℕ => coeff k i f / (i:ℂ)^s)
      (ModularForm.L (Γ := 𝒮ℒ) hk f s) := by
    simpa [coeff,Subgroup.strictWidthInfty_SL2Z] using
      CuspForm.hasSum_L (Γ := 𝒮ℒ) hk f (s := s) (by push_cast;linarith)
  have ht := (hasSum_nat_add_iff' 2).2 hd
  have hz := (hasSum_nat_add_iff' 2).2 hasSum_zeta_two
  norm_num [Finset.sum_range_succ,zero_cpow sn,hf.1] at ht hz
  have h := ht.norm_le_of_bounded (hz.mul_left (6/5)) (by
    intro i
    let n := i + 2
    have hn : 0 < n := by dsimp [n]; omega
    have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hm := div_le_div_of_nonneg_right (uniform_coeff k hk f hf n)
      (show (0:ℝ) ≤ (n:ℝ)^2 by positivity)
    rw [norm_div,norm_natCast_cpow_of_pos hn,div_div] at hm
    rw [show (i:ℂ) + 2 = (n:ℂ) by simp [n], norm_div,norm_natCast_cpow_of_pos hn]
    have he : (n:ℝ)^(((k:ℂ)/2+2).re) * (n:ℝ)^2 ≤ (n:ℝ)^s.re := by
      rw [← Real.rpow_two,← Real.rpow_add (by positivity : 0 < (n:ℝ))]
      apply Real.rpow_le_rpow_of_exponent_le h1
      simp
      linarith
    refine (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) he).trans ?_
    · simpa [n,div_eq_mul_inv] using hm)
  have h' := norm_sub_norm_le (1:ℂ) (ModularForm.L (Γ := 𝒮ℒ) hk f s)
  rw [norm_one,norm_sub_rev] at h'
  have h'' := norm_sub_norm_le (ModularForm.L (Γ := 𝒮ℒ) hk f s) (1:ℂ)
  rw [norm_one] at h''
  constructor <;> linarith [pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2]


theorem main : H1 → H2 → H3 → OMA.R_mo_60880_R1.H2 := by
  intro nonzero poly disc δ hδ
  obtain ⟨A,hA,poly⟩ := poly
  let η := δ/(4*A)
  have hη : 0 < η := by unfold η;positivity
  obtain ⟨C,hC⟩ := disc 5 η (by norm_num) hη
  have ht : Tendsto (fun k : ℕ => Real.log (k:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [poly, ht.eventually (eventually_ge_atTop (5/A)),
    ht.eventually (eventually_ge_atTop (2*C/δ))] with k hkpoly h5 hδk
  intro hk f hf z hx hy
  let g : ℂ → ℂ := fun w => 10 + z.im * I + 4*w
  have gre (w : ℂ) : (g w).re = 10 + 4*w.re := by simp [g]
  have gim (w : ℂ) : (g w).im = z.im + 4*w.im := by simp [g]
  let F (w : ℂ) := ModularForm.L (Γ := 𝒮ℒ) hk f ((k:ℂ)/2 + g w)
  have far (w : ℂ) (hw : ‖w‖ ≤ 1) : 1/5 ≤ ‖F w‖ ∧ ‖F w‖ ≤ 2 := by
    apply far_right k hk f hf
    rw [add_re,gre]
    simp
    linarith [(abs_le.mp (abs_re_le_norm w)).1]
  have cp : 5 ≤ Real.exp 5 := by linarith [Real.add_one_le_exp 5]
  have lower : Real.exp (-5) ≤ ‖F 0‖ := by
    rw [Real.exp_neg]
    exact le_trans (by rw [inv_eq_one_div]; gcongr) (far 0 (by simp)).1
  have upper (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖F w‖ ≤ Real.exp 5 := (far w hw).2.trans (by linarith)
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hu (w : ℂ) (hw : ‖w‖ ≤ 3) : ‖F w‖ ≤ Real.exp (Real.log (k:ℝ) * A) := by
    rw [← Real.rpow_def_of_pos hk']
    apply hkpoly hk f hf
    · rw [gre]
      constructor <;> linarith [abs_le.mp (abs_re_le_norm w) |>.1,abs_le.mp (abs_re_le_norm w) |>.2]
    · rw [gim]
      constructor <;> linarith [hy.1,hy.2,(abs_le.mp (abs_im_le_norm w)).1,
        (abs_le.mp (abs_im_le_norm w)).2]
  have hZ (w : ℂ) (hw : w ∈ ball (0:ℂ) (5/2)) : F w ≠ 0 := by
    apply nonzero k hk f hf
    rw [add_re,gre]
    simp
    linarith [mem_ball_zero_iff.mp hw,(abs_le.mp (abs_re_le_norm w)).1]
  let w : ℂ := ((z.re:ℂ)-10)/4
  have hw : ‖w‖ ≤ 5/2 := by
    have eq : w = (((z.re-10)/4:ℝ):ℂ) := by simp [w]
    rw [eq,norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hgw : g w = z := by
    rw [show g w = (z.re:ℂ) + z.im*I by unfold g w; ring]
    exact re_add_im z
  have hd : Differentiable ℂ F :=
    (CuspForm.differentiable_L (Γ := 𝒮ℒ) hk f).comp
      (show Differentiable ℂ (fun w => (k:ℂ)/2 + g w) by unfold g;fun_prop)
  have h := hC F (Real.log (k:ℝ) * A) ((div_le_iff₀ hA).mp h5)
    hd.differentiableOn hZ lower upper hu w hw
  unfold F at h
  rw [hgw] at h
  refine h.trans ?_
  rw [Real.rpow_def_of_pos hk',Real.exp_le_exp]
  rw [show 2 * η * (Real.log (k:ℝ) * A) = Real.log (k:ℝ) * δ / 2 by
    unfold η
    field_simp
    ring]
  linarith [(div_le_iff₀ hδ).mp hδk]

end OMA.R_mo_60880_R1_H2_R1
