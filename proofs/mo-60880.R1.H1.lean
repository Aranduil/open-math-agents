import OMAReductions.R_mo_60880_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- The diagonal Hecke identity alone bounds the normalized coefficients.
-- If M is the supremum at k/2 + 2, that identity gives M² ≤ M ζ(5).
-- We use ζ(4) in its place and apply ζ(2) to the tail at k/2 + 4.

namespace HansenBound
open Complex OMA.S_mo_60880
open scoped MatrixGroups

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

end HansenBound

open OMA.S_mo_60880 Complex HansenBound
open scoped MatrixGroups

theorem OMA.solution : OMA.R_mo_60880_R1.H1 := by
  refine ⟨1/5,by norm_num,?_⟩
  intro k hk f hf
  let s := (k:ℂ)/2+4
  have sn : s ≠ 0 := by
    intro h
    have := congrArg re h
    simp [s] at this
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hs : HasSum (fun i : ℕ => coeff k i f / (i:ℂ)^s)
      (ModularForm.L (Γ := 𝒮ℒ) hk f s) := by
    simpa [coeff,Subgroup.strictWidthInfty_SL2Z] using
      CuspForm.hasSum_L (Γ := 𝒮ℒ) hk f (s := s) (by simp [s])
  have ht := (hasSum_nat_add_iff' 2).2 hs
  have hz := (hasSum_nat_add_iff' 2).2 hasSum_zeta_two
  norm_num [Finset.sum_range_succ,zero_cpow sn,hf.1] at ht hz
  have h := ht.norm_le_of_bounded (hz.mul_left (6/5)) (by
    intro i
    have h0 : ((i+2:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcp : ((i+2:ℕ):ℂ)^s = ((i+2:ℕ):ℂ)^((k:ℂ)/2+2) * ((i+2:ℕ):ℂ)^2 := by
      rw [show s = (k:ℂ)/2+2+(2:ℕ) by unfold s;push_cast;ring,cpow_add _ _ h0,cpow_natCast]
    have hm := div_le_div_of_nonneg_right (uniform_coeff k hk f hf (i+2))
      (show (0:ℝ) ≤ ((i+2:ℕ):ℝ)^2 by positivity)
    rw [← Complex.norm_natCast (i+2),← norm_pow,← norm_div,div_div] at hm
    rw [← hcp,norm_pow,Complex.norm_natCast] at hm
    simpa [div_eq_mul_inv] using hm)
  have h' := norm_sub_norm_le (1:ℂ) (ModularForm.L (Γ := 𝒮ℒ) hk f s)
  rw [norm_one,norm_sub_rev] at h'
  change 1/5 ≤ ‖ModularForm.L (Γ := 𝒮ℒ) hk f s‖
  linarith [pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2]
