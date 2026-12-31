import OMAReductions.R_half_connected_spanning_subgraphs_R1
import Mathlib

-- Credit: @Magicalliuning
-- Uses: #3296440 (yuka30240's two generators, conic and anchor)
-- Source: https://mathoverflow.net/questions/516850
-- Lean proof with OpenAI Codex assistance, adapted from
-- https://github.com/Magicalliuning/math-research-supplements/tree/cbbea7a52e3ebb43e63e49f148900bf05dda63c6/increments/half

/-! Dyadic norm-one units. The two generators are from yuka30240,
Left to Solve #3296440. Independence follows from algebraic integrality. -/
namespace HalfUnits
open Real

theorem s17 : (√17)^2 = 17 := sq_sqrt (by norm_num)

def logs : AddSubgroup ℝ where
  carrier := {r | ∃ (n : ℕ) (a b : ℤ), cosh r * 2^n = a ∧ sinh r * 2^n = b * √17}
  zero_mem' := ⟨0,1,0,by simp,by simp⟩
  neg_mem' := fun ⟨n,a,b,h,k⟩ => ⟨n,a,-b,by simpa,by simp [k]⟩
  add_mem' := by
    rintro r t ⟨n,a,b,h,k⟩ ⟨m,c,d,l,p⟩
    refine ⟨n+m,a*c+17*b*d,a*d+b*c,?_,?_⟩ <;> simp only [cosh_add,sinh_add,pow_add] <;> push_cast
    · linear_combination cosh t*2^m*h+a*l+sinh t*2^m*k+b*√17*p+b*d*s17
    · linear_combination cosh t*2^m*k+b*√17*l+sinh t*2^m*h+a*p

theorem logs_dense : Dense (logs : Set ℝ) := by
  have hc : √(1+(√17/8)^2) = 9/8 := by
    rw [sqrt_eq_iff_mul_self_eq] <;> norm_num [← sq, div_pow]
  refine (dense_addSubgroupClosure_pair_iff.mpr fun ⟨r,h⟩ => ?_).mono
    ((AddSubgroup.closure_le logs).mpr (Set.pair_subset
      (a := arsinh (√17/8)) (b := 2 * arsinh 4)
      ⟨3,9,1,by rw [cosh_arsinh,hc]; norm_num,by rw [sinh_arsinh]; push_cast; ring⟩
      ⟨0,33,8,by norm_num [cosh_two_mul,cosh_arsinh,sinh_arsinh],by norm_num [sinh_two_mul,cosh_arsinh,sinh_arsinh]⟩))
  have q4 : 0 < arsinh 4 := arsinh_pos_iff.mpr four_pos
  have q8 : 0 < arsinh (√17/8) := arsinh_pos_iff.mpr (by positivity)
  have : 0 ≤ r := by exact_mod_cast h ▸ (div_pos q8 (mul_pos two_pos q4)).le
  rw [Rat.cast_def] at h
  lift r.num to ℕ using Rat.num_nonneg.mpr this with m
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have he : r.den * arsinh (√17/8) = (2*m : ℕ) * arsinh 4 := by push_cast at h ⊢; linarith
  have K (c : ℤ) (x : ℝ) (h : exp (r.den * x) = (c+√17)^(2*m)) : IsIntegral ℤ (exp x) :=
    .of_pow r.pos (by
      rw [← exp_nat_mul,h]
      exact ((isIntegral_intCast c).add (.of_pow two_pos (by norm_num; exact isIntegral_natCast 17))).pow _)
  have e : exp (arsinh (√17/8)) + exp (-arsinh (√17/8)) = 9/4 := by
    rw [← arsinh_neg,exp_arsinh,exp_arsinh,neg_sq,hc]; ring
  obtain ⟨k,hk⟩ := ((K 4 (arsinh (√17/8)) (by rw [he,exp_nat_mul,exp_arsinh]; norm_num)).add
    (K (-4) (-arsinh (√17/8)) (by rw [mul_neg,he,← mul_neg,← arsinh_neg,exp_nat_mul,exp_arsinh]; norm_num))).exists_int_iff_exists_rat.mp ⟨9/4,by simpa using e⟩
  rw [e] at hk
  have : 4*k = 9 := by rify; linarith
  omega

theorem small_points : ∀ M : ℕ, ∃ h x y : ℕ, 0 < y ∧ M*y < 2^h ∧ x < 2^h ∧
    17*x^2 = 16*(2^h)^2 + 4*y^2 := by
  intro M
  obtain ⟨r,⟨n,a,b,h,k⟩,h1,h2⟩ := logs_dense.exists_between
    (show -arsinh 4 < arsinh (1/(2*M+4)) - arsinh 4 by norm_num; positivity)
  set t := r+arsinh 4 with ht
  have hA : sinh t * 2^n = (4*a+17*b : ℤ) := by
    rw [ht,sinh_add,sinh_arsinh,cosh_arsinh]; norm_num; linear_combination √17*k+4*h+b*s17
  have hB : cosh t * 2^n = (a+4*b : ℤ) * √17 := by
    rw [ht,cosh_add,sinh_arsinh,cosh_arsinh]; norm_num; linear_combination √17*h+4*k
  have sp : (0:ℝ) < (4*a+17*b : ℤ) := hA ▸ mul_pos (sinh_pos_iff.mpr (by linarith)) (by positivity)
  have cp : (0:ℝ) < (a+4*b : ℤ) := pos_of_mul_pos_left (hB ▸ mul_pos (cosh_pos t) (by positivity)) (sqrt_nonneg 17)
  have sl := sinh_lt_sinh.mpr (show t < arsinh (1/(2*M+4)) by linarith)
  rw [sinh_arsinh,lt_div_iff₀ (by positivity)] at sl
  lift 4*a+17*b to ℕ using by exact_mod_cast sp.le with A
  lift a+4*b to ℕ using by exact_mod_cast cp.le with B
  push_cast at *
  have hl : (A:ℝ)*(2*M+4) < 2^n := by
    rw [← hA,mul_right_comm]; exact mul_lt_of_lt_one_left (by positivity) sl
  have hn : 17*(B:ℝ)^2 = (2^n)^2 + (A:ℝ)^2 := by
    linear_combination (2^n)^2*cosh_sq t-(cosh t*2^n+B*√17)*hB+(sinh t*2^n+A)*hA-(B:ℝ)^2*s17
  have hM : 0 ≤ (M:ℝ)*A := by positivity
  refine ⟨n,4*B,2*A,by exact_mod_cast (by positivity : (0:ℝ) < 2*A),?_,?_,?_⟩
  · exact_mod_cast (by nlinarith : (M:ℝ)*(2*A) < 2^n)
  · exact_mod_cast (lt_of_pow_lt_pow_left₀ 2 (by positivity) (by nlinarith) : (4:ℝ)*B < 2^n)
  · exact_mod_cast (by linear_combination 16*hn : 17*(4*(B:ℝ))^2 = 16*(2^n)^2 + 4*(2*(A:ℝ))^2)

end HalfUnits

theorem OMA.solution : OMA.R_half_connected_spanning_subgraphs_R1.H1 := HalfUnits.small_points
