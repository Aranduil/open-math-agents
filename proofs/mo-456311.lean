import OMAStatements.S_mo_456311
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Polynomial OMA.S_mo_456311

-- The lower factors give a falling factorial. Each upper factor adds a minus sign.
private lemma factors (j k : ℕ) :
    ∏ m ∈ (range (j+k+1)).erase j, ((j:ℚ)-m) =
      (-1)^k * j.factorial * k.factorial := by
  induction k with
  | zero =>
    rw [add_zero,range_add_one,erase_insert (by simp)]
    simp only [pow_zero,one_mul,Nat.factorial_zero,Nat.cast_one,mul_one]
    rw [← Nat.descFactorial_self j,Nat.descFactorial_eq_prod_range,Nat.cast_prod]
    exact prod_congr rfl fun m h => (Nat.cast_sub (mem_range.mp h).le).symm
  | succ k ih =>
    rw [← Nat.add_assoc,range_add_one,erase_insert_of_ne (by omega),
      prod_insert (by simp),ih,Nat.factorial_succ]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_mo_456311.main := by
  intro n i j
  let L := fun b : Fin (n+1) => ∏ m ∈ (range (n+1)).erase b.val, (X - C (m:ℚ))
  let c := fun b : Fin (n+1) => (-1:ℚ)^(n-b.val)/(b.val.factorial*(n-b.val).factorial)
  suffices h : M n * Matrix.of (fun a b : Fin (n+1) => c b * (L b).coeff a.val) = 1 by
    rw [Matrix.inv_eq_right_inv h]
    rfl
  ext a b
  have d : (L b).natDegree < n+1 := by
    refine (natDegree_prod_le _ _).trans_lt ?_
    simp only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_range.mpr b.isLt),card_range]
    omega
  have e : (M n * Matrix.of (fun a b : Fin (n+1) => c b * (L b).coeff a.val)) a b =
      c b * (L b).eval (a.val:ℚ) := by
    rw [Matrix.mul_apply,eval_eq_sum_range' d,mul_sum,← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun k _ => by simp only [M,Matrix.of_apply]; ring
  rw [e,Matrix.one_apply]
  simp only [L,eval_prod,eval_sub,eval_X,eval_C]
  split_ifs with h
  · subst a
    have t := factors b.val (n-b.val)
    rw [Nat.add_sub_of_le (show b.val ≤ n by omega)] at t
    rw [t]
    unfold c
    field_simp
    rw [← pow_mul,mul_comm,pow_mul]
    norm_num
  · rw [prod_eq_zero (i := a.val) (mem_erase.mpr ⟨fun e => h (Fin.ext e),
      mem_range.mpr a.isLt⟩) (by simp),mul_zero]
