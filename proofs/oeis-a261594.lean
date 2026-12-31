import OMAStatements.S_oeis_a261594
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

open OMA.S_oeis_a261594 PowerSeries

abbrev K := ZMod 3

lemma digit (n : ℕ) : IsNoDigitTwoBase3 n ↔ n % 3 ≠ 2 ∧ IsNoDigitTwoBase3 (n / 3) := by
  unfold IsNoDigitTwoBase3
  constructor
  · intro h
    refine ⟨by simpa using h 0,fun k => ?_⟩
    simpa only [pow_succ',← Nat.div_div_eq_div_mul] using h (k+1)
  · rintro ⟨a,h⟩ (_|k)
    · simpa using a
    · rw [pow_succ',← Nat.div_div_eq_div_mul]; exact h k

theorem OMA.solution : type_of% @OMA.S_oeis_a261594.main := by
  classical
  intro A h e n
  let f := Int.castRingHom K
  let B := PowerSeries.map f A
  have geo : PowerSeries.map f F261594 = mk fun n => (2:K)^n := by
    have even (k : ℕ) : (2:K)^(k*(k-1)) = 1 := by
      obtain ⟨j,hj⟩ := Nat.even_mul_pred_self k
      rw [hj,← two_mul,pow_mul,show (2:K)^2 = 1 from rfl,one_pow]
    ext i
    simp only [F261594,coeff_map,coeff_mk,map_sum,map_mul,map_pow,map_natCast,map_ofNat,even,mul_one]
    rw [show (2:K) = 1+1 by rfl,add_pow]
    simp
  have inv : B^2 * (1+X) = 1 := by
    rw [show B^2 = PowerSeries.map f F261594 by rw [← e,map_pow],geo]
    ext i
    rw [mul_add,mul_one,map_add,coeff_mk,coeff_one]
    cases i with
    | zero => simp
    | succ i =>
      rw [coeff_succ_mul_X,coeff_mk,pow_succ,if_neg (by omega)]
      rw [← mul_add_one,show (2:K)+1 = 0 by rfl,mul_zero]
  -- Multiplying the inverse identity by B exposes the base-three recursion directly.
  have recB : B = expand 3 (by decide) B * (1+X) := by
    have cube : B^3 = expand 3 (by decide) B := by
      simpa [PowerSeries.expand] using (MvPowerSeries.map_frobenius_expand (f := B) 3 (by decide)).symm
    rw [← cube,pow_succ',mul_assoc,inv,mul_one]
  have digitB (k : ℕ) : coeff k B = if IsNoDigitTwoBase3 k then 1 else 0 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero =>
        rw [coeff_zero_eq_constantCoeff_apply,if_pos (by intro j; simp)]
        rw [← coeff_zero_eq_constantCoeff_apply,show B = PowerSeries.map f A by rfl,
          coeff_map,coeff_zero_eq_constantCoeff_apply,h,map_one]
      | succ k =>
        rw [recB,mul_add,mul_one,map_add,coeff_succ_mul_X,coeff_expand,coeff_expand,
          ih _ (by omega),ih _ (by omega),digit (k+1)]
        by_cases d : 3 ∣ k
        · rw [if_pos d,if_neg (by omega : ¬3 ∣ k+1),zero_add,show k/3 = (k+1)/3 by omega]
          simp [show (k+1)%3 ≠ 2 by omega]
        · rw [if_neg d,add_zero]
          by_cases r : 3 ∣ k+1
          · simp [r,show (k+1)%3 ≠ 2 by omega]
          · simp [r,show (k+1)%3 = 2 by omega]
  have cond : (∃ m, IsNoDigitTwoBase3 m ∧ (n = 9*m ∨ n = 9*m+1 ∨
      n = 9*m+3 ∨ n = 9*m+4)) ↔ IsNoDigitTwoBase3 n := by
    rw [digit n,digit (n/3)]
    constructor
    · rintro ⟨m,hm,t⟩
      exact ⟨by omega,by omega,by rwa [show n/3/3 = m by omega]⟩
    · rintro ⟨_,_,t⟩
      exact ⟨_,t,by omega⟩
  rw [if_congr cond rfl rfl]
  simpa [B,f,coeff_map] using digitB n
