import OMAStatements.S_oeis_a368633
import Mathlib

open OMA.S_oeis_a368633
open PowerSeries

namespace P368633

open Finset

-- Reducing modulo two turns squaring into expansion by two.
lemma sq (A : ℤ⟦X⟧) (n : ℕ) :
    ((coeff n (A^2) : ℤ) : ZMod 2) = if Even n then ((coeff (n/2) A : ℤ) : ZMod 2) else 0 := by
  let B := map (Int.castRingHom (ZMod 2)) A
  have h : map (frobenius (ZMod 2) 2) (expand 2 (by decide) B) = B^2 :=
    MvPowerSeries.map_frobenius_expand 2 (by decide)
  have p : ∀ x : ZMod 2, frobenius (ZMod 2) 2 x = x := by decide
  have e := congrArg (coeff n) h
  rw [coeff_map,p,coeff_expand] at e
  simpa only [even_iff_two_dvd,B,← map_pow,coeff_map,Int.coe_castRingHom] using e.symm

lemma rel (A : ℤ⟦X⟧) : IsGF A ↔ coeff 0 A = 1 ∧ ∀ n,
    coeff (n+1) A = (2-(-1)^n)*coeff n (A^2) := by
  have e (P : ℕ → Prop) : (∀ n, P n) ↔ P 0 ∧ ∀ n, P (n+1) :=
    ⟨fun h => ⟨h _,fun _ => h _⟩,fun h n => by cases n; exact h.1; apply h.2⟩
  rw [IsGF, PowerSeries.ext_iff,e, ← map_pow,mul_assoc]
  apply and_congr
  · simp
  apply forall_congr'
  intro n
  rw [map_sub,map_add,coeff_succ_X_mul,coeff_rescale,
    show (2 : ℤ⟦X⟧) = C (2:ℤ) by simp,coeff_C_mul,coeff_succ_X_mul]
  simp [sub_mul]

def b : ℕ → ℤ
  | 0 => 1
  | n + 1 => (2 - (-1) ^ n) * ∑ i : Fin (n + 1), b i * b (n - i)
decreasing_by all_goals (have := i.isLt; omega)

lemma exists_gf : ∃ A, IsGF A := by
  refine ⟨mk b,(rel _).mpr ⟨by rw [coeff_mk,b],?_⟩⟩
  intro n
  simp only [pow_two,coeff_mul,coeff_mk]
  rw [b, Fin.sum_univ_eq_sum_range (fun i => b i * b (n-i)),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

lemma step (A) (h : IsGF A) (n : ℕ) :
    ((coeff (n+1) A : ℤ) : ZMod 2) = if Even n then ((coeff (n/2) A : ℤ) : ZMod 2) else 0 := by
  rw [((rel A).mp h).2, Int.cast_mul, sq]
  rcases neg_one_pow_eq_or ℤ n with h|h <;> rw [h] <;> norm_num
  rw [show (3 : ZMod 2) = 1 by decide, one_mul]

end P368633

open P368633

theorem OMA.solution : type_of% @OMA.S_oeis_a368633.main := by
  refine ⟨exists_gf,?_⟩
  intro A h n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact ⟨fun _ => ⟨0,rfl⟩,fun _ => by rw [((rel A).mp h).1]; decide⟩
    | succ n =>
      rw [← ZMod.intCast_eq_one_iff_odd,step A h n]
      simp only [ite_eq_iff,zero_ne_one,and_false,or_false,ZMod.intCast_eq_one_iff_odd,ih (n/2) (by omega),Nat.even_iff]
      constructor
      · rintro ⟨e,k,hk⟩
        exact ⟨k+1,by rw [pow_succ]; have := Nat.one_le_two_pow (n := k); omega⟩
      rintro ⟨_|k,hk⟩
      · simp at hk
      rw [pow_succ] at hk
      exact ⟨by omega,k,by omega⟩
