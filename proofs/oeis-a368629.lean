import OMAStatements.S_oeis_a368629
import Mathlib

open OMA.S_oeis_a368629
open PowerSeries

namespace P368629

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

lemma rel (A : ℤ⟦X⟧) : IsGF A ↔ coeff 0 A=1 ∧
    ∀ n, coeff (n+1) A = if Even n then coeff n (A^2) else coeff n (A^4) := by
  have e (P : ℕ → Prop) : (∀ n, P n) ↔ P 0 ∧ ∀ n, P (n+1) :=
    ⟨fun h => ⟨h _,fun _ => h _⟩,fun h n => by cases n; exact h.1; apply h.2⟩
  rw [IsGF, PowerSeries.ext_iff,e,
    show (2 : ℤ⟦X⟧) = C (2:ℤ) by simp,← map_pow,← map_pow]
  apply and_congr
  · rw [coeff_C_mul,map_add,map_add,coeff_C,coeff_zero_X_mul,coeff_zero_X_mul,if_pos rfl]
    omega
  apply forall_congr'
  intro n
  rw [coeff_C_mul,map_add,map_add,coeff_succ_X_mul,coeff_succ_X_mul,coeff_C,if_neg (by omega)]
  simp only [map_add,map_sub,coeff_rescale]
  split_ifs with h
  · rw [h.neg_one_pow]; omega
  rw [(Nat.not_even_iff_odd.mp h).neg_one_pow]; omega

def b : ℕ → ℤ
  | 0 => 1
  | n + 1 => if n % 2 = 0 then ∑ i : Fin (n + 1), b i * b (n - i)
      else ∑ i : Fin (n + 1), (∑ j : Fin (i + 1), b j * b (i - j)) *
        (∑ j : Fin (n - i + 1), b j * b (n - i - j))
decreasing_by all_goals omega

lemma conv (A B : ℤ⟦X⟧) (m) : coeff m (A*B) =
    ∑ i : Fin (m+1), coeff i.val A * coeff (m-i.val) B := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Fin.sum_univ_eq_sum_range (fun i => coeff i A * coeff (m-i) B)]

lemma exists_gf : ∃ A, IsGF A := by
  refine ⟨mk b,(rel _).mpr ⟨by rw [coeff_mk,b],?_⟩⟩
  intro n
  simp only [show mk b ^ 4 = mk b ^ 2 * mk b ^ 2 by ring,pow_two,conv,coeff_mk,Nat.even_iff]
  rw [b]

lemma step (A) (h : IsGF A) (n : ℕ) :
    ((coeff (n+1) A : ℤ) : ZMod 2) = if Even n then ((coeff (n/2) A : ℤ) : ZMod 2) else 0 := by
  obtain ⟨h0,r⟩ := (rel A).mp h
  rw [r]
  split_ifs with e
  · rw [sq,if_pos e]
  rw [show A^4 = (A^2)^2 by ring,sq,if_neg e]

end P368629

open P368629

theorem OMA.solution : type_of% @OMA.S_oeis_a368629.main := by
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
