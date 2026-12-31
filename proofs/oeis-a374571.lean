import OMAStatements.S_oeis_a374571
import Mathlib

open OMA.S_oeis_a374571
open PowerSeries

namespace P374571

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

lemma rel (A : ℤ⟦X⟧) : IsGF A ↔ coeff 0 A = 1 ∧
    ∀ k : ℕ, coeff (2*k) A = coeff k A ∧ coeff (2*k+1) A = -coeff k (A^2) := by
  have p (P : ℕ → Prop) : (∀ n, P n) ↔ ∀ k, P (2*k) ∧ P (2*k+1) := by
    refine ⟨fun h k => ⟨h _,h _⟩,fun h n => ?_⟩
    obtain ⟨k,rfl|rfl⟩ : ∃ k,n=2*k ∨ n=2*k+1 := ⟨n/2,by omega⟩
    · exact (h k).1
    exact (h k).2
  rw [IsGF, ←coeff_zero_eq_constantCoeff_apply,PowerSeries.ext_iff, p,
    ←expand_apply 2 (by decide),←map_pow]
  apply and_congr Iff.rfl
  apply forall_congr'
  intro k
  simp only [map_sub,coeff_expand,coeff_succ_X_mul]
  simp (disch := omega) only [if_pos,if_neg,Nat.mul_div_cancel_left,zero_sub]
  suffices coeff (2*k) (X * expand 2 (by decide) (A^2)) = 0 by simp only [this,sub_zero]
  cases k
  · simp
  rename_i m
  rw [show 2*(m+1) = 2*m+1+1 by omega,coeff_succ_X_mul,coeff_expand,if_neg (by omega)]

theorem fib_iff (n : ℕ) : Fibbinary n ↔
    ¬ (n.testBit 0 = true ∧ n.testBit 1 = true) ∧ Fibbinary (n / 2) := by
  unfold Fibbinary
  constructor
  · intro H
    refine ⟨H 0, fun i => ?_⟩
    have := H (i + 1)
    rwa [Nat.testBit_add_one, Nat.testBit_add_one n (i + 1)] at this
  · rintro ⟨H0, H⟩ i
    rcases i with _ | i
    · exact H0
    · rw [Nat.testBit_add_one, Nat.testBit_add_one n (i + 1)]
      exact H i

theorem fib_even (k : ℕ) : Fibbinary (2 * k) ↔ Fibbinary k := by
  rw [fib_iff, Nat.mul_div_cancel_left _ (by norm_num), Nat.testBit_zero]
  simp

theorem fib_odd (k : ℕ) : Fibbinary (2 * k + 1) ↔ Even k ∧ Fibbinary k := by
  rw [fib_iff, show (2 * k + 1) / 2 = k by omega, Nat.testBit_zero, Nat.testBit_add_one,
    show (2 * k + 1) / 2 = k by omega, Nat.testBit_zero]
  simp only [decide_eq_true_eq, Nat.even_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

def b (n : ℕ) : ℤ :=
  if n = 0 then 1
  else if n % 2 = 0 then b (n / 2)
  else -∑ i : Fin (n / 2 + 1), b i * b (n / 2 - i)
termination_by n
decreasing_by all_goals omega

theorem b_even (k : ℕ) (hk : 0 < k) : b (2 * k) = b k := by
  rw [b, if_neg (by omega), if_pos (by omega), Nat.mul_div_cancel_left _ (by norm_num)]

theorem b_odd (k : ℕ) : b (2 * k + 1) = -∑ p ∈ antidiagonal k, b p.1 * b p.2 := by
  rw [b, if_neg (by omega), if_neg (by omega), show (2 * k + 1) / 2 = k by omega,
    Fin.sum_univ_eq_sum_range (fun i => b i * b (k - i)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

lemma exists_gf : ∃ A, IsGF A := by
  refine ⟨mk b,(rel _).mpr ⟨by rw [coeff_mk,b];simp,?_⟩⟩
  intro k
  simp only [pow_two,coeff_mul,coeff_mk,b_odd]
  cases k
  · simp
  rename_i m
  simp [b_even (m+1) (by omega)]

end P374571

open P374571

theorem OMA.solution : type_of% @OMA.S_oeis_a374571.main := by
  refine ⟨exists_gf, fun A h n hn => ?_⟩
  clear hn
  obtain ⟨h0,H⟩ := (rel A).mp h
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2*k ∨ n = 2*k+1 := ⟨n/2,by omega⟩
    · rw [(H k).1,fib_even]
      cases k with
      | zero => simp [h0,Fibbinary]
      | succ k => exact ih _ (by omega)
    rw [(H k).2,fib_odd,odd_neg,←ZMod.intCast_eq_one_iff_odd,sq]
    split_ifs with he
    · obtain ⟨m,rfl⟩ := he
      rw [show (m+m)/2=m by omega,ZMod.intCast_eq_one_iff_odd,show m+m=2*m by omega,
        ←(H m).1,ih (2*m) (by omega)]
      simp [even_two_mul]
    simp [he]
