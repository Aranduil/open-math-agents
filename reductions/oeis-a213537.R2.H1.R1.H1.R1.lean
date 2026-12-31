import OMAReductions.R_oeis_a213537_R2_H1_R1
import Mathlib

/-!
# Two jump statistics suffice for contact coverage
Credit: @Zihanbubu. Source: https://oeis.org/A213537.
This continues the one-third test and uses the contact picture of
@sunidhiashtekar. Between consecutive contacts track b(k)-k-14, the
landing index if all future jumps had size one. It only moves at
exceptional jumps. We need no individual upper bound on a jump in
terms of its position. Count the exceptions in a truncated excursion
and estimate their second moment instead. Both estimates remain open.
-/

namespace OMA.R_oeis_a213537_R2_H1_R1_H1_R1
open OMA.S_oeis_a213537
open Finset

private def A (k : ℕ) := if k%2=0 then k+7 else k+3

private lemma jump (k : ℕ) : d k = Nat.gcd (A k) (b k) := by
  simp [d,b,A]; split <;> simp_all

private lemma parity (k : ℕ) : b k % 2 = k % 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have p : d k % 2 = 1 := by
      by_contra hn
      have dv : 2 ∣ d k := Nat.dvd_of_mod_eq_zero (by omega)
      rw [jump] at dv
      have s := dv.trans (Nat.gcd_dvd_left (A k) (b k))
      have t := dv.trans (Nat.gcd_dvd_right (A k) (b k))
      unfold A at s
      split at s <;> omega
    have le : b k ≤ b (k+1) := by rw [b];omega
    unfold d at p
    omega

private lemma contact {k : ℕ} (h : k%2=0) (e : b k = 2*k+14) : d k = k+7 := by
  rw [jump,A,if_pos h,e,show 2*k+14=(k+7)*2 by omega,Nat.gcd_mul_right_right]

private lemma eq_step (j : ℕ) : b (j+1) = b j + d j := by
  unfold d
  have h : b j ≤ b (j+1) := by rw [b]; omega
  omega

private lemma pos (j : ℕ) : 0 < d j := by
  rw [jump]
  apply Nat.gcd_pos_of_pos_left
  unfold A
  split <;> omega

private lemma floor_line (j : ℕ) : 2*j+14 ≤ b j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [eq_step]
    have h := parity j
    by_cases e : b j = 2*j+14
    · rw [contact (by omega) e]; omega
    · have := pos j
      omega

private def events (t : ℕ) : Finset ℕ :=
  (Ioo t (4*t+14)).filter fun i =>
    1 < d i ∧ ∀ j ∈ Ioc t i, b j ≠ 2*j+14

def H1 : Prop := ∀ t : ℕ, 30 ≤ t → b t = 2*t+14 →
  (events t).card^2 ≤ 5*t

def H2 : Prop := ∀ t : ℕ, 30 ≤ t → b t = 2*t+14 →
  (∑ i ∈ events t, (d i - 1)^2)^2 ≤ 3*t^3

theorem budget (t : ℕ) (ht : 30 ≤ t) (e : b t = 2*t+14)
    (count : H1) (energy : H2) :
    (∑ i ∈ events t, (d i - 1)) ≤ 2*t := by
  have c := Finset.sum_mul_sq_le_sq_mul_sq (events t)
    (fun _ => (1 : ℕ)) (fun i => d i - 1)
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one] at c
  have v := Nat.mul_le_mul (count t ht e) (energy t ht e)
  rw [← mul_pow] at v
  have r := (Nat.pow_le_pow_left c 2).trans v
  have h : 5*t*(3*t^3) ≤ ((2*t)^2)^2 := by nlinarith [show 0 ≤ t^4 by omega]
  have p := r.trans h
  by_contra! bad
  exact (not_lt_of_ge p) (Nat.pow_lt_pow_left (Nat.pow_lt_pow_left bad (by decide)) (by decide))

private lemma travel (t j : ℕ) (ht : t < j) :
    b j = b (t+1) + (j-(t+1)) + ∑ i ∈ Ico (t+1) j, (d i - 1) := by
  induction j, ht using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [eq_step, ih, Finset.sum_Ico_succ_top (show t+1 ≤ j from hj)]
    have := pos j
    omega

private lemma far (t k : ℕ) (ht : 30 ≤ t) (e : b t = 2*t+14)
    (tk : t < k) (no : ∀ j, t < j → j < k → b j ≠ 2*j+14)
    (count : H1) (energy : H2) : b k ≤ k+4*t+20 := by
  let j := min k (4*t+14)
  let active := (Ico (t+1) j).filter (fun i => 1 < d i)
  have sub : active ⊆ events t := by
    intro i hi
    obtain ⟨hi, s⟩ := mem_filter.mp hi
    obtain ⟨l,u⟩ := mem_Ico.mp hi
    dsimp [j] at u
    refine mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,s, fun m hm => ?_⟩
    obtain ⟨hm₁,hm₂⟩ := mem_Ioc.mp hm
    apply no <;> omega
  have bill : (∑ i ∈ Ico (t+1) j, (d i - 1)) ≤ 2*t := by
    have trim : (∑ i ∈ active, (d i - 1)) =
        ∑ i ∈ Ico (t+1) j, (d i - 1) := by
      refine sum_subset (filter_subset _ _) fun i hi out => ?_
      exact Nat.sub_eq_zero_of_le (le_of_not_gt fun h => out (mem_filter.mpr ⟨hi,h⟩))
    rw [← trim]
    exact (sum_le_sum_of_subset sub).trans (budget t ht e count energy)
  have tj : t < j := by dsimp [j]; omega
  have f := travel t j tj
  rw [eq_step, contact (by have := parity t; omega) e] at f
  have lo := floor_line j
  have cj : j = k := by dsimp [j] at *; omega
  rw [← cj]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a213537_R2_H1_R1.H1 := by
  intro count energy k hk
  by_cases small : k ≤ 30
  · exact ⟨6, by omega, by decide, by decide +kernel, Or.inl (by omega)⟩
  let S := (range k).filter fun t => b t = 2*t+14
  have init : 30 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), by decide +kernel⟩
  let t := S.max' ⟨30,init⟩
  have ht : 30 ≤ t := le_max' S 30 init
  obtain ⟨lt,e⟩ := mem_filter.mp (max'_mem S ⟨30,init⟩)
  have l : t < k := mem_range.mp lt
  have ee : b t = 2*t+14 := e
  have ev := parity t
  refine ⟨t, l, by omega, ee, ?_⟩
  by_cases short : k+7 ≤ 3*(t+7)
  · exact Or.inl short
  have top := far t k ht ee l (by
    intro j a c eq
    exact a.not_ge (le_max' S j (mem_filter.mpr ⟨mem_range.mpr c,eq⟩))) count energy
  exact Or.inr ⟨floor_line k, by omega⟩

end OMA.R_oeis_a213537_R2_H1_R1_H1_R1
