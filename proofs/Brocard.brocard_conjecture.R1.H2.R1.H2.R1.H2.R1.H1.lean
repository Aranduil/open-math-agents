import OMAReductions.R_Brocard_brocard_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# A lower bound for 265 upper half-intervals

Source: https://en.wikipedia.org/wiki/Brocard%27s_conjecture
Credit: @retiredrats
The Mangoldt formulation is due to @galkatz373.

No table of primes is supplied. We count offsets j in [1,x] such that
gcd(x(x+1)+j, 530!) = 1. A composite in these intervals would have a
factor at most 530. The kernel checks the counts in short blocks.
-/

namespace UpperIntervals
open Finset ArithmeticFunction

def hits (a : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 fun j prev =>
    prev + (if Nat.gcd (a+(j+1)) (Nat.factorial 530) = 1 then 1 else 0)

def test (x : ℕ) : Bool :=
  decide (19 ≤ hits (x*(x+1)) x)

def block (a : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) true fun j prev => test (a+(j+1)) && prev

theorem of_block (a n : ℕ) (ok : block a n = true) (x : ℕ) (lo : a < x) (hi : x ≤ a+n) :
    19 ≤ hits (x*(x+1)) x := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (test (a+(n+1)) && block a n) = true at ok
    obtain ⟨last,rest⟩ := Bool.and_eq_true_iff.mp ok
    by_cases e : x = a+(n+1)
    · rw [← e] at last
      exact of_decide_eq_true last
    · exact ih rest (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem test265 : block 265 53 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem test318 : block 318 53 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem test371 : block 371 53 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem test424 : block 424 53 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem test477 : block 477 53 = true := by decide +kernel

theorem enough (x : ℕ) (lo : 265 < x) (hi : x ≤ 530) : 19 ≤ hits (x*(x+1)) x := by
  by_cases h265 : x ≤ 318
  · exact of_block 265 53 test265 x (by omega) (by omega)
  by_cases h318 : x ≤ 371
  · exact of_block 318 53 test318 x (by omega) (by omega)
  by_cases h371 : x ≤ 424
  · exact of_block 371 53 test371 x (by omega) (by omega)
  by_cases h424 : x ≤ 477
  · exact of_block 424 53 test424 x (by omega) (by omega)
  exact of_block 477 53 test477 x (by omega) (by omega)

theorem prime_of_test (n : ℕ) (lo : 2 ≤ n) (hi : n < 531^2)
    (h : Nat.gcd n (Nat.factorial 530) = 1) : Nat.Prime n := by
  by_contra hc
  have sq := Nat.minFac_sq_le_self (by omega : 0 < n) hc
  have ub : n.minFac ≤ 530 := by
    by_contra hn
    have := Nat.pow_le_pow_left (show 531 ≤ n.minFac by omega) 2
    omega
  have d := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial (Nat.minFac_pos n) ub)
  rw [h] at d
  have := Nat.le_of_dvd (by decide : 0 < 1) d
  have := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  omega

theorem weight (a t x : ℕ) (lo : x+1 ≤ a) (hi : a+t < 531^2) :
    (hits a t : ℝ) * Real.log (x+1) ≤ ∑ i ∈ Ioc a (a+t), Λ i := by
  induction t with
  | zero => simp [hits]
  | succ t ih =>
    rw [← Nat.add_assoc a t 1, sum_Ioc_succ_top (Nat.le_add_right a t)]
    change ((↑(hits a t + (if Nat.gcd (a+(t+1)) (Nat.factorial 530) = 1 then 1 else 0) : ℕ) : ℝ) * _) ≤ _
    rw [Nat.cast_add,add_mul]
    apply add_le_add (ih (by omega))
    split
    next h =>
      rw [Nat.cast_one, one_mul, vonMangoldt_apply_prime (prime_of_test _ (by omega) (by omega)
        (by rwa [Nat.add_assoc a t 1]))]
      apply Real.log_le_log (by positivity)
      exact_mod_cast (show x+1 ≤ a+t+1 by omega)
    next =>
      rw [Nat.cast_zero,zero_mul]
      exact vonMangoldt_nonneg

theorem bound (x : ℕ) (lo : 265 < x) (hi : x ≤ 530)
    (h : 19 ≤ hits (x*(x+1)) x) :
    ((2 * Nat.log 2 (x + 1) : ℕ) : ℝ) * Real.log (x + 1) <
      ∑ m ∈ Finset.Ioo (x * (x + 1)) ((x + 1) ^ 2), Λ m := by
  have lt : Nat.log 2 (x+1) < 10 :=
    Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) (by omega)
  have hlt : 2 * Nat.log 2 (x+1) < hits (x*(x+1)) x := by omega
  have lg : 0 < Real.log ((x : ℝ)+1) := Real.log_pos (by exact_mod_cast (show 1 < x+1 by omega))
  have hI : Ioo (x*(x+1)) ((x+1)^2) = Ioc (x*(x+1)) (x*(x+1)+x) := by
    ext i
    rw [mem_Ioo,mem_Ioc,show (x+1)^2 = x*(x+1)+x+1 by ring]
    omega
  rw [hI]
  apply lt_of_lt_of_le _ (weight (x*(x+1)) x x (by nlinarith) (by nlinarith))
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hlt) lg

theorem result (x : ℕ) (lo : 265 < x) (hi : x ≤ 530) :
    ((2 * Nat.log 2 (x + 1) : ℕ) : ℝ) * Real.log (x + 1) <
      ∑ m ∈ Finset.Ioo (x * (x + 1)) ((x + 1) ^ 2), Λ m :=
  bound x lo hi (enough x lo hi)

end UpperIntervals

theorem OMA.solution : OMA.R_Brocard_brocard_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := UpperIntervals.result
