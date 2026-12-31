import OMAReductions.R_mse_2749067_R1_H1_R1_H2_R1
import Mathlib
open Nat (rec)

-- Credit: @bigdegenenergy

/-!
For `2000 < m <= 10000` with `m + 1` prime we check by kernel computation that `(m + 1)^2` does
not divide `m! + 1`. Values with `m + 1` divisible by `2`, `3` or `5` are skipped, since then
`m + 1` is not prime. The range is split into chunks of `500`.
-/

namespace OMA.P_mse_2749067_R1_H1_R1_H2_R1_H1

/-- `k! % n`, computed with a direct recursor. -/
def fm (n k : ℕ) : ℕ :=
  rec (motive := fun _ => ℕ) (1 % n) (fun j acc => acc * (j + 1) % n) k

theorem fm_eq (n k : ℕ) : fm n k = k.factorial % n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show fm n k * (k + 1) % n = (k + 1).factorial % n
    rw [ih, Nat.mod_mul_mod, Nat.factorial_succ, Nat.mul_comm]

/-- One test: `j + 1` is divisible by `2`, `3` or `5`, or `(j + 1)^2` does not divide `j! + 1`. -/
def step (j : ℕ) : Bool :=
  decide (j % 2 = 1) || decide (j % 3 = 2) || decide (j % 5 = 4) ||
    decide ((fm ((j + 1) ^ 2) j + 1) % ((j + 1) ^ 2) ≠ 0)

/-- All tests for `a + 1 <= j <= a + n`. -/
def chk (a n : ℕ) : Bool :=
  rec (motive := fun _ => Bool) true (fun i acc => acc && step (a + i + 1)) n

theorem chk_sound (a n : ℕ) (h : chk a n = true) (m : ℕ) (h1 : a < m := by omega) (h2 : m ≤ a + n := by omega) :
    step m = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h' : (chk a n && step (a + n + 1)) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_or_ge m (a + n + 1) with hlt | hge
    · exact ih h'.1 (by omega)
    · have : m = a + n + 1 := by omega
      subst this
      exact h'.2

theorem ckd1 (ν0 : _) (h : chk ν0 500 = true := by decide +kernel) :
    chk ν0 500 = true := h

set_option maxHeartbeats 0 in
section
set_option maxRecDepth 100000 in
section
def chk_2000 := ckd1 2000

def chk_2500 := ckd1 2500

def chk_3000 := ckd1 3000

def chk_3500 := ckd1 3500

def chk_4000 := ckd1 4000

def chk_4500 := ckd1 4500

def chk_5000 := ckd1 5000

def chk_5500 := ckd1 5500

def chk_6000 := ckd1 6000

def chk_6500 := ckd1 6500

def chk_7000 := ckd1 7000

def chk_7500 := ckd1 7500

def chk_8000 := ckd1 8000

def chk_8500 := ckd1 8500

def chk_9000 := ckd1 9000

def chk_9500 := ckd1 9500
end
end

theorem all_step (m : ℕ) (h1 : 2000 < m) (h2 : m ≤ 10000) : step m = true := by
  by_cases h2000 : m ≤ 2500
  · exact chk_sound 2000 500 chk_2000 m
  by_cases h2500 : m ≤ 3000
  · exact chk_sound 2500 500 chk_2500 m
  by_cases h3000 : m ≤ 3500
  · exact chk_sound 3000 500 chk_3000 m
  by_cases h3500 : m ≤ 4000
  · exact chk_sound 3500 500 chk_3500 m
  by_cases h4000 : m ≤ 4500
  · exact chk_sound 4000 500 chk_4000 m
  by_cases h4500 : m ≤ 5000
  · exact chk_sound 4500 500 chk_4500 m
  by_cases h5000 : m ≤ 5500
  · exact chk_sound 5000 500 chk_5000 m
  by_cases h5500 : m ≤ 6000
  · exact chk_sound 5500 500 chk_5500 m
  by_cases h6000 : m ≤ 6500
  · exact chk_sound 6000 500 chk_6000 m
  by_cases h6500 : m ≤ 7000
  · exact chk_sound 6500 500 chk_6500 m
  by_cases h7000 : m ≤ 7500
  · exact chk_sound 7000 500 chk_7000 m
  by_cases h7500 : m ≤ 8000
  · exact chk_sound 7500 500 chk_7500 m
  by_cases h8000 : m ≤ 8500
  · exact chk_sound 8000 500 chk_8000 m
  by_cases h8500 : m ≤ 9000
  · exact chk_sound 8500 500 chk_8500 m
  by_cases h9000 : m ≤ 9500
  · exact chk_sound 9000 500 chk_9000 m
  exact chk_sound 9500 500 chk_9500 m

theorem not_dvd_of_prime {d m : ℕ} (hp : (m + 1).Prime) (hm : 2000 < m) (hd : d ∣ m + 1)
    (h1 : d ≠ 1) (h2 : d < 10) : False := by
  rcases hp.eq_one_or_self_of_dvd d hd with h | h <;> omega

end OMA.P_mse_2749067_R1_H1_R1_H2_R1_H1

open OMA.P_mse_2749067_R1_H1_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mse_2749067_R1_H1_R1_H2_R1.H1 := by
  intro m hm hB hp hd
  have hs := all_step m hm hB
  simp only [step, Bool.or_eq_true, decide_eq_true_eq] at hs
  rcases hs with ((hs | hs) | hs) | hs
  · exact not_dvd_of_prime (d := 2) hp hm (Nat.dvd_of_mod_eq_zero (by omega)) (by omega) (by omega)
  · exact not_dvd_of_prime (d := 3) hp hm (Nat.dvd_of_mod_eq_zero (by omega)) (by omega) (by omega)
  · exact not_dvd_of_prime (d := 5) hp hm (Nat.dvd_of_mod_eq_zero (by omega)) (by omega) (by omega)
  · apply hs
    rw [fm_eq, Nat.mod_add_mod]
    exact Nat.mod_eq_zero_of_dvd hd
