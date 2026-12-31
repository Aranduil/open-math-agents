import OMAReductions.R_oeis_a186253_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
A bound on the whole terminal phase, valid also for prime terminal divisors.

Write w for the value after a nonunit subtraction g and N for its sum with
the new index. Suppose the countdown reaches d > 1 dividing N, with only
unit subtractions between w and d. Then 5w ≤ N + 20. The key is to rule
out cofactor 3 using both the preceding gcd and the two possible distances
from w to d. This reduces both terminal cases to a test on w alone.
-/

open OMA.S_oeis_a186253 (v)
open OMA.R_oeis_a186253_R1 (after_positive gcd_dvd_landing)
open OMA.R_oeis_a186253_R1_H1_R1 (odd_sum_ge_two)

namespace TerminalPhase

/-- Any divisor of N greater than one bounds the length of the unit run. -/
private theorem gap {d w N q : ℕ}
    (run : ∀ x, d < x → x ≤ w → Nat.gcd x N = 1)
    (big : 1 < q) (div : q ∣ N) : w < d + q := by
  by_contra! h
  have e := Nat.mod_add_div d q
  have m := Nat.mod_lt d (show 0 < q by omega)
  have hx := run (q * (d / q + 1)) (by rw [mul_add, mul_one]; omega)
    (by rw [mul_add, mul_one]; omega)
  have bad := Nat.dvd_gcd (dvd_mul_right q (d / q + 1)) div
  rw [hx] at bad
  exact (by omega : q ≠ 1) (Nat.dvd_one.mp bad)

/-- At cofactor three, g divides 4 or 7. The latter would force a common
factor of 3 in the two inputs of the gcd as well. -/
private theorem exclude_three {a n w d g : ℕ}
    (gcd : Nat.gcd a n = g) (big : 1 < g) (odd : Odd g)
    (step : a = w + g) (lt : d < w) (total : n + 1 + w = d * 3)
    (run : ∀ x, d < x → x ≤ w → Nat.gcd x (n + 1 + w) = 1) : False := by
  have gn : g ∣ n := gcd ▸ Nat.gcd_dvd_right a n
  have ga : g ∣ a := gcd ▸ Nat.gcd_dvd_left a n
  have gw : g ∣ w := by
    rw [step] at ga
    have := Nat.dvd_sub ga (dvd_refl g)
    rwa [Nat.add_sub_cancel] at this
  have three : 3 ∣ n + 1 + w := ⟨d, by omega⟩
  have bound := gap run (by decide : 1 < 3) three
  have small := Nat.dvd_sub (dvd_mul_of_dvd_right gw 3) (dvd_add gn gw)
  rcases (show w = d + 1 ∨ w = d + 2 by omega) with hw | hw
  · rw [show 3 * w - (n + w) = 4 by omega] at small
    have hle := Nat.le_of_dvd (by decide : 0 < 4) small
    have ho := Nat.odd_iff.mp odd
    have h3 : g = 3 := by omega
    rw [h3] at small
    exact (by decide : ¬ 3 ∣ (4 : ℕ)) small
  · rw [show 3 * w - (n + w) = 7 by omega] at small
    have h7 : g = 7 := ((by decide : Nat.Prime 7).eq_one_or_self_of_dvd g small).resolve_left
      (by omega)
    have skip : ∀ x, d < x → x ≤ w → ¬ 3 ∣ x := by
      intro x h₁ h₂ h₃
      have t := Nat.dvd_gcd h₃ three
      rw [run x h₁ h₂] at t
      omega
    have s₁ := skip (d + 1) (by omega) (by omega)
    have s₂ := skip (d + 2) (by omega) (by omega)
    have hd : 3 ∣ d := by omega
    have bad : 3 ∣ Nat.gcd a n := Nat.dvd_gcd (by omega) (by omega)
    rw [gcd, h7] at bad
    omega

theorem terminal_bound {i d : ℕ} (pos : 0 < v i) (big : 1 < Nat.gcd (v i) (i + 1))
    (hd : 1 < d) (odd : Odd (i + 2 + v (i + 1))) (lt : d < v (i + 1))
    (div : d ∣ i + 2 + v (i + 1))
    (run : ∀ x, d < x → x ≤ v (i + 1) → Nat.gcd x (i + 2 + v (i + 1)) = 1) :
    5 * v (i + 1) ≤ i + 2 + v (i + 1) + 20 := by
  have hg : Odd (Nat.gcd (v i) (i + 1)) := by
    have hi : 2 ≤ i := by
      by_contra! h
      interval_cases i
      · exact (by decide : ¬ 1 < Nat.gcd (v 0) (0 + 1)) big
      · exact (by decide : ¬ 0 < v 1) pos
    have prev : Odd (i + 1 + v i) := by
      simpa only [Nat.sub_add_cancel hi] using odd_sum_ge_two (i - 2)
    exact prev.of_dvd_nat (dvd_add (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..))
  have short := gap run hd div
  obtain ⟨q, total⟩ := div
  have qdiv : q ∣ i + 2 + v (i + 1) := ⟨d, total.trans (Nat.mul_comm _ _)⟩
  have qbig : 1 < q := by
    by_contra! h
    have := Nat.mul_le_mul_left d h
    rw [mul_one] at this
    omega
  have qne : q ≠ 3 := by
    intro eq
    subst q
    exact exclude_three rfl big hg (by
      rw [after_positive i pos, Nat.sub_add_cancel (Nat.gcd_le_left (i + 1) pos)]) lt total run
  have q5 : 5 ≤ q := by
    have := Nat.odd_iff.mp (odd.of_dvd_nat qdiv)
    omega
  have hgap := gap run qbig qdiv
  by_cases h : 5 ≤ d
  · have lower : 5 * d + 5 * q ≤ d * q + 25 := by
      nlinarith
    omega
  · have low := Nat.mul_le_mul_left d q5
    omega

/-- On a proper drop, the new value is too large for a terminal divisor. -/
def Wide (i : ℕ) : Prop :=
  0 < v i → 1 < Nat.gcd (v i) (i + 1) → 0 < v (i + 1) →
    i + 2 + v (i + 1) + 20 < 5 * v (i + 1)

/-- Keep the state, a bound at every previous proper drop, and primality
at every previous zero. Here i is the zero-based index of the current state. -/
private def Prefix (i x : ℕ) : Prop :=
  v i = x ∧ ∀ j < i, Wide j ∧ (v j = 0 → (j + 1).Prime)

private theorem advance {i x y : ℕ} (h : Prefix i x) (step : v (i + 1) = y)
    (safe : 0 < x → 1 < Nat.gcd x (i + 1) → 0 < y → i + 2 + y + 20 < 5 * y)
    (zero : x = 0 → (i + 1).Prime) : Prefix (i + 1) y := by
  refine ⟨step, fun j hj => ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
  · exact h.2 j lt
  · unfold Wide
    rw [h.1, step]
    exact ⟨safe, zero⟩

/-- When the sum is prime, all remaining positive states subtract one.
The next reset has its index and value both equal to that sum. -/
private theorem finish {i x p : ℕ} (h : Prefix i x) (eq : i + 1 + x = p)
    (hp : p.Prime) : Prefix p p := by
  induction x generalizing i with
  | zero =>
    rw [Nat.add_zero] at eq
    subst p
    exact advance h (OMA.R_oeis_a186253_R1.after_zero i h.1) (by omega) (fun _ => hp)
  | succ x ih =>
    have hx := h.1
    have cop := Nat.coprime_of_lt_minFac (Nat.succ_ne_zero x)
      (show x + 1 < p.minFac by rw [hp.minFac_eq]; omega)
    have one : Nat.gcd (x + 1) (i + 1) = 1 := by
      rw [← eq] at cop
      rw [Nat.gcd_comm, ← Nat.gcd_add_self_left]
      exact cop.gcd_eq_one
    have step : v (i + 1) = x := by
      rw [after_positive i (by omega), hx, one]
      omega
    exact ih (advance h step (by omega) (by omega)) (by omega)

/-- Simulate k positive steps. Check the size condition at each drop,
then check that the sum we have reached is p. -/
private def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, i, x, p => decide (i + 1 + x = p)
  | k + 1, i, x, p =>
    let g := Nat.gcd x (i + 1)
    let y := x - g
    decide (0 < x ∧ (1 < g → 0 < y → i + 2 + y + 20 < 5 * y)) &&
      scan k (i + 1) y p

private theorem scan_sound {k i x p : ℕ} (h : Prefix i x)
    (test : scan k i x p = true) (hp : p.Prime) : Prefix p p := by
  induction k generalizing i x with
  | zero =>
    simp only [scan, decide_eq_true_eq] at test
    exact finish h test hp
  | succ k ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at test
    have hx := test.1.1
    have step : v (i + 1) = x - Nat.gcd x (i + 1) := by
      rw [after_positive i (h.1.symm ▸ hx), h.1]
    exact ih (advance h step (fun _ => test.1.2) (by omega)) test.2

/-- A product in blocks of 100, shared by all the large primality tests. -/
private def sieve : ℕ → ℕ
  | 0 => 1
  | k + 1 => sieve k * (100 * k + 1).ascFactorial 100

private theorem sieve_eq (k : ℕ) : sieve k = (100 * k).factorial := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sieve, ih, Nat.factorial_mul_ascFactorial, Nat.mul_succ]

private def primeTest (p : ℕ) : Bool :=
  if p ≤ 4500 then decide (Nat.Prime p)
  else decide (p < 4501 ^ 2 ∧ Nat.gcd p (sieve 45) = 1)

private theorem primeTest_sound {p : ℕ} (ok : primeTest p = true) : p.Prime := by
  unfold primeTest at ok
  split at ok
  · exact of_decide_eq_true ok
  next large =>
    obtain ⟨hi, cop⟩ := of_decide_eq_true ok
    rw [sieve_eq] at cop
    by_contra hc
    have big := (Nat.minFac_prime (show p ≠ 1 by omega)).one_lt
    have sq := Nat.minFac_sq_le_self (show 0 < p by omega) hc
    have le : p.minFac ≤ 100 * 45 := by
      by_contra! h
      have h₀ : 4501 ≤ p.minFac := by omega
      have := Nat.mul_le_mul h₀ h₀
      rw [pow_two] at sq
      norm_num at hi
      omega
    have bad := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial (by omega) le)
    rw [cop, Nat.dvd_one] at bad
    omega

/-- Each pair gives a number of explicit steps and the next prime sum.
The list is a witness. All checks, including primality, reduce in the kernel. -/
private def check : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], z, stop => decide (z = stop)
  | (k, p) :: more, z, stop =>
    (scan k z z p && primeTest p) && check more p stop

private theorem check_sound {blocks : List (ℕ × ℕ)} {z stop : ℕ} (h : Prefix z z)
    (test : check blocks z stop = true) : Prefix stop stop := by
  induction blocks generalizing z with
  | nil =>
    simp only [check, decide_eq_true_eq] at test
    rwa [← test]
  | cons block more ih =>
    rcases block with ⟨k, p⟩
    simp only [check, Bool.and_eq_true] at test
    exact ih (scan_sound h test.1.1 (primeTest_sound test.1.2)) test.2

private def blocks : List (ℕ × ℕ) :=
  [(0, 5), (0, 11), (0, 23), (0, 47), (5, 79), (2, 157), (2, 313), (8, 619),
   (2, 1237), (2, 2473), (29, 4909), (2, 9817), (17, 19603), (8, 39199),
   (78, 78193), (179, 156019), (218, 311347), (14, 622669), (578, 1244149),
   (293, 2487739), (116, 4975111), (2, 9950221), (11, 19900399)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked : check blocks 2 19900399 = true := by
  decide +kernel

theorem initial_range (i : ℕ) (hi : i < 19900399) :
    Wide i ∧ (v i = 0 → (i + 1).Prime) := by
  have base : Prefix 0 1 := ⟨rfl, by intro j hj; omega⟩
  have two : Prefix 2 2 := finish base rfl (by decide)
  exact (check_sound two checked).2 i hi

/-- The same test covers the two kinds of terminal divisors and also
forces the small-factor condition in the other branch of R1. Thus only
a lower bound after proper drops beyond the checked range would suffice. -/
theorem root_of_tail (tail : ∀ i, 19900399 ≤ i → Wide i) :
    ∀ k, v k = 0 → (k + 1).Prime := by
  have all : ∀ i, Wide i := by
    intro i
    rcases lt_or_ge i 19900399 with h | h
    · exact (initial_range i h).1
    · exact tail i h
  apply OMA.R_oeis_a186253_R1.main
  · apply OMA.R_oeis_a186253_R1_H1_R1.main
    · intro i d pos big prime _ odd _ lt _ div run
      exact False.elim ((all i pos big (by omega)).not_ge
        (terminal_bound pos big prime.one_lt odd lt div run))
    · intro i d pos big hd _ _ odd _ lt _ div run
      exact False.elim ((all i pos big (by omega)).not_ge
        (terminal_bound pos big (by omega) odd lt div run))
  · intro i
    dsimp only
    intro big proper composite
    have pos : 0 < v i := by omega
    rw [← after_positive i pos] at composite ⊢
    have hx : 0 < v (i + 1) := by rw [after_positive i pos]; omega
    have size := all i pos big hx
    have low : 5 ≤ v (i + 1) := by omega
    have sq := Nat.minFac_sq_le_self (show 0 < i + 2 + v (i + 1) by omega) composite
    have mul := Nat.mul_le_mul_right (v (i + 1)) low
    nlinarith

end TerminalPhase

theorem OMA.solution : OMA.R_oeis_a186253_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro i d _ hi pos big hd _ _ odd _ lt _ div run
  have bound := TerminalPhase.terminal_bound pos big (by omega) odd lt div run
  have wide := (TerminalPhase.initial_range i (by omega)).1
  exact False.elim ((wide pos big (by omega)).not_ge bound)

