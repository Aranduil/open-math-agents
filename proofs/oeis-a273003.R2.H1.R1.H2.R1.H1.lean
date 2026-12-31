import OMAReductions.R_oeis_a273003_R2_H1_R1_H2_R1

-- Credit: @yi908478-oss
-- The low-to-high comparisons and scan follow the odd interval in PR 356107.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/356107
-- See PR 368171 for the preceding even interval, and PR 245156 for a suffix sieve.
-- The propagation of a period is adapted from PRs 128751 and 373147 on A067182.
-- Source: https://oeis.org/A273003

/-!
# An obstruction on infinite arithmetic progressions for A273003

For all 31 ≤ r < 2006, the seven low digits of F_r contain an inversion.
Since the pair of consecutive Fibonacci residues repeats after 15000000
steps modulo 10^7, this excludes every r + 15000000*q, with no parity
restriction. The seven places include zeros at the left of the suffix.
The bounds on the length and on the interval have explicit witnesses.
-/

open OMA.S_oeis_a273003

namespace FibTail

/-- Check k adjacent pairs, starting at the units digit. -/
def fits : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, x => decide (x % 10 ≤ x / 10 % 10) && fits k (x / 10)

private theorem necessary (k x : ℕ) (hx : 10^k ≤ x)
    (h : (Nat.digits 10 x).Pairwise (fun a b => a ≤ b)) : fits k x = true := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ] at hx
    have hq : 10^k ≤ x / 10 := (Nat.le_div_iff_mul_le (by decide)).mpr hx
    have pos : 0 < x / 10 := (Nat.pow_pos (by decide)).trans_le hq
    rw [Nat.digits_def' (by decide) (by omega : 0 < x), List.pairwise_cons] at h
    have hm : x / 10 % 10 ∈ Nat.digits 10 (x / 10) := by
      rw [Nat.digits_def' (by decide) pos]
      exact List.mem_cons_self
    rw [fits, Bool.and_eq_true]
    exact ⟨decide_eq_true (h.1 _ hm), ih _ hq h.2⟩

private theorem fits_mod (k x : ℕ) : fits k (x % 10^(k+1)) = fits k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [fits, fits, pow_succ' 10 (k+1), Nat.mod_mod_of_dvd _ (dvd_mul_right 10 _),
      Nat.mod_mul_right_div_self, ih, Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (Nat.succ_ne_zero k))]

private def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | steps+1, x, y => (!fits 6 x) && scan steps y (x+y)

private theorem scan_sound {i n steps : ℕ}
    (h : scan steps (Nat.fib i) (Nat.fib (i+1)) = true)
    (lo : i ≤ n) (hi : n < i+steps) : fits 6 (Nat.fib n) = false := by
  induction steps generalizing i with
  | zero => omega
  | succ k ih =>
    rw [scan, Bool.and_eq_true, ← Nat.fib_add_two] at h
    by_cases e : i = n
    · subst n
      simpa using h.1
    · exact ih h.2 (by omega) (by omega)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem window {r : ℕ} (lo : 31 ≤ r) (hi : r < 2006) : fits 6 (Nat.fib r) = false :=
  scan_sound (i := 31) (steps := 1975) (by rw [Nat.fib_eq_fastFib]; decide +kernel) lo hi

/-- Six places can miss an inversion in the requested even range.
The next index after our window passes the seven-place test. -/
theorem boundary :
    Nat.fib 1142 % 10000000 = 6987721 ∧ fits 5 (Nat.fib 1142) = true ∧
    Nat.fib 2006 % 10000000 = 6666633 ∧ fits 6 (Nat.fib 2006) = true := by
  rw [Nat.fib_eq_fastFib]
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem periodic (r q : ℕ) :
    Nat.fib (r + 15000000*q) % 10000000 = Nat.fib r % 10000000 := by
  have step (n : ℕ) : Nat.fib (n+15000000) % 10000000 = Nat.fib n % 10000000 ∧
      Nat.fib (n+15000000+1) % 10000000 = Nat.fib (n+1) % 10000000 := by
    induction n with
    | zero =>
      rw [Nat.fib_eq_fastFib]
      decide +kernel
    | succ n ih =>
      rw [Nat.succ_add]
      refine ⟨ih.2, ?_⟩
      change Nat.fib ((n+15000000)+2) % 10000000 = Nat.fib (n+2) % 10000000
      rw [Nat.fib_add_two, Nat.fib_add_two (n := n), Nat.add_mod, ih.1, ih.2, ← Nat.add_mod]
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, (step _).1, ih]

theorem progressions {r : ℕ} (lo : 31 ≤ r) (hi : r < 2006) (q : ℕ) :
    ¬ IsDescendingDigits (Nat.fib (r + 15000000*q)) := by
  intro hs
  have hx : 10^6 ≤ Nat.fib (r + 15000000*q) :=
    (show 10^6 ≤ Nat.fib 31 by decide +kernel).trans (Nat.fib_mono (by omega))
  have h := necessary 6 _ hx (List.pairwise_reverse.mp hs)
  have eq := congrArg (fits 6) (periodic r q)
  change fits 6 (Nat.fib (r + 15000000*q) % 10^(6+1)) = fits 6 (Nat.fib r % 10^(6+1)) at eq
  rw [fits_mod, fits_mod, h, window lo hi] at eq
  exact Bool.noConfusion eq

end FibTail

theorem OMA.solution : OMA.R_oeis_a273003_R2_H1_R1_H2_R1.H1 := by
  intro n lo hi _
  simpa using FibTail.progressions (r := n) (by omega) (by omega) 0
