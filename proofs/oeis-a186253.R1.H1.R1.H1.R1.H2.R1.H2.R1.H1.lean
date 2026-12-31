import OMAReductions.R_oeis_a186253_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
For the recurrence of OEIS A186253, a prime value of i + 1 + v i
forces all subsequent positive terms to decrease by one up to the
next zero.  Two such intervals meet at the restart after index 618.
Only the first two steps after that zero need separate treatment.
-/

open OMA.S_oeis_a186253 (v)
open OMA.R_oeis_a186253_R1 (after_positive after_zero)

namespace PrimeIntervals

private theorem constant_sum {p k : ℕ} (hp : p.Prime) (start : k + 1 + v k = p)
    (i : ℕ) (lo : k ≤ i) (hi : i < p) : i + 1 + v i = p := by
  induction i, lo using Nat.le_induction with
  | base => exact start
  | succ i _ ih =>
    have prev := ih (by omega)
    have pos : 0 < v i := by omega
    have div : Nat.gcd (v i) (i + 1) ∣ p := by
      rw [← prev]
      exact dvd_add (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..)
    have unit : Nat.gcd (v i) (i + 1) = 1 := by
      rcases (Nat.dvd_prime hp).mp div with h | h
      · exact h
      · have := Nat.gcd_le_left (i + 1) pos
        omega
    rw [after_positive i pos, unit]
    omega

/-- Compute a starting state with one recursive call per step. -/
private def advance (k a : ℕ) : ℕ → ℕ
  | 0 => a
  | t + 1 => advance (k + 1) (Int.natAbs ((a : ℤ) - (Nat.gcd a (k + 1) : ℤ))) t

private theorem advance_eq (t k : ℕ) : advance k (v k) t = v (k + t) := by
  induction t generalizing k with
  | zero => rfl
  | succ t ih =>
    change advance (k + 1) (v (k + 1)) t = _
    rw [ih, show k + 1 + t = k + (t + 1) by omega]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem start601 : v 601 = 17 := by
  have h : advance 0 1 601 = 17 := by decide +kernel
  exact (advance_eq 601 0).symm.trans h

private theorem first (i : ℕ) (lo : 601 ≤ i) (hi : i < 619) : i + 1 + v i = 619 :=
  constant_sum (k := 601) (by norm_num : Nat.Prime 619) (by rw [start601]) i lo hi

private theorem restart : v 619 = 619 := by
  have h := first 618 (by decide) (by decide)
  exact after_zero 618 (by omega)

private theorem start621 : v 621 = 615 := by
  have h : advance 619 619 2 = 615 := by decide
  have e := advance_eq 2 619
  rw [restart] at e
  exact e.symm.trans h

private theorem next_prime (i : ℕ) (lo : 600 < i) (hi : i ≤ 1200) (pos : 0 < v i)
    (drop : 1 < Nat.gcd (v i) (i + 1)) : (i + 2 + v (i + 1)).Prime := by
  by_cases small : i < 618
  · have h : i + 2 + v (i + 1) = 619 := first (i + 1) (by omega) (by omega)
    rw [h]
    norm_num
  by_cases mid : i = 618
  · subst i
    have := first 618 (by decide) (by decide)
    omega
  by_cases next : i = 619
  · subst i
    rw [restart] at drop
    exact absurd drop (by decide)
  have hp : Nat.Prime 1237 := by norm_num
  have h : i + 2 + v (i + 1) = 1237 :=
    constant_sum (k := 621) hp (by rw [start621]) (i + 1) (by omega) (by omega)
  rwa [h]

end PrimeIntervals

theorem OMA.solution : OMA.R_oeis_a186253_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro i d lo hi pos drop hd _ _ _ small _ divis _
  have hp := PrimeIntervals.next_prime i lo hi pos drop
  rcases (Nat.dvd_prime hp).mp divis with h | h
  · exact absurd h hd.ne_one
  · omega
