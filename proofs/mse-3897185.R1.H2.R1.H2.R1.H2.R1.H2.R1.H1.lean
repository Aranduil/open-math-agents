import OMAReductions.R_mse_3897185_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step mse-3897185.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: GPT-6 (new interval proof and verification)
-- Credit: @walterreade (interval split)
-- Credit: @jagraj28 (statement)
-- Source: https://math.stackexchange.com/questions/3897185
-- Credit: @Value-DD and @danielrjazz (earlier reductions)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b613b148c2f29d82ee715f206f7585c78567b852/reductions/mse-3897185.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b613b148c2f29d82ee715f206f7585c78567b852/reductions/mse-3897185.R1.H2.R1.lean
-- Credit: @pedestrian6 with GPT-6 and @Alex-Bouchet (Fermat checks for preceding intervals)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404061
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386500
-- Source: https://lefttosolve.com/r/176602
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b613b148c2f29d82ee715f206f7585c78567b852/reductions/mse-3897185.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b613b148c2f29d82ee715f206f7585c78567b852/proofs/mse-3897185.R1.H2.R1.H2.R1.H2.R1.H1.lean

namespace MSEPower

def value (i : ℕ) := (i-1)^i+i

-- Every candidate outside the displayed list shares a proper factor
-- with the product of the small primes found by trial division.
def small : ℕ := 675237049622448373736869768576298373611855490902827885612462614319155073087935031819143797979365084888400535645013934521755571595484421885

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem prefilter : ∀ j < 101,
    let n := 613 + 6*j
    let d := Nat.gcd (value n) small
    (1 < d ∧ d < value n) ∨ n ∈ ([631, 637, 679, 691, 727, 769, 799, 979, 1039, 1123, 1129, 1147] : List ℕ) := by
  decide +kernel

def power (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, a =>
    let b := power n k (a/2)
    (b*b*(if a%2 = 1 then 2 else 1)) % n

theorem power_ok {n : ℕ} (hn : 1 < n) (k a : ℕ) (ha : a < 2^k) :
    power n k a = 2^a % n := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero] at ha
    rw [power, show a = 0 by omega, pow_zero, Nat.mod_eq_of_lt hn]
  | succ k ih =>
    rw [pow_succ] at ha
    rw [power, ih (a / 2) (by omega)]
    have eq : 2^a = (2:ℕ)^(a/2) * 2^(a/2) * (if a%2 = 1 then 2 else 1) := by
      rw [← pow_add]
      split
      · rw [← pow_succ, show a/2+a/2+1=a by omega]
      · rw [mul_one, show a/2+a/2=a by omega]
    rw [eq]
    have t := Nat.mod_modEq ((2:ℕ)^(a/2)) n
    exact (t.mul t).mul_right _

theorem fail {v k : ℕ} (hv : 2 < v) (hk : v-1 < 2^k)
    (hc : power v k (v-1) ≠ 1) : ¬ v.Prime := by
  intro hp
  have h : Nat.Coprime 2 v :=
    (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hv)))
  apply hc
  rw [power_ok hp.one_lt _ _ hk, ← Nat.totient_prime hp]
  exact Nat.pow_totient_mod_eq_one hp.one_lt h

set_option maxRecDepth 60000 in
set_option maxHeartbeats 9000000 in
private theorem test631 : ¬ (value 631).Prime := by
  apply fail (k:=5868) (by decide +kernel) (by decide +kernel)
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 9000000 in
private theorem test637 : ¬ (value 637).Prime := by
  apply fail (k:=5933) (by decide +kernel) (by decide +kernel)
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 9000000 in
private theorem test679 : ¬ (value 679).Prime := by
  apply fail (k:=6387) (by decide +kernel) (by decide +kernel)
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 9000000 in
private theorem test691 : ¬ (value 691).Prime := by
  apply fail (k:=6517) (by decide +kernel) (by decide +kernel)
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 9000000 in
private theorem test727 : ¬ (value 727).Prime := by
  apply fail (k:=6910) (by decide +kernel) (by decide +kernel)
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 9000000 in
private theorem test769 : ¬ (value 769).Prime := by
  apply fail (k:=7371) (by decide +kernel) (by decide +kernel)
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 9000000 in
private theorem test799 : ¬ (value 799).Prime := by
  apply fail (k:=7703) (by decide +kernel) (by decide +kernel)
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 9000000 in
private theorem test979 : ¬ (value 979).Prime := by
  apply fail (k:=9726) (by decide +kernel) (by decide +kernel)
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 9000000 in
private theorem test1039 : ¬ (value 1039).Prime := by
  apply fail (k:=10411) (by decide +kernel) (by decide +kernel)
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 9000000 in
private theorem test1123 : ¬ (value 1123).Prime := by
  apply fail (k:=11379) (by decide +kernel) (by decide +kernel)
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 9000000 in
private theorem test1129 : ¬ (value 1129).Prime := by
  apply fail (k:=11448) (by decide +kernel) (by decide +kernel)
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 9000000 in
private theorem test1147 : ¬ (value 1147).Prime := by
  apply fail (k:=11657) (by decide +kernel) (by decide +kernel)
  decide +kernel

theorem progression {n : ℕ} (lo : 608 < n) (hi : n ≤ 1216) (h : n % 6 = 1) :
    ¬(value n).Prime := by
  let j := (n - 613)/6
  have eq : 613 + 6*j = n := by unfold j; omega
  have hf := prefilter j (by unfold j; omega)
  rw [eq] at hf
  rcases hf with hd | he
  · intro hp
    rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left (value n) small) with h | h <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact test631
    · exact test637
    · exact test679
    · exact test691
    · exact test727
    · exact test769
    · exact test799
    · exact test979
    · exact test1039
    · exact test1123
    · exact test1129
    · exact test1147

end MSEPower

theorem OMA.solution : OMA.R_mse_3897185_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi hr
  exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => MSEPower.progression lo hi hr
