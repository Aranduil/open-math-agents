import OMAReductions.R_oeis_a056888_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.IntervalCases

-- Credit: @mikkolaaks0
-- Credit: @PythonProgrammer77 for the support recursion in the preceding
-- window, and @TheBeems for the support criterion.
-- Source: https://oeis.org/A056888

/- The last 1152 digits alone contain at least 999 nonzero digits
throughout this window. Split into twelve-digit blocks so that all
the three-digit lookup indices come from small integers. -/
namespace NinesTail

def supportSize (n : ℕ) : ℕ :=
  ((Nat.digits 10 n).filter fun x => x != 0).length

def step (n : ℕ) : ℕ := if n % 10 = 0 then 0 else 1

theorem expose (n : ℕ) : supportSize n = step n + supportSize (n / 10) := by
  by_cases h : n = 0
  · simp [h, step]
  unfold supportSize
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h]
  by_cases hz : n % 10 = 0
  · simp [step, hz]
  · simp [step, hz, Nat.add_comm]

def low : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, n => step n + low d (n / 10)

theorem low_le (d n : ℕ) : low d n ≤ supportSize n := by
  induction d generalizing n with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    rw [low, expose n]
    exact Nat.add_le_add_left (ih _) _

theorem low_split (a b n : ℕ) :
    low (a + b) n = low a n + low b (n / 10 ^ a) := by
  induction a generalizing n with
  | zero => simp [low]
  | succ a ih =>
    rw [Nat.succ_add, low, ih, low, Nat.div_div_eq_div_mul,
      pow_succ' (10 : ℕ), Nat.add_assoc]

theorem low_mod (n a : ℕ) : low a (n % 10 ^ a) = low a n := by
  induction a generalizing n with
  | zero => rfl
  | succ a ih =>
    rw [low, low, pow_succ' (10 : ℕ), Nat.mod_mul_right_div_self, ih]
    simp only [step, Nat.mod_mul_right_mod]

-- Index i of a base-4 table stores the number of nonzero digits of
-- the zero-padded decimal triple i. Subtract the masks for zero units,
-- tens and hundreds from a table filled with 3. We check all entries.
def table : ℕ :=
  (4 ^ 1000 - 1) - (4 ^ 1000 - 1) / (4 ^ 10 - 1) -
    (4 ^ 1000 - 1) / (4 ^ 100 - 1) * ((4 ^ 10 - 1) / 3) - (4 ^ 100 - 1) / 3

def lookup (i : ℕ) : ℕ := Nat.mod (Nat.shiftRight table (Nat.mul 2 i)) 4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem lookup_checked (i : ℕ) (hi : i < 1000) : lookup i = low 3 i := by
  have check (j : ℕ) (hj : j < 20) :
      (List.range 50).all
        (fun t => decide (lookup (j * 50 + t) = low 3 (j * 50 + t))) = true := by
    interval_cases j <;> decide +kernel
  have h := List.all_eq_true.mp (check (i / 50) (by omega))
    (i % 50) (List.mem_range.mpr (by omega))
  change decide (lookup (i / 50 * 50 + i % 50) = low 3 (i / 50 * 50 + i % 50)) = true at h
  rwa [show i / 50 * 50 + i % 50 = i by omega, decide_eq_true_eq] at h

def triple (n : ℕ) := lookup (Nat.mod n 1000)

theorem triple_eq (n : ℕ) : triple n = low 3 n := by
  exact (lookup_checked (n % 1000) (Nat.mod_lt _ (by decide))).trans (low_mod n 3)

def dozen (n : ℕ) :=
  Nat.add (triple n) (Nat.add (triple (Nat.div n 1000))
    (Nat.add (triple (Nat.div n 1000000)) (triple (Nat.div n 1000000000))))

theorem dozen_eq (n : ℕ) : dozen n = low 12 n := by
  change triple n + (triple (n / 1000) +
    (triple (n / 1000000) + triple (n / 1000000000))) = low (3 + (3 + (3 + 3))) n
  rw [triple_eq, triple_eq, triple_eq, triple_eq,
    low_split 3 9 n, low_split 3 6, low_split 3 3]
  simp only [Nat.div_div_eq_div_mul]
  rfl

def blocks : ℕ → ℕ → ℕ
  | 0, _ => 0
  | b + 1, n => Nat.add (dozen (Nat.mod n 1000000000000)) (blocks b (Nat.div n 1000000000000))

theorem blocks_eq (b n : ℕ) : blocks b n = low (12 * b) n := by
  induction b generalizing n with
  | zero => rfl
  | succ b ih =>
    have e : dozen (Nat.mod n 1000000000000) = low 12 n :=
      (dozen_eq _).trans (low_mod n 12)
    rw [blocks, e, ih, Nat.mul_succ, Nat.add_comm (12 * b), low_split]
    rfl

def tailCount (k : ℕ) : ℕ := blocks 96 (9 ^ k % 10 ^ 1152)

theorem tail_le (k : ℕ) : tailCount k ≤ supportSize (9 ^ k) := by
  unfold tailCount
  rw [blocks_eq, show 12 * 96 = 1152 by decide, low_mod]
  exact low_le _ _

def batch (i : ℕ) : Bool :=
  (List.range 25).all fun j => decide (999 ≤ tailCount (3001 + i * 25 + j))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 32000000 in
theorem checked (i : ℕ) (hi : i < 120) : batch i = true := by
  interval_cases i <;> decide +kernel

theorem window (k : ℕ) (lo : 3000 < k) (hi : k ≤ 6000) : 999 ≤ tailCount k := by
  have h := List.all_eq_true.mp (checked ((k - 3001) / 25) (by omega))
    ((k - 3001) % 25) (List.mem_range.mpr (by omega))
  change decide (999 ≤ tailCount (3001 + (k - 3001) / 25 * 25 + (k - 3001) % 25)) = true at h
  rw [show 3001 + (k - 3001) / 25 * 25 + (k - 3001) % 25 = k by omega,
    decide_eq_true_eq] at h
  exact h

end NinesTail

theorem OMA.solution : OMA.R_oeis_a056888_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k lo hi
  exact lt_of_lt_of_le (by decide : 891 < 999)
    ((NinesTail.window k lo hi).trans (NinesTail.tail_le k))

