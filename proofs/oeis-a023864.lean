import OMAStatements.S_oeis_a023864
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

-- Keep the original separation into the common sum and boundary terms.

open OMA.S_oeis_a023864 Finset PowerSeries

private abbrev F (n : ℕ) : ℤ := Nat.fib n

lemma fib_step (n : ℕ) : F (n + 2) = F n + F (n + 1) := by
  exact_mod_cast Nat.fib_add_two (n := n)

private def S (n k : ℕ) : ℤ := ∑ i ∈ Icc 1 k, (i : ℤ) * F (n + 2 - i)

lemma a_eq (n : ℕ) : a023864 n = S n ((n + 1) / 2) := by
  cases n <;> simp [a023864, S]

lemma sum_fib (n k : ℕ) (hk : k ≤ n + 2) :
    S (n + 2) k = S (n + 1) k + S n k := by
  unfold S
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := (Finset.mem_Icc.mp hi).2
  rw [show n + 2 + 2 - i = (n + 2 - i) + 2 by omega,
    show n + 1 + 2 - i = (n + 2 - i) + 1 by omega, fib_step]
  ring

lemma sum_succ (n k : ℕ) :
    S n (k + 1) = S n k + (↑(k + 1) : ℤ) * F (n + 1 - k) := by
  unfold S
  rw [Finset.sum_Icc_succ_top (by omega), show n + 2 - (k + 1) = n + 1 - k by omega]

private def weighted (u : ℤ) (v m : ℕ) : ℤ := ((m : ℤ) + u) * F (m + v)

/-- A linear weight times a Fibonacci shift is annihilated by the square of
the Fibonacci recurrence operator. -/
lemma weighted_rec (u : ℤ) (v m : ℕ) :
    weighted u v (m + 4) - 2 * weighted u v (m + 3) - weighted u v (m + 2) +
      2 * weighted u v (m + 1) + weighted u v m = 0 := by
  simp only [weighted, show m + 4 + v = m + v + 4 by omega,
    show m + 3 + v = m + v + 3 by omega, show m + 2 + v = m + v + 2 by omega,
    show m + 1 + v = m + v + 1 by omega]
  push_cast
  linear_combination ((m : ℤ) + u + 4) * fib_step (m + v + 2) -
    ((m : ℤ) + u + 2) * fib_step (m + v + 1) - ((m : ℤ) + u) * fib_step (m + v)

private def c (n : ℕ) : ℤ :=
  if n % 2 = 0 then weighted 0 0 (n / 2) else weighted 1 2 (n / 2)

lemma c_even (m : ℕ) : c (2 * m) = (m : ℤ) * F m := by
  simp only [c, if_pos (show 2 * m % 2 = 0 by omega),
    show 2 * m / 2 = m by omega, weighted, add_zero]

lemma c_odd (m : ℕ) : c (2 * m + 1) = ((m : ℤ) + 1) * F (m + 2) := by
  simp only [c, if_neg (show (2 * m + 1) % 2 ≠ 0 by omega),
    show (2 * m + 1) / 2 = m by omega, weighted]

/-- Apply the Fibonacci recurrence on the common summation range before adding
the single term from the longer range. -/
lemma a_rec (n : ℕ) : a023864 (n + 2) - a023864 (n + 1) - a023864 n = c (n + 2) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [a_eq, a_eq, a_eq,
      show (2 * m + 2 + 1) / 2 = m + 1 by omega,
      show (2 * m + 1 + 1) / 2 = m + 1 by omega,
      show (2 * m + 1) / 2 = m by omega,
      show 2 * m + 2 = 2 * (m + 1) by omega, c_even,
      show 2 * (m + 1) = 2 * m + 2 by omega]
    have hf := sum_fib (2 * m) (m + 1) (by omega)
    have hs := sum_succ (2 * m) m
    rw [show 2 * m + 1 - m = m + 1 by omega] at hs
    linear_combination hf + hs
  · rw [a_eq, a_eq, a_eq,
      show (2 * m + 1 + 2 + 1) / 2 = m + 2 by omega,
      show (2 * m + 1 + 1 + 1) / 2 = m + 1 by omega,
      show (2 * m + 1 + 1) / 2 = m + 1 by omega,
      show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega, c_odd,
      show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega]
    have hf := sum_fib (2 * m + 1) (m + 1) (by omega)
    have hs := sum_succ (2 * m + 3) (m + 1)
    rw [show 2 * m + 3 + 1 - (m + 1) = m + 3 by omega] at hs
    push_cast at hs ⊢
    linear_combination hf + hs

lemma c_rec (n : ℕ) :
    c (n + 8) - 2 * c (n + 6) - c (n + 4) + 2 * c (n + 2) + c n = 0 := by
  have hs (j : ℕ) : c (n + 2 * j) =
      if n % 2 = 0 then weighted 0 0 (n / 2 + j) else weighted 1 2 (n / 2 + j) := by
    unfold c
    rw [show (n + 2 * j) % 2 = n % 2 by omega, show (n + 2 * j) / 2 = n / 2 + j by omega]
  change c (n + 2 * 4) - 2 * c (n + 2 * 3) - c (n + 2 * 2) +
    2 * c (n + 2 * 1) + c (n + 2 * 0) = 0
  rw [hs 4, hs 3, hs 2, hs 1, hs 0]
  split_ifs <;> exact weighted_rec _ _ _

theorem OMA.solution : type_of% @OMA.S_oeis_a023864.main := by
  have f : (1-X-X^2 : PowerSeries ℤ)*mk a023864=mk c := by
    ext (_|_|n) <;> simp [sub_mul,pow_succ,mul_assoc,coeff_succ_X_mul] <;>
      first | decide | exact a_rec n
  rw [mul_comm (1-X-X^2 : PowerSeries ℤ),mul_assoc,f]
  ext (_|_|_|_|_|_|_|_|k) <;>
    simp [pow_succ,sub_mul,mul_assoc,coeff_succ_X_mul,coeff_X,← map_ofNat (C (R:=ℤ)),
      -eq_intCast,coeff_C_mul] <;> try decide
  linarith [c_rec k]
