import OMAStatements.S_oeis_a024459
import Mathlib.Tactic.Ring

-- Original Lean proof: @eliayousf.

-- As in the original, strip off the Fibonacci recurrence first.

open Finset PowerSeries

open OMA.S_oeis_a024459

lemma partial_succ (n m : ℕ) :
    weightedSum n (m + 1) = weightedSum n m + fibonacci (m + 1) * lucas (n - m) := by
  simp only [weightedSum, Finset.sum_range_succ]

lemma partial_recur (n m : ℕ) (hm : m ≤ n + 1) :
    weightedSum (n + 2) m = weightedSum (n + 1) m + weightedSum n m := by
  unfold weightedSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [show n + 2 - k = (n - k) + 2 by omega, lucas,
    show n + 1 - k = (n - k) + 1 by omega, mul_add]

private def d (n : ℕ) : ℤ := a (n + 2) - a (n + 1) - a n

lemma d_even (n : ℕ) : d (2 * n) = fibonacci (n + 1) * lucas n := by
  unfold d a
  rw [show (2*n+2+1)/2 = n+1 by omega,
    show (2*n+1+1)/2 = n+1 by omega, show (2*n+1)/2 = n by omega,
    partial_succ (2*n+2), partial_succ (2*n+1), partial_recur (2*n) n (by omega),
    show 2*n+2-n = n+2 by omega, show 2*n+1-n = n+1 by omega, lucas]
  ring

lemma d_odd (n : ℕ) : d (2 * n + 1) = fibonacci (n + 2) * lucas (n + 2) := by
  unfold d a
  rw [show (2*n+1+2+1)/2 = (n+1)+1 by omega,
    show (2*n+1+1+1)/2 = n+1 by omega, show (2*n+1+1)/2 = n+1 by omega,
    partial_succ, partial_recur (2*n+1) (n+1) (by omega),
    show 2*n+1+2-(n+1)=n+2 by omega]
  ring

lemma product_recur (p q : ℕ) :
    fibonacci (p + 3) * lucas (q + 3) =
      2 * (fibonacci (p + 2) * lucas (q + 2)) +
      2 * (fibonacci (p + 1) * lucas (q + 1)) - fibonacci p * lucas q := by
  rw [fibonacci.eq_3 (p+1),lucas.eq_3 (q+1),fibonacci.eq_3 p,lucas.eq_3 q]
  ring

lemma d_recur (n : ℕ) :
    d (n + 6) = 2*d (n + 4) + 2*d (n + 2) - d n := by
  let k := n / 2
  obtain he | ho : n = 2*k ∨ n = 2*k+1 := by omega
  · rw [show n+6=2*(k+3) by omega, show n+4=2*(k+2) by omega,
      show n+2=2*(k+1) by omega, he]
    simp only [d_even]
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using product_recur (k+1) k
  · rw [show n+6=2*(k+3)+1 by omega, show n+4=2*(k+2)+1 by omega,
      show n+2=2*(k+1)+1 by omega, ho]
    simp only [d_odd]
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using product_recur (k+2) (k+2)

theorem OMA.solution : type_of% @OMA.S_oeis_a024459.main := by
  let B : PowerSeries ℤ := (1-X-X^2)*mk a
  have t (i : ℕ) : coeff (i+2) B=d i := by
    simp [B,d,sub_mul,pow_succ,mul_assoc,coeff_succ_X_mul]
  have z : coeff 0 B=0 := by simp [B,coeff_zero_eq_constantCoeff_apply,a,weightedSum]
  have o : coeff 1 B=1 := by
    simp [B,sub_mul,pow_succ,mul_assoc,coeff_succ_X_mul,a,weightedSum,lucas,fibonacci]
  rw [show (1+X^2 : PowerSeries ℤ)*(1+X-X^2)*(1-X-X^2)^2 =
      (1-C 2*X^2-C 2*X^4+X^6)*(1-X-X^2) by simp; ring,mul_assoc]
  change _ * B = _
  ext (_|_|_|_|_|_|_|_|i) <;>
    simp only [sub_mul,add_mul,one_mul,pow_succ,pow_zero,mul_assoc,map_add,map_sub,
      coeff_C_mul,coeff_succ_X_mul,coeff_zero_X_mul,coeff_X,t,o,z] <;> try decide
  simp [d_recur]
  ring
