import OMAStatements.S_oeis_a064088
import Mathlib

/-!
OEIS A064088: generalized Catalan numbers with parameter q = 5. Same argument as the earlier proof:
the ballot numbers t(n,m) = (n-m)/n * C(n-1+m, m) satisfy t(n+1,m+1) - t(n+1,m) = t(n,m+1), so
summation by parts gives (1-q) a(n+1) - a(n) = -C(2n,n)/(n+1) * q^(n+1), and eliminating the Catalan
numbers with (n+1) C(2n+2,n+1) = 2 (2n+1) C(2n,n) gives Mathar's recurrence.
-/

open Finset

namespace OMA

open S_oeis_a064088

def t (N m : ℕ) : ℚ := ((N : ℚ) + 1 - m) * (N + m).choose m / (N + 1)

lemma As (N : ℕ) : a (N + 1) = ∑ m ∈ range (N + 1), t N m * 5 ^ m := by
  simp [a,t,sum_div]
  apply sum_congr rfl
  intros
  ring

lemma tr (K m : ℕ) : t (K + 1) (m + 1) - t (K + 1) m = t K (m + 1) := by
  have h := Nat.choose_succ_right_eq (K + 1 + m) m
  rw [Nat.add_sub_cancel] at h
  qify at h
  simp [t,←Nat.add_assoc,Nat.add_right_comm K m 1,Nat.choose_succ_succ]
  field_simp
  linear_combination h

lemma ab (c : ℕ → ℚ) (q : ℚ) (N : ℕ) : (1 - q) * ∑ m ∈ range (N + 1), c m * q ^ m =
    c 0 + ∑ m ∈ range N, (c (m + 1) - c m) * q ^ (m + 1) - c N * q ^ (N + 1) := by
  induction N with
  | zero => simp; ring
  | succ N ih => rw [sum_range_succ, mul_add, ih, sum_range_succ]; ring

lemma e (N : ℕ) : (1 - 5) * a (N + 1) - a N = -(N.centralBinom / ((N : ℚ) + 1)) * 5 ^ (N + 1) := by
  rcases N with _ | K
  · simp [a]
  rw [As, As, ab]
  simp only [tr]
  rw [sum_range_succ (fun m => t K (m + 1) * 5 ^ (m + 1)), sum_range_succ' (fun m => t K m * 5 ^ m)]
  simp [t,Nat.centralBinom_eq_two_mul_choose,two_mul]
  field_simp
  ring

end OMA

open OMA S_oeis_a064088 in
theorem OMA.solution : type_of% @OMA.S_oeis_a064088.main := by
  intro n hn
  obtain ⟨N,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := e (N+1)
  have hc : ((N + 1).centralBinom : ℚ) = 2 * (2 * N + 1) * N.centralBinom / (N + 1) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast (mul_comm _ _).trans N.succ_mul_centralBinom_succ
  rw [hc] at h
  simp only [Nat.reduceSubDiff]
  push_cast at h ⊢
  linear_combination (norm := (field_simp; ring))
    -((N : ℚ)+2)*h + 5*(4*(N : ℚ)+2)*e N
