import OMAStatements.S_oeis_a207318
import Mathlib

open OMA.S_oeis_a207318

-- A telescoping certificate with the common powers of n+1 cancelled.
private def Pc (n k : ℚ) :=
  14*n^3+74*n^2+128*n+72-(27*n^2+93*n+78)*k+(18*n+30)*k^2-4*k^3

private def H (n k : ℕ) : ℚ :=
  Pc n k * k^3 * ((n+2).choose k : ℚ)^3 / ((n+1)*(n+2)^3)

private lemma prev (n k : ℕ) :
    (n.choose k : ℚ) = ((n+1).choose k : ℚ)*(n+1-(k:ℚ))/(n+1) := by
  by_cases h : k ≤ n+1
  · rw [eq_div_iff (by positivity)]
    have e := Nat.choose_mul_succ_eq n k
    qify [h] at e
    exact e
  · simp [Nat.choose_eq_zero_of_lt (show n<k by omega),Nat.choose_eq_zero_of_lt (not_le.mp h)]

private lemma next (n k : ℕ) (h : k ≤ n) :
    (n.choose (k+1) : ℚ) = (n.choose k : ℚ)*(n-(k:ℚ))/(k+1) := by
  rw [eq_div_iff (by positivity)]
  have e := Nat.choose_succ_right_eq n k
  qify [h] at e
  linarith

private lemma term (n k : ℕ) (hk : k ≤ n + 2) :
    8 * ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 3 + (7 * (n : ℚ) ^ 2 + 21 * n + 16) * ((n + 1).choose k : ℚ) ^ 3
      - ((n : ℚ) + 2) ^ 2 * ((n + 2).choose k : ℚ) ^ 3 = H n (k + 1) - H n k := by
  unfold H
  rw [next _ _ hk,prev n k,prev (n+1) k]
  unfold Pc
  push_cast
  field_simp
  ring

private lemma ext_sum (n e : ℕ) : (franel n : ℚ) = ∑ k ∈ Finset.range (n + 1 + e), ((n.choose k : ℚ)) ^ 3 := by
  induction e with
  | zero => unfold franel; push_cast; rfl
  | succ e ih =>
    rw [← add_assoc, Finset.sum_range_succ, ← ih, Nat.choose_eq_zero_of_lt (by omega)]
    simp

private lemma frec (n : ℕ) : ((n : ℚ) + 2) ^ 2 * franel (n + 2) =
    (7 * (n : ℚ) ^ 2 + 21 * n + 16) * franel (n + 1) + 8 * ((n : ℚ) + 1) ^ 2 * franel n := by
  have h := Finset.sum_congr (rfl : Finset.range (n+3) = Finset.range (n+3))
    (fun k hk => term n k (by simp at hk;omega))
  rw [Finset.sum_range_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at h
  simp [H,Nat.choose_eq_zero_of_lt (show n+2<n+3 by omega)] at h
  rw [ext_sum n 2,ext_sum (n+1) 1,ext_sum (n+2) 0]
  simp only [Nat.add_assoc] at h ⊢
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a207318.main := by
  intro n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.reduceSubDiff]
  have step (j : ℕ) : a (j+1) = a j + (-1)^j*franel j :=
    Finset.sum_range_succ _ _
  rw [step (m+2),step (m+1),step m]
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [pow_succ,pow_succ]
  linear_combination (-1:ℚ)^m*frec m
