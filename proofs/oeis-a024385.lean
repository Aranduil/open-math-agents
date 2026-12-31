import OMAStatements.S_oeis_a024385
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_oeis_a024385

lemma closed (N : ℕ) :
    6 * (stats N).1 = 12 * (N : ℤ) ^ 2 - 6 * (N : ℤ) ∧
    6 * (stats N).2 = 12 * (N : ℤ) ^ 4 - 28 * (N : ℤ) ^ 3 + 15 * (N : ℤ) ^ 2 + (N : ℤ) := by
  induction N with
  | zero => simp [stats]
  | succ N ih =>
    rw [stats]
    constructor <;> push_cast
    · linear_combination ih.1
    · linear_combination ih.2 + (4*(N:ℤ)+1)*ih.1

-- The exact remainder after clearing denominators is only 3(n+1).
lemma value (n : ℕ) (h : 0 < n) : a n = (n : ℤ)^2 + ((n:ℤ)-3)/6 := by
  by_cases e : n = 1
  · subst n
    decide
  obtain ⟨h1,h2⟩ := closed (n+1)
  rw [a,if_neg h.ne']
  generalize (stats (n+1)).1 = A at h1 ⊢
  generalize (stats (n+1)).2 = B at h2 ⊢
  push_cast at h1 h2
  have bound : 3*((n:ℤ)+1) < A := by
    have hn : 2 ≤ (n:ℤ) := by omega
    nlinarith
  have remainder : 6*B = (6*(n:ℤ)^2+n-3)*A + 3*(n+1) := by
    apply mul_left_cancel₀ (show (6:ℤ) ≠ 0 by decide)
    linear_combination 6*h2 - (6*(n:ℤ)^2+n-3)*h1
  rw [← Int.mul_ediv_mul_of_pos B A (show (0:ℤ)<6 by decide),mul_comm 6 A,
    ← Int.ediv_ediv_of_nonneg (by omega),remainder,add_comm,
    Int.add_mul_ediv_right _ _ (by omega),Int.ediv_eq_zero_of_lt (by omega) bound]
  omega

lemma step (n : ℕ) (h : 0 < n) : a (n+6) - a n = 12*(n:ℤ) + 37 := by
  rw [value _ (by omega),value _ h]
  push_cast
  ring_nf
  omega

lemma recurrence (m : ℕ) : a (m+9) = 2*a (m+8)-a (m+7)+a (m+3)-2*a (m+2)+a (m+1) := by
  have t := fun i => step (m+i+1) (by omega)
  have h := t 2
  have g := t 1
  have f := t 0
  push_cast at h g f
  simp only [Nat.add_assoc,Nat.zero_add,Nat.reduceAdd,Nat.add_zero] at h g f
  omega

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a024385.main := by
  constructor
  · rintro (_|_|_|_|_|_|_|_|_|m) h <;> try omega
    exact recurrence m
  · rw [mul_comm]
    ext (_|_|_|_|_|_|_|_|_|m) <;>
      simp [pow_succ,mul_sub,sub_mul,← mul_assoc,coeff_succ_mul_X,
        coeff_X,-eq_intCast,← map_ofNat (C : ℤ →+* _)]
    all_goals try decide
    linear_combination recurrence m
