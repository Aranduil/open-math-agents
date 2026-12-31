import OMAReductions.R_opg_even_vs_odd_latin_squares_R1_H3_R1_H2_R1_H2_R2_H4_R1

-- Credit: @sashaMSU
-- Finite differences as suggested in the parent reduction by @iKzN.
open Finset

private def M {m : ℕ} (c : Fin m → ℤ) (k : ℕ) : ℤ :=
  ∑ s : Fin m → ℤˣ, (∏ j, (s j : ℤ)) * (∑ j, (if s j = -1 then (1:ℤ) else 0) * c j)^k

private theorem splitM {m : ℕ} (c : Fin (m+1) → ℤ) (k : ℕ) :
    M c k = ∑ s : Fin m → ℤˣ, (∏ j, (s j : ℤ)) *
      ((∑ j, (if s j = -1 then (1:ℤ) else 0) * c j.succ)^k -
       ((∑ j, (if s j = -1 then (1:ℤ) else 0) * c j.succ) + c 0)^k) := by
  rw [M, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => ℤˣ)),
    Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  have ne : (1 : ℤˣ) ≠ -1 := by decide
  rw [UnitsInt.univ, Finset.sum_pair ne, mul_sub]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ, if_neg ne, if_true, zero_mul, one_mul, zero_add,
    Units.val_neg, Units.val_one, neg_mul, sub_eq_add_neg, add_comm (c 0)]

private theorem diff_pow (x y : ℤ) (k : ℕ) :
    x^k - (x+y)^k = -∑ i ∈ range k, x^i * y^(k-i) * k.choose i := by
  rw [add_pow, sum_range_succ]
  simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
  ring

private theorem recur {m : ℕ} (c : Fin (m+1) → ℤ) (k : ℕ) :
    M c k = -∑ i ∈ range k, M (fun j : Fin m => c j.succ) i * c 0 ^ (k-i) * k.choose i := by
  rw [splitM]
  simp only [diff_pow, mul_neg, sum_neg_distrib, mul_sum]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold M
  rw [sum_mul, sum_mul]
  apply sum_congr rfl
  intro s _
  ring

-- Below the dimension all moments vanish. Track the next two together.
private theorem moments (m : ℕ) (c : Fin m → ℤ) :
    (∀ k < m, M c k = 0) ∧
    M c m = (-1:ℤ)^m * ↑m.factorial * (∏ j, c j) ∧
    2 * M c (m+1) = (-1:ℤ)^m * ↑(m+1).factorial * (∏ j, c j) * (∑ j, c j) := by
  induction m with
  | zero => simp [M]
  | succ m ih =>
    let d : Fin m → ℤ := fun j => c j.succ
    obtain ⟨low, mid, high⟩ := ih d
    have vanish (k r : ℕ) (hr : r ≤ m) :
        (∑ i ∈ range r, M d i * c 0 ^ (k-i) * k.choose i) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [low i ((mem_range.mp hi).trans_le hr), zero_mul, zero_mul]
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      rw [recur, vanish k k (by omega), neg_zero]
    · rw [recur, sum_range_succ, vanish _ m le_rfl, mid, Nat.choose_succ_self_right,
        Nat.factorial_succ, Fin.prod_univ_succ, Nat.add_sub_cancel_left]
      push_cast
      unfold d
      ring
    · have hbin : ((m+2).choose m : ℤ) * 2 = ((m:ℤ)+2) * (m+1) := by
        have h := Nat.choose_mul_succ_eq (m+1) m
        rw [Nat.choose_succ_self_right, show m + 1 + 1 - m = 2 by omega, Nat.mul_comm] at h
        exact_mod_cast h.symm
      rw [recur, sum_range_succ, sum_range_succ, vanish _ m le_rfl, mid,
        Nat.choose_succ_self_right, show m+1+1-m = 2 by omega, Nat.add_sub_cancel_left,
        Nat.factorial_succ (m+1), Fin.prod_univ_succ, Fin.sum_univ_succ]
      rw [Nat.factorial_succ m] at high ⊢
      push_cast at high ⊢
      unfold d at high ⊢
      rw [pow_succ (-1:ℤ) m]
      linear_combination
        -(c 0 * (↑m + 2)) * high -
        ((-1:ℤ)^m * ↑m.factorial * (∏ j : Fin m, c j.succ) * c 0 ^ 2) * hbin

theorem OMA.solution : OMA.R_opg_even_vs_odd_latin_squares_R1_H3_R1_H2_R1_H2_R2_H4_R1.H1 :=
  fun m c => (moments m c).2.2
