import OMAStatements.S_oeis_a183702

namespace OMAA183702Helpers
open OMA.S_oeis_a183702 Finset
abbrev R := Fin 2 → Fin 4

abbrev Edge (u v : R) := BlockOK u v
instance (u v : R) : Decidable (Edge u v) := by unfold Edge BlockOK; infer_instance
abbrev Walk {n : ℕ} (x : Fin (n+1) → R) : Prop := ∀ i : Fin n, Edge (x i.castSucc) (x i.succ)

-- Count walks with a weight at the first column.
def count (n : ℕ) (f : R → ℕ) :=
  ∑ x : Fin (n+1) → R, if Walk x then f (x 0) else 0

def push (f : R → ℕ) (v : R) := ∑ u, if Edge u v then f u else 0

lemma count_succ (n : ℕ) (f : R → ℕ) : count (n+1) f = count n (push f) := by
  unfold count
  rw [← (Fin.consEquiv (fun _ : Fin (n+2) => R)).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  unfold push
  change (∑ r : R, if Walk (Fin.cons r x : Fin (n+2) → R) then f r else 0) = _
  have e (r : R) : Walk (Fin.cons r x : Fin (n+2) → R) ↔ Edge r (x 0) ∧ Walk x := by
    simp only [Walk, Fin.forall_fin_succ (n := n), Fin.cons_zero, Fin.castSucc_zero,
      ← Fin.succ_castSucc, Fin.cons_succ]
  by_cases h : Walk x
  · simp only [e, iff_true_intro h, and_true, if_true]
  · simp only [e, h, and_false, if_false, sum_const_zero]

lemma start (n : ℕ) : a n = count n (fun _ => 1) := by
  unfold a count
  change Nat.card {x : Fin (n+1) → R // Walk x} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

-- Weights after successively prepending columns.
def tab : ℕ → R → ℕ
  | 0 => fun _ => 1
  | i+1 => push (tab i)

lemma tally (i n : ℕ) : a (n+i) = count n (tab i) := by
  induction i generalizing n with
  | zero => exact start n
  | succ i ih =>
    rw [show n+i.succ = n+1+i by omega, ih, count_succ, tab]

lemma small (i : ℕ) : a i = ∑ r, tab i r := by
  have h := tally i 0
  rw [Nat.zero_add] at h
  rw [h, count, ← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp only [Walk, IsEmpty.forall_iff, if_true, Equiv.funUnique_symm_apply]
  rfl

lemma rel : ∀ r : R, tab 3 r = 11 * tab 2 r + 24 * tab 1 r := by decide +kernel

lemma a_rec (n : ℕ) : a (n+3) = 11 * a (n+2) + 24 * a (n+1) := by
  rw [tally 3 n, tally 2 n, tally 1 n]
  simp only [count, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  split_ifs
  · exact rel _
  · simp

lemma a_one : a 1 = 192 := (small 1).trans (by decide +kernel)
lemma a_two : a 2 = 2472 := (small 2).trans (by decide +kernel)

theorem closedT (k : ℕ) :
    2 ^ (k + 2) * Real.sqrt 217 * (a (k + 1) : ℝ) = 3 * ((11 - Real.sqrt 217) ^ (k + 1) * (-73 + 5 * Real.sqrt 217) + (11 + Real.sqrt 217) ^ (k + 1) * (73 + 5 * Real.sqrt 217)) ∧
    2 ^ (k + 3) * Real.sqrt 217 * (a (k + 2) : ℝ) = 3 * ((11 - Real.sqrt 217) ^ (k + 2) * (-73 + 5 * Real.sqrt 217) + (11 + Real.sqrt 217) ^ (k + 2) * (73 + 5 * Real.sqrt 217)) := by
  have hs : Real.sqrt 217 * Real.sqrt 217 = 217 := Real.mul_self_sqrt (by norm_num)
  have r1 : (11 + Real.sqrt 217) ^ 2 = 22 * (11 + Real.sqrt 217) + 96 := by linear_combination hs
  have r2 : (11 - Real.sqrt 217) ^ 2 = 22 * (11 - Real.sqrt 217) + 96 := by linear_combination hs
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [a_one]; push_cast; ring
    · rw [a_two]; push_cast; linear_combination (-30 * Real.sqrt 217) * hs
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have h : ((a (k + 3) : ℕ) : ℝ) = ((11 * a (k + 2) + 24 * a (k + 1) : ℕ) : ℝ) := by rw [a_rec]
    push_cast at h
    rw [show k + 1 + 2 = k + 3 from rfl, h]
    obtain ⟨h1, h2⟩ := ih
    linear_combination (22 : ℝ) * h2 + (96 : ℝ) * h1 -
      3 * (11 - Real.sqrt 217) ^ (k + 1) * (-73 + 5 * Real.sqrt 217) * r2 -
      3 * (11 + Real.sqrt 217) ^ (k + 1) * (73 + 5 * Real.sqrt 217) * r1

end OMAA183702Helpers

open OMA.S_oeis_a183702 OMAA183702Helpers

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a183702.main := by
  refine ⟨fun n hn => ?_, ?_, fun n hn => ?_⟩
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact a_rec k
  · rw [G, eq_mul_inv_iff_mul_eq (by simp)]
    ext (_|_|_|n) <;>
      simp [a_one,a_two,pow_succ,mul_add,mul_sub,← mul_assoc,coeff_succ_mul_X,coeff_X,
        coeff_mul_C,← map_ofNat (C : ℚ →+* _)] <;> try norm_num
    have h := a_rec n
    qify at h
    linear_combination h
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h := (closedT k).1
    have hs : (0 : ℝ) < Real.sqrt 217 := Real.sqrt_pos.mpr (by norm_num)
    have hz : (2 : ℝ) ^ ((-1 : ℤ) - ((k + 1 : ℕ) : ℤ)) = ((2 : ℝ) ^ (k + 2))⁻¹ := by
      rw [show (-1 : ℤ) - ((k + 1 : ℕ) : ℤ) = -((k + 2 : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast]
    rw [hz]
    field_simp
    linear_combination ((1 : ℝ)) * h
