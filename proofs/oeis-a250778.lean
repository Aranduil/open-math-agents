import OMAStatements.S_oeis_a250778

-- Adapted from the existing transfer-matrix proof.
open OMA.S_oeis_a250778 Finset PowerSeries
private abbrev R := Fin 4 → Fin 2
private instance (u v : R) : Decidable (PairOK u v) := by unfold PairOK; infer_instance
private abbrev Edge := PairOK

private abbrev Walk {n : ℕ} (x : Fin (n+1) → R) :=
  ∀ i : Fin n, Edge (x i.castSucc) (x i.succ)

private def count (n : ℕ) (f : R → ℕ) :=
  ∑ x : Fin (n+1) → R, if Walk x then f (x 0) else 0

private def P (f : R → ℕ) (v : R) := ∑ u, if Edge u v then f u else 0

-- Removing the first row transfers its weight to the next.
private lemma step (n : ℕ) (f : R → ℕ) : count (n+1) f = count n (P f) := by
  unfold count
  rw [← (Fin.consEquiv _).sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  change (∑ r : R, if Walk (Fin.cons r x : Fin (n+2) → R) then f r else 0) = _
  have e (r : R) : Walk (Fin.cons r x : Fin (n+2) → R) ↔ Edge r (x 0) ∧ Walk x := by
    simp only [Walk, Fin.forall_fin_succ (n := n), Fin.cons_zero, Fin.castSucc_zero,
      ← Fin.succ_castSucc, Fin.cons_succ]
  by_cases h : Walk x
  · simp only [e,iff_true_intro h,and_true,if_true,P]
  · simp only [e,h,and_false,if_false,sum_const_zero]

private lemma single (f : R → ℕ) : count 0 f = ∑ s, f s := by
  unfold count
  rw [← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp [Walk]

private lemma total (m) : a m = count m 1 := by
  unfold a count
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter]
  rfl

-- It suffices to verify the relation on the first-row weights.
set_option maxHeartbeats 2000000 in
private lemma rel (n : ℕ) : 9*a (n+2) + 14*a (n+4) + a (n+6) = 2*a (n+1) + 16*a (n+3) + 6*a (n+5) := by
  have h : ∀ r : R, 9*P (P 1) r + 14*P (P (P (P 1))) r + P (P (P (P (P (P 1))))) r = 2*P 1 r + 16*P (P (P 1)) r + 6*P (P (P (P (P 1)))) r := by decide +kernel
  simp only [total,step]
  unfold count
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split
  · simpa using h (x 0)
  · simp

private lemma v1 : a 1 = 46 := by simp only [total,step,single]; decide +kernel
private lemma v2 : a 2 = 106 := by simp only [total,step,single]; decide +kernel
private lemma v3 : a 3 = 230 := by simp only [total,step,single]; decide +kernel

private lemma recA (n : ℕ) : (a (n+4) : ℤ) = 4*a (n+3) - 5*a (n+2) + 2*a (n+1) := by
  -- The residual has zero second differences and starts with two zeros.
  induction n using Nat.twoStepInduction with
  | zero => simp only [total,step,single]; decide +kernel
  | one => simp only [total,step,single]; decide +kernel
  | more n h k =>
    have := rel n
    simp only [Nat.add_assoc,Nat.reduceAdd] at *
    omega
 
private lemma closed (k) : (a (k+1) : ℚ) = 2^(5+(k+1))-4*((k+1:ℕ):ℚ)-14 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _|_|_|n
    · norm_num [v1]
    · norm_num [v2]
    · norm_num [v3]
    have h := congrArg (Int.cast : ℤ → ℚ) (recA n)
    push_cast at h
    rw [ih n (by omega),ih (n+1) (by omega),ih (n+2) (by omega)] at h
    simp only [← Nat.add_assoc,pow_succ,Nat.cast_add,Nat.cast_one] at h ⊢
    linear_combination h

theorem OMA.solution : type_of% @OMA.S_oeis_a250778.main := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|_|_|_|n) h <;> first | omega | exact recA n
  · rw [G,eq_mul_inv_iff_mul_eq (by simp)]
    ring_nf
    ext (_|_|_|_|n) <;> simp [← map_ofNat C, coeff_mul_X_pow',coeff_X_pow,coeff_X,v1,v2,v3] <;> try norm_num
    have r : (a (n+4) : ℚ) = 4*a (n+3) - 5*a (n+2) + 2*a (n+1) := by exact_mod_cast recA n
    linear_combination r
  · rintro (_|n) h
    · omega
    exact closed n
