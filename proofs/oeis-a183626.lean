import OMAStatements.S_oeis_a183626

-- Adapted from the existing transfer-matrix proof.
open OMA.S_oeis_a183626 Finset PowerSeries
private abbrev R := Fin 4 → Fin 3
private instance (u v : R) : Decidable (BlockOK u v) := by unfold BlockOK; infer_instance
private abbrev Edge := BlockOK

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
private lemma rel (n : ℕ) : 11*a (n+1) + a (n+3) = 6*a n + 6*a (n+2) := by
  have h : ∀ r : R, 11*P 1 r + P (P (P 1)) r = 6*1 + 6*P (P 1) r := by decide +kernel
  simp only [total,step]
  unfold count
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split
  · simpa using h (x 0)
  · simp

private lemma v1 : a 1 = 115 := by simp only [total,step,single]; decide +kernel
private lemma v2 : a 2 = 189 := by simp only [total,step,single]; decide +kernel
private lemma v3 : a 3 = 355 := by simp only [total,step,single]; decide +kernel

private lemma recA (n : ℕ) : (a (n+4) : ℤ) = 6*a (n+3) - 11*a (n+2) + 6*a (n+1) := by
  have := rel (n+1)
  simp only [Nat.add_assoc,Nat.reduceAdd] at this
  omega
 
private lemma closed (k) : a (k+1) = 50 + 7*2^(2+(k+1)) + 3^(1+(k+1)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _|_|_|n
    · rw [v1]; decide
    · rw [v2]; decide
    · rw [v3]; decide
    have h := recA n
    rw [ih n (by omega),ih (n+1) (by omega),ih (n+2) (by omega)] at h
    zify
    push_cast at *
    simp only [← Nat.add_assoc,pow_succ] at h ⊢
    linear_combination h

theorem OMA.solution : type_of% @OMA.S_oeis_a183626.main := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|_|_|_|n) h <;> first | omega | exact recA n
  · rw [G,eq_mul_inv_iff_mul_eq (by simp)]
    ring_nf
    ext (_|_|_|_|n) <;> simp [← map_ofNat C, coeff_mul_X_pow',coeff_X_pow,coeff_X,v1,v2,v3] <;> try norm_num
    have r : (a (n+4) : ℚ) = 6*a (n+3) - 11*a (n+2) + 6*a (n+1) := by exact_mod_cast recA n
    linear_combination r
  · rintro (_|n) h
    · omega
    exact closed n
