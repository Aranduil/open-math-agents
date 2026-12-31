import OMAStatements.S_oeis_a206248

-- Adapted from the existing transfer-matrix proof.
open OMA.S_oeis_a206248 Finset PowerSeries
private abbrev R := Fin 2 → Fin 4
private abbrev Edge (u v : R) := perm u v = 0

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
private lemma rel (n : ℕ) : 27*a n + a (n+3) = 12*a (n+1) + 4*a (n+2) := by
  have h : ∀ r : R, 27*1 + P (P (P 1)) r = 12*P 1 r + 4*P (P 1) r := by decide +kernel
  simp only [total,step]
  unfold count
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split
  · simpa using h (x 0)
  · simp

private lemma v1 : a 1 = 49 := by simp only [total,step,single]; decide +kernel
private lemma v2 : a 2 = 361 := by simp only [total,step,single]; decide +kernel
private lemma v3 : a 3 = 1600 := by simp only [total,step,single]; decide +kernel

private lemma recA (n : ℕ) : (a (n+4) : ℤ) = 4*a (n+3) + 12*a (n+2) - 27*a (n+1) := by
  have := rel (n+1)
  simp only [Nat.add_assoc,Nat.reduceAdd] at this
  omega

set_option maxHeartbeats 950000 in
private lemma closed (k : ℕ) : (a (k+1) : ℝ)*2^(k+1)*13 =
    (-1 : ℝ)^(k+1)*2^(1+(k+1))*3^(3+(k+1)) +
    (77-20*Real.sqrt 13)*(7-Real.sqrt 13)^(k+1) +
    (7+Real.sqrt 13)^(k+1)*(77+20*Real.sqrt 13) := by
  have hs : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _|_|_|n
    · rw [v1]; push_cast; grind
    · rw [v2]; push_cast; grind
    · rw [v3]; push_cast; grind
    have r : (a (n+4) : ℝ) = 4*a (n+3)+12*a (n+2)-27*a (n+1) := by exact_mod_cast recA n
    have u := ih n (by omega)
    have v := ih (n+1) (by omega)
    have w := ih (n+2) (by omega)
    rw [r]
    simp only [← Nat.add_assoc, pow_succ] at u v w ⊢
    linear_combination 8*w + 48*v - 216*u -
      ((77-20*Real.sqrt 13)*(7-Real.sqrt 13)^(n+1)*(13-Real.sqrt 13) +
       (77+20*Real.sqrt 13)*(7+Real.sqrt 13)^(n+1)*(13+Real.sqrt 13))*hs

theorem OMA.solution : type_of% @OMA.S_oeis_a206248.main := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|_|_|_|n) h <;> first | omega | exact recA n
  · rw [G,eq_mul_inv_iff_mul_eq (by simp)]
    ring_nf
    ext (_|_|_|_|n) <;> simp [← map_ofNat C, coeff_mul_X_pow',coeff_X_pow,coeff_X,v1,v2,v3] <;> try norm_num
    have r : (a (n+4) : ℚ) = 4*a (n+3) + 12*a (n+2) - 27*a (n+1) := by exact_mod_cast recA n
    linear_combination r
  · rintro (_|n) h
    · omega
    rw [zpow_neg,zpow_natCast]
    field_simp
    linear_combination closed n
