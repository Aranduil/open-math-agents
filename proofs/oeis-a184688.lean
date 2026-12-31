import OMAStatements.S_oeis_a184688

-- Adapted from the existing transfer-matrix proof.
open OMA.S_oeis_a184688 Finset PowerSeries
private abbrev R := Fin 3 → Fin 3
private abbrev Edge (u v : R) := ∀ j : Fin 2, ¬(v j.succ = u j.succ ∧ v j.succ = v j.castSucc)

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

private lemma total (m) : N (m+1) = count m 1 := by
  unfold N count
  have e : {x : Fin (m+1) → R // Good x} ≃ {x : Fin (m+1) → R // Walk x} :=
    Equiv.subtypeEquivRight (by
      intro x
      constructor
      · intro h i j
        have := h i.succ i.castSucc j.succ j.castSucc (by simp) (by simp)
        exact this
      · intro h i i' j j' hi hj
        have hi' : i' < m := by have := i.2; omega
        have hj' : (j' : ℕ) < 2 := by have := j.2; omega
        have e1 : (⟨i', hi'⟩ : Fin m).succ = i := Fin.ext (by simp [hi])
        have e2 : (⟨i', hi'⟩ : Fin m).castSucc = i' := Fin.ext (by simp)
        have e3 : (⟨j', hj'⟩ : Fin 2).succ = j := Fin.ext (by simp [hj])
        have e4 : (⟨j', hj'⟩ : Fin 2).castSucc = j' := Fin.ext (by simp)
        have key := h ⟨i', hi'⟩ ⟨j', hj'⟩
        rw [e1, e2, e3, e4] at key
        exact key)
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter]
  rfl

private lemma recN (n : ℕ) : N (n+3) + 16 * N (n+1) = 22 * N (n+2) := by
  rcases n with _|n
  · simp only [total,step,single]; decide +kernel
  have h : ∀ v, P (P (P 1)) v + 16*P 1 v = 22 * P (P 1) v := by decide +kernel
  simp only [total,step]
  unfold count
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split
  · simpa using h (x 0)
  · simp

private lemma one : N 1 = 27 := by simp only [total,step,single]; decide +kernel
private lemma two : N 2 = 576 := by simp only [total,step,single]; decide +kernel

private lemma scale (n : ℕ) : N (n+1) = 3 * a (n+1) := by
  unfold a
  induction n using Nat.twoStepInduction with
  | zero => rw [one]
  | one => rw [two]
  | more n h k => have := recN n; simp only [Nat.add_assoc,Nat.reduceAdd] at *; omega

private lemma v1 : a 1 = 9 := by simp [a,one]
private lemma v2 : a 2 = 192 := by simp [a,two]

private lemma recA (n : ℕ) : (a (n+3) : ℤ) = 22*a (n+2) - 16*a (n+1) := by
  have := recN n
  have := scale n
  have := scale (n+1)
  have := scale (n+2)
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a184688.main := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|_|_|n) h <;> first | omega | exact recA n
  · rw [G,eq_mul_inv_iff_mul_eq (by simp)]
    ring_nf
    ext (_|_|_|n) <;> simp [← map_ofNat C, coeff_mul_X_pow',coeff_X_pow,coeff_X,v1,v2] <;> try norm_num
    have r : (a (n+3) : ℚ) = 22*a (n+2) - 16*a (n+1) := by exact_mod_cast recA n
    linear_combination r
  · rintro (_|n) h
    · omega
    clear h
    rw [eq_div_iff (by positivity)]
    have hs : Real.sqrt 105 ^ 2 = 105 := Real.sq_sqrt (by norm_num)
    induction n using Nat.twoStepInduction with
    | zero => rw [v1]; push_cast; grind
    | one => rw [v2]; push_cast; grind
    | more n h k =>
      have r : (a (n+3) : ℝ) = 22*a (n+2) - 16*a (n+1) := by exact_mod_cast recA n
      simp only [Nat.add_assoc,Nat.reduceAdd] at *
      rw [r]
      simp only [pow_succ] at h k ⊢
      grind
