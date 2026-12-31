import OMAStatements.S_oeis_a232921

-- Adapted from the existing transfer-matrix proof.
open OMA.S_oeis_a232921 Finset PowerSeries
private abbrev R := Fin 3 × Fin 3
private abbrev Edge := ok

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

lemma walks {n : ℕ} (x : Fin (n+1) → R) :
    (∀ i j : Fin (n+1), j.val = i.val + 1 → Edge (x i) (x j)) ↔ Walk x := by
  refine ⟨fun h i => h _ _ rfl,fun h i j d => ?_⟩
  let k : Fin n := ⟨i,by omega⟩
  rw [show j = k.succ from Fin.ext d]
  exact h k

lemma total (n : ℕ) : a (n+1) = count n 1 := by
  rw [a,card_filter]
  exact sum_congr rfl fun x _ => if_congr (walks x) rfl rfl

set_option maxHeartbeats 1200000 in
lemma recA (n : ℕ) : a (n+3) = 2*a (n+2)+2*a (n+1) := by
  have h : ∀ r ∈ (univ : Finset R), (P (P 1)) r = 2*(P 1) r+2*1 := by decide +kernel
  simp only [total,step]
  simp only [count,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split
  · exact h _ (mem_univ _)
  · simp

lemma vals : a 1 = 9 ∧ a 2 = 18 := by
  simp only [total,step,single]
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a232921.main := by
  obtain ⟨v1,v2⟩ := vals
  constructor
  · ring_nf
    ext (_|_|_|n) <;> simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,v1,v2] <;> try norm_num
    have e := congrArg (Nat.cast : ℕ → ℚ) (recA n)
    push_cast at e
    linarith
  · rintro (_|n) h
    · omega
    clear h
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [eq_div_iff (by positivity)]
    induction n using Nat.twoStepInduction with
    | zero => rw [v1]; push_cast; grind
    | one => rw [v2]; push_cast; grind
    | more n h j =>
      have e := congrArg (Nat.cast : ℕ → ℝ) (recA n)
      push_cast at e
      simp only [Nat.add_assoc,Nat.reduceAdd,pow_add] at h j ⊢
      grind
