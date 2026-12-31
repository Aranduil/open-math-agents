import OMAStatements.S_oeis_a250846

-- Adapted from the existing transfer-matrix proof.
open OMA.S_oeis_a250846 Finset PowerSeries
private abbrev R := Fin 2 → Fin 4
private abbrev Edge (r s : R) :=
  ((r 1).val : ℤ) - (r 0).val ≤ ((s 1).val : ℤ) - (s 0).val ∧
    min (r 0).val (s 0).val ≤ min (r 1).val (s 1).val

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


lemma total (n : ℕ) : a n = count n 1 := by
  rw [a,card_filter]
  refine sum_congr rfl fun x _ => if_congr ?_ rfl rfl
  constructor
  · exact fun h i => h i.castSucc i.succ rfl 0 1 rfl
  · intro h i j e u v d
    have hu : u = 0 := by omega
    have hv : v = 1 := by omega
    subst u v
    let k : Fin n := ⟨i,by omega⟩
    have hi : i = k.castSucc := rfl
    have hj : j = k.succ := Fin.ext e
    rw [hi,hj]
    exact h k

lemma v1 : a 1 = 100 := by simp only [total,step,single]; decide +kernel
lemma v2 : a 2 = 543 := by simp only [total,step,single]; decide +kernel
lemma v3 : a 3 = 2670 := by simp only [total,step,single]; decide +kernel
lemma v4 : a 4 = 12311 := by simp only [total,step,single]; decide +kernel

lemma recA (k : ℕ) : a (k+5)+35*a (k+3)+24*a (k+1) = 10*a (k+4)+50*a (k+2) := by
  rcases k with _|k
  · simp only [total,step,single]; decide +kernel
  have h : ∀ v, P (P (P (P (P (P 1))))) v + 35*P (P (P (P 1))) v + 24*P (P 1) v =
      10*P (P (P (P (P 1)))) v + 50*P (P (P 1)) v := by decide +kernel
  simp only [total,step]
  simp only [count,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split
  · exact h _
  · simp

theorem OMA.solution : type_of% @OMA.S_oeis_a250846.main := by
  ring_nf
  ext (_|_|_|_|_|k) <;> simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,v1,v2,v3,v4] <;> try norm_num
  have h := congrArg (Nat.cast : ℕ → ℚ) (recA k)
  push_cast at h
  linarith
