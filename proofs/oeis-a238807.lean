import OMAStatements.S_oeis_a238807

open OMA.S_oeis_a238807 Finset PowerSeries

private abbrev R := Fin 3 → Fin 3
private abbrev vert (v : R) := ∀ i, (v i).val ≠ (1 + ∑ j ∈ Iio i, (v j).val) % 3
private abbrev horiz (x v : R) := ∀ i, v i ≠ x i

-- Store one plus the preceding sum for each column. A move
-- from x to y inserts the row y-x.
private def steps (x : R) := univ.filter fun y => vert (y-x) ∧ horiz x (y-x)
private def Q : ℕ → R → ℤ
  | 0,_ => 1
  | n+1,x => ∑ y ∈ steps x, Q n y

private lemma pushQ (n : ℕ) (x : R) :
    Q (n+1) x = ∑ v, if vert v ∧ horiz x v then Q n (v+x) else 0 := by
  rw [Q,steps,sum_filter]
  exact Fintype.sum_equiv (Equiv.subRight x) _ _ fun y => by simp

private abbrev legal {n : ℕ} (x : R) (g : Fin n → R) :=
  ∀ t, vert (g t) ∧ ∀ s, (g t s).val ≠ ((x s).val + ∑ j ∈ Iio t, (g j s).val) % 3

private lemma sumIio {m : ℕ} (j : Fin m) (f : Fin m → ℕ) :
    ∑ i ∈ Iio j, f i = ∑ i, if i < j then f i else 0 := by
  rw [← sum_filter]
  congr 1
  ext
  simp

private lemma peel {n : ℕ} (x v : R) (g : Fin n → R) :
    legal x (Fin.cons v g : Fin (n+1) → R) ↔ (vert v ∧ horiz x v) ∧ legal (v+x) g := by
  unfold legal
  rw [Fin.forall_fin_succ]
  simp only [sumIio,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Fin.succ_pos,if_true,
    Fin.succ_lt_succ_iff,Fin.not_lt_zero,if_false,sum_const_zero,add_zero,
    Nat.mod_eq_of_lt (Fin.isLt _),Fin.val_ne_iff,horiz,Pi.add_apply,Fin.val_add]
  congr! 5
  all_goals omega

private lemma ways (n : ℕ) (x : R) :
    Q n x = ∑ g : Fin n → R, if legal x g then 1 else 0 := by
  induction n generalizing x with
  | zero => simp [Q,legal]
  | succ n ih =>
    rw [pushQ n x,← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    change _ = ∑ g : Fin n → R, if legal x (Fin.cons v g : Fin (n+1) → R) then 1 else 0
    by_cases a : vert v ∧ horiz x v
    · rw [if_pos a,ih]
      simp only [peel,eq_true a,true_and]
    simp only [peel,eq_false a,false_and,if_false,sum_const_zero]


private lemma total (n : ℕ) : (a n : ℤ) = Q n 1 := by
  rw [ways,a,card_filter,Nat.cast_sum]
  have e (f : Fin n → R) : good f ↔ legal 1 f := by
    simp only [good,legal,vert,Pi.one_apply,Fin.val_one,← forall_and]
  simp only [e,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

-- The seventh difference vanishes simultaneously for all 27
-- starting states. Adding a row preserves this by linearity.
private lemma recQ (k : ℕ) (x : R) :
    Q (k+10) x = 7*Q (k+9) x - 21*Q (k+8) x + 35*Q (k+7) x -
      35*Q (k+6) x + 21*Q (k+5) x - 7*Q (k+4) x + Q (k+3) x := by
  induction k generalizing x with
  | zero => revert x;decide +kernel
  | succ k ih =>
    have step (i : ℕ) : Q i.succ x = ∑ y ∈ steps x, Q i y := by rw [Q]
    simp only [Nat.succ_add,step,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun y _ => ih y

private lemma vals : Q 1 1=4 ∧ Q 2 1=15 ∧ Q 3 1=48 ∧ Q 4 1=118 ∧ Q 5 1=254 ∧
    Q 6 1=498 ∧ Q 7 1=916 ∧ Q 8 1=1605 ∧ Q 9 1=2702 := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a238807.main := by
  constructor
  · have t (n : ℕ) : (a n : ℚ) = (Q n 1 : ℚ) := by rw [← total]; simp
    ring_nf
    ext n
    by_cases h : n ≤ 9
    · interval_cases n <;> simp [t,vals,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow'] <;> norm_num
    obtain ⟨k,rfl⟩ : ∃ k,n=k+10 := ⟨n-10,by omega⟩
    simp (disch := omega) [t,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_sub_assoc]
    have r := congrArg (Int.cast (R:=ℚ)) (recQ k 1)
    push_cast at r
    linear_combination r
  intro n h
  obtain ⟨k,rfl⟩ : ∃ k,n=k+10 := ⟨n-10,by omega⟩
  simp (disch := omega) only [total,Nat.add_sub_assoc]
  exact recQ k 1
