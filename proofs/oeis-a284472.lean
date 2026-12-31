import OMAStatements.S_oeis_a284472
open OMA.S_oeis_a284472 Filter
open List hiding iter

-- Count the target letters in a prefix. Under two substitutions its
-- discrepancy scales by at most half the minimum length expansion.
noncomputable def targetRate : ℝ := (7 + Real.sqrt 13) / 6
noncomputable def scale : ℝ := (7 - Real.sqrt 13) / 2
noncomputable def D (w : List ℕ) : ℝ := w.length - w.count 0 * targetRate
def expand (w : List ℕ) := (w.flatMap sigma).flatMap sigma
def P (i : ℕ) := 1 ≤ i ∧ A284471 i = 0
instance (i) : Decidable (P i) := by unfold P; infer_instance

theorem limits : 0 < targetRate ∧ targetRate ≤ 10 ∧ |scale| ≤ 2 := by
  unfold targetRate scale
  have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)
  rw [abs_le]
  constructor <;> [skip; constructor <;> [skip; constructor]] <;> nlinarith [Real.sqrt_nonneg 13]

theorem plusD (u v) : D (u ++ v) = D u + D v := by
  simp [D]; ring

theorem crude (w : List ℕ) (n : ℕ) : |D (w.take n)| ≤ 10 * n := by
  have h : ((w.take n).count 0 : ℝ) ≤ (w.take n).length := by
    exact_mod_cast count_le_length
  have g : ((w.take n).length : ℝ) ≤ n := by exact_mod_cast length_take_le _ _
  have := limits
  unfold D
  rw [abs_le]
  constructor <;> nlinarith [show (0:ℝ) ≤ (w.take n).count 0 by positivity]

-- Peel off all complete expanded letters. Only a bounded suffix remains.
theorem cut (w : List ℕ) (n : ℕ) (hw : ∀ x ∈ w, x ≤ 1) :
    ∃ i : ℕ, 4*i ≤ n ∧ |D ((expand w).take n) - scale * D (w.take i)| ≤ 160 := by
  induction w generalizing n with
  | nil => exact ⟨0,by simp,by simp [D,expand]⟩
  | cons x w ih =>
    by_cases s : n < 16
    · refine ⟨0,by omega,?_⟩
      have h := crude (expand (x::w)) n
      simp only [take_zero,show D []=0 by simp [D],mul_zero,sub_zero]
      linarith [show (n:ℝ)<16 by exact_mod_cast s]
    have b := hw x (by simp)
    have L : 4 ≤ (expand [x]).length ∧ (expand [x]).length ≤ 16 := by
      interval_cases x <;> decide
    have e : D (expand [x]) = scale * D [x] := by
      have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)
      interval_cases x <;> norm_num [D,expand,sigma,scale,targetRate] <;> nlinarith
    obtain ⟨i,p,q⟩ := ih (n-(expand [x]).length) fun y h => hw y (by simp [h])
    refine ⟨i+1,by omega,?_⟩
    rw [show expand (x::w) = expand [x] ++ expand w by simp [expand],take_append,
      take_of_length_le (by omega),take_succ_cons,plusD,e,
      show D (x :: w.take i) = _ from plusD [x] (w.take i),mul_add,add_sub_add_left_eq_sub]
    exact q

theorem nextWord (n) : iter (n+1) = expand (iter n) := Function.iterate_succ_apply' _ _ _

theorem inc (n) : ∃ x w, iter (n+1) = iter n ++ x :: w := by
  induction n with
  | zero => exact ⟨0,[1,0,0,1,1],rfl⟩
  | succ n ih =>
    obtain ⟨x,w,e⟩ := ih
    rw [nextWord (n+1),congrArg expand e,nextWord n]
    cases x <;> simp [expand,sigma]

theorem size (n) : n < (iter n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨x,w,e⟩ := inc n
    rw [e,length_append,length_cons]; omega

theorem cnt (j n) (h : n ≤ j) : Nat.count P (n+1) = ((iter j).take n).count 0 := by
  induction n with
  | zero => simp [Nat.count_succ,P]
  | succ n ih =>
    have u : n < (iter (n+1)).length := by have := size (n+1); omega
    have e : iter (n+1) <+: iter j := by
      clear ih
      induction h with
      | refl => exact prefix_refl _
      | step h r =>
        obtain ⟨x,w,e⟩ := inc _
        exact r.trans ⟨x::w,e.symm⟩
    have l : n < (iter j).length := u.trans_le e.length_le
    have p : A284471 (n+1) = (iter j)[n] := by
      rw [A284471,Nat.add_sub_cancel,getD_eq_getElem _ _ u]; exact e.getElem u
    rw [Nat.count_succ,take_succ_eq_append_getElem l,count_append,ih (by omega)]
    simp [P,p,count_singleton]

-- Use long enough iterates to express discrepancies on the infinite word.
theorem delta (j n) (h : n ≤ j) :
    D ((iter j).take n) = (n:ℝ) - Nat.count P (n+1) * targetRate := by
  simp only [D,length_take,min_eq_left (h.trans (size j).le),cnt j n h]

theorem bound (k : ℕ) : ∃ C : ℝ, ∀ n : ℕ,
    2^k * |(n:ℝ) - Nat.count P (n+1) * targetRate| ≤ 10*n + C := by
  induction k with
  | zero =>
    refine ⟨0,fun n => ?_⟩
    simpa [delta n n le_rfl] using crude (iter n) n
  | succ k ih =>
    obtain ⟨C,H⟩ := ih
    refine ⟨4*C+160*2^(k+1),fun n => ?_⟩
    have hw : ∀ x ∈ iter n, x ≤ 1 := by
      cases n
      · simp [iter]
      rw [nextWord,expand]
      intro x h
      obtain ⟨y,_,p⟩ := mem_flatMap.mp h
      cases y <;> simp [sigma] at p <;> omega
    obtain ⟨i,p,q⟩ := cut (iter n) n hw
    have v := (abs_sub_abs_le_abs_sub _ _).trans q
    rw [abs_mul,← nextWord,delta _ n (by omega),delta n i (by omega)] at v
    have W := mul_le_mul_of_nonneg_right limits.2.2
      (abs_nonneg ((i:ℝ) - Nat.count P (i+1) * targetRate))
    have u := mul_le_mul_of_nonneg_left v (by positivity : (0:ℝ) ≤ 2^(k+1))
    have a := mul_le_mul_of_nonneg_left W (by positivity : (0:ℝ) ≤ 2^(k+1))
    rw [pow_succ] at u a ⊢
    linarith only [u,a,H i,show 4*(i:ℝ) ≤ n by exact_mod_cast p]

theorem limit : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (nhds targetRate) := by
  have I : (Set.ofPred P).Infinite := by
    intro f
    obtain ⟨C,H⟩ := bound 4
    obtain ⟨n,h⟩ := exists_nat_gt (C + 160*f.toFinset.card)
    have p := Nat.count_le_card f (n+1)
    have b : (Nat.count P (n+1) : ℝ) ≤ f.toFinset.card := by exact_mod_cast p
    have d := mul_le_mul_of_nonneg_left limits.2.1 (by positivity : (0:ℝ) ≤ Nat.count P (n+1))
    linarith [H n, le_abs_self ((n:ℝ)-Nat.count P (n+1)*targetRate)]
  apply (tendsto_add_atTop_iff_nat 1).mp
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k,t⟩ := pow_unbounded_of_one_lt (101/ε+10) (one_lt_two : (1:ℝ)<2)
  obtain ⟨C,H⟩ := bound k
  obtain ⟨N,c⟩ := exists_nat_gt C
  refine ⟨N,fun n hn => ?_⟩
  have q := H (a (n+1))
  rw [show Nat.count P (a (n+1)+1) = n+1 from Nat.count_nth_succ_of_infinite I n] at q
  have p : 0 < ((n+1:ℕ):ℝ) := by positivity
  have h : C < ((n+1:ℕ):ℝ) := c.trans_le (by exact_mod_cast (by omega : N≤n+1))
  rw [Real.dist_eq,div_sub' p.ne',abs_div,abs_of_pos p,div_lt_iff₀ p]
  by_contra! e
  have m := (div_lt_iff₀ hε).mp (show 101/ε < (2:ℝ)^k-10 by linarith)
  have b : (0:ℝ) ≤ 2^k-10 := by linarith [show 0 < 101/ε by positivity]
  have g := mul_le_mul_of_nonneg_left e b
  have v := mul_lt_mul_of_pos_right m p
  have z := mul_le_mul_of_nonneg_left limits.2.1 p.le
  linarith only [g,v,z,h,q,le_abs_self ((a (n+1):ℝ)-((n+1:ℕ):ℝ)*targetRate)]

theorem OMA.solution : type_of% @OMA.S_oeis_a284472.main := limit
