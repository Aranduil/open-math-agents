import OMAStatements.S_oeis_a207936

open OMA.S_oeis_a207936 Finset PowerSeries

private abbrev R := Fin 6 → Fin 2
private abbrev L (x y z : ℕ) := (x,y,z) ≠ (0, 0, 1) ∧ (x,y,z) ≠ (1, 0, 0)
private abbrev D (x y z : ℕ) := (x,y,z) ≠ (0,0,1) ∧ (x,y,z) ≠ (1,1,0)
private abbrev ok (p : R) := ∀ j : Fin 4, L (p ⟨j,by omega⟩)
  (p ⟨j.val+1,by omega⟩) (p ⟨j.val+2,by omega⟩)
private abbrev fit (p q r : R) := ∀ j, D (p j) (q j) (r j)
private abbrev valid (n : ℕ) (x : Fin (n+2) → R) :=
  (∀ i, ok (x i)) ∧ ∀ i : Fin n, fit (x i.castSucc.castSucc) (x i.castSucc.succ) (x i.succ.succ)

private lemma spec (n : ℕ) (x : Fin (n+2) → R) : avoids x = true ↔ valid n x := by
  rw [avoids,decide_eq_true_eq]
  have h (i j : ℕ) (a : i < n+2) (b : j < 6) :
      OMA.S_oeis_a207936.get x i j = (x ⟨i,a⟩ ⟨j,b⟩).val := dif_pos ⟨a,b⟩
  constructor
  · rintro ⟨f,g⟩
    constructor
    · intro i j
      have e := f i i.isLt j j.isLt
      simp (disch := omega) only [h] at e
      exact e
    intro i j
    have e := g i (by omega) j j.isLt
    simp (disch := omega) only [h] at e
    exact e
  rintro ⟨f,g⟩
  constructor
  · intro i a j b
    simp (disch := omega) only [h]
    exact f ⟨i,a⟩ ⟨j,b⟩
  intro i a j b
  simp (disch := omega) only [h]
  exact g ⟨i,by omega⟩ ⟨j,b⟩

private def pre {n : ℕ} (r : R) (f : Fin n → R) : Fin (n+1) → R := Fin.cons r f
private lemma peel {n : ℕ} (p q r : R) (x : Fin n → R) :
    valid (n+1) (pre p (pre q (pre r x))) ↔
       (ok p ∧ fit p q r) ∧ valid n (pre q (pre r x)) := by
  unfold valid
  rw [Fin.forall_fin_succ,Fin.forall_fin_succ (n:=n)]
  simp only [Fin.castSucc_zero,Fin.succ_castSucc,pre,Fin.cons_zero,Fin.cons_succ]
  tauto


-- Encode just the 22 horizontally admissible rows. A vertical
-- change can occur only at a column that changed in the preceding step.
private def code (p : R) : ℕ := (p 0).val + 2*(p 1).val + 4*(p 2).val +
  8*(p 3).val + 16*(p 4).val + 32*(p 5).val
private def choices : List ℕ :=
  [0,21,22,23,26,27,29,30,31,42,43,45,46,47,53,54,55,58,59,61,62,63]
private def rows := choices.toFinset
private abbrev allowed (p q r : ℕ) :=
  (p ^^^ q) &&& (q ^^^ r) &&& 63 = (q ^^^ r) &&& 63
private lemma digit : ∀ p : R, ∀ i : Fin 6, (code p).testBit i.val = decide (p i = 1) := by
  decide +kernel

private lemma fits (p q r : R) : allowed (code p) (code q) (code r) ↔ fit p q r := by
  have b (x y z : Fin 2) :
      ((decide (x = 1) ^^ decide (y = 1)) && (decide (y = 1) ^^ decide (z = 1))) =
      (decide (y = 1) ^^ decide (z = 1)) ↔ D x y z := by revert x y z;decide +kernel
  have bit (j : Fin 6) : (63:ℕ).testBit j.val = true := by revert j;decide +kernel
  constructor
  · intro h j
    have w := congrArg (fun m : ℕ => m.testBit j.val) h
    simpa only [Nat.testBit_and,Nat.testBit_xor,digit,bit,Bool.and_true,b] using w
  intro h
  refine Nat.eq_of_testBit_eq fun i => ?_
  have pos (j : Fin 6) :
      ((code p ^^^ code q) &&& (code q ^^^ code r) &&& 63).testBit j.val =
      ((code q ^^^ code r) &&& 63).testBit j.val := by
    simp only [Nat.testBit_and,Nat.testBit_xor,digit,bit,Bool.and_true,b]
    exact h j
  by_cases e : i < 6
  · exact pos ⟨i,e⟩
  have z : (63:ℕ).testBit i = false := by
    rw [show 63 = 2^6-1 by rfl,Nat.testBit_two_pow_sub_one]
    simp [e]
  simp only [Nat.testBit_and,z,Bool.and_false]

private lemma rowSum (f : ℕ → ℤ) : ∑ i ∈ rows, f i = ∑ p : R, if ok p then f (code p) else 0 := by
  have a : rows = (univ.filter ok).image code := by decide +kernel
  have h : ∀ p q : R, code p = code q → p = q := by
    intro p q e
    funext i
    have w := congrArg (fun n : ℕ => n.testBit i.val) e
    rw [digit,digit] at w
    simp at w
    omega
  rw [a,sum_image (fun p _ q _ => h p q),sum_filter]

private def moves (p q : ℕ) := rows.filter (allowed p q)
private noncomputable def raw (n : ℕ) : ℕ → ℕ → ℕ :=
  n.rec (fun _ _ => 1) fun _ f p q =>
    (choices.map fun r => (if allowed p q r then 1 else 0) * f q r).sum
private noncomputable def Q (n p q : ℕ) : ℤ := raw n p q
private lemma advance (n p q : ℕ) : Q (n+1) p q = ∑ r ∈ moves p q, Q n q r := by
  rw [moves,sum_filter,rows,List.sum_toFinset _ (by decide)]
  change (↑((choices.map fun r => (if allowed p q r then 1 else 0) * raw n q r).sum : ℕ):ℤ) = _
  rw [Nat.cast_list_sum,List.map_map]
  congr 2
  funext r
  simp [Q]
private noncomputable def G (n : ℕ) (p q : R) := if ok p ∧ ok q then Q n (code p) (code q) else 0

private lemma pushQ (n : ℕ) (p q : R) :
    G (n+1) p q = ∑ r, if ok p ∧ fit p q r then G n q r else 0 := by
  rw [G,advance,moves,sum_filter,rowSum,ite_sum_zero]
  refine sum_congr rfl fun r _ => ?_
  simp only [fits,G]
  split_ifs <;> tauto

private lemma ways (n : ℕ) (p q : R) :
    G n p q = ∑ x : Fin n → R, if valid n (pre p (pre q x)) then 1 else 0 := by
  induction n generalizing p q with
  | zero =>
    have h (x : Fin 0 → R) : valid 0 (pre p (pre q x)) ↔ ok p ∧ ok q := by
      simp [valid,Fin.forall_fin_succ,pre]
    simp [G,Q,raw,h]
  | succ n ih =>
    rw [pushQ,← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    change _ = ∑ x : Fin n → R, if valid (n+1) (pre p (pre q (pre r x))) then 1 else 0
    by_cases h : ok p ∧ fit p q r
    · simp only [ih,peel,eq_true h,true_and,if_true]
    simp only [peel,eq_false h,false_and,if_false,sum_const_zero]

private noncomputable def T (n : ℕ) : ℤ := ∑ p ∈ rows, ∑ q ∈ rows, Q n p q
private lemma total (n : ℕ) : a (n+2) = T n := by
  rw [a,card_filter,Nat.cast_sum,
    ← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type,T,rowSum]
  refine sum_congr rfl fun p _ => ?_
  rw [← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type,rowSum,ite_sum_zero]
  refine sum_congr rfl fun q _ => ?_
  change _ = if ok p then (if ok q then Q n (code p) (code q) else 0) else 0
  rw [← ite_and,← G,ways]
  simp only [spec,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rfl


set_option maxHeartbeats 18000000 in
private lemma recQ (k p q : ℕ) (hp : p ∈ choices) (hq : q ∈ choices) :
    Q (k+7) p q = 7*Q (k+6) p q - 21*Q (k+5) p q + 35*Q (k+4) p q - 35*Q (k+3) p q + 21*Q (k+2) p q - 7*Q (k+1) p q + Q k p q := by
  induction k generalizing p q with
  | zero => revert q;revert p;decide +kernel
  | succ k ih =>
    have step (i : ℕ) : Q i.succ p q = ∑ r ∈ moves p q, Q i q r := by rw [advance]
    simp only [Nat.succ_add,step,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun r hr => ih q r hq (List.mem_toFinset.mp (mem_filter.mp hr).1)

private lemma recT (k : ℕ) : T (k+7) = 7*T (k+6) - 21*T (k+5) + 35*T (k+4) - 35*T (k+3) + 21*T (k+2) - 7*T (k+1) + T k := by
  simp only [T,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun p hp => sum_congr rfl fun q hq => recQ k p q (List.mem_toFinset.mp hp) (List.mem_toFinset.mp hq)

set_option maxHeartbeats 18000000 in
private lemma vals : a 1=22 ∧ a 2=484 ∧ a 3=2706 ∧ a 4=9430 ∧ a 5=25490 ∧ a 6=58602 ∧ a 7=120276 ∧ a 8=226850 := by
  rw [total 0,total 1,total 2,total 3,total 4,total 5,total 6]
  simp only [T,rows,List.sum_toFinset _ (show choices.Nodup by decide)]
  decide +kernel

set_option maxHeartbeats 6000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a207936.main := by
  have e (k : ℕ) := congrArg (Int.cast (R:=ℚ)) (recT k)
  simp only [← total] at e
  push_cast at e
  constructor
  · ring_nf
    ext n
    by_cases h : n ≤ 8
    · interval_cases n <;> simp [vals,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow'] <;> norm_num
    obtain ⟨k,rfl⟩ : ∃ k,n=k+9 := ⟨n-9,by omega⟩
    simp (disch := omega) [← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_sub_assoc]
    linear_combination e k
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h : n ≤ 8
    · interval_cases n <;> norm_num [vals]
    obtain ⟨k,rfl⟩ : ∃ k,n=k+9 := ⟨n-9,by omega⟩
    rw [e k]
    simp (disch := omega) [ih]
    ring
