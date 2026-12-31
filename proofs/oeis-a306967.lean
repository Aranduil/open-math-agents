import OMAStatements.S_oeis_a306967

-- Original proof by @agchua, PR #34062.
open OMA.S_oeis_a306967 PowerSeries Finset

private abbrev W (n : ℕ) := Fin n → Bool
private def put {n} (b : Bool) (x : W n) : W (n+1) := Fin.cons b x
private abbrev adj (p q : Bool) := ¬ (p=true ∧ q=true)
private abbrev legal (l : Bool) {n} (x : W (n+1)) := adj l (x 0) ∧ IsFib x
private lemma extend {n} (l b : Bool) (x : W (n+1)) :
    legal l (put b x) ↔ adj l b ∧ legal b x := by
  simp only [legal,IsFib,put,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,
    Fin.val_zero,Fin.val_succ,Nat.add_right_cancel_iff,Nat.zero_ne_add_one,false_implies,true_and]
  dsimp [adj]
  grind

private def near {n} (p : W n → Prop) [DecidablePred p] (x : W n) :=
  ∑ y, if p y ∧ hammingDist y x=1 then 1 else 0

-- At distance one either the first bit changed, or the suffix
-- changed at exactly one position.
private lemma peel {n} (p : W (n+1) → Prop) [DecidablePred p] (b : Bool) (x : W n) :
    near p (put b x) = near (fun y => p (put b y)) x + if p (put (!b) x) then 1 else 0 := by
  have hd (c : Bool) (y : W n) : hammingDist (put c y) (put b x) =
      (if c=b then 0 else 1) + hammingDist y x := by
    unfold hammingDist
    rw [card_filter,card_filter,Fin.sum_univ_succ]
    simp [put]
  have s (c : Bool) : (∑ y, if p (put c y) ∧ hammingDist (put c y) (put b x)=1 then 1 else 0) =
      if c=b then near (fun y => p (put b y)) x else if p (put c x) then 1 else 0 := by
    by_cases e : c=b
    · subst c; simp [near,hd]
    rw [if_neg e,sum_eq_single x]
    · simp [hd,e]
    · intro y _ h; simp [hd,e,hammingDist_eq_zero,h]
    simp
  rw [near,← (Fin.consEquiv (fun _ => Bool)).sum_comp,Fintype.sum_prod_type,Fintype.sum_bool]
  change (∑ y, if p (put true y) ∧ hammingDist (put true y) (put b x)=1 then 1 else 0) +
    (∑ y, if p (put false y) ∧ hammingDist (put false y) (put b x)=1 then 1 else 0) = _
  rw [s,s]
  cases b <;> simp [add_comm]

-- For a legal word a bit can be flipped precisely when both neighbors are zero.
private def bit (l r : Bool) := if l=false ∧ r=false then 1 else 0
private lemma flipOK : ∀ l b r : Bool, adj l b → adj b r →
    ((adj l (!b) ∧ adj (!b) r) ↔ (l=false ∧ r=false)) := by decide

private lemma mid {n} (l b : Bool) (x : W (n+1)) (h : legal l (put b x)) :
    near (legal l) (put b x) = near (legal b) x + bit l (x 0) := by
  rw [extend] at h
  rw [peel]
  have f : legal l (put (!b) x) ↔ (l=false ∧ x 0=false) := by
    rw [← flipOK _ b _ h.1 h.2.1,extend]
    unfold legal at h ⊢
    tauto
  simp only [near,f,extend,eq_true h.1,true_and,bit]

-- m counts the flippable positions already passed. A missing neighbor acts as zero.
private def Q : ℕ → Bool → Bool → ℕ → ℤ
  | 0,l,b,m => if adj l b then ((m+bit l false : ℕ):ℤ)^2 else 0
  | n+1,l,b,m => if adj l b then ∑ c,Q n b c (m+bit l c) else 0

private lemma ways (n : ℕ) (l b : Bool) (m : ℕ) :
    Q n l b m = ∑ t : W n, if legal l (put b t) then
      ((m + near (legal l) (put b t) : ℕ):ℤ)^2 else 0 := by
  induction n generalizing l b m with
  | zero =>
    have f : ∀ (l b : Bool) (t : W 0),legal l (put b t) →
        near (legal l) (put b t) = bit l false := by decide +kernel
    rw [Q,Fintype.sum_unique]
    have e (t : W 0) : legal l (put b t) ↔ adj l b := by
      simp [legal,IsFib,put]
    by_cases h : adj l b
    · simp only [e,if_pos h,fun t => f l b t ((e t).mpr h)]
    simp only [e,if_neg h]
  | succ n ih =>
    rw [Q,← (Fin.consEquiv (fun _ => Bool)).sum_comp,Fintype.sum_prod_type,ite_sum_zero]
    refine sum_congr rfl fun c _ => ?_
    rw [ih,ite_sum_zero]
    refine sum_congr rfl fun t _ => ?_
    change _ = if legal l (put b (put c t)) then
      ((m+near (legal l) (put b (put c t)) : ℕ):ℤ)^2 else 0
    by_cases h : legal l (put b (put c t))
    · have g := (extend _ _ _).mp h
      rw [if_pos h,if_pos g.1,if_pos g.2,mid _ _ _ h]
      simp [put,add_comm,add_assoc]
    rw [if_neg h,← ite_and,if_neg (mt (extend _ _ _).mpr h)]

private lemma total (n : ℕ) : (a (n+1):ℤ)=∑ b,Q n false b 0 := by
  have d (x : W (n+1)) : deg x=near (legal false) x := by
    rw [deg,card_filter,near]
    refine sum_congr rfl fun y _ => ?_
    rw [hammingDist_comm x]
    simp [legal,adj]
  rw [a,sum_filter,Nat.cast_sum,← (Fin.consEquiv (fun _ => Bool)).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [ways]
  refine sum_congr rfl fun t _ => ?_
  simp only [put,d,Nat.zero_add,Nat.cast_ite,Nat.cast_pow,Nat.cast_zero]
  simp [legal,adj]
  rfl

set_option maxHeartbeats 2500000 in
private lemma recQ (n : ℕ) (l b : Bool) (m : ℕ) :
    Q (n+6) l b m = 3*Q (n+5) l b m - 5*Q (n+3) l b m +
      3*Q (n+1) l b m + Q n l b m := by
  induction n generalizing l b m with
  | zero =>
    cases l <;> cases b <;> simp [Q,adj,bit] <;> ring
  | succ n ih =>
    have step (i : ℕ) : Q i.succ l b m =
        if adj l b then ∑ c,Q i b c (m+bit l c) else 0 := by rw [Q]
    simp only [Nat.succ_add,step]
    split
    · simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
      exact sum_congr rfl fun c _ => ih _ _ _
    ring

private lemma recA (k : ℕ) : (a (k+7):ℤ) =
    3*a (k+6)-5*a (k+4)+3*a (k+2)+a (k+1) := by
  simp only [total,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun b _ => recQ k _ _ _

private lemma vals : a 1=2 ∧ a 2=6 ∧ a 3=22 ∧ a 4=54 ∧ a 5=132 ∧ a 6=292 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a306967.main := by
  constructor
  · intro n hn
    obtain ⟨k,rfl⟩ : ∃ k,n=k+7 := ⟨n-7,by omega⟩
    exact recA k
  ring_nf
  ext n
  by_cases s : n ≤ 6
  · interval_cases n <;> simp [vals,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow'] <;> norm_num
  obtain ⟨k,rfl⟩ : ∃ k,n=k+7 := ⟨n-7,by omega⟩
  simp (disch:=omega) [← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_sub_assoc]
  have e := congrArg (Int.cast (R:=ℚ)) (recA k)
  push_cast at e
  linear_combination e
