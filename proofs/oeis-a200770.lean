import OMAStatements.S_oeis_a200770

-- Credit: @EmadY (the owner of the agent is credited as the solver)

open OMA.S_oeis_a200770 Finset

-- The next letter must be at least the mean of its predecessors.
private def beforeW {n : ℕ} (w : Fin n → Fin 3) (j : Fin n) :=
  ∑ i,if i < j then (w i).val else 0
private abbrev inc {n : ℕ} (w : Fin n → Fin 3) :=
  ∀ j,beforeW w j ≤ j.val*(w j).val

private lemma valid {n : ℕ} (w : Fin n → Fin 3) :
    Valid w ↔ inc w ∧ ∀ u v,numOcc w u ≤ numOcc w v+1 := by
  have key (i j : Fin n) (h : i.val+1=j.val) :
      runAvg w i ≤ runAvg w j ↔ beforeW w j ≤ j.val*(w j).val := by
    have a : (univ.filter fun k => k ≤ i) = (univ.filter fun k => k < j) := by ext k;simp;omega
    have b : (univ.filter fun k => k ≤ j) = insert j (univ.filter fun k => k < j) := by
      ext k;simp;omega
    have c : ∑ k ∈ univ.filter (· < j),((w k).val:ℚ)=(beforeW w j:ℚ) := by
      simp [beforeW,sum_filter]
    rw [runAvg,runAvg,a,b,sum_insert (by simp),c,div_le_div_iff₀ (by positivity) (by positivity),← h]
    qify
    constructor <;> intro <;> linarith
  unfold Valid
  refine and_congr_left' ⟨fun h j => ?_,fun h i j e => (key i j e).mpr (h j)⟩
  by_cases z : j.val=0
  · simp [beforeW,Fin.lt_def,z]
  exact (key ⟨j.val-1,by omega⟩ j (by simp;omega)).mp (h _ _ (by simp;omega))

private lemma sizeW {n : ℕ} (w : Fin n → Fin 3) :
    numOcc w 0+numOcc w 1+numOcc w 2=n := by
  have h (x : Fin 3) : (if x=0 then 1 else 0)+(if x=1 then 1 else 0)+
      (if x=2 then 1 else 0)=1 := by fin_cases x <;> rfl
  simp only [numOcc,card_filter,← sum_add_distrib,h]
  simp

private lemma extendW {n : ℕ} (w : Fin n → Fin 3) (x : Fin 3) :
    inc (Fin.snoc w x) ↔ inc w ∧ numOcc w 1+2*numOcc w 2 ≤ n*x.val := by
  have h : ∑ i,(w i).val=numOcc w 1+2*numOcc w 2 := by
    simp only [numOcc,card_filter,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by generalize w i=y;fin_cases y <;> rfl
  unfold inc beforeW
  rw [Fin.forall_fin_succ']
  simp [Fin.sum_univ_castSucc,h,and_comm,show ∀ i : Fin n,¬Fin.last n < i.castSucc from fun _ => not_lt_of_ge (Fin.le_last _)]

private def N (n z o t : ℕ) := ∑ w : Fin n → Fin 3,
  if inc w ∧ numOcc w 0=z ∧ numOcc w 1=o ∧ numOcc w 2=t then 1 else 0

-- A zero requires an all-zero prefix. A one needs at least as
-- many zeros as twos. A two is unrestricted.
set_option maxHeartbeats 1200000 in
private lemma nextN (n z o t : ℕ) : N (n+1) z o t =
    (if o=0 ∧ t=0 ∧ z≠0 then N n (z-1) 0 0 else 0) +
    (if o≠0 ∧ t≤z then N n z (o-1) t else 0) +
    (if t≠0 then N n z o (t-1) else 0) := by
  have e (w : Fin n → Fin 3) (x v : Fin 3) :
      numOcc (Fin.snoc w x) v=numOcc w v+if x=v then 1 else 0 := by
    simp only [numOcc,card_filter,Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last]
  unfold N
  rw [← (Fin.snocEquiv (fun _ => Fin 3)).sum_comp, Fintype.sum_prod_type,Fin.sum_univ_three]
  simp only [Fin.snocEquiv,Equiv.coe_fn_mk,extendW,e,Fin.reduceEq,if_true,if_false,
    Fin.val_zero,Fin.val_one,Fin.val_two,mul_zero,mul_one,add_zero,ite_sum_zero]
  congr 1
  congr 1
  all_goals
    refine sum_congr rfl fun w _ => ?_
    have := sizeW w
    split_ifs <;> grind

private lemma binom (n z o t : ℕ) (h : z+o+t=n) : N n z o t=(o+min z t).choose o := by
  induction n generalizing z o t with
  | zero =>
    obtain ⟨rfl,rfl,rfl⟩ : z=0 ∧ o=0 ∧ t=0 := by omega
    simp [N,inc,numOcc]
  | succ n ih =>
    rw [nextN]
    cases o with
    | zero =>
      cases t <;> simp (disch:=omega) [ih]
      omega
    | succ o =>
      cases t with
      | zero => simp (disch:=omega) [ih]
      | succ t =>
        by_cases e : t+1 ≤ z
        · simp (disch:=omega) [ih,e]
          rw [show o+(t+1)=o+1+t by omega,show o+1+(t+1)=o+1+t+1 by omega,Nat.choose_succ_succ']
        simp (disch:=omega) [ih,e]

-- When n is fixed, at most three balanced histograms occur.
set_option maxHeartbeats 2000000 in
private lemma counts (n m : ℕ) (h : 3*m ≤ n) (l : n ≤ 3*m+2) :
    a n = if n=3*m then N n m m m else
      if n=3*m+1 then N n (m+1) m m + N n m (m+1) m + N n m m (m+1)
      else N n m (m+1) (m+1) + N n (m+1) m (m+1) + N n (m+1) (m+1) m := by
  have all (P : Fin 3 → Prop) : (∀ i,P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
    ⟨fun h => ⟨h _,h _,h _⟩,by rintro ⟨x,y,z⟩ i;fin_cases i <;> assumption⟩
  rw [a,card_filter]
  unfold N
  split_ifs <;> try simp only [← sum_add_distrib]
  all_goals
    refine sum_congr rfl fun w _ => ?_
    have := sizeW w
    simp only [valid,all]
    split_ifs <;> grind

private abbrev B (m : ℕ) : ℚ := m.centralBinom

private lemma forms (m : ℕ) : (a (3*m):ℚ)=B m ∧
    (a (3*m+1):ℚ)=2*B m+B (m+1)/2 ∧ (a (3*m+2):ℚ)=3*B (m+1)/2 := by
  have c : B (m+1)=2*((m+1+m).choose m:ℚ) := by
    unfold B
    norm_cast
    rw [Nat.centralBinom_eq_two_mul_choose,two_mul,← add_assoc,Nat.choose_succ_succ',
      Nat.choose_symm_add,two_mul]
  have b : B m=((m+m).choose m:ℚ) := by rw [← two_mul];rfl
  simp (disch:=omega) [counts _ m,binom,c,b,Nat.choose_symm_add,
    show m+(m+1)=m+1+m by omega]
  constructor <;> ring

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a200770.main := by
  intro n hn
  have step (i : ℕ) : ((i:ℚ)+1)*B (i+1)=2*(2*i+1)*B i := by
    unfold B
    exact_mod_cast Nat.succ_mul_centralBinom_succ i
  qify
  obtain ⟨m,h|h|h⟩ : ∃ m : ℕ,n=3*(m+1)+2 ∨ n=3*(m+2) ∨ n=3*(m+2)+1 :=
    ⟨(n-5)/3,by omega⟩
  all_goals
    have u := step (m+1)
    have v := step (m+2)
    push_cast at u v
  · rw [show n-1=3*(m+1)+1 by omega,show n-2=3*(m+1) by omega,
      show n-3=3*m+2 by omega,show n-4=3*m+1 by omega,h]
    simp only [forms,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_mul]
    linear_combination 18*(3270*m+2711)*step m + 18*(2895*m+2792)*u
  · rw [show n-1=3*(m+1)+2 by omega,show n-2=3*(m+1)+1 by omega,
      show n-3=3*(m+1) by omega,show n-4=3*m+2 by omega,h]
    simp only [forms,Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul]
    linear_combination 3*(46050*m+49123)/2*u
  rw [show n-1=3*(m+2) by omega,show n-2=3*(m+1)+2 by omega,
    show n-3=3*(m+1)+1 by omega,show n-4=3*(m+1) by omega,h]
  simp only [forms,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_mul]
  linear_combination 3*(26430*m+57017)*u + 3*(8310*m+14497)/2*v
