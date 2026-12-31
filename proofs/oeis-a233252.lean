import OMAStatements.S_oeis_a233252

open OMA.S_oeis_a233252 Finset PowerSeries

-- Only the pair {u,5-u} affects a clash. Keep the four signs local to a row.
private abbrev R := Fin 4 → Fin 6
private abbrev B := Fin 4 → Fin 3
private abbrev Sgn := Fin 4 → Fin 2
private def tag (u : Fin 6) : Fin 3 := ⟨min u.val (5-u.val),by omega⟩
private def code (p : R) : B := fun i => tag (p i)
private def bit (u : Fin 6) : Fin 2 := if u.val < 3 then 0 else 1
private def put (u : Fin 3) (b : Fin 2) : Fin 6 :=
  ⟨if b=0 then u.val else 5-u.val,by split <;> omega⟩
private def paint (p : B) (s : Sgn) : R := fun j => put (p j) (s j)

private lemma undo : ∀ u b,tag (put u b)=u ∧ bit (put u b)=b := by decide
private lemma codePaint (p : B) (s : Sgn) : code (paint p s)=p :=
  funext fun _ => (undo _ _).1
private def splitRow : B × Sgn ≃ R where
  toFun y := paint y.1 y.2
  invFun p := (code p,fun j => bit (p j))
  left_inv y := Prod.ext (codePaint _ _) (funext fun _ => (undo _ _).2)
  right_inv p := funext fun i => (show ∀ u,put (tag u) (bit u)=u by decide) (p i)

private abbrev ok (p : B) := ∀ j : Fin 4,∀ h : j.val+1 < 4,p j ≠ p ⟨j.val+1,h⟩
private abbrev fits (p q : B) := ∀ j : Fin 4,∀ h : j.val+1 < 4,p ⟨j.val+1,h⟩ ≠ q j
private abbrev chain {n} (x : Fin n → R) := (∀ i,ok (code (x i))) ∧
  ∀ i k,k.val=i.val+1 → fits (code (x i)) (code (x k))

private def start (u : Option B) (p : R) : Prop :=
  u.elim (p 0=0 ∧ p 1=1) fun q => fits q (code p)
private instance (u p) : Decidable (start u p) := by
  cases u <;> simp only [start,Option.elim] <;> infer_instance

private abbrev valid {n} (b : Bool) (x : Fin n → R) :=
  ∀ i j,x i j=3 → b=true ∨ ∃ k l,Before k l i j ∧ x k l=2
private instance {n} (b : Bool) (x : Fin n → R) : Decidable (valid b x) := by
  unfold valid Before;infer_instance

private abbrev path {n} (u : Option B) (b : Bool) (x : Fin n → R) :=
  chain x ∧ valid b x ∧ ∀ i,i.val=0 → start u (x i)

-- The horizontal constraint and the order of first appearances force 0,1.
private lemma heads {n} (x : Fin n → R) (h : ∀ i,ok (code (x i))) :
    ((∀ z : 0 < n,x ⟨0,z⟩ 0=0) ∧ AppearsBefore x 1 2 ∧ AppearsBefore x 1 3 ∧ AppearsBefore x 1 4)
      ↔ ∀ i,i.val=0 → start none (x i) := by
  constructor
  · rintro ⟨z,s,t,w⟩ i r
    have p : x i 0=0 := (show i=⟨0,by omega⟩ from Fin.ext r) ▸ z (by omega)
    have v : tag (x i 0) ≠ tag (x i 1) := h i 0 (by decide)
    have e (c : Fin 6) (a : AppearsBefore x 1 c) : x i 1 ≠ c := by
      intro b
      obtain ⟨k,l,u,y⟩ := a i 1 b
      unfold Before at u
      rw [show k=i by omega,show l=0 by omega,p] at y
      contradiction
    refine ⟨p,?_⟩
    rw [p] at v
    have d : ∀ a,tag 0 ≠ tag a → a≠2 → a≠3 → a≠4 → a=1 := by decide
    exact d _ v (e 2 s) (e 3 t) (e 4 w)
  intro z
  have e (c : Fin 6) (hc : 2 ≤ c) : AppearsBefore x 1 c := by
    intro i j v
    let k : Fin n := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
    have p : x k 0=0 ∧ x k 1=1 := z k rfl
    refine ⟨k,1,?_,p.2⟩
    unfold Before
    by_cases u : k=i
    · right;refine ⟨u,?_⟩
      rw [← u] at v
      by_contra r
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> omega
    left;have : k.val=0 := rfl;omega
  exact ⟨fun u => (show x ⟨0,u⟩ 0=0 ∧ x ⟨0,u⟩ 1=1 from z _ rfl).1,
    e 2 (by decide),e 3 (by decide),e 4 (by decide)⟩

private lemma initial {n} (x : Fin n → R) : Good x ↔ path none false x := by
  have clash : ∀ a b,¬Clash a b ↔ tag a ≠ tag b := by unfold Clash;decide
  have step : (∀ (i : Fin n) (j : Fin 4),∀ hi : i.val+1 < n,∀ hj : j.val+1 < 4,
      tag (x i ⟨j.val+1,hj⟩) ≠ tag (x ⟨i.val+1,hi⟩ j)) ↔
      ∀ i k,k.val=i.val+1 → fits (code (x i)) (code (x k)) := by
    constructor
    · intro r i k t j hj
      rw [show k=⟨i.val+1,by omega⟩ from Fin.ext t]
      exact r i j _ hj
    exact fun r i j hi hj => r i ⟨i.val+1,hi⟩ rfl j hj
  simp only [Good,clash,step,path,chain,valid,Bool.false_eq_true,false_or]
  constructor
  · rintro ⟨u,v,z,e,f,g,l⟩
    exact ⟨⟨u,v⟩,l,(heads x u).mp ⟨z,e,f,g⟩⟩
  rintro ⟨⟨u,v⟩,l,w⟩
  obtain ⟨z,e,f,g⟩ := (heads x u).mpr w
  exact ⟨u,v,z,e,f,g,l⟩

private abbrev light (b : Bool) (r : R) :=
  ∀ j,r j=3 → b=true ∨ ∃ l,l < j ∧ r l=2
private def seen (b : Bool) (p : B) := b || decide (∃ j,p j=2)
private lemma pass (b : Bool) (r : R) (h : light b r) :
    seen b (code r)=true ↔ b=true ∨ ∃ j,r j=2 := by
  have e : ∀ u,tag u=2 ↔ u=2 ∨ u=3 := by decide
  simp only [seen,code,Bool.or_eq_true,decide_eq_true_eq,e]
  grind

private lemma peel {n} (b : Bool) (r : R) (x : Fin n → R) :
    valid b (Fin.cons r x) ↔ light b r ∧ valid (seen b (code r)) x := by
  have h0 (i : Fin n) : 0 < i.succ := Nat.zero_lt_succ _
  unfold valid
  rw [Fin.forall_fin_succ]
  simp [Fin.exists_fin_succ (n:=n),h0,Before,light]
  intro h
  simp only [pass b r h,or_assoc]

private lemma takeRow {n} (u : Option B) (b : Bool) (r : R) (x : Fin n → R) :
    path u b (Fin.cons r x) ↔
    (ok (code r) ∧ start u r ∧ light b r) ∧ path (some (code r)) (seen b (code r)) x := by
  have c : chain (Fin.cons r x) ↔ ok (code r) ∧ chain x ∧
      ∀ i,i.val=0 → start (some (code r)) (x i) := by
    simp only [chain,Fin.forall_fin_succ (n:=n),Fin.cons_zero,Fin.cons_succ,Fin.val_zero,
      Fin.val_succ,Nat.add_right_cancel_iff,Nat.zero_ne_add_one,false_implies,start,Option.elim,true_and]
    tauto
  simp only [path,c,peel,Fin.forall_fin_succ (n:=n),Fin.cons_zero,
    Fin.val_zero,Fin.val_succ,Nat.add_one_ne_zero,false_implies]
  tauto

private abbrev linked (u : Option B) (p : B) := u.elim True fun q => fits q p
private instance (u p) : Decidable (linked u p) := by
  cases u <;> simp only [linked,Option.elim] <;> infer_instance
private abbrev headOk (z : Bool) (r : R) := z=true → r 0=0 ∧ r 1=1
private def weight (z b : Bool) (p : B) :=
  #{s : Sgn | headOk z (paint p s) ∧ light b (paint p s)}
private def rows : Finset B := univ.filter ok
private def moves (u : Option B) := rows.filter (linked u)
private def Q : ℕ → Option B → Bool → ℕ
  | 0,_,_ => 1
  | n+1,u,b => ∑ p ∈ moves u,weight u.isNone b p *
      (if seen b p then Q n p true else Q n p false)
private lemma stepQ (n : ℕ) (u : Option B) (b : Bool) :
    Q (n+1) u b = ∑ p ∈ moves u,weight u.isNone b p * Q n p (seen b p) := by
  rw [Q]
  refine sum_congr rfl fun p _ => ?_
  cases seen b p <;> rfl

private lemma transfer (n : ℕ) (u : Option B) (b : Bool) :
    Q (n+1) u b = ∑ r : R, if ok (code r) ∧ start u r ∧ light b r
      then Q n (code r) (seen b (code r)) else 0 := by
  rw [stepQ,moves,rows,sum_filter,sum_filter,← splitRow.sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [weight,card_filter,sum_mul,ite_sum_zero,ite_sum_zero]
  refine sum_congr rfl fun s _ => ?_
  cases u <;> simp [splitRow,codePaint,start,linked,headOk,ite_and]

private lemma ways (n : ℕ) (u : Option B) (b : Bool) :
    Q n u b = ∑ x : Fin n → R,if path u b x then 1 else 0 := by
  induction n generalizing u b with
  | zero => simp [Q,path,chain,valid]
  | succ n ih =>
    rw [transfer,← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    change _ = ∑ x : Fin n → R,if path u b (Fin.cons r x) then 1 else 0
    rw [ih,ite_sum_zero]
    refine sum_congr rfl fun x _ => ?_
    simp only [← ite_and]
    exact if_congr (takeRow u b r x).symm rfl rfl

private lemma total (n : ℕ) : a n=Q n none false := by
  have h : (@Good n) = path none false := funext fun _ => propext (initial _)
  rw [a,h,Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter,ways]

private def states := insert (none : Option B) (rows.image some)
private instance (priority:=high) (s : Finset (Option B)) (P : Option B → Prop) [DecidablePred P] :
    Decidable (∀ p ∈ s,P p) := Finset.decidableDforallFinset

set_option maxHeartbeats 8000000 in
private lemma recQ (n : ℕ) (b : Bool) (u : Option B) (h : u ∈ states) :
    Q (n+3) u b + 2304*Q (n+1) u b = 160*Q (n+2) u b := by
  induction n generalizing u b with
  | zero => revert b u;decide +kernel
  | succ n ih =>
    have step (i : ℕ) : Q i.succ u b =
        ∑ p ∈ moves u,weight u.isNone b p * Q i p (seen b p) := stepQ _ _ _
    simp only [Nat.succ_add,step,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have g : some p ∈ states := mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mp hp).1)
    rw [mul_left_comm 2304,mul_left_comm 160,← mul_add,ih _ _ g]

private lemma vals : a 1=10 ∧ a 2=1184 := by
  rw [total,total]
  decide +kernel

private lemma recA (n : ℕ) : (a (n+3):ℚ) + 2304*a (n+1) = 160*a (n+2) := by
  simp only [total]
  exact_mod_cast recQ n false none (by simp [states])

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a233252.main := by
  constructor
  · ring_nf
    ext n
    by_cases s : n ≤ 2
    · interval_cases n <;> simp [vals,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow'];norm_num
    obtain ⟨k,rfl⟩ : ∃ k,n=k+3 := ⟨n-3,by omega⟩
    simp (disch:=omega) [← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_sub_assoc]
    linear_combination recA k
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n ≤ 2
    · interval_cases n <;> norm_num [vals]
    obtain ⟨k,rfl⟩ : ∃ k,n=k+3 := ⟨n-3,by omega⟩
    have r := recA k
    rw [ih (k+1) (by omega) (by omega),ih (k+2) (by omega) (by omega)] at r
    simp only [show 4*(k+1)-3=4*k+1 by omega,show 4*(k+2)-3=4*k+5 by omega,
      show 4*(k+3)-3=4*k+9 by omega,pow_add] at r ⊢
    linear_combination r
