import OMAStatements.S_oeis_a233163

open OMA.S_oeis_a233163 PowerSeries Finset
private abbrev Color := Fin 8
private abbrev R := Fin 3 → Color
private abbrev Flags := Bool × Bool × Bool

-- A flag records whether the required earlier color has already occurred.
private abbrev needs {n} (P : Color → Prop) (v : Color) (b : Bool) (x : Fin n → R) :=
  ∀ i j,P (x i j) → b=true ∨ ∃ k l,(k < i ∨ (k=i ∧ l < j)) ∧ x k l=v
private abbrev inRow (P : Color → Prop) (v : Color) (b : Bool) (p : R) :=
  ∀ j,P (p j) → b=true ∨ ∃ l,l < j ∧ p l=v
private def mark (v : Color) (b : Bool) (p : R) := b || decide (∃ j,p j=v)

private lemma nextFlag {n} (P : Color → Prop) (v : Color) (b : Bool) (p : R) (x : Fin n → R) :
    needs P v b (Fin.cons p x) ↔ inRow P v b p ∧ needs P v (mark v b p) x := by
  have h0 (i : Fin n) : 0 < i.succ := Nat.zero_lt_succ _
  unfold needs inRow
  rw [Fin.forall_fin_succ]
  simp [Fin.exists_fin_succ (n:=n),h0,mark,or_assoc]

private instance {n} (P : Color → Prop) [DecidablePred P] (v : Color)
    (b : Bool) (x : Fin n → R) : Decidable (needs P v b x) := by
  unfold needs;infer_instance

private abbrev P1 (c : Color) := c ∈ ({2,3,4,5,6} : Finset Color)
private abbrev P2 (c : Color) := c ∈ ({3,4,5} : Finset Color)
private abbrev P3 (c : Color) := c ∈ ({4} : Finset Color)
private abbrev noc (a b : Color) := b ≠ a ∧ b.val ≠ 7 - a.val
private abbrev ok (p : R) := noc (p 0) (p 1) ∧ noc (p 1) (p 2)
private abbrev fits (p q : R) :=
  noc (p 0) (q 0) ∧ noc (p 0) (q 1) ∧ noc (p 1) (q 0) ∧ noc (p 1) (q 1) ∧
  noc (p 1) (q 2) ∧ noc (p 2) (q 1) ∧ noc (p 2) (q 2)
private abbrev can (m : Flags) (p : R) := ok p ∧
  inRow P1 1 m.1 p ∧ inRow P2 2 m.2.1 p ∧ inRow P3 3 m.2.2 p
private abbrev valid {n} (m : Flags) (x : Fin n → R) :=
  needs P1 1 m.1 x ∧ needs P2 2 m.2.1 x ∧ needs P3 3 m.2.2 x
private def advance (m : Flags) (p : R) : Flags :=
  (mark 1 m.1 p, mark 2 m.2.1 p, mark 3 m.2.2 p)

private abbrev chain {n} (x : Fin n → R) := (∀ i,ok (x i)) ∧
  ∀ i j,j.val=i.val+1 → fits (x i) (x j)

private lemma nextRow {n} (m : Flags) (p q : R) (x : Fin n → R) :
    (chain (Fin.cons p (Fin.cons q x)) ∧ valid m (Fin.cons p (Fin.cons q x))) ↔
    (can m p ∧ fits p q) ∧ (chain (Fin.cons q x) ∧ valid (advance m p) (Fin.cons q x)) := by
  have t : chain (Fin.cons p (Fin.cons q x)) ↔ (ok p ∧ fits p q) ∧ chain (Fin.cons q x) := by
    simp only [chain,Fin.forall_fin_succ,Fin.val_zero,Fin.val_succ,Fin.cons_zero,
      Fin.cons_succ,Nat.add_right_cancel_iff,Nat.zero_ne_add_one,false_implies]
    grind
  rw [t]
  simp only [valid,can,nextFlag,advance]
  tauto

private def atB (b : Bool) (f : Bool → ℕ) := if b then f true else f false
private def atM (m : Flags) (f : Flags → ℕ) := atB m.1 fun a0 => atB m.2.1 fun a1 => atB m.2.2 fun a2 => f (a0,a1,a2)
private lemma getM (m : Flags) (f : Flags → ℕ) : atM m f=f m := by
  have e (b : Bool) (g : Bool → ℕ) : atB b g=g b := by cases b <;> rfl
  simp only [atM,e]

-- The sign of the previous color does not affect the next row's allowed entries.
private def tag (a : Color) : Fin 4 := ⟨min a.val (7-a.val),by omega⟩
private def liftC (i : Fin 4) : Color := ⟨i.val,by omega⟩
private def byTag (i : Fin 4) (f : Fin 4 → Finset R) :=
  if i=0 then f 0 else if i=1 then f 1 else if i=2 then f 2 else f 3
private def options (p : R) :=
  byTag (tag (p 0)) fun i => byTag (tag (p 1)) fun j => byTag (tag (p 2)) fun k =>
    univ.filter (fits ![liftC i,liftC j,liftC k])

private lemma options_eq (p : R) : options p = univ.filter (fits p) := by
  have e (i : Fin 4) (f : Fin 4 → Finset R) : byTag i f = f i := by fin_cases i <;> rfl
  have t : ∀ a b,noc (liftC (tag a)) b ↔ noc a b := by decide
  ext q
  simp [options,e,fits,t]

private def Q : ℕ → Flags → R → ℕ
  | 0,m,p => if can m p then 1 else 0
  | n+1,m,p => if can m p then ∑ q ∈ options p, atM (advance m p) (fun a => Q n a q) else 0
private lemma stepQ (n : ℕ) (m : Flags) (p : R) : Q (n+1) m p =
    if can m p then ∑ q ∈ univ.filter (fits p),Q n (advance m p) q else 0 := by
  simp only [Q,getM,options_eq]

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 5000 in
private lemma ways (n : ℕ) (m : Flags) (p : R) : Q n m p =
    ∑ x : Fin n → R, if chain (Fin.cons p x) ∧ valid m (Fin.cons p x) then 1 else 0 := by
  induction n generalizing m p with
  | zero =>
    rw [Fintype.sum_unique]
    rw [Q]
    apply if_congr _ rfl rfl
    simp [chain,can,valid,Fin.forall_fin_succ,needs,inRow]
  | succ n ih =>
    rw [stepQ,sum_filter,ite_sum_zero,← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun q _ => ?_
    change _ = ∑ x : Fin n → R, if chain (Fin.cons p (Fin.cons q x)) ∧
      valid m (Fin.cons p (Fin.cons q x)) then 1 else 0
    rw [ih,ite_sum_zero,ite_sum_zero]
    refine sum_congr rfl fun y _ => ?_
    simp only [← ite_and]
    apply if_congr _ rfl rfl
    rw [nextRow]
    tauto

private lemma respect {n} (x : Fin n → R) :
    (∀ (i i' : Fin n) (j j' : Fin 3), Adj i j i' j' → noc (x i j) (x i' j')) ↔ chain x := by
  have s : ∀ a b,noc a b ↔ noc b a := by decide
  have u (p : R) : ok p ↔ ∀ j j' : Fin 3, j'.val=j.val+1 → noc (p j) (p j') := by
    simp [ok,Fin.forall_fin_succ]
  have v (p q : R) : fits p q ↔ ∀ j j' : Fin 3, j.val ≤ j'.val+1 → j'.val ≤ j.val+1 →
      noc (p j) (q j') := by
    simp [fits,Fin.forall_fin_succ,and_assoc]
  simp only [chain,u,v,Adj,ne_eq,Prod.mk.injEq]
  constructor
  · intro h
    exact ⟨fun i j l e => h i i j l (by omega),fun i k t j l a b => h i k j l (by omega)⟩
  rintro ⟨a,b⟩ i k j l h
  rcases lt_trichotomy i k with e|rfl|e
  · exact b _ _ (by omega) _ _ (by omega) (by omega)
  · by_cases t : j.val < l.val
    · exact a _ _ _ (by omega)
    exact (s _ _).mpr (a _ _ _ (by omega))
  exact (s _ _).mpr (b _ _ (by omega) _ _ (by omega) (by omega))

private def T (n : ℕ) := ∑ p ∈ univ.filter (fun p : R => p 0=0),Q n (false,false,false) p
private noncomputable instance {n} (x : Fin n → R) : Decidable (Good x) := Classical.propDecidable _
private lemma total (n : ℕ) : a (n+1)=T n := by
  rw [a,Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter,← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type,T,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  rw [ways,ite_sum_zero]
  refine sum_congr rfl fun x _ => ?_
  change (if Good (Fin.cons p x) then 1 else 0) = _
  simp only [← ite_and]
  apply if_congr _ rfl rfl
  have t (i k : Fin (n+1)) (j l : Fin 3) :
      pos i j < pos k l ↔ i<k ∨ (i=k ∧ j<l) := by unfold pos;omega
  have z : (∀ h : 0 < n+1,(Fin.cons p x : Fin (n+1) → R) ⟨0,h⟩ 0=0) ↔ p 0=0 := by
    change (∀ _ : 0 < n+1, (Fin.cons p x : Fin (n+1) → R) 0 0 = 0) ↔ _
    simp
  unfold Good
  simp only [z,AppearsBefore,t,valid,needs,P1,P2,P3,Bool.false_eq_true,false_or]
  rw [← respect]
  unfold noc
  tauto

private instance (priority:=high) (s : Finset R) (P : R → Prop) [DecidablePred P] :
    Decidable (∀ p ∈ s,P p) := Finset.decidableDforallFinset

set_option maxHeartbeats 30000000 in
private lemma recQ (n : ℕ) (m : Flags) (p : R) (hp : p ∈ univ) :
    Q (n+3) m p + 128*Q (n+1) m p = 24*Q (n+2) m p := by
  induction n generalizing m p with
  | zero =>
    revert m p
    decide +kernel
  | succ n ih =>
    have r (i) : Q i.succ m p = if can m p then
        ∑ q ∈ univ.filter (fits p),Q i (advance m p) q else 0 := stepQ _ _ _
    simp only [Nat.succ_add,r]
    split
    · simp only [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun q _ => ih _ _ (mem_univ _)
    simp

private lemma recA (n : ℕ) : a (n+4) + 128*a (n+2) = 24*a (n+3) := by
  simp only [total,T,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun p _ => recQ n _ _ (mem_univ _)

private lemma vals : a 1=3 ∧ a 2=8 ∧ a 3=96 := by
  rw [total 0,total 1,total 2]
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a233163.main := by
  constructor
  · ring_nf
    ext n
    by_cases s : n ≤ 3
    · interval_cases n <;> simp [vals,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow'] <;> norm_num
    obtain ⟨k,rfl⟩ : ∃ k,n=k+4 := ⟨n-4,by omega⟩
    have e := congrArg (Nat.cast (R:=ℚ)) (recA k)
    push_cast at e
    simp (disch:=omega) [← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_sub_assoc]
    linear_combination e
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n ≤ 3
    · interval_cases n <;> norm_num [vals]
    obtain ⟨k,rfl⟩ : ∃ k,n=k+4 := ⟨n-4,by omega⟩
    have r := recA k
    rw [ih (k+2) (by omega) (by omega),ih (k+3) (by omega) (by omega)] at r
    simp only [Nat.reduceSubDiff,pow_add] at r ⊢
    linear_combination r
