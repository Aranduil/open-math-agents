import OMAStatements.S_oeis_a208640

open OMA.S_oeis_a208640 Finset PowerSeries

private abbrev R := Fin 5 → Fin 2
private def grid {n : ℕ} (x : Fin n → R) : Fin 5 → Fin n → Fin 2 := fun i j => x j i

-- Two exclusions concern consecutive columns. A left/right-up pair spans three.
private def fits (c d : R) := ∀ i t : Fin 5, i.val+1=t.val →
  (c i=c t → d i ≠ c t) ∧ (c t=d t → d i ≠ d t)
private def across (b c d : R) := ∀ i t : Fin 5, i.val+1=t.val → b t=c t → d i ≠ c t

private def adjDec (P : Fin 5 → Fin 5 → Prop) [DecidableRel P] :
    Decidable (∀ i t, i.val+1=t.val → P i t) :=
  decidable_of_iff (P 0 1 ∧ P 1 2 ∧ P 2 3 ∧ P 3 4) (by simp [Fin.forall_fin_succ])

private instance (c d : R) : Decidable (fits c d) := 
  adjDec fun i t => (c i=c t → d i ≠ c t) ∧ (c t=d t → d i ≠ d t)
private instance (b c d : R) : Decidable (across b c d) := 
  adjDec fun i t => b t=c t → d i ≠ c t

private abbrev chain {n : ℕ} (x : Fin n → R) :=
  (∀ j k : Fin n, j.val+1=k.val → fits (x j) (x k)) ∧
    ∀ j k l : Fin n, j.val+1=k.val → k.val+1=l.val → across (x j) (x k) (x l)

set_option maxHeartbeats 1000000 in
private lemma bridge {n : ℕ} (x : Fin n → R) : Cond (grid x) ↔ chain x := by
  simp only [Cond,eqNbrs,Finset.card_le_one,mem_filter,mem_univ,true_and,Prod.forall,Prod.mk.injEq]
  unfold grid
  constructor
  · intro h
    constructor
    · intro j k a i t b
      constructor
      · intro e f
        have g := h t j i j ⟨.inr (.inl ⟨b,rfl⟩),e⟩ i k ⟨.inr (.inr ⟨b,a.symm⟩),f⟩
        omega
      intro e f
      have g := h t k t j ⟨.inl ⟨rfl,a⟩,e⟩ i k ⟨.inr (.inl ⟨b,rfl⟩),f⟩
      omega
    intro j k l a b i t u e f
    have g := h t k t j ⟨.inl ⟨rfl,a⟩,e⟩ i l ⟨.inr (.inr ⟨u,b.symm⟩),f⟩
    omega
  rintro ⟨h,g⟩ i j t k ⟨a,e⟩ u l ⟨b,f⟩
  rcases a with ⟨rfl,a⟩|⟨a,rfl⟩|⟨a,A⟩ <;>
    rcases b with ⟨rfl,b⟩|⟨b,rfl⟩|⟨b,B⟩ <;> try omega
  · exact False.elim ((h k l a u t b).2 e f)
  · exact False.elim (g k j l a B.symm u t b e f)
  · exact False.elim ((h l k b t u a).2 f e)
  · obtain rfl : t=u := by omega
    exact False.elim ((h k l B.symm t i a).1 e f)
  · exact False.elim (g l j k b A.symm t u a f e)
  · obtain rfl : t=u := by omega
    exact False.elim ((h l k A.symm t i a).1 f e)

private lemma first {n} (x : Fin (n+1) → R) : RowMajorNew (grid x) ↔ x 0 0=0 := by
  constructor
  · intro h
    by_contra b
    obtain ⟨i,j,y,_⟩ := h 0 0 0 (Fin.pos_of_ne_zero b)
    simp at y
  intro h i j u e
  change u < x j i at e
  refine ⟨0,0,?_,h.trans (by omega)⟩
  by_cases y : i=0
  · subst i
    exact .inr ⟨rfl,Fin.pos_of_ne_zero (by intro t;subst j;omega)⟩
  exact .inl (Fin.pos_of_ne_zero y)

private abbrev allowed (p : Option R) (c d : R) := p.elim True (fun b => across b c d)
private instance (p : Option R) (c d : R) : Decidable (allowed p c d) := by
  cases p <;> simp only [allowed,Option.elim] <;> infer_instance
private abbrev tailOk {n} (p : Option R) (c : R) (x : Fin n → R) :=
  chain (Fin.cons c x) ∧ (∀ j, j.val=0 → allowed p c (x j))

private noncomputable instance {n} (p : Option R) (c : R) (x : Fin n → R) : Decidable (tailOk p c x) := Classical.propDecidable _

private lemma consChain {n} (c : R) (x : Fin n → R) :
    chain (Fin.cons c x) ↔ chain x ∧ (∀ j,j.val=0 → fits c (x j)) ∧
    ∀ j k, j.val=0 → j.val+1=k.val → across c (x j) (x k) := by
  unfold chain
  simp only [Fin.forall_fin_succ,Fin.val_zero,Fin.val_succ,Fin.cons_zero,Fin.cons_succ,
    Nat.add_right_cancel_iff,Nat.add_one_ne_zero,false_implies,implies_true,true_and]
  grind

private def choices (p : Option R) := p.elim univ (fun b => univ.filter (fits b))

private def moves (p : Option R) (c : R) : Finset R :=
  (choices c).filter (allowed p c)
private def Q : ℕ → Option R → R → ℕ
  | 0,_,_ => 1
  | n+1,p,c => ∑ d ∈ moves p c,Q n c d

private lemma ways (n : ℕ) (p : Option R) (c : R) :
    (∑ x : Fin n → R, if tailOk p c x then 1 else 0) = Q n p c := by
  induction n generalizing p c with
  | zero => simp [Q,tailOk,chain]
  | succ n ih =>
    rw [Q,moves,show choices c=univ.filter (fits c) by rfl,filter_filter,sum_filter,← (Fin.consEquiv (fun _ => R)).sum_comp,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun d _ => ?_
    have h (x : Fin n → R) :
        tailOk p c (Fin.cons d x) ↔ (fits c d ∧ allowed p c d) ∧ tailOk c d x := by
      unfold tailOk
      rw [consChain c]
      have a (r : R) : allowed (some c) d r ↔ across c d r := Iff.rfl
      simp only [Fin.forall_fin_succ,Fin.val_zero,Fin.val_succ,Fin.cons_zero,Fin.cons_succ,
        Nat.add_right_cancel_iff,Nat.add_one_ne_zero,false_implies,implies_true,true_and,forall_const,a]
      grind
    change (∑ x : Fin n → R, if tailOk p c (Fin.cons d x) then 1 else 0) = _
    split
    · rename_i g
      rw [← ih]
      exact sum_congr rfl fun x _ => if_congr ((h x).trans (and_iff_right g)) rfl rfl
    next g => simp only [h,g,false_and,if_false,sum_const_zero]

private def heads := univ.filter (fun c : R => c 0=0)
private def A (n : ℕ) := ∑ c ∈ heads,Q n none c

private lemma total (n : ℕ) : a (n+1)=A n := by
  let e : (Fin (n+1) → R) ≃ (Fin 5 → Fin (n+1) → Fin 2) :=
    ⟨grid,Function.swap,fun _ => rfl,fun _ => rfl⟩
  rw [a,card_filter,← e.sum_comp,← (Fin.consEquiv (fun _ => R)).sum_comp,
    Fintype.sum_prod_type,A,heads,sum_filter]
  refine sum_congr rfl fun c _ => ?_
  change (∑ x : Fin n → R, if Cond (grid (Fin.cons c x)) ∧ RowMajorNew (grid (Fin.cons c x))
    then 1 else 0) = _
  by_cases g : c 0=0
  · rw [if_pos g,← ways]
    refine sum_congr rfl fun x _ => if_congr ?_ rfl rfl
    simp [bridge,first,g,tailOk,allowed]
  simp [first,g]

private instance (priority := high) {α : Type} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    Decidable (∀ x ∈ s, P x) := Finset.decidableDforallFinset

set_option maxHeartbeats 6000000 in
private lemma recQ (n : ℕ) (p : Option R) (hp : p ∈ univ) (c : R) (hc : c ∈ choices p) :
    Q (n+7) p c + 14*Q (n+5) p c + 9*Q (n+3) p c =
    6*Q (n+6) p c + 16*Q (n+4) p c + 2*Q (n+2) p c := by
  induction n generalizing p c with
  | zero =>
    revert p c
    decide +kernel
  | succ n ih =>
    have e (k : ℕ) : Q k.succ p c = ∑ d ∈ moves p c,Q k c d := by rw [Q]
    simp only [Nat.succ_add,e,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun d h => ih c (mem_univ _) d (mem_filter.mp h).1

private lemma recA (n : ℕ) :
    (a (n+8):ℚ)+14*a (n+6)+9*a (n+4) =
      6*a (n+7)+16*a (n+5)+2*a (n+3) := by
  have h : A (n+7)+14*A (n+5)+9*A (n+3)=6*A (n+6)+16*A (n+4)+2*A (n+2) := by
    simp only [A,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun c _ => recQ n none (mem_univ _) c (mem_univ _)
  rw [← total,← total,← total,← total,← total,← total] at h
  exact_mod_cast h

set_option maxHeartbeats 6000000 in
private lemma vals :
    a 1=16 ∧ a 2=89 ∧ a 3=284 ∧ a 4=722 ∧ a 5=1652 ∧ a 6=3577 ∧ a 7=7504 := by
  have f : ∀ k : Fin 7, A k.val=[16,89,284,722,1652,3577,7504][k.val]?.getD 0 := by decide +kernel
  simp_rw [← total] at f
  simpa [Fin.forall_fin_succ] using f

set_option maxHeartbeats 2500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a208640.main := by
  constructor
  · ring_nf
    ext n
    by_cases h : n ≤ 7
    · interval_cases n <;> simp [vals,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow'] <;> norm_num
    obtain ⟨k,rfl⟩ : ∃ k,n=k+8 := ⟨n-8,by omega⟩
    simp (disch := omega) [← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_sub_assoc]
    linear_combination recA k
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases sm : n ≤ 7
    · interval_cases n <;> norm_num [vals]
    obtain ⟨k,rfl⟩ : ∃ k,n=k+8 := ⟨n-8,by omega⟩
    have e := recA k
    rw [ih (k+3) (by omega) (by omega),ih (k+4) (by omega) (by omega),
      ih (k+5) (by omega) (by omega),ih (k+6) (by omega) (by omega),
      ih (k+7) (by omega) (by omega)] at e
    push_cast at e ⊢
    simp only [pow_add] at e ⊢
    linear_combination e
