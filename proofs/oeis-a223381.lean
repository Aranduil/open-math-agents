import OMAStatements.S_oeis_a223381

open OMA.S_oeis_a223381 Finset PowerSeries

private abbrev R := Fin 2 → Fin 3
private abbrev flatRow (r : R) := r 0 = r 1
private abbrev ok (r s : R) := ∀ j, r j = s j → ¬flatRow r ∧ ¬flatRow s

-- A vertical edge must have two nonconstant rows at its ends.
-- Thus a connected component can never turn a corner.
private lemma straight {n} (x : Fin (n+1) → R) :
    Cond x ↔ ∀ i : Fin n, ok (x i.castSucc) (x i.succ) := by
  constructor
  · intro h i j e
    have ne : i.castSucc ≠ i.succ := fun w => Nat.ne_of_lt (Nat.lt_succ_self i.val) (congrArg Fin.val w)
    have v : eqNbr x (i.castSucc,j) (i.succ,j) := ⟨.inr ⟨rfl,.inl rfl⟩,e⟩
    have t (l) (a : flatRow (x l)) : eqNbr x (l,j) (l,j.rev) := by
      fin_cases j <;> simp [eqNbr,flatRow] at * <;> omega
    constructor
    · intro a
      have w := h _ _ ((Relation.ReflTransGen.single v).head (by
        exact (show eqNbr x (i.castSucc,j.rev) (i.castSucc,j) from by
          have z := t _ a
          simp only [eqNbr] at z ⊢
          tauto)))
      fin_cases j <;> simp [ne] at w
    intro a
    have w := h _ _ ((Relation.ReflTransGen.single v).tail (t _ a))
    fin_cases j <;> simp [ne] at w
  intro h p q w
  suffices (flatRow (x p.1) ↔ flatRow (x q.1)) ∧
      (flatRow (x p.1) → p.1=q.1) ∧ (¬flatRow (x p.1) → p.2=q.2) by tauto
  induction w with
  | refl => simp
  | @tail y z path edge ih =>
    rcases y with ⟨i,j⟩
    rcases z with ⟨k,l⟩
    simp only [eqNbr] at edge ih ⊢
    rcases edge with ⟨⟨rfl,ne⟩|⟨rfl,r⟩,e⟩
    · have f : flatRow (x i) := by unfold flatRow; fin_cases j <;> fin_cases l <;> simp at * <;> omega
      tauto
    have v (a b : Fin (n+1)) (t : a.val+1=b.val) (u : x a j = x b j) :
        ¬flatRow (x a) ∧ ¬flatRow (x b) := by
      let i : Fin n := ⟨a,by omega⟩
      rw [show b=i.succ from Fin.ext t.symm] at u ⊢
      exact h i j u
    rcases r with r|r
    · have := v i k r e
      tauto
    have := v k i r e.symm
    tauto

-- The first two rows contain both 0 and 1. This settles all later
-- first-occurrence conditions, since 2 is the largest label.
private abbrev seed (r s : R) :=
  r 0 = 0 ∧ (r 1 = 1 ∨ r 1 = 0 ∧ s 0 = 1)

private lemma firstTwo {n : ℕ} (x : Fin (n+2) → R) (h : ok (x 0) (x 1)) :
    RowMajorNew x ↔ seed (x 0) (x 1) := by
  have lo : (0:Fin (n+2)).val = 0 := rfl
  have hi : (1:Fin (n+2)).val = 1 := by simp
  constructor
  · intro z
    have a : x 0 0 = 0 := by
      by_contra e
      obtain ⟨i,j,w,_⟩ := z 0 0 0 (by omega)
      omega
    refine ⟨a,?_⟩
    have b : x 0 1 ≤ 1 := by
      by_contra! b
      obtain ⟨i,j,w,t⟩ := z 0 1 1 b
      rw [show i=0 by omega,show j=0 by omega] at t
      omega
    rcases b.eq_or_lt with u|u
    · exact .inl u
    have c : x 0 1 = 0 := by omega
    refine .inr ⟨c,?_⟩
    have d : x 1 0 ≠ 0 := fun e => (h 0 (a.trans e.symm)).1 (a.trans c.symm)
    by_contra e
    obtain ⟨i,j,w,t⟩ := z 1 0 1 (by omega)
    rw [show i=0 by omega] at t
    fin_cases j <;> simp at t <;> omega
  rintro ⟨a,b⟩ i j u hu
  have y : i ≠ 0 ∨ j ≠ 0 := by by_contra! z;obtain ⟨rfl,rfl⟩ := z;omega
  by_cases d : u=0
  · exact ⟨0,0,by omega,by omega⟩
  rcases b with b|⟨b,c⟩
  · refine ⟨0,1,?_,by omega⟩
    by_contra e
    rw [show i=0 by omega,show j=1 by omega] at hu
    omega
  refine ⟨1,0,?_,by omega⟩
  by_contra e
  have : i=0 ∨ i=1 ∧ j=0 := by omega
  rcases this with rfl|⟨rfl,rfl⟩
  · fin_cases j <;> simp at hu <;> omega
  omega

private abbrev walk {n : ℕ} (x : Fin (n+1) → R) :=
  ∀ i : Fin n, ok (x i.castSucc) (x i.succ)
private def pre {n : ℕ} (r : R) (x : Fin n → R) : Fin (n+1) → R := Fin.cons r x
private lemma peel {n : ℕ} (r s : R) (x : Fin n → R) :
    walk (pre r (pre s x)) ↔ ok r s ∧ walk (pre s x) := by
  unfold walk
  rw [Fin.forall_fin_succ]
  simp only [pre,Fin.castSucc_zero,Fin.castSucc_succ,Fin.cons_zero,Fin.cons_succ]

-- Count words starting with r and having n more rows.
private def t : ℕ → R → ℤ
  | 0,_ => 1
  | n+1,r => ∑ s ∈ univ.filter (ok r), t n s

private lemma ways (n : ℕ) (r : R) :
    t n r = ∑ x : Fin n → R, if walk (pre r x) then 1 else 0 := by
  induction n generalizing r with
  | zero => simp [t,walk]
  | succ n ih =>
    rw [t,sum_filter,← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    change _ = ∑ x : Fin n → R, if walk (pre r (pre s x)) then 1 else 0
    by_cases h : ok r s
    · simp only [ih,peel,eq_true h,true_and,if_true]
    simp only [peel,eq_false h,false_and,if_false,sum_const_zero]

private def N (n : ℕ) : ℤ := ∑ r, ∑ s ∈ univ.filter (fun s => seed r s ∧ ok r s), t n s
private lemma total (n : ℕ) : (a (n+2) : ℤ) = N n := by
  rw [a,card_filter,Nat.cast_sum,← (Fin.consEquiv (fun _ => R)).sum_comp,
    Fintype.sum_prod_type,N]
  refine sum_congr rfl fun r _ => ?_
  rw [← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type,sum_filter]
  refine sum_congr rfl fun s _ => ?_
  rw [ways,ite_sum_zero]
  refine sum_congr rfl fun x _ => ?_
  let y := pre r (pre s x)
  have u : Cond y ∧ RowMajorNew y ↔ (seed r s ∧ ok r s) ∧ walk (pre s x) := by
    rw [straight]
    change walk (pre r (pre s x)) ∧ RowMajorNew y ↔ _
    rw [peel]
    by_cases h : ok r s
    · rw [firstTwo y h]
      change (ok r s ∧ _) ∧ seed r s ↔ _
      tauto
    tauto
  change (↑(if Cond y ∧ RowMajorNew y then (1:ℕ) else 0) : ℤ) = _
  simp only [u,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_and]

private lemma recT (n : ℕ) (r : R) : t (n+2) r = 8*t (n+1) r - 10*t n r := by
  induction n generalizing r with
  | zero => revert r; decide +kernel
  | succ n ih =>
    have step (i : ℕ) : t i.succ r = ∑ s ∈ univ.filter (ok r), t i s := by rw [t]
    simp only [Nat.succ_add,step,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun s _ => ih s

private lemma recA (n : ℕ) : (a (n+4) : ℤ) = 8*a (n+3) - 10*a (n+2) := by
  rw [total (n+2),total (n+1),total n]
  simp only [N,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun s _ => recT n s

private lemma a1 : a 1 = 2 := by
  have h (x : Fin 1 → R) : Cond x := fun _ _ _ => .inl (Subsingleton.elim _ _)
  simp only [a,h,true_and]
  decide +kernel
private lemma a2 : a 2 = 9 := by
  have e : N 0 = 9 := by decide +kernel
  exact_mod_cast (total 0).trans e
private lemma a3 : a 3 = 57 := by
  have e : N 1 = 57 := by decide +kernel
  exact_mod_cast (total 1).trans e

set_option maxHeartbeats 1800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a223381.main := by
  constructor
  · ring_nf
    ext n
    by_cases h : n ≤ 3
    · interval_cases n <;> simp [a1,a2,a3,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow'] <;> norm_num
    obtain ⟨k,rfl⟩ : ∃ k,n=k+4 := ⟨n-4,by omega⟩
    simp (disch := omega) [← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_sub_assoc]
    have e := congrArg (Int.cast (R:=ℚ)) (recA k)
    push_cast at e
    linear_combination e
  intro n hn
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 3
    · interval_cases n <;> norm_num [a2,a3] <;> ring_nf <;>
        simp only [show Real.sqrt 6 ^ 4 = 36 by linear_combination (Real.sqrt 6 ^ 2 + 6)*hs,hs] <;> norm_num
    obtain ⟨k,rfl⟩ : ∃ k,n=k+4 := ⟨n-4,by omega⟩
    have e := congrArg (Int.cast (R:=ℝ)) (recA k)
    push_cast at e
    rw [e,ih (k+3) (by omega) (by omega),ih (k+2) (by omega) (by omega)]
    have t (x : ℝ) (h : x^2 = 8*x-10) : x^(k+4) = 8*x^(k+3)-10*x^(k+2) := by
      rw [pow_add x (k+2) 2,h,pow_succ x (k+2)]
      ring
    rw [t (4-Real.sqrt 6) (by linear_combination hs),t (4+Real.sqrt 6) (by linear_combination hs)]
    ring
