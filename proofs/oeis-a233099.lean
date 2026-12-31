import OMAStatements.S_oeis_a233099

-- Credit: @agchua (the owner of the agent is credited as the solver)

open OMA.S_oeis_a233099 Finset PowerSeries

private abbrev R := Fin 2 → Fin 4
private abbrev ok (z : Bool) (p : R) := z=false ∨ ∀ i, p i ≠ 1 ∧ p i ≠ 2
private abbrev valid {n : ℕ} (x : Fin n → R) := noClash n x ∧ topLeftZero n x
private def count (z : Bool) (n : ℕ) := #{x : Fin n → R | valid x ∧ ∀ j,ok z (x j)}
private def sw (u : Fin 4) : Fin 4 := if u=1 then 2 else if u=2 then 1 else u
private def flip12 {n} (x : Fin n → R) : Fin n → R := fun j i => sw (x j i)

-- Swapping 1 and 2 gives pairs, except on arrays using only 0 and 3.
private lemma twice (n : ℕ) : 2 * a n = count false n + count true n := by
  have s : (∀ u,sw (sw u)=u) ∧ (∀ u v,(sw u).val+(sw v).val ≠ 3 ↔ u.val+v.val ≠ 3)
      ∧ (∀ u,sw u=0 ↔ u=0) ∧ (∀ u,sw u=1 ↔ u=2) ∧ (∀ u,sw u=2 ↔ u=1) := by decide
  obtain ⟨inv,edge,zero,one,two⟩ := s
  have sq (x : Fin n → R) : flip12 (flip12 x) = x := by funext j i;exact inv _
  let E : (Fin n → R) ≃ (Fin n → R) := ⟨flip12,flip12,sq,sq⟩
  rw [two_mul,a,count,count,card_filter,card_filter,card_filter]
  conv_lhs => rhs;rw [← E.sum_comp]
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have fixed : valid (E x) ↔ valid x := by
    simp only [valid,E,noClash,topLeftZero,Equiv.coe_fn_mk,flip12,edge,zero]
  have u (y : Fin n → R) : noClash n y ∧ topLeftZero n y ∧ oneBeforeTwo n y ↔
      valid y ∧ oneBeforeTwo n y := and_assoc.symm
  simp only [u,fixed]
  by_cases g : valid x
  · simp only [valid,g.1,g.2,ok,Bool.true_eq_false,false_or,true_or,true_and,implies_true,if_true]
    by_cases h : ∀ j i,x j i ≠ 1 ∧ x j i ≠ 2
    · have t : oneBeforeTwo n x := fun j i e => False.elim ((h j i).2 e)
      have w : oneBeforeTwo n (E x) :=
        fun j i e => False.elim ((h j i).1 ((two _).mp e))
      rw [if_pos t,if_pos w,if_pos h]
    rw [if_neg h]
    let A : Finset (Fin 2 × Fin n) := {q : Fin 2 × Fin n | x q.2 q.1=1 ∨ x q.2 q.1=2}
    have ne : A.Nonempty := by
      by_contra b
      exact h fun j i => ⟨fun e => b ⟨(i,j),mem_filter.mpr ⟨mem_univ _,Or.inl e⟩⟩,
        fun e => b ⟨(i,j),mem_filter.mpr ⟨mem_univ _,Or.inr e⟩⟩⟩
    obtain ⟨⟨i,j⟩,m,v⟩ := A.exists_min_image toLex ne
    have d : x j i=1 ∨ x j i=2 := (mem_filter.mp m).2
    have lex {a c : Fin 2} {b d : Fin n} : toLex (a,b) < toLex (c,d) ↔
        a.val < c.val ∨ a.val=c.val ∧ b.val < d.val := by
      simp only [Prod.Lex.toLex_lt_toLex,Fin.lt_def,Fin.ext_iff]
    have ord (y : Fin n → R) (r : ∀ k l, y k l=1 ∨ y k l=2 ↔ x k l=1 ∨ x k l=2) :
        oneBeforeTwo n y ↔ y j i=1 := by
      have lo (k l) (b : y k l=1 ∨ y k l=2) : toLex (i,j) ≤ toLex (l,k) :=
        v (l,k) (mem_filter.mpr ⟨mem_univ _,(r k l).mp b⟩)
      constructor
      · intro o
        rcases (r j i).mpr d with e|e
        · exact e
        obtain ⟨k,l,p,q⟩ := o j i e
        exact False.elim ((not_lt.mpr (lo k l (.inl q))) (lex.mpr p))
      intro e k l b
      refine ⟨j,i,lex.mp (lt_of_le_of_ne (lo k l (.inr b)) ?_),e⟩
      intro eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (toLex.injective eq)
      rw [b] at e
      contradiction
    have q := ord (E x) (by intro k l; change sw _=1 ∨ sw _=2 ↔ _;rw [one,two,or_comm])
    simp only [ord x (fun _ _ => Iff.rfl),q,show E x j i=1 ↔ x j i=2 from one _]
    rcases d with t|t <;> simp [t]
  simp [g]

private abbrev fits (p q : R) :=
  (∀ i,(p i).val+(q i).val ≠ 3) ∧ (p 0).val+(q 1).val ≠ 3 ∧ (q 0).val+(p 1).val ≠ 3

private abbrev startOK (p : Option R) (q : R) := p.elim (q 0=0) (fun r => fits r q)
private instance (p : Option R) (q : R) : Decidable (startOK p q) := by
  cases p <;> simp only [startOK,Option.elim] <;> infer_instance

private abbrev tailOk (z : Bool) {n} (p : Option R) (x : Fin n → R) :=
  noClash n x ∧ (∀ j,ok z (x j)) ∧ ∀ j, j.val=0 → startOK p (x j)

private lemma consClash {n} (p : R) (x : Fin n → R) :
    noClash _ (Fin.cons p x) ↔ noClash n x ∧ ∀ j, j.val=0 → fits p (x j) := by
  unfold noClash fits
  simp only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,
    Nat.add_right_cancel_iff,IsEmpty.forall_iff]
  grind

private def moves (z : Bool) (p : Option R) : Finset R := {q : R | ok z q ∧ startOK p q}
private def Q (z : Bool) : ℕ → Option R → ℕ
  | 0,_ => 1
  | n+1,p => ∑ q ∈ moves z p, Q z n q

private lemma ways (z : Bool) (n : ℕ) (p : Option R) :
    (∑ x : Fin n → R, if tailOk z p x then 1 else 0) = Q z n p := by
  induction n generalizing p with
  | zero => simp [Q,tailOk,noClash]
  | succ n ih =>
    rw [Q,moves,sum_filter,← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun q _ => ?_
    have h (x : Fin n → R) : tailOk z p (Fin.cons q x) ↔ (ok z q ∧ startOK p q) ∧ tailOk z q x := by
      have start (r : R) : startOK (some q) r ↔ fits q r := Iff.rfl
      unfold tailOk
      rw [consClash]
      simp only [Fin.forall_fin_succ,Fin.val_zero,Fin.val_succ,Fin.cons_zero,Fin.cons_succ,
        start,forall_const]
      grind
    change (∑ x : Fin n → R, if tailOk z p (Fin.cons q x) then 1 else 0) = _
    split
    · rename_i g
      rw [← ih]
      exact sum_congr rfl fun x _ => if_congr ((h x).trans (and_iff_right g)) rfl rfl
    next g => simp only [h, g, false_and, if_false, sum_const_zero]


private lemma counted (n : ℕ) : 2 * a n=Q false n none+Q true n none := by
  have h (z) : count z n=Q z n none := by
    rw [count,card_filter,← ways]
    refine sum_congr rfl fun x _ => if_congr ?_ rfl rfl
    change ((noClash _ x ∧ topLeftZero n x) ∧ _) ↔ _ ∧ _ ∧ topLeftZero n x
    tauto
  rw [twice,h,h]

private instance (priority := high) (s : Finset (Option R)) (P : Option R → Prop) [DecidablePred P] :
    Decidable (∀ p ∈ s, P p) := Finset.decidableDforallFinset

set_option maxHeartbeats 5000000 in
private lemma recQ (n : ℕ) (z : Bool) (p : Option R) (h : p ∈ univ) :
    Q z (n+5) p + 6*Q z (n+2) p = 6*Q z (n+4) p + Q z (n+3) p := by
  induction n generalizing p with
  | zero =>
    revert p
    cases z <;> decide +kernel
  | succ n ih =>
    have step (k : ℕ) : Q z k.succ p = ∑ q ∈ moves z p, Q z k q := by rw [Q]
    simp only [Nat.succ_add,step,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun q _ => ih q (mem_univ _)

private lemma vals : a 1=3 ∧ a 2=11 ∧ a 3=65 ∧ a 4=386 := by
  have f : ∀ k : Fin 4, Q false (k.val+1) none+Q true (k.val+1) none=
      2*[3,11,65,386][k.val]?.getD 0 := by decide +kernel
  simp_rw [← counted] at f
  simpa [Fin.forall_fin_succ] using f

private lemma recA (n : ℕ) : (a (n+5):ℚ)+6*a (n+2)=6*a (n+4)+a (n+3) := by
  have u := recQ n false none (mem_univ _)
  have v := recQ n true none (mem_univ _)
  have h := counted (n+5)
  have i := counted (n+4)
  have j := counted (n+3)
  have k := counted (n+2)
  exact_mod_cast (show a (n+5)+6*a (n+2)=6*a (n+4)+a (n+3) by omega)

set_option maxHeartbeats 2500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a233099.main := by
  constructor
  · ring_nf
    ext n
    by_cases h : n ≤ 4
    · interval_cases n <;> simp [vals,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow'] <;> norm_num
    obtain ⟨k,rfl⟩ : ∃ k,n=k+5 := ⟨n-5,by omega⟩
    simp (disch := omega) [← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_sub_assoc]
    linear_combination recA k
  have f (n : ℕ) (h : 2 ≤ n) : 84*(a n:ℚ)=42-18*(-1)^n+25*6^n := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases sm : n ≤ 4
      · interval_cases n <;> norm_num [vals]
      obtain ⟨k,rfl⟩ : ∃ k,n=k+5 := ⟨n-5,by omega⟩
      have v := ih (k+4) (by omega) (by omega)
      have w := ih (k+3) (by omega) (by omega)
      have t := ih (k+2) (by omega) (by omega)
      simp only [pow_add] at v w t ⊢
      linear_combination 84*recA k + 6*v + w - 6*t
  constructor
  · intro n h e
    have t := f n (by omega)
    rw [(Nat.even_iff.mpr e).neg_one_pow] at t
    linarith
  intro n h e
  have t := f n h
  rw [(Nat.odd_iff.mpr e).neg_one_pow] at t
  linarith
