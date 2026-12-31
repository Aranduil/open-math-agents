import OMAStatements.S_oeis_a309846

open OMA.S_oeis_a309846 Polynomial Finset

private abbrev R := ZMod 4
private def d (i : ℕ) : R × R := (1,(-1)^i)
private noncomputable def f (n : ℕ) (s : Finset ℕ) : Polynomial ℤ := X^n+∑ i ∈ s,X^i

private lemma good (n : ℕ) (hn : 0 < n) (s : Finset ℕ) (h : s ⊆ range n) :
    (∀ k : ℤ,(4:ℤ) ∣ (f n s).eval k) ↔
    2 ≤ n ∧ s ⊆ Ico 2 n ∧ d n+∑ i ∈ s,d i=0 := by
  let g (k : R) := k^n+∑ i ∈ s,k^i
  have v (k : ℤ) : (4:ℤ) ∣ (f n s).eval k ↔ g k=0 := by
    rw [show (4:ℤ)=↑(4:ℕ) from rfl,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [g,f,Polynomial.eval_finsetSum]
  simp only [v]
  have r : d n+∑ i ∈ s,d i=0 ↔ g 1=0 ∧ g (-1)=0 := by
    simp [Prod.ext_iff,d,g,Prod.fst_sum,Prod.snd_sum]
  rw [r]
  have z (x : R) (q : x^2=0) (m : ℕ) (hm : 2 ≤ m) : x^m=0 :=
    pow_eq_zero_of_le hm q
  constructor
  · intro e
    have h0 : 0 ∉ s := by
      intro u
      have eq := e 0
      simp [g,zero_pow hn.ne',zero_pow_eq,u] at eq
      exact (by decide : (1:R) ≠ 0) eq
    have E (i : ℕ) (hi : i ≠ 0) :
        (2:R)^i = if 1=i then 2 else 0 := by
      split
      next b => rw [← b,pow_one]
      exact z _ (by decide) _ (by omega)
    have eq := e 2
    change (2:R)^n + ∑ i ∈ s,(2:R)^i = 0 at eq
    rw [E _ hn.ne',sum_congr rfl (fun i hi => E i (by rintro rfl;contradiction)),
      sum_ite_eq] at eq
    have h1 : 2 ≤ n := by
      by_contra a
      have p : 1 ∉ s := fun b => by have := mem_range.mp (h b);omega
      rw [if_pos (by omega),if_neg p] at eq
      exact (by decide : (2:R)+0 ≠ 0) eq
    have u : 1 ∉ s := by
      intro w
      rw [if_neg (by omega),if_pos w] at eq
      exact (by decide : (0:R)+2 ≠ 0) eq
    refine ⟨h1,?_,by simpa using e 1,by simpa using e (-1)⟩
    intro i hi
    have := mem_range.mp (h hi)
    have : i ≠ 0 ∧ i ≠ 1 := by grind
    exact mem_Ico.mpr (by omega)
  rintro ⟨a,b,e,l⟩ k
  rcases (by decide : ∀ x : R, x=1 ∨ x= -1 ∨ x^2=0) k with p|p|p
  · rwa [p]
  · rwa [p]
  unfold g
  rw [z _ p _ a,sum_eq_zero (fun i hi => z _ p _ (mem_Ico.mp (b hi)).1),add_zero]

private def F : ℕ → R × R → ℕ
  | 0,x => if x=0 then 1 else 0
  | m+1,x => F m x+F m (x+d (m+2))

private lemma ways (m : ℕ) (x : R × R) : F m x = ∑ s ∈ (Ico 2 (m+2)).powerset,
    if x+∑ i ∈ s,d i=0 then 1 else 0 := by
  induction m generalizing x with
  | zero => simp [F,-sum_boole]
  | succ m ih =>
    have e : Ico 2 (m+1+2)=insert (m+2) (Ico 2 (m+2)) := by ext;simp;omega
    rw [F,ih,ih,e,sum_powerset_insert (by simp)]
    congr 1
    refine sum_congr rfl fun s h => ?_
    rw [sum_insert (fun p => lt_irrefl _ (mem_Ico.mp (mem_powerset.mp h p)).2),add_assoc]

private lemma cnt (n : ℕ) (hn : 0 < n) : a n=if 2 ≤ n then F (n-2) (d n) else 0 := by
  classical
  let q := fun s => ∀ k : ℤ,(4:ℤ) ∣ (f n s).eval k
  change ((image (f n) (range n).powerset).filter (fun v => ∀ k : ℤ,(4:ℤ) ∣ v.eval k)).card=_
  rw [filter_image,card_image_of_injOn]
  · change ((range n).powerset.filter q).card=_
    split
    next h =>
      rw [ways,Nat.sub_add_cancel h,sum_boole,Nat.cast_id]
      congr 1
      ext s
      simp only [mem_filter,mem_powerset]
      by_cases t : s ⊆ range n
      · simp [q,good n hn s t,t,h]
      have u : ¬s ⊆ Ico 2 n := fun p => t fun i hi => mem_range.mpr (mem_Ico.mp (p hi)).2
      simp [t,u]
    next h =>
      rw [card_eq_zero]
      exact filter_eq_empty_iff.mpr fun s g a => h ((good n hn s (mem_powerset.mp g)).mp a).1
  intro s _ t _ eq
  have co (u : Finset ℕ) (i : ℕ) : (f n u).coeff i =
      (if i=n then 1 else 0)+(if i ∈ u then 1 else 0) := by
    simp [f,finsetSum_coeff,coeff_X_pow]
  ext i
  have := congrArg (fun w : Polynomial ℤ => w.coeff i) eq
  simp only [co,add_right_inj] at this
  split_ifs at this <;> simp_all

private lemma d8 (i : ℕ) : d (i+8) = d i := by simp [d,pow_add,show (-1:R)^8=1 by decide]

-- Each pair of consecutive column types translates the two evaluations by
-- (1,1) and (1,-1). Their squares agree exactly in the reachable parity class.
private lemma block (m : ℕ) (x : R × R) :
    F (m+3+8) x = 16*F (m+3) x + if x.1^2=x.2^2 then 30*2^(m+3) else 0 := by
  induction m generalizing x with
  | zero =>
    revert x
    decide +kernel
  | succ m ih =>
    rw [show m+1+3+8=m+3+8+1 by omega,show m+1+3=m+3+1 by omega,F.eq_2 x (m+3+8),F.eq_2 x (m+3),
      show m+3+8+2=m+3+2+8 by omega,d8,ih,ih]
    have a : (x+d (m+3+2)).1^2=(x+d (m+3+2)).2^2 ↔ x.1^2=x.2^2 := by
      have b : ∀ y : R × R,∀ k : R,k=1 ∨ k= -1 →
          ((y+(1,k)).1^2=(y+(1,k)).2^2 ↔ y.1^2=y.2^2) := by decide
      exact b x _ (neg_one_pow_eq_or R (m+3+2))
    simp only [a]
    split <;> ring

private def A (m : ℕ) := F (m+3) (d (m+5))

private lemma recA (m : ℕ) : A (m+8)=16*A m+240*2^m := by
  unfold A
  rw [show m+8+5=m+5+8 by omega,show m+8+3=m+3+8 by omega,d8,block]
  rw [if_pos (by simp [d];rw [← pow_mul,mul_comm _ 2,pow_mul,show (-1:R)^2=1 by decide,one_pow])]
  ring

private lemma shape (m : ℕ) : A m=2^m ∨
    ∃ k : Fin (m+1), A m=2^m+2^k.val ∨ A m+2^k.val=2^m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h : m<8
    · clear ih
      revert m
      decide +kernel
    obtain ⟨n,rfl⟩ : ∃ n,m=n+8 := ⟨m-8,by omega⟩
    rw [recA,pow_add]
    rcases ih n (by omega) with e|⟨k,e⟩
    · left;rw [e];ring
    right
    refine ⟨⟨k.val+4,by omega⟩,?_⟩
    simp only [pow_add]
    rcases e with e|e
    · left;rw [e];ring
    right;linarith

private lemma value (n : ℕ) (h : 5 ≤ n) :
    a n=2^(n-5) ∨ ∃ k : ℕ,k ≤ n-5 ∧
    (a n=2^k*(2^(n-k-5)+1) ∨ a n=2^k*(2^(n-k-5)-1)) := by
  rw [cnt _ (by omega),if_pos (by omega),show n-2=n-5+3 by omega,
    show d n=d (n-5+5) by rw [Nat.sub_add_cancel h]]
  rcases shape (n-5) with e|⟨k,e⟩
  · exact Or.inl e
  refine Or.inr ⟨k,by omega,?_⟩
  change A (n-5)=_ ∨ A (n-5)=_
  rw [mul_add,mul_one,Nat.mul_sub,mul_one,← pow_add,show k.val+(n-k.val-5)=n-5 by omega]
  exact e.imp_right fun j => by omega

theorem OMA.solution : type_of% @OMA.S_oeis_a309846.main := by
  refine ⟨value,?_⟩
  intro n hn
  by_cases h : 5 ≤ n
  · rcases value n h with e|⟨k,hk,e⟩
    · left;rw [e,show (n:ℤ)-5=↑(n-5:ℕ) by omega,zpow_natCast];norm_num
    right
    refine ⟨k,?_⟩
    rw [← Nat.cast_sub (by omega : k ≤ n),show ((n-k:ℕ):ℤ)-5=↑(n-k-5:ℕ) by omega,
      zpow_natCast,zpow_natCast]
    rcases e with e|e
    · left;exact_mod_cast e
    right;rw [e]
    push_cast [Nat.cast_sub (Nat.one_le_two_pow : 1 ≤ 2^(n-k-5))]
    rfl
  have z : a n=0 := by
    rw [cnt _ hn]
    interval_cases n <;> decide
  refine Or.inr ⟨(n:ℤ)-5,Or.inr ?_⟩
  simp [z]
