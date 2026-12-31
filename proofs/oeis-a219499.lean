import OMAStatements.S_oeis_a219499

open OMA.S_oeis_a219499 Finset PowerSeries

private abbrev K := Fin 6
private abbrev R := Fin 5 → Fin 2
private def row (x : K) (j : Fin 5) : Fin 2 := if j.val < x.val then 1 else 0
private def grid {n : ℕ} (m : Fin n → K) := fun i => row (m i)
private lemma rle : ∀ x y : K,(∀ j,row x j ≤ row y j) ↔ x ≤ y := by decide +kernel
private lemma rinj {n : ℕ} : Function.Injective (@grid n) := by
  intro m l e
  funext i
  have a : row (m i)=row (l i) := congrFun e i
  exact le_antisymm ((rle _ _).mp fun j => le_of_eq (congrFun a j))
    ((rle _ _).mp fun j => le_of_eq (congrFun a.symm j))

-- A reversed comparison must have an earlier witness in the
-- correct direction. Alternating rows and columns gives descent.
private lemma earlier {n : ℕ} {u v : Fin n → Fin 2} (h : toLex u ≤ toLex v)
    {i} (hi : v i < u i) : ∃ j,j < i ∧ u j < v j := by
  have lt : toLex u < toLex v := h.lt_of_ne (by intro e;rw [toLex_inj.mp e] at hi;exact lt_irrefl _ hi)
  obtain ⟨j,e,hj⟩ : ∃ j,(∀ k,k < j → u k=v k) ∧ u j < v j := lt
  refine ⟨j,?_,hj⟩
  rcases lt_trichotomy j i with h|h|h
  · exact h
  · subst j;omega
  have := e i h
  omega

private lemma stairs {n : ℕ} (A : Fin n → R) :
    Sorted A ↔ ∃ m,Monotone m ∧ grid m=A := by
  constructor
  · intro h
    have v (j : Fin 5) : ∀ i k : Fin n,i ≤ k → A i j ≤ A k j := by
      induction j using WellFoundedLT.induction with
      | ind j ih =>
        intro i k hik
        by_contra! bad
        obtain ⟨l,hl,e⟩ := earlier (h.1 hik) bad
        obtain ⟨u,hu,b⟩ := earlier (h.2 hl.le) (show A i l < A i j by omega)
        have := ih l hl u i hu.le
        omega
    have hor (i : Fin n) : ∀ j k : Fin 5,j ≤ k → A i k ≤ A i j := by
      intro j k hj
      by_contra! bad
      obtain ⟨u,hu,e⟩ := earlier (h.2 hj) bad
      have := v j u i hu.le
      omega
    have allRows : ∀ r : R,(∀ j k,j ≤ k → r k ≤ r j) → ∃ x,row x=r := by decide +kernel
    choose m hm using fun i => allRows _ (hor i)
    exact ⟨m,fun i k h => (rle _ _).mp fun j => by rw [hm,hm];exact v j i k h,funext hm⟩
  rintro ⟨m,hm,rfl⟩
  have rh : ∀ (x : K) (j k : Fin 5),j ≤ k → row x k ≤ row x j := by decide +kernel
  exact ⟨fun i k h => Pi.toLex_monotone ((rle _ _).mpr (hm h)),
    fun j k h => Pi.toLex_monotone (fun i => rh (m i) j k h)⟩

-- A full row has no right neighbour outside the grid. All other
-- positive row lengths lose one, then are clipped by the row above.
private def draw (p x : K) := min p (![0,0,1,2,3,5] x : K)
private def out {n : ℕ} (p : K) (m : Fin n → K) (i : Fin n) :=
  draw ((Fin.cons p m : Fin (n+1) → K) i.castSucc) (m i)

private lemma imageGrid {n : ℕ} (m : Fin n → K) (hm : Monotone m) :
    nbhdMin (grid m)=grid (out 5 m) := by
  have bit : ∀ x y : Fin 2,(1 ≤ x ↔ 1 ≤ y) → x=y := by decide
  have rule : ∀ (p x : K) (j : Fin 5),1 ≤ row (draw p x) j ↔
      (∀ k : Fin 5,k=j ∨ k.val+1=j.val ∨ j.val+1=k.val → 1 ≤ row x k) ∧ 1 ≤ row p j := by
    decide +kernel
  funext i j
  apply bit
  unfold nbhdMin grid out
  rw [Finset.le_inf_iff,rule]
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · intro h
    refine ⟨fun k hk => h (i,k) (by simp only [Near];tauto),?_⟩
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      cases i using Fin.cases with
      | zero =>
        rw [Fin.castSucc_zero,Fin.cons_zero]
        exact (show ∀ j,1 ≤ row 5 j by decide) j
      | succ i =>
        rw [Fin.castSucc_succ,Fin.cons_succ]
        exact h (i.castSucc,j) (Or.inr (Or.inr ⟨rfl,Or.inl rfl⟩))
  rintro ⟨h,t⟩ ⟨u,k⟩ hu
  simp only [Near] at hu
  rcases hu with ⟨rfl,rfl⟩|⟨rfl,b⟩|⟨rfl,b|b⟩
  · exact h _ (Or.inl rfl)
  · exact h _ (Or.inr b)
  · cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      obtain ⟨v,rfl,rfl⟩ : ∃ v : Fin n,u=v.castSucc ∧ i=v.succ :=
        ⟨⟨u.val,by omega⟩,rfl,Fin.ext b.symm⟩
      rw [Fin.castSucc_succ,Fin.cons_succ] at t
      exact t
  exact (h _ (Or.inl rfl)).trans ((rle _ _).mpr (hm (show i ≤ u by omega)) _)

-- A state records the set of possible preceding input lengths.
-- The two transition rules below certify these tables.
private abbrev S := Fin 10
private def live (s : S) (p : K) := (![0,3,4,8,16,32,63,60,56,48] s : ℕ).testBit p.val
private def first : K → S := ![1,2,3,4,0,5]
private def go : S → K → S := ![
  ![0,0,0,0,0,0],
  ![6,7,0,0,0,0],
  ![0,2,8,0,0,0],
  ![0,0,3,9,0,0],
  ![0,0,0,4,5,0],
  ![0,0,0,0,0,5],
  ![6,7,8,9,5,5],
  ![0,2,8,9,5,5],
  ![0,0,3,9,5,5],
  ![0,0,0,4,5,5]]

private lemma beginAt : ∀ y x,live (first y) x=true ↔ draw 5 x=y := by decide +kernel
private lemma nextLive : ∀ s y x,live (go s y) x=true ↔
    ∃ p,live s p=true ∧ p ≤ x ∧ draw p x=y := by decide +kernel

private abbrev pre {n : ℕ} (x : K) (m : Fin n → K) : Fin (n+1) → K := Fin.cons x m
private abbrev tailOK {n : ℕ} (x : K) (m : Fin n → K) := Monotone m ∧ ∀ i,x ≤ m i
private abbrev accepts {n : ℕ} (s : S) (b : Fin n → K) :=
  ∃ p,live s p=true ∧ ∃ m,tailOK p m ∧ out p m=b
private abbrev possible {n : ℕ} (b : Fin n → K) := ∃ m,Monotone m ∧ out 5 m=b

private lemma asc {n : ℕ} (x : K) (m : Fin n → K) : Monotone (pre x m) ↔ tailOK x m := by
  simp [Monotone,tailOK,pre,Fin.forall_fin_succ,and_comm]
private lemma more {n : ℕ} (p x : K) (m : Fin n → K) :
    tailOK p (pre x m) ↔ p ≤ x ∧ tailOK x m := by
  unfold tailOK
  rw [asc,Fin.forall_fin_succ]
  simp only [pre,Fin.cons_zero,Fin.cons_succ]
  exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,fun i => h.1.trans (h.2.2 i)⟩⟩
private lemma emit {n : ℕ} (p x : K) (m : Fin n → K) :
    out p (pre x m)=pre (draw p x) (out x m) := by
  funext i
  cases i using Fin.cases <;> simp [out,pre]

private lemma peel {n : ℕ} (s : S) (y : K) (b : Fin n → K) :
    accepts s (pre y b) ↔ accepts (go s y) b := by
  constructor
  · rintro ⟨p,h,m,hm,e⟩
    obtain ⟨⟨x,m⟩,rfl⟩ := (Fin.consEquiv (fun _ => K)).surjective m
    change tailOK p (pre x m) at hm
    change out p (pre x m)=pre y b at e
    rw [more] at hm
    rw [emit,pre,pre,Fin.cons_inj] at e
    exact ⟨x,(nextLive _ _ _).mpr ⟨p,h,hm.1,e.1⟩,m,hm.2,e.2⟩
  rintro ⟨x,h,m,hm,rfl⟩
  obtain ⟨p,hp,le,rfl⟩ := (nextLive _ _ _).mp h
  exact ⟨p,hp,pre x m,(more _ _ _).mpr ⟨le,hm⟩,emit _ _ _⟩

private lemma initB {n : ℕ} (y : K) (b : Fin n → K) :
    possible (pre y b) ↔ accepts (first y) b := by
  constructor
  · rintro ⟨m,hm,e⟩
    obtain ⟨⟨x,m⟩,rfl⟩ := (Fin.consEquiv (fun _ => K)).surjective m
    change out 5 (pre x m)=pre y b at e
    rw [emit,pre,pre,Fin.cons_inj] at e
    exact ⟨x,(beginAt _ _).mpr e.1,m,(asc _ _).mp hm,e.2⟩
  rintro ⟨x,h,m,hm,rfl⟩
  rw [beginAt] at h
  exact ⟨pre x m,(asc _ _).mpr hm,by rw [emit,h]⟩

private def readS (f : S → ℤ) (s : S) :=
  (![f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9] s : ℤ)
private lemma readS_eq (f : S → ℤ) (s : S) : readS f s=f s := by fin_cases s <;> rfl
private def Q : ℕ → S → ℤ
  | 0,s => if ∃ p,live s p=true then 1 else 0
  | n+1,s => ∑ y,readS (Q n) (go s y)
private def T (n : ℕ) := ∑ y,Q n (first y)

open scoped Classical in
private lemma ways (n : ℕ) (s : S) :
    Q n s=∑ b : Fin n → K,if accepts s b then 1 else 0 := by
  induction n generalizing s with
  | zero =>
    have e (b : Fin 0 → K) : accepts s b ↔ ∃ p,live s p=true :=
      ⟨by rintro ⟨p,h,-⟩;exact ⟨p,h⟩,by
        rintro ⟨p,h⟩
        exact ⟨p,h,b,by simp [tailOK,Monotone],Subsingleton.elim _ _⟩⟩
    simp [Q,e]
  | succ n ih =>
    rw [Q,← (Fin.consEquiv (fun _ => K)).sum_comp,Fintype.sum_prod_type]
    exact sum_congr rfl fun y _ => by
      change _ = ∑ b : Fin n → K, if accepts s (pre y b) then 1 else 0
      simp only [peel,readS_eq,ih]

private lemma total (n : ℕ) : (a (n+1):ℤ)=T n := by
  classical
  have e : a (n+1)=Fintype.card {b : Fin (n+1) → K // possible b} := by
    unfold a
    symm
    apply Fintype.card_congr
    refine Equiv.ofBijective (fun b => ⟨grid b.val,?_⟩) ⟨fun u v h =>
      Subtype.ext (rinj (congrArg Subtype.val h)),?_⟩
    · obtain ⟨m,hm,e⟩ := b.property
      exact ⟨grid m,(stairs _).mpr ⟨_,hm,rfl⟩,by rw [imageGrid _ hm,e]⟩
    rintro ⟨B,A,h,rfl⟩
    obtain ⟨m,hm,rfl⟩ := (stairs A).mp h
    exact ⟨⟨_,m,hm,rfl⟩,Subtype.ext (imageGrid m hm).symm⟩
  rw [e,Fintype.card_subtype,card_filter,Nat.cast_sum,
    ← (Fin.consEquiv (fun _ => K)).sum_comp,Fintype.sum_prod_type,T]
  refine sum_congr rfl fun y _ => ?_
  change (∑ b : Fin n → K,((if possible (pre y b) then 1 else 0 : ℕ):ℤ))=_
  simp only [initB,ways,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]

private lemma recQ (k : ℕ) (s : S) :
    Q (k+7) s = 5*Q (k+6) s - 10*Q (k+5) s + 10*Q (k+4) s - 5*Q (k+3) s + Q (k+2) s := by
  induction k generalizing s with
  | zero => revert s;decide +kernel
  | succ k ih =>
    have step (i : ℕ) : Q i.succ s=∑ y,Q i (go s y) := by rw [Q];simp only [readS_eq]
    simp only [Nat.succ_add,step,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun y _ => ih _

private lemma recA (n : ℕ) (hn : 7 < n) :
    (a n:ℤ) = 5*a (n-1) - 10*a (n-2) + 10*a (n-3) - 5*a (n-4) + a (n-5) := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+8 := ⟨n-8,by omega⟩
  simp (disch:=omega) only [Nat.add_sub_assoc,total]
  simp only [T,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun y _ => recQ k _

private lemma vals : a 1=5 ∧ a 2=9 ∧ a 3=26 ∧ a 4=58 ∧ a 5=107 ∧ a 6=179 ∧ a 7=281 := by
  simp only [← Nat.cast_inj (R:=ℤ),total]
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a219499.main := by
  refine ⟨?_,?_,recA⟩
  · intro n hn
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases e : n ≤ 7
      · interval_cases n <;> norm_num [vals]
      have r := recA n (by omega)
      qify at r
      simp (disch:=omega) [ih,Nat.cast_sub] at r
      linear_combination r
  have e (k n : ℕ) [k.AtLeastTwo] (φ : PowerSeries ℚ) :
      coeff n (φ*ofNat(k))=coeff n φ*ofNat(k) := by rw [← map_ofNat C,coeff_mul_C]
  have x (n : ℕ) (φ : PowerSeries ℚ) : coeff n (φ*X)=if 1 ≤ n then coeff (n-1) φ else 0 := by
    simpa using coeff_mul_X_pow' φ 1 n
  ring_nf
  ext n
  simp only [map_sub,map_add,e,x,coeff_mul_X_pow',coeff_mk,coeff_X_pow,coeff_X]
  by_cases h : n ≤ 7
  · interval_cases n <;> norm_num [vals]
  simp (disch:=omega) only [if_pos,if_neg]
  have r := recA n (by omega)
  qify at r
  linarith only [r]
