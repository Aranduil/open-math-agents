import OMAStatements.S_oeis_a211851

open OMA.S_oeis_a211851 Finset PowerSeries
noncomputable section
open scoped Classical

private abbrev W (N m : ℕ) := Fin (m+1) → Fin N
variable {N m : ℕ}
private def hi (x : W N m) := univ.sup fun i => (x i).val
private def lastV (x : W N m) := x (Fin.last _)
private def prevV (x : W N m) := x ⟨m-1,by omega⟩
private def legal (x : W N m) := newInOrder x ∧ noAllDiff x
private def put (x : W N m) (w : Fin N) : W N (m+1) := Fin.snoc x w

private lemma bound (x : W N m) (j) : (x j).val ≤ hi x :=
  le_sup (f:=fun i => (x i).val) (mem_univ j)
private lemma peak (x : W N m) : ∃ i,hi x=(x i).val := by
  obtain ⟨i,_,h⟩ := exists_mem_eq_sup univ univ_nonempty (fun i => (x i).val)
  exact ⟨i,h⟩

private lemma found (x : W N m) (h : newInOrder x) (b : ℕ) :
    (∃ i,(x i).val=b) ↔ b ≤ hi x := by
  constructor
  · rintro ⟨i,rfl⟩
    exact bound x i
  intro e
  obtain ⟨j,f⟩ := peak x
  let s : Finset (Fin (m+1)) := {i | b ≤ (x i).val}
  have u : s.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
  have v := (mem_filter.mp (min'_mem s u)).2
  refine ⟨s.min' u,?_⟩
  rcases h (s.min' u) with y|⟨i,a,z⟩
  · omega
  have : ¬ b ≤ (x i).val := fun w => a.not_ge (min'_le s i (mem_filter.mpr ⟨mem_univ _,w⟩))
  omega

private lemma hPut (x : W N m) (w : Fin N) : hi (put x w)=max (hi x) w.val := by
  have h (k : ℕ) : hi (put x w) ≤ k ↔ max (hi x) w.val ≤ k := by
    simp only [hi,put,Finset.sup_le_iff,mem_univ,forall_const,max_le_iff,
      Fin.forall_fin_succ' (n:=m+1),Fin.snoc_castSucc,Fin.snoc_last]
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

private lemma orderPut (x : W N m) (w : Fin N) :
    newInOrder (put x w) ↔ newInOrder x ∧ w.val ≤ hi x+1 := by
  have z (i : Fin (m+1)) : ¬ Fin.last (m+1) < i.castSucc := (Fin.castSucc_lt_last i).not_gt
  simp only [newInOrder,put,Fin.forall_fin_succ' (n:=m+1),Fin.exists_fin_succ' (n:=m+1),
    Fin.snoc_castSucc,Fin.snoc_last,Fin.castSucc_lt_last,Fin.castSucc_lt_castSucc_iff,
    z,lt_self_iff_false,false_and,or_false,true_and]
  refine and_congr_right fun _ => ?_
  obtain ⟨i,h⟩ := peak x
  constructor
  · rintro (a|⟨j,b⟩)
    · omega
    have := bound x j
    omega
  exact fun a => .inr ⟨i,by omega⟩

private lemma diffIff {k : ℕ} (x : Fin k → Fin N) : noAllDiff x ↔
    ∀ i j l, i.val+1=j.val → j.val+1=l.val → x i=x j ∨ x j=x l ∨ x i=x l := by
  constructor
  · intro h i j l a b
    have y := h i (by omega)
    rw [show (⟨i.val+1,by omega⟩ : Fin k)=j from Fin.ext a,
      show (⟨i.val+2,by omega⟩ : Fin k)=l from Fin.ext (show i.val+2=l.val by omega)] at y
    tauto
  intro h i a
  have y := h i ⟨i.val+1,by omega⟩ ⟨i.val+2,a⟩ rfl rfl
  tauto

private lemma diffPut (x : W N m) (w : Fin N) :
    noAllDiff (put x w) ↔ noAllDiff x ∧
      (prevV x=lastV x ∨ w=lastV x ∨ w=prevV x) := by
  simp only [diffIff,put,Fin.forall_fin_succ' (n:=m+1),Fin.snoc_castSucc,
    Fin.snoc_last,Fin.val_castSucc,Fin.val_last]
  unfold prevV lastV
  grind

private def term (b : ℕ) (x : W N m) : ℕ := if legal x ∧ hi x=b then 1 else 0
private def T (N m b : ℕ) := ∑ x : W N m, term b x
private def same (N m b : ℕ) := ∑ x : W N m, if prevV x=lastV x then term b x else 0

private lemma snocSum (f : W N (m+1) → ℕ) :
    ∑ x, f x = ∑ x, ∑ w, f (put x w) := by
  rw [← (Fin.snocEquiv (fun _ => Fin N)).sum_comp,Fintype.sum_prod_type,sum_comm]
  rfl

private lemma putIff (x : W N m) (w : Fin N) (b : ℕ) :
    legal (put x w) ∧ hi (put x w)=b ↔ legal x ∧ w.val ≤ hi x+1 ∧
    (prevV x=lastV x ∨ w=lastV x ∨ w=prevV x) ∧ max (hi x) w.val=b := by
  rw [legal,orderPut,diffPut,hPut,legal]
  tauto

private lemma stay (N m b : ℕ) : same N (m+1) b=T N m b := by
  rw [same,snocSum,T]
  refine sum_congr rfl fun x _ => ?_
  have p (w : Fin N) : prevV (put x w)=lastV x :=
    Fin.snoc_castSucc (α:=fun _ => Fin N) (p:=x) (x:=w) (i:=Fin.last m)
  have l (w : Fin N) : lastV (put x w)=w := Fin.snoc_last (α:=fun _ => Fin N) (p:=x) (x:=w)
  simp only [p,l,sum_ite_eq,mem_univ,if_true]
  have h : (lastV x).val ≤ hi x := bound x _
  simp [term,putIff,max_eq_left h,show (lastV x).val ≤ hi x+1 by omega]

private lemma extensions (x : W N m) (b : ℕ) (h : b+1 < N) :
    ∑ w, term (b+1) (put x w) = 2*term (b+1) x +
      b*(if prevV x=lastV x then term (b+1) x else 0) +
      (if prevV x=lastV x then term b x else 0) := by
  have u : (lastV x).val ≤ hi x := bound x _
  have v : (prevV x).val ≤ hi x := bound x _
  let q : Fin N := ⟨b+1,h⟩
  simp only [term,putIff,← card_filter]
  by_cases g : legal x
  · by_cases e : prevV x=lastV x
    · simp only [g,e,true_and,true_or,if_true]
      by_cases t : hi x=b+1
      · rw [if_pos t,if_neg (show hi x ≠ b by omega)]
        convert Fin.card_Iic q using 1
        · congr 1
          ext w
          simp only [mem_filter,mem_univ,true_and,mem_Iic,Fin.le_def,q]
          omega
        change _=b+1+1
        omega
      by_cases r : hi x=b
      · rw [if_neg t,if_pos r]
        convert card_singleton q using 1
        · congr 1
          ext w
          simp only [mem_filter,mem_univ,true_and,mem_singleton,Fin.ext_iff,q]
          omega
        simp
      simp [r,t,card_eq_zero,filter_eq_empty_iff]
      omega
    simp only [g,e,true_and,false_or,if_false,mul_zero,add_zero]
    by_cases t : hi x=b+1
    · rw [if_pos t]
      convert card_pair e using 1
      congr 1
      ext w
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      rcases eq_or_ne w (lastV x) with rfl|p
      · simp [t];omega
      rcases eq_or_ne w (prevV x) with rfl|r
      · simp [t];omega
      simp [p,r]
    simp only [if_neg t,mul_zero,card_eq_zero,filter_eq_empty_iff]
    rintro w _ ⟨_,rfl|rfl,y⟩ <;> omega
  simp [g]

private lemma stepT (N m b : ℕ) (h : b+1 < N) :
    T N (m+1) (b+1)=2*T N m (b+1)+b*same N m (b+1)+same N m b := by
  unfold T same
  rw [snocSum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun x _ => extensions x b h

private lemma twoSteps (N m b : ℕ) (h : b+1 < N) :
    T N (m+2) (b+1)=2*T N (m+1) (b+1)+b*T N m (b+1)+T N m b := by
  rw [stepT _ _ b h,stay,stay]

private lemma tZero (N m : ℕ) (h : 0 < N) : T N m 0=1 := by
  unfold T term
  rw [← card_filter,card_eq_one]
  refine ⟨fun _ => ⟨0,h⟩,?_⟩
  ext x
  simp only [mem_filter,mem_univ,true_and,mem_singleton]
  constructor
  · intro t
    funext i
    have := bound x i
    exact Fin.ext (show (x i).val=0 by omega)
  rintro rfl
  simp [legal,newInOrder,noAllDiff,hi]

private lemma tBase (N b : ℕ) (h : b+1 < N) :
    T N 0 (b+1)=0 ∧ T N 1 (b+1)=(if b=0 then 1 else 0) := by
  have z (k : ℕ) : T N 0 (k+1)=0 := by
    unfold T term
    apply sum_eq_zero
    intro x _
    split
    · rename_i t
      obtain ⟨i,e⟩ := peak x
      rcases t.1.1 i with a|⟨j,v,_⟩ <;> omega
    rfl
  have eq (k) : same N 0 k=T N 0 k := by simp [same,T,prevV,lastV]
  rw [stepT _ _ _ h,eq,eq,z]
  cases b
  · rw [tZero _ _ (by omega)]
    simp
  rw [z];simp

-- Introducing a new value forces the next value to repeat one of the last two.
private lemma tall {N m b : ℕ} (h : b < N) (t : m+1 < 2*b) : T N m b=0 := by
  induction m using Nat.strong_induction_on generalizing b with
  | h m ih =>
    obtain ⟨b,rfl⟩ : ∃ c,b=c+1 := ⟨b-1,by omega⟩
    match m with
    | 0 => exact (tBase N b h).1
    | 1 => rw [(tBase N b h).2,if_neg (by omega)]
    | k+2 =>
      rw [twoSteps _ _ _ h,ih (k+1) (by omega) h (by omega),
        ih k (by omega) h (by omega),ih k (by omega) (b:=b) (by omega) (by omega)]
      simp

private lemma sumT (n : ℕ) :
    a n = T (2*n+6) (2*n+5) (n+1)+T (2*n+6) (2*n+5) (n+2)+T (2*n+6) (2*n+5) (n+3) := by
  let N := 2*n+6
  let m := 2*n+5
  let s : Finset (W N m) := univ.filter good
  have e (x : W N m) : x ∈ s ↔ legal x ∧ n+1 ≤ hi x := by
    simp only [s,mem_filter,mem_univ,true_and,good,legal]
    rw [and_assoc]
    exact and_congr_right fun h => and_congr_right fun _ => found x h _
  have q (x : W N m) (u : x ∈ s) : hi x ≤ n+3 := by
    by_contra! bad
    obtain ⟨i,v⟩ := peak x
    have b : hi x < N := by rw [v];exact (x i).isLt
    have f := tall (m:=m) b (by unfold m;omega)
    unfold T term at f
    rw [← card_filter,card_eq_zero,filter_eq_empty_iff] at f
    exact f (mem_univ x) ⟨((e x).mp u).1,rfl⟩
  have fibre (k : ℕ) (h : n+1 ≤ k) : #{x ∈ s | hi x=k}=T N m k := by
    unfold T term
    rw [← card_filter]
    congr 1
    ext x
    simp only [mem_filter,e,mem_univ,true_and]
    grind
  change s.card=T N m _+T N m _+T N m _
  rw [card_eq_sum_card_fiberwise (f:=hi) (t:={n+1,n+2,n+3})]
  · rw [sum_insert (by simp),sum_insert (by simp),sum_singleton,
      fibre _ le_rfl,fibre _ (by omega),fibre _ (by omega),add_assoc]
  intro x h
  have a := q x h
  have b := ((e x).mp h).2
  simp only [mem_coe,mem_insert,mem_singleton]
  omega

-- Along the five diagonals next to the support boundary, the counts are polynomials.
private def lineT (N b i : ℕ) : ℚ := 24 * T N (2*b+1+i) (b+1)
private def P1 (b : ℚ) := 48*b+72
private def P2 (b : ℚ) := 60*b^2+204*b+168
private def P3 (b : ℚ) := 56*b^3+324*b^2+604*b+360
private def P4 (b : ℚ) := 43*b^4+370*b^3+1157*b^2+1550*b+744

private lemma lineStep (N b i : ℕ) (h : b+2 < N) :
    lineT N (b+1) (i+2)=2*lineT N (b+1) (i+1)+
      (b+1:ℚ)*lineT N (b+1) i+lineT N b (i+2) := by
  have w := twoSteps N (2*(b+1)+1+i) (b+1) h
  unfold lineT
  rw [show 2*b+1+(i+2)=2*(b+1)+1+i by omega,← Nat.add_assoc _ i 2,← Nat.add_assoc _ i 1,w]
  push_cast
  ring

set_option maxHeartbeats 1500000 in
private lemma polys (N b : ℕ) (h : b+1 < N) : lineT N b 0=24 ∧
    lineT N b 1=P1 b ∧ lineT N b 2=P2 b ∧ lineT N b 3=P3 b ∧ lineT N b 4=P4 b := by
  induction b with
  | zero =>
    have t := tBase N 0 h
    have e (k) := twoSteps N k 0 h
    have z (k) := tZero N k (by omega)
    norm_num [lineT,P1,P2,P3,P4,t,e 0,e 1,e 2,e 3,z]
  | succ b ih =>
    obtain ⟨q,o,t,u,v⟩ := ih (by omega)
    have a : lineT N (b+1) 0=24 := by
      unfold lineT at q ⊢
      rw [show 2*(b+1)+1+0=2*b+1+2 by omega,twoSteps _ _ _ h,tall h (by omega),tall h (by omega)]
      simpa using q
    have r : lineT N (b+1) 1=P1 (b+1:ℕ) := by
      unfold lineT at o a ⊢
      rw [show 2*(b+1)+1+1=2*b+1+1+2 by omega,twoSteps _ _ _ h,
        tall (m:=2*b+1+1) h (by omega),show 2*b+1+1+1=2*(b+1)+1+0 by omega]
      push_cast
      unfold P1 at o ⊢
      linear_combination 2*a + o
    refine ⟨a,r,?_⟩
    rw [lineStep N b 2 h,lineStep N b 1 h,lineStep N b 0 h,a,r,t,u,v]
    simp only [P1,P2,P3,P4,Nat.cast_add,Nat.cast_one]
    constructor <;> [ring;constructor <;> ring]

private lemma poly (n : ℕ) : (a n:ℚ)=
    (43*(n:ℚ)^4+370*n^3+1217*n^2+1874*n+1200)/24 := by
  let N := 2*n+6
  have t : lineT N n 4=P4 n := (polys N n (by unfold N;omega)).2.2.2.2
  have u : lineT N (n+1) 2=P2 (n+1:ℕ) := (polys N (n+1) (by unfold N;omega)).2.2.1
  have v : lineT N (n+2) 0=24 := (polys N (n+2) (by unfold N;omega)).1
  unfold lineT N at t u v
  rw [show 2*(n+1)+1+2=2*n+5 by omega] at u
  rw [show 2*(n+2)+1+0=2*n+5 by omega] at v
  rw [sumT]
  unfold P2 at u
  unfold P4 at t
  push_cast at u ⊢
  linear_combination (t+u+v)/24

set_option maxHeartbeats 1800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a211851.main := by
  constructor
  · ring_nf
    ext n
    by_cases sm : n ≤ 5
    · interval_cases n <;> simp [poly,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow'] <;> norm_num
    obtain ⟨k,rfl⟩ : ∃ k,n=k+6 := ⟨n-6,by omega⟩
    simp (disch := omega) [← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_sub_assoc,poly]
    ring
  intro n h
  obtain ⟨k,rfl⟩ : ∃ k,n=k+6 := ⟨n-6,by omega⟩
  apply (Int.cast_injective (α:=ℚ))
  push_cast
  simp [poly]
  ring
end
