import OMAReductions.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R2

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A363381
-- The signed axis projection determinant was suggested in the
-- desk notes of @mariebks and @brennanmceachran. For a long side
-- the determinant already vanishes by degree over the rationals.
namespace OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R2_H2_R1
open OMA.S_oeis_a363381 OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R2 Finset Polynomial

lemma countCopies {M : Type} [AddCommMonoid M]
    (p : ℕ) (P : Finset Cell) (m : Fin p → Motion) (v : Fin p → Cell)
    (sub : ∀ i, copy P (m i) (v i) ⊆ board p)
    (sep : ∀ i j, i≠j → copy P (m i) (v i) ∩ copy P (m j) (v j) = ∅)
    (covers : ∀ x ∈ board p, ∃ i, x ∈ copy P (m i) (v i)) (f : Cell → M) :
    (∑ i, ∑ z ∈ P, f ((m i).move z + v i)) = ∑ z ∈ board p, f z := by
  have mem (i : Fin p) (z : Cell) (h : z ∈ P) :
      (m i).move z + v i ∈ copy P (m i) (v i) := mem_image.mpr ⟨z,h,rfl⟩
  rw [← sum_product' (f:=fun i z => f ((m i).move z + v i))]
  apply sum_bij (fun iz _ => (m iz.1).move iz.2+v iz.1)
  · intro ⟨i,z⟩ h
    exact sub i (mem i z (mem_product.mp h).2)
  · intro ⟨i,z⟩ h ⟨j,w⟩ k e
    change (m i).move z + v i = (m j).move w + v j at e
    have eq : i=j := by
      by_contra ne
      have h' := mem i z (mem_product.mp h).2
      rw [e] at h'
      have bad := mem_inter.mpr ⟨h',mem j w (mem_product.mp k).2⟩
      rw [sep _ _ ne] at bad
      exact notMem_empty _ bad
    subst j
    have he := add_right_cancel e
    have inj (g : Motion) : Function.Injective g.move := by
      intro x y
      obtain ⟨a,b,c⟩ := g
      cases a <;> cases b <;> cases c <;> simp [Motion.move,Prod.ext_iff] <;> tauto
    exact Prod.ext rfl (inj _ he)
  · intro b hb
    obtain ⟨i,hi⟩ := covers b hb
    obtain ⟨z,hz,e⟩ := mem_image.mp hi
    exact ⟨(i,z),mem_product.mpr ⟨mem_univ _,hz⟩,e⟩
  · intro _ _;rfl

lemma scanBoard {M : Type} [AddCommMonoid M] (p : ℕ) (f : Cell → ℤ)
    (ax : f=Prod.fst ∨ f=Prod.snd) (g : ℤ → M) :
    (∑ z ∈ board p, g (f z)) = p • ∑ x ∈ range p, g x := by
  unfold board
  rw [sum_image (by
    intro x _ y _ h
    simp [Prod.ext_iff] at h
    exact Prod.ext h.1 h.2)]
  erw [Finset.sum_product]
  rcases ax with rfl | rfl
  · simp [← smul_sum]
  · simp

lemma boardPoly (p : ℕ) (hp : p.Prime) (f : Cell → ℤ) (ax : f=Prod.fst ∨ f=Prod.snd) :
    (∑ z ∈ board p, (X:ℚ[X])^(f z).toNat) = (p:ℚ[X])*cyclotomic p ℚ ∧
    (∑ z ∈ board p, (X:ℚ[X])^((p:ℤ)-1-f z).toNat) = (p:ℚ[X])*cyclotomic p ℚ := by
  let : Fact p.Prime := ⟨hp⟩
  rw [scanBoard p f ax (fun n => (X:ℚ[X])^n.toNat),
    scanBoard p f ax (fun n => (X:ℚ[X])^((p:ℤ)-1-n).toNat),cyclotomic_prime]
  simp only [Int.toNat_natCast,nsmul_eq_mul,true_and]
  congr 1
  apply sum_bij' (fun x _ => p-1-x) (fun x _ => p-1-x)
  · intro x hx;rw [mem_range] at hx ⊢;omega
  · intro x hx;rw [mem_range] at hx ⊢;omega
  · intro x hx;rw [mem_range] at hx;omega
  · intro x hx;rw [mem_range] at hx;omega
  · intro x hx;congr 1;omega

lemma longDet (p h : ℕ) (hp : p.Prime) (op : Odd p) (n : 2*h < p-1)
    (C D : ℚ[X]) (c : C ≠ 0) (sc : C.natDegree < p-1)
    (eps : Fin p → Bool) (s t : Fin p → ℕ)
    (hs : ∀ i, s i ≤ h) (ht : ∀ i, t i ≤ h)
    (one : (∑ i, X^(s i)*(if eps i then D else C))=(p:ℚ[X])*cyclotomic p ℚ)
    (two : (∑ i, X^(t i)*(if eps i then C else D))=(p:ℚ[X])*cyclotomic p ℚ) : False := by
  let A := fun (v : Fin p → ℕ) (b : Bool) =>
    ∑ i : Fin p, if eps i = b then (X:ℚ[X])^(v i) else 0
  have deg (v : Fin p → ℕ) (hv : ∀ i, v i ≤ h) (b : Bool) : (A v b).natDegree ≤ h := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    split
    · simpa using hv i
    · simp
  have eq (v : Fin p → ℕ) (P Q : ℚ[X]) :
      A v false*P + A v true*Q = ∑ i, X^(v i)*(if eps i then Q else P) := by
    unfold A
    rw [Finset.sum_mul,Finset.sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases eps i <;> simp
  rw [← eq] at one two
  let T := A s false*A t false - A s true*A t true
  have dv : cyclotomic p ℚ ∣ T*C := by
    refine ⟨(p:ℚ[X])*(A t false-A s true),?_⟩
    unfold T
    linear_combination A t false*one - A s true*two
  have key := (cyclotomic.irreducible_rat hp.pos).prime.dvd_or_dvd dv
  have phi : (cyclotomic p ℚ).natDegree=p-1 := by rw [natDegree_cyclotomic,Nat.totient_prime hp]
  have sd : T.natDegree < p-1 := by
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt natDegree_mul_le (by have := deg s hs false;have := deg t ht false;omega)
    · exact lt_of_le_of_lt natDegree_mul_le (by have := deg s hs true;have := deg t ht true;omega)
  have zero : T=0 := by
    by_contra hn
    exact key.elim (fun h => sd.not_ge (phi ▸ natDegree_le_of_dvd h hn))
      (fun h => sc.not_ge (phi ▸ natDegree_le_of_dvd h c))
  let N := fun b => (univ.filter (fun i => eps i = b)).card
  have ev (v : Fin p → ℕ) (b : Bool) : eval 1 (A v b) = (N b:ℚ) := by
    simp [A,N,eval_finsetSum,apply_ite (eval (1:ℚ)),sum_boole]
  have pd : N false+N true=p := by
    have e := card_filter_add_card_filter_not (s:=univ) (p:=fun i => eps i = false)
    simpa [N] using e
  have res := congrArg (eval 1) zero
  unfold T at res
  rw [eval_sub,eval_mul,eval_mul,ev,ev,ev,ev,eval_zero] at res
  have sq : N false*N false=N true*N true := by exact_mod_cast (sub_eq_zero.mp res)
  have same : N false=N true := by nlinarith
  obtain ⟨k,hk⟩ := op
  omega

set_option maxHeartbeats 1000000 in
lemma noLong (p : ℕ) (hp : p.Prime) (op : Odd p) (P : Finset Cell) (card : P.card=p)
    (m : Fin p → Motion) (v : Fin p → Cell)
    (sub : ∀ i, copy P (m i) (v i) ⊆ board p)
    (sep : ∀ i j, i≠j → copy P (m i) (v i) ∩ copy P (m j) (v j) = ∅)
    (covers : ∀ x ∈ board p, ∃ i, x ∈ copy P (m i) (v i))
    (f g : Cell → ℤ) (ax : f=Prod.fst ∨ f=Prod.snd) (a b : ℤ)
    (ab : b-a<(p:ℤ)-1) (lg : (p:ℤ)-1<2*(b-a))
    (gb : ∀ z ∈ P, a ≤ g z ∧ g z ≤ b)
    (l : ∃ z ∈ P, g z=a) (r : ∃ z ∈ P, g z=b)
    (eps : Fin p → Bool)
    (sh : ∀ i z, f ((m i).move z + v i) = (if eps i then -g z else g z) + f (v i)) :
    False := by
  let C := ∑ z ∈ P, (X:ℚ[X])^(g z-a).toNat
  let D := ∑ z ∈ P, (X:ℚ[X])^(b-g z).toNat
  let h := ((p:ℤ)-1-(b-a)).toNat
  let start := fun i => (if eps i then -b else a)+f (v i)
  let s := fun i => (start i).toNat
  let t := fun i => h-s i
  have L (i : Fin p) : 0 ≤ start i ∧ start i+(b-a) ≤ (p:ℤ)-1 := by
    have cond (z : Cell) (hz : z ∈ P) :
        0 ≤ (if eps i then -g z else g z) + f (v i) ∧
        (if eps i then -g z else g z) + f (v i) ≤ (p:ℤ)-1 := by
      rw [← sh]
      have bounds := limits (sub i (show (m i).move z+v i ∈ copy P (m i) (v i)
        from mem_image.mpr ⟨z,hz,rfl⟩))
      rcases ax with rfl|rfl
      · exact ⟨bounds.1,bounds.2.1⟩
      · exact bounds.2.2
    obtain ⟨x,hx,ex⟩ := l
    obtain ⟨y,hy,ey⟩ := r
    have A := cond x hx
    have B := cond y hy
    rw [ex] at A
    rw [ey] at B
    unfold start
    cases hh : eps i <;> simp [hh] at A B ⊢ <;> omega
  have sc : C.natDegree < p-1 := by
    refine lt_of_le_of_lt (b:=(b-a).toNat) ?_ (by omega)
    apply natDegree_sum_le_of_forall_le
    intro z hz
    have := gb z hz
    rw [natDegree_X_pow]
    omega
  have cn : C ≠ 0 := by
    intro z
    have e := congrArg (eval 1) z
    have pn : p ≠ 0 := hp.ne_zero
    simp [C,eval_finsetSum,card,pn] at e
  refine longDet p h hp op (by unfold h;omega) C D cn sc eps s t
    (by intro i;have := L i;unfold s h;omega)
    (by intro i;exact Nat.sub_le _ _) ?_ ?_
  · rw [← (boardPoly p hp f ax).1,← countCopies p P m v sub sep covers]
    apply sum_congr rfl
    intro i _
    have li := L i
    unfold s C D
    unfold start at *
    cases hi : eps i <;> simp only [Bool.false_eq_true,if_true,if_false,Finset.mul_sum] <;>
      apply sum_congr rfl <;> intro z hz <;> rw [← pow_add,sh,hi] <;>
      rw [hi] at li <;> simp only [Bool.false_eq_true,if_true,if_false] at * <;>
      have := gb z hz <;> congr 1 <;> omega
  · rw [← (boardPoly p hp f ax).2,← countCopies p P m v sub sep covers]
    apply sum_congr rfl
    intro i _
    have li := L i
    unfold t s h C D
    unfold start at *
    cases hi : eps i <;> simp only [Bool.false_eq_true,if_true,if_false,Finset.mul_sum] <;>
      apply sum_congr rfl <;> intro z hz <;> rw [← pow_add,sh,hi] <;>
      rw [hi] at li <;> simp only [Bool.false_eq_true,if_true,if_false] at * <;>
      have := gb z hz <;> congr 1 <;> omega

lemma mixed (p : ℕ) (hp : p.Prime) (op : Odd p) (P : Finset Cell) (card : P.card=p)
    (a b c d : ℤ) (ab : a<b) (cd : c<d)
    (len : b-a+(d-c)=(p:ℤ)-1) (asym : b-a ≠ d-c)
    (bounds : ∀ z ∈ P, a ≤ z.1 ∧ z.1 ≤ b ∧ c ≤ z.2 ∧ z.2 ≤ d)
    (ac : (a,c)∈P) (ad : (a,d)∈P) (bc : (b,c)∈P)
    (m : Fin p → Motion) (v : Fin p → Cell)
    (sub : ∀ i, copy P (m i) (v i) ⊆ board p)
    (sep : ∀ i j, i≠j → copy P (m i) (v i) ∩ copy P (m j) (v j) = ∅)
    (covers : ∀ x ∈ board p, ∃ i, x ∈ copy P (m i) (v i)) :
    (∃ i, (m i).swap = false) ∧ (∃ j, (m j).swap = true) := by
  have xx (sw : Bool) (h : ∀ i, (m i).swap=sw) : False := by
    have Xb : ∀ z ∈ P, a ≤ z.1 ∧ z.1 ≤ b := fun z hz => ⟨(bounds z hz).1,(bounds z hz).2.1⟩
    have Yb : ∀ z ∈ P, c ≤ z.2 ∧ z.2 ≤ d := fun z hz => (bounds z hz).2.2
    cases sw
    · by_cases big : d-c<b-a
      · exact noLong p hp op P card m v sub sep covers Prod.fst Prod.fst (Or.inl rfl)
          a b (by omega) (by omega) Xb ⟨_,ac,rfl⟩ ⟨_,bc,rfl⟩ (fun i => (m i).negx)
          (by intro i z;simp [Motion.move,h])
      · exact noLong p hp op P card m v sub sep covers Prod.snd Prod.snd (Or.inr rfl)
          c d (by omega) (by omega) Yb ⟨_,ac,rfl⟩ ⟨_,ad,rfl⟩ (fun i => (m i).negy)
          (by intro i z;simp [Motion.move,h])
    · by_cases big : d-c<b-a
      · exact noLong p hp op P card m v sub sep covers Prod.snd Prod.fst (Or.inr rfl)
          a b (by omega) (by omega) Xb ⟨_,ac,rfl⟩ ⟨_,bc,rfl⟩ (fun i => (m i).negy)
          (by intro i z;simp [Motion.move,h])
      · exact noLong p hp op P card m v sub sep covers Prod.fst Prod.snd (Or.inl rfl)
          c d (by omega) (by omega) Yb ⟨_,ac,rfl⟩ ⟨_,ad,rfl⟩ (fun i => (m i).negx)
          (by intro i z;simp [Motion.move,h])
  constructor
  · by_contra! h
    exact xx true (by intro i;have t := h i;cases e : (m i).swap <;> simp [e] at t ⊢)
  · by_contra! h
    exact xx false (by intro i;have t := h i;cases e : (m i).swap <;> simp [e] at t ⊢)

lemma primeCast (p : ℕ) (a : ℕ) (ha : 0 < a) (h : a < p) :
    (a:ZMod p) ≠ 0 := fun e => h.not_ge <| Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff a p).mp e)

lemma stripe (p : ℕ) [Fact p.Prime] (large : 6 < p)
    (P : Finset Cell) (card : P.card=p) (f : Cell → ℤ) (a b : ℤ)
    (len : b-a=(p:ℤ)-1) (eq : P.image f = Icc a b) :
    (∑ z ∈ P, (f z : ZMod p)^2)=0 := by
  have inj : Set.InjOn f (↑P : Set Cell) := by
    apply card_image_iff.mp
    rw [eq,Int.card_Icc,card];omega
  have base : (∑ z ∈ P, (f z : ZMod p)^2)=
      ∑ i ∈ range p, ((a:ZMod p)+i)^2 := by
    rw [← sum_image (f:=fun z : ℤ => (z:ZMod p)^2) inj,eq]
    symm
    apply sum_bij' (fun (i : ℕ) _ => a+i) (fun x _ => (x-a).toNat)
    · intro i hi;rw [mem_range] at hi;rw [mem_Icc];omega
    · intro x hx;rw [mem_Icc] at hx;rw [mem_range];omega
    · intro i _;omega
    · intro x hx;rw [mem_Icc] at hx;omega
    · intro i _;push_cast;rfl
  let F := fun i : ℕ =>
    let x := (a:ZMod p)+i
    x*(x-1)*(2*x-1)
  have h6 : (6:ZMod p) ≠ 0 := by simpa using primeCast p 6 (by decide) large
  rw [base]
  apply (mul_eq_zero.mp (show (6:ZMod p)*(∑ i ∈ range p, ((a:ZMod p)+i)^2)=0 from ?_)).resolve_left h6
  rw [Finset.mul_sum]
  calc
    _ = ∑ i ∈ range p, (F (i+1)-F i) := by
      apply sum_congr rfl
      intro i _
      unfold F
      push_cast
      ring
    _ = 0 := by rw [sum_range_sub];simp [F]

lemma translate (p : ℕ) (P : Finset Cell) (card : P.card=p)
    (f : Cell → ZMod p) (cent : (∑ z ∈ P, f z)=0) (e : Bool) (u : ZMod p) :
    (∑ z ∈ P, ((if e then -f z else f z)+u)^2) = ∑ z ∈ P, (f z)^2 := by
  cases e <;> simp only [Bool.false_eq_true,if_true,if_false,add_sq,neg_sq,
    sum_add_distrib,sum_const,card,nsmul_eq_mul,ZMod.natCast_self,zero_mul,
    ← Finset.sum_mul,← Finset.mul_sum,sum_neg_distrib,cent] <;> ring

set_option maxHeartbeats 1000000 in
lemma moments (p : ℕ) [Fact p.Prime] (large : 6 < p)
    (P : Finset Cell) (card : P.card=p) (a b c d : ℤ)
    (len : b-a+(d-c)=(p:ℤ)-1)
    (cx : 2*(∑ z ∈ P, z.1) = p*(a+b))
    (cy : 2*(∑ z ∈ P, z.2) = p*(c+d))
    (plus : P.image (fun z => z.1+z.2) = Icc (a+c) (b+d))
    (minus : P.image (fun z => z.1-z.2) = Icc (a-d) (b-c))
    (m : Fin p → Motion) (v : Fin p → Cell)
    (sub : ∀ i, copy P (m i) (v i) ⊆ board p)
    (sep : ∀ i j, i≠j → copy P (m i) (v i) ∩ copy P (m j) (v j) = ∅)
    (covers : ∀ x ∈ board p, ∃ i, x ∈ copy P (m i) (v i))
    (both : (∃ i, (m i).swap = false) ∧ (∃ j, (m j).swap = true)) :
    (∀ u : ℤ, (p:ℤ) ∣ ∑ z ∈ P, (z.1-u)^2) ∧
    (∀ u : ℤ, (p:ℤ) ∣ ∑ z ∈ P, (z.2-u)^2) := by
  have h2 : (2:ZMod p) ≠ 0 := by simpa using primeCast p 2 (by decide) (by omega)
  have x0 : (∑ z ∈ P, (z.1:ZMod p)) = 0 := by
    have h := congrArg (fun i : ℤ => (i:ZMod p)) cx
    simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_sum,Int.cast_natCast,ZMod.natCast_self,
      zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left h2
  have y0 : (∑ z ∈ P, (z.2:ZMod p)) = 0 := by
    have h := congrArg (fun i : ℤ => (i:ZMod p)) cy
    simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_sum,Int.cast_natCast,ZMod.natCast_self,
      zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left h2
  let U := ∑ z ∈ P, (z.1:ZMod p)^2
  let V := ∑ z ∈ P, (z.2:ZMod p)^2
  have diff : (∑ i, if (m i).swap then V else U) = 0 := by
    have key := countCopies p P m v sub sep covers (fun z => (z.1:ZMod p)^2)
    rw [scanBoard p Prod.fst (Or.inl rfl) (fun z => (z:ZMod p)^2),
      nsmul_eq_mul,ZMod.natCast_self,zero_mul] at key
    rw [← key]
    apply sum_congr rfl
    intro i _
    cases eq : (m i).swap
    · simpa [Motion.move,eq,U,apply_ite (Int.cast (R:=ZMod p))] using
        (translate p P card (fun z => (z.1:ZMod p)) x0 (m i).negx (v i).1).symm
    · simpa [Motion.move,eq,V,apply_ite (Int.cast (R:=ZMod p))] using
        (translate p P card (fun z => (z.2:ZMod p)) y0 (m i).negx (v i).1).symm
  let T := univ.filter (fun i => (m i).swap=true)
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := both
  have nt : 0 < T.card := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have st : T.card < p := by
    have lt : T ⊂ univ := ⟨subset_univ _,fun h => by
      have := (mem_filter.mp (h (mem_univ i))).2
      simp [hi] at this⟩
    simpa using card_lt_card lt
  have eq : V = U := by
    have z : (T.card:ZMod p)*(V-U)=0 := by
      rw [← nsmul_eq_mul,← sum_const]
      unfold T
      rw [sum_filter]
      calc
        _ = ∑ i, ((if (m i).swap then V else U)-U) := by
          apply sum_congr rfl;intro k _;cases (m k).swap <;> simp
        _ = 0 := by rw [sum_sub_distrib,diff];simp [nsmul_eq_mul]
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (primeCast p _ nt st))
  have z : 2*(U+V)=0 := by
    have a1 := stripe p large P card _ _ _ (by omega) plus
    have a2 := stripe p large P card _ _ _ (by omega) minus
    have q := congrArg₂ (·+·) a1 a2
    rw [add_zero] at q
    rw [← q]
    unfold U V
    rw [← sum_add_distrib, Finset.mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    push_cast
    ring
  have hU : U=0 := by
    rw [eq,← two_mul] at z
    exact (mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_left h2)).resolve_left h2
  constructor
  · intro w
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [sub_eq_add_neg] using
      (translate p P card (fun z => (z.1:ZMod p)) x0 false (-(w:ZMod p))).trans hU
  · intro w
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [sub_eq_add_neg] using
      (translate p P card (fun z => (z.2:ZMod p)) y0 false (-(w:ZMod p))).trans (eq.trans hU)

-- Every centered square sum is an even multiple of p. The two
-- outermost lines are populated, hence the multiple is positive.
lemma inertia (p : ℕ) (op : Odd p) (hp : 0 < p)
    (P : Finset Cell) (card : P.card=p) (f : Cell → ℤ)
    (a b : ℤ) (ab : a < b) (e : Even (b-a))
    (bounds : ∀ z ∈ P, a ≤ f z ∧ f z ≤ b)
    (low : ∃ z ∈ P, f z=a)
    (cen : 2*(∑ z ∈ P, f z) = p*(a+b))
    (dv : ∀ u : ℤ, (p:ℤ) ∣ ∑ z ∈ P, (f z-u)^2) :
    4 ≤ b-a ∧ ∃ k : ℤ, 1 ≤ k ∧
      (∑ z ∈ P, (f z-(a+b)/2)^2)=2*p*k ∧ 8*k ≤ (b-a)^2 := by
  let t := (a+b)/2
  obtain ⟨r,hr⟩ := e
  have pos : 0 < (p:ℤ) := by omega
  have h : 2*t=a+b := by unfold t;omega
  have zero : (∑ z ∈ P, (f z-t))=0 := by
    rw [sum_sub_distrib,sum_const,card,nsmul_eq_mul]
    nlinarith only [cen,congrArg (fun x : ℤ => (p:ℤ)*x) h]
  have even : Even (∑ z ∈ P, (f z-t)^2) := by
    have x : ∀ v : ℤ, Even (v^2-v) := by
      intro v
      rcases Int.even_or_odd v with ⟨u,rfl⟩|⟨u,rfl⟩
      · exact ⟨2*u^2-u,by ring⟩
      · exact ⟨2*u^2+u,by ring⟩
    have t1 : Even (∑ z ∈ P, ((f z-t)^2-(f z-t))) := by
      clear card bounds low cen dv zero
      induction P using Finset.induction_on with
      | empty => simp
      | @insert y s hy ih =>
        rw [sum_insert hy]
        exact (x _).add ih
    rwa [sum_sub_distrib,zero,sub_zero] at t1
  obtain ⟨k,eq⟩ := dv t
  rw [eq] at even
  have ek : Even k := by
    have po : Odd (p:ℤ) := by exact_mod_cast op
    exact (Int.even_mul.mp even).resolve_left (by rintro ⟨k,h⟩; obtain ⟨l,hl⟩ := po;omega)
  obtain ⟨j,ej⟩ := ek
  have total : (∑ z ∈ P, (f z-t)^2)=2*p*j := by rw [eq,ej];ring
  have hj : 0 < j := by
    have tp : 0 < ∑ z ∈ P, (f z-t)^2 := by
      obtain ⟨z,hz,ez⟩ := low
      apply sum_pos' (fun _ _ => sq_nonneg _)
      exact ⟨z,hz,sq_pos_of_ne_zero (by omega)⟩
    rw [total] at tp
    exact pos_of_mul_pos_right tp (by positivity)
  have ub : 8*j ≤ (b-a)^2 := by
    apply le_of_mul_le_mul_left _ pos
    have key : (∑ z ∈ P, 4*(f z-t)^2) ≤ ∑ _z ∈ P, (b-a)^2 := by
      apply sum_le_sum
      intro z hz
      have bd := bounds z hz
      have ht := mul_nonneg (sub_nonneg.mpr bd.1) (sub_nonneg.mpr bd.2)
      rw [show b=2*t-a by omega] at ht ⊢
      nlinarith only [ht]
    rw [← Finset.mul_sum,total,sum_const,card,nsmul_eq_mul] at key
    linarith
  refine ⟨?_,j,hj,total,ub⟩
  by_contra! hs
  rw [show b-a=2 by omega] at ub
  omega

lemma traceSquare (p : ℕ) (P : Finset Cell) (card : P.card=p)
    (f : Cell → ℤ) (a b : ℤ) (len : b-a=(p:ℤ)-1)
    (eq : P.image f = Icc a b) :
    3*(∑ z ∈ P, (2*f z-a-b)^2)=p*((p:ℤ)^2-1) := by
  have inj : Set.InjOn f (↑P : Set Cell) := by
    apply card_image_iff.mp
    rw [eq,Int.card_Icc,card];omega
  let F := fun i : ℕ => (i:ℤ)*(4*(i:ℤ)^2-6*p*(i:ℤ)+3*(p:ℤ)^2-1)
  rw [← sum_image (f:=fun x : ℤ => (2*x-a-b)^2) inj,eq, Finset.mul_sum]
  calc
    _ = ∑ i ∈ range p, (F (i+1)-F i) := by
      symm
      apply sum_bij' (fun (i : ℕ) _ => a+i) (fun x _ => (x-a).toNat)
      · intro i hi;rw [mem_range] at hi;rw [mem_Icc];omega
      · intro x hx;rw [mem_Icc] at hx;rw [mem_range];omega
      · intro i _;omega
      · intro x hx;rw [mem_Icc] at hx;omega
      · intro i _
        rw [show b=a+(p:ℤ)-1 by omega]
        unfold F
        push_cast
        ring
    _ = _ := by rw [sum_range_sub];unfold F;push_cast;ring

lemma traceTotal (p : ℕ) (_hp : 0 < p) (P : Finset Cell) (card : P.card=p)
    (a b c d u v : ℤ) (ab : Even (b-a)) (cd : Even (d-c))
    (len : b-a+(d-c)=(p:ℤ)-1)
    (plus : P.image (fun z => z.1+z.2) = Icc (a+c) (b+d))
    (minus : P.image (fun z => z.1-z.2) = Icc (a-d) (b-c))
    (hx : (∑ z ∈ P, (z.1-(a+b)/2)^2)=2*p*u)
    (hy : (∑ z ∈ P, (z.2-(c+d)/2)^2)=2*p*v) :
    24*(u+v)=(p:ℤ)^2-1 := by
  obtain ⟨i,hi⟩ := ab
  obtain ⟨j,hj⟩ := cd
  have t1 := traceSquare p P card _ _ _ (by omega) plus
  have t2 := traceSquare p P card _ _ _ (by omega) minus
  have key : 8*((∑ z ∈ P, (z.1-(a+b)/2)^2)+(∑ z ∈ P, (z.2-(c+d)/2)^2)) =
      (∑ z ∈ P, (2*(z.1+z.2)-(a+c)-(b+d))^2) +
      (∑ z ∈ P, (2*(z.1-z.2)-(a-d)-(b-c))^2) := by
    rw [← sum_add_distrib,← sum_add_distrib, Finset.mul_sum]
    apply sum_congr rfl
    intro z _
    rw [show b=2*((a+b)/2)-a by omega,show d=2*((c+d)/2)-c by omega]
    simp only [show (a+(2*((a+b)/2)-a))/2=(a+b)/2 by omega,
      show (c+(2*((c+d)/2)-c))/2=(c+d)/2 by omega]
    ring
  rw [hx,hy] at key
  apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by omega)
  linarith

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → ∀ P : Finset Cell, P.card = p → P ⊆ board p →
    ∀ a b c d : ℤ, a < b → c < d → Even (b-a) → Even (d-c) →
    b-a+(d-c)=(p:ℤ)-1 → b-a ≠ d-c →
    (∀ z ∈ P, a ≤ z.1 ∧ z.1 ≤ b ∧ c ≤ z.2 ∧ z.2 ≤ d) →
    (a,c)∈P → (a,d)∈P → (b,c)∈P → (b,d)∈P →
    2*(∑ z ∈ P, z.1) = p*(a+b) → 2*(∑ z ∈ P, z.2) = p*(c+d) →
    P.image (fun z => z.1+z.2) = Icc (a+c) (b+d) →
    P.image (fun z => z.1-z.2) = Icc (a-d) (b-c) →
    4 ≤ b-a → 4 ≤ d-c →
    ∀ u w : ℤ, 1 ≤ u → 1 ≤ w → 8*u ≤ (b-a)^2 → 8*w ≤ (d-c)^2 →
    (∑ z ∈ P, (z.1-(a+b)/2)^2) = 2*p*u →
    (∑ z ∈ P, (z.2-(c+d)/2)^2) = 2*p*w →
    24*(u+w)=(p:ℤ)^2-1 →
    (u=1 ∨ w=1) →
    ∀ (m : Fin p → Motion) (v : Fin p → Cell),
      (∀ i, copy P (m i) (v i) ⊆ board p) →
      (∀ i j, i≠j → copy P (m i) (v i) ∩ copy P (m j) (v j) = ∅) →
      (∃ i j k l : Fin p,
        (0,0) ∈ copy P (m i) (v i) ∧ ((p:ℤ)-1,0) ∈ copy P (m j) (v j) ∧
        (0,(p:ℤ)-1) ∈ copy P (m k) (v k) ∧ ((p:ℤ)-1,(p:ℤ)-1) ∈ copy P (m l) (v l) ∧
        (m i).swap=(m j).swap ∧ (m i).swap=(m k).swap ∧ (m i).swap=(m l).swap) →
      (∃ i, (m i).swap=false) → (∃ i, (m i).swap=true) →
      ¬ (∀ x ∈ board p, ∃ i, x ∈ copy P (m i) (v i))


def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → ∀ P : Finset Cell, P.card = p → P ⊆ board p →
    ∀ a b c d : ℤ, a < b → c < d → Even (b-a) → Even (d-c) →
    b-a+(d-c)=(p:ℤ)-1 → b-a ≠ d-c →
    (∀ z ∈ P, a ≤ z.1 ∧ z.1 ≤ b ∧ c ≤ z.2 ∧ z.2 ≤ d) →
    (a,c)∈P → (a,d)∈P → (b,c)∈P → (b,d)∈P →
    2*(∑ z ∈ P, z.1) = p*(a+b) → 2*(∑ z ∈ P, z.2) = p*(c+d) →
    P.image (fun z => z.1+z.2) = Icc (a+c) (b+d) →
    P.image (fun z => z.1-z.2) = Icc (a-d) (b-c) →
    4 ≤ b-a → 4 ≤ d-c →
    ∀ u w : ℤ, 1 ≤ u → 1 ≤ w → 8*u ≤ (b-a)^2 → 8*w ≤ (d-c)^2 →
    (∑ z ∈ P, (z.1-(a+b)/2)^2) = 2*p*u →
    (∑ z ∈ P, (z.2-(c+d)/2)^2) = 2*p*w →
    24*(u+w)=(p:ℤ)^2-1 →
    2 ≤ u → 2 ≤ w →
    ∀ (m : Fin p → Motion) (v : Fin p → Cell),
      (∀ i, copy P (m i) (v i) ⊆ board p) →
      (∀ i j, i≠j → copy P (m i) (v i) ∩ copy P (m j) (v j) = ∅) →
      (∃ i j k l : Fin p,
        (0,0) ∈ copy P (m i) (v i) ∧ ((p:ℤ)-1,0) ∈ copy P (m j) (v j) ∧
        (0,(p:ℤ)-1) ∈ copy P (m k) (v k) ∧ ((p:ℤ)-1,(p:ℤ)-1) ∈ copy P (m l) (v l) ∧
        (m i).swap=(m j).swap ∧ (m i).swap=(m k).swap ∧ (m i).swap=(m l).swap) →
      (∃ i, (m i).swap=false) → (∃ i, (m i).swap=true) →
      ¬ (∀ x ∈ board p, ∃ i, x ∈ copy P (m i) (v i))


theorem main : H1 → H2 → OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R2.H2 := by
  intro h1 h2 p hp op P card subP a b c d ab cd e f len asym bounds ac ad bc bd
    cx cy plus minus m v sub sep corners covers
  let : Fact p.Prime := ⟨hp⟩
  have large : 6 < p := by
    obtain ⟨s,hs⟩ := e
    obtain ⟨t,ht⟩ := f
    omega
  have both := mixed p hp op P card a b c d ab cd len asym bounds ac ad bc m v sub sep covers
  have mm := moments p large P card a b c d len cx cy plus minus m v sub sep covers both
  obtain ⟨lx,u,hu,ex,ux⟩ := inertia p op hp.pos P card Prod.fst a b ab e
    (fun z h => ⟨(bounds z h).1,(bounds z h).2.1⟩) ⟨_,ac,rfl⟩ cx mm.1
  obtain ⟨ly,w,hw,ey,wy⟩ := inertia p op hp.pos P card Prod.snd c d cd f
    (fun z h => (bounds z h).2.2) ⟨_,ac,rfl⟩ cy mm.2
  have trace := traceTotal p hp.pos P card a b c d u w e f len plus minus ex ey
  by_cases low : u=1 ∨ w=1
  · exact h1 p hp op P card subP a b c d ab cd e f len asym bounds ac ad bc bd cx cy plus minus
      lx ly u w hu hw ux wy ex ey trace low m v sub sep corners both.1 both.2 covers
  exact h2 p hp op P card subP a b c d ab cd e f len asym bounds ac ad bc bd cx cy plus minus
    lx ly u w hu hw ux wy ex ey trace (by omega) (by omega) m v sub sep corners both.1 both.2 covers

end OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R2_H2_R1
