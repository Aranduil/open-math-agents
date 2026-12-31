import OMAStatements.S_oeis_a227792

/-!
Ralf Stephan's two strict-record comments, A227792 and Jens Voß's A087060.
Integer midpoint identities, the universal upper bound and the propagation
of strict records adapt the A041017 proof in project PR #49562.
-/

namespace OMA.S_oeis_a227792
def mid (n : ℤ) := 2*Int.sqrt (2*n^2)+1

lemma sqrt_bounds (n : ℤ) :
    0 ≤ Int.sqrt (2*n^2) ∧ Int.sqrt (2*n^2)^2 ≤ 2*n^2 ∧
    2*n^2 < (Int.sqrt (2*n^2)+1)^2 := by
  have h : 0 ≤ 2*n^2 := by positivity
  let a := (2*n^2).toNat
  have ha : (a:ℤ)=2*n^2 := Int.toNat_of_nonneg h
  rw [← ha,Int.sqrt_natCast]
  exact ⟨by positivity,by exact_mod_cast Nat.sqrt_le' a,by exact_mod_cast Nat.lt_succ_sqrt' a⟩

lemma mid_lower (n : ℤ) (_hn : 6≤n) : 5*n ≤ 2*mid n := by
  obtain ⟨hf,_,hu⟩ := sqrt_bounds n
  unfold mid
  by_contra! h
  have e : 4*(Int.sqrt (2*n^2)+1) ≤ 5*n+1 := by omega
  have sq := mul_self_le_mul_self (by omega : 0≤4*(Int.sqrt (2*n^2)+1)) e
  nlinarith only [hu,sq,sq_nonneg (n-2),_hn]

lemma identity (n : ℤ) : 4*gap n = 2*mid n - |(mid n)^2-8*n^2+1| := by
  unfold gap mid
  simp only [min_def]
  split_ifs <;> first | (rw [abs_of_nonneg (by nlinarith)]; ring) | (rw [abs_of_nonpos (by nlinarith)]; ring)

lemma candidate {p q : ℤ} (hq : 6≤q) (hp : 5*q≤2*p)
    (ho : p%2=1) (hn : p^2-8*q^2= -7 ∨ p^2-8*q^2=1) :
    mid q=p ∧ (4*gap q=2*p-|p^2-8*q^2+1|) := by
  obtain ⟨hf,hl,hu⟩ := sqrt_bounds q
  let f := Int.sqrt (2*q^2)
  have he : mid q=p := by
    unfold mid
    by_contra hc
    have hh : 2*(f+1) ≤ p-1 ∨ p+1 ≤ 2*f := by dsimp [f]; omega
    rcases hh with e|e
    · have := mul_self_le_mul_self (by dsimp [f]; omega : 0 ≤ 2*(f+1)) e
      dsimp [f] at *
      rcases hn with H|H <;> nlinarith
    · have := mul_self_le_mul_self (by omega : 0 ≤ p+1) e
      dsimp [f] at *
      rcases hn with H|H <;> nlinarith
  have idn := identity q
  rw [he] at idn
  exact ⟨he,idn⟩

def orbit : ℕ → ℤ × ℤ
  | 0 => (6,17)
  | i+1 => let (q,P):=orbit i; (3*q+P,8*q+3*P)

private lemma parts (i : ℕ) : ∃ q p, orbit i = (q,p) := ⟨_,_,rfl⟩

lemma inv (i : ℕ) : let (q,P):=orbit i
    6≤q ∧ 5*q≤2*P ∧ P≤3*q ∧ P%2=1 ∧ P^2-8*q^2=1 ∧ (i:ℤ)<q := by
  induction i with
  | zero => decide
  | succ i ih =>
    obtain ⟨q,P,h⟩ := parts i
    rw [h] at ih
    simp only [orbit,h,Nat.cast_succ]
    obtain ⟨a,b,c,d,e,f⟩:=ih
    exact ⟨by omega,by omega,by omega,by omega,by nlinarith only [e],by omega⟩

lemma cutoff {n q p P : ℤ} (hq : 6≤q) (hn : q≤n) (hu : n<3*q+P)
    (hp : 5*n≤2*p) (hP : 5*q≤2*P) (hP' : P≤3*q) (H : P^2-8*q^2=1)
    (hw : q*|p^2-8*n^2+1| ≤ 2*(q*p-P*n+n)) : |q*p-P*n|≤1 := by
  let r:=q*p-P*n
  have qr : 0≤q := by omega
  have nr : 0≤n := by omega
  have S : 5*q*n ≤ q*p+P*n := by
    have := mul_le_mul_of_nonneg_left hp qr
    have := mul_le_mul_of_nonneg_right hP nr
    linarith
  have Spos : 0≤q*p+P*n := by nlinarith [mul_nonneg nr qr]
  have he : r*(q*p+P*n)=q*q*(p^2-8*n^2+1)-q*q-n*n := by
    dsimp [r];linear_combination -n^2*H
  have hh : |r| *(q*p+P*n) ≤ q*(q*|p^2-8*n^2+1|)+q*q+n*n := by
    calc |r| *(q*p+P*n) = |r*(q*p+P*n)| := by rw [abs_mul,abs_of_nonneg Spos]
         _ = _ := congrArg abs he
         _ ≤ |q*q*(p^2-8*n^2+1)-q*q|+|n*n| := abs_sub _ _
         _ ≤ (|q*q*(p^2-8*n^2+1)|+|q*q|)+|n*n| := by gcongr; exact abs_sub _ _
         _ = _ := by simp only [abs_mul,abs_of_nonneg qr,abs_of_nonneg nr]; ring
  change q*|p^2-8*n^2+1|≤2*(r+n) at hw
  have A := mul_le_mul_of_nonneg_left S (abs_nonneg r)
  have B := mul_le_mul_of_nonneg_left hw qr
  have C := mul_le_mul_of_nonneg_right (show n≤6*q by omega) nr
  have D := mul_le_mul_of_nonneg_left hn qr
  have E := mul_le_mul_of_nonneg_left (le_abs_self r) qr
  have F : q*(|r| *(5*n-2))≤q*(9*n) := by linarith only [A,B,C,D,E,hh]
  have G := (mul_le_mul_iff_right₀ (show 0<q by omega)).mp F
  change |r|≤1
  by_contra! hc
  have := mul_le_mul_of_nonneg_right (show 2≤|r| by omega) (show 0≤5*n-2 by omega)
  linarith

lemma local_line {q P n a b : ℤ} (hq:6≤q) (hp:5*q≤2*P) (hu:P≤3*q)
    (hn:q≤n) (hn':n<3*q+P) (hb: -1≤b ∧ b≤1) (odd:a%2=1)
    (rep:n=a*q+b*P) (win:q*|a^2-8*b^2+1|<2*(n-b)) : n=q+P := by
  have qp : 0<q := by omega
  have L := mul_le_mul_of_nonneg_right hb.1 (by omega : 0 ≤ P)
  have U := mul_le_mul_of_nonneg_right hb.2 (by omega : 0 ≤ P)
  have al : -2≤a := (mul_le_mul_iff_right₀ qp).mp (by linarith)
  have au : a≤9 := (mul_le_mul_iff_right₀ qp).mp (by linarith)
  obtain ⟨bl,bu⟩:=hb
  interval_cases b <;> interval_cases a <;> norm_num at rep win odd <;> omega

lemma challenger {q P n : ℤ} (hq:6≤q) (hp:5*q≤2*P) (hu:P≤3*q) (po:P%2=1)
    (H:P^2-8*q^2=1) (hn:q≤n) (hn':n<3*q+P) (win:gap q*n<gap n*q) : n=q+P := by
  let p:=mid n
  have hyp:=identity n
  change 4*gap n=2*p-|p^2-8*n^2+1| at hyp
  have cand:=(candidate hq hp po (Or.inr H)).2
  rw [H] at cand
  norm_num at cand
  have w : q*|p^2-8*n^2+1|<2*(q*p-P*n+n) := by linear_combination 4*win-n*cand+q*hyp
  have cut:=cutoff hq hn hn' (mid_lower n (by omega)) hp hu H w.le
  let a:=P*p-8*q*n
  let b:=P*n-q*p
  have rn : n=a*q+b*P := by dsimp [a,b];linear_combination -n*H
  have no : p^2-8*n^2=a^2-8*b^2 := by dsimp [a,b];linear_combination (8*n^2-p^2)*H
  have ppar:p%2=1 := by dsimp [p,mid];omega
  have apar:a%2=1 := by
    have ap : a=P*p-8*(q*n) := by dsimp [a];ring
    rw [ap,Int.sub_emod,Int.mul_emod P,po,ppar]
    omega
  change |q*p-P*n|≤1 at cut
  rw [abs_le] at cut
  apply local_line hq hp hu hn hn' (b:=b) (by dsimp [b];omega) apar rn
  rw [no] at w
  dsimp [b];linarith only [w]
end OMA.S_oeis_a227792

namespace OMA.S_oeis_a227792
lemma block (i : ℕ) : let (q,P):=orbit i; let r:=q+P; let u:=3*q+P
    (∀n:ℤ, q≤n → n<u → n≠r → gap n*q≤gap q*n) ∧
    gap q*r<gap r*q ∧ gap r*u<gap u*r ∧ 2*gap q=P-1 := by
  obtain ⟨q,P,h⟩ := parts i
  have H:=inv i
  rw [h] at H ⊢
  dsimp only
  obtain ⟨hq,hp,hu,po,no,_⟩:=H
  let r:=q+P
  let u:=3*q+P
  let S:=8*q+P
  let U:=8*q+3*P
  have nS:S^2-8*r^2= -7 := by dsimp [S,r];linear_combination -7*no
  have nU:U^2-8*u^2=1 := by dsimp [U,u];linear_combination no
  have a:=(candidate hq hp po (Or.inr no)).2
  have b:=(candidate (q:=r) (p:=S) (by dsimp [r];omega) (by dsimp [r,S];omega)
    (by dsimp [S];omega) (Or.inl nS)).2
  have c:=(candidate (q:=u) (p:=U) (by dsimp [u];omega) (by dsimp [u,U];omega)
    (by dsimp [U];omega) (Or.inr nU)).2
  rw [no] at a
  rw [nS] at b
  rw [nU] at c
  norm_num at a b c
  have aq:2*gap q=P-1 := by omega
  have br:2*gap r=S-3 := by omega
  have cu:2*gap u=U-1 := by omega
  refine ⟨?_,?_,?_,aq⟩
  · intro n hn hn' ne
    by_contra! win
    exact ne (challenger hq hp hu po no hn hn' win)
  · change gap q*r<gap r*q
    have e:q*S-P*r= -1 := by dsimp [S,r];linear_combination -no
    have : 2*(gap r*q-gap q*r)=r-3*q-1 := by linear_combination q*br-r*aq+e
    dsimp [r] at this ⊢
    omega
  · change gap r*u<gap u*r
    have e:r*U-u*S=2 := by dsimp [S,r,U,u];linear_combination 2*no
    have : 2*(gap u*r-gap r*u)=3*u-r+2 := by linear_combination r*cu-u*br+e
    dsimp [r,u] at this ⊢
    omega

lemma lift_record {q r : ℤ} (recq : record gap q) (qr : q<r)
    (front : ∀ n : ℤ, q≤n → n<r → gap n*q≤gap q*n)
    (raise : gap q*r<gap r*q) : record gap r := by
  obtain ⟨qp,recq⟩ := recq
  refine ⟨by omega,?_⟩
  intro j hj h
  have f : gap j*q≤gap q*j := by
    by_cases hh : j<q
    · exact (recq j hj hh).le
    · exact front j (by omega) h
  apply (mul_lt_mul_iff_left₀ qp).mp
  have : 0<r := by omega
  linear_combination r*f+j*raise

lemma base : record gap 1 ∧ record gap 6 ∧
    (∀ n:ℤ, 0<n → n<6 → record gap n → n=1) := by
  refine ⟨⟨by decide,by intro j hj hh;omega⟩,⟨by decide,?_⟩,?_⟩
  · intro j hj hh;interval_cases j <;> norm_num [gap,Int.sqrt_ofNat]
  · intro n hn hu h
    by_contra! ne
    have H:=h.2 1 (by decide) (by omega)
    interval_cases n <;> norm_num [gap,Int.sqrt_ofNat] at *

lemma endpoints (i : ℕ) : let (q,P):=orbit i; record gap q ∧ record gap (q+P) := by
  have step : ∀ i : ℕ, let (q,P):=orbit i; record gap q → record gap (q+P) ∧ record gap (3*q+P) := by
    intro i
    obtain ⟨q,P,h⟩ := parts i
    have H:=inv i
    have B:=block i
    rw [h] at H B ⊢
    dsimp only at *
    obtain ⟨hq,hp,hu,_,_,_⟩:=H
    obtain ⟨bound,h1,h2,_⟩:=B
    intro recq
    have recr:=lift_record recq (by omega : q<q+P) (by intro n hn hh;exact bound n hn (by omega) (by omega)) h1
    refine ⟨recr,lift_record recr (by omega) ?_ h2⟩
    intro n hr hh
    by_cases h:n=q+P
    · rw [h]
    have f:=bound n (by omega) hh h
    have f1:=mul_le_mul_of_nonneg_right f (by omega : 0≤q+P)
    have f2:=mul_le_mul_of_nonneg_right h1.le (by omega : 0≤n)
    apply (mul_le_mul_iff_of_pos_right (show 0<q by omega)).mp
    linarith only [f1,f2]
  induction i with
  | zero => exact ⟨base.2.1,(step 0 base.2.1).1⟩
  | succ i ih =>
    obtain ⟨q,P,h⟩ := parts i
    have v:=step i
    rw [h] at v ih
    have z:=(v ih.1).2
    have w:=step (i+1)
    simp only [orbit,h] at w ⊢
    exact ⟨z,(w z).1⟩

lemma classify (n:ℤ) : record gap n ↔ n=1 ∨ ∃ i : ℕ, n=(orbit i).1 ∨ n=(orbit i).1+(orbit i).2 := by
  constructor
  · intro h
    have step : ∀ i : ℕ, n<(orbit i).1 → n=1 ∨ ∃ i : ℕ, n=(orbit i).1 ∨ n=(orbit i).1+(orbit i).2 := by
      intro i
      induction i with
      | zero => exact fun hn=>Or.inl (base.2.2 n h.1 hn h)
      | succ i ih =>
        obtain ⟨q,P,e⟩ := parts i
        simp only [orbit,e] at ih ⊢
        intro hn
        by_cases l:n<q
        · exact ih l
        right;use i
        rw [e];dsimp
        by_contra! bad
        have I:=inv i
        have B:=block i
        rw [e] at I B
        have H:=h.2 q (by have := I.1;omega) (by omega)
        have := B.1 n (by omega) hn bad.2
        omega
    obtain ⟨q,P,e⟩ := parts n.toNat
    have I:=inv n.toNat
    rw [e] at I
    apply step n.toNat
    rw [e]
    have := I.2.2.2.2.2
    dsimp;omega
  · rintro (rfl|⟨i,h|h⟩)
    · exact base.1
    · rw [h]
      have v:=endpoints i
      generalize orbit i=z at v ⊢
      exact v.1
    · rw [h]
      have v:=endpoints i
      generalize orbit i=z at v ⊢
      exact v.2
end OMA.S_oeis_a227792

namespace OMA.S_oeis_a227792
lemma terms (i : ℕ) : let (q,P):=orbit i
    coeff (2*i+1)=q ∧ coeff (2*i+2)=q+P ∧ coeff (2*i+3)=3*q+P ∧ coeff (2*i+4)=11*q+4*P := by
  induction i with
  | zero => decide
  | succ i ih =>
    obtain ⟨q,P,e⟩ := parts i
    rw [e] at ih
    simp only [orbit,e]
    obtain ⟨h1,h2,h3,h4⟩:=ih
    have h5 : coeff (2*i+5)=6*coeff (2*i+3)-coeff (2*i+1) := coeff.eq_6 _
    have h6 : coeff (2*i+6)=6*coeff (2*i+4)-coeff (2*i+2) := coeff.eq_6 (2*i+1)
    rw [h1,h3] at h5
    rw [h2,h4] at h6
    rw [show 2*(i+1)+1=2*i+3 by omega,show 2*(i+1)+2=2*i+4 by omega,
      show 2*(i+1)+3=2*i+5 by omega,show 2*(i+1)+4=2*i+6 by omega,h3,h4,h5,h6]
    exact ⟨rfl,by ring,by ring,by ring⟩

lemma splitIndex (i:ℕ) : i=0 ∨ ∃k, i=2*k+1 ∨ i=2*k+2 := by
  by_cases e:i=0
  · exact Or.inl e
  exact Or.inr ⟨(i-1)/2,by omega⟩

lemma indexing (n:ℤ) : record gap n ↔ ∃ i:ℕ, n=coeff i := by
  rw [classify]
  have t (i : ℕ) : coeff (2*i+1)=(orbit i).1 ∧ coeff (2*i+2)=(orbit i).1+(orbit i).2 := by
    have v:=terms i
    generalize orbit i=z at v ⊢
    exact ⟨v.1,v.2.1⟩
  constructor
  · rintro (rfl|⟨i,h|h⟩)
    · exact ⟨0,rfl⟩
    · exact ⟨_,h.trans (t i).1.symm⟩
    · exact ⟨_,h.trans (t i).2.symm⟩
  · rintro ⟨i,rfl⟩
    rcases splitIndex i with rfl|⟨k,rfl|rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨k,Or.inl (t k).1⟩
    · exact Or.inr ⟨k,Or.inr (t k).2⟩

lemma increasing : StrictMono coeff := by
  apply strictMono_nat_of_lt_succ
  intro i
  rcases splitIndex i with rfl|⟨k,rfl|rfl⟩
  · decide
  all_goals
    have t:=terms k
    have I:=inv k
    obtain ⟨q,P,e⟩ := parts k
    rw [e] at t I
    dsimp only at t I
    simp only [Nat.add_assoc,Nat.reduceAdd]
    omega

lemma literal (n:ℤ) : record perm n ↔ n=1 := by
  constructor
  · intro h
    by_contra! ne
    have := h.1
    have w:=h.2 1 (by decide) (by omega)
    have f:perm 1=3 := by decide
    rw [f] at w
    unfold perm at w
    split_ifs at w <;> omega
  · rintro rfl
    exact ⟨by decide,by intro j hj hh;omega⟩

private lemma upperBound (n : ℤ) (hn : 0<n) : (gap n:ℝ)/n ≤ Real.sqrt 2 := by
  have sq := sqrt_bounds n
  let f:=Int.sqrt (2*n^2)
  have eg : (2*n^2-f^2)+((f+1)^2-2*n^2)=2*f+1 := by ring
  have g : gap n≤f := by
    change min (2*n^2-f^2) ((f+1)^2-2*n^2)≤f
    omega
  rw [div_le_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)]
  refine le_trans (show (gap n:ℝ) ≤ f by exact_mod_cast g) ?_
  apply (sq_le_sq₀ (by exact_mod_cast sq.1) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  exact_mod_cast sq.2.1

lemma supremum : IsLUB {x : ℝ | ∃ n : ℤ, 0<n ∧ x=(gap n:ℝ)/n} (Real.sqrt 2) := by
  constructor
  · rintro x ⟨n,hn,rfl⟩
    exact upperBound n hn
  · intro b H
    by_contra! h
    have pos : 0<Real.sqrt 2-b := by linarith
    obtain ⟨i,hi⟩ := exists_nat_gt (1/(Real.sqrt 2-b))
    obtain ⟨q,P,e⟩ := parts i
    have v:=inv i
    have w:=block i
    rw [e] at v w
    obtain ⟨hq,hp,_,_,no,iq⟩:=v
    obtain ⟨_,_,_,sg⟩:=w
    have sq : 8*(q:ℝ)^2≤(P:ℝ)^2 := by exact_mod_cast (show 8*q^2≤P^2 by omega)
    have qp' : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
    have pp' : (0:ℝ)≤P := by exact_mod_cast (show 0≤P by omega)
    have root : 2*Real.sqrt 2*q≤(P:ℝ) := by
      apply (sq_le_sq₀ (by positivity) pp').mp
      rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
      nlinarith only [sq]
    have gq : (gap q:ℝ)/q≤b := H ⟨q,by omega,rfl⟩
    have gq' := (div_le_iff₀ qp').1 gq
    have gs : 2*(gap q:ℝ)=(P:ℝ)-1 := by exact_mod_cast sg
    have big : 1/(Real.sqrt 2-b)<(q:ℝ) := hi.trans (by exact_mod_cast iq)
    have := (div_lt_iff₀ pos).1 big
    linarith

lemma expansion : Expansion := by
  unfold Expansion
  apply PowerSeries.ext
  intro n
  simp only [map_add,map_sub,map_nsmul,PowerSeries.coeff_mul_X_pow',PowerSeries.coeff_mk,
    PowerSeries.coeff_X,PowerSeries.coeff_X_pow,PowerSeries.coeff_one]
  by_cases hn:n<5
  · interval_cases n <;> decide
  · obtain ⟨k,rfl⟩ : ∃ k,n=k+5 := ⟨n-5,by omega⟩
    simp [coeff.eq_6 k]

lemma runlimit : Filter.Tendsto running Filter.atTop (nhds (Real.sqrt 2)) := by
  apply tendsto_atTop_isLUB (monotone_nat_of_le_succ fun n => le_max_left _ _)
  constructor
  · rintro _ ⟨n,rfl⟩
    induction n with
    | zero => exact Real.sqrt_nonneg _
    | succ n ih =>
      apply max_le ih
      exact_mod_cast upperBound ((n:ℤ)+1) (by omega)
  · intro b hb
    apply supremum.2
    rintro _ ⟨n,hn,rfl⟩
    have h := hb (Set.mem_range_self (f:=running) (n.toNat-1+1))
    rw [running] at h
    have u := (le_max_right _ _).trans h
    rw [← show ((n.toNat-1:ℕ):ℤ)+1=n by omega]
    exact_mod_cast u

theorem result : Statement :=
  ⟨expansion,runlimit,literal,fun h=>by have e:=(literal _).1 h;change (6:ℤ)=1 at e;omega,
    indexing,increasing,supremum⟩
end OMA.S_oeis_a227792

theorem OMA.solution : type_of% @OMA.S_oeis_a227792.main := OMA.S_oeis_a227792.result
