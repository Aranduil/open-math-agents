import OMAStatements.S_oeis_a213894

open OMA.S_oeis_a213894

-- Read the convergent just before the last one, retaining bounds on both
-- its numerator and the sum of its numerator and denominator.
private lemma ends (f a b : ℕ) (ha : b < a) (hb : 0 < b) (hf : b < f)
    (hc : a.Coprime b) :
    ∃ x y t : ℕ, (euc f a b).head? = some (a/b) ∧ (euc f a b).getLast? = some t ∧
    2 ≤ t ∧ (a*y+1 = b*x ∨ b*x+1 = a*y) ∧
    t*x ≤ a ∧ a ≤ (t+1)*x ∧ t*(x+y) ≤ a+b ∧ a+b ≤ (t+1)*(x+y) := by
  induction f generalizing a b with
  | zero => omega
  | succ f ih =>
    rw [euc,if_neg hb.ne']
    by_cases hr : a%b=0
    · have : b=1 := hc.symm.eq_one_of_dvd (Nat.dvd_of_mod_eq_zero hr)
      subst b
      refine ⟨1,0,a,?_⟩
      cases f <;> simp [euc,hr] <;> omega
    have hm := Nat.mod_lt a hb
    have cop : b.Coprime (a%b) := by
      rw [Nat.Coprime,Nat.gcd_comm,← Nat.gcd_rec b a,Nat.gcd_comm]
      exact hc
    obtain ⟨x,y,t,_,e,ht,h,l,u,l',u'⟩ := ih b (a%b) hm (by omega) (by omega) cop
    refine ⟨a/b*x+y,x,t,rfl,List.mem_getLast?_cons e,ht,?_⟩
    obtain ⟨q,hq⟩ : ∃ q,a/b=q+1 := ⟨a/b-1,by have := Nat.div_pos ha.le hb; omega⟩
    have j := Nat.mod_add_div a b
    rw [hq] at j ⊢
    refine ⟨?_,?_,?_,?_,?_⟩
    · rcases h with h|h
      · right; nlinarith only [h,congrArg (· * x) j]
      left; nlinarith only [h,congrArg (· * x) j]
    · nlinarith only [j,l',Nat.mul_le_mul_left q l]
    · nlinarith only [j,u',Nat.mul_le_mul_left q u]
    · nlinarith only [j,l',Nat.mul_le_mul_left (q+1) l]
    · nlinarith only [j,u',Nat.mul_le_mul_left (q+1) u]

private def MatchQ (A B : ℕ) :=
  (euc (B+1) A B).head? = (euc (B+1) A B).getLast?

private lemma readQ (A B : ℕ) (hb : 0 < B) (cop : A.Coprime B) :
    let q := (A:ℚ)/B
    MatchQ q.num.toNat q.den ↔ MatchQ A B := by
  let q : ℚ := ⟨A,B,hb.ne',by simpa using cop⟩
  have e : (A:ℚ)/B=q := by simpa [q] using Rat.num_div_den q
  rw [e]
  simp [q]

-- Two small signed inverses agree up to reflection.
private lemma mirror {M x y b : ℕ} (hx : x < M) (hy : y < M) (pos : 0 < y)
    (e : (b:ZMod M)*x=1 ∨ (b:ZMod M)*x = -1)
    (d : (b:ZMod M)*y=1 ∨ (b:ZMod M)*y = -1) :
    x=y ∨ x+y=M := by
  have z : (x:ZMod M)=y ∨ (x:ZMod M)+y=0 := by grind
  rcases z with z|z
  · rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at z
    exact .inl z
  rw [← Nat.cast_add,ZMod.natCast_eq_zero_iff] at z
  obtain ⟨a,ha⟩ := z
  right
  rcases a with _|_|a <;> nlinarith

private lemma invMod {A B x y M : ℕ} (d : M ∣ A)
    (h : A*y+1 = B*x ∨ B*x+1 = A*y) :
    (B:ZMod M)*x = 1 ∨ (B:ZMod M)*x = -1 := by
  have z := (ZMod.natCast_eq_zero_iff A M).2 d
  have h' := Or.imp (congrArg (Nat.cast (R:=ZMod M))) (congrArg (Nat.cast (R:=ZMod M))) h
  push_cast at h'
  grind

private lemma gap {n K F G H Q R P : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ K) (hG : 0 < G)
    (hH : H ≤ G) (f : F = K*G+H) (q : Q = n*F+G) (r : R = n*G+H) (p : P = n*Q+R) :
    R < Q ∧ (n*R < Q ∨ P < n*n*R) := by
  have h : F ≥ G+G+H := by nlinarith
  have rg : 0 < R := by nlinarith
  constructor
  · nlinarith [Nat.mul_le_mul_left n h]
  by_cases c : n ≤ K
  · left
    have e : n*G+H ≤ F := by nlinarith
    nlinarith [Nat.mul_le_mul_left n e]
  right
  have e : F + G ≤ R := by nlinarith
  have u : 2*Q+R ≤ 2*n*R := by nlinarith [Nat.mul_le_mul_left n e]
  nlinarith [Nat.mul_le_mul_left n u]

private lemma cp {a b c : ℕ} (e : a*c+1=b*b ∨ b*b+1=a*c) : a.Coprime b := by
  have u : a.gcd b ∣ a*c := (Nat.gcd_dvd_left _ _).mul_right _
  have v : a.gcd b ∣ b*b := (Nat.gcd_dvd_right _ _).mul_right _
  apply Nat.dvd_one.mp
  rcases e with e|e
  · simpa [← e] using Nat.dvd_sub v u
  simpa [← e] using Nat.dvd_sub u v

-- A matching last quotient forces the reflected inverse to be Q itself.
set_option maxHeartbeats 1100000 in
private lemma criterion {n P Q F R B g j : ℕ} (hn : 2 ≤ n)
    (hB : 2 ≤ B) (hg : 0 < g) (hj : 0 < j) (hr : 0 < R) (hr' : R < Q)
    (gap : n*R < Q ∨ P < n*n*R) (p : P = n*Q+R)
    (d : P*F+1=Q*Q ∨ Q*Q+1=P*F)
    (e : n=g*j) (q : Q=g*B) (cop : (j*P).Coprime B) :
    MatchQ (j*P) B ↔ n ∣ F := by
  have hP : 2*Q < P := by have := Nat.mul_le_mul_right Q hn; omega
  have lb : n*n*B < j*P := by
    calc
      _ = j*(n*Q) := by rw [q,e]; ring
      _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) hj
  have hA : B < j*P := by have := Nat.mul_le_mul_right B (show 1 ≤ n*n from Nat.mul_pos (by omega) (by omega));omega
  obtain ⟨x,y,t,u,v,ht,sign,l,r,_⟩ := ends (B+1) (j*P) B hA (by omega) (by omega) cop
  rw [MatchQ,u,v,Option.some.injEq]
  have hx : 0 < x := Nat.pos_of_ne_zero (by rintro rfl;simp at r;omega)
  constructor
  · intro h
    have l' : n*n ≤ t := by rw [← h]; exact (Nat.le_div_iff_mul_le (by omega)).2 lb.le
    have nx : n*g*x ≤ P := by
      apply Nat.le_of_mul_le_mul_left _ hj
      calc
        _ = n*n*x := by rw [e];ring
        _ ≤ _ := le_trans (Nat.mul_le_mul_right _ l') l
    have nx' : n*x ≤ P :=
      le_trans (Nat.mul_le_mul_right x (Nat.le_mul_of_pos_right n hg)) nx
    have ix := le_trans (Nat.mul_le_mul_right x hn) nx'
    have gp : g*Q < P := by
      have := Nat.mul_le_mul_right Q (show g ≤ n by rw [e];exact Nat.le_mul_of_pos_right g hj)
      omega
    have eg : P*F+1=B*(g*Q) ∨ B*(g*Q)+1=P*F := by rwa [show B*(g*Q)=Q*Q by rw [q];ring]
    rcases mirror (by omega : x<P) gp (Nat.mul_pos hg (by omega))
        (invMod (dvd_mul_left P j) sign) (invMod (dvd_refl P) eg) with w|w
    · have g1 : g=1 := by
        by_contra! z
        have eq : 2*Q ≤ x := by rw [w];exact Nat.mul_le_mul_right Q (by omega)
        linarith only [nx',p,hr',hn,hP,Nat.mul_le_mul_left n eq,Nat.mul_le_mul_right Q hn]
      subst g
      simp only [one_mul] at q w e
      subst j; subst x; subst B
      refine ⟨y,?_⟩
      rcases lt_trichotomy F (n*y) with ht'|ht'|ht'
      · have := Nat.mul_le_mul_left P (show F+1 ≤ n*y from ht')
        rcases d with d|d <;> rcases sign with s|s <;> linarith only [d,s,this,hP,hr,hr']
      · exact ht'
      have := Nat.mul_le_mul_left P (show n*y+1 ≤ F from ht')
      rcases d with d|d <;> rcases sign with s|s <;> linarith only [d,s,this,hP,hr,hr']
    have j1 : j=1 := by
      by_contra! z
      have : 2*g ≤ n := by rw [mul_comm,e];exact Nat.mul_le_mul_left g (by omega)
      linarith only [Nat.mul_le_mul_right Q this,w,p,ix,hr]
    subst j
    simp at e l r h
    subst g
    have xr : x=R := by omega
    subst x
    rcases gap with a|a
    · have tb : t*B ≤ P := by rw [← h]; exact Nat.div_mul_le_self _ _
      have tu : t ≤ n*n := by
        by_contra! z
        have z' := Nat.mul_le_mul_right B (show n*n+1 ≤ t from z)
        have hR : R < B := Nat.lt_of_mul_lt_mul_left (show n*R < n*B by omega)
        linarith only [congrArg (n*·) q,tb,z',hR,p]
      linarith only [Nat.mul_lt_mul_of_pos_left a (by omega : 0 < n),Nat.mul_le_mul_right R tu,r,p]
    exact False.elim (by linarith only [l,a,Nat.mul_le_mul_right R l'])
  rintro ⟨z,hz⟩
  have co : F.Coprime Q := cp (a:=F) (c:=P) (by rwa [mul_comm F P])
  have g1 : g=1 := (co.of_dvd_left (by rw [hz,e];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).eq_one_of_dvd ⟨B,q⟩
  subst g
  simp only [one_mul] at e q
  subst j; subst B
  have u' : n*P*z+1=Q*Q ∨ Q*Q+1=n*P*z := by rwa [show n*P*z=P*F by rw [hz];ring]
  have s := invMod (dvd_refl (n*P)) sign
  have w := invMod (dvd_refl (n*P)) u'
  have xq : x=Q := by
    have hx2 := le_trans (Nat.mul_le_mul_right x ht) l
    rcases mirror (by omega : x<n*P) hA (by omega) s w with eq|eq
    · exact eq
    have := Nat.le_mul_of_pos_left P (by omega : 0 < n)
    omega
  subst x
  apply Nat.div_eq_of_lt_le
  · exact l
  refine lt_of_le_of_ne r ?_
  intro eq
  have := cop.symm.eq_one_of_dvd (show Q ∣ n*P by rw [eq];exact dvd_mul_left _ _)
  omega

private def F (x y : ℕ) : ℕ → ℕ
  | 0 => x
  | 1 => y
  | n+2 => 5 * F x y (n+1) + F x y n

private abbrev U := F 0 1

private lemma un (m : ℕ) : U (m+2)=5*U (m+1)+U m := rfl

private lemma up (m : ℕ) : U m < U (m+1) := by
  induction m with
  | zero => decide
  | succ m ih => rw [un]; omega

private lemma cassini (m : ℕ) :
    U (m+2)*U m+1=U (m+1)*U (m+1) ∨ U (m+1)*U (m+1)+1=U (m+2)*U m := by
  induction m with
  | zero => exact .inl rfl
  | succ m ih =>
    rw [un (m+1)]
    have e := congrArg (· * U (m+2)) (un m)
    rcases ih with h|h
    · right;linarith only [h,e]
    left;linarith only [h,e]

private def L (n m : ℕ) := n*U (m+1)+U m

private lemma peel {l : List ℕ} (x : ℕ) (h : l ≠ []) :
    cfVal (x::l) = x + 1 / cfVal l := by
  cases l <;> simp_all [cfVal]

private lemma tail (n m : ℕ) (hn : 2 ≤ n) :
    cfVal (List.replicate (m+1) 5 ++ [n]) = (L n (m+1):ℚ)/L n m := by
  induction m with
  | zero =>
    simp [cfVal,L,U,F]
    field_simp
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append,peel _ (by simp),ih,one_div_div]
    have z : 0 < L n (m+1) := by unfold L;have := up m;omega
    have e : L n (m+2) = 5 * L n (m+1)+L n m := by
      unfold L
      rw [un (m+1)]
      linear_combination (norm := ring) un m
    rw [e]
    push_cast
    field_simp

private lemma pal (n m : ℕ) (hn : 2 ≤ n) :
    (expo n (m+1)).head? = (expo n (m+1)).getLast? ↔ n ∣ U (m+2) := by
  let Q := L n (m+1)
  let R := L n m
  let P := n*Q+R
  let g := n.gcd Q
  let j := n/g
  let B := Q/g
  have hm := up m
  have ht := up (m+1)
  have r : 0 < R := Nat.add_pos_left (Nat.mul_pos (by omega) (by omega)) _
  have u : n < Q := by
    unfold Q L
    have := Nat.le_mul_of_pos_right n (show 0 < U (m+1+1) by omega)
    omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have nj : n=g*j := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n Q)).symm
  have qb : Q=g*B := (Nat.mul_div_cancel' (Nat.gcd_dvd_right n Q)).symm
  have hj : 0 < j := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,mul_zero] at nj
    omega
  have hb : 2 ≤ B := by
    by_contra! z
    have := Nat.mul_le_mul_left g (show B ≤ j by omega)
    omega
  have d : P*U (m+2)+1=Q*Q ∨ Q*Q+1=P*U (m+2) := by
    unfold P Q R L
    rcases cassini m with c|c
    · left;linarith only [c]
    right;linarith only [c]
  have co : (j*P).Coprime B :=
    (Nat.coprime_div_gcd_div_gcd hg).mul_left ((cp d).of_dvd_right ⟨g,by rw [mul_comm];exact qb⟩)
  obtain ⟨s,w⟩ := gap hn (by decide : 2 ≤ 5) (show 0 < U (m+1) by omega)
    hm.le (un m) (rfl : Q = _) (rfl : R = _) (rfl : P = _)
  have e : (n:ℚ) * cfVal (n :: List.replicate (m+1) 5 ++ [n]) = (↑(j*P):ℚ)/B := by
    rw [List.cons_append,peel _ (by simp),tail n m hn,one_div_div]
    change (n:ℚ) * (n+(R:ℚ)/Q) = _
    have q0 : 0 < Q := by omega
    push_cast
    field_simp
    have a : n*(n*Q+R)*B = Q*j*P := by change n*P*B = _;rw [nj,qb];ring
    exact_mod_cast a
  unfold expo
  rw [e]
  refine (readQ _ _ (by omega) co).trans ?_
  exact criterion hn hb hg hj r s w rfl d nj qb co

-- The determinant vanishes precisely when the difference of indices is a zero.
private lemma cross (n i d : ℕ) :
    n ∣ U d ↔ (U i:ZMod n)*U (i+d+1) = U (i+d)*(U (i+1):ZMod n) := by
  rw [← ZMod.natCast_eq_zero_iff]
  induction i with
  | zero => simp [show U 0=0 by rfl,show U 1=1 by rfl,eq_comm]
  | succ i ih =>
    rw [ih,Nat.succ_add,un i,un (i+d)]
    push_cast
    constructor <;> intro e <;> linear_combination -e

private lemma rank (n : ℕ) (hn : 2 ≤ n) :
    n ∣ U (h n+1) ∧ ∀ i, i < h n → ¬ n ∣ U (i+1) := by
  let S := {m : ℕ | 1 ≤ m ∧ (expo n m).head? = (expo n m).getLast?}
  have mem (i : ℕ) : i ∈ S ↔ n ∣ U (i+1) := by
    cases i with
    | zero => simp [S,show U 1=1 by rfl,Nat.dvd_one,show n≠1 by omega]
    | succ i => simpa [S] using pal n i hn
  let : NeZero n := ⟨by omega⟩
  let f := fun i => ((U i:ZMod n),(U (i+1):ZMod n))
  have loop (i j : ℕ) (lt : i<j) (e : f i=f j) : S.Nonempty := by
    obtain ⟨d,rfl⟩ : ∃ d,j=i+(d+1) := ⟨j-i-1,by omega⟩
    refine ⟨d,(mem d).2 ((cross n i (d+1)).2 ?_)⟩
    exact congrArg₂ (·*·) (congrArg Prod.fst e) (congrArg Prod.snd e.symm)
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite f
  have ne' : S.Nonempty := (lt_or_gt_of_ne ne).elim (fun u => loop i j u e) (fun u => loop j i u e.symm)
  exact ⟨(mem _).1 (Nat.sInf_mem ne'),fun i hi z => hi.not_ge (Nat.sInf_le ((mem i).2 z))⟩

private theorem F_repr (x y n : ℕ) :
    F x y (n + 1) = U (n + 1) * y + U n * x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [F, U]
  | one => simp [F, U]
  | more n h₀ h₁ =>
      change F x y ((n + 1) + 2) = U ((n + 1) + 2) * y + U (n + 2) * x
      rw [F, h₀, h₁, un (n + 1), un n]
      ring

-- The nonzero denominators before the first zero give distinct slopes.
-- All seeds hit zero exactly when these slopes exhaust the field.
private lemma project {p d : ℕ} (hp : p.Prime) (hd : p ∣ U (d+1))
    (hm : ∀ i, i < d → ¬p ∣ U (i+1)) :
    d=p ↔ ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → ∃ n, p ∣ F x y n := by
  let : Fact p.Prime := ⟨hp⟩
  let s (i : Fin d) := -(U i.val:ZMod p)/U (i.val+1)
  have nz (i : Fin d) : (U (i.val+1):ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).1 (hm i i.isLt)
  have sep (i j : Fin d) (lt : i<j) (e : s i=s j) : False := by
    obtain ⟨k,u⟩ : ∃ k,j.val=i.val+(k+1) := ⟨j.val-i.val-1,by omega⟩
    apply hm k (by omega)
    rw [cross p i.val (k+1),← u]
    linear_combination - (div_eq_div_iff (nz i) (nz j)).1 e
  have inj : Function.Injective s := fun i j e => by
    by_contra ne
    exact (lt_or_gt_of_ne ne).elim (fun v => sep i j v e) (fun v => sep j i v e.symm)
  have eq : Function.Surjective s ↔ d=p := by
    simpa [Function.Bijective,inj,ZMod.card] using Fintype.bijective_iff_injective_and_card s
  rw [← eq]
  constructor
  · intro sur x y _ _
    by_cases hx : (x:ZMod p) = 0
    · exact ⟨0,(ZMod.natCast_eq_zero_iff _ _).1 hx⟩
    obtain ⟨i,hi⟩ := sur ((y:ZMod p)/x)
    refine ⟨i.val+1,(ZMod.natCast_eq_zero_iff _ _).1 ?_⟩
    rw [F_repr]
    push_cast
    linear_combination - (div_eq_div_iff (nz i) hx).1 hi
  intro all t
  have hit : ∃ i : ℕ, (U (i+1):ZMod p)*t + U i = 0 := by
    obtain ⟨i,hi⟩ := all 1 (p+t.val) le_rfl (by have := hp.pos;omega)
    rw [← ZMod.natCast_eq_zero_iff] at hi
    cases i with
    | zero => simp [F] at hi
    | succ i => rw [F_repr] at hi;exact ⟨i,by simpa using hi⟩
  let i := Nat.find hit
  have h : (U (i+1):ZMod p)*t + U i = 0 := Nat.find_spec hit
  have z : (U (i+1):ZMod p) ≠ 0 := by
    intro e
    have u : p ∣ U 1 := (cross p i 1).2 (by rw [e] at h ⊢;simp at h;rw [h];ring)
    exact hp.not_dvd_one u
  have hi : i<d := by
    by_contra! g
    have ne : i ≠ d := by rintro rfl; exact z ((ZMod.natCast_eq_zero_iff _ _).2 hd)
    let j := i-(d+1)
    have e : j+(d+1)=i := by unfold j;omega
    have w := (cross p j (d+1)).1 hd
    rw [e] at w
    refine Nat.find_min hit (show j < i by omega) ?_
    apply mul_left_cancel₀ z
    linear_combination w + (U (j+1):ZMod p)*h
  refine ⟨⟨i,hi⟩,(div_eq_iff z).2 ?_⟩
  linear_combination -h

private lemma universal (p : ℕ) :
    (∀ x y : ℕ, 1 ≤ x → 1 ≤ y → ∃ n, p ∣ F x y n) ↔
    ∀ f : ℕ → ℕ, 0 < f 1 → 0 < f 2 → (∀ n, 3 ≤ n → f n = 5*f (n-1)+f (n-2)) →
      ∃ n, 1 ≤ n ∧ p ∣ f n := by
  constructor
  · intro all f a b r
    have e (m : ℕ) : F (f 1) (f 2) m = f (m+1) := by
      induction m using Nat.twoStepInduction with
      | zero => rfl
      | one => rfl
      | more m u v =>
        rw [F,u,v,r (m+2+1) (by omega)]
        rfl
    obtain ⟨m,t⟩ := all _ _ a b
    exact ⟨m+1,by omega,by rwa [← e]⟩
  intro all x y a b
  obtain ⟨m,_,t⟩ := all (fun i => F x y (i-1)) a b (by
    intro i hi
    obtain ⟨j,rfl⟩ : ∃ j,i=j+3 := ⟨i-3,by omega⟩
    rfl)
  exact ⟨m-1,t⟩

-- Work with a root of X² = 5 X + 1. The recurrence is its second coordinate.
private abbrev QAlg (n : ℕ) := QuadraticAlgebra (ZMod n) 1 5
private abbrev w (n : ℕ) : QAlg n := QuadraticAlgebra.omega

private lemma coords (n m : ℕ) :
    w n ^ (m+1) = ⟨U m,U (m+1)⟩ := by
  induction m with
  | zero => simp [w,U,F,QuadraticAlgebra.omega]
  | succ m ih =>
    rw [pow_succ',ih,un m]
    simp [w,add_comm]

-- For odd primes, Frobenius acts on the two roots by a sign or the
-- discriminant vanishes.
private lemma frob (p : ℕ) (hp : p.Prime) (h : p ≠ 2) :
    p ∣ U (p-1) ∨ p ∣ U p ∨ p ∣ U (p+1) := by
  have := Fact.mk hp
  let : CharP (QAlg p) p :=
    charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective p
  obtain ⟨t,ht⟩ := hp.eq_two_or_odd'.resolve_left h
  have pos := hp.two_le
  have nz : (2 : ZMod p) ≠ 0 := by
    intro e
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).1 e)
    omega
  let C := algebraMap (ZMod p) (QAlg p)
  let r : ZMod p := 5/2
  let s := r^2+1
  have cr : r+r=5 := by unfold r;field_simp;ring
  have sqr : (w p-C r)^2=C s := by
    rw [sq]
    ext <;> simp [C,w,-map_pow,-map_add]
    · unfold s;ring
    linear_combination -cr
  have e : w p^p - C r = C (s^t) * (w p - C r) := by
    calc
      _ = (w p-C r)^p := by rw [sub_pow_char,← map_pow,ZMod.pow_card]
      _ = (w p-C r)^(2*t+1) := congrArg ((w p-C r)^·) ht
      _ = _ := by rw [pow_succ,pow_mul,sqr,map_pow]
  have c := coords p (p-1)
  rw [Nat.sub_add_cancel hp.one_le] at c
  rw [c] at e
  have x := congrArg QuadraticAlgebra.re e
  have y := congrArg QuadraticAlgebra.im e
  simp [C,w,-map_pow] at x y
  simp only [← ZMod.natCast_eq_zero_iff]
  by_cases z : s = 0
  · right;left;rw [y,z,zero_pow (by omega)]
  have v : s^t*s^t=1 := by
    rw [← pow_add,show t+t=p-1 by omega,ZMod.pow_card_sub_one_eq_one z]
  rcases mul_self_eq_one_iff.1 v with a|a
  · left;rw [a] at x;linear_combination x
  right;right
  rw [show p+1=p-1+2 by omega,un,Nat.sub_add_cancel hp.one_le]
  push_cast
  rw [a] at x y
  grind

private lemma imPow (n m : ℕ) : (w n ^ m).im = U m := by
  cases m with
  | zero => simp [QuadraticAlgebra.im_one,U,F]
  | succ m => rw [coords]

private lemma mult {n d : ℕ} (h : n ∣ U d) (k : ℕ) : n ∣ U (d*k) := by
  rw [← ZMod.natCast_eq_zero_iff,← imPow] at *
  let C := algebraMap (ZMod n) (QAlg n)
  have e : w n^d = C (w n^d).re := QuadraticAlgebra.ext rfl h
  rw [pow_mul,e,← map_pow]
  rfl

private lemma binom {R : Type} [CommRing R] (a b : R) (h : b^2 = 0) (k : ℕ) :
    (a+b)^(k+1) = a^(k+1)+(k+1)*b*a^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (a+b),ih]
    push_cast
    linear_combination (k+1)*a^k*h

-- When both factors divide the term, its square vanishes modulo their product.
private lemma lift {m p d : ℕ} (hp : 0 < p) (hm : m ∣ U d) (h : p ∣ U d) :
    m*p ∣ U (d*p) := by
  let n := m*p
  let C := algebraMap (ZMod n) (QAlg n)
  let a := C (w n^d).re
  let b := C (U d) * w n
  have e : w n^d = a+b := by ext <;> simp [a,b,C,w,imPow]
  have sqr : b^2=0 := by
    have u : (U d:ZMod n)^2=0 := by
      rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff,sq]
      exact Nat.mul_dvd_mul hm h
    rw [show b=C (U d)*w n by rfl,mul_pow,← map_pow,u,map_zero,zero_mul]
  have v : (p:QAlg n)*b=0 := by
    have u : (p:ZMod n)*U d=0 := by
      rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff,mul_comm]
      exact Nat.mul_dvd_mul hm dvd_rfl
    rw [show b=C (U d)*w n by rfl,← mul_assoc,← map_natCast C,← map_mul,u,map_zero,zero_mul]
  have pow : w n^(d*p) = a^p := by
    rw [pow_mul,e]
    obtain ⟨k,hk⟩ : ∃ k,p=k+1 := ⟨p-1,by omega⟩
    have u := binom a b sqr k
    rw [← Nat.cast_add_one,← hk,v,zero_mul,add_zero] at u
    exact u
  change n ∣ U _
  rw [← ZMod.natCast_eq_zero_iff,← imPow,pow,show a=C (w n^d).re by rfl,← map_pow]
  rfl

private lemma oddprime (p : ℕ) (hp : p.Prime) (ho : ¬Even p) :
    ∃ b, 0 < b ∧ 2*b ≤ p+1 ∧ p ∣ U (2*p*b) := by
  have h : p ≠ 2 := by rintro rfl;exact ho (by decide)
  obtain ⟨t,ht⟩ := hp.eq_two_or_odd'.resolve_left h
  have := hp.two_le
  rcases frob p hp h with u|u|u
  · refine ⟨t,by omega,by omega,?_⟩
    rw [show 2*p*t=(p-1)*p by rw [show p-1=2*t by omega];ring]
    exact mult u _
  · refine ⟨1,by omega,by omega,?_⟩
    rw [show 2*p*1=p*2 by ring]
    exact mult u _
  refine ⟨t+1,by omega,by omega,?_⟩
  rw [show 2*p*(t+1)=(p+1)*p by rw [ht];ring]
  exact mult u _

private lemma bound (n : ℕ) (hn : 2 ≤ n) :
    ∃ b, 0 < b ∧ n ∣ U (2*n*b) ∧ (if Even n then b else 2*b) ≤ n+1 ∧
      (¬ n.Prime → (if Even n then b else 2*b) ≤ n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases prime : n.Prime
    · by_cases ev : Even n
      · obtain rfl := prime.eq_two_or_odd'.resolve_right (by
          rintro ⟨t,e⟩;obtain ⟨j,a⟩ := ev;omega)
        exact ⟨3,by decide,by decide,by decide,fun h => (h prime).elim⟩
      obtain ⟨b,p,u,t⟩ := oddprime n prime ev
      exact ⟨b,p,t,by rwa [if_neg ev],fun h => (h prime).elim⟩
    by_cases ev : Even n
    · simp only [if_pos ev]
      obtain ⟨m,e⟩ := ev
      have ne : n≠2 := fun h => prime (h ▸ Nat.prime_two)
      obtain ⟨b,hb,hm,u,_⟩ := ih m (by omega) (by omega)
      have en : n=m*2 := by omega
      split at u
      · next v =>
        have t := lift (by decide : 0 < 2) hm (dvd_trans (even_iff_two_dvd.mp v) hm)
        rw [← en,show 2*m*b*2=2*n*b by rw [en];ring] at t
        exact ⟨b,hb,t,by omega,by omega⟩
      have z : 2 ∣ U 6 := by decide
      have j := lift (by decide : 0 < 2) (mult hm 3)
        (show 2 ∣ U (2*m*b*3) by rw [show 2*m*b*3=6*(m*b) by ring];exact mult z _)
      rw [← en,show 2*m*b*3*2=2*n*(3*b) by rw [en];ring] at j
      exact ⟨3*b,by omega,j,by omega,by omega⟩
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    obtain ⟨m,hnm⟩ : ∃ m,n=m*p := by
      obtain ⟨m,hm⟩ := Nat.minFac_dvd n
      exact ⟨m,by rw [mul_comm];exact hm⟩
    have po : ¬Even p := fun he => ev (hnm ▸ he.mul_left _)
    have mo : ¬Even m := fun he => ev (hnm ▸ he.mul_right _)
    have pv : 3 ≤ p := by
      have := hp.two_le
      have : p≠2 := by rintro e;rw [e] at po;exact po (by decide)
      omega
    have mv : 2 ≤ m := by
      have : m≠1 := by rintro rfl;rw [one_mul] at hnm;exact prime (hnm ▸ hp)
      by_contra! g
      rw [show m=0 by omega,zero_mul] at hnm
      omega
    obtain ⟨b,hb,hm,u,_⟩ := ih m (by nlinarith) mv
    rw [if_neg mo] at u
    obtain ⟨c,hc,v,hp'⟩ := oddprime p hp po
    have small : 2*(b*c) ≤ n := by
      nlinarith [Nat.mul_le_mul u v]
    simp only [if_neg ev]
    refine ⟨b*c,by positivity,?_,by omega,fun _ => small⟩
    rw [hnm,show 2*(m*p)*(b*c)=2*m*b*c*p by ring]
    by_cases h : p ∣ m
    · exact lift hp.pos (mult hm c) (dvd_trans h (mult hm c))
    apply (hp.coprime_iff_not_dvd.mpr h).symm.mul_dvd_of_dvd_of_dvd
    · exact mult (mult hm c) p
    rw [show 2*m*b*c*p=2*p*c*(m*b) by ring]
    exact mult hp' _

private lemma fixedPrime {n : ℕ} (hn : 2 ≤ n) (h : n ∣ U (n+1))
    (z : ∀ i, i < n → ¬n ∣ U (i+1)) : n.Prime := by
  have idx (d : ℕ) (u : n ∣ U d) : n+1 ∣ d := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      by_cases small : d ≤ n
      · cases d with
        | zero => exact dvd_zero _
        | succ i => exact (z i (by omega) u).elim
      obtain ⟨j,rfl⟩ : ∃ j,d=n+1+j := ⟨d-(n+1),by omega⟩
      refine dvd_add dvd_rfl (ih j (by omega) ((cross n (n+1) j).2 ?_))
      rw [← ZMod.natCast_eq_zero_iff] at h u
      rw [h,u,zero_mul,zero_mul]
  by_contra np
  obtain ⟨b,hb,v,_,s⟩ := bound n hn
  have w : n+1 ∣ 2*b := by
    have co : (n+1).Coprime n := by simp
    exact co.dvd_of_dvd_mul_left (by rw [show n*(2*b)=2*n*b by ring];exact idx _ v)
  specialize s np
  split at s
  · next e =>
    have c : (n+1).Coprime 2 := Nat.coprime_two_right.mpr (e.add_odd (by decide))
    exact (Nat.not_succ_le_self n) ((Nat.le_of_dvd hb (c.dvd_of_dvd_mul_left w)).trans s)
  exact (Nat.not_succ_le_self n) ((Nat.le_of_dvd (by omega : 0 < 2*b) w).trans s)

theorem OMA.solution : type_of% @OMA.S_oeis_a213894.main := by
  ext n
  change 2 ≤ n ∧ h n = n ↔ DividesAll n
  constructor
  · rintro ⟨hn,e⟩
    obtain ⟨u,v⟩ := rank n hn
    rw [e] at u v
    have hp := fixedPrime hn u v
    exact ⟨hp,(universal n).mp ((project hp u v).mp rfl)⟩
  rintro ⟨hp,w⟩
  obtain ⟨u,v⟩ := rank n hp.two_le
  exact ⟨hp.two_le,(project hp u v).mpr ((universal n).mpr w)⟩
