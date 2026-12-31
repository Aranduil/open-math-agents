import OMAStatements.S_oeis_a278743

-- Use saturation and scaling as in the previous proof, but count the
-- available two-digit terms directly at each crossing.
open OMA.S_oeis_a278743 Finset

private def D (B x i : ℕ) := x / B^i % B
private noncomputable def T (B k : ℕ) := (state B k).2
private lemma nextT (B k : ℕ) : T B (k+1)=T B k+c B (k+1) := rfl

section
variable {B : ℕ} (hb : 2 ≤ B)
include hb

private lemma nc (s x : ℕ) : NoCarry B s x ↔ ∀ i,D B s i+D B x i<B := by
  simp only [NoCarry,Nat.getD_digits _ _ hb,D]

private lemma boundD (x i : ℕ) : D B x i < B := Nat.mod_lt _ (by omega)

private lemma addQ {s x : ℕ} (h : NoCarry B s x) (i : ℕ) :
    (s+x)/B^i=s/B^i+x/B^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    simp only [pow_succ,← Nat.div_div_eq_div_mul]
    rw [ih,Nat.add_div (by omega : 0 < B),if_neg (show ¬B ≤ s/B^i%B+x/B^i%B from not_le.mpr ((nc hb _ _).mp h i)),add_zero]

private lemma addD {s x : ℕ} (h : NoCarry B s x) (i : ℕ) :
    D B (s+x) i=D B s i+D B x i := by
  rw [D,addQ hb h]
  exact Nat.add_mod_of_add_mod_lt ((nc hb _ _).mp h i)

private lemma unitD (r i : ℕ) : D B (B^r) i=if i=r then 1 else 0 := by
  unfold D
  rcases lt_trichotomy i r with h|rfl|h
  · obtain ⟨k,rfl⟩ : ∃ k,r=i+(k+1) := ⟨r-i-1,by omega⟩
    rw [pow_add,Nat.mul_div_cancel_left _ (by positivity)]
    simp [pow_succ]
  · rw [Nat.div_self (by positivity),Nat.mod_eq_of_lt (by omega),if_pos rfl]
  rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right hb h),if_neg h.ne']
  rfl

private lemma two (i j k : ℕ) (h : i ≠ j) :
    D B (B^i+B^j) k=(if k=i then 1 else 0)+(if k=j then 1 else 0) := by
  have e : NoCarry B (B^i) (B^j) := by
    rw [nc hb];intro n;rw [unitD hb,unitD hb];split_ifs <;> omega
  rw [addD hb e,unitD hb,unitD hb]

private lemma fresh {s r : ℕ} (h : s < B^r) : NoCarry B s (B^r) := by
  rw [nc hb]
  intro i
  rw [unitD hb]
  split
  next e => subst i;rw [D,Nat.div_eq_of_lt h];simp;omega
  simpa using boundD hb s i

private lemma greedy (k : ℕ) :
    c B k<c B (k+1) ∧ NoCarry B (T B k) (c B (k+1)) ∧
    ∀ x,c B k<x → NoCarry B (T B k) x → c B (k+1)≤x := by
  let s := {x | c B k<x ∧ NoCarry B (T B k) x}
  have h : s.Nonempty := by
    obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (max (c B k) (T B k)) hb
    exact ⟨B^r,(max_lt_iff.mp hr).1,fresh hb (max_lt_iff.mp hr).2⟩
  exact ⟨(Nat.sInf_mem h).1,(Nat.sInf_mem h).2,fun x a b => Nat.sInf_le (s:=s) ⟨a,b⟩⟩

private lemma cm : StrictMono (c B) := strictMono_nat_of_lt_succ fun k => (greedy hb k).1

private lemma stepD (k i : ℕ) :
    D B (T B (k+1)) i=D B (T B k) i+D B (c B (k+1)) i := by
  rw [nextT,addD hb (greedy hb k).2.1]

private lemma dm (i : ℕ) : Monotone fun k => D B (T B k) i :=
  monotone_nat_of_le_succ fun k => (stepD hb k i).symm ▸ Nat.le_add_right _ _

private lemma cross {x : ℕ} (hx : 0 < x) : ∃ k,c B k<x ∧ x≤c B (k+1) := by
  let s := {j | x ≤ c B j}
  have h : s.Nonempty := ⟨x,(cm hb).id_le x⟩
  have p : x ≤ c B (sInf s) := Nat.sInf_mem h
  cases e : sInf s with
  | zero => rw [e] at p;exact (hx.not_ge p).elim
  | succ k =>
    refine ⟨k,lt_of_not_ge fun a => ?_,by rwa [← e]⟩
    have := Nat.sInf_le (show k ∈ s from a)
    omega

private lemma crossing (r : ℕ) : ∃ k, c B (k+1)=B^r ∧ T B k < B^r := by
  obtain ⟨k,h,p⟩ := cross hb (by positivity : 0 < B^r)
  have l : T B k < B^r := by
    clear p
    induction k with
    | zero => change 0 < B^r;positivity
    | succ k ih =>
      have z := ih ((greedy hb k).1.trans h)
      rw [nextT,← Nat.div_eq_zero_iff_lt (by positivity),addQ hb (greedy hb k).2.1,
        Nat.div_eq_of_lt z,Nat.div_eq_of_lt h]
  exact ⟨k,p.antisymm' ((greedy hb k).2.2 _ h (fresh hb l)),l⟩

private noncomputable def K (r : ℕ) := Classical.choose (crossing hb r)
private lemma atK (r : ℕ) : c B (K hb r+1)=B^r ∧ T B (K hb r)<B^r :=
  Classical.choose_spec (crossing hb r)

private lemma km : StrictMono (K hb) := by
  intro i j h
  have e := Nat.pow_lt_pow_right hb h
  rw [← (atK hb i).1,← (atK hb j).1] at e
  exact Nat.lt_of_succ_lt_succ ((cm hb).lt_iff_lt.mp e)

private noncomputable def room (B k i : ℕ) := B-1-D B (T B k) i
private noncomputable def leftD (B i k : ℕ) := ∑ j ∈ range (i+1),room B k j

private lemma rm (i : ℕ) : Antitone (fun k => room B k i) :=
  fun _ _ h => Nat.sub_le_sub_left (dm hb i h) _

-- If digits i and j<i still have room, the term B^i+B^j must have
-- occurred. Otherwise it was an admissible choice when first skipped.
private lemma few (i : ℕ) (a : 0 < room B (K hb (i+1)) i) :
    leftD B i (K hb (i+1)) ≤ B*B+B := by
  let n := K hb (i+1)
  let s := (range i).filter (fun j => 0 < room B n j)
  have ex (j : s) : ∃ k,c B (k+1)=B^i+B^j.val := by
    obtain ⟨g,b⟩ := mem_filter.mp j.property
    have h := mem_range.mp g
    have u : B^i+B^j.val < B^(i+1) := by
      rw [pow_succ]
      have := Nat.pow_lt_pow_right hb h
      nlinarith [Nat.mul_le_mul_left (B^i) hb]
    obtain ⟨k,l,r⟩ := cross hb (by positivity : 0 < B^i+B^j.val)
    have w : k ≤ n := by
      have z : c B k < c B (n+1) := by change c B k<c B (K hb (i+1)+1);rw [(atK hb _).1];omega
      have := (cm hb).lt_iff_lt.mp z
      omega
    refine ⟨k,r.antisymm' ((greedy hb k).2.2 _ l ?_)⟩
    rw [nc hb]
    intro p
    rw [two hb _ _ _ h.ne']
    have d := boundD hb (T B k) p
    have y := (rm hb i w)
    have z := (rm hb j.val w)
    change 0 < room B n i at a
    dsimp only [room] at a b y z
    split_ifs <;> subst_vars <;> omega
  choose k he using ex
  let t : s → Fin B := fun j => ⟨D B (T B (k j)) i,boundD hb _ _⟩
  have inj : Function.Injective t := by
    have step (j l : s) (h : k j<k l) : (t j).val < (t l).val := by
      have g := mem_range.mp (mem_filter.mp j.property).1
      apply lt_of_lt_of_le _ (dm hb i h)
      change (t j).val < D B (T B (k j+1)) i
      rw [stepD hb,he,two hb _ _ _ g.ne',if_pos rfl]
      dsimp [t];omega
    intro j l e
    have w : k j=k l := by
      rcases lt_trichotomy (k j) (k l) with h|h|h
      · exact (ne_of_lt (step _ _ h) (congrArg Fin.val e)).elim
      · exact h
      exact (ne_of_lt (step _ _ h) (congrArg Fin.val e.symm)).elim
    have v := he j
    rw [w,he] at v
    exact Subtype.ext (Nat.pow_right_injective hb (Nat.add_left_cancel v).symm)
  have h : s.card ≤ B := by simpa using Fintype.card_le_of_injective _ inj
  have l (k j : ℕ) : room B k j ≤ B := by unfold room;omega
  change leftD B i n ≤ _
  rw [leftD,sum_range_succ]
  apply Nat.add_le_add _ (l _ _)
  calc
    _ = ∑ j ∈ s,room B n j := (sum_filter_of_ne fun _ _ h => Nat.pos_of_ne_zero h).symm
    _ ≤ ∑ _ ∈ s,B := sum_le_sum fun _ _ => l _ _
    _ ≤ _ := by simpa using Nat.mul_le_mul_right B h

omit hb in
private lemma suffix (p x b : ℕ) (h : ∀ i < p,D B x i+b=B*b) : B^p ∣ x+b := by
  induction p generalizing x with
  | zero => simp
  | succ p ih =>
    have d : x%B+b=B*b := by simpa [D] using h 0 (by omega)
    have z := ih (x/B) fun i hi => by
      simpa [D,Nat.div_div_eq_div_mul,pow_succ'] using h (i+1) (by omega)
    rw [pow_succ',show x+b=B*(x/B+b) by rw [Nat.mul_add];have := Nat.mod_add_div x B;omega]
    exact Nat.mul_dvd_mul_left _ z

-- Each new leading power must consume some room at or below a
-- surviving digit i. Its immediate successor is at most B^j+B^i.
private lemma spend {i j : ℕ} (h : i<j) (a : 0<room B (K hb (j+1)) i) :
    leftD B i (K hb (j+1)) < leftD B i (K hb j) := by
  let k := K hb j
  let l := K hb (j+1)
  have e : c B (k+1)=B^j := (atK hb j).1
  have z : D B (T B (k+1)) j=1 := by
    rw [stepD hb,e,unitD hb,if_pos rfl,D,Nat.div_eq_of_lt (atK hb j).2];simp
  have kl : k+1 ≤ l := km hb j.lt_succ_self
  have g : 0<room B (k+1) i := lt_of_lt_of_le a (rm hb i kl)
  have u : 0<room B (k+1) j := by
    by_contra f
    have w := stepD hb (K hb i) i
    rw [(atK hb _).1,unitD hb,if_pos rfl] at w
    have v : D B (T B (K hb i+1)) i ≤ D B (T B (k+1)) i :=
      dm hb i (by have : K hb i<k := km hb h;omega)
    unfold room at f g
    omega
  have b : c B (k+2) ≤ B^j+B^i := by
    apply (greedy hb (k+1)).2.2
    · rw [e];exact Nat.lt_add_of_pos_right (by positivity)
    rw [nc hb]
    intro p
    rw [two hb _ _ _ h.ne']
    have := boundD hb (T B (k+1)) p
    unfold room at g u
    split_ifs <;> subst_vars <;> omega
  have v : B^j < c B (k+2) := by rw [← e];exact (greedy hb _).1
  have m : k+2 ≤ l := by
    have e' : c B (k+2)<c B (l+1) := by
      rw [show c B (l+1)=B^(j+1) from (atK hb _).1,pow_succ]
      have := Nat.pow_lt_pow_right hb h
      nlinarith [Nat.mul_le_mul_left (B^j) hb]
    exact Nat.le_of_lt_succ ((cm hb).lt_iff_lt.mp e')
  have p : ∃ r,r < i+1 ∧ 0<D B (c B (k+2)) r := by
    by_contra! q
    have d : B^(i+1) ∣ c B (k+2) := by
      simpa using suffix (B:=B) (i+1) (c B (k+2)) 0 fun r hr => by simpa using q r hr
    have w := Nat.le_of_dvd (Nat.sub_pos_of_lt v) (Nat.dvd_sub d (pow_dvd_pow B h))
    have : B^i < B^(i+1) := Nat.pow_lt_pow_right hb i.lt_succ_self
    omega
  obtain ⟨r,l',hr⟩ := p
  apply sum_lt_sum (fun j _ => rm hb j (by omega : k ≤ l))
  refine ⟨r,mem_range.mpr l',lt_of_le_of_lt (rm hb r m) ?_⟩
  change room B (k+2) r < room B k r
  have y : D B (T B k) r ≤ D B (T B (k+1)) r := dm hb r (by omega)
  have w := stepD hb (k+1) r
  rw [show k+1+1=k+2 by rfl] at w
  have := boundD hb (T B (k+2)) r
  unfold room
  omega

private lemma sat (r : ℕ) :
    B^r ∣ T B (K hb (r+(B*B+B+1)))+1 := by
  let n := r+(B*B+B+1)
  apply suffix
  intro i hi
  change D B (T B (K hb n)) i+1=B*1
  have d := boundD hb (T B (K hb n)) i
  by_contra h
  have a (j : ℕ) (hj : j≤n) : 0 < room B (K hb j) i := by
    apply lt_of_lt_of_le _ (rm hb i ((km hb).monotone hj))
    change 0<room B (K hb n) i
    unfold room;omega
  have e (j : ℕ) (p : i+1≤j) (q : j≤n) :
      leftD B i (K hb j)+j ≤ B*B+B+(i+1) := by
    induction j,p using Nat.le_induction with
    | base => exact Nat.add_le_add_right (few hb i (a _ q)) _
    | succ j hj ih =>
      have := spend hb hj (a _ q)
      specialize ih (by omega)
      omega
  have := e n (by unfold n;omega) le_rfl
  unfold n at *
  omega

private lemma scaled {s t : ℕ} (r x : ℕ) (h : t+1=B^r*(s+1)) :
    NoCarry B t x ↔ ∃ y,x=B^r*y ∧ NoCarry B s y := by
  induction r generalizing t x with
  | zero =>
    simp only [pow_zero,one_mul] at *
    rw [Nat.add_right_cancel h];simp
  | succ r ih =>
    have g : t=B*(B^r*(s+1)-1)+(B-1) := by
      have : B ≤ B^(r+1)*(s+1) := by rw [pow_succ',mul_assoc];exact Nat.le_mul_of_pos_right _ (by positivity)
      rw [Nat.mul_sub,Nat.mul_one,← mul_assoc,← pow_succ']
      omega
    have p : t%B=B-1 := by rw [g,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
    have q : t/B+1=B^r*(s+1) := by
      rw [g,Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega)]
      have : 0<B^r*(s+1) := by positivity
      omega
    have l : NoCarry B t x ↔ x%B=0 ∧ NoCarry B (t/B) (x/B) := by
      have z (P : ℕ → Prop) : (∀ i,P i) ↔ P 0 ∧ ∀ i,P (i+1) :=
        ⟨fun e => ⟨e 0,fun i => e _⟩,fun e i => by cases i;exact e.1;apply e.2⟩
      rw [nc hb,nc hb,z]
      simp only [D,pow_zero,Nat.div_one,pow_succ',Nat.div_div_eq_div_mul,p]
      exact and_congr_left fun _ => by omega
    rw [l,ih _ q,pow_succ']
    constructor
    · rintro ⟨e,y,w,v⟩
      exact ⟨y,by rw [mul_assoc,← w];simpa [e] using (Nat.mod_add_div x B).symm,v⟩
    rintro ⟨y,rfl,w⟩
    rw [mul_assoc,Nat.mul_div_cancel_left _ (by omega)]
    exact ⟨by simp,y,rfl,w⟩

private lemma shift {r k l : ℕ} (e : c B l=B^r*c B k)
    (d : T B l+1=B^r*(T B k+1)) (m : ℕ) :
    c B (l+m)=B^r*c B (k+m) ∧ T B (l+m)+1=B^r*(T B (k+m)+1) := by
  induction m with
  | zero => exact ⟨e,d⟩
  | succ m ih =>
    have a : c B (l+m+1)=B^r*c B (k+m+1) := by
      apply le_antisymm
      · apply (greedy hb _).2.2
        · rw [ih.1];exact Nat.mul_lt_mul_of_pos_left (greedy hb _).1 (by positivity)
        exact (scaled hb _ _ ih.2).mpr ⟨_,rfl,(greedy hb _).2.1⟩
      obtain ⟨y,w,v⟩ := (scaled hb _ _ ih.2).mp (greedy hb (l+m)).2.1
      have g := (greedy hb (l+m)).1
      rw [ih.1,w] at g
      rw [w]
      exact Nat.mul_le_mul_left _ ((greedy hb _).2.2 y (Nat.lt_of_mul_lt_mul_left g) v)
    refine ⟨a,?_⟩
    rw [← add_assoc,← add_assoc k,nextT,nextT,a]
    rw [add_right_comm (T B (l+m)),ih.2,add_right_comm (T B (k+m)),← Nat.mul_add]

end

theorem OMA.solution : type_of% @OMA.S_oeis_a278743.main := by
  intro B hb
  let w := B*B+B+1
  let k (r : ℕ) := K hb (r+w)
  let u (r : ℕ) := (T B (k r)+1)/B^r
  have he (r : ℕ) : T B (k r)+1=B^r*u r := (Nat.mul_div_cancel' (sat hb r)).symm
  have hu (r : ℕ) : u r ≤ B^w := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < B^r)
    rw [← he,← pow_add]
    exact (atK hb _).2
  obtain ⟨r,s,h,g⟩ : ∃ r s,r<s ∧ u r=u s := by
    obtain ⟨r,s,h,g⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun r => (⟨u r,Nat.lt_succ_of_le (hu r)⟩ : Fin (B^w+1)))
    have e : u r=u s := congrArg Fin.val g
    rcases h.lt_or_gt with p|p
    · exact ⟨_,_,p,e⟩
    exact ⟨_,_,p,e.symm⟩
  have e (i : ℕ) : c B (k i+1)=B^(i+w) := (atK hb _).1
  have p : c B (k s+1)=B^(s-r)*c B (k r+1) := by
    rw [e,e,← pow_add,show s-r+(r+w)=s+w by omega]
  have q : T B (k s+1)+1=B^(s-r)*(T B (k r+1)+1) := by
    rw [nextT,nextT,p,add_right_comm (T B (k s)),add_right_comm (T B (k r)),he,he,
      Nat.mul_add,← mul_assoc,← pow_add,Nat.sub_add_cancel h.le,g]
  have b : k r < k s := km hb (by omega)
  apply Nat.sInf_mem (s:={l | IsScalingOrder B l})
  refine ⟨k s-k r,by omega,k r+1,s-r,by omega,?_⟩
  intro j hj
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hj.le
  rw [show k r+1+m+(k s-k r)=k s+1+m by omega,mul_comm]
  exact (shift hb p q m).1
