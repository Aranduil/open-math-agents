import OMAStatements.S_oeis_a162024

open OMA.S_oeis_a162024 Finset PowerSeries

private def V {k : ℕ} (r : Fin k → Fin 2) :=
  ∑ j : Fin k,(r j).val*2^(k-1-j.val)
private lemma firstV {k : ℕ} (r : Fin (k+1) → Fin 2) :
    V r=(r 0).val*2^k+V (fun i : Fin k => r i.succ) := by
  rw [V,Fin.sum_univ_succ]
  simp only [Fin.val_zero,Nat.add_sub_cancel,Nat.sub_zero,Fin.val_succ,V]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  congr 2;omega
private lemma capV {k : ℕ} (r : Fin k → Fin 2) : V r < 2^k := by
  induction k with
  | zero => simp [V]
  | succ k ih =>
    rw [firstV,pow_succ]
    have := ih (fun i : Fin k => r i.succ)
    rcases (by omega : (r 0).val=0 ∨ (r 0).val=1) with e|e <;> rw [e] <;> simp <;> omega

private abbrev I (n : ℕ) := Fin (n+3)
private abbrev L (n : ℕ) : I n := Fin.last (n+2)
private abbrev M (n : ℕ) := I n → I n → Fin 2
variable {n : ℕ}
private def mid (i : I n) := 0 < i.val ∧ i.val < n+2
private def flat (r : I n → Fin 2) := ∀ i,mid i → (r i).val=0

-- A row with blank interior has tail value 0 or 1. Every other tail
-- is at least 2. Comparisons always involve a row of the first kind.
private lemma tailV (r : I n → Fin 2) :
    let t := V (fun i : Fin (n+2) => r i.succ)
    (flat r → t=(r (L n)).val) ∧ (¬flat r → 2≤ t) := by
  constructor
  · intro h
    dsimp [V]
    rw [sum_eq_single (Fin.last (n+1))]
    · simp [L]
    · intro i _ g
      have : i.val ≠ n+1 := fun e => g (Fin.ext e)
      rw [h i.succ (by simp [mid];omega),zero_mul]
    simp
  intro h
  unfold flat at h
  push Not at h
  obtain ⟨i,⟨a,b⟩,w⟩ := h
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (show i≠0 from fun e => a.ne' (congrArg Fin.val e))
  apply le_trans _ (single_le_sum (f:=fun k : Fin (n+2) => (r k.succ).val*2^(n+2-1-k.val))
    (fun _ _ => Nat.zero_le _) (mem_univ j))
  rw [show (r j.succ).val=1 by omega,one_mul]
  exact Nat.le_self_pow (by simp at b;omega) _

private lemma cmpV (r s : I n → Fin 2) (h : flat r ∨ flat s) :
    V r≤V s ↔ (r 0).val<(s 0).val ∨
      (r 0).val=(s 0).val ∧ flat r ∧ (¬flat s ∨ (r (L n)).val≤(s (L n)).val) := by
  have g := tailV r
  have e := tailV s
  have d := capV (fun i : Fin (n+2) => r i.succ)
  have f := capV (fun i : Fin (n+2) => s i.succ)
  rw [firstV r,firstV s]
  rcases (by omega : (r 0).val=0 ∨ (r 0).val=1) with x|x <;>
    rcases (by omega : (s 0).val=0 ∨ (s 0).val=1) with y|y <;>
    simp only [x,y,zero_mul,one_mul,zero_add] <;> grind

private def sparse (A : M n) := ∀ i,mid i → flat (A i)
private def headC (A : M n) (c : ℕ) :=
  (A 0 0).val=0 ∧ (∀ i,mid i → (A i 0).val=c) ∧ c≤(A (L n) 0).val
private def edge (A : M n) (c p : ℕ) := ∀ i : I n,i.val< n+2 →
    (A i 0).val=(if i.val=0 then 0 else c) ∧
    (A i (L n)).val=(if i.val < c ∨ p≤ i.val then 1 else 0)

private lemma sp {A : M n} (h : Good A) : sparse A := by
  rintro i ⟨a,b⟩ j ⟨c,d⟩
  rw [h.2.2 i j a b c d];rfl
private lemma trG {A : M n} (h : Good A) : Good (flip A) :=
  ⟨h.2.1,h.1,fun i j a b c d => h.2.2 j i c d a b⟩

private lemma heads {A : M n} (h : Good A) : ∃ c,headC A c ∧ headC (flip A) c := by
  have r (U : M n) (a : Good U) (i : I n) (b : mid i) :=
    (cmpV _ _ (Or.inr (sp a i b))).mp (show V (U 0) ≤ V (U i) from a.1 (Fin.zero_le i))
  have e (i j : I n) (a : mid i) (b : mid j) :
      (A 0 0).val=0 ∧ (A i 0).val=(A 0 j).val := by
    have u := r A h i a
    have v := r (flip A) (trG h) j b
    have f : flat (A 0) → (A 0 j).val=0 := fun g => g _ b
    have g : flat (flip A 0) → (A i 0).val=0 := fun p => p _ a
    simp only [flip] at v g
    grind
  let t : I n := ⟨1,by omega⟩
  have ht : mid t := by simp [mid,t]
  have b (U : M n) (a : Good U) : (U t 0).val ≤ (U (L n) 0).val := by
    have := (cmpV _ _ (Or.inl (sp a t ht))).mp
      (show V (U t)≤V (U (L n)) from a.1 (Fin.le_last _))
    grind
  obtain ⟨x,y⟩ := e t t ht ht
  exact ⟨_,⟨x,fun i a => (e i t a ht).2,y.symm.le.trans (b A h)⟩,
    ⟨x,fun j a => (e t j ht a).2.symm.trans y,b _ (trG h)⟩⟩

private lemma border {A : M n} {c : ℕ} (h : Good A) (a : headC A c) (b : headC (flip A) c) :
    ∃ p,c≤ p ∧ p≤ n+2 ∧ edge A c p := by
  have lo (i : I n) (t : i.val< n+2) :
      (A i 0).val=if i.val=0 then 0 else c := by
    split
    next e => rw [show i=0 from Fin.ext e];exact a.1
    exact a.2.1 i (by unfold mid;omega)
  have cb : c<2 := a.2.2.trans_lt (A (L n) 0).isLt
  have eq (i : I n) (t : i.val< n+2) (v : c≤ i.val) :
      (A i 0).val=c ∧ flat (A i) := by
    rw [lo _ t]
    by_cases w : i.val=0
    · rw [show i=0 from Fin.ext w]
      refine ⟨by simp;omega,fun j hj => ?_⟩
      exact (b.2.1 j hj).trans (by omega)
    exact ⟨by simp [w],sp h _ (by unfold mid;omega)⟩
  let s := {m | m=n+2 ∨ ∃ i : I n,m=i.val ∧ c≤ m ∧ (A i (L n)).val=1}
  have u : n+2 ∈ s := Or.inl rfl
  have g := Nat.sInf_mem (Set.nonempty_of_mem u)
  refine ⟨sInf s,?_,Nat.sInf_le u,fun i t => ⟨lo i t,?_⟩⟩
  · rcases g with q|⟨j,_,v,_⟩ <;> omega
  split
  next d =>
    rcases d with d|d
    · have : c ≤ (A 0 (L n)).val := b.2.2
      rw [show i=0 from Fin.ext (by change i.val=0;omega)]
      omega
    rcases g with q|⟨j,v,w,z⟩
    · omega
    obtain ⟨f,g⟩ := eq j (by omega) (by omega)
    obtain ⟨k,l⟩ := eq i t (by omega)
    have := (cmpV _ _ (Or.inl g)).mp
      (show V (A j) ≤ V (A i) from h.1 (Fin.le_def.mpr (by omega)))
    grind
  next d =>
    by_contra q
    have := Nat.sInf_le (show i.val ∈ s from Or.inr ⟨i,rfl,by omega,by omega⟩)
    omega

private def build (n c b p q : ℕ) : M n := fun i j =>
  if i.val=n+2 then
    if j.val=n+2 then (if b=1 then 1 else 0) else if j.val < c ∨ q≤ j.val then 1 else 0
  else if j.val=n+2 then (if i.val < c ∨ p≤ i.val then 1 else 0)
  else if c=1 ∧ (i.val=0 ↔ j.val≠0) then 1 else 0

private lemma dataB {c b p q : ℕ} (hc : c<2) (hb : b<2) :
    let A := build n c b p q
    sparse A ∧ (A (L n) (L n)).val=b ∧ edge A c p ∧ edge (flip A) c q := by
  dsimp only [build,sparse,edge,flat,mid,flip,L,Fin.val_last]
  refine ⟨?_,?_,?_,?_⟩
  · rintro i ⟨x,y⟩ j ⟨u,v⟩
    simp [y.ne,v.ne,x.ne',u.ne']
  · split_ifs <;> simp <;> omega
  all_goals intro i h; simp [h.ne];split_ifs <;> simp_all <;> omega

private lemma canon {A : M n} {c p q : ℕ} (s : sparse A)
    (a : edge A c p) (b : edge (flip A) c q) :
    A=build n c (A (L n) (L n)).val p q := by
  funext i j
  apply Fin.ext
  have t : c<2 := by
    have h := (a ⟨1,by omega⟩ (by simp)).1
    simp at h;omega
  have u (i : I n) (h : i.val≠n+2) : i.val< n+2 := by have := i.isLt;omega
  unfold build
  by_cases x : i.val=n+2
  · have w : i=L n := Fin.ext x
    by_cases y : j.val=n+2
    · rw [show j=L n from Fin.ext y,w];simp [L];split <;> simp <;> omega
    rw [w]
    have := (b j (u j y)).2
    simp only [flip] at this
    simp [L,y] at *
    split_ifs at * <;> simp_all
  by_cases y : j.val=n+2
  · rw [show j=L n from Fin.ext y]
    have := (a i (u i x)).2
    simp [L,x] at *
    split_ifs at * <;> simp_all
  have e := (a i (u _ x)).1
  have f := (b j (u _ y)).1
  simp only [flip] at f
  by_cases k : i.val=0
  · rw [show i=0 from Fin.ext k];simp [y] at *;split_ifs at * <;> simp_all;omega
  by_cases l : j.val=0
  · rw [show j=0 from Fin.ext l];simp [x,k] at *;split <;> simp_all;omega
  simp [x,y,k,s i ⟨by omega,u i x⟩ j ⟨by omega,u j y⟩,l]

private lemma ordered {A : M n} {c p q : ℕ} (s : sparse A)
    (a : edge A c p) (b : edge (flip A) c q) (d : c<2) (u : q≤ n+2) :
    Monotone (rowVal A) ↔ (p< n+2 → q< n+2 ∨ (A (L n) (L n)).val=1) := by
  let t : I n := ⟨n+1,by omega⟩
  have ht : mid t := by simp [mid,t]
  have r (i : I n) (h : mid i) := a i h.2
  have v (j : I n) (h : mid j) := b j h.2
  simp only [flip] at v
  have z : flat (A 0) ↔ c=0 := by
    constructor
    · intro e;have := (v t ht).1;have := e t ht;unfold mid at ht;grind
    · rintro rfl i h;have := (v i h).1;grind
  have w : flat (A (L n)) ↔ q=n+2 := by
    constructor
    · intro e;have := (v t ht).2;have := e t ht;unfold t at *;grind
    · rintro rfl i h;have := (v i h).2;unfold mid at h;grind
  have m := (b 0 (by simp)).2
  have o := a 0 (by simp)
  simp only [flip,Fin.val_zero] at m o
  constructor
  · intro h
    have f := s t ht
    have e := (cmpV _ _ (Or.inl f)).mp (show V (A t)≤V (A (L n)) from h (Fin.le_last _))
    have k := r t ht
    have td : t.val=n+1 := rfl
    grind
  rw [Fin.monotone_iff_le_succ]
  intro h i
  by_cases x : i.val=0
  · have y : mid i.succ := by simp [mid,x]
    have f := s i.succ y
    have k := r i.succ y
    have e : i.castSucc=(0:I n) := Fin.ext x
    rw [e]
    apply (cmpV _ _ (Or.inr f)).mpr
    simp only [Fin.val_succ,x] at k
    grind
  have y : mid i.castSucc := ⟨Nat.pos_of_ne_zero x,i.isLt⟩
  have f := s i.castSucc y
  have k := r i.castSucc y
  apply (cmpV _ _ (Or.inl f)).mpr
  by_cases l : i.succ=L n
  · rw [l]
    unfold mid at y;grind
  have b' : mid i.succ := by
    have : i.succ.val ≠ n+2 := fun e => l (Fin.ext e)
    exact ⟨Nat.succ_pos _,Nat.lt_of_le_of_ne (Nat.succ_le_of_lt i.isLt) this⟩
  have j := r i.succ b'
  simp only [Fin.val_castSucc,Fin.val_succ] at k j
  grind

private lemma uniq {A : M n} {c p d q : ℕ}
    (a : edge A c p) (b : edge A d q) (x : c≤ p) (y : d≤ q)
    (u : p≤ n+2) (v : q≤ n+2) : c=d ∧ p=q := by
  have e (i : ℕ) (h : i< n+2) := (a ⟨i,by omega⟩ h).2.symm.trans (b ⟨i,by omega⟩ h).2
  have f := (a ⟨1,by omega⟩ (by simp)).1.symm.trans (b ⟨1,by omega⟩ (by simp)).1
  simp only at e f
  have k : c=d := by simpa using f
  refine ⟨k,?_⟩
  rcases lt_trichotomy p q with h|h|h
  · specialize e p (by omega);split_ifs at e <;> omega
  · exact h
  specialize e q (by omega);split_ifs at e <;> omega

private def S (n : ℕ) : Finset (Σ _ : ℕ × ℕ,ℕ × ℕ) :=
  (range 2 ×ˢ range 2).sigma fun u => if u.2=1 then
    Icc u.1 (n+2) ×ˢ Icc u.1 (n+2)
    else insert (n+2,n+2) (Ico u.1 (n+2) ×ˢ Ico u.1 (n+2))

private lemma memS (c b p q : ℕ) :
    ⟨(c,b),(p,q)⟩ ∈ S n ↔ c<2 ∧ b<2 ∧ c≤ p ∧ p≤ n+2 ∧ c≤ q ∧ q≤ n+2 ∧
      (p< n+2 → q< n+2 ∨ b=1) ∧ (q< n+2 → p< n+2 ∨ b=1) := by
  simp only [S,mem_sigma,mem_product,mem_range]
  split <;> simp <;> omega

private lemma validB {c b p q : ℕ} (hc : c<2) (hb : b<2)
    (hp : p≤ n+2) (hq : q≤ n+2) :
    Good (build n c b p q) ↔
      (p< n+2 → q< n+2 ∨ b=1) ∧ (q< n+2 → p< n+2 ∨ b=1) := by
  obtain ⟨s,e,a,g⟩ := dataB (n:=n) (p:=p) (q:=q) hc hb
  let A := build n c b p q
  have t : sparse (flip A) := fun i x j y => s j y i x
  have z := ordered s a g hc hq
  have w := ordered t g a hc hp
  change Monotone (colVal A) ↔ (q< n+2 → p< n+2 ∨ (A (L n) (L n)).val=1) at w
  rw [Good,z,w,e]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,
    fun i j x y u v => Fin.ext (s i ⟨x,y⟩ j ⟨u,v⟩)⟩⟩

private lemma total (n : ℕ) : a (n+3)=4*(n+2)^2+4 := by
  classical
  let F (z : Σ _ : ℕ × ℕ,ℕ × ℕ) := build n z.1.1 z.1.2 z.2.1 z.2.2
  have eq (A : M n) : A ∈ (S n).image F ↔ Good A := by
    rw [mem_image]
    constructor
    · rintro ⟨⟨⟨c,b⟩,p,q⟩,h,rfl⟩
      obtain ⟨hc,hb,_,x,_,y,g⟩ := (memS _ _ _ _).mp h
      exact (validB hc hb x y).mpr g
    intro h
    obtain ⟨c,u,v⟩ := heads h
    obtain ⟨p,x,l,f⟩ := border h u v
    obtain ⟨q,y,k,g⟩ := border (trG h) v u
    have hc := u.2.2.trans_lt (A (L n) 0).isLt
    have e := canon (sp h) f g
    refine ⟨⟨(c,_),(p,q)⟩,?_,e.symm⟩
    exact (memS _ _ _ _).mpr ⟨hc,Fin.isLt _,x,l,y,k,
      (validB hc (Fin.isLt _) l k).mp (e ▸ h)⟩
  have inj : Set.InjOn F (S n) := by
    rintro ⟨⟨c,b⟩,p,q⟩ h ⟨⟨d,k⟩,r,s⟩ g w
    obtain ⟨hc,hb,x,l,y,t,_⟩ := (memS _ _ _ _).mp h
    obtain ⟨hd,hk,u,z,v,f,_⟩ := (memS _ _ _ _).mp g
    have a := dataB (n:=n) (p:=p) (q:=q) hc hb
    have e := dataB (n:=n) (p:=r) (q:=s) hd hk
    change build n c b p q = build n d k r s at w
    dsimp only at a e
    rw [w] at a
    obtain ⟨rfl,rfl⟩ := uniq a.2.2.1 e.2.2.1 x u l z
    obtain ⟨_,rfl⟩ := uniq a.2.2.2 e.2.2.2 y v t f
    have := a.2.1.symm.trans e.2.1
    rw [this]
  rw [a,Fintype.card_of_subtype _ eq,card_image_of_injOn inj,S,card_sigma,sum_product]
  simp only [sum_range_succ,sum_range_zero,zero_add,show ¬0=1 by omega,if_true,if_false]
  rw [card_insert_of_notMem (by simp),card_insert_of_notMem (by simp)]
  simp [card_product,Nat.card_Icc,Nat.card_Ico]
  ring

private lemma two : a 2=7 := by
  classical
  let s := univ.filter fun A : Fin 2 → Fin 2 → Fin 2 => rowVal A 0 ≤ rowVal A 1 ∧ colVal A 0 ≤ colVal A 1
  have h (A) : A ∈ s ↔ Good A := by
    simp [s,Good,Fin.monotone_iff_le_succ,Fin.forall_fin_two]
  unfold a
  rw [Fintype.card_of_subtype _ h]
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a162024.main := by
  constructor
  · ring_nf
    ext n
    by_cases s : n≤5
    · interval_cases n <;> simp [← map_ofNat C,two,show a 3=20 by exact total 0,
        show a 4=40 by exact total 1,show a 5=68 by exact total 2,
        coeff_X_pow,coeff_mul_X_pow'] <;> norm_num
    obtain ⟨k,rfl⟩ : ∃ k,n=k+6 := ⟨n-6,by omega⟩
    simp (disch:=omega) [Nat.add_sub_assoc,← map_ofNat C,coeff_X_pow,coeff_mul_X_pow']
    rw [total (k+3),total (k+2),total (k+1),total k]
    push_cast
    ring
  intro n h
  obtain ⟨k,rfl⟩ : ∃ k,n=k+3 := ⟨n-3,by omega⟩
  rw [total]
  push_cast
  ring
