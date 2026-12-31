import OMAStatements.S_oeis_a159225

-- Source: https://oeis.org/A159225
-- Credit: @darylmartis

open OMA.S_oeis_a159225 PowerSeries Finset
noncomputable section
open scoped Classical

private abbrev I (k : ℕ) := Fin (k+2)
private abbrev J (k : ℕ) := Fin (k+1)
private abbrev B (k : ℕ) := I k → I k → Bool
private abbrev Xs (k : ℕ) := I k → I k → Fin 6
private abbrev Box (k : ℕ) := Bool × B k × B k

private def wt (a b c d : Bool) := a.toNat + b.toNat + (c.toNat + d.toNat)
private def rootTotal (a b c d : Fin 6) := a.val^2 + b.val^2 + c.val^2 + d.val^2
private def one {k : ℕ} (u : B k) := ∀ i j : J k,
  wt (u i.castSucc j.castSucc) (u i.castSucc j.succ) (u i.succ j.castSucc) (u i.succ j.succ) = 1
private def apart {k : ℕ} (u v : B k) := ∀ i j, u i j = true → v i j = false
private def layers (k : ℕ) : Finset (B k) := univ.filter one
private def pairs {k : ℕ} (s : Finset (B k)) := (s ×ˢ s).filter fun u => apart u.1 u.2
private def packs (k : ℕ) : Finset (Box k) :=
  ({false} ×ˢ (layers k ×ˢ layers k)) ∪ ({true} ×ˢ pairs (layers k))
variable {k : ℕ}

private lemma memP (t : Bool) (u v : B k) :
    (t,u,v) ∈ packs k ↔ one u ∧ one v ∧ (t = true → apart u v) := by
  cases t <;> simp [packs,layers,pairs,and_assoc]

-- The root multisets are 0005, 0034 and 1224. Each is equivalent
-- to two marks in the block, possibly coincident in the first family.
private def aMark (x : Fin 6) := x == 1 || x == 3 || x == 5
private def bMark (x : Fin 6) := x == 4 || x == 5
private def tag (x y : Fin 6) := x == 1 || x == 2 || y == 1 || y == 2
private def w (t a b : Bool) : Fin 6 :=
  if t then (if a then 1 else if b then 4 else 2)
  else (if a then (if b then 5 else 3) else if b then 4 else 0)
private def put (p : Box k) : Xs k := fun i j => w p.1 (p.2.1 i j) (p.2.2 i j)
private def readB (x : Xs k) : Box k :=
  (tag (x 0 0) (x 0 1),fun i j => aMark (x i j),fun i j => bMark (x i j))

private lemma writeOK (t : Bool) (u v : B k) (h : (t,u,v) ∈ packs k) :
    (∀ i j : J k, rootTotal (put (t,u,v) i.castSucc j.castSucc) (put (t,u,v) i.castSucc j.succ)
      (put (t,u,v) i.succ j.castSucc) (put (t,u,v) i.succ j.succ) = 25) ∧
    readB (put (t,u,v)) = (t,u,v) := by
  obtain ⟨f,g,r⟩ := (memP t u v).mp h
  have m (i j) (a : t = true) := r a i j
  constructor
  · have e : ∀ t a b c d a' b' c' d', wt a b c d = 1 → wt a' b' c' d' = 1 →
        (t = true → a = true → a' = false) → (t = true → b = true → b' = false) →
        (t = true → c = true → c' = false) → (t = true → d = true → d' = false) →
        rootTotal (w t a a') (w t b b') (w t c c') (w t d d') = 25 := by decide +kernel
    exact fun i j => e t _ _ _ _ _ _ _ _ (f i j) (g i j) (m _ _) (m _ _) (m _ _) (m _ _)
  have l : ∀ t a b, (t = true → a = true → b = false) →
      aMark (w t a b) = a ∧ bMark (w t a b) = b := by decide +kernel
  have s : ∀ t x y a b c d, wt a b c d = 1 → tag (w t x a) (w t y b) = t := by decide +kernel
  exact Prod.ext (s t _ _ _ _ _ _ (g 0 0)) (Prod.ext
    (funext fun i => funext fun j => (l _ _ _ (m i j)).1)
    (funext fun i => funext fun j => (l _ _ _ (m i j)).2))

-- Neighboring blocks share an edge, and any edge determines
-- the family. Thus one tag suffices on the entire board.
private lemma tile (a b c d : Fin 6) (h : rootTotal a b c d = 25) :
    tag a b = tag c d ∧ tag a b = tag a c ∧ tag a b = tag b d ∧
    wt (aMark a) (aMark b) (aMark c) (aMark d) = 1 ∧
    wt (bMark a) (bMark b) (bMark c) (bMark d) = 1 := by
  revert a b c d; decide +kernel

private lemma cover (i : I k) : ∃ a : J k, i=a.castSucc ∨ i=a.succ := by
  by_cases h : i.val < k+1
  · exact ⟨⟨i,h⟩,.inl (Fin.ext rfl)⟩
  exact ⟨Fin.last k,.inr (Fin.ext (by simp;omega))⟩

private abbrev goodCell (t : Bool) (x : Fin 6) :=
  w t (aMark x) (bMark x) = x ∧ (t = true → aMark x = true → bMark x = false)

private lemma readOK (x : ValidArray k) :
    readB x.val ∈ packs k ∧ put (readB x.val) = x.val := by
  let y := x.val
  let t := tag (y 0 0) (y 0 1)
  have h (i j) := tile _ _ _ _ (x.property i j)
  have edge (i : I k) (j : J k) : tag (y i j.castSucc) (y i j.succ) = t := by
    induction i using Fin.induction with
    | zero =>
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih =>
        exact (h 0 j.succ).2.1.trans ((h 0 j.castSucc).2.2.1.symm.trans ih)
    | succ i ih => exact (h i j).1.symm.trans ih
  have block : ∀ a b c d, rootTotal a b c d = 25 →
      goodCell (tag a b) a ∧ goodCell (tag a b) b ∧ goodCell (tag a b) c ∧ goodCell (tag a b) d := by
    decide +kernel
  have localB (i j) : goodCell t (y i j) := by
    obtain ⟨m,e⟩ := cover i
    obtain ⟨l,f⟩ := cover j
    rw [← edge m.castSucc l]
    have h := block _ _ _ _ (x.property m l)
    rcases e with rfl|rfl <;> rcases f with rfl|rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    exact h.2.2.2
  exact ⟨(memP _ _ _).mpr ⟨fun i j => (h i j).2.2.2.1,fun i j => (h i j).2.2.2.2,
    fun e i j => (localB i j).2 e⟩,funext fun i => funext fun j => (localB i j).1⟩

private lemma splitB (k : ℕ) :
    Nat.card (ValidArray k) = (layers k).card^2 + (pairs (layers k)).card := by
  let f : ↥(packs k) → ValidArray k := fun p =>
    ⟨put p.val,(writeOK _ _ _ p.property).1⟩
  have h : Function.Bijective f :=
    ⟨fun p q e => Subtype.ext (((writeOK _ _ _ p.property).2.symm.trans
      (congrArg readB (congrArg Subtype.val e))).trans (writeOK _ _ _ q.property).2),
      fun x => ⟨⟨_,(readOK x).1⟩,Subtype.ext (readOK x).2⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f h),Nat.card_eq_fintype_card,Fintype.card_coe,packs,
    card_union_of_disjoint (by simp [disjoint_left])]
  simp [pow_two]

-- For each neighboring column pair, rows containing a mark
-- alternate. If that choice ever changes, the common column is
-- empty, which forces the transposed choices all to agree.
private def par {n : ℕ} (i : Fin n) := decide (i.val%2=0)
private lemma turn {n : ℕ} (i : Fin n) : par i.succ = !par i.castSucc := by
  apply Bool.eq_iff_iff.mpr
  simp [par]
  omega

private def stripe (p : Bool) (u : B k) :=
  ∀ i j, u i j = ((par i == p) && (par j == u i 0))
private def tr (u : B k) : B k := fun i j => u j i
private def cnt (u : B k) (i : I k) (j : J k) :=
  (u i j.castSucc).toNat + (u i j.succ).toNat
private def phase (u : B k) (j : J k) := cnt u 0 j == 1

private lemma runs (u : B k) (p : Bool) :
    stripe p u ↔ ∀ i j, cnt u i j = (par i == p).toNat := by
  constructor
  · intro h i j
    have e : ∀ a b c : Bool,
        (a && (b == c)).toNat + (a && ((!b) == c)).toNat = a.toNat := by decide
    rw [cnt,h i j.castSucc,h i j.succ,turn]
    exact e _ _ _
  intro h i j
  induction j using Fin.induction with
  | zero =>
    have e : ∀ a b c : Bool, a.toNat + b.toNat = c.toNat → a = (c && (true == a)) := by decide
    exact e _ _ _ (h i 0)
  | succ j ih =>
    have e : ∀ a b x y z : Bool, a.toNat + b.toNat = x.toNat →
        a = (x && (y == z)) → b = (x && ((!y) == z)) := by decide
    rw [turn]
    exact e _ _ _ _ _ (h i j) ih

private lemma stripeOne {u : B k} {p} (h : stripe p u) : one u := by
  intro i j
  change cnt u i.castSucc j + cnt u i.succ j = 1
  rw [(runs _ _).mp h,(runs _ _).mp h,turn]
  cases par i.castSucc <;> cases p <;> rfl

private lemma swapOne {u : B k} (h : one u) : one (tr u) := by
  intro i j
  have v := h j i
  unfold wt at v
  unfold wt tr
  omega

private lemma alternates {u : B k} (h : one u) (i : I k) (j : J k) :
    cnt u i j = (par i == phase u j).toNat := by
  have eq (r : J k) : cnt u r.castSucc j + cnt u r.succ j = 1 := h r j
  induction i using Fin.induction with
  | zero =>
    have e : cnt u 0 j + cnt u (Fin.succ 0) j = 1 := eq 0
    have b : cnt u 0 j = 0 ∨ cnt u 0 j = 1 := by omega
    rcases b with b|b <;> rw [phase,b] <;> rfl
  | succ i ih =>
    have a := eq i
    rw [ih] at a
    rw [turn]
    generalize par i.castSucc = x, phase u j = y at a ⊢
    cases x <;> cases y <;> simp only [Bool.toNat] at a ⊢ <;> simp_all

private lemma classify {u : B k} (h : one u) :
    (∃ p, stripe p u) ∨ (∃ p, stripe p (tr u)) := by
  by_cases a : ∀ j, phase u j = phase u 0
  · exact .inl ⟨_,(runs _ _).mpr fun i j => by rw [alternates h,a j]⟩
  have e : ∃ j : Fin k,phase u j.castSucc ≠ phase u j.succ := by
    by_contra! b
    apply a
    intro j
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih => exact (b j).symm.trans ih
  obtain ⟨j,d⟩ := e
  let c := j.castSucc.succ
  have empty (i) : u i c = false := by
    have x := alternates h i j.castSucc
    have y := alternates h i j.succ
    have z : ∀ a b r : Bool, a ≠ b → (r == a).toNat = 0 ∨ (r == b).toNat = 0 := by decide
    have w := z _ _ (par i) d
    have eq : j.succ.castSucc = c := rfl
    unfold cnt at x y
    rw [eq] at y
    by_contra! hi
    have t : (u i c).toNat = 1 := by simp [hi]
    unfold c at *
    omega
  have f (l : J k) : phase (tr u) l = !par c := by
    have e := alternates (swapOne h) c l
    have q : cnt (tr u) c l = 0 := by simp [cnt,tr,empty]
    rw [q] at e
    revert e
    cases par c <;> cases phase (tr u) l <;> decide
  exact .inr ⟨_,(runs _ _).mpr fun i l => by rw [alternates (swapOne h),f]⟩

-- In each active row choose one of the two column parities.
private def weave (p : Bool) (a : I k → Bool) : B k :=
  fun i j => (par i == p) && (par j == a i)
private def fixedRows (k : ℕ) (p : Bool) : Finset (B k) := univ.filter (stripe p)
private def rows (k : ℕ) := fixedRows k true ∪ fixedRows k false
private lemma rowMem (u : B k) : u ∈ rows k ↔ ∃ p, stripe p u := by
  simp [rows,fixedRows,or_comm]

private def repI (k : ℕ) (p : Bool) : I k := if p then 0 else 1
private lemma rep (p : Bool) : par (repI k p) = p := by
  cases p <;> simp [repI,par]

private lemma woven (p : Bool) (a : I k → Bool) : stripe p (weave p a) := by
  intro i j
  simp only [weave,show par (0 : I k) = true from rfl]
  cases par i <;> cases p <;> cases a i <;> rfl

private lemma atMark {u : B k} {p} (h : stripe p u) (i j) :
    u i j = true ↔ par i=p ∧ par j=u i 0 := by
  rw [h i j]
  simp

private lemma uniquePhase (k : ℕ) : Disjoint (fixedRows k true) (fixedRows k false) := by
  simp only [disjoint_left,fixedRows,mem_filter,mem_univ,true_and]
  intro u h g
  have a := (runs u _).mp h 0 0
  have b := (runs u _).mp g 0 0
  exact absurd (a.symm.trans b) (by simp [par])

private def numRows (k : ℕ) (p : Bool) := (k+2+p.toNat)/2
private lemma countPar (k : ℕ) (p : Bool) :
    (univ.filter (fun i : I k => par i=p)).card = numRows k p := by
  suffices (univ.filter (fun i : I k => par i=p)).card = (range (numRows k p)).card by simpa
  refine card_bij (fun i _ => i.val/2) ?_ ?_ ?_
  · intro i h
    cases p <;> simp [par,numRows] at * <;> omega
  · intro i hi j hj e
    apply Fin.ext
    cases p <;> simp [par] at * <;> omega
  intro j hj
  cases p
  · simp [numRows] at hj
    refine ⟨⟨2*j+1,by omega⟩,?_,by simp;omega⟩
    simp [par]
  simp [numRows] at hj
  refine ⟨⟨2*j,by omega⟩,?_,by simp⟩
  simp [par]

private lemma sizeFixed (k : ℕ) (p : Bool) : (fixedRows k p).card = 2^numRows k p := by
  let S : Finset (I k → Bool) := Fintype.piFinset fun i => if par i=p then univ else {false}
  have size : S.card = 2^numRows k p := by
    unfold S
    rw [Fintype.card_piFinset]
    simp only [apply_ite card,card_univ,Fintype.card_bool,card_singleton]
    rw [prod_ite]
    simp [countPar]
  rw [← size]
  symm
  refine card_bij (fun a _ => weave p a) (fun a _ => mem_filter.mpr ⟨mem_univ _,woven _ _⟩) ?_ ?_
  · intro a ha b hb e
    funext i
    have g := congrFun (congrFun e i) 0
    have x := Fintype.mem_piFinset.mp ha i
    have y := Fintype.mem_piFinset.mp hb i
    by_cases w : par i=p
    · simpa [weave,w,show par (0 : I k) = true from rfl] using g
    simp [w] at x y
    exact x.trans y.symm
  intro u h
  have g := (mem_filter.mp h).2
  refine ⟨fun i => u i 0,Fintype.mem_piFinset.mpr fun i => ?_,funext fun i => funext fun j => (g i j).symm⟩
  by_cases w : par i=p
  · simp [w]
  rw [g i 0]
  simp [w]

-- With the same active rows, all choices must be opposite.
-- With opposite active rows, the second layer is unrestricted.
private lemma mate {u v : B k} {p : Bool} (h : stripe p u) (g : stripe p v) :
    apart u v ↔ v = weave p (fun i => !u i 0) := by
  constructor
  · intro d
    funext i j
    rw [g i j,weave]
    by_cases e : par i=p
    · have a := d i (repI k (u i 0)) ((atMark h _ _).mpr ⟨e,rep _⟩)
      have t : v i 0 ≠ u i 0 := by
        intro w
        have b := (atMark g _ _).mpr ⟨e,(rep (k:=k) _).trans w.symm⟩
        simp [a] at b
      have y : v i 0 = !u i 0 := Bool.eq_not_of_ne t
      rw [y]
    rw [beq_eq_false_iff_ne.mpr e]
    rfl
  rintro rfl i j a
  obtain ⟨e,w⟩ := (atMark h i j).mp a
  simp [weave,e,w]

private lemma options (p q : Bool) (u : B k) (hu : u ∈ fixedRows k p) :
    (∑ v ∈ fixedRows k q, if apart u v then 1 else 0) =
      if p=q then 1 else (fixedRows k q).card := by
  have h := (mem_filter.mp hu).2
  by_cases e : p=q
  · subst q
    let y := weave p fun i => !u i 0
    have hy : y ∈ fixedRows k p := mem_filter.mpr ⟨mem_univ _,woven _ _⟩
    rw [if_pos rfl,sum_eq_single_of_mem y hy]
    · exact if_pos ((mate h (woven _ _)).mpr rfl)
    exact fun v hv w => if_neg (fun a => w ((mate h (mem_filter.mp hv).2).mp a))
  rw [if_neg e]
  have a (v : B k) (hv : v ∈ fixedRows k q) : apart u v := by
    intro i j hx
    by_contra! hy
    exact e (((atMark h i j).mp hx).1.symm.trans
      ((atMark (mem_filter.mp hv).2 i j).mp (by simpa using hy)).1)
  simp [sum_congr (s₁:=fixedRows k q) rfl (fun v hv => if_pos (a v hv) (t:=1) (e:=0))]

private def S (k : ℕ) := 2^((k+3)/2) + 2^((k+2)/2)
private lemma rowCounts (k : ℕ) :
    (rows k).card = S k ∧ (pairs (rows k)).card = S k + 2*2^(k+2) := by
  have h (p : Bool) : (∑ u ∈ fixedRows k p,∑ v ∈ rows k, if apart u v then 1 else 0) =
      (fixedRows k p).card * (1 + (fixedRows k (!p)).card) := by
    rw [← Nat.nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun u hu => ?_
    rw [rows,sum_union (uniquePhase k),options p true u hu,options p false u hu]
    cases p <;> simp [add_comm]
  constructor
  · rw [rows,card_union_of_disjoint (uniquePhase k),sizeFixed,sizeFixed]
    rfl
  unfold rows at h
  rw [pairs,card_filter,sum_product,rows,sum_union (uniquePhase k),h,h]
  have w : 2^((k+3)/2)*2^((k+2)/2) = 2^(k+2) := by rw [← pow_add,show (k+3)/2+(k+2)/2=k+2 by omega]
  rw [← w]
  simp [sizeFixed,numRows,S]
  ring

private def cols (k : ℕ) := (rows k).image tr
private lemma trMem (u : B k) : u ∈ cols k ↔ tr u ∈ rows k := by
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact hv
  exact fun h => mem_image.mpr ⟨_,h,rfl⟩

private lemma layerUnion (k : ℕ) : layers k = rows k ∪ cols k := by
  ext u
  simp only [layers,mem_filter,mem_univ,true_and,mem_union,trMem,rowMem]
  exact ⟨classify,fun h => h.elim (fun ⟨_,e⟩ => stripeOne e)
    (fun ⟨_,e⟩ => swapOne (stripeOne e))⟩

-- The intersection consists of the four fixed parity grids.
private def rect (k : ℕ) (z : Bool × Bool) : B k := weave z.1 fun _ => z.2
private lemma rectMem (z : Bool × Bool) (i j : I k) :
    rect k z i j = true ↔ (par i,par j) = z := by
  cases z
  simp [rect,weave]
private lemma rectTr (k : ℕ) (z : Bool × Bool) : tr (rect k z) = rect k z.swap := by
  funext i j
  exact Bool.and_comm _ _
private lemma rectRow (k : ℕ) (z : Bool × Bool) : rect k z ∈ rows k :=
  (rowMem _).mpr ⟨_,woven _ _⟩
private lemma constGrid {p q : Bool} {u : B k} (h : stripe p u)
    (a : ∀ i, par i=p → u i 0=q) : u = rect k (p,q) := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  rw [atMark h,rectMem,Prod.mk.injEq]
  by_cases e : par i=p
  · rw [a _ e]
  simp [e]

private lemma grids (k : ℕ) : rows k ∩ cols k = univ.image (rect k) := by
  ext u
  rw [mem_inter,trMem,mem_image]
  constructor
  · rintro ⟨f,g⟩
    obtain ⟨p,h⟩ := (rowMem u).mp f
    obtain ⟨q,w⟩ := (rowMem _).mp g
    refine ⟨(p,q),mem_univ _,(constGrid h fun i e => ?_).symm⟩
    have m := (atMark h i (repI k (u i 0))).mpr ⟨e,rep _⟩
    exact (rep (k:=k) _).symm.trans ((atMark w _ _).mp m).1
  rintro ⟨z,_,rfl⟩
  rw [rectTr]
  exact ⟨rectRow _ _,rectRow _ _⟩

private lemma countGrid (k : ℕ) :
    (rows k ∩ cols k).card = 4 ∧ (pairs (rows k ∩ cols k)).card = 12 := by
  have v (z : Bool × Bool) : rect k z (repI k z.1) (repI k z.2) = true :=
    (rectMem _ _ _).mpr (by rw [rep,rep])
  have size : (rows k ∩ cols k).card = 4 := by
    rw [grids,card_image_of_injOn]
    · simp
    intro x _ y _ e
    have h := v x
    rw [e,rectMem,rep,rep] at h
    exact h
  have d : pairs (rows k ∩ cols k) = (rows k ∩ cols k).offDiag := by
    ext ⟨u,w⟩
    simp only [pairs,mem_filter,mem_product,mem_offDiag]
    by_cases hu : u ∈ rows k ∩ cols k
    · by_cases hw : w ∈ rows k ∩ cols k
      · simp only [hu,hw,true_and]
        rw [grids] at hu hw
        obtain ⟨x,_,rfl⟩ := mem_image.mp hu
        obtain ⟨y,_,rfl⟩ := mem_image.mp hw
        constructor
        · intro a e
          have := a _ _ (v x)
          rw [← e,v] at this
          contradiction
        intro a i j e
        by_contra! h
        have b := (rectMem _ _ _).mp (show rect k y i j = true by simpa using h)
        exact a (congrArg (rect k) (((rectMem _ _ _).mp e).symm.trans b))
      simp [hw]
    simp [hu]
  exact ⟨size,by rw [d,offDiag_card,size]⟩

private lemma opposite {u v : B k} (h : apart u v) : apart v u := by
  intro i j a
  by_contra! b
  have := h i j (by simpa using b)
  simp [a] at this

-- For disjoint stripes of different orientations at least one layer
-- is a grid. Otherwise they meet at a marked intersection.
private lemma mixed {u v : B k} (a : u ∈ rows k) (b : v ∈ cols k) (d : apart u v) :
    v ∈ rows k ∨ u ∈ cols k := by
  obtain ⟨p,h⟩ := (rowMem u).mp a
  obtain ⟨q,g⟩ := (rowMem _).mp ((trMem _).mp b)
  by_cases m : ∃ i, par i=p ∧ u i 0=q
  · obtain ⟨i,hi,eq⟩ := m
    have z : tr v = rect k (q,!p) := by
      apply constGrid g
      intro j hj
      apply Bool.eq_not_of_ne
      intro w
      have t := d i j ((atMark h _ _).mpr ⟨hi,hj.trans eq.symm⟩)
      exact absurd ((atMark g j i).mpr ⟨hj,hi.trans w.symm⟩) (by simp [tr,t])
    have r := congrArg tr z
    rw [rectTr] at r
    left
    change tr (tr v) ∈ rows k
    rw [r]
    exact rectRow _ _
  right
  have z : u = rect k (p,!q) := constGrid h fun i hi =>
    Bool.eq_not_of_ne fun e => m ⟨i,hi,e⟩
  rw [trMem,z,rectTr]
  exact rectRow _ _

private lemma pairUnion (k : ℕ) : pairs (layers k) = pairs (rows k) ∪ pairs (cols k) := by
  ext ⟨u,v⟩
  simp only [pairs,mem_filter,mem_product,mem_union,layerUnion]
  constructor
  · rintro ⟨⟨a|a,b|b⟩,d⟩
    · exact .inl ⟨⟨a,b⟩,d⟩
    · rcases mixed a b d with h|h
      · exact .inl ⟨⟨a,h⟩,d⟩
      exact .inr ⟨⟨h,b⟩,d⟩
    · rcases mixed b a (opposite d) with h|h
      · exact .inl ⟨⟨h,b⟩,d⟩
      exact .inr ⟨⟨a,h⟩,d⟩
    exact .inr ⟨⟨a,b⟩,d⟩
  rintro (⟨⟨a,b⟩,d⟩|⟨⟨a,b⟩,d⟩)
  · exact ⟨⟨.inl a,.inl b⟩,d⟩
  exact ⟨⟨.inr a,.inr b⟩,d⟩

private lemma counts (k : ℕ) : (layers k).card + 4 = 2*S k ∧
    (pairs (layers k)).card + 12 = 2*(S k + 2*2^(k+2)) := by
  obtain ⟨a,b⟩ := rowCounts k
  obtain ⟨c,d⟩ := countGrid k
  have u : (cols k).card = (rows k).card :=
    card_image_of_injOn (fun _ _ _ _ h => congrArg tr h)
  have v : (pairs (cols k)).card = (pairs (rows k)).card := by
    refine card_bij' (fun p _ => (tr p.1,tr p.2)) (fun p _ => (tr p.1,tr p.2))
      ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · rintro ⟨x,y⟩ h
      simp only [pairs,mem_filter,mem_product,trMem] at h ⊢
      exact ⟨h.1,fun i j => h.2 j i⟩
    rintro ⟨x,y⟩ h
    simp only [pairs,mem_filter,mem_product,trMem] at h ⊢
    exact ⟨h.1,fun i j => h.2 j i⟩
  have e : pairs (rows k ∩ cols k) = pairs (rows k) ∩ pairs (cols k) := by
    ext
    simp only [pairs,mem_filter,mem_product,mem_inter]
    tauto
  rw [e] at d
  rw [pairUnion,layerUnion]
  have h := card_union_add_card_inter (rows k) (cols k)
  have g := card_union_add_card_inter (pairs (rows k)) (pairs (cols k))
  omega

private def r (k : ℕ) : ℚ := 2^((k+3)/2) + 2^((k+2)/2)
private lemma coeffs (k : ℕ) :
    quarterCount k = ((2*r k-4)^2 + 2*(r k + 2*2^(k+2)) - 12)/4 := by
  have u : ((layers k).card:ℚ) + 4 = 2*r k := by unfold r;exact_mod_cast (counts k).1
  have v : ((pairs (layers k)).card:ℚ) + 12 = 2*(r k + 2*2^(k+2)) := by
    unfold r;exact_mod_cast (counts k).2
  rw [quarterCount,splitB]
  push_cast
  rw [show ((layers k).card:ℚ) = 2*r k - 4 by linarith]
  linear_combination v/4

-- After cancelling the offset, the recurrence follows separately
-- on the two parities by expanding the powers of two.
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a159225.main := by
  rw [mul_assoc]
  congr 1
  ring_nf
  ext n
  by_cases h : n ≤ 4
  · interval_cases n <;> simp [coeffs,r,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow'] <;> norm_num
  obtain ⟨m,rfl|rfl⟩ : ∃ m,n=2*m+5 ∨ n=2*m+6 := ⟨(n-5)/2,by omega⟩
  all_goals
    simp (disch := omega) [coeffs,r,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',
      Nat.add_sub_assoc,Nat.add_assoc,Nat.mul_add_div (by decide : 2>0),pow_add,pow_mul]
    ring
end
