import OMAStatements.S_oeis_a264337

open OMA.S_oeis_a264337 Finset PowerSeries

-- The destination column determines the displacement, including the row
-- change. The two masks on a cut record the three possible diagonal
-- edges in each direction.
private abbrev Col := Fin 5
private abbrev Mask := Fin 3 → Bool
private abbrev Row := Col → Col
private abbrev State := Mask × Mask
private abbrev Cell (h : ℕ) := Fin h × Col
private abbrev Raw (h : ℕ) := (Fin (h+1) → State) × (Fin h → Row)
private def blank : State := (fun _ => false,fun _ => false)
private def lo (k : Fin 3) : Col := ⟨k,by omega⟩
private def hi (k : Fin 3) : Col := ⟨k.val+2,by omega⟩
private def low (u : Mask) (c : Col) := if h : c.val < 3 then u ⟨c,h⟩ else false
private def high (u : Mask) (c : Col) := if h : 2 ≤ c.val then u ⟨c.val-2,by omega⟩ else false
private def down (f : Row) : Mask := fun k => decide (f (lo k) = hi k)
private def up (f : Row) : Mask := fun k => decide (f (hi k) = lo k)

private lemma down_iff (f : Row) (c : Col) : low (down f) c ↔ c.val+2=(f c).val := by
  unfold low
  split
  · simp [down,lo,hi,Fin.ext_iff,eq_comm]
  · simp; omega

private lemma up_iff (f : Row) (c : Col) : high (up f) c ↔ (f c).val+2=c.val := by
  unfold high
  split
  next h =>
    have e : hi ⟨c.val-2,by omega⟩ = c := Fin.ext (Nat.sub_add_cancel h)
    simp [up,e,lo,Fin.ext_iff]
    omega
  · simp; omega

private def pick (s t : State) (c : Col) := univ.filter fun j : Col =>
  c.val ≤ j.val+2 ∧ j.val ≤ c.val+2 ∧
  (c.val+2=j.val ↔ low t.1 c) ∧ (j.val+2=c.val ↔ high s.2 c)

private lemma pick_iff (s t : State) (f : Row) :
    f ∈ Fintype.piFinset (pick s t) ↔
    (∀ c, c.val ≤ (f c).val+2 ∧ (f c).val ≤ c.val+2) ∧ down f = t.1 ∧ up f = s.2 := by
  simp only [Fintype.mem_piFinset,pick,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    refine ⟨fun c => ⟨(h c).1,(h c).2.1⟩,?_,?_⟩
    · funext k
      have e := (down_iff f (lo k)).trans (h (lo k)).2.2.1
      simpa [low,lo] using Bool.eq_iff_iff.mpr e
    funext k
    have e := (up_iff f (hi k)).trans (h (hi k)).2.2.2
    simpa [high,hi] using Bool.eq_iff_iff.mpr e
  rintro ⟨h,e,u⟩ c
  rw [← e,← u,down_iff,up_iff]
  exact ⟨(h c).1,(h c).2,Iff.rfl,Iff.rfl⟩

-- Each column j has exactly one incoming edge. Its source column c
-- also determines which of the three rows the edge comes from.
private def incoming (s t : State) (w : Row) (j : Col) := univ.filter fun c : Col =>
  (c.val+2=j.val ∧ low s.1 c) ∨ (j.val+2=c.val ∧ high t.2 c) ∨
  (w c = j ∧ c.val ≤ j.val+1 ∧ j.val ≤ c.val+1)

private def tiles (s t : State) :=
  (Fintype.piFinset (pick s t)).filter fun w => ∀ j,(incoming s t w j).card = 1

private def valid {h : ℕ} (s : State) (g : Raw h) :=
  g.1 0 = s ∧ g.1 (Fin.last h) = blank ∧
  ∀ i : Fin h, g.2 i ∈ tiles (g.1 i.castSucc) (g.1 i.succ)
private instance {h : ℕ} (s : State) : DecidablePred (@valid h s) := fun _ => by
  unfold valid
  infer_instance

private def aligned {h : ℕ} (g : Raw h) := ∀ i : Fin h,
  down (g.2 i) = (g.1 i.succ).1 ∧ up (g.2 i) = (g.1 i.castSucc).2

private def cuts {h : ℕ} (w : Fin h → Row) (i : Fin (h+1)) : State :=
  (if k : 0 < i.val then down (w ⟨i.val-1,by omega⟩) else blank.1,
   if k : i.val < h then up (w ⟨i.val,k⟩) else blank.2)

private lemma cuts_ok {h : ℕ} (w : Fin h → Row) : aligned (h := h) (cuts w,w) := by
  intro i
  simp [cuts]

private lemma recover {h : ℕ} (g : Raw h) (z : g.1 0 = blank) (e : g.1 (Fin.last h) = blank)
    (h : aligned g) : cuts g.2 = g.1 := by
  funext i
  apply Prod.ext
  · cases i using Fin.cases with
    | zero => simp [cuts,z]
    | succ j => exact (cuts_ok g.2 j).1.symm.trans (h j).1
  cases i using Fin.lastCases with
  | last => simp [cuts,e]
  | cast j => exact (cuts_ok g.2 j).2.symm.trans (h j).2

private lemma source {n : ℕ} (g : Raw (n+1)) (z : g.1 0 = blank)
    (e : g.1 (Fin.last (n+1)) = blank) (u : aligned g) (i : Fin (n+1)) (j c : Col) :
    c ∈ incoming (g.1 i.castSucc) (g.1 i.succ) (g.2 i) j ↔
      ∃ k, allowedStep (k,c) (i,j) ∧ g.2 k c = j := by
  have D (k : Fin (n+1)) (h : k.val+1=i.val) :
      low (g.1 i.castSucc).1 c ↔ c.val+2=(g.2 k c).val := by
    rw [show i.castSucc = k.succ from Fin.ext h.symm,← (u k).1,down_iff]
  have U (k : Fin (n+1)) (h : i.val+1=k.val) :
      high (g.1 i.succ).2 c ↔ (g.2 k c).val+2=c.val := by
    rw [show i.succ = k.castSucc from Fin.ext h,← (u k).2,up_iff]
  simp only [incoming,mem_filter,mem_univ,true_and,allowedStep]
  constructor
  · rintro (⟨d,b⟩|⟨d,b⟩|⟨v,h⟩)
    · have p : 0 < i.val := by
        by_contra! a
        rw [show i.castSucc=0 from Fin.ext (show i.val=0 by omega),z] at b
        simp [low,blank] at b
      let k : Fin (n+1) := ⟨i.val-1,by omega⟩
      have h : k.val+1=i.val := Nat.sub_add_cancel p
      rw [D k h] at b
      exact ⟨k,by omega,Fin.ext (by omega)⟩
    · have p : i.val+1 < n+1 := by
        by_contra! a
        rw [show i.succ=Fin.last (n+1) by ext; simp; omega,e] at b
        simp [high,blank] at b
      let k : Fin (n+1) := ⟨i.val+1,p⟩
      have h : i.val+1=k.val := rfl
      rw [U k h] at b
      exact ⟨k,by omega,Fin.ext (by omega)⟩
    exact ⟨i,by omega,v⟩
  rintro ⟨k,h,rfl⟩
  rcases lt_trichotomy k i with a|rfl|a
  · exact Or.inl ⟨by omega,(D k (by omega)).mpr (by omega)⟩
  · exact Or.inr (Or.inr ⟨rfl,by omega⟩)
  exact Or.inr (Or.inl ⟨by omega,(U k (by omega)).mpr (by omega)⟩)

private lemma determined {n : ℕ} {p q r : Cell (n+1)}
    (u : allowedStep p q) (v : allowedStep p r) (e : q.2 = r.2) : q = r := by
  simp only [allowedStep] at u v
  rw [e] at u
  exact Prod.ext (Fin.ext (by omega)) e

private def layout {n : ℕ} (σ : Equiv.Perm (Cell (n+1))) (i : Fin (n+1)) (c : Col) :=
  (σ (i,c)).2

private lemma layout_ok {n : ℕ} (σ : Equiv.Perm (Cell (n+1)))
    (ok : ∀ p, allowedStep p (σ p)) :
    valid blank (cuts (layout σ),layout σ) := by
  let w := layout σ
  have z : cuts w 0 = blank := by
    have m : up (w 0) = blank.2 := by
      funext k
      have t := ok (0,hi k)
      simp only [allowedStep,Fin.val_zero,hi] at t
      simp [up,w,layout,blank,lo,hi,Fin.ext_iff]
      omega
    simpa [cuts,blank] using congrArg (fun v => (blank.1,v)) m
  have e : cuts w (Fin.last (n+1)) = blank := by
    have m : down (w (Fin.last n)) = blank.1 := by
      funext k
      have t := ok (Fin.last n,lo k)
      simp only [allowedStep,Fin.val_last,lo] at t
      simp [down,w,layout,blank,lo,hi,Fin.ext_iff]
      omega
    simpa [cuts,blank,Fin.last] using congrArg (fun v => (v,blank.2)) m
  refine ⟨z,e,fun i => mem_filter.mpr ⟨(pick_iff _ _ _).mpr ⟨?_,cuts_ok w i⟩,?_⟩⟩
  · intro c
    have t := ok (i,c)
    simp only [layout,allowedStep] at t ⊢
    omega
  intro j
  apply card_eq_one.mpr
  refine ⟨(σ.symm (i,j)).2,?_⟩
  ext c
  rw [source (cuts w,w) z e (cuts_ok w),mem_singleton]
  constructor
  · rintro ⟨k,h,u⟩
    have a := determined (ok (k,c)) h u
    rw [← a,Equiv.symm_apply_apply]
  rintro rfl
  have x := ok (σ.symm (i,j))
  rw [Equiv.apply_symm_apply] at x
  exact ⟨(σ.symm (i,j)).1,x,congrArg Prod.snd (σ.apply_symm_apply (i,j))⟩

private def V (h : ℕ) (s : State) := (univ.filter (@valid h s)).card

private lemma countPerm (n : ℕ) : a n = V (n+1) blank := by
  rw [a,Fintype.card_subtype,V]
  apply card_bij (fun σ _ => (cuts (layout σ),layout σ))
  · exact fun σ h => mem_filter.mpr ⟨mem_univ _,layout_ok σ (mem_filter.mp h).2⟩
  · intro σ hs τ ht e
    ext p : 1
    exact determined ((mem_filter.mp hs).2 p) ((mem_filter.mp ht).2 p)
      (congrFun (congrFun (congrArg Prod.snd e) p.1) p.2)
  intro g hg
  obtain ⟨z,e,v⟩ := (mem_filter.mp hg).2
  have u : aligned g := fun i => ((pick_iff _ _ _).mp (mem_filter.mp (v i)).1).2
  have cover (q : Cell (n+1)) : ∃ p,allowedStep p q ∧ g.2 p.1 p.2 = q.2 := by
    obtain ⟨i,j⟩ := q
    obtain ⟨c,h⟩ := card_eq_one.mp ((mem_filter.mp (v i)).2 j)
    obtain ⟨k,b,d⟩ := (source g z e u i j c).mp (by rw [h]; simp)
    exact ⟨(k,c),b,d⟩
  choose f hf ht using cover
  have hinj : Function.Injective f := by
    intro p q l
    have hp := hf p
    rw [l] at hp
    apply determined hp (hf q)
    simpa [l] using (ht p).symm.trans (by rw [l]; exact ht q)
  let τ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  have r (p) : f (τ.symm p) = p := τ.apply_symm_apply p
  have t (p) := hf (τ.symm p)
  have d : layout τ.symm = g.2 := by
    funext i c
    exact ((congrArg (fun p => g.2 p.1 p.2) (r (i,c))).symm.trans (ht _)).symm
  refine ⟨τ.symm,mem_filter.mpr ⟨mem_univ _,fun p => ?_⟩,?_⟩
  · simpa only [r] using t p
  rw [d,recover g z e u]

private lemma stepV (n : ℕ) (s : State) :
    V (n+1) s = ∑ t : State, (tiles s t).card * V n t := by
  let tail (g : Raw (n+1)) : Raw n :=
    ((fun i => g.1 i.succ),(fun i => g.2 i.succ))
  have peel (g : Raw (n+1)) (t : State) :
      valid s g ∧ g.1 (Fin.succ 0) = t ↔
      g.1 0 = s ∧ g.2 0 ∈ tiles s t ∧ valid t (tail g) := by
    simp only [valid,tail,Fin.forall_fin_succ,Fin.castSucc_zero,Fin.succ_last,Fin.succ_castSucc]
    grind
  rw [V,card_eq_sum_card_fiberwise (f := fun g => g.1 (Fin.succ 0)) (t := univ) (by simp)]
  refine sum_congr rfl fun t _ => ?_
  rw [V,← card_product]
  apply card_bij (fun g _ => (g.2 0,tail g))
  · intro g h
    simp only [mem_filter,mem_univ,true_and,peel,mem_product] at h ⊢
    exact h.2
  · intro g hg k hk e
    simp only [mem_filter,mem_univ,true_and,peel] at hg hk
    simp only [Prod.mk.injEq,tail] at e
    apply Prod.ext <;> ext i : 1 <;> cases i using Fin.cases
    · exact hg.1.trans hk.1.symm
    · exact congrFun e.2.1 _
    · exact e.1
    · exact congrFun e.2.2 _
  rintro ⟨w,⟨b,r⟩⟩ h
  simp only [mem_product,mem_filter,mem_univ,true_and] at h
  refine ⟨(Fin.cons s b,Fin.cons w r),?_,?_⟩
  · simp only [mem_filter,mem_univ,true_and,peel]
    simpa [tail] using h
  simp [tail]

private lemma vZero (s : State) : V 0 s = if s=blank then 1 else 0 := by
  rw [V,card_filter,Fintype.sum_prod_type,← (Equiv.funUnique (Fin 1) State).symm.sum_comp]
  simp [valid,Fin.last,ite_and]

private def val3 (u : Mask) := (u 0).toNat+2*(u 1).toNat+4*(u 2).toNat
private def idx (s : State) := 8*val3 s.1+val3 s.2

private def v1 (s : State) := (#[
  8,0,0,0,0,0,0,0,0,4,2,0,2,0,0,0,
  0,2,3,0,3,0,0,0,0,0,0,2,0,2,0,0,
  0,2,3,0,5,0,0,0,0,0,0,2,0,2,2,0,
  0,0,0,0,0,2,3,0,0,0,0,0,0,0,0,2] : Array ℕ)[idx s]!
private def v2 (s : State) := (#[
  181,0,0,0,0,0,0,0,0,58,29,0,29,0,0,0,
  0,29,76,0,76,0,0,0,0,0,0,29,0,29,0,0,
  0,29,76,0,105,0,0,0,0,0,0,29,0,29,29,0,
  0,0,0,0,0,29,76,0,0,0,0,0,0,0,0,29] : Array ℕ)[idx s]!

private def advance (s : State) (f : State → ℕ) :=
  ∑ t : State, if f t = 0 then 0 else (tiles s t).card * f t

private lemma nextV (n : ℕ) (s : State) : V (n+1) s = advance s (V n) := by
  rw [stepV,advance]
  exact sum_congr rfl fun t _ => by split <;> simp_all

set_option maxRecDepth 8000 in
set_option maxHeartbeats 25000000 in
private lemma test1 : ∀ s, (tiles s blank).card = v1 s := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 35000000 in
private lemma test2 : ∀ s, advance s v1 = v2 s := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 35000000 in
private lemma test3 : ∀ s, advance s v2 = 19*v2 s+16*v1 s := by decide +kernel

private lemma numbers : a 0 = 8 ∧ a 1 = 181 ∧ ∀ n, a (n+2) = 19*a (n+1)+16*a n := by
  have e : V 1 = v1 := by
    funext s
    rw [stepV 0,← test1]
    simp [vZero]
  have d : V 2 = v2 := by
    funext s
    rw [nextV 1,e,test2]
  have r (n : ℕ) (s : State) : V (n+3) s = 19*V (n+2) s + 16*V (n+1) s := by
    induction n generalizing s with
    | zero => rw [nextV 2,d,e,test3]
    | succ n ih =>
      rw [stepV (n+3),stepV (n+2),stepV (n+1),mul_sum,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun t _ => by rw [ih t]; ring
  simp only [countPerm,e,d]
  exact ⟨by decide,by decide,fun n => r n blank⟩

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a264337.main := by
  obtain ⟨h0,h1,recA⟩ := numbers
  refine ⟨?_,?_,?_⟩
  · intro n h
    obtain ⟨k,rfl⟩ : ∃ k,n=k+2 := ⟨n-2,by omega⟩
    simpa using recA k
  · have h2 : a 2 = 3567 := by simpa [h0,h1] using recA 0
    generalize a = f at h1 h2 recA ⊢
    ring_nf
    ext (_|_|_|n) <;>
      simp [h1,h2,coeff_X,coeff_X_pow,coeff_mul_X_pow',-eq_intCast,← map_ofNat C]
    have b := recA (n+1)
    zify at b
    grind
  intro n hn
  clear hn
  have sq := Real.sq_sqrt (show 0 ≤ (17:ℝ) by norm_num)
  have nz : Real.sqrt 17 ≠ 0 := by simp
  induction n using Nat.twoStepInduction with
  | zero => rw [h0]; norm_num; field_simp; ring
  | one => rw [h1]; norm_num; field_simp; ring
  | more n ih ih' =>
    rw [recA,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,ih,ih']
    simp only [zpow_neg,zpow_natCast,pow_add]
    norm_num
    clear h0 h1 recA ih ih'
    field_simp
    grind
