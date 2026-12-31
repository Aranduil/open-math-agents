import OMAStatements.S_oeis_a270166

-- Combine @marcusbuffett's local transition proof (A270165) with
-- @connoranderson's square counts (A270166).
open OMA.S_oeis_a270166 PowerSeries Finset

def nxt (code : ℕ) (g : ℤ → ℤ → Bool) : ℤ → ℤ → Bool := fun i j =>
  code.testBit ((g i j).toNat + 2 * ((g (i + 1) j).toNat + (g (i - 1) j).toNat +
    (g i (j + 1)).toNat + (g i (j - 1)).toNat))

/-- The square `[-k, k]²`. -/
abbrev Bx (k : ℤ) (x y : ℤ) : Prop := (-k ≤ x ∧ x ≤ k) ∧ -k ≤ y ∧ y ≤ k

/-- Stage `2m` (for `m ≥ 4`): the even cells of the square `[-m, m]²` except the origin. -/
def FE (m : ℕ) (x y : ℤ) : Bool := decide (Bx m x y ∧ (x + y) % 2 = 0 ∧ ¬(x = 0 ∧ y = 0))

/-- Stage `2m+1` (for `m ≥ 4`): every cell is ON except the odd cells of the square `[-(m-1), m-1]²`
outside `[-1, 1]²` and the odd cells of the frame `[-(m+1), m+1]² \ [-m, m]²`. -/
def FO (m : ℕ) (x y : ℤ) : Bool :=
  decide (¬((x + y) % 2 = 1 ∧ ((Bx ((m : ℤ) - 1) x y ∧ ¬Bx 1 x y) ∨ (Bx ((m : ℤ) + 1) x y ∧ ¬Bx m x y))))

-- Compress the two long straight portions of each axis, preserving
-- parity and the positions of the centre and the three relevant frames.
private def scale (m : ℕ) := if m < 6 then m else 6+m%2

private def same (h k x u : ℤ) : Prop :=
  x%2 = u%2 ∧ (x=0 ↔ u=0) ∧ (-1 ≤ x ∧ x ≤ 1 ↔ -1 ≤ u ∧ u ≤ 1) ∧
  (-h+1 ≤ x ∧ x ≤ h-1 ↔ -k+1 ≤ u ∧ u ≤ k-1) ∧
  (-h ≤ x ∧ x ≤ h ↔ -k ≤ u ∧ u ≤ k) ∧
  (-h-1 ≤ x ∧ x ≤ h+1 ↔ -k-1 ≤ u ∧ u ≤ k+1)

set_option maxHeartbeats 1200000 in
private lemma clip (m : ℕ) (x : ℤ) :
    ∃ u ∈ Icc (-11:ℤ) 11, ∀ d : ℤ, -1 ≤ d → d ≤ 1 → same m (scale m) (x+d) (u+d) := by
  have a : scale m ≤ 7 := by unfold scale; split <;> omega
  have b : scale m % 2 = m%2 := by unfold scale; split <;> omega
  have c : scale m = m ∨ (6 ≤ m ∧ 6 ≤ scale m) := by unfold scale; split <;> omega
  by_cases l : x < -(m:ℤ)-2
  · refine ⟨-(x%2)-10,mem_Icc.mpr (by omega),?_⟩
    intro d hd hd'; unfold same; omega
  by_cases r : (m:ℤ)+2 < x
  · refine ⟨10+x%2,mem_Icc.mpr (by omega),?_⟩
    intro d hd hd'; unfold same; omega
  by_cases e : scale m = m
  · exact ⟨x,mem_Icc.mpr (by omega),by simp [same,e]⟩
  have : 6 ≤ m ∧ 6 ≤ scale m := c.resolve_left e
  by_cases l' : x ≤ -(m:ℤ)+2
  · refine ⟨x+m-scale m,mem_Icc.mpr (by omega),?_⟩
    intro d hd hd'; unfold same; omega
  by_cases r' : (m:ℤ)-2 ≤ x
  · refine ⟨x-m+scale m,mem_Icc.mpr (by omega),?_⟩
    intro d hd hd'; unfold same; omega
  by_cases e' : -2 ≤ x ∧ x ≤ 2
  · refine ⟨x,mem_Icc.mpr (by omega),?_⟩
    intro d hd hd'; unfold same; omega
  refine ⟨4-x%2,mem_Icc.mpr (by omega),?_⟩
  intro d hd hd'; unfold same; omega

private lemma transfer {m k : ℕ} {x y u v : ℤ} (a : same m k x u) (b : same m k y v) :
    FE m x y = FE k u v ∧ FO m x y = FO k u v ∧ FE (m+1) x y = FE (k+1) u v := by
  have e : (x+y)%2=(u+v)%2 := by have := a.1; have := b.1; omega
  have s : Bx 1 x y ↔ Bx 1 u v := and_congr a.2.2.1 b.2.2.1
  have f : Bx ((m:ℤ)-1) x y ↔ Bx ((k:ℤ)-1) u v := by
    simp only [Bx,neg_sub,show ∀ z : ℤ, 1-z= -z+1 by intro z; omega]
    exact and_congr a.2.2.2.1 b.2.2.2.1
  have g : Bx m x y ↔ Bx k u v := and_congr a.2.2.2.2.1 b.2.2.2.2.1
  have h : Bx ((m:ℤ)+1) x y ↔ Bx ((k:ℤ)+1) u v := by
    simp only [Bx,show ∀ z : ℤ, -(z+1)= -z-1 by intro z; omega]
    exact and_congr a.2.2.2.2.2 b.2.2.2.2.2
  simp only [FE,FO,Nat.cast_add,Nat.cast_one,decide_eq_decide,e,a.2.1,b.2.1,s,f,g,h,iff_self,and_self]

set_option maxHeartbeats 2500000 in
private lemma transitions (m : ℕ) (hm : 4 ≤ m) (x y : ℤ) :
    nxt 107 (FE m) x y = FO m x y ∧ nxt 107 (FO m) x y = FE (m+1) x y := by
  have table : ∀ j ∈ Icc 4 7, ∀ a ∈ Icc (-11:ℤ) 11, ∀ b ∈ Icc (-11:ℤ) 11,
      nxt 107 (FE j) a b = FO j a b ∧ nxt 107 (FO j) a b = FE (j+1) a b := by decide +kernel
  obtain ⟨u,hu,hx⟩ := clip m x
  obtain ⟨v,hv,hy⟩ := clip m y
  have hx0 := hx 0 (by decide) (by decide)
  have hy0 := hy 0 (by decide) (by decide)
  simp only [add_zero] at hx0 hy0
  have t := transfer hx0 hy0
  have l := transfer (hx (-1) (by decide) (by decide)) hy0
  have r := transfer (hx 1 (by decide) (by decide)) hy0
  have d := transfer hx0 (hy (-1) (by decide) (by decide))
  have u' := transfer hx0 (hy 1 (by decide) (by decide))
  simp only [nxt,sub_eq_add_neg,t.1,t.2.1,t.2.2,l.1,l.2.1,r.1,r.2.1,d.1,d.2.1,u'.1,u'.2.1]
  exact table (scale m) (mem_Icc.mpr (by unfold scale; split <;> omega)) u hu v hv

-- Encode the quadrant of each of the nine initial states, with the
-- exterior alternating. The next lemma checks every local transition.
private def frame (t : ℕ) (x y : ℤ) : Bool :=
  if x.natAbs ≤ 4 ∧ y.natAbs ≤ 4 then
    (0x1555554abbabb8144403fabfee001444fffbbf8000107ffffba000001 : ℕ).testBit
      (25*t+5*x.natAbs+y.natAbs)
  else decide (t%2=1)

set_option maxHeartbeats 1800000 in
private lemma start (t : ℕ) (h : t ≤ 8) : cell 107 t = frame t := by
  induction t with
  | zero =>
    funext x y
    by_cases hc : x.natAbs ≤ 4 ∧ y.natAbs ≤ 4
    · have e : ∀ i ∈ Icc (-4:ℤ) 4, ∀ j ∈ Icc (-4:ℤ) 4,
          cell 107 0 i j = frame 0 i j := by decide +kernel
      exact e x (mem_Icc.mpr (by omega)) y (mem_Icc.mpr (by omega))
    · simp [cell,frame,hc]; omega
  | succ t ih =>
    change nxt 107 (cell 107 t) = _
    rw [ih (by omega)]
    funext x y
    by_cases hc : x.natAbs ≤ 5 ∧ y.natAbs ≤ 5
    · have e : ∀ s ∈ range 8, ∀ i ∈ Icc (-5:ℤ) 5, ∀ j ∈ Icc (-5:ℤ) 5,
          nxt 107 (frame s) i j = frame (s+1) i j := by decide +kernel
      exact e t (mem_range.mpr (by omega)) x (mem_Icc.mpr (by omega)) y (mem_Icc.mpr (by omega))
    · simp (disch := omega) only [nxt,frame,if_neg]
      rcases Nat.mod_two_eq_zero_or_one t with h|h
      · rw [h,show t.succ%2=1 by omega]; decide
      · rw [h,show t.succ%2=0 by omega]; decide

private lemma small (t : ℕ) (ht : t ≤ 8) :
    onCount 107 t = [1,5,5,41,12,109,16,197,40][t]?.getD 0 := by
  rw [onCount,start t ht]
  interval_cases t <;> decide +kernel

private lemma phases (m : ℕ) (hm : 4 ≤ m) :
    cell 107 (2*m) = FE m ∧ cell 107 (2*m+1) = FO m := by
  have e : cell 107 (2*m) = FE m := by
    induction m,hm using Nat.le_induction with
    | base =>
      rw [start _ (by decide)]
      funext x y
      by_cases h : x.natAbs ≤ 4 ∧ y.natAbs ≤ 4
      · have r : ∀ i ∈ Icc (-4:ℤ) 4, ∀ j ∈ Icc (-4:ℤ) 4,
            frame 8 i j = FE 4 i j := by decide +kernel
        exact r x (mem_Icc.mpr (by omega)) y (mem_Icc.mpr (by omega))
      · simp [frame,h,FE,Bx]; omega
    | succ m h ih =>
      rw [show 2*(m+1)=2*m+1+1 by omega]
      change nxt 107 (nxt 107 (cell 107 (2*m))) = _
      rw [ih,show nxt 107 (FE m) = FO m from funext fun x => funext (fun y => (transitions m h x y).1)]
      exact funext fun x => funext (fun y => (transitions m h x y).2)
  refine ⟨e,?_⟩
  change nxt 107 (cell 107 (2*m)) = _
  rw [e]
  exact funext fun x => funext (fun y => (transitions m hm x y).1)

def radius (x y : ℤ) : ℤ := max |x| |y|

noncomputable def sqBox (r : ℕ) : Finset (ℤ×ℤ) := Icc (-(r:ℤ)) r ×ˢ Icc (-(r:ℤ)) r

noncomputable def oddBox (r : ℕ) := (sqBox r).filter fun p => (p.1+p.2)%2=1

theorem mem_box {r : ℕ} {p : ℤ×ℤ} : p∈sqBox r ↔ radius p.1 p.2 ≤ (r:ℤ) := by
  simp only [sqBox,mem_product,mem_Icc,radius,max_le_iff,abs_le]

theorem mem_oddBox {r : ℕ} {p : ℤ×ℤ} :
    p∈oddBox r ↔ radius p.1 p.2 ≤ (r:ℤ) ∧ (p.1+p.2)%2=1 := by
  simp only [oddBox,mem_filter,mem_box]

theorem box_card (r : ℕ) : (sqBox r).card = (2*r+1)^2 := by
  rw [sqBox,card_product,Int.card_Icc]
  have h : ((r:ℤ)+1 - (-(r:ℤ))).toNat = 2*r+1 := by omega
  rw [h,pow_two]

private theorem center_sum (r : ℕ) (f : ℤ → ℕ) :
    (∑ i ∈ range (2*r+1), f ((i:ℤ)-r)) = ∑ x ∈ Icc (-(r:ℤ)) r, f x := by
  apply sum_bij (fun (i : ℕ) _ => (i:ℤ)-r)
  · intro i hi; simp only [mem_Icc]; have := mem_range.mp hi; omega
  · intro i _ j _ h; omega
  · intro x hx
    obtain ⟨h1,h2⟩ := mem_Icc.mp hx
    exact ⟨(x+r).toNat,mem_range.mpr (by omega),by omega⟩
  · intros; rfl

theorem onCount_filter (t : ℕ) : onCount 107 t =
    ((sqBox t).filter (fun p => cell 107 t p.1 p.2)).card := by
  rw [onCount,card_filter,sqBox,sum_product]
  rw [←center_sum]
  apply sum_congr rfl; intro i _
  exact center_sum t (fun y => if cell 107 t ((i:ℤ)-t) y then 1 else 0)

private theorem parity_range (r : ℕ) (z : ℤ) :
    (∑ i ∈ range (2*r), if (z+(i:ℤ))%2=1 then 1 else 0) = r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2*(r+1)=2*r+1+1 by omega,sum_range_succ,sum_range_succ,ih]
    push_cast
    split_ifs <;> omega

private theorem parity_full (r : ℕ) (z : ℤ) :
    (∑ i ∈ range (2*r+1), if (z+(i:ℤ))%2=1 then 1 else 0) =
      r+(if z%2=1 then 1 else 0) := by
  rw [sum_range_succ,parity_range]
  push_cast
  split_ifs <;> omega

theorem oddBox_card (r : ℕ) : (oddBox r).card = 2*r*(r+1) := by
  rw [oddBox,card_filter,sqBox,sum_product,←center_sum]
  have row (i : ℕ) : (∑ y ∈ Icc (-(r:ℤ)) (r:ℤ),
      if ((i:ℤ)-r+y)%2=1 then 1 else 0) = r+(if (i:ℤ)%2=1 then 1 else 0) := by
    rw [←center_sum]
    simpa only [show ∀ j : ℕ, (((i:ℤ)-r+((j:ℤ)-r))%2=1) ↔ (((i:ℤ)+j)%2=1) by
      intro j; omega] using parity_full r i
  simp_rw [row]
  rw [sum_add_distrib]
  have p := parity_full r 0
  simp only [zero_add] at p
  simp only [Int.zero_emod,show (0:ℤ) ≠ 1 by decide,if_false,add_zero] at p
  rw [p]
  simp
  ring

theorem oddBox_mono {a b : ℕ} (h : a ≤ b) : oddBox a ⊆ oddBox b := by
  intro p hP
  rw [mem_oddBox] at *
  exact ⟨by omega,hP.2⟩

theorem stage_even (h : ℕ) (hh : 4 ≤ h)
    :
    onCount 107 (2*h) = 2*h*(h+1) := by
  rw [onCount_filter]
  have seteq : (sqBox (2*h)).filter (fun p => cell 107 (2*h) p.1 p.2) =
      ((sqBox h) \ (oddBox h)).erase (0,0) := by
    ext ⟨x,y⟩
    simp only [mem_filter,mem_box,mem_erase,mem_sdiff,mem_oddBox,(phases h hh).1,FE,decide_eq_true_eq,ne_eq,Prod.mk.injEq,Bx,radius,max_le_iff,abs_le]
    push_cast
    omega
  have inside : (0,0) ∈ sqBox h \ oddBox h := by
    simp [mem_sdiff,mem_box,mem_oddBox,radius]
  have sub : oddBox h ⊆ sqBox h := by exact filter_subset _ _
  rw [seteq,card_erase_of_mem inside,card_sdiff_of_subset sub,box_card,oddBox_card]
  have hh' : (2*h+1)^2 = 2*h*(h+1)+2*h*(h+1)+1 := by ring
  omega

theorem stage_odd (h : ℕ) (hh : 4 ≤ h)
    :
    onCount 107 (2*h+1) = 14*h^2+22*h+9 := by
  obtain ⟨q,hq⟩ : ∃ q, h=q+4 := ⟨h-4,by omega⟩
  subst h
  let U := oddBox (q+3) \ oddBox 1
  let V := oddBox (q+5) \ oddBox (q+4)
  let T := 2*(q+4)+1
  have splitting : (sqBox T).filter (fun p => cell 107 T p.1 p.2) = sqBox T \ (U ∪ V) := by
    ext p
    simp only [T,U,V,mem_filter,mem_box,mem_sdiff,mem_union,mem_oddBox,(phases (q+4) hh).2,FO,decide_eq_true_eq,Bx,radius,max_le_iff,abs_le]
    push_cast
    omega
  have disj : Disjoint U V := by
    apply disjoint_left.mpr
    intro p hu hv
    simp only [U,V,mem_sdiff,mem_oddBox] at hu hv
    push_cast at *
    omega
  have contain : U ∪ V ⊆ sqBox T := by
    intro p hp
    simp only [T,U,V,mem_sdiff,mem_union,mem_oddBox,mem_box] at *
    push_cast at *
    omega
  have small : oddBox 1 ⊆ oddBox (q+3) := oddBox_mono (by omega)
  have large : oddBox (q+4) ⊆ oddBox (q+5) := oddBox_mono (by omega)
  rw [onCount_filter,splitting,card_sdiff_of_subset contain,card_union_of_disjoint disj]
  simp only [U,V,T,card_sdiff_of_subset small,card_sdiff_of_subset large,oddBox_card,box_card]
  have h1 : 2*(q+3)*(q+3+1)=4+(2*q^2+14*q+20) := by ring
  have h2 : 2*(q+5)*(q+5+1)=2*(q+4)*(q+4+1)+(4*q+20) := by ring
  have h3 : (2*(2*(q+4)+1)+1)^2=(2*q^2+14*q+20)+(4*q+20)+(14*(q+4)^2+22*(q+4)+9) := by ring
  omega

private lemma co (m : ℕ) (hm : 4 ≤ m) : (onCount 107 (2*m+1) : ℚ) =
    14*(m:ℚ)^2+22*m+9 := by rw [stage_odd m hm]; push_cast; ring

private lemma ce (m : ℕ) (hm : 4 ≤ m) : (onCount 107 (2*m) : ℚ) =
    2*(m:ℚ)*(m+1) := by rw [stage_even m hm]; push_cast; ring

private lemma init (n : ℕ) (h : n ≤ 7) : a n = ([1, 6, 11, 52, 64, 173, 189, 386] : List ℤ)[n]?.getD 0 := by
  induction n with
  | zero => change (onCount 107 0 : ℤ) = _; rw [small _ (by decide)]; rfl
  | succ n ih =>
    rw [show a (n+1) = a n + onCount 107 (n+1) by exact sum_range_succ _ _,ih (by omega),small _ (by omega)]
    have : n < 7 := by omega
    interval_cases n <;> decide +kernel

private lemma closed (n : ℕ) (h : 7 ≤ n) : (a n : ℚ) = 1 / 12 * (-9 * (23 + (-1 : ℚ) ^ n) + (28 - 18 * (-1 : ℚ) ^ n) * (n : ℚ) - 9 * (-3 + (-1 : ℚ) ^ n) * (n : ℚ) ^ 2 + 8 * (n : ℚ) ^ 3) := by
  induction n,h using Nat.le_induction with
  | base => rw [show a 7 = 386 from init 7 (by decide)]; norm_num
  | succ n h ih =>
    rw [show a (n+1) = a n + onCount 107 (n+1) by exact sum_range_succ _ _,Int.cast_add,ih,Int.cast_natCast]
    rcases Nat.even_or_odd' n with ⟨m,rfl|rfl⟩
    · rw [co m (by omega)]
      simp [pow_succ,pow_mul]; ring
    · rw [show 2*m+1+1=2*(m+1) by omega,ce _ (by omega)]
      simp [pow_succ,pow_mul]; ring

set_option maxHeartbeats 1800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a270166.main := by
  have recu (n : ℕ) (h : 14 ≤ n) : (a n : ℚ) = a (n - 1) + 3 * a (n - 2) - 3 * a (n - 3) - 3 * a (n - 4) + 3 * a (n - 5) + a (n - 6) - a (n - 7) := by
    obtain ⟨m,rfl⟩ : ∃ m, n = m+14 := ⟨n-14,by omega⟩
    simp (disch := omega) only [closed, Nat.add_sub_assoc, Nat.reduceSub, pow_add]
    push_cast
    ring
  refine ⟨closed, fun n h p => ?_, fun n h p => ?_, recu, ?_⟩
  · rw [closed n h,p.neg_one_pow]; ring
  · rw [closed n h,p.neg_one_pow]; ring
  · have D (F : ℚ⟦X⟧) : F * ((1-X)^4 * (1+X)^3) =
        F - F*X^1 - C 3*(F*X^2) + C 3*(F*X^3) + C 3*(F*X^4) - C 3*(F*X^5) - F*X^6 + F*X^7 := by
      (try simp only [map_ofNat]); ring
    have nc (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℚ⟦X⟧) = C (OfNat.ofNat k : ℚ) :=
      (map_ofNat C k).symm
    rw [D]
    ext n
    simp only [nc,map_sub,map_add,coeff_C_mul,coeff_mul_X_pow',coeff_mk,coeff_one,coeff_X,coeff_X_pow,coeff_C]
    by_cases h : 14 ≤ n
    · simp (disch := omega) only [if_pos,if_neg]
      linarith [recu n h]
    · have a0 : a 0 = 1 := init 0 (by decide)
      have a1 : a 1 = 6 := init 1 (by decide)
      have a2 : a 2 = 11 := init 2 (by decide)
      have a3 : a 3 = 52 := init 3 (by decide)
      have a4 : a 4 = 64 := init 4 (by decide)
      have a5 : a 5 = 173 := init 5 (by decide)
      have a6 : a 6 = 189 := init 6 (by decide)
      interval_cases n <;> norm_num [a0,a1,a2,a3,a4,a5,a6,closed]
