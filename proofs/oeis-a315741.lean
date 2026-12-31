import OMAStatements.S_oeis_a315741

open OMA.S_oeis_a315741 Finset

private abbrev V := ℤ × ℤ × Fin 12
private abbrev Point := ℤ × ℤ × ℤ

-- The twelve sites interleave to form one row for each integer j.
-- In row j the last two coordinates have fixed sum H j.
private def slot : Fin 12 → Fin 12 := ![0,11,10,1,9,2,8,3,7,4,6,5]
private def b : Fin 12 → ℤ := ![0,7,6,2,6,2,5,3,5,3,4,4]
private def c : Fin 12 → ℤ := ![0,6,5,0,4,1,4,1,3,2,3,2]
private def H (j : ℤ) := j + (j+7)/12 + (j+8)/12 + (j+18)/12 - 1

private def pos (v : V) : Point :=
  let (x,y,s) := v
  (12*y+(slot s).val-7,x+8*y+b s-5,-x+7*y+c s-3)

private def indexV (v : V) : Σ _ : ℤ,ℤ := ⟨(pos v).1,(pos v).2.1⟩

private lemma coords : Function.Bijective indexV := by
  have islot : Function.Injective slot := by
    change ∀ ⦃i j : Fin 12⦄,slot i = slot j → i=j
    decide
  constructor
  · rintro ⟨x,y,s⟩ ⟨z,w,t⟩ h
    have eq := congrArg Sigma.fst h
    have eq' := congrArg (fun p : Σ _ : ℤ,ℤ => p.snd) h
    simp only [indexV,pos] at eq eq'
    have e : s=t := islot (Fin.ext (by omega))
    subst t
    have e : y=w := by omega
    subst w
    have e : x=z := by omega
    subst z
    rfl
  rintro ⟨j,t⟩
  obtain ⟨s,hs⟩ := (Finite.surjective_of_injective islot)
    (⟨((j+7)%12).toNat,by omega⟩ : Fin 12)
  refine ⟨(t-8*((j+7)/12)-b s+5,(j+7)/12,s),?_⟩
  simp only [indexV,pos,hs]
  congr 1 <;> omega

private lemma levels (v : V) : (pos v).2.1 + (pos v).2.2 = H (pos v).1 := by
  obtain ⟨x,y,s⟩ := v
  fin_cases s <;> norm_num [pos,H,b,c,slot] <;> omega

private lemma bounds (j : ℤ) :
    (0 ≤ j → j ≤ H j ∧ H j ≤ 2*j) ∧ (j ≤ 0 → 2*j ≤ H j ∧ H j ≤ j) := by
  unfold H
  omega

private def radius (p : Point) := max |p.1| (max |p.2.1| |p.2.2|)
private def delta (e : Fin 12 × Fin 12 × ℤ × ℤ) : Point :=
  pos (e.2.2.1,e.2.2.2,e.2.1) - pos (0,0,e.1)
private def step (s : Fin 12) (p : Point) : Prop :=
  ∃ e ∈ E,e.1=s ∧ delta e=p
private instance (s : Fin 12) (p : Point) : Decidable (step s p) := by unfold step; infer_instance

-- Each edge changes all three coordinates by at most one. Across
-- rows, either both horizontal coordinates move or we can choose one.
private lemma short : ∀ e ∈ E,radius (delta e) ≤ 1 := by decide +kernel

private lemma moves : ∀ s,step s (0,1,-1) ∧ step s (0,-1,1) ∧
    (step s (1,1,1) ∨ step s (1,1,0) ∧ step s (1,0,1)) ∧
    (step s (-1,-1,-1) ∨ step s (-1,-1,0) ∧ step s (-1,0,-1)) := by decide +kernel

private lemma shiftPos (x y dx dy : ℤ) (s t : Fin 12) :
    pos (x+dx,y+dy,t) = pos (x,y,s) + delta (s,t,dx,dy) := by
  simp only [delta,pos,Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  constructor
  · ring
  constructor <;> ring

private lemma lip (u v : V) (h : R u v) : |radius (pos u) - radius (pos v)| ≤ 1 := by
  obtain ⟨x,y,s⟩ := u
  obtain ⟨z,w,t⟩ := v
  obtain ⟨⟨i,j,d,e⟩,h,hs,ht,hx,hy⟩ := h
  change s=i at hs
  change t=j at ht
  change z=x+d at hx
  change w=y+e at hy
  subst i j z w
  rw [shiftPos x y d e s t]
  have inc (a b : ℤ) : abs (|a| - |a+b|) ≤ |b| := by
    simp only [abs_eq_max_neg]
    omega
  refine le_trans ?_ (short _ h)
  simp only [radius,Prod.fst_add,Prod.snd_add]
  exact (abs_max_sub_max_le_max _ _ _ _).trans <| max_le_max (inc _ _)
    ((abs_max_sub_max_le_max _ _ _ _).trans <| max_le_max (inc _ _) (inc _ _))

set_option maxHeartbeats 1200000 in
private lemma descend (v : V) (hv : 0 < radius (pos v)) :
    ∃ w,G.Adj w v ∧ radius (pos w) < radius (pos v) := by
  by_contra! stop
  have test (d : Point) (h : step v.2.2 d) :
      radius (pos v) ≤ radius (pos v + d) ∧
      (pos v+d).2.1+(pos v+d).2.2 = H (pos v+d).1 := by
    obtain ⟨x,y,s⟩ := v
    obtain ⟨⟨i,j,dx,dy⟩,he,hs,rfl⟩ := h
    change i=s at hs
    subst i
    rw [← shiftPos]
    refine ⟨?_,levels _⟩
    by_cases e : (x+dx,y+dy,j) = (x,y,s)
    · rw [e]
    apply stop
    rw [G,SimpleGraph.fromRel_adj]
    exact ⟨e,Or.inr ⟨_,he,rfl,rfl,rfl,rfl⟩⟩
  obtain ⟨r,l,u,d⟩ := moves v.2.2
  have lv := levels v
  have v0 := bounds (pos v).1
  have L := (test _ l).1
  have R := (test _ r).1
  simp only [radius,abs_eq_max_neg,Prod.fst_add,Prod.snd_add,add_zero] at hv L R
  by_cases hj : max (pos v).1 (-(pos v).1) < radius (pos v)
  · simp only [radius,abs_eq_max_neg] at hj
    omega
  simp only [radius,abs_eq_max_neg] at hj
  clear L R l r
  by_cases e : 0 ≤ (pos v).1
  · have bnd := bounds ((pos v).1 + (-1))
    rcases d with a|⟨a,b⟩
    · have h := test _ a
      simp only [radius,abs_eq_max_neg,Prod.fst_add,Prod.snd_add] at h
      omega
    have ha := test _ a
    have hb := test _ b
    simp only [radius,abs_eq_max_neg,Prod.fst_add,Prod.snd_add] at ha hb
    omega
  have bnd := bounds ((pos v).1 + 1)
  rcases u with a|⟨a,b⟩
  · have h := test _ a
    simp only [radius,abs_eq_max_neg,Prod.fst_add,Prod.snd_add] at h
    omega
  have ha := test _ a
  have hb := test _ b
  simp only [radius,abs_eq_max_neg,Prod.fst_add,Prod.snd_add] at ha hb
  omega

private lemma base : radius (pos v0) = 0 := by decide

private lemma zeroRad (v : V) : radius (pos v) = 0 ↔ v=v0 := by
  refine ⟨fun h => coords.1 ?_,fun h => h.symm ▸ base⟩
  have z := base
  simp only [radius,abs_eq_max_neg] at h z
  unfold indexV
  congr 1 <;> omega

private lemma nonneg (v : V) : 0 ≤ radius (pos v) := le_max_of_le_left (abs_nonneg _)

private lemma along {v w : V} (p : G.Walk v w) :
    radius (pos w) ≤ radius (pos v) + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [G,SimpleGraph.fromRel_adj] at h
    simp only [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]
    rcases h.2 with e|e <;> have t := abs_le.mp (lip _ _ e) <;> omega

private lemma distance (v : V) : (G.dist v0 v : ℤ) = radius (pos v) := by
  suffices h : ∃ p : G.Walk v0 v,(p.length:ℤ) ≤ radius (pos v) by
    obtain ⟨p,hp⟩ := h
    have le := G.dist_le p
    obtain ⟨q,hq⟩ := (show G.Reachable v0 v from ⟨p⟩).exists_walk_length_eq_dist
    have ge := along q
    rw [base,hq] at ge
    omega
  generalize e : (radius (pos v)).toNat = n
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases h : 0 < radius (pos v)
    · obtain ⟨w,ha,hw⟩ := descend v h
      obtain ⟨p,hp⟩ := ih (radius (pos w)).toNat (by omega) w rfl
      exact ⟨p.concat ha,by rw [SimpleGraph.Walk.length_concat]; omega⟩
    rw [(zeroRad v).1 (le_antisymm (by omega) (nonneg v))]
    exact ⟨.nil,by simp [base]⟩

-- For an interior row the sphere consists of the two endpoints.
-- In each of the two extreme rows the entire interval contributes.
private noncomputable def line (n : ℕ) (j : ℤ) : Finset ℤ :=
  let lo := max 0 (H j) - n
  let hi := min 0 (H j) + n
  if |j|=n then Icc lo hi else {lo,hi}

private lemma sphere (n : ℕ) : {v : V | G.dist v0 v = n} =
    indexV ⁻¹' (↑((Icc (-(n:ℤ)) n).sigma (fun j => line n j)) : Set (Σ _ : ℤ,ℤ)) := by
  ext v
  have d := distance v
  have h := levels v
  have b := bounds (pos v).1
  simp only [Set.mem_ofPred_eq,Set.mem_preimage,mem_coe,mem_sigma,indexV,line,mem_Icc]
  simp only [radius,abs_eq_max_neg] at d
  split <;> simp only [mem_Icc,mem_insert,mem_singleton] <;>
    simp only [abs_eq_max_neg] at * <;> omega

private lemma width (n : ℕ) (hn : 0 < n) (j : ℤ) (hj : j ∈ Icc (-(n:ℤ)) n) :
    ((line n j).card : ℤ) = 2 + (if j=n then 2*(n:ℤ)-1-H n else 0) +
      (if j=-(n:ℤ) then 2*(n:ℤ)-1+H (-n) else 0) := by
  rw [mem_Icc] at hj
  have b := bounds j
  unfold line
  dsimp only
  by_cases e : j=(n:ℤ)
  · subst j
    rw [if_pos (abs_of_nonneg (by omega)),Int.card_Icc,if_pos rfl,if_neg (by omega)]
    omega
  by_cases z : j=-(n:ℤ)
  · subst j
    rw [if_pos (by rw [abs_neg,abs_of_nonneg (by omega)]),Int.card_Icc,if_neg e,if_pos rfl]
    omega
  rw [if_neg (by rw [abs_eq_max_neg];omega),card_pair (by omega),if_neg e,if_neg z]
  simp

private lemma size (n : ℕ) (hn : 0 < n) :
    (a n : ℤ) = 8*(n:ℤ)-H n+H (-n) := by
  rw [a,sphere,Set.ncard_preimage_of_injective_subset_range coords.1
    (by rw [coords.2.range_eq];exact Set.subset_univ _),Set.ncard_coe_finset,card_sigma,Nat.cast_sum,
    sum_congr rfl (width n hn)]
  simp [sum_add_distrib,Int.card_Icc]
  omega

private lemma size0 : a 0 = 1 := by
  have e : {v : V | G.dist v0 v=0} = {v0} := by
    ext v
    simp only [Set.mem_ofPred_eq,Set.mem_singleton_iff,← zeroRad v,← distance v,Nat.cast_eq_zero]
  rw [a,e,Set.ncard_singleton]

-- Twelve rows translate the two endpoints by fifteen units each.
private def F (n : ℕ) : ℤ := 8*(n:ℤ)-H n+H (-n)

private lemma period (m k : ℕ) : F (m+12+k) = F (m+k)+66 := by
  unfold F H
  omega

private lemma cycleRec (m : ℕ) : F (m+9) =
    2*F (m+8) - F (m+7) - F (m+3) + 2*F (m+2) - F (m+1) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases e : m < 12
    · interval_cases m <;> decide
    obtain ⟨r,rfl⟩ : ∃ r,m=r+12 := ⟨m-12,by omega⟩
    have h := ih r (by omega)
    simp only [period]
    omega

private lemma recurrence (n : ℕ) (hn : 8 < n) : (a n : ℤ) =
    2*a (n-1) - a (n-2) - a (n-6) + 2*a (n-7) - a (n-8) := by
  obtain ⟨m,rfl⟩ : ∃ m,n=m+9 := ⟨n-9,by omega⟩
  have val (k : ℕ) (h : 0 < k) : (a k : ℤ) = F k := size k h
  simp (disch := omega) only [Nat.reduceSubDiff,val]
  exact cycleRec m

open PowerSeries
set_option maxHeartbeats 2400000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a315741.main := by
  refine ⟨?_,recurrence⟩
  have q (n : ℕ) (h : 0 < n) : (a n : ℚ) = (F n : ℚ) := by
    exact_mod_cast (size n h : (a n : ℤ) = F n)
  ring_nf
  ext n
  by_cases h : n ≤ 8
  · interval_cases n <;>
      simp (disch := decide) [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,size0,q] <;>
      norm_num [F,H]
  have r := congrArg (Int.cast (R := ℚ)) (recurrence n (by omega))
  push_cast at r
  have step (p : ℚ⟦X⟧) : coeff n (p*X) = coeff (n-1) p := by
    simpa only [pow_one,if_pos (show 1≤n by omega)] using coeff_mul_X_pow' p 1 n
  simp (disch := omega) [step,← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,
    if_pos,if_neg]
  linear_combination r
