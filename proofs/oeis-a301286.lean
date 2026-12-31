import OMAStatements.S_oeis_a301286

open Finset PowerSeries OMA.S_oeis_a301286
noncomputable section

-- Distance is the maximum of five absolute affine forms.
private def siteParams : Site → ℤ × ℤ × ℤ × ℤ × ℤ
  | .A => (0, 0, 0, 0, 0)
  | .B => (-1, 0, -1, 1, -1)
  | .C => (-1, 1, -2, 2, -2)
  | .D => (-2, -1, -2, 0, -1)
  | .E => (-2, 0, -3, 2, -3)
  | .F => (-3, -1, -3, 1, -2)
  | .G => (-4, -2, -4, 0, -3)
  | .H => (-5, -3, -4, -1, -2)
  | .I => (-5, -2, -5, 1, -4)
  | .J => (-6, -4, -5, -1, -3)
  | .K => (-6, -3, -6, 0, -4)
  | .L => (-7, -5, -5, -2, -2)

private def absI (z : ℤ) : ℤ := max z (-z)

private def netDist (v : Vertex) : ℤ :=
  let (x, y, s) := v
  let (c0, c2, c3, c6, c7) := siteParams s
  max (absI (8 * y + c0))
    (max (absI (2 * x + 6 * y + c2))
      (max (absI (-2 * x + 6 * y + c3))
        (max (absI (3 * x + 3 * y + c6)) (absI (-3 * x + 3 * y + c7)))))

private lemma dist_zero_iff (v : Vertex) : netDist v ≤ 0 ↔ v = (0, 0, .A) := by
  rcases v with ⟨x, y, s⟩
  cases s <;> simp only [netDist, absI, siteParams, max_le_iff] <;> constructor <;> intro h
  all_goals first
    | (rcases h with ⟨rfl, rfl⟩; omega)
    | (have hx : x = 0 := by omega
       have hy : y = 0 := by omega
       subst hx; subst hy; rfl)
    | omega
    | (simp at h)


set_option maxHeartbeats 1200000 in
private lemma step (n : ℕ) (u w : Vertex) (hw : w ∈ neighbors u) (hu : netDist u ≤ n) :
    netDist w ≤ (n:ℤ)+1 := by
  rcases u with ⟨x,y,s⟩
  cases s <;> simp only [neighbors,mem_insert,mem_singleton] at hw <;>
    rcases hw with rfl|rfl|rfl <;>
    simp only [netDist,absI,siteParams,max_le_iff] at hu ⊢ <;> omega

-- A predecessor in the previous ball for each noncentral vertex.
private def back (x y : ℤ) : Site → Vertex
  | .A => if y < 0 then (x, y + 1, .L) else if x ≤ 0 then (x, y, .B) else (x - 1, y, .C)
  | .B => if y ≥ 1 ∧ x ≥ -y then (x, y, .D) else if x < y then (x, y, .C) else (x, y, .A)
  | .C => if y ≥ 1 ∧ x ≤ y then (x, y, .E) else if x ≥ -y then (x, y, .B) else (x + 1, y, .A)
  | .D => if y ≥ 1 ∧ x < y then (x, y, .F) else if x > -y then (x - 1, y, .E) else (x, y, .B)
  | .E => if y ≥ 1 ∧ x ≥ -y then (x, y, .F) else if x < y - 1 then (x + 1, y, .D) else (x, y, .C)
  | .F => if y ≥ 1 then (x, y, .G) else if x < 0 then (x, y, .E) else (x, y, .D)
  | .G => if y ≤ 0 then (x, y, .F) else if x < 0 then (x, y, .I) else (x, y, .H)
  | .H => if y ≥ 1 ∧ x ≤ y - 1 then (x, y, .J) else if x ≥ -y + 1 then (x - 1, y, .I) else (x, y, .G)
  | .I => if y ≥ 1 ∧ x ≥ -y then (x, y, .K) else if x < y - 1 then (x + 1, y, .H) else (x, y, .G)
  | .J => if y ≥ 1 ∧ x ≥ -y + 1 then (x, y, .L) else if x < y - 1 then (x, y, .K) else (x, y, .H)
  | .K => if y ≥ 1 ∧ x ≤ y - 2 then (x + 1, y, .L) else if x ≥ -y + 1 then (x, y, .J) else (x, y, .I)
  | .L => if y ≥ 1 then (x, y - 1, .A) else if x ≤ 0 then (x, y, .J) else (x - 1, y, .K)

set_option maxHeartbeats 3000000 in
private lemma retreat (n : ℕ) (x y : ℤ) (s : Site) (h : netDist (x,y,s) ≤ (n:ℤ)+1)
    (v : (x,y,s) ≠ (0,0,Site.A)) :
    netDist (back x y s) ≤ n ∧ (x,y,s) ∈ neighbors (back x y s) := by
  cases s <;> simp only [back] <;> split_ifs <;> constructor
  all_goals first
    | solve | simp [neighbors]
    | simp only [netDist,absI,siteParams,max_le_iff] at h ⊢
      simp at v
      omega

private lemma reached (n : ℕ) (v : Vertex) : v ∈ ball n ↔ netDist v ≤ (n:ℤ) := by
  induction n generalizing v with
  | zero => simp [ball,dist_zero_iff]
  | succ n ih =>
    simp only [ball,mem_union,mem_biUnion,ih,Nat.cast_succ]
    constructor
    · rintro (h|⟨u,h,e⟩)
      · omega
      exact step n u v e h
    intro h
    by_cases e : v=(0,0,Site.A)
    · exact .inl (le_trans ((dist_zero_iff v).mpr e) (by omega))
    rcases v with ⟨x,y,s⟩
    exact .inr ⟨_,retreat n x y s h e⟩

private def min4 (u1 u2 u3 u4 y : ℤ) : ℤ :=
  min (u1 - 3 * y) (min (u2 + 3 * y) (min (u3 - y) (u4 + y)))

private def yLow (s : Site) (n : ℕ) : ℤ := (-(n : ℤ) - (siteParams s).1 + 7) / 8
private def yHigh (s : Site) (n : ℕ) : ℤ := ((n : ℤ) - (siteParams s).1) / 8

private def uBound (s : Site) (n : ℕ) (y : ℤ) : ℤ :=
  let (_, c2, c3, c6, c7) := siteParams s
  min4 (((n : ℤ) - c2) / 2) (((n : ℤ) + c3) / 2) (((n : ℤ) - c6) / 3) (((n : ℤ) + c7) / 3) y

private def vBound (s : Site) (n : ℕ) (y : ℤ) : ℤ :=
  let (_, c2, c3, c6, c7) := siteParams s
  min4 (((n : ℤ) - c3) / 2) (((n : ℤ) + c2) / 2) (((n : ℤ) - c7) / 3) (((n : ℤ) + c6) / 3) y

private lemma dist_le_iff_bounds (s : Site) (n : ℕ) (x y : ℤ) :
    netDist (x, y, s) ≤ (n : ℤ) ↔
      (yLow s n ≤ y ∧ y ≤ yHigh s n) ∧ (-vBound s n y ≤ x ∧ x ≤ uBound s n y) := by
  simp only [netDist, absI, yLow, yHigh, uBound, vBound, min4, max_le_iff, le_min_iff, neg_le]
  cases s <;> dsimp only [siteParams] <;> omega


private def sites : Finset Site := {.A,.B,.C,.D,.E,.F,.G,.H,.I,.J,.K,.L}

private def rows (s : Site) (n : ℕ) :=
  ∑ y ∈ Icc (yLow s n) (yHigh s n), (uBound s n y+vBound s n y+1).toNat

private lemma cardB (n : ℕ) : (ball n).card = ∑ s ∈ sites, rows s n := by
  have hs : (ball n : Set Vertex).MapsTo (fun x => x.2.2) sites := by
    rintro ⟨x,y,s⟩ _
    cases s <;> simp [sites]
  rw [card_eq_sum_card_fiberwise hs]
  refine sum_congr rfl fun s _ => ?_
  let t := (Icc (yLow s n) (yHigh s n)).sigma (fun y => Icc (-vBound s n y) (uBound s n y))
  trans t.card
  · apply card_bij' (fun v _ => ⟨v.2.1,v.1⟩) (fun z _ => (z.2,z.1,s))
    · rintro ⟨x,y,r⟩ h
      obtain rfl : r=s := (mem_filter.mp h).2
      rfl
    · intros;rfl
    · rintro ⟨x,y,r⟩ h
      obtain ⟨u,e⟩ := mem_filter.mp h
      change r=s at e
      subst r
      simpa [t] using (dist_le_iff_bounds s n x y).mp ((reached _ _).mp u)
    · rintro ⟨y,x⟩
      simp [t,reached,dist_le_iff_bounds]
  unfold t
  rw [card_sigma]
  unfold rows
  refine sum_congr rfl fun y _ => ?_
  rw [Int.card_Icc]
  congr 1
  omega

private def twiceArith (a b m k : ℤ) : ℤ :=
  (b - a + 1) * (2 * m + k * (a + b))

private lemma twice_sum_Icc_linear (a b m k : ℤ) (hab : a ≤ b + 1) :
    2 * ∑ y ∈ Icc a b, (m + k * y) = twiceArith a b m k := by
  have r : ∑ y ∈ Icc a b, (m+k*y) = ∑ y ∈ Icc a b, (m+k*(a+b-y)) := by
    apply sum_bij' (fun y _ => a+b-y) (fun y _ => a+b-y) <;>
      intros <;> simp only [mem_Icc] at * <;> first | omega | ring
  rw [two_mul]
  conv_rhs => unfold twiceArith
  conv_lhs => rhs;rw [r]
  rw [← sum_add_distrib]
  simp_rw [show ∀ y : ℤ, m+k*y+(m+k*(a+b-y))=2*m+k*(a+b) from fun y => by ring]
  rw [sum_const,Int.card_Icc,nsmul_eq_mul,Int.toNat_of_nonneg (by omega)]
  ring

private lemma sum_Icc_split (a m b : ℤ) (h1 : a ≤ m + 1) (h2 : m ≤ b) (f : ℤ → ℤ) :
    ∑ y ∈ Icc a b, f y =
      ∑ y ∈ Icc a m, f y + ∑ y ∈ Icc (m + 1) b, f y := by
  have hunion : Icc a b = Icc a m ∪ Icc (m + 1) b := by
    ext y; simp only [mem_Icc, mem_union]; omega
  have hdisj : Disjoint (Icc a m) (Icc (m + 1) b) := by
    rw [disjoint_left]
    intro y hy1 hy2
    simp only [mem_Icc] at hy1 hy2
    omega
  rw [hunion, sum_union hdisj]

private def twiceMin4Closed (A B u1 u2 u3 u4 : ℤ) : ℤ :=
  let y1 := (u4 - u2) / 2
  let y2 := (u3 - u4) / 2
  let y3 := (u1 - u3) / 2
  twiceArith A y1 u2 3 +
  (twiceArith (y1 + 1) y2 u4 1 +
  (twiceArith (y2 + 1) y3 u3 (-1) +
  twiceArith (y3 + 1) B u1 (-3)))

private lemma twice_sum_min4 (A B u1 u2 u3 u4 : ℤ)
    (h1 : A ≤ (u4 - u2) / 2 + 1)
    (h2 : (u4 - u2) / 2 ≤ (u3 - u4) / 2)
    (h3 : (u3 - u4) / 2 ≤ (u1 - u3) / 2)
    (h4 : (u1 - u3) / 2 ≤ B) :
    2 * ∑ y ∈ Icc A B, min4 u1 u2 u3 u4 y = twiceMin4Closed A B u1 u2 u3 u4 := by
  set y1 := (u4 - u2) / 2
  set y2 := (u3 - u4) / 2
  set y3 := (u1 - u3) / 2
  rw [sum_Icc_split A y1 B h1 (by omega),
    sum_Icc_split (y1 + 1) y2 B (by omega) (by omega),
    sum_Icc_split (y2 + 1) y3 B (by omega) h4]
  rw [mul_add,mul_add,mul_add,twiceMin4Closed]
  refine congrArg₂ (·+·) ?_ (congrArg₂ (·+·) ?_ (congrArg₂ (·+·) ?_ ?_))
  all_goals
    rw [← twice_sum_Icc_linear _ _ _ _ (by omega)]
    congr 1
    apply sum_congr rfl
    intro y hy
    rw [mem_Icc] at hy
    dsimp [min4]
    omega

private def twiceSiteClosed (s : Site) (n : ℕ) : ℤ :=
  let (_, c2, c3, c6, c7) := siteParams s
  let A := yLow s n
  let B := yHigh s n
  twiceMin4Closed A B (((n : ℤ) - c2) / 2) (((n : ℤ) + c3) / 2) (((n : ℤ) - c6) / 3) (((n : ℤ) + c7) / 3) +
  twiceMin4Closed A B (((n : ℤ) - c3) / 2) (((n : ℤ) + c2) / 2) (((n : ℤ) - c7) / 3) (((n : ℤ) + c6) / 3) +
  2 * (B - A + 1)

private lemma twice_card_siteSlice_eq (s : Site) (n : ℕ) (hn : 7 ≤ n) :
    2 * (rows s n : ℤ) = twiceSiteClosed s n := by
  rw [rows, Nat.cast_sum]
  have hnonneg : ∀ y ∈ Icc (yLow s n) (yHigh s n),
      0 ≤ uBound s n y + vBound s n y + 1 := by
    intro y hy
    rw [mem_Icc] at hy
    dsimp [yLow, yHigh, uBound, vBound, min4] at hy ⊢
    cases s <;> dsimp [siteParams] at hy ⊢ <;> omega
  have hcast :
      (∑ y ∈ Icc (yLow s n) (yHigh s n), ((uBound s n y + vBound s n y + 1).toNat : ℤ)) =
      (∑ y ∈ Icc (yLow s n) (yHigh s n), uBound s n y) +
      (∑ y ∈ Icc (yLow s n) (yHigh s n), vBound s n y) +
      (yHigh s n - yLow s n + 1) := by
    have h1 : ∀ y ∈ Icc (yLow s n) (yHigh s n),
        ((uBound s n y + vBound s n y + 1).toNat : ℤ) = uBound s n y + vBound s n y + 1 :=
      fun y hy => Int.toNat_of_nonneg (hnonneg y hy)
    rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib,
      sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
    have hAB : yLow s n ≤ yHigh s n := by
      dsimp [yLow, yHigh]; cases s <;> dsimp [siteParams] <;> omega
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  rw [hcast, mul_add, mul_add]
  dsimp [uBound, vBound, twiceSiteClosed]
  rw [twice_sum_min4, twice_sum_min4]
  all_goals
    cases s <;> dsimp [yLow, yHigh, siteParams] <;> omega

-- Moving the radius by 24 translates every breakpoint by an integer.
-- The second difference of the doubled area is independent of the site.
private def side (A B u v w z i : ℤ) :=
  twiceMin4Closed (A-3*i) (B+3*i) (u+12*i) (v+12*i) (w+8*i) (z+8*i)

set_option maxHeartbeats 1200000 in
private lemma diffSide (A B u v w z : ℤ) :
    side A B u v w z 2 = 2*side A B u v w z 1 - side A B u v w z 0 + 148 := by
  simp only [side,twiceMin4Closed,twiceArith,
    show ∀ i : ℤ,(z+8*i-(v+12*i))/2=(z-v)/2-2*i from fun i => by omega,
    show ∀ i : ℤ,(w+8*i-(z+8*i))/2=(w-z)/2 from fun i => by omega,
    show ∀ i : ℤ,(u+12*i-(w+8*i))/2=(u-w)/2+2*i from fun i => by omega]
  ring

private lemma diffSite (s : Site) (n : ℕ) : twiceSiteClosed s (n+48) =
    2*twiceSiteClosed s (n+24) - twiceSiteClosed s n + 296 := by
  let A := yLow s n
  let B := yHigh s n
  obtain ⟨c,u,v,w,z,e⟩ := show ∃ c u v w z, siteParams s=(c,u,v,w,z) from
    by rcases siteParams s with ⟨_,_,_,_,_⟩;exact ⟨_,_,_,_,_,rfl⟩
  let f (u v w z : ℤ) := side A B ((n-u)/2) ((n+v)/2) ((n-w)/3) ((n+z)/3)
  have stepF (i : ℕ) : twiceSiteClosed s (n+24*i) =
      f u v w z i + f v u z w i + 2*(B+3*i-(A-3*i)+1) := by
    simp only [twiceSiteClosed,f,A,B,side,yLow,yHigh,e]
    congr 3 <;> omega
  rw [show n+48=n+24*2 by rfl,show n+24=n+24*1 by rfl,stepF 2,stepF 1,← Nat.add_zero n]
  rw [show n+0=n+24*0 by rfl,stepF 0]
  unfold f
  push_cast
  rw [diffSide,diffSide]
  ring

private def M (n : ℕ) : ℤ :=
  if n < 7 then 2 * (∑ s ∈ sites, rows s n : ℕ) else ∑ s ∈ sites, twiceSiteClosed s n

private lemma sizeM (n : ℕ) : 2*((ball n).card:ℤ)=M n := by
  rw [cardB,M]
  split
  · rfl
  rw [Nat.cast_sum,mul_sum]
  exact sum_congr rfl fun s _ => twice_card_siteSlice_eq s n (by omega)

private lemma jump (n : ℕ) (h : 7 ≤ n) :
    M (n+48) = 2*M (n+24) - M n + 3552 := by
  have e : (3552:ℤ) = ∑ _ ∈ sites, (296:ℤ) := by
    rw [sum_const,show sites.card=12 by decide +kernel]
    decide
  rw [M,M,M,if_neg (by omega),if_neg (by omega),if_neg (by omega),e,
    mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun s _ => diffSite s n


private def getM (n : ℕ) : ℤ :=
  n.casesOn (motive := fun _ => ℤ) (M 0) (fun i => M (i+1))

private lemma getM_eq (n : ℕ) : getM n=M n := by cases n <;> rfl
private def A := getM

private lemma twin (n : ℕ) : 2*b n=A n := by
  have e : b n=((ball n).card:ℤ) := by
    induction n with
    | zero => simp [b,a,ball]
    | succ k ih =>
      unfold b at *
      rw [sum_range_succ,ih,a]
      ring
  rw [e,sizeM,A,getM_eq]

private lemma twiceStep (n : ℕ) (h : 7 ≤ n) : A (n+48) = 2*A (n+24) - A n + 3552 := by
  simpa only [A,getM_eq] using jump n h

private def err (k : ℕ) := A (k+9) - (2*A (k+8)-3*A (k+7)+5*A (k+6)-5*A (k+5)+
    5*A (k+4)-5*A (k+3)+3*A (k+2)-2*A (k+1)+A k)

set_option maxHeartbeats 5000000 in
private lemma init : ∀ k : Fin 56, err k.val=0 := by decide +kernel

private lemma zeroErr (k : ℕ) : err k = 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases sm : k<56
    · exact init ⟨k,sm⟩
    obtain ⟨j,rfl⟩ : ∃ j,k=j+48 := ⟨k-48,by omega⟩
    have e (i : ℕ) : A (j+48+i) = 2*A (j+24+i)-A (j+i)+3552 := by
      rw [Nat.add_right_comm j 48,Nat.add_right_comm j 24,twiceStep (j+i) (by omega)]
    have u : err (j+48) = 2*err (j+24)-err j := by
      simp only [err,e,twiceStep j (by omega)]
      ring
    rw [u,ih (j+24) (by omega),ih j (by omega)]
    rfl

private lemma recA (k : ℕ) : b (k+9) = 2*b (k+8)-3*b (k+7)+5*b (k+6)-5*b (k+5)+
    5*b (k+4)-5*b (k+3)+3*b (k+2)-2*b (k+1)+b k := by
  have e := zeroErr k
  simp only [err,← twin] at e
  linarith

set_option maxHeartbeats 2500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a301286.main := by
  unfold conjecture
  dsimp only
  constructor
  · ring_nf
    ext n
    have x : coeff n (PowerSeries.mk b * X) = if 1 ≤ n then b (n-1) else 0 := by
      simpa only [pow_one,coeff_mk] using coeff_mul_X_pow' (PowerSeries.mk b) 1 n
    simp only [map_add,map_sub,map_neg,← map_ofNat C,coeff_mul_C,x,coeff_X_pow,coeff_X,
      coeff_one,coeff_mul_X_pow',coeff_mk]
    by_cases h : n ≤ 8
    · have v (n : ℕ) : b n = A n / 2 := by have := twin n;omega
      interval_cases n <;> simp only [v] <;> decide +kernel
    obtain ⟨k,rfl⟩ : ∃ k,n=k+9 := ⟨n-9,by omega⟩
    simp (disch := omega) [Nat.add_sub_assoc]
    rw [recA]
    ring
  intro n h
  obtain ⟨k,rfl⟩ : ∃ k,n=k+9 := ⟨n-9,by omega⟩
  exact recA k
