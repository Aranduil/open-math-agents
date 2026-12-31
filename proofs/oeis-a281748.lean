import OMAStatements.S_oeis_a281748


-- As in the previous solution, track a moving front and a periodic strip.
-- The shift by eight starts at column two.
open OMA.S_oeis_a281748 PowerSeries Finset


private abbrev c := cell 395
private def rule (a b d e f : Bool) :=
  (395:ℕ).testBit (a.toNat+2*(b.toNat+d.toNat+e.toNat+f.toNat))
private def update (g : ℤ → ℤ → Bool) (x y : ℤ) :=
  rule (g x y) (g (x+1) y) (g (x-1) y) (g x (y+1)) (g x (y-1))
private lemma step (n : ℕ) (x y : ℤ) : c (n+1) x y =
    rule (c n x y) (c n (x+1) y) (c n (x-1) y) (c n x (y+1)) (c n x (y-1)) := rfl

private lemma mirror (n : ℕ) (x y : ℤ) :
    c n (-x) y=c n x y ∧ c n x (-y)=c n x y := by
  induction n generalizing x y with
  | zero => simp [c,cell]
  | succ n ih =>
    have a : ∀ u v w y z,rule u v w y z=rule u w v y z := by decide
    have b : ∀ u v w y z,rule u v w y z=rule u v w z y := by decide
    have e (u : ℤ) : -u+1= -(u-1) := by omega
    have f (u : ℤ) : -u-1= -(u+1) := by omega
    simp only [step,e,f,fun x y => (ih x y).1,fun x y => (ih x y).2]
    exact ⟨a _ _ _ _ _,b _ _ _ _ _⟩

private lemma absCell (n : ℕ) (x y : ℤ) :
    c n x.natAbs y.natAbs=c n x y := by
  rw [Int.natCast_natAbs,Int.natCast_natAbs]
  simp only [abs_eq_max_neg,max_def]
  split_ifs <;> simp only [mirror]

-- Canonical nonnegative coordinates allow the kernel to share cell evaluations.
private def atN (n : ℕ) (f : ℤ → Bool) :=
  Nat.casesOn (motive:=fun _ => Bool) n (f 0) (fun m => f m.succ)
private def sample (f : ℤ → ℤ → Bool) (x y : ℤ) :=
  atN x.natAbs fun i => atN y.natAbs fun j => f i j
private def board (n : ℕ) : ℤ → ℤ → Bool :=
  n.rec (motive:=fun _ => ℤ → ℤ → Bool) (c 0) fun _ f => update (sample f)
private lemma board_eq (n : ℕ) : board n=c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e (m : ℕ) (f : ℤ → Bool) : atN m f=f m := by cases m <;> rfl
    have h : sample (board n)=c n := by funext x y;simp only [sample,e,ih,absCell]
    change update (sample (board n))=_
    rw [h]
    rfl

private lemma swapC (n : ℕ) (x y : ℤ) : c n x y=c n y x := by
  induction n generalizing x y with
  | zero => simp [c,cell,and_comm]
  | succ n ih =>
    rw [step,step,ih x y,ih (x+1),ih (x-1),ih x (y+1),ih x (y-1)]
    exact (by decide : ∀ u v w a b,rule u v w a b=rule u a b v w) _ _ _ _ _

private lemma far (n : ℕ) (x y : ℤ) (h : n < x+y.natAbs) :
    c n x y=(n%2 == 1) := by
  induction n generalizing x y with
  | zero => simp [c,cell];omega
  | succ n ih =>
    rw [step,ih _ _ (by omega),ih _ _ (by omega),ih _ _ (by omega),
      ih _ _ (by omega),ih _ _ (by omega)]
    rcases (by omega : n%2=0 ∨ n%2=1) with h|h <;>
      rw [h,show (n+1)%2=1-n%2 by omega,h] <;> rfl

set_option maxHeartbeats 5000000 in
private lemma drag (n : ℕ) (hn : 16 ≤ n) (x y : ℤ) (h : (n:ℤ)+y.natAbs≤x+11) :
    c (n+8) (x+8) y=c n x y := by
  induction n,hn using Nat.le_induction generalizing x y with
  | base =>
    by_cases g : x+y.natAbs ≤ 16
    · have chk : ∀ i ∈ Icc (5:ℤ) 16,∀ j ∈ Icc (-5:ℤ) 5,
          16+j.natAbs ≤ i+11 → board 24 (i+8) j=board 16 i j := by decide +kernel
      simp only [board_eq] at chk
      exact chk x (mem_Icc.mpr (by omega)) y (mem_Icc.mpr (by omega)) (by omega)
    rw [far _ _ _ (by omega),far 16 x y (by omega)]
  | succ n hn ih =>
    rw [Nat.succ_add,step,step n x y,show x+8+1=x+1+8 by omega,show x+8-1=x-1+8 by omega,
      ih _ _ (by omega),ih _ _ (by omega),ih _ _ (by omega),ih _ _ (by omega),ih _ _ (by omega)]

-- Six phases, three rows of ten bits per phase, columns 2 to 9 repeat.
private def p (t : ℕ) (x y : ℤ) :=
  (971330600810634193731761980094338643167168100954046804:ℕ).testBit
    ((if x.natAbs<2 then t else t%2)*30+y.natAbs*10+if x.natAbs<2 then x.natAbs else 2+(x.natAbs-2)%8)

private def fill (t : ℕ) (u : Bool) (x y : ℤ) :=
  if y.natAbs≤2 then p t x y else if x.natAbs≤2 then p t y x else u

private lemma fit (t : ℕ) (h : t<6) (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (ly : y ≤ 2) (u : Bool) :
    update (fill t u) x y = p ((t+1)%6) x y := by
  have per (s : ℕ) (i j : ℤ) (g : 2 ≤ i) : p s (i+8) j=p s i j := by
    unfold p
    congr 1
    split_ifs <;> omega
  have f (i j : ℤ) (g : 2 ≤ i) (k : 3 ≤ i ∨ j.natAbs≤2) : fill t u (i+8) j=fill t u i j := by
    unfold fill
    split
    · exact per _ _ _ g
    rw [if_neg (by omega),if_neg (by omega)]
  suffices ∀ n : ℕ, update (fill t u) n y = p ((t+1)%6) n y by
    simpa [Int.toNat_of_nonneg hx] using this x.toNat
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases b : n ≤ 10
    · have z : ∀ r : Fin 6, ∀ i ∈ Icc (0:ℤ) 10,∀ j ∈ Icc (0:ℤ) 2,∀ v,
          update (fill r v) i j = p ((r.val+1)%6) i j := by decide +kernel
      exact z ⟨t,h⟩ n (mem_Icc.mpr (by omega)) y (mem_Icc.mpr ⟨hy,ly⟩) u
    obtain ⟨k,rfl⟩ : ∃ k,n=k+8 := ⟨n-8,by omega⟩
    rw [Nat.cast_add,Nat.cast_ofNat,per _ _ _ (by omega),← ih k (by omega)]
    simp (disch:=omega) only [update,show (k:ℤ)+8+1=k+1+8 by omega,show (k:ℤ)+8-1=k-1+8 by omega,f]

private lemma rep (t : ℕ) (x y : ℤ) (h : 2 ≤ x) : p ((t+8)%6) (x+8) y=p (t%6) x y := by
  unfold p
  congr 1
  split_ifs <;> omega

set_option maxHeartbeats 8000000 in
private lemma stripC (t : ℕ) (ht : 8 ≤ t) (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (g : x+7 ≤ t) (f : y≤2) : c t x y=p (t%6) x y := by
  induction t using Nat.strong_induction_on generalizing x y with
  | _ t ih =>
    by_cases k : t < 24
    · have q : ∀ n ∈ Ico (8:ℕ) 24,∀ i ∈ Icc (0:ℤ) 16,∀ j ∈ Icc (0:ℤ) 2,
          i+7≤n → board n i j=p (n%6) i j := by decide +kernel
      simp only [board_eq] at q
      exact q t (mem_Ico.mpr ⟨ht,k⟩) x (mem_Icc.mpr (by omega)) y (mem_Icc.mpr ⟨hy,f⟩) g
    by_cases a : x+10 ≤ t
    · obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      let u := c s x 3
      have eq (i j : ℤ) (b : -1 ≤ i) (d : i+7 ≤ s) (l : -1 ≤ j)
          (m : j ≤ 2 ∨ i=x ∧ j=3) : c s i j=fill (s%6) u i j := by
        unfold fill
        split
        · rw [← absCell s i j,ih s (by omega) (by omega) _ _ (by omega) (by omega) (by omega) (by omega)]
          simp only [p,Int.natAbs_natCast]
        split
        · rw [swapC,← absCell s j i,ih s (by omega) (by omega) _ _ (by omega) (by omega) (by omega) (by omega)]
          simp only [p,Int.natAbs_natCast]
        rw [show i=x by omega,show j=3 by omega]
      rw [step,show (s+1)%6=(s%6+1)%6 by omega,← fit _ (by omega) _ _ hx hy f u]
      simp (disch:=omega) only [update,eq]
    obtain ⟨s,rfl⟩ : ∃ s,t=s+8 := ⟨t-8,by omega⟩
    obtain ⟨z,rfl⟩ : ∃ z,x=z+8 := ⟨x-8,by omega⟩
    rw [drag _ (by omega) _ _ (by omega),rep _ _ _ (by omega),ih s (by omega) (by omega) _ _ (by omega) hy (by omega) f]

private lemma moveC (n i : ℕ) (h : 8 ≤ n) (hi : 2 ≤ i) (l : i ≤ n) :
    c (n+8) (i+8) 0=c n i 0 := by
  by_cases d : n < 16
  · have b : ∀ n ∈ Ico 8 16,∀ i ∈ Icc 2 n,board (n+8) (i+8) 0=board n i 0 := by decide +kernel
    simp only [board_eq] at b
    exact b n (mem_Ico.mpr ⟨h,d⟩) i (mem_Icc.mpr ⟨hi,l⟩)
  by_cases k : i+7 ≤ n
  · rw [stripC _ (by omega) _ _ (by omega) le_rfl (by omega) (by omega),
      stripC _ h _ _ (by omega) le_rfl (by omega) (by omega),rep _ _ _ (by omega)]
  exact drag n (by omega) _ _ (by omega)

private lemma readC (n : ℕ) : a n = ∑ i ∈ range (n+1),
    if c n i 0 then (10:ℤ)^i else 0 := by
  refine (sum_range_reflect _ _).symm.trans (sum_congr rfl fun i hi => ?_)
  have := mem_range.mp hi
  rw [show n-(n+1-1-i)=i by omega, show ((n+1-1-i:ℕ):ℤ)-n= -i by omega,← show c=cell 395 from rfl,(mirror _ _ _).1]

private def low (k t : ℕ) := ∑ i ∈ range k,
  if p (t%6) i 0 then (10:ℤ)^i else 0
private def err (t : ℕ) := low 10 (t+8)-100000000*low 2 t

private lemma diff (n : ℕ) (h : 8 ≤ n) :
    a (n+8)-100000000*a n=1*err n := by
  rw [readC,readC,show n+8+1=10+(n-1) by omega,show n+1=2+(n-1) by omega,
    sum_range_add,sum_range_add]
  have e : ∑ i ∈ range (n-1), (if c (n+8) (↑(10+i:ℕ)) 0 then (10:ℤ)^(10+i) else 0) =
      100000000*∑ i ∈ range (n-1), (if c n (↑(2+i:ℕ)) 0 then (10:ℤ)^(2+i) else 0) := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show (↑(10+i:ℕ):ℤ)=(↑(2+i:ℕ):ℤ)+8 by omega,moveC _ _ h (by omega) (by omega)]
    rw [show 10+i=8+(2+i) by omega,pow_add]
    split <;> ring
  have b (k r : ℕ) (z : r+2=n+k) (hr : 8 ≤ r) : (∑ i ∈ range k,
      if c r i 0 then (10:ℤ)^i else 0)=1*low k r := by
    unfold low
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [stripC _ hr _ _ (by omega) le_rfl (by omega) (by omega)]
    rw [one_mul]
  rw [e,b 10 _ (by omega) (by omega),b 2 _ (by omega) h,err]
  ring

private lemma recA : ∀ n : ℕ, 20 ≤ n → (a n : ℚ) = -a (n - 1) + a (n - 3) + a (n - 4) + 100000000 * a (n - 8) + 100000000 * a (n - 9) - 100000000 * a (n - 11) - 100000000 * a (n - 12) := by
  intro n hn
  obtain ⟨k,rfl⟩ : ∃ k,n=k+12 := ⟨n-12,by omega⟩
  have r : err (k+4)+err (k+3)=err (k+1)+err k := by
    have e (i : ℕ) : err (k+i)=err (k%6+i) := by
      simp only [err,low,show (k%6+i+8)%6=(k+i+8)%6 by omega,show (k%6+i)%6=(k+i)%6 by omega]
    rw [e,e 3,e 1,show err k=err (k%6) by simpa using e 0]
    exact (by decide +kernel : ∀ j : Fin 6,
      err (j.val+4)+err (j.val+3)=err (j.val+1)+err j) ⟨k%6,by omega⟩
  have f (i : ℕ) := diff (k+i) (by omega)
  simp (disch:=omega) [Nat.add_sub_assoc]
  norm_cast
  linear_combination f 4+f 3-f 1-f 0+r

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : type_of% @OMA.S_oeis_a281748.main := by
  refine ⟨recA,?_⟩
  have e (k n : ℕ) [k.AtLeastTwo] (φ : PowerSeries ℚ) :
      coeff n (ofNat(k)*φ)=ofNat(k)*coeff n φ := by rw [← map_ofNat C,coeff_C_mul]
  have x (n : ℕ) (φ : PowerSeries ℚ) : coeff n (X*φ)=if 1 ≤ n then coeff (n-1) φ else 0 := by
    simpa using coeff_X_pow_mul' φ 1 n
  ext n
  simp only [mul_comm (PowerSeries.mk _),sub_mul,add_mul,one_mul,mul_assoc,map_sub,map_add,
    neg_mul,map_neg,e,x,coeff_X_pow_mul',coeff_mk,coeff_X_pow,coeff_X,coeff_one]
  by_cases h : n < 20
  · simp only [readC,← board_eq]
    revert n
    decide +kernel
  simp (disch:=omega) only [if_pos,if_neg]
  linarith only [recA n (by omega)]
