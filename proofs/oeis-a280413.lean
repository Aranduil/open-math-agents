import OMAStatements.S_oeis_a280413

-- The moving boundary argument follows VestigeClub's A280414.
open OMA.S_oeis_a280413 PowerSeries Finset

private abbrev c := cell 262
private def rule (a b d e f : Bool) :=
  (262:ℕ).testBit (a.toNat+2*(b.toNat+d.toNat+e.toNat+f.toNat))
private def update (g : ℤ → ℤ → Bool) (x y : ℤ) :=
  rule (g x y) (g (x+1) y) (g (x-1) y) (g x (y+1)) (g x (y-1))
private lemma step (n : ℕ) (x y : ℤ) : c (n+1) x y =
    rule (c n x y) (c n (x+1) y) (c n (x-1) y) (c n x (y+1)) (c n x (y-1)) := rfl

private lemma far (n : ℕ) (x y : ℤ) (h : n < x.natAbs ∨ n < y.natAbs) :
    c n x y=false := by
  induction n generalizing x y with
  | zero => simp [c,cell];omega
  | succ n ih =>
    rw [step,ih _ _ (by omega),ih _ _ (by omega),ih _ _ (by omega),
      ih _ _ (by omega),ih _ _ (by omega)]
    rfl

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
  n.rec (motive:=fun _ => ℤ → ℤ → Bool) (c 0) fun t f x y =>
    if t+1 < x.natAbs ∨ t+1 < y.natAbs then false else update (sample f) x y

private lemma board_eq (n : ℕ) : board n=c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e (m : ℕ) (f : ℤ → Bool) : atN m f=f m := by cases m <;> rfl
    have h : sample (board n)=c n := by funext x y;simp only [sample,e,ih,absCell]
    funext x y
    change (if n+1 < x.natAbs ∨ n+1 < y.natAbs then false else update (sample (board n)) x y)=_
    rw [h]
    split
    next p => exact (far _ _ _ p).symm
    rfl

-- At depths through 3 the same pattern recurs after four steps.
private lemma drag (n : ℕ) (hn : 2 ≤ n) (x y : ℤ) (h : (n:ℤ)≤x+3) :
    c (n+4) (x+4) y=c n x y := by
  induction n,hn using Nat.le_induction generalizing x y with
  | base =>
    by_cases g : x ≤ 2 ∧ -6 ≤ y ∧ y ≤ 6
    · have chk : ∀ i ∈ Icc (-1:ℤ) 2,∀ j ∈ Icc (-6:ℤ) 6,
          board 6 (i+4) j=board 2 i j := by decide +kernel
      simp only [board_eq] at chk
      exact chk x (mem_Icc.mpr (by omega)) y (mem_Icc.mpr (by omega))
    rw [far _ _ _ (by omega),far 2 x y (by omega)]
  | succ n hn ih =>
    rw [Nat.succ_add,step,step n x y,show x+4+1=x+1+4 by omega,show x+4-1=x-1+4 by omega,
      ih _ _ (by omega),ih _ _ (by omega),ih _ _ (by omega),ih _ _ (by omega),ih _ _ (by omega)]

private def rim (n : ℕ) : Prop :=
  c n n 0=true ∧ c n (n-1) 0=decide (n%2=1) ∧ c n (n-2) 0=decide (n%2=1) ∧
  c n (n-3) 0=false ∧ (n%2=1 → c n (n-3) 1=true)

private lemma edge (n : ℕ) (hn : 2 ≤ n) : rim n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases g : n ≤ 5
    · interval_cases n <;> unfold rim <;> simp only [← board_eq] <;> decide +kernel
    obtain ⟨k,rfl⟩ : ∃ k,n=k+4 := ⟨n-4,by omega⟩
    have r (i j : ℤ) (h : i ≤ 3) : c (k+4) ((k:ℤ)+4-i) j=c k (k-i) j := by
      rw [show (k:ℤ)+4-i=k-i+4 by omega,drag _ (by omega) _ _ (by omega)]
    unfold rim
    push_cast
    rw [drag _ (by omega) _ _ (by omega),r 1 0 (by decide),r 2 0 (by decide),r 3 0 (by decide),
      r 3 1 (by decide),show (k+4)%2=k%2 by omega]
    exact ih k (by omega) (by omega)

-- Away from the boundary the two vertical neighbors agree. An isolated
-- pair cannot switch a dark horizontal triple on under Rule 262.
set_option maxHeartbeats 7000000 in
private lemma dark (n : ℕ) (hn : 30 ≤ n) (x : ℤ) (hx : x.natAbs+3 ≤ n) : c n x 0=false := by
  induction n,hn using Nat.le_induction generalizing x with
  | base =>
    have t : ∀ i ∈ Icc (0:ℤ) 27,board 30 i 0=false := by decide +kernel
    rw [← absCell,← board_eq]
    exact t _ (mem_Icc.mpr (by omega))
  | succ n hn ih =>
    have go (u : ℤ) (h : 0 ≤ u) (g : u+2 ≤ n) : c (n+1) u 0=false := by
      by_cases a : u+2=n
      · rw [show u=↑(n+1:ℕ)-3 by omega]
        exact (edge _ (by omega)).2.2.2.1
      rw [step,ih u (by omega),ih (u-1) (by omega),show (0:ℤ)+1=1 by rfl,
        show (0:ℤ)-1= -1 by rfl,(mirror n u 1).2]
      have f : ∀ b : Bool,rule false false false b b=false := by decide
      by_cases b : u+3=n
      · obtain ⟨_,_,p,_,q⟩ := edge n (by omega)
        rw [show u+1=(n:ℤ)-2 by omega,p,show u=(n:ℤ)-3 by omega]
        by_cases r : n%2=1
        · rw [q r,decide_eq_true r];rfl
        rw [decide_eq_false r,f]
      rw [ih (u+1) (by omega),f]
    rw [← absCell]
    exact go _ (by omega) (by omega)

private lemma shift (n : ℕ) (hn : 30 ≤ n) (i : ℕ) (hi : i ≤ n) :
    c (n+2) (↑(n+2:ℕ)-i) 0=c n ((n:ℤ)-i) 0 := by
  obtain ⟨a,b,d,_⟩ := edge n (by omega)
  obtain ⟨u,v,w,_⟩ := edge (n+2) (by omega)
  rw [show (n+2)%2=n%2 by omega] at v w
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ 3 ≤ i by omega) with rfl|rfl|rfl|e
  · simpa using u.trans a.symm
  · simpa using v.trans b.symm
  · simpa using w.trans d.symm
  rw [dark _ (by omega) _ (by omega),dark _ hn _ (by omega)]

private lemma read (n : ℕ) : a n =
    ∑ i ∈ range (n+1),if c n ((n:ℤ)-i) 0 then (10:ℤ)^(n-i) else 0 := by
  unfold a
  refine sum_congr rfl fun i _ => ?_
  rw [show (i:ℤ)-n= -((n:ℤ)-i) by omega]
  simp only [(mirror _ _ _).1]


private lemma recA (n : ℕ) (hn : 30 ≤ n) : a (n+2)=100*a n := by
  rw [read,read,show n+2+1=n+1+2 by omega,sum_range_add]
  have h : (∑ j ∈ range 2, if c (n+2) (↑(n+2:ℕ)-↑(n+1+j)) 0 then
      (10:ℤ)^(n+2-(n+1+j)) else 0)=0 := by
    refine sum_eq_zero fun j hj => ?_
    have := mem_range.mp hj
    rw [dark _ (by omega) _ (by omega)]
    rfl
  rw [h,add_zero,mul_sum]
  refine sum_congr rfl fun i g => ?_
  have hi : i ≤ n := Nat.le_of_lt_succ (mem_range.mp g)
  rw [shift _ hn _ hi]
  rw [show n+2-i=n-i+2 by omega,pow_add]
  split <;> ring

private lemma scalar (n k : ℕ) [k.AtLeastTwo] (p : PowerSeries ℚ) :
    coeff n (ofNat(k)*p)=ofNat(k)*coeff n p := by
  rw [← map_ofNat (C (R:=ℚ)) k,coeff_C_mul]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : type_of% @OMA.S_oeis_a280413.main := by
  have e (n : ℕ) (hn : 32 ≤ n) : (a n:ℚ)=100*(a (n-2):ℚ) := by
    obtain ⟨k,rfl⟩ : ∃ k,n=k+2 := ⟨n-2,by omega⟩
    rw [recA _ (by omega),Nat.add_sub_cancel]
    norm_num
  refine ⟨e,?_⟩
  rw [mul_comm (PowerSeries.mk (R:=ℚ) _)]
  ext n
  simp only [sub_mul,mul_assoc,one_mul,map_add,map_sub,
    scalar,coeff_X_pow_mul',coeff_X_pow,coeff_X,coeff_one,coeff_mk]
  by_cases h : n < 32
  · simp only [read,← board_eq]
    revert n
    decide +kernel
  simp (disch:=omega) only [if_pos,if_neg]
  linarith only [e n (by omega)]
