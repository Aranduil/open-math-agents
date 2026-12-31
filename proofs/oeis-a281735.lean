import OMAStatements.S_oeis_a281735

open OMA.S_oeis_a281735 Finset PowerSeries

-- Up to time 31 the relevant portion of the grid fits in a
-- 128-column bit array. Update all entries in parallel.
private def update (c a b d e : ℕ) : ℕ :=
  let p := a ^^^ b ^^^ d ^^^ e
  let three := ((a ^^^ b) &&& d &&& e) ||| ((d ^^^ e) &&& a &&& b)
  let born := (p ^^^ three) ||| (a &&& b &&& d &&& e)
  (born ^^^ (born &&& c)) ||| (c &&& three) |||
    (c ^^^ (c &&& (a ||| b ||| d ||| e)))

private def G : ℕ → ℕ
  | 0 => 2^8256
  | n+1 => update (G n) (G n >>> 1) (G n <<< 1) (G n >>> 128) (G n <<< 128)

private abbrev c := cell 390
private def bit (t : ℕ) (x y : ℤ) := (G t).testBit (x+128*y+8256).toNat

private theorem eval (t : ℕ) (x y : ℤ) (h : x.natAbs+y.natAbs+t < 64) :
    c t x y = bit t x y := by
  induction t generalizing x y with
  | zero =>
    simp only [c,cell,bit,G,Nat.testBit_two_pow,decide_eq_decide]
    omega
  | succ t ih =>
    obtain ⟨m,e⟩ : ∃ m : ℕ,x+128*y+8256=m+128 := ⟨(x+128*y+8128).toNat,by omega⟩
    simp only [c,cell] at ih ⊢
    rw [ih _ _ (by omega),ih _ _ (by omega),ih _ _ (by omega),ih _ _ (by omega),ih _ _ (by omega)]
    simp only [bit,e,G,update,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,
      Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
      show (x+1+128*y+8256).toNat=m+129 by omega,
      show (x-1+128*y+8256).toNat=m+127 by omega,
      show (x+128*(y+1)+8256).toNat=m+256 by omega,
      show (x+128*(y-1)+8256).toNat=m by omega,show ((m:ℤ)+128).toNat=m+128 by omega,
      show 1+(m+128)=m+129 by omega,show 128+(m+128)=m+256 by omega,
      show m+128-1=m+127 by omega,show m+128-128=m by omega,
      show 1 ≤ m+128 by omega,show 128 ≤ m+128 by omega,decide_true,Bool.true_and]
    generalize (G t).testBit (m+128) = a, (G t).testBit (m+129) = b,
      (G t).testBit (m+127) = d, (G t).testBit (m+256) = u, (G t).testBit m = v
    revert a b d u v
    decide

private theorem mirror (t : ℕ) (x y : ℤ) :
    c t (-x) y = c t x y ∧ c t x (-y) = c t x y := by
  induction t generalizing x y with
  | zero => simp [c,cell]
  | succ n ih =>
    simp only [c,cell] at ih ⊢
    simp only [show -x+1=-(x-1) by ring,show -x-1=-(x+1) by ring,
      show -y+1=-(y-1) by ring,show -y-1=-(y+1) by ring,
      fun i j => (ih i j).1, fun i j => (ih i j).2,add_comm,add_left_comm,and_self]

private theorem outside (t : ℕ) (x y : ℤ) (h : t < x+y.natAbs) : c t x y = false := by
  induction t generalizing x y with
  | zero => simp [c,cell]; omega
  | succ n ih =>
    simp only [c,cell] at ih ⊢
    rw [ih _ _ (by omega),ih _ _ (by omega),ih _ _ (by omega),ih _ _ (by omega),ih _ _ (by omega)]
    rfl

-- The cone at distance at most four from the right edge evolves
-- autonomously. A four-step shift preserves it from time five on.
private theorem cone (t : ℕ) (ht : 5 ≤ t) (x y : ℤ) (h : t+y.natAbs ≤ x+4) :
    c (t+4) (x+4) y = c t x y := by
  induction t, ht using Nat.le_induction generalizing x y with
  | base =>
    by_cases g : (5:ℤ) < x+y.natAbs
    · rw [outside _ _ _ (by omega),outside _ _ _ g]
    rw [eval _ _ _ (by omega),eval _ _ _ (by omega)]
    have e : ∀ i ∈ Icc (1:ℤ) 5, ∀ j ∈ Icc (-2:ℤ) 2, (5:ℤ)+j.natAbs ≤ i+4 →
        bit 9 (i+4) j = bit 5 i j := by decide +kernel
    exact e x (mem_Icc.mpr (by omega)) y (mem_Icc.mpr (by omega)) h
  | succ t _ ih =>
    rw [show t+1+4=t+4+1 by omega]
    generalize t+4 = u at ih ⊢
    simp only [c,cell] at ih ⊢
    rw [show x+4+1=x+1+4 by omega,show x+4-1=x-1+4 by omega,
      ih _ _ (by omega),ih _ _ (by omega),ih _ _ (by omega),ih _ _ (by omega),ih _ _ (by omega)]

private theorem axis (t : ℕ) (ht : 24 ≤ t) (x : ℤ) (hx : x.natAbs ≤ t) :
    c t x 0 = decide (x.natAbs=t ∨ (t%2=1 ∧ t ≤ x.natAbs+2)) := by
  induction t using Nat.strong_induction_on generalizing x with
  | h t ih =>
    by_cases h : t < 28
    · rw [eval _ _ _ (by omega)]
      have e : ∀ n ∈ Icc 24 27, ∀ i ∈ Icc (-27:ℤ) 27, i.natAbs ≤ n →
          bit n i 0 = decide (i.natAbs=n ∨ (n%2=1 ∧ n ≤ i.natAbs+2)) := by decide +kernel
      exact e t (mem_Icc.mpr (by omega)) x (mem_Icc.mpr (by omega)) hx
    by_cases k : t ≤ x.natAbs+4
    · obtain ⟨m,rfl⟩ : ∃ m,t=m+4 := ⟨t-4,by omega⟩
      have e : c (m+4) x 0 = c (m+4) (↑x.natAbs-4+4) 0 := by
        by_cases r : x < 0
        · rw [show (↑x.natAbs:ℤ)-4+4= -x by omega,(mirror _ _ _).1]
        rw [show (↑x.natAbs:ℤ)-4+4=x by omega]
      rw [e,cone _ (by omega) _ _ (by omega),ih m (by omega) (by omega) _ (by omega),decide_eq_decide]
      omega
    obtain ⟨n,rfl⟩ : ∃ n,t=n+1 := ⟨t-1,by omega⟩
    have z (i : ℤ) (lo : x-1 ≤ i) (hi : i ≤ x+1) : c n i 0 = false := by
      rw [ih n (by omega) (by omega) _ (by omega),decide_eq_false (by omega)]
    have v : c n x (0-1) = c n x (0+1) := (mirror n x 1).2
    simp only [c,cell] at z v ⊢
    rw [z _ (by omega) (by omega),z _ (by omega) (by omega),z _ (by omega) (by omega),
      v,decide_eq_false (by omega)]
    cases cell 390 n x (0+1) <;> rfl

private theorem small (n : ℕ) (hn : n < 26) :
    a n = [1,11,100,1110,
      10001,111001,1000001,11100011,
      100000100,1110001110,10000000001,111000000001,
      1000000000001,11100000000001,100000000000001,1110000000000001,
      10000000000000001,111000000000000001,1000000000000000001,11100000000000000001,
      100000000000000000001,1110000000000000000001,10000000000000000000001,111000000000000000000011,
      1000000000000000000000000,11100000000000000000000000][n]?.getD 0 := by
  have h (i : ℕ) (hi : i ∈ range (n+1)) :
      cell 390 n ((i:ℤ)-n) 0 = bit n (i-n) 0 := by
    have := mem_range.mp hi
    exact eval _ _ _ (by omega)
  unfold a
  rw [sum_congr rfl (fun i hi => congrArg (fun b : Bool => if b then (10:ℤ)^(n-i) else 0) (h i hi))]
  interval_cases n <;> decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a281735.main := by
  have recn (n : ℕ) (h : 26 ≤ n) : (a n : ℚ) = 100*a (n-2) := by
    obtain ⟨t,rfl⟩ : ∃ t,n=t+2 := ⟨n-2,by omega⟩
    rw [Nat.add_sub_cancel]
    suffices a (t+2) = 100*a t by exact_mod_cast this
    unfold a
    rw [show t+2+1=t+1+2 by omega,sum_range_add,mul_sum]
    have ax := axis
    unfold c at ax
    have last (i : ℕ) (hi : i ∈ range 2) :
        (if cell 390 (t+2) ((↑(t+1+i:ℕ):ℤ)-↑(t+2:ℕ)) 0 then (10:ℤ)^(t+2-(t+1+i)) else 0) = 0 := by
      have := mem_range.mp hi
      rw [ax _ (by omega) _ (by omega),decide_eq_false (by omega)]; rfl
    rw [sum_eq_zero last,add_zero]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [ax _ (by omega) _ (by omega),ax t (by omega) _ (by omega),
      show t+2-i=t-i+2 by omega,pow_add]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  refine ⟨recn,?_⟩
  ext n
  simp only [mul_sub,mul_one,← mul_assoc,map_sub,map_add,
    ← map_ofNat (C : ℚ →+* _),coeff_mul_X_pow',coeff_mul_C,coeff_mk,
    coeff_C_mul,coeff_X,coeff_X_pow,coeff_one,coeff_C]
  by_cases h : n < 26
  · interval_cases n <;> simp (disch := decide) [small] <;> norm_num
  · simp (disch := omega) only [if_pos,if_neg]
    linarith [recn n (by omega)]
