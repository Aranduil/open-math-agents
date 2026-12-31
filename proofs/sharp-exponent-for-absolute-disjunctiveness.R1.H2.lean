import OMAReductions.R_sharp_exponent_for_absolute_disjunctiveness_R1
import Mathlib

/-!
Finite reserve calculation, checked by the kernel on blocks of bases.

For fixed n all bounds are monotone in b, so one test handles a whole block lo ≤ b ≤ hi.
Rounds are T i = ⌊S (27/26)^i⌋, G i = ⌊7 w / 50⌋ and F i = w - G i with w = T (i+1) - T i.
Logarithms are enclosed by lg x = log2 (x^1024), and c₀ by 339/292 ≤ c₀ ≤ 238/205.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_sharp_exponent_for_absolute_disjunctiveness_R1_H2

open OMA.S_sharp_exponent_for_absolute_disjunctiveness
open Finset

def pw (x n : ℕ) : ℕ := Nat.pow x n
theorem pw_eq (x n : ℕ) : pw x n = x^n := rfl

/-- Binary search for the bit length, in steps the kernel evaluates directly. -/
def lgo (y : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | k+1, a => bif Nat.ble (pw 2 (a+pw 2 k)) y then lgo y k (a+pw 2 k) else lgo y k a

def lg (x : ℕ) : ℕ :=
  bif Nat.ble 18446744073709551616 x then Nat.log2 (pw x 1024) else lgo (pw x 1024) 16 0
def T (i : ℕ) : ℕ := 33554432 * pw 27 i / pw 26 i
def G (i : ℕ) : ℕ := 7 * (T (i+1) - T i) / 50
def F (i : ℕ) : ℕ := T (i+1) - T i - G i
def gs (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => gs b k + pw b (k+1)

def feeB (n hi v : ℕ) : ℕ :=
  if v = 0 then 0 else (v*n+1)*(lg hi+1)/1024+4

def below (th n hi : ℕ) : Bool :=
  Nat.ble (pw (pw hi n) 238) (pw (th*1024/(lg hi+1)) 205)

def cutoff (n hi : ℕ) : ℕ :=
  if below 402653184 n hi = true then
    47*33554432*1024*1024*1442695/(50*pw hi n*(lg hi+1)*1000000) else 0

def decay (n lo hi u s h : ℕ) : ℕ :=
  (((43*(T u-33554432)/50-2*u*(hi+n+32))*1024/(lg hi+1)-u*(n+1))*(pw lo (h-1)*(lo-1))*1024*1442695)
    /(pw hi n*(pw lo (h-1)*(lo-1)+s)*1000000)

def JJ (hi s h : ℕ) : ℕ := (2*s-1)*gs hi (h-1)+(s-1)

def moment (n lo hi u v s h : ℕ) : Bool :=
  Nat.ble 1 h && (Nat.ble h n && (Nat.ble (2*u*(hi+n+32)) (43*(T u-33554432)/50) &&
  (Nat.ble (u*(n+1)) ((43*(T u-33554432)/50-2*u*(hi+n+32))*1024/(lg hi+1)) &&
  (Nat.ble (JJ hi s h) v &&
  Nat.ble (lg (pw hi n)+1+(25600/s+1))
    (cutoff n hi+decay n lo hi u s h+lg (v+1-JJ hi s h))))))

def due (n lo u : ℕ) : Bool :=
  Nat.ble (pw (T u*1024/lg lo+1) 292) (pw (pw lo n) 339)

structure Blk where
  n : ℕ
  lo : ℕ
  hi : ℕ
  u : ℕ
  v : ℕ
  s : ℕ
  h : ℕ

def okB (B : Blk) : Bool :=
  Nat.ble 2 B.n && (Nat.ble 2 B.lo && (Nat.ble 1 B.u && (Nat.ble B.u 500 &&
  bif Nat.beq B.h 99 then Nat.beq B.u 1 && (Nat.beq B.v 0 && below 34844987 B.n B.hi)
  else due B.n B.lo B.u &&
    (bif Nat.beq B.s 0 then Nat.ble (lg (pw B.hi B.n)+1) (cutoff B.n B.hi+lg (B.v+1))
    else moment B.n B.lo B.hi B.u B.v B.s B.h))))

/-- The exact demand of the step for a single pair. -/
def Good (j : ℕ × ℕ) (u v f : ℕ) : Prop :=
    let b := j.1
    let n := j.2
    let L := ⌊(b:ℝ)^((n:ℝ)*c₀)⌋₊
    let D := ⌊(L:ℝ)*Real.logb 2 b⌋₊
    let B := if D < 34844987 then 0 else if D < 402653184 then
      ⌊(b:ℝ)^n*Real.exp (-(47*33554432)/(50*(b:ℝ)^n*Real.logb 2 b))⌋₊
    else b^n
    let g := b+n+32
    let k := ((↑(∑ i ∈ range u, min (D-T i) (F i)):ℝ)-u*(2*(g:ℝ)))/Real.logb 2 b-u*(n+1:ℝ)
    1 ≤ u ∧ u ≤ 500 ∧
    (v = 0 ∨ ((((v*n+1:ℕ):ℝ)*Real.logb 2 b)+3 ≤ f ∧
      (T u:ℝ) ≤ L*Real.logb 2 b)) ∧
    (B ≤ v ∨ ∃ s h : ℕ, 1 ≤ s ∧ 1 ≤ h ∧ h ≤ n ∧
      let J := (2*s-1)*(∑ r ∈ Ico 1 h, b^r)+(s-1)
      let A := b^(h-1)*(b-1)
      let rate := (s:ℝ)*A/((b:ℝ)^n*(A+s : ℝ))
      J ≤ v ∧ 2*((B^s:ℕ):ℝ)*Real.exp (-k*rate)/((v+1-J)^s:ℕ) ≤ 1/2^24)

theorem lgo_ok (y : ℕ) : ∀ k a, 2^a ≤ y → y < 2^(a+2^k) →
    2^(lgo y k a) ≤ y ∧ y < 2^(lgo y k a+1)
  | 0, a, h1, h2 => ⟨h1, by rw [pow_zero] at h2; exact h2⟩
  | k+1, a, h1, h2 => by
    unfold lgo
    rw [pw_eq, pw_eq]
    cases h : Nat.ble (2^(a+2^k)) y with
    | true =>
      rw [cond_true]
      refine lgo_ok y k _ (Nat.le_of_ble_eq_true h) ?_
      rwa [add_assoc, ← two_mul, ← pow_succ']
    | false =>
      rw [cond_false]
      refine lgo_ok y k _ h1 ?_
      by_contra hh
      rw [Nat.ble_eq_true_of_le (not_lt.mp hh)] at h
      exact Bool.noConfusion h

theorem lg_cap {x : ℕ} (h : x < 18446744073709551616) : x^1024 < 2^(0+2^16) := by
  have h1 : x < 2^64 := h.trans_eq (by norm_num)
  have h2 := Nat.pow_lt_pow_left h1 (by norm_num : 1024 ≠ 0)
  rw [← pow_mul] at h2
  exact h2.trans_eq (congrArg (fun k => 2^k) (by norm_num))

theorem lg_spec {x : ℕ} (hx : 1 ≤ x) : 2^(lg x) ≤ x^1024 ∧ x^1024 < 2^(lg x+1) := by
  have hp : 0 < x^1024 := Nat.pow_pos hx
  unfold lg
  rw [pw_eq x 1024]
  cases h : Nat.ble 18446744073709551616 x with
  | true =>
    rw [cond_true]
    exact ⟨Nat.log2_self_le hp.ne', Nat.lt_log2_self⟩
  | false =>
    rw [cond_false]
    refine lgo_ok _ 16 0 (by rw [pow_zero]; exact hp) (lg_cap ?_)
    by_contra hh
    rw [Nat.ble_eq_true_of_le (not_lt.mp hh)] at h
    exact Bool.noConfusion h

theorem lg_lo {x : ℕ} (hx : 1 ≤ x) : (lg x:ℝ) ≤ 1024*Real.logb 2 x := by
  have h := (lg_spec hx).1
  have h' : (2:ℝ)^(lg x) ≤ (x:ℝ)^1024 := by exact_mod_cast h
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h'
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at this
  push_cast at this
  linarith

theorem lg_hi {x : ℕ} (hx : 1 ≤ x) : 1024*Real.logb 2 x < lg x+1 := by
  have h := (lg_spec hx).2
  have h' : (x:ℝ)^1024 < (2:ℝ)^(lg x+1) := by exact_mod_cast h
  have := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) h'
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at this
  push_cast at this
  linarith

theorem pow_a : (4:ℝ)^339 ≤ 5^292 := by
  have h := Nat.le_of_ble_eq_true (by decide +kernel : Nat.ble (pw 4 339) (pw 5 292) = true)
  rw [pw_eq, pw_eq] at h
  exact_mod_cast h

theorem pow_b : (5:ℝ)^205 ≤ 4^238 := by
  have h := Nat.le_of_ble_eq_true (by decide +kernel : Nat.ble (pw 5 205) (pw 4 238) = true)
  rw [pw_eq, pw_eq] at h
  exact_mod_cast h

theorem c_lo : (339/292:ℝ) ≤ c₀ := by
  unfold c₀
  rw [le_div_iff₀ (Real.log_pos (by norm_num))]
  have : Real.log ((4:ℝ)^339) ≤ Real.log ((5:ℝ)^292) :=
    Real.log_le_log (by positivity) pow_a
  rw [Real.log_pow, Real.log_pow] at this
  push_cast at this
  linarith

theorem c_hi : c₀ ≤ (238/205:ℝ) := by
  unfold c₀
  rw [div_le_iff₀ (Real.log_pos (by norm_num))]
  have : Real.log ((5:ℝ)^205) ≤ Real.log ((4:ℝ)^238) :=
    Real.log_le_log (by positivity) pow_b
  rw [Real.log_pow, Real.log_pow] at this
  push_cast at this
  linarith

theorem pow_low {x N b n : ℕ} (hb : 2 ≤ b) (hN : N ≤ b^n) (h : x^292 ≤ N^339) :
    (x:ℝ) ≤ (b:ℝ)^((n:ℝ)*c₀) := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have h1 : (x:ℝ)^292 ≤ ((b:ℝ)^n)^339 := by
    exact_mod_cast h.trans (Nat.pow_le_pow_left hN _)
  have h2 : ((b:ℝ)^n)^339 ≤ ((b:ℝ)^((n:ℝ)*c₀))^292 := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le hb'
    push_cast
    have := c_lo
    nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) n)]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) (h1.trans h2)

theorem pow_high {x N b n : ℕ} (hb : 2 ≤ b) (hN : b^n ≤ N) (h : N^238 ≤ x^205) :
    (b:ℝ)^((n:ℝ)*c₀) ≤ x := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have h1 : ((b:ℝ)^n)^238 ≤ (x:ℝ)^205 := by
    exact_mod_cast (Nat.pow_le_pow_left hN _).trans h
  have h2 : ((b:ℝ)^((n:ℝ)*c₀))^205 ≤ ((b:ℝ)^n)^238 := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le hb'
    push_cast
    have := c_hi
    nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) n)]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) (h2.trans h1)

theorem E_one {b : ℕ} (hb : 2 ≤ b) : 1 ≤ Real.logb 2 b := by
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
    (by exact_mod_cast hb : (2:ℝ) ≤ b)
  rwa [Real.logb_self_eq_one (by norm_num)] at this

theorem E_hi {b hi : ℕ} (hb : 2 ≤ b) (h : b ≤ hi) : 1024*Real.logb 2 b < lg hi+1 := by
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
    (by exact_mod_cast h : (b:ℝ) ≤ hi)
  have := lg_hi (by omega : 1 ≤ hi)
  linarith

theorem E_lo {b lo : ℕ} (hl : 2 ≤ lo) (h : lo ≤ b) : (lg lo:ℝ) ≤ 1024*Real.logb 2 b := by
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
    (by exact_mod_cast h : (lo:ℝ) ≤ b)
  have := lg_lo (by omega : 1 ≤ lo)
  linarith

theorem below_ok {th n b hi : ℕ} (hb : 2 ≤ b) (h : b ≤ hi) (hc : below th n hi = true) :
    ⌊(⌊(b:ℝ)^((n:ℝ)*c₀)⌋₊:ℝ)*Real.logb 2 b⌋₊ < th := by
  have hc := Nat.le_of_ble_eq_true hc
  rw [pw_eq, pw_eq, pw_eq] at hc
  have h1 := pow_high hb (Nat.pow_le_pow_left h n) hc
  have hE := E_hi hb h
  have hE1 := E_one hb
  set x := th*1024/(lg hi+1) with hx
  have hx' : x*(lg hi+1) ≤ th*1024 := Nat.div_mul_le_self _ _
  have hx'' : (x:ℝ)*(lg hi+1) ≤ th*1024 := by exact_mod_cast hx'
  have hp : (0:ℝ) < (b:ℝ)^((n:ℝ)*c₀) := Real.rpow_pos_of_pos (by positivity) _
  have hxp : (0:ℝ) < x := hp.trans_le h1
  have hL := (Nat.floor_le hp.le).trans h1
  rw [Nat.floor_lt (by positivity)]
  have a1 := mul_le_mul_of_nonneg_right hL (by linarith : (0:ℝ) ≤ Real.logb 2 b)
  have a2 := mul_lt_mul_of_pos_left hE hxp
  linarith

theorem due_ok {n b lo u : ℕ} (hl : 2 ≤ lo) (h : lo ≤ b) (hc : due n lo u = true) :
    (T u:ℝ) ≤ (⌊(b:ℝ)^((n:ℝ)*c₀)⌋₊:ℝ)*Real.logb 2 b := by
  have hc := Nat.le_of_ble_eq_true hc
  rw [pw_eq, pw_eq, pw_eq] at hc
  have h1 := pow_low (by omega : 2 ≤ b) (Nat.pow_le_pow_left h n) hc
  have hE := E_lo hl h
  have hl1 := E_one hl
  have hl2 := lg_hi (by omega : 1 ≤ lo)
  have hpos : 0 < lg lo := by
    have : (0:ℝ) < lg lo := by linarith
    exact_mod_cast this
  have h2 := Nat.le_floor h1
  have h3 : T u*1024 < (T u*1024/lg lo+1)*lg lo := by
    have := Nat.lt_div_mul_add (a := T u*1024) hpos
    linarith
  have h4 := h3.le.trans (Nat.mul_le_mul_right _ h2)
  have h5 : (T u:ℝ)*1024 ≤ (⌊(b:ℝ)^((n:ℝ)*c₀)⌋₊:ℝ)*lg lo := by exact_mod_cast h4
  have h6 := mul_le_mul_of_nonneg_left hE
    (Nat.cast_nonneg (α := ℝ) ⌊(b:ℝ)^((n:ℝ)*c₀)⌋₊)
  linarith

theorem T_step (i : ℕ) : T i ≤ T (i+1) := by
  unfold T
  simp only [pw_eq]
  rw [Nat.le_div_iff_mul_le (by positivity), pow_succ, ← mul_assoc]
  calc _ ≤ 33554432*27^i*26 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ ≤ _ := by rw [pow_succ, ← mul_assoc]; exact Nat.mul_le_mul_left _ (by norm_num)

theorem T_mono : Monotone T := monotone_nat_of_le_succ T_step
theorem T_zero : T 0 = 33554432 := by decide +kernel

theorem FG (i : ℕ) : T i+F i+G i = T (i+1) ∧ 43*G i ≤ 7*F i := by
  have := T_step i
  have h : 50*G i ≤ 7*(T (i+1)-T i) := by unfold G; omega
  unfold F
  omega

theorem free_sum {D u : ℕ} (h : T u ≤ D) :
    43*(T u-33554432)/50 ≤ ∑ i ∈ range u, min (D-T i) (F i) := by
  have key : ∀ m ≤ u, 43*(T m-33554432) ≤ 50*∑ i ∈ range m, min (D-T i) (F i) := by
    intro m
    induction m with
    | zero => intro _; rw [T_zero]; simp
    | succ m ih =>
      intro hm
      have h0 := ih (by omega)
      have h1 := FG m
      have h2 := T_mono hm
      have h3 := T_mono (Nat.zero_le m)
      rw [T_zero] at h3
      rw [sum_range_succ, min_eq_right (by omega)]
      generalize ∑ i ∈ range m, min (D-T i) (F i) = X at *
      generalize T m = t at *
      generalize T (m+1) = t' at *
      generalize F m = f at *
      generalize G m = g at *
      clear ih
      generalize 33554432 = S at *
      omega
  have := key u le_rfl
  omega

theorem two_rpow (y : ℝ) : (2:ℝ)^y = Real.exp (Real.log 2*y) :=
  Real.rpow_def_of_pos (by norm_num) y

theorem le_two_rpow {x : ℕ} (hx : 1 ≤ x) : (2:ℝ)^((lg x:ℝ)/1024) ≤ x := by
  have h := lg_lo hx
  calc _ ≤ (2:ℝ)^(Real.logb 2 x) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = x := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)

theorem lt_two_rpow {x : ℕ} (hx : 1 ≤ x) : (x:ℝ) < (2:ℝ)^(((lg x:ℝ)+1)/1024) := by
  have h := lg_hi hx
  calc (x:ℝ) = (2:ℝ)^(Real.logb 2 x) :=
        (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
    _ < _ := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)

theorem log2_c : Real.log 2*1442695 ≤ 1000000 := by
  have := Real.log_two_lt_d9
  linarith

theorem floor_real (a c : ℕ) : ((a/c:ℕ):ℝ) ≤ (a:ℝ)/c := Nat.cast_div_le

theorem B_bound {n b hi : ℕ} (hb : 2 ≤ b) (h : b ≤ hi) :
    let L := ⌊(b:ℝ)^((n:ℝ)*c₀)⌋₊
    let D := ⌊(L:ℝ)*Real.logb 2 b⌋₊
    ((if D < 34844987 then 0 else if D < 402653184 then
      ⌊(b:ℝ)^n*Real.exp (-(47*33554432)/(50*(b:ℝ)^n*Real.logb 2 b))⌋₊
    else b^n : ℕ):ℝ) < (2:ℝ)^(((lg (hi^n):ℝ)+1-cutoff n hi)/1024) := by
  intro L D
  have hbp : (0:ℝ) < b := by positivity
  have hNp : (0:ℝ) < (b:ℝ)^n := by positivity
  have hE1 := E_one hb
  have hE := E_hi hb h
  have hNN : (b:ℝ)^n ≤ (hi:ℝ)^n := by gcongr
  have hNh : ((hi:ℝ)^n) < (2:ℝ)^(((lg (hi^n):ℝ)+1)/1024) := by
    have := lt_two_rpow (x := hi^n) (Nat.one_le_pow _ _ (by omega))
    push_cast at this
    exact this
  have split_eq : (2:ℝ)^(((lg (hi^n):ℝ)+1-cutoff n hi)/1024) =
      (2:ℝ)^(((lg (hi^n):ℝ)+1)/1024)*Real.exp (-(Real.log 2*(cutoff n hi/1024))) := by
    rw [sub_div, sub_eq_add_neg, Real.rpow_add (by norm_num), two_rpow (-_), mul_neg]
  split_ifs with h1 h2
  · push_cast
    positivity
  · refine (Nat.floor_le (by positivity)).trans_lt ?_
    rw [split_eq]
    refine mul_lt_mul (hNN.trans_lt hNh) ?_ (Real.exp_pos _) (by positivity)
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_le_neg_iff]
    have hc : (cutoff n hi:ℝ) ≤ 47*33554432*1024*1024*1442695/(50*(hi:ℝ)^n*(lg hi+1)*1000000) := by
      unfold cutoff
      split_ifs
      · have := floor_real (47*33554432*1024*1024*1442695) (50*pw hi n*(lg hi+1)*1000000)
        rw [pw_eq] at this ⊢
        refine this.trans (le_of_eq ?_)
        push_cast
        ring
      · push_cast
        positivity
    have hpos : (0:ℝ) < lg hi+1 := by positivity
    have hhp : (0:ℝ) < (hi:ℝ)^n := hNp.trans_le hNN
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc Real.log 2*(cutoff n hi/1024)
        ≤ Real.log 2*(47*33554432*1024*1024*1442695/(50*(hi:ℝ)^n*(lg hi+1)*1000000)/1024) := by
          gcongr
      _ = (Real.log 2*1442695)/1000000*(47*33554432/(50*(hi:ℝ)^n*((lg hi+1)/1024))) := by
          field_simp
      _ ≤ 1*(47*33554432/(50*(hi:ℝ)^n*((lg hi+1)/1024))) := by
          gcongr
          have := log2_c
          linarith
      _ ≤ 47*33554432/(50*(b:ℝ)^n*Real.logb 2 b) := by
          rw [one_mul]
          have : Real.logb 2 b ≤ (lg hi+1)/1024 := by linarith
          gcongr
  · have : cutoff n hi = 0 := by
      unfold cutoff
      rw [if_neg]
      intro hc
      exact h2 (below_ok hb h hc)
    rw [this]
    push_cast
    rw [sub_zero]
    exact hNN.trans_lt hNh

theorem gs_eq (b k : ℕ) : ∑ r ∈ Ico 1 (k+1), b^r = gs b k := by
  induction k with
  | zero => simp [gs]
  | succ k ih => rw [sum_Ico_succ_top (by omega), ih, gs, pw_eq]

set_option maxHeartbeats 1600000 in
theorem moment_ok {n b lo hi u v s h Bn : ℕ} {Sg : ℝ} (hl : 2 ≤ lo) (h1 : lo ≤ b) (h2 : b ≤ hi)
    (hs : 1 ≤ s) (hS : ((43*(T u-33554432)/50:ℕ):ℝ) ≤ Sg)
    (hB : (Bn:ℝ) < (2:ℝ)^(((lg (hi^n):ℝ)+1-cutoff n hi)/1024))
    (hc : moment n lo hi u v s h = true) :
    1 ≤ h ∧ h ≤ n ∧ (2*s-1)*(∑ r ∈ Ico 1 h, b^r)+(s-1) ≤ v ∧
    2*((Bn^s:ℕ):ℝ)*Real.exp (-((Sg-u*(2*((b+n+32:ℕ):ℝ)))/Real.logb 2 b-u*(n+1:ℝ))*
      ((s:ℝ)*(b^(h-1)*(b-1):ℕ)/((b:ℝ)^n*((b^(h-1)*(b-1):ℕ)+s : ℝ))))/
      ((v+1-((2*s-1)*(∑ r ∈ Ico 1 h, b^r)+(s-1)))^s:ℕ) ≤ 1/2^24 := by
  unfold moment at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨c1,c2,c3,c4,c5,c6⟩ := hc
  replace c1 := Nat.le_of_ble_eq_true c1
  replace c2 := Nat.le_of_ble_eq_true c2
  replace c3 := Nat.le_of_ble_eq_true c3
  replace c4 := Nat.le_of_ble_eq_true c4
  replace c5 := Nat.le_of_ble_eq_true c5
  replace c6 := Nat.le_of_ble_eq_true c6
  have hb : 2 ≤ b := by omega
  have hbp : (0:ℝ) < b := by positivity
  have hNp : (0:ℝ) < (b:ℝ)^n := by positivity
  have hNN : (b:ℝ)^n ≤ (hi:ℝ)^n := by gcongr
  have hhp : (0:ℝ) < (hi:ℝ)^n := hNp.trans_le hNN
  have hsp : (0:ℝ) < s := by exact_mod_cast hs
  have hE1 := E_one hb
  have hE := E_hi hb h2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hJ : (2*s-1)*(∑ r ∈ Ico 1 h, b^r)+(s-1) ≤ JJ hi s h := by
    unfold JJ
    rw [← gs_eq, Nat.sub_add_cancel c1]
    gcongr
  refine ⟨c1,c2,hJ.trans c5,?_⟩
  set Jb := (2*s-1)*(∑ r ∈ Ico 1 h, b^r)+(s-1)
  -- the number of starts
  set num := 43*(T u-33554432)/50-2*u*(hi+n+32) with hnum
  set K := num*1024/(lg hi+1)-u*(n+1) with hK
  have k1 : (num:ℝ) ≤ Sg-u*(2*((b+n+32:ℕ):ℝ)) := by
    rw [hnum, Nat.cast_sub c3]
    have : ((2*u*(hi+n+32):ℕ):ℝ) = u*(2*((hi+n+32:ℕ):ℝ)) := by push_cast; ring
    rw [this]
    have h3 : ((b+n+32:ℕ):ℝ) ≤ ((hi+n+32:ℕ):ℝ) := by exact_mod_cast (by omega)
    have := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) u)
    linarith
  have k2 : (K:ℝ) ≤ (Sg-u*(2*((b+n+32:ℕ):ℝ)))/Real.logb 2 b-u*(n+1:ℝ) := by
    rw [hK, Nat.cast_sub c4]
    have e1 := floor_real (num*1024) (lg hi+1)
    have e2 : ((num*1024:ℕ):ℝ)/((lg hi+1:ℕ):ℝ) ≤ (num:ℝ)/Real.logb 2 b := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith [Nat.cast_nonneg (α := ℝ) num]
    have e3 : (num:ℝ)/Real.logb 2 b ≤ (Sg-u*(2*((b+n+32:ℕ):ℝ)))/Real.logb 2 b := by gcongr
    push_cast at *
    linarith
  -- the rate
  set A := lo^(h-1)*(lo-1) with hA
  set Ab := b^(h-1)*(b-1) with hAb
  have hAA : A ≤ Ab := by rw [hA,hAb]; gcongr
  have hAA' : (A:ℝ) ≤ Ab := by exact_mod_cast hAA
  have r1 : (A:ℝ)/((hi:ℝ)^n*(A+s)) ≤ (Ab:ℝ)/((b:ℝ)^n*(Ab+s)) := by
    rw [mul_comm ((hi:ℝ)^n), mul_comm ((b:ℝ)^n), ← div_div, ← div_div]
    have : (A:ℝ)/(A+s) ≤ (Ab:ℝ)/(Ab+s) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    gcongr
  set q := decay n lo hi u s h with hq
  have q0 : q = K*A*1024*1442695/(hi^n*(A+s)*1000000) := by
    rw [hq, hK, hnum, hA]
    simp only [decay, pw_eq]
  clear_value q K A Ab
  have q1 : (q:ℝ) ≤ (K:ℝ)*A*1024*1442695/((hi:ℝ)^n*(A+s)*1000000) := by
    have := floor_real (K*A*1024*1442695) (hi^n*(A+s)*1000000)
    rw [← q0] at this
    push_cast at this
    exact this
  have q2 : Real.log 2*((q:ℝ)/1024) ≤ K*((A:ℝ)/((hi:ℝ)^n*(A+s))) := by
    calc Real.log 2*((q:ℝ)/1024)
        ≤ Real.log 2*((K:ℝ)*A*1024*1442695/((hi:ℝ)^n*(A+s)*1000000)/1024) := by gcongr
      _ = (Real.log 2*1442695)/1000000*(K*((A:ℝ)/((hi:ℝ)^n*(A+s)))) := by field_simp
      _ ≤ 1*(K*((A:ℝ)/((hi:ℝ)^n*(A+s)))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have := log2_c
          linarith
      _ = _ := one_mul _
  have q3 : Real.log 2*((q:ℝ)/1024*s) ≤
      ((Sg-u*(2*((b+n+32:ℕ):ℝ)))/Real.logb 2 b-u*(n+1:ℝ))*((s:ℝ)*Ab/((b:ℝ)^n*(Ab+s))) := by
    have e1 := mul_le_mul k2 r1 (by positivity) ((Nat.cast_nonneg K).trans k2)
    have e2 := mul_le_mul_of_nonneg_right (q2.trans e1) hsp.le
    calc _ = Real.log 2*((q:ℝ)/1024)*s := by ring
      _ ≤ _ := e2
      _ = _ := by ring
  have q4 : Real.exp (-((Sg-u*(2*((b+n+32:ℕ):ℝ)))/Real.logb 2 b-u*(n+1:ℝ))*
      ((s:ℝ)*Ab/((b:ℝ)^n*(Ab+s)))) ≤ (2:ℝ)^(-((q:ℝ)/1024*s)) := by
    rw [two_rpow, neg_mul]
    apply Real.exp_le_exp.mpr
    linarith
  -- the powers
  set w := v+1-JJ hi s h with hw
  have hw1 : 1 ≤ w := by omega
  have w1 : (2:ℝ)^((lg w:ℝ)/1024*s) ≤ ((v+1-Jb)^s:ℕ) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    push_cast
    have e1 := le_two_rpow hw1
    have e2 : (w:ℝ) ≤ ((v+1-Jb:ℕ):ℝ) := by exact_mod_cast (by omega)
    exact pow_le_pow_left₀ (by positivity) (e1.trans e2) _
  have b1 : ((Bn^s:ℕ):ℝ) ≤ (2:ℝ)^(((lg (hi^n):ℝ)+1-cutoff n hi)/1024*s) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    push_cast
    exact pow_le_pow_left₀ (by positivity) hB.le _
  have hwp : (0:ℝ) < ((v+1-Jb)^s:ℕ) := lt_of_lt_of_le (by positivity) w1
  rw [div_le_iff₀ hwp]
  have c7 : (lg (hi^n):ℝ)+1+((25600/s:ℕ)+1) ≤ cutoff n hi+q+lg w := by exact_mod_cast c6
  have c8 : (25600:ℝ) ≤ s*((25600/s:ℕ)+1) := by
    have := Nat.lt_div_mul_add (a := 25600) hs
    have : 25600 ≤ s*(25600/s+1) := by nlinarith
    exact_mod_cast this
  calc 2*((Bn^s:ℕ):ℝ)*Real.exp _
      ≤ (2:ℝ)^(1:ℝ)*(2:ℝ)^(((lg (hi^n):ℝ)+1-cutoff n hi)/1024*s)*(2:ℝ)^(-((q:ℝ)/1024*s)) := by
        rw [Real.rpow_one]
        gcongr
    _ = (2:ℝ)^(1+((lg (hi^n):ℝ)+1-cutoff n hi)/1024*s+-((q:ℝ)/1024*s)) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
    _ ≤ (2:ℝ)^(-24+(lg w:ℝ)/1024*s) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have := mul_le_mul_of_nonneg_left c7 hsp.le
        nlinarith
    _ = 1/2^24*(2:ℝ)^((lg w:ℝ)/1024*s) := by
        rw [Real.rpow_add (by norm_num)]
        congr 1
        rw [show (-24:ℝ) = ((-24:ℤ):ℝ) by norm_num, Real.rpow_intCast]
        norm_num
    _ ≤ _ := by gcongr

theorem fee_ok {n b hi v : ℕ} (hb : 2 ≤ b) (h : b ≤ hi) (hv : v ≠ 0) :
    (((v*n+1:ℕ):ℝ)*Real.logb 2 b)+3 ≤ feeB n hi v := by
  unfold feeB
  rw [if_neg hv]
  have hE := E_hi hb h
  have h1 : (v*n+1)*(lg hi+1) ≤ ((v*n+1)*(lg hi+1)/1024+1)*1024 := by omega
  have h2 : (((v*n+1:ℕ):ℝ)*(lg hi+1)) ≤ (((v*n+1)*(lg hi+1)/1024:ℕ)+1)*1024 := by exact_mod_cast h1
  have h3 := mul_le_mul_of_nonneg_left hE.le (Nat.cast_nonneg (α := ℝ) (v*n+1))
  rw [Nat.cast_add]
  push_cast at *
  linarith

theorem block_ok {B : Blk} {b : ℕ} (h1 : B.lo ≤ b) (h2 : b ≤ B.hi) (hc : okB B = true) :
    Good (b,B.n) B.u B.v (feeB B.n B.hi B.v) := by
  obtain ⟨n,lo,hi,u,v,s,h⟩ := B
  dsimp only at *
  unfold okB at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨c1,c2,c3,c4,c5⟩ := hc
  replace c1 := Nat.le_of_ble_eq_true c1
  replace c2 := Nat.le_of_ble_eq_true c2
  replace c3 := Nat.le_of_ble_eq_true c3
  replace c4 := Nat.le_of_ble_eq_true c4
  have hb : 2 ≤ b := by omega
  unfold Good
  intro b' n' L D Bn g k
  refine ⟨c3,c4,?_⟩
  cases hh : Nat.beq h 99 with
  | true =>
    rw [hh, cond_true] at c5
    simp only [Bool.and_eq_true] at c5
    obtain ⟨-,e2,e3⟩ := c5
    replace e2 := Nat.eq_of_beq_eq_true e2
    have hD : D < 34844987 := below_ok hb h2 e3
    refine ⟨Or.inl e2,Or.inl ?_⟩
    have : Bn = 0 := if_pos hD
    omega
  | false =>
    rw [hh, cond_false] at c5
    simp only [Bool.and_eq_true] at c5
    obtain ⟨e1,e2⟩ := c5
    have hT : (T u:ℝ) ≤ L*Real.logb 2 b := due_ok c2 h1 e1
    have hB : (Bn:ℝ) < _ := B_bound (n := n) hb h2
    refine ⟨?_,?_⟩
    · by_cases hv : v = 0
      · exact Or.inl hv
      · exact Or.inr ⟨fee_ok hb h2 hv,hT⟩
    · cases hs : Nat.beq s 0 with
      | true =>
        rw [hs, cond_true] at e2
        replace e2 := Nat.le_of_ble_eq_true e2
        rw [pw_eq] at e2
        left
        have e3 : (lg (hi^n):ℝ)+1 ≤ cutoff n hi+lg (v+1) := by exact_mod_cast e2
        have e4 := le_two_rpow (x := v+1) (by omega)
        have e5 : (Bn:ℝ) < ((v+1:ℕ):ℝ) := by
          refine hB.trans_le (le_trans ?_ e4)
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have : Bn < v+1 := by exact_mod_cast e5
        omega
      | false =>
        rw [hs, cond_false] at e2
        have hs1 : 1 ≤ s := by
          rcases Nat.eq_zero_or_pos s with rfl|h
          · exact absurd hs (by decide)
          · exact h
        have hf : ((43*(T u-33554432)/50:ℕ):ℝ) ≤ (↑(∑ i ∈ range u, min (D-T i) (F i)):ℝ) := by
          exact_mod_cast free_sum (Nat.le_floor hT)
        obtain ⟨a1,a2,a3,a4⟩ := moment_ok c2 h1 h2 hs1 hf hB e2
        exact Or.inr ⟨s,h,hs1,a1,a2,a3,a4⟩

/-! Coverage and reserve totals. -/

def cov (n : ℕ) : ℕ → List Blk → Bool
  | lo, [] => Nat.ble 1099511627776 (pw lo n)
  | lo, B::t => Nat.beq B.lo lo && cov n (B.hi+1) t

theorem cov_ok {n : ℕ} : ∀ (l : List Blk) (lo : ℕ), cov n lo l = true → ∀ b, lo ≤ b →
    b^n < 2^40 → ∃ B ∈ l, B.lo ≤ b ∧ b ≤ B.hi
  | [], lo, h, b, hb, hN => by
    have h := Nat.le_of_ble_eq_true h
    rw [pw_eq] at h
    have := Nat.pow_le_pow_left hb n
    omega
  | B::t, lo, h, b, hb, hN => by
    unfold cov at h
    rw [Bool.and_eq_true] at h
    have h1 := Nat.eq_of_beq_eq_true h.1
    by_cases hh : b ≤ B.hi
    · exact ⟨B,List.mem_cons_self,by omega,hh⟩
    · obtain ⟨C,hC,h3⟩ := cov_ok t _ h.2 b (by omega) hN
      exact ⟨C,List.mem_cons_of_mem _ hC,h3⟩

def cost (B : Blk) : ℕ := (B.hi+1-B.lo)*feeB B.n B.hi B.v

def tot : List Blk → ℕ
  | [] => 0
  | B::t => cost B+tot t

def totu (i : ℕ) : List Blk → ℕ
  | [] => 0
  | B::t => (if B.u = i+1 then cost B else 0)+totu i t

def allu (i : ℕ) : List Blk → Bool
  | [] => true
  | B::t => Nat.beq B.u (i+1) && allu i t

def grp : ℕ → List (List Blk) → Bool
  | _, [] => true
  | i, g::t => allu i g && (Nat.ble (tot g) (G i) && grp (i+1) t)

theorem totu_append (i : ℕ) (l m : List Blk) : totu i (l++m) = totu i l+totu i m := by
  induction l with
  | nil => simp [totu]
  | cons B t ih => simp only [List.cons_append, totu, ih]; omega

theorem totu_same {i : ℕ} : ∀ {l : List Blk}, allu i l = true → totu i l = tot l
  | [], _ => rfl
  | B::t, h => by
    unfold allu at h
    rw [Bool.and_eq_true] at h
    rw [totu, tot, totu_same h.2, if_pos (Nat.eq_of_beq_eq_true h.1)]

theorem totu_diff {i k : ℕ} (hk : k ≠ i) : ∀ {l : List Blk}, allu i l = true → totu k l = 0
  | [], _ => rfl
  | B::t, h => by
    unfold allu at h
    rw [Bool.and_eq_true] at h
    have := Nat.eq_of_beq_eq_true h.1
    rw [totu, totu_diff hk h.2, if_neg (by omega)]

theorem grp_ok : ∀ (gs : List (List Blk)) (i : ℕ), grp i gs = true →
    ∀ k, totu k gs.flatten ≤ G k ∧ (k < i → totu k gs.flatten = 0)
  | [], i, _, k => by simp [totu]
  | g::t, i, h, k => by
    unfold grp at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1,h2,h3⟩ := h
    replace h2 := Nat.le_of_ble_eq_true h2
    have ih := grp_ok t (i+1) h3 k
    rw [List.flatten_cons, totu_append]
    by_cases hk : k = i
    · subst hk
      rw [totu_same h1, ih.2 (by omega)]
      exact ⟨by omega,fun h => absurd h (lt_irrefl _)⟩
    · rw [totu_diff hk h1, zero_add]
      exact ⟨ih.1,fun h => ih.2 (by omega)⟩

def inB (B : Blk) (j : ℕ × ℕ) : Prop := B.n = j.2 ∧ B.lo ≤ j.1 ∧ j.1 ≤ B.hi
instance (B : Blk) (j : ℕ × ℕ) : Decidable (inB B j) := by unfold inB; infer_instance

theorem count_one (S : Finset (ℕ × ℕ)) (B : Blk) :
    ∑ j ∈ S, (if inB B j then feeB B.n B.hi B.v else 0) ≤ cost B := by
  rw [← sum_filter, sum_const, smul_eq_mul]
  unfold cost
  apply Nat.mul_le_mul_right
  have : S.filter (inB B) ⊆ (Icc B.lo B.hi).image (fun b => (b,B.n)) := by
    intro j hj
    obtain ⟨-,h1,h2,h3⟩ := mem_filter.mp hj
    exact mem_image.mpr ⟨j.1,mem_Icc.mpr ⟨h2,h3⟩,by rw [h1]⟩
  refine (card_le_card this).trans (card_image_le.trans ?_)
  rw [Nat.card_Icc]

/-- Sums over pairs are bounded by sums over blocks. -/
theorem sum_le_tot (i : ℕ) (f : ℕ × ℕ → ℕ) (sel : ℕ × ℕ → Blk) : ∀ (l : List Blk)
    (S : Finset (ℕ × ℕ)),
    (∀ j ∈ S, sel j ∈ l ∧ inB (sel j) j ∧ (sel j).u = i+1 ∧
      f j = feeB (sel j).n (sel j).hi (sel j).v) → ∑ j ∈ S, f j ≤ totu i l := by
  classical
  intro l
  induction l with
  | nil =>
    intro S h
    rw [sum_eq_zero]
    · exact Nat.zero_le _
    · intro j hj
      exact absurd (h j hj).1 List.not_mem_nil
  | cons B t ih =>
    intro S h
    rw [totu, ← sum_filter_add_sum_filter_not S (fun j => sel j = B)]
    apply Nat.add_le_add
    · by_cases hu : B.u = i+1
      · rw [if_pos hu]
        refine le_trans ?_ (count_one (S.filter (fun j => sel j = B)) B)
        apply sum_le_sum
        intro j hj
        obtain ⟨hj,he⟩ := mem_filter.mp hj
        obtain ⟨-,h2,-,h4⟩ := h j hj
        rw [he] at h2 h4
        rw [if_pos h2, h4]
      · rw [sum_eq_zero]
        · exact Nat.zero_le _
        · intro j hj
          obtain ⟨hj,he⟩ := mem_filter.mp hj
          have := (h j hj).2.2.1
          rw [he] at this
          exact absurd this hu
    · apply ih
      intro j hj
      obtain ⟨hj,he⟩ := mem_filter.mp hj
      obtain ⟨h1,h2⟩ := h j hj
      exact ⟨(List.mem_cons.mp h1).resolve_left he,h2⟩

def prs (X Y Z M : ℕ) : Finset (ℕ × ℕ) :=
  ((range X ×ˢ {2}) ∪ (range Y ×ˢ range Z)).filter
    (fun j => 2 ≤ j.1 ∧ 2 ≤ j.2 ∧ j.1^j.2 < M)

theorem prs_card (X Y Z M : ℕ) : (prs X Y Z M).card ≤ X+Y*Z := by
  refine (card_filter_le _ _).trans ((card_union_le _ _).trans ?_)
  rw [card_product, card_product, card_range, card_range, card_range, card_singleton, mul_one]

theorem prs_iff (X Y Z M : ℕ) (j : ℕ × ℕ) : j ∈ prs X Y Z M ↔
    ((j.1 < X ∧ j.2 = 2) ∨ (j.1 < Y ∧ j.2 < Z)) ∧ 2 ≤ j.1 ∧ 2 ≤ j.2 ∧ j.1^j.2 < M := by
  unfold prs
  rw [mem_filter, mem_union, mem_product, mem_product, mem_range, mem_range, mem_range,
    mem_singleton]

theorem ex_pairs : ∃ P : Finset (ℕ × ℕ), P.card ≤ 2^21 ∧ ∀ j, j ∈ P ↔
    ((j.1 < 2^20 ∧ j.2 = 2) ∨ (j.1 < 10322 ∧ j.2 < 40)) ∧
      2 ≤ j.1 ∧ 2 ≤ j.2 ∧ j.1^j.2 < 2^40 :=
  ⟨prs (2^20) 10322 40 (2^40),(prs_card _ _ _ _).trans (by norm_num),prs_iff _ _ _ _⟩

theorem mem_pairs {b n : ℕ} (hb : 2 ≤ b) (hn : 2 ≤ n) (h : b^n < 2^40) :
    (b < 2^20 ∧ n = 2) ∨ (b < 10322 ∧ n < 40) := by
  have hn' : n < 40 := by
    by_contra hh
    have h1 := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hh)
    have h2 := Nat.pow_le_pow_left hb n
    omega
  rcases eq_or_lt_of_le hn with rfl|h3
  · left
    refine ⟨?_,rfl⟩
    by_contra hh
    have := Nat.pow_le_pow_left (not_lt.mp hh) 2
    norm_num at this h
    omega
  · right
    refine ⟨?_,hn'⟩
    by_contra hh
    have h1 := Nat.pow_le_pow_left (not_lt.mp hh) n
    have h2 := Nat.pow_le_pow_right (by norm_num : 0 < 10322) (by omega : 3 ≤ n)
    have : 2^40 ≤ 10322^3 := by norm_num
    omega

theorem finish (gs : List (List Blk)) (h1 : ∀ B ∈ gs.flatten, okB B = true)
    (h2 : grp 0 gs = true)
    (h3 : ∀ n < 40, 2 ≤ n → cov n 2 (gs.flatten.filter (fun B => Nat.beq B.n n)) = true) :
    OMA.R_sharp_exponent_for_absolute_disjunctiveness_R1.H2 := by
  classical
  obtain ⟨pairs,pairs_card,pairs_iff⟩ := ex_pairs
  have hex : ∀ j ∈ pairs, ∃ B ∈ gs.flatten, inB B j := by
    intro j hj
    obtain ⟨-,hb,hn,hN⟩ := (pairs_iff j).mp hj
    have hn' : j.2 < 40 := by
      by_contra hh
      have h1 := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hh)
      have h2 := Nat.pow_le_pow_left hb j.2
      omega
    obtain ⟨B,hB,e1,e2⟩ := cov_ok _ _ (h3 j.2 hn' hn) j.1 hb hN
    obtain ⟨e3,e4⟩ := List.mem_filter.mp hB
    exact ⟨B,e3,Nat.eq_of_beq_eq_true e4,e1,e2⟩
  let sel : ℕ × ℕ → Blk := fun j =>
    if h : ∃ B ∈ gs.flatten, inB B j then h.choose else ⟨0,0,0,0,0,0,0⟩
  have hsel : ∀ j ∈ pairs, sel j ∈ gs.flatten ∧ inB (sel j) j := by
    intro j hj
    have h := hex j hj
    have e : sel j = h.choose := dif_pos h
    rw [e]
    exact h.choose_spec
  refine ⟨pairs,500,T,F,G,fun j => (sel j).v,fun j => (sel j).u,
    fun j => feeB (sel j).n (sel j).hi (sel j).v,pairs_card,by norm_num,T_zero,
    fun b n hb hn h => (pairs_iff _).mpr ⟨mem_pairs hb hn h,hb,hn,h⟩,?_,?_⟩
  · intro i _
    refine ⟨(FG i).1,(FG i).2,?_⟩
    refine le_trans (sum_le_tot i _ sel gs.flatten _ ?_) (grp_ok gs 0 h2 i).1
    intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    obtain ⟨e1,e2⟩ := hsel j hj
    exact ⟨e1,e2,he,rfl⟩
  · intro j hj
    obtain ⟨e1,e2,e3,e4⟩ := hsel j hj
    have h := block_ok e3 e4 (h1 _ e1)
    rw [e2] at h
    have hh : Good j (sel j).u (sel j).v (feeB (sel j).n (sel j).hi (sel j).v) := by
      rw [e2]
      exact h
    exact hh

def c0 : List (List Blk) := [
  [⟨2,2,674,1,0,0,99⟩,
   ⟨2,675,678,1,312,0,0⟩,
   ⟨2,679,682,1,346,0,0⟩,
   ⟨2,683,686,1,383,0,0⟩,
   ⟨3,2,85,1,0,0,99⟩,
   ⟨3,86,86,1,283,0,0⟩,
   ⟨4,2,29,1,0,0,99⟩,
   ⟨4,30,30,1,290,0,0⟩,
   ⟨5,2,15,1,0,0,99⟩,
   ⟨6,2,10,1,0,0,99⟩,
   ⟨7,2,7,1,0,0,99⟩,
   ⟨8,2,5,1,0,0,99⟩,
   ⟨9,2,4,1,0,0,99⟩,
   ⟨10,2,4,1,0,0,99⟩,
   ⟨11,2,3,1,0,0,99⟩,
   ⟨12,2,3,1,0,0,99⟩,
   ⟨13,2,3,1,0,0,99⟩,
   ⟨14,2,2,1,0,0,99⟩,
   ⟨15,2,2,1,0,0,99⟩,
   ⟨16,2,2,1,0,0,99⟩,
   ⟨17,2,2,1,0,0,99⟩,
   ⟨18,2,2,1,0,0,99⟩,
   ⟨19,2,2,1,0,0,99⟩,
   ⟨20,2,2,1,0,0,99⟩,
   ⟨21,2,2,1,0,0,99⟩],
  [⟨2,687,691,2,423,64,1⟩,
   ⟨2,692,696,2,471,80,1⟩,
   ⟨3,87,87,2,389,0,0⟩],
  [⟨2,697,701,3,430,64,1⟩,
   ⟨2,702,706,3,479,80,1⟩,
   ⟨3,88,88,3,500,56,1⟩],
  [⟨2,707,711,4,435,64,1⟩,
   ⟨2,712,716,4,485,64,1⟩,
   ⟨2,717,721,4,539,80,1⟩,
   ⟨3,89,89,4,567,48,1⟩,
   ⟨5,16,16,4,570,0,0⟩],
  [⟨2,722,726,5,488,64,1⟩,
   ⟨2,727,731,5,544,64,1⟩,
   ⟨3,90,90,5,634,48,1⟩,
   ⟨4,31,31,5,861,48,1⟩],
  [⟨2,732,736,6,489,64,1⟩,
   ⟨2,737,741,6,544,64,1⟩,
   ⟨3,91,91,6,704,40,1⟩,
   ⟨8,6,6,6,1179,0,0⟩],
  [⟨2,742,746,7,488,64,1⟩,
   ⟨2,747,751,7,541,64,1⟩,
   ⟨3,92,92,7,773,40,1⟩],
  [⟨2,752,756,8,484,64,1⟩,
   ⟨2,757,761,8,537,64,1⟩,
   ⟨2,762,766,8,596,64,1⟩,
   ⟨3,93,93,8,843,40,1⟩,
   ⟨9,5,5,8,1644,24,2⟩],
  [⟨2,767,771,9,530,64,1⟩,
   ⟨2,772,776,9,587,64,1⟩,
   ⟨3,94,94,9,910,36,1⟩,
   ⟨4,32,32,9,1506,28,1⟩,
   ⟨22,2,2,9,2293,0,0⟩],
  [⟨2,777,781,10,522,56,1⟩,
   ⟨2,782,786,10,577,64,1⟩,
   ⟨3,95,95,10,976,36,1⟩],
  [⟨2,787,791,11,511,56,1⟩,
   ⟨2,792,796,11,565,56,1⟩,
   ⟨2,797,801,11,624,64,1⟩],
  [⟨2,802,806,12,550,56,1⟩,
   ⟨2,807,811,12,607,64,1⟩,
   ⟨3,96,96,12,845,32,1⟩],
  [⟨2,812,816,13,534,56,1⟩,
   ⟨2,817,821,13,589,56,1⟩,
   ⟨2,822,826,13,649,64,1⟩,
   ⟨3,97,97,13,889,28,1⟩,
   ⟨4,33,33,13,1926,16,2⟩,
   ⟨5,17,17,13,1467,20,2⟩],
  [⟨2,827,831,14,568,56,1⟩,
   ⟨2,832,836,14,627,56,1⟩,
   ⟨3,98,98,14,930,28,1⟩],
  [⟨2,837,841,15,546,56,1⟩,
   ⟨2,842,846,15,601,56,1⟩,
   ⟨2,847,851,15,662,56,1⟩,
   ⟨3,99,99,15,967,28,1⟩],
  [⟨2,852,856,16,576,56,1⟩,
   ⟨2,857,861,16,633,56,1⟩,
   ⟨3,100,100,16,1001,28,1⟩,
   ⟨3,101,101,16,1294,28,1⟩,
   ⟨6,11,11,16,1352,20,2⟩],
  [⟨2,862,866,17,549,56,1⟩,
   ⟨2,867,872,17,614,56,1⟩,
   ⟨2,873,878,17,687,56,1⟩,
   ⟨3,102,102,17,1329,28,1⟩,
   ⟨4,34,34,17,1956,16,2⟩,
   ⟨7,8,8,17,1925,20,2⟩],
  [⟨2,879,884,18,605,56,1⟩,
   ⟨2,885,890,18,676,56,1⟩,
   ⟨3,103,103,18,1358,28,1⟩],
  [⟨2,891,896,19,594,56,1⟩,
   ⟨2,897,902,19,663,56,1⟩,
   ⟨3,104,104,19,1384,28,1⟩],
  [⟨2,903,908,20,580,56,1⟩,
   ⟨2,909,914,20,647,56,1⟩,
   ⟨2,915,920,20,721,56,1⟩,
   ⟨3,105,105,20,1401,24,1⟩]]
theorem k0 : c0.flatten.all okB = true := by decide +kernel

def c1 : List (List Blk) := [
  [⟨2,921,926,21,629,56,1⟩,
   ⟨2,927,932,21,699,56,1⟩,
   ⟨3,106,106,21,1409,24,1⟩,
   ⟨4,35,35,21,1934,14,2⟩],
  [⟨2,933,938,22,609,56,1⟩,
   ⟨2,939,944,22,677,56,1⟩,
   ⟨3,107,107,22,1413,24,1⟩],
  [⟨2,945,950,23,587,56,1⟩,
   ⟨2,951,956,23,652,56,1⟩,
   ⟨2,957,962,23,724,56,1⟩,
   ⟨3,108,108,23,1411,24,1⟩,
   ⟨5,18,18,23,1406,16,2⟩],
  [⟨2,963,968,24,626,56,1⟩,
   ⟨2,969,974,24,695,56,1⟩,
   ⟨3,109,109,24,1403,24,1⟩],
  [⟨2,975,980,25,599,56,1⟩,
   ⟨2,981,986,25,664,56,1⟩,
   ⟨2,987,992,25,735,56,1⟩,
   ⟨3,110,110,25,1391,24,1⟩,
   ⟨4,36,36,25,1870,14,2⟩],
  [⟨2,993,998,26,632,56,1⟩,
   ⟨2,999,1004,26,699,56,1⟩,
   ⟨3,111,111,26,1371,24,1⟩,
   ⟨14,3,3,26,2676,12,4⟩],
  [⟨2,1005,1010,27,600,48,1⟩,
   ⟨2,1011,1016,27,663,56,1⟩,
   ⟨2,1017,1022,27,732,56,1⟩,
   ⟨3,112,112,27,1349,24,1⟩,
   ⟨3,113,113,27,1702,24,1⟩],
  [⟨2,1023,1028,28,626,56,1⟩,
   ⟨2,1029,1034,28,691,56,1⟩,
   ⟨3,114,114,28,1665,24,1⟩,
   ⟨4,37,37,28,2069,14,2⟩,
   ⟨11,4,4,28,2807,10,4⟩],
  [⟨2,1035,1040,29,589,48,1⟩,
   ⟨2,1041,1046,29,650,56,1⟩,
   ⟨2,1047,1052,29,716,56,1⟩,
   ⟨3,115,115,29,1624,24,1⟩],
  [⟨2,1053,1058,30,609,48,1⟩,
   ⟨2,1059,1064,30,671,56,1⟩,
   ⟨2,1065,1070,30,738,56,1⟩,
   ⟨3,116,116,30,1578,24,1⟩],
  [⟨2,1071,1076,31,627,48,1⟩,
   ⟨2,1077,1082,31,689,56,1⟩,
   ⟨2,1083,1088,31,757,56,1⟩,
   ⟨3,117,117,31,1528,20,1⟩,
   ⟨23,2,2,31,3830,8,7⟩],
  [⟨2,1089,1094,32,641,48,1⟩,
   ⟨2,1095,1101,32,715,56,1⟩,
   ⟨3,118,118,32,1470,20,1⟩,
   ⟨4,38,38,32,1921,14,2⟩,
   ⟨5,19,19,32,1385,16,2⟩],
  [⟨2,1102,1107,33,603,48,1⟩,
   ⟨2,1108,1114,33,673,48,1⟩,
   ⟨2,1115,1121,33,749,56,1⟩,
   ⟨3,119,119,33,1408,20,1⟩,
   ⟨3,120,120,33,1768,20,1⟩,
   ⟨6,12,12,33,1600,16,2⟩],
  [⟨2,1122,1128,34,640,48,1⟩,
   ⟨2,1129,1135,34,713,56,1⟩,
   ⟨3,121,121,34,1688,20,1⟩],
  [⟨2,1136,1142,35,607,48,1⟩,
   ⟨2,1143,1149,35,675,56,1⟩,
   ⟨2,1150,1156,35,750,56,1⟩,
   ⟨3,122,122,35,1607,20,1⟩,
   ⟨4,39,39,35,2051,14,2⟩],
  [⟨2,1157,1163,36,638,48,1⟩,
   ⟨2,1164,1170,36,707,56,1⟩,
   ⟨3,123,123,36,1525,20,1⟩],
  [⟨2,1171,1177,37,599,48,1⟩,
   ⟨2,1178,1184,37,665,48,1⟩,
   ⟨2,1185,1191,37,738,56,1⟩,
   ⟨3,124,124,37,1441,20,1⟩,
   ⟨3,125,125,37,1794,20,1⟩],
  [⟨2,1192,1198,38,622,48,1⟩,
   ⟨2,1199,1205,38,690,56,1⟩,
   ⟨2,1206,1212,38,764,56,1⟩,
   ⟨3,126,126,38,1691,20,1⟩],
  [⟨2,1213,1219,39,644,48,1⟩,
   ⟨2,1220,1226,39,712,56,1⟩,
   ⟨3,127,127,39,1588,20,1⟩,
   ⟨4,40,40,39,1852,14,2⟩],
  [⟨2,1227,1233,40,598,48,1⟩,
   ⟨2,1234,1240,40,662,48,1⟩,
   ⟨2,1241,1247,40,731,56,1⟩,
   ⟨3,128,128,40,1486,20,1⟩,
   ⟨3,129,129,40,1841,20,1⟩,
   ⟨5,20,20,40,1469,16,2⟩],
  [⟨2,1248,1254,41,612,48,1⟩,
   ⟨2,1255,1261,41,677,48,1⟩,
   ⟨2,1262,1268,41,746,56,1⟩,
   ⟨3,130,130,41,1716,20,1⟩],
  [⟨2,1269,1275,42,623,48,1⟩,
   ⟨2,1276,1282,42,687,56,1⟩,
   ⟨3,131,131,42,1597,20,1⟩,
   ⟨4,41,41,42,1915,14,2⟩],
  [⟨2,1283,1289,43,573,48,1⟩,
   ⟨2,1290,1296,43,632,48,1⟩,
   ⟨2,1297,1303,43,695,56,1⟩,
   ⟨3,132,132,43,1479,20,1⟩,
   ⟨3,133,133,43,1824,20,1⟩]]
theorem k1 : c1.flatten.all okB = true := by decide +kernel

def c2 : List (List Blk) := [
  [⟨2,1304,1310,44,577,48,1⟩,
   ⟨2,1311,1317,44,636,48,1⟩,
   ⟨2,1318,1324,44,700,56,1⟩,
   ⟨3,134,134,44,1687,20,1⟩,
   ⟨7,9,9,44,2578,14,2⟩],
  [⟨2,1325,1331,45,580,48,1⟩,
   ⟨2,1332,1338,45,638,48,1⟩,
   ⟨2,1339,1346,45,710,56,1⟩,
   ⟨3,135,135,45,1550,20,1⟩,
   ⟨4,42,42,45,1954,14,2⟩],
  [⟨2,1347,1354,46,595,48,1⟩,
   ⟨2,1355,1361,46,654,48,1⟩,
   ⟨2,1362,1369,46,726,56,1⟩,
   ⟨3,136,136,46,1423,20,1⟩,
   ⟨3,137,137,46,1752,20,1⟩],
  [⟨2,1370,1377,47,607,48,1⟩,
   ⟨2,1378,1385,47,675,56,1⟩,
   ⟨3,138,138,47,1603,20,1⟩,
   ⟨8,7,7,47,2081,10,3⟩],
  [⟨2,1386,1393,48,562,48,1⟩,
   ⟨2,1394,1401,48,625,48,1⟩,
   ⟨2,1402,1409,48,693,56,1⟩,
   ⟨3,139,139,48,1460,20,1⟩,
   ⟨3,140,140,48,1792,20,1⟩,
   ⟨4,43,43,48,1971,14,2⟩,
   ⟨5,21,21,48,1412,16,2⟩,
   ⟨6,13,13,48,1768,16,2⟩],
  [⟨2,1410,1417,49,576,48,1⟩,
   ⟨2,1418,1425,49,640,48,1⟩,
   ⟨2,1426,1433,49,707,56,1⟩,
   ⟨3,141,141,49,1627,20,1⟩],
  [⟨2,1434,1441,50,587,48,1⟩,
   ⟨2,1442,1449,50,650,48,1⟩,
   ⟨3,142,142,50,1476,20,1⟩,
   ⟨3,143,143,50,1802,20,1⟩],
  [⟨2,1450,1457,51,536,48,1⟩,
   ⟨2,1458,1465,51,595,48,1⟩,
   ⟨2,1466,1473,51,658,48,1⟩,
   ⟨3,144,144,51,1630,20,1⟩,
   ⟨4,44,44,51,1956,12,2⟩],
  [⟨2,1474,1481,52,542,48,1⟩,
   ⟨2,1482,1489,52,600,48,1⟩,
   ⟨2,1490,1497,52,662,56,1⟩,
   ⟨3,145,145,52,1467,20,1⟩,
   ⟨24,2,2,52,3860,8,7⟩],
  [⟨2,1498,1505,53,544,48,1⟩,
   ⟨2,1506,1513,53,601,48,1⟩,
   ⟨2,1514,1521,53,663,56,1⟩,
   ⟨3,146,146,53,1316,20,1⟩,
   ⟨3,147,147,53,1605,20,1⟩],
  [⟨2,1522,1529,54,543,48,1⟩,
   ⟨2,1530,1537,54,599,48,1⟩,
   ⟨2,1538,1545,54,660,56,1⟩,
   ⟨3,148,148,54,1437,20,1⟩,
   ⟨4,45,45,54,1918,12,2⟩],
  [⟨2,1546,1553,55,540,48,1⟩,
   ⟨2,1554,1561,55,595,48,1⟩,
   ⟨2,1562,1569,55,655,56,1⟩,
   ⟨3,149,149,55,1281,20,1⟩,
   ⟨3,150,150,55,1559,20,1⟩,
   ⟨5,22,22,55,1517,16,2⟩],
  [⟨2,1570,1578,56,540,48,1⟩,
   ⟨2,1579,1586,56,595,48,1⟩,
   ⟨2,1587,1595,56,661,56,1⟩,
   ⟨3,151,151,56,1388,20,1⟩,
   ⟨3,152,152,56,1682,20,1⟩],
  [⟨2,1596,1603,57,539,48,1⟩,
   ⟨2,1604,1611,57,592,48,1⟩,
   ⟨2,1612,1620,57,657,56,1⟩,
   ⟨3,153,153,57,1492,20,1⟩,
   ⟨4,46,46,57,1862,12,2⟩],
  [⟨2,1621,1629,58,540,48,1⟩,
   ⟨2,1630,1638,58,599,56,1⟩,
   ⟨2,1639,1647,58,665,56,1⟩,
   ⟨3,154,154,58,1320,20,1⟩,
   ⟨3,155,155,58,1598,20,1⟩,
   ⟨10,5,5,58,1968,12,3⟩],
  [⟨2,1648,1656,59,545,48,1⟩,
   ⟨2,1657,1665,59,605,48,1⟩,
   ⟨3,156,156,59,1409,20,1⟩,
   ⟨15,3,3,59,3242,8,5⟩],
  [⟨2,1666,1674,60,494,48,1⟩,
   ⟨2,1675,1683,60,548,48,1⟩,
   ⟨2,1684,1692,60,605,56,1⟩,
   ⟨3,157,157,60,1237,20,1⟩,
   ⟨3,158,158,60,1497,20,1⟩,
   ⟨4,47,47,60,1791,12,2⟩],
  [⟨2,1693,1701,61,493,48,1⟩,
   ⟨2,1702,1710,61,547,48,1⟩,
   ⟨2,1711,1719,61,604,48,1⟩,
   ⟨3,159,159,61,1311,20,1⟩,
   ⟨3,160,160,61,1582,20,1⟩],
  [⟨2,1720,1728,62,492,48,1⟩,
   ⟨2,1729,1737,62,543,48,1⟩,
   ⟨2,1738,1746,62,599,56,1⟩,
   ⟨3,161,161,62,1381,20,1⟩,
   ⟨4,48,48,62,2001,12,2⟩,
   ⟨9,6,6,62,1714,10,3⟩],
  [⟨2,1747,1755,63,486,48,1⟩,
   ⟨2,1756,1764,63,536,48,1⟩,
   ⟨2,1765,1773,63,591,56,1⟩,
   ⟨3,162,162,63,1204,20,1⟩,
   ⟨3,163,163,63,1452,20,1⟩,
   ⟨5,23,23,63,1237,14,2⟩,
   ⟨6,14,14,63,1319,14,2⟩]]
theorem k2 : c2.flatten.all okB = true := by decide +kernel

def c3 : List (List Blk) := [
  [⟨2,1774,1782,64,479,48,1⟩,
   ⟨2,1783,1791,64,528,48,1⟩,
   ⟨2,1792,1800,64,582,48,1⟩,
   ⟨3,164,164,64,1260,20,1⟩,
   ⟨3,165,165,64,1515,20,1⟩],
  [⟨2,1801,1809,65,469,48,1⟩,
   ⟨2,1810,1818,65,518,48,1⟩,
   ⟨2,1819,1820,65,528,48,1⟩,
   ⟨2,1821,1830,65,1324,56,1⟩,
   ⟨3,166,166,65,1313,20,1⟩,
   ⟨4,49,49,65,1884,12,2⟩],
  [⟨2,1831,1840,66,1057,56,1⟩,
   ⟨2,1841,1850,66,1169,56,1⟩,
   ⟨2,1851,1860,66,1292,56,1⟩,
   ⟨3,167,167,66,2801,20,1⟩,
   ⟨3,168,168,66,3317,20,1⟩],
  [⟨2,1861,1870,67,1029,56,1⟩,
   ⟨2,1871,1880,67,1138,56,1⟩,
   ⟨2,1881,1890,67,1257,56,1⟩,
   ⟨3,169,169,67,2801,20,1⟩,
   ⟨3,170,170,67,3312,20,1⟩],
  [⟨2,1891,1900,68,999,56,1⟩,
   ⟨2,1901,1910,68,1102,56,1⟩,
   ⟨2,1911,1920,68,1217,56,1⟩,
   ⟨3,171,171,68,2792,20,1⟩,
   ⟨4,50,50,68,2590,14,2⟩,
   ⟨7,10,10,68,3959,10,3⟩],
  [⟨2,1921,1930,69,965,56,1⟩,
   ⟨2,1931,1940,69,1064,56,1⟩,
   ⟨2,1941,1950,69,1173,56,1⟩,
   ⟨3,172,172,69,2346,20,1⟩,
   ⟨3,173,173,69,2777,20,1⟩],
  [⟨2,1951,1960,70,929,56,1⟩,
   ⟨2,1961,1970,70,1024,56,1⟩,
   ⟨2,1971,1980,70,1127,56,1⟩,
   ⟨3,174,174,70,2327,20,1⟩,
   ⟨3,175,175,70,2753,20,1⟩,
   ⟨4,51,51,70,2750,14,2⟩,
   ⟨5,24,24,70,1814,16,2⟩,
   ⟨12,4,4,70,3810,12,4⟩],
  [⟨2,1981,1990,71,891,56,1⟩,
   ⟨2,1991,2000,71,980,56,1⟩,
   ⟨2,2001,2010,71,1078,56,1⟩,
   ⟨3,176,176,71,2302,20,1⟩,
   ⟨3,177,177,71,2716,20,1⟩],
  [⟨2,2011,2021,72,858,56,1⟩,
   ⟨2,2022,2031,72,944,56,1⟩,
   ⟨2,2032,2042,72,1047,56,1⟩,
   ⟨3,178,178,72,2272,20,1⟩,
   ⟨3,179,179,72,2678,20,1⟩],
  [⟨2,2043,2052,73,824,56,1⟩,
   ⟨2,2053,2063,73,914,56,1⟩,
   ⟨2,2064,2074,73,1013,56,1⟩,
   ⟨3,180,180,73,2231,20,1⟩,
   ⟨3,181,181,73,2628,20,1⟩,
   ⟨4,52,52,73,2415,14,2⟩,
   ⟨25,2,2,73,5737,8,7⟩],
  [⟨2,2075,2085,74,803,56,1⟩,
   ⟨2,2086,2096,74,890,56,1⟩,
   ⟨3,182,182,74,2185,20,1⟩],
  [⟨2,2097,2107,75,703,56,1⟩,
   ⟨2,2108,2118,75,779,56,1⟩,
   ⟨2,2119,2129,75,862,56,1⟩,
   ⟨3,183,183,75,1813,20,1⟩,
   ⟨3,184,184,75,2138,20,1⟩,
   ⟨4,53,53,75,2525,14,2⟩],
  [⟨2,2130,2140,76,680,56,1⟩,
   ⟨2,2141,2151,76,752,56,1⟩,
   ⟨2,2152,2162,76,832,56,1⟩,
   ⟨3,185,185,76,1766,20,1⟩,
   ⟨3,186,186,76,2083,20,1⟩,
   ⟨5,25,25,76,1770,16,2⟩,
   ⟨6,15,15,76,2001,16,2⟩],
  [⟨2,2163,2173,77,655,56,1⟩,
   ⟨2,2174,2184,77,723,56,1⟩,
   ⟨2,2185,2195,77,799,56,1⟩,
   ⟨3,187,187,77,1719,20,1⟩,
   ⟨3,188,188,77,2021,20,1⟩],
  [⟨2,2196,2206,78,628,56,1⟩,
   ⟨2,2207,2217,78,693,56,1⟩,
   ⟨2,2218,2228,78,764,56,1⟩,
   ⟨2,2229,2239,78,843,56,1⟩,
   ⟨3,189,189,78,1663,20,1⟩,
   ⟨3,190,190,78,1957,20,1⟩,
   ⟨4,54,54,78,2188,12,2⟩],
  [⟨2,2240,2250,79,660,56,1⟩,
   ⟨2,2251,2261,79,728,56,1⟩,
   ⟨2,2262,2272,79,802,56,1⟩,
   ⟨3,191,191,79,1606,20,1⟩,
   ⟨3,192,192,79,1891,20,1⟩],
  [⟨2,2273,2283,80,628,56,1⟩,
   ⟨2,2284,2294,80,691,56,1⟩,
   ⟨2,2295,2305,80,760,56,1⟩,
   ⟨3,193,193,80,1547,20,1⟩,
   ⟨3,194,194,80,1818,20,1⟩,
   ⟨4,55,55,80,2264,12,2⟩],
  [⟨2,2306,2316,81,594,56,1⟩,
   ⟨2,2317,2327,81,653,56,1⟩,
   ⟨2,2328,2338,81,718,56,1⟩,
   ⟨3,195,195,81,1484,20,1⟩,
   ⟨3,196,196,81,1745,20,1⟩,
   ⟨8,8,8,81,2484,10,3⟩]]
theorem k3 : c3.flatten.all okB = true := by decide +kernel

def c4 : List (List Blk) := [
  [⟨2,2339,2350,82,565,56,1⟩,
   ⟨2,2351,2361,82,621,56,1⟩,
   ⟨2,2362,2373,82,687,56,1⟩,
   ⟨3,197,197,82,1419,20,1⟩,
   ⟨3,198,198,82,1669,20,1⟩,
   ⟨4,56,56,82,2328,12,2⟩,
   ⟨5,26,26,82,1671,16,2⟩],
  [⟨2,2374,2385,83,540,56,1⟩,
   ⟨2,2386,2397,83,597,56,1⟩,
   ⟨2,2398,2409,83,660,56,1⟩,
   ⟨3,199,199,83,1355,20,1⟩,
   ⟨3,200,200,83,1591,20,1⟩],
  [⟨2,2410,2421,84,517,56,1⟩,
   ⟨2,2422,2433,84,571,56,1⟩,
   ⟨2,2434,2445,84,631,56,1⟩,
   ⟨3,201,201,84,1289,20,1⟩,
   ⟨3,202,202,84,1513,20,1⟩],
  [⟨2,2446,2457,85,494,56,1⟩,
   ⟨2,2458,2469,85,545,56,1⟩,
   ⟨2,2470,2481,85,602,56,1⟩,
   ⟨2,2482,2493,85,663,56,1⟩,
   ⟨3,203,203,85,1222,20,1⟩,
   ⟨3,204,204,85,1432,20,1⟩,
   ⟨4,57,57,85,2009,10,2⟩],
  [⟨2,2494,2505,86,518,56,1⟩,
   ⟨2,2506,2517,86,571,56,1⟩,
   ⟨2,2518,2529,86,629,56,1⟩,
   ⟨3,205,205,86,1154,20,1⟩,
   ⟨3,206,206,86,1352,20,1⟩],
  [⟨2,2530,2541,87,490,56,1⟩,
   ⟨2,2542,2553,87,539,56,1⟩,
   ⟨2,2554,2565,87,594,56,1⟩,
   ⟨3,207,207,87,1087,20,1⟩,
   ⟨3,208,208,87,1274,20,1⟩,
   ⟨3,209,209,87,1489,20,1⟩,
   ⟨4,58,58,87,2043,10,2⟩],
  [⟨2,2566,2577,88,462,48,1⟩,
   ⟨2,2578,2590,88,511,56,1⟩,
   ⟨2,2591,2602,88,562,56,1⟩,
   ⟨3,210,210,88,1196,20,1⟩,
   ⟨3,211,211,88,1397,20,1⟩],
  [⟨2,2603,2615,89,440,56,1⟩,
   ⟨2,2616,2628,89,487,56,1⟩,
   ⟨2,2629,2641,89,539,56,1⟩,
   ⟨3,212,212,89,1118,20,1⟩,
   ⟨3,213,213,89,1307,20,1⟩,
   ⟨4,59,59,89,2065,10,2⟩,
   ⟨5,27,27,89,1224,12,2⟩,
   ⟨6,16,16,89,1179,14,2⟩],
  [⟨2,2642,2654,90,421,48,1⟩,
   ⟨2,2655,2667,90,465,56,1⟩,
   ⟨2,2668,2680,90,514,56,1⟩,
   ⟨2,2681,2693,90,568,56,1⟩,
   ⟨3,214,214,90,1042,20,1⟩,
   ⟨3,215,215,90,1218,20,1⟩,
   ⟨7,11,11,90,1467,12,2⟩],
  [⟨2,2694,2706,91,443,48,1⟩,
   ⟨2,2707,2719,91,489,56,1⟩,
   ⟨2,2720,2732,91,539,56,1⟩,
   ⟨3,216,216,91,969,20,1⟩,
   ⟨3,217,217,91,1131,20,1⟩,
   ⟨4,60,60,91,2075,10,2⟩],
  [⟨2,2733,2745,92,419,56,1⟩,
   ⟨2,2746,2758,92,462,56,1⟩,
   ⟨2,2759,2771,92,510,56,1⟩,
   ⟨3,218,218,92,897,20,1⟩,
   ⟨3,219,219,92,1047,20,1⟩,
   ⟨3,220,220,92,1221,20,1⟩],
  [⟨2,2772,2784,93,396,48,1⟩,
   ⟨2,2785,2797,93,436,56,1⟩,
   ⟨2,2798,2810,93,480,56,1⟩,
   ⟨3,221,221,93,966,20,1⟩,
   ⟨3,222,222,93,1126,20,1⟩,
   ⟨4,61,61,93,2074,10,2⟩,
   ⟨16,3,3,93,2601,8,5⟩],
  [⟨2,2811,2823,94,372,48,1⟩,
   ⟨2,2824,2836,94,409,48,1⟩,
   ⟨2,2837,2850,94,453,56,1⟩,
   ⟨2,2851,2863,94,498,56,1⟩,
   ⟨3,223,223,94,890,20,1⟩,
   ⟨3,224,224,94,1036,20,1⟩,
   ⟨5,28,28,94,1338,12,2⟩],
  [⟨2,2864,2876,95,385,48,1⟩,
   ⟨2,2877,2890,95,426,56,1⟩,
   ⟨2,2891,2904,95,471,56,1⟩,
   ⟨3,225,225,95,815,20,1⟩,
   ⟨3,226,226,95,949,20,1⟩,
   ⟨4,62,62,95,2062,10,2⟩,
   ⟨26,2,2,95,2651,6,7⟩],
  [⟨2,2905,2917,96,364,48,1⟩,
   ⟨2,2918,2931,96,402,48,1⟩,
   ⟨2,2932,2945,96,444,56,1⟩,
   ⟨3,227,227,96,745,20,1⟩,
   ⟨3,228,228,96,867,20,1⟩,
   ⟨3,229,229,96,1009,20,1⟩],
  [⟨2,2946,2959,97,344,48,1⟩,
   ⟨2,2960,2973,97,381,48,1⟩,
   ⟨2,2974,2987,97,420,56,1⟩,
   ⟨2,2988,3001,97,463,56,1⟩,
   ⟨3,230,230,97,790,20,1⟩,
   ⟨3,231,231,97,918,20,1⟩]]
theorem k4 : c4.flatten.all okB = true := by decide +kernel

def c5 : List (List Blk) := [
  [⟨2,3002,3015,98,358,48,1⟩,
   ⟨2,3016,3029,98,396,48,1⟩,
   ⟨2,3030,3043,98,435,56,1⟩,
   ⟨3,232,232,98,717,20,1⟩,
   ⟨3,233,233,98,833,20,1⟩,
   ⟨3,234,234,98,967,20,1⟩,
   ⟨4,63,63,98,1732,10,2⟩],
  [⟨2,3044,3057,99,336,48,1⟩,
   ⟨2,3058,3071,99,371,48,1⟩,
   ⟨2,3072,3086,99,410,56,1⟩,
   ⟨3,235,235,99,753,20,1⟩,
   ⟨3,236,236,99,874,20,1⟩],
  [⟨2,3087,3100,100,316,48,1⟩,
   ⟨2,3101,3114,100,348,48,1⟩,
   ⟨2,3115,3128,100,383,48,1⟩,
   ⟨2,3129,3143,100,423,56,1⟩,
   ⟨3,237,237,100,679,20,1⟩,
   ⟨3,238,238,100,788,20,1⟩,
   ⟨4,64,64,100,1719,10,2⟩,
   ⟨5,29,29,100,1141,12,2⟩],
  [⟨2,3144,3157,101,326,48,1⟩,
   ⟨2,3158,3171,101,358,48,1⟩,
   ⟨2,3172,3186,101,396,48,1⟩,
   ⟨3,239,239,101,610,20,1⟩,
   ⟨3,240,240,101,707,20,1⟩,
   ⟨3,241,241,101,819,20,1⟩,
   ⟨6,17,17,101,828,12,2⟩],
  [⟨2,3187,3201,102,305,48,1⟩,
   ⟨2,3202,3216,102,338,48,1⟩,
   ⟨2,3217,3231,102,373,48,1⟩,
   ⟨3,242,242,102,633,20,1⟩,
   ⟨3,243,243,102,735,20,1⟩,
   ⟨4,65,65,102,1680,8,2⟩],
  [⟨2,3232,3246,103,288,48,1⟩,
   ⟨2,3247,3261,103,317,48,1⟩,
   ⟨2,3262,3276,103,350,48,1⟩,
   ⟨2,3277,3291,103,386,48,1⟩,
   ⟨3,244,244,103,566,20,1⟩,
   ⟨3,245,245,103,655,20,1⟩,
   ⟨3,246,246,103,757,20,1⟩],
  [⟨2,3292,3306,104,297,48,1⟩,
   ⟨2,3307,3321,104,327,48,1⟩,
   ⟨2,3322,3336,104,360,48,1⟩,
   ⟨3,247,247,104,582,20,1⟩,
   ⟨3,248,248,104,674,20,1⟩,
   ⟨3,249,249,104,778,20,1⟩,
   ⟨4,66,66,104,1634,8,2⟩],
  [⟨2,3337,3352,105,278,48,1⟩,
   ⟨2,3353,3368,105,308,48,1⟩,
   ⟨2,3369,3384,105,341,48,1⟩,
   ⟨3,250,250,105,596,20,1⟩,
   ⟨3,251,251,105,688,20,1⟩,
   ⟨4,67,67,105,1883,10,2⟩],
  [⟨2,3385,3400,106,263,48,1⟩,
   ⟨2,3401,3416,106,291,48,1⟩,
   ⟨2,3417,3432,106,322,48,1⟩,
   ⟨2,3433,3448,106,356,48,1⟩,
   ⟨3,252,252,106,526,20,1⟩,
   ⟨3,253,253,106,608,20,1⟩,
   ⟨3,254,254,106,702,20,1⟩,
   ⟨5,30,30,106,948,10,2⟩,
   ⟨9,7,7,106,1439,8,3⟩],
  [⟨2,3449,3464,107,274,48,1⟩,
   ⟨2,3465,3479,107,301,48,1⟩,
   ⟨2,3480,3495,107,332,48,1⟩,
   ⟨3,255,255,107,535,20,1⟩,
   ⟨3,256,256,107,618,20,1⟩,
   ⟨4,68,68,107,1837,10,2⟩,
   ⟨11,5,5,107,1275,10,3⟩],
  [⟨2,3496,3511,108,255,48,1⟩,
   ⟨2,3512,3527,108,282,48,1⟩,
   ⟨2,3528,3543,108,310,48,1⟩,
   ⟨3,257,257,108,469,20,1⟩,
   ⟨3,258,258,108,541,20,1⟩,
   ⟨3,259,259,108,624,20,1⟩],
  [⟨2,3544,3559,109,238,48,1⟩,
   ⟨2,3560,3576,109,264,48,1⟩,
   ⟨2,3577,3592,109,291,48,1⟩,
   ⟨2,3593,3608,109,320,48,1⟩,
   ⟨3,260,260,109,473,20,1⟩,
   ⟨3,261,261,109,545,20,1⟩,
   ⟨3,262,262,109,627,20,1⟩,
   ⟨4,69,69,109,1767,8,2⟩,
   ⟨7,12,12,109,921,12,2⟩],
  [⟨2,3609,3625,110,247,48,1⟩,
   ⟨2,3626,3641,110,271,48,1⟩,
   ⟨2,3642,3658,110,299,48,1⟩,
   ⟨3,263,263,110,474,20,1⟩,
   ⟨3,264,264,110,546,20,1⟩],
  [⟨2,3659,3676,111,232,48,1⟩,
   ⟨2,3677,3693,111,256,48,1⟩,
   ⟨2,3694,3710,111,283,48,1⟩,
   ⟨3,265,265,111,412,20,1⟩,
   ⟨3,266,266,111,474,20,1⟩,
   ⟨3,267,267,111,545,20,1⟩,
   ⟨4,70,70,111,1686,8,2⟩,
   ⟨5,31,31,111,938,10,2⟩],
  [⟨2,3711,3727,112,218,40,1⟩,
   ⟨2,3728,3744,112,240,48,1⟩,
   ⟨2,3745,3761,112,264,48,1⟩,
   ⟨2,3762,3778,112,291,48,1⟩,
   ⟨3,268,268,112,410,20,1⟩,
   ⟨3,269,269,112,471,20,1⟩,
   ⟨3,270,270,112,541,20,1⟩,
   ⟨6,18,18,112,674,10,2⟩,
   ⟨8,9,9,112,1061,10,2⟩]]
theorem k5 : c5.flatten.all okB = true := by decide +kernel

def c6 : List (List Blk) := [
  [⟨2,3779,3795,113,224,48,1⟩,
   ⟨2,3796,3812,113,246,48,1⟩,
   ⟨2,3813,3829,113,271,48,1⟩,
   ⟨3,271,271,113,406,20,1⟩,
   ⟨3,272,272,113,466,20,1⟩,
   ⟨3,273,273,113,534,20,1⟩,
   ⟨4,71,71,113,1610,8,2⟩,
   ⟨13,4,4,113,1470,6,4⟩],
  [⟨2,3830,3847,114,209,48,1⟩,
   ⟨2,3848,3865,114,231,48,1⟩,
   ⟨2,3866,3883,114,255,48,1⟩,
   ⟨2,3884,3901,114,282,48,1⟩,
   ⟨3,274,274,114,401,20,1⟩,
   ⟨3,275,275,114,459,20,1⟩,
   ⟨3,276,276,114,527,20,1⟩],
  [⟨2,3902,3919,115,217,48,1⟩,
   ⟨2,3920,3937,115,240,48,1⟩,
   ⟨2,3938,3955,115,264,48,1⟩,
   ⟨3,277,277,115,394,20,1⟩,
   ⟨3,278,278,115,451,20,1⟩,
   ⟨4,72,72,115,1464,12,1⟩],
  [⟨2,3956,3973,116,203,40,1⟩,
   ⟨2,3974,3992,116,225,48,1⟩,
   ⟨2,3993,4010,116,248,48,1⟩,
   ⟨3,279,279,116,336,20,1⟩,
   ⟨3,280,280,116,385,20,1⟩,
   ⟨3,281,281,116,440,20,1⟩,
   ⟨5,32,32,116,906,10,2⟩,
   ⟨27,2,2,116,1809,5,7⟩],
  [⟨2,4011,4029,117,191,40,1⟩,
   ⟨2,4030,4048,117,212,40,1⟩,
   ⟨2,4049,4067,117,234,48,1⟩,
   ⟨2,4068,4085,117,258,48,1⟩,
   ⟨3,282,282,117,327,20,1⟩,
   ⟨3,283,283,117,375,20,1⟩,
   ⟨3,284,284,117,429,20,1⟩,
   ⟨4,73,73,117,1232,12,1⟩,
   ⟨10,6,6,117,919,8,3⟩],
  [⟨2,4086,4103,118,198,40,1⟩,
   ⟨2,4104,4121,118,217,48,1⟩,
   ⟨2,4122,4140,118,239,48,1⟩,
   ⟨3,285,285,118,317,20,1⟩,
   ⟨3,286,286,118,363,20,1⟩,
   ⟨3,287,287,118,414,20,1⟩,
   ⟨4,74,74,118,1582,12,1⟩],
  [⟨2,4141,4159,119,184,40,1⟩,
   ⟨2,4160,4177,119,202,40,1⟩,
   ⟨2,4178,4196,119,223,48,1⟩,
   ⟨2,4197,4215,119,246,48,1⟩,
   ⟨3,288,288,119,307,20,1⟩,
   ⟨3,289,289,119,350,20,1⟩,
   ⟨3,290,290,119,400,20,1⟩],
  [⟨2,4216,4234,120,188,40,1⟩,
   ⟨2,4235,4252,120,207,40,1⟩,
   ⟨2,4253,4271,120,228,48,1⟩,
   ⟨3,291,291,120,295,20,1⟩,
   ⟨3,292,292,120,337,20,1⟩,
   ⟨3,293,293,120,384,20,1⟩,
   ⟨4,75,75,120,1310,12,1⟩],
  [⟨2,4272,4290,121,174,40,1⟩,
   ⟨2,4291,4309,121,192,40,1⟩,
   ⟨2,4310,4329,121,212,48,1⟩,
   ⟨3,294,294,121,283,20,1⟩,
   ⟨3,295,295,121,322,20,1⟩,
   ⟨3,296,296,121,367,20,1⟩,
   ⟨5,33,33,121,845,8,2⟩],
  [⟨2,4330,4348,122,162,40,1⟩,
   ⟨2,4349,4368,122,179,40,1⟩,
   ⟨2,4369,4388,122,198,40,1⟩,
   ⟨2,4389,4408,122,218,48,1⟩,
   ⟨3,297,297,122,270,20,1⟩,
   ⟨3,298,298,122,307,20,1⟩,
   ⟨3,299,299,122,350,20,1⟩,
   ⟨4,76,76,122,1068,12,1⟩,
   ⟨6,19,19,122,620,10,2⟩],
  [⟨2,4409,4428,123,167,40,1⟩,
   ⟨2,4429,4448,123,184,40,1⟩,
   ⟨2,4449,4467,123,203,40,1⟩,
   ⟨3,300,300,123,256,20,1⟩,
   ⟨3,301,301,123,292,20,1⟩,
   ⟨3,302,302,123,332,20,1⟩,
   ⟨4,77,77,123,1346,12,1⟩],
  [⟨2,4468,4487,124,155,36,1⟩,
   ⟨2,4488,4508,124,171,40,1⟩,
   ⟨2,4509,4528,124,189,40,1⟩,
   ⟨2,4529,4549,124,209,40,1⟩,
   ⟨3,303,303,124,243,20,1⟩,
   ⟨3,304,304,124,275,20,1⟩,
   ⟨3,305,305,124,313,20,1⟩,
   ⟨3,306,306,124,356,20,1⟩],
  [⟨2,4550,4570,125,160,40,1⟩,
   ⟨2,4571,4591,125,177,40,1⟩,
   ⟨2,4592,4611,125,195,40,1⟩,
   ⟨3,307,307,125,260,20,1⟩,
   ⟨3,308,308,125,295,20,1⟩,
   ⟨3,309,309,125,334,20,1⟩,
   ⟨4,78,78,125,1079,12,1⟩],
  [⟨2,4612,4632,126,149,36,1⟩,
   ⟨2,4633,4654,126,165,40,1⟩,
   ⟨2,4655,4675,126,182,40,1⟩,
   ⟨2,4676,4696,126,201,40,1⟩,
   ⟨3,310,310,126,243,20,1⟩,
   ⟨3,311,311,126,276,20,1⟩,
   ⟨3,312,312,126,313,20,1⟩,
   ⟨5,34,34,126,766,8,2⟩]]
theorem k6 : c6.flatten.all okB = true := by decide +kernel

def c7 : List (List Blk) := [
  [⟨2,4697,4718,127,154,40,1⟩,
   ⟨2,4719,4739,127,170,40,1⟩,
   ⟨2,4740,4760,127,187,40,1⟩,
   ⟨3,313,313,127,227,20,1⟩,
   ⟨3,314,314,127,258,20,1⟩,
   ⟨3,315,315,127,292,20,1⟩,
   ⟨4,79,79,127,853,12,1⟩,
   ⟨7,13,13,127,559,10,2⟩,
   ⟨17,3,3,127,1030,6,4⟩],
  [⟨2,4761,4782,128,144,36,1⟩,
   ⟨2,4783,4804,128,159,40,1⟩,
   ⟨2,4805,4824,128,174,40,1⟩,
   ⟨3,316,316,128,212,20,1⟩,
   ⟨3,317,317,128,240,20,1⟩,
   ⟨3,318,318,128,271,20,1⟩,
   ⟨4,80,80,128,1051,12,1⟩],
  [⟨2,4825,4847,129,134,36,1⟩,
   ⟨2,4848,4870,129,148,40,1⟩,
   ⟨2,4871,4891,129,163,40,1⟩,
   ⟨2,4892,4913,129,180,40,1⟩,
   ⟨3,319,319,129,196,20,1⟩,
   ⟨3,320,320,129,222,20,1⟩,
   ⟨3,321,321,129,251,20,1⟩,
   ⟨3,322,322,129,284,20,1⟩],
  [⟨2,4914,4934,130,137,36,1⟩,
   ⟨2,4935,4957,130,151,40,1⟩,
   ⟨2,4958,4979,130,167,40,1⟩,
   ⟨3,323,323,130,205,20,1⟩,
   ⟨3,324,324,130,232,20,1⟩,
   ⟨3,325,325,130,261,20,1⟩,
   ⟨4,81,81,130,817,12,1⟩],
  [⟨2,4980,5002,131,128,36,1⟩,
   ⟨2,5003,5025,131,141,36,1⟩,
   ⟨2,5026,5048,131,156,40,1⟩,
   ⟨2,5049,5070,131,172,40,1⟩,
   ⟨3,326,326,131,189,20,1⟩,
   ⟨3,327,327,131,213,20,1⟩,
   ⟨3,328,328,131,240,20,1⟩,
   ⟨5,35,35,131,699,8,2⟩],
  [⟨2,5071,5094,132,132,36,1⟩,
   ⟨2,5095,5118,132,146,40,1⟩,
   ⟨2,5119,5141,132,161,40,1⟩,
   ⟨3,329,329,132,173,20,1⟩,
   ⟨3,330,330,132,195,20,1⟩,
   ⟨3,331,331,132,220,20,1⟩,
   ⟨3,332,332,132,248,20,1⟩,
   ⟨4,82,82,132,624,12,1⟩,
   ⟨6,20,20,132,518,8,2⟩],
  [⟨2,5142,5165,133,124,36,1⟩,
   ⟨2,5166,5187,133,136,36,1⟩,
   ⟨2,5188,5211,133,150,40,1⟩,
   ⟨3,333,333,133,178,20,1⟩,
   ⟨3,334,334,133,200,20,1⟩,
   ⟨3,335,335,133,225,20,1⟩,
   ⟨4,83,83,133,756,12,1⟩],
  [⟨2,5212,5234,134,115,32,1⟩,
   ⟨2,5235,5259,134,127,36,1⟩,
   ⟨2,5260,5282,134,140,36,1⟩,
   ⟨2,5283,5307,134,155,40,1⟩,
   ⟨3,336,336,134,162,20,1⟩,
   ⟨3,337,337,134,182,20,1⟩,
   ⟨3,338,338,134,204,20,1⟩,
   ⟨3,339,339,134,230,20,1⟩],
  [⟨2,5308,5329,135,118,32,1⟩,
   ⟨2,5330,5353,135,130,36,1⟩,
   ⟨2,5354,5377,135,143,40,1⟩,
   ⟨3,340,340,135,165,20,1⟩,
   ⟨3,341,341,135,185,20,1⟩,
   ⟨3,342,342,135,208,20,1⟩,
   ⟨4,84,84,135,566,12,1⟩,
   ⟨5,36,36,135,730,8,2⟩],
  [⟨2,5378,5402,136,110,32,1⟩,
   ⟨2,5403,5428,136,122,36,1⟩,
   ⟨2,5429,5453,136,135,36,1⟩,
   ⟨2,5454,5478,136,149,40,1⟩,
   ⟨3,343,343,136,149,20,1⟩,
   ⟨3,344,344,136,167,20,1⟩,
   ⟨3,345,345,136,187,20,1⟩,
   ⟨3,346,346,136,210,20,1⟩,
   ⟨4,85,85,136,678,12,1⟩],
  [⟨2,5479,5503,137,114,36,1⟩,
   ⟨2,5504,5528,137,126,36,1⟩,
   ⟨2,5529,5553,137,139,36,1⟩,
   ⟨3,347,347,137,150,20,1⟩,
   ⟨3,348,348,137,168,20,1⟩,
   ⟨3,349,349,137,188,20,1⟩,
   ⟨3,350,350,137,212,20,1⟩,
   ⟨28,2,2,137,1310,4,7⟩],
  [⟨2,5554,5577,138,106,32,1⟩,
   ⟨2,5578,5603,138,117,36,1⟩,
   ⟨2,5604,5628,138,129,36,1⟩,
   ⟨2,5629,5654,138,143,36,1⟩,
   ⟨3,351,351,138,150,20,1⟩,
   ⟨3,352,352,138,168,20,1⟩,
   ⟨3,353,353,138,189,20,1⟩,
   ⟨4,86,86,138,497,12,1⟩],
  [⟨2,5655,5681,139,110,32,1⟩,
   ⟨2,5682,5709,139,122,36,1⟩,
   ⟨2,5710,5735,139,135,36,1⟩,
   ⟨3,354,354,139,134,20,1⟩,
   ⟨3,355,355,139,150,20,1⟩,
   ⟨3,356,356,139,168,20,1⟩,
   ⟨3,357,357,139,188,20,1⟩,
   ⟨4,87,87,139,588,12,1⟩,
   ⟨5,37,37,139,749,8,2⟩,
   ⟨8,10,10,139,408,8,2⟩]]
theorem k7 : c7.flatten.all okB = true := by decide +kernel

def c8 : List (List Blk) := [
  [⟨2,5736,5760,140,103,32,1⟩,
   ⟨2,5761,5787,140,114,32,1⟩,
   ⟨2,5788,5814,140,126,36,1⟩,
   ⟨3,358,358,140,134,20,1⟩,
   ⟨3,359,359,140,149,20,1⟩,
   ⟨3,360,360,140,167,20,1⟩,
   ⟨3,361,361,140,186,20,1⟩],
  [⟨2,5815,5841,141,97,32,1⟩,
   ⟨2,5842,5868,141,107,32,1⟩,
   ⟨2,5869,5895,141,118,36,1⟩,
   ⟨2,5896,5921,141,130,36,1⟩,
   ⟨3,362,362,141,132,20,1⟩,
   ⟨3,363,363,141,147,20,1⟩,
   ⟨3,364,364,141,165,20,1⟩,
   ⟨4,88,88,141,423,12,1⟩,
   ⟨6,21,21,141,490,8,2⟩],
  [⟨2,5922,5949,142,100,32,1⟩,
   ⟨2,5950,5977,142,111,32,1⟩,
   ⟨2,5978,6006,142,123,36,1⟩,
   ⟨3,365,365,142,117,20,1⟩,
   ⟨3,366,366,142,130,20,1⟩,
   ⟨3,367,367,142,145,20,1⟩,
   ⟨3,368,368,142,162,20,1⟩,
   ⟨4,89,89,142,494,12,1⟩],
  [⟨2,6007,6032,143,94,32,1⟩,
   ⟨2,6033,6061,143,104,32,1⟩,
   ⟨2,6062,6089,143,115,36,1⟩,
   ⟨3,369,369,143,115,20,1⟩,
   ⟨3,370,370,143,128,20,1⟩,
   ⟨3,371,371,143,142,20,1⟩,
   ⟨3,372,372,143,158,20,1⟩],
  [⟨2,6090,6119,144,89,32,1⟩,
   ⟨2,6120,6150,144,99,32,1⟩,
   ⟨2,6151,6179,144,110,32,1⟩,
   ⟨3,373,373,144,112,20,1⟩,
   ⟨3,374,374,144,125,20,1⟩,
   ⟨3,375,375,144,138,20,1⟩,
   ⟨3,376,376,144,154,20,1⟩,
   ⟨4,90,90,144,348,12,1⟩,
   ⟨5,38,38,144,624,6,2⟩,
   ⟨7,14,14,144,354,8,2⟩],
  [⟨2,6180,6206,145,84,28,1⟩,
   ⟨2,6207,6236,145,93,32,1⟩,
   ⟨2,6237,6265,145,103,32,1⟩,
   ⟨2,6266,6294,145,114,32,1⟩,
   ⟨3,377,377,145,109,20,1⟩,
   ⟨3,378,378,145,121,20,1⟩,
   ⟨3,379,379,145,134,20,1⟩,
   ⟨3,380,380,145,149,20,1⟩,
   ⟨4,91,91,145,400,12,1⟩,
   ⟨9,8,8,145,540,8,2⟩],
  [⟨2,6295,6325,146,88,32,1⟩,
   ⟨2,6326,6354,146,97,32,1⟩,
   ⟨2,6355,6382,146,107,32,1⟩,
   ⟨3,381,381,146,105,20,1⟩,
   ⟨3,382,382,146,117,20,1⟩,
   ⟨3,383,383,146,130,20,1⟩,
   ⟨3,384,384,146,144,20,1⟩,
   ⟨4,92,92,146,459,12,1⟩],
  [⟨2,6383,6411,147,82,28,1⟩,
   ⟨2,6412,6442,147,91,32,1⟩,
   ⟨2,6443,6474,147,101,32,1⟩,
   ⟨3,385,385,147,102,20,1⟩,
   ⟨3,386,386,147,113,20,1⟩,
   ⟨3,387,387,147,125,20,1⟩,
   ⟨3,388,388,147,138,20,1⟩],
  [⟨2,6475,6505,148,78,28,1⟩,
   ⟨2,6506,6534,148,86,28,1⟩,
   ⟨2,6535,6565,148,95,32,1⟩,
   ⟨2,6566,6595,148,105,32,1⟩,
   ⟨3,389,389,148,98,20,1⟩,
   ⟨3,390,390,148,108,20,1⟩,
   ⟨3,391,391,148,119,20,1⟩,
   ⟨3,392,392,148,132,20,1⟩,
   ⟨4,93,93,148,315,12,1⟩,
   ⟨5,39,39,148,616,6,2⟩],
  [⟨2,6596,6627,149,81,28,1⟩,
   ⟨2,6628,6659,149,90,28,1⟩,
   ⟨2,6660,6692,149,100,32,1⟩,
   ⟨3,393,393,149,93,20,1⟩,
   ⟨3,394,394,149,103,20,1⟩,
   ⟨3,395,395,149,114,20,1⟩,
   ⟨3,396,396,149,126,20,1⟩,
   ⟨4,94,94,149,356,12,1⟩],
  [⟨2,6693,6723,150,77,28,1⟩,
   ⟨2,6724,6754,150,85,28,1⟩,
   ⟨2,6755,6786,150,94,32,1⟩,
   ⟨3,397,397,150,89,20,1⟩,
   ⟨3,398,398,150,98,20,1⟩,
   ⟨3,399,399,150,108,20,1⟩,
   ⟨3,400,400,150,119,20,1⟩,
   ⟨6,22,22,150,441,8,2⟩],
  [⟨2,6787,6816,151,72,28,1⟩,
   ⟨2,6817,6850,151,80,28,1⟩,
   ⟨2,6851,6883,151,89,28,1⟩,
   ⟨2,6884,6918,151,99,32,1⟩,
   ⟨3,401,401,151,84,20,1⟩,
   ⟨3,402,403,151,102,20,1⟩,
   ⟨3,404,404,151,113,20,1⟩,
   ⟨4,95,95,151,240,12,1⟩]]
theorem k8 : c8.flatten.all okB = true := by decide +kernel

def c9 : List (List Blk) := [
  [⟨2,6919,6954,152,77,28,1⟩,
   ⟨2,6955,6985,152,85,28,1⟩,
   ⟨2,6986,7018,152,94,32,1⟩,
   ⟨3,405,406,152,88,20,1⟩,
   ⟨3,407,407,152,96,20,1⟩,
   ⟨3,408,408,152,106,20,1⟩,
   ⟨4,96,96,152,268,12,1⟩,
   ⟨5,40,40,152,598,6,2⟩],
  [⟨2,7019,7049,153,72,28,1⟩,
   ⟨2,7050,7080,153,79,28,1⟩,
   ⟨2,7081,7116,153,88,32,1⟩,
   ⟨3,409,409,153,75,20,1⟩,
   ⟨3,410,410,153,82,20,1⟩,
   ⟨3,411,412,153,100,20,1⟩,
   ⟨4,97,97,153,297,12,1⟩],
  [⟨2,7117,7149,154,68,24,1⟩,
   ⟨2,7150,7183,154,75,28,1⟩,
   ⟨2,7184,7217,154,83,28,1⟩,
   ⟨3,413,414,154,78,16,1⟩,
   ⟨3,415,416,154,93,20,1⟩,
   ⟨3,417,417,154,102,20,1⟩],
  [⟨2,7218,7250,155,64,24,1⟩,
   ⟨2,7251,7286,155,71,28,1⟩,
   ⟨2,7287,7323,155,79,28,1⟩,
   ⟨2,7324,7359,155,88,28,1⟩,
   ⟨3,418,419,155,79,20,1⟩,
   ⟨3,420,421,155,95,20,1⟩,
   ⟨4,98,98,155,195,12,1⟩],
  [⟨2,7360,7395,156,68,28,1⟩,
   ⟨2,7396,7430,156,75,28,1⟩,
   ⟨2,7431,7464,156,83,28,1⟩,
   ⟨3,422,423,156,74,16,1⟩,
   ⟨3,424,425,156,88,20,1⟩,
   ⟨4,99,99,156,213,12,1⟩,
   ⟨5,41,41,156,578,6,2⟩,
   ⟨14,4,4,156,393,6,3⟩],
  [⟨2,7465,7494,157,63,24,1⟩,
   ⟨2,7495,7531,157,70,28,1⟩,
   ⟨2,7532,7570,157,78,28,1⟩,
   ⟨3,426,427,157,69,16,1⟩,
   ⟨3,428,429,157,82,20,1⟩,
   ⟨3,430,430,157,89,20,1⟩,
   ⟨4,100,100,157,233,12,1⟩,
   ⟨12,5,5,157,381,5,3⟩],
  [⟨2,7571,7604,158,60,24,1⟩,
   ⟨2,7605,7643,158,67,28,1⟩,
   ⟨2,7644,7679,158,74,28,1⟩,
   ⟨3,431,432,158,69,16,1⟩,
   ⟨3,433,434,158,82,20,1⟩,
   ⟨4,101,101,158,252,12,1⟩],
  [⟨2,7680,7721,159,58,24,1⟩,
   ⟨2,7722,7756,159,64,24,1⟩,
   ⟨2,7757,7795,159,71,28,1⟩,
   ⟨2,7796,7834,159,79,28,1⟩,
   ⟨3,435,435,159,58,16,1⟩,
   ⟨3,436,437,159,70,16,1⟩,
   ⟨3,438,439,159,82,20,1⟩,
   ⟨6,23,23,159,353,6,2⟩,
   ⟨29,2,2,159,620,4,6⟩],
  [⟨2,7835,7871,160,61,24,1⟩,
   ⟨2,7872,7911,160,68,28,1⟩,
   ⟨2,7912,7948,160,75,28,1⟩,
   ⟨3,440,440,160,58,16,1⟩,
   ⟨3,441,442,160,69,20,1⟩,
   ⟨3,443,444,160,82,20,1⟩,
   ⟨4,102,102,160,160,12,1⟩,
   ⟨5,42,42,160,542,5,2⟩,
   ⟨7,15,15,160,241,6,2⟩],
  [⟨2,7949,7986,161,58,24,1⟩,
   ⟨2,7987,8022,161,64,24,1⟩,
   ⟨2,8023,8062,161,71,28,1⟩,
   ⟨3,445,445,161,58,16,1⟩,
   ⟨3,446,447,161,69,16,1⟩,
   ⟨3,448,449,161,82,20,1⟩,
   ⟨4,103,103,161,172,12,1⟩,
   ⟨18,3,3,161,442,4,4⟩],
  [⟨2,8063,8108,162,56,24,1⟩,
   ⟨2,8109,8147,162,62,24,1⟩,
   ⟨2,8148,8188,162,69,28,1⟩,
   ⟨3,450,451,162,63,16,1⟩,
   ⟨3,452,453,162,74,20,1⟩,
   ⟨4,104,104,162,183,12,1⟩],
  [⟨2,8189,8224,163,53,24,1⟩,
   ⟨2,8225,8267,163,59,24,1⟩,
   ⟨2,8268,8309,163,66,24,1⟩,
   ⟨3,454,455,163,57,16,1⟩,
   ⟨3,456,457,163,67,20,1⟩,
   ⟨4,105,105,163,194,12,1⟩,
   ⟨8,11,11,163,245,6,2⟩],
  [⟨2,8310,8348,164,51,24,1⟩,
   ⟨2,8349,8394,164,57,24,1⟩,
   ⟨2,8395,8433,164,63,24,1⟩,
   ⟨3,458,459,164,51,16,1⟩,
   ⟨3,460,461,164,61,16,1⟩,
   ⟨3,462,463,164,72,16,1⟩,
   ⟨5,43,43,164,494,8,1⟩],
  [⟨2,8434,8473,165,49,20,1⟩,
   ⟨2,8474,8522,165,55,24,1⟩,
   ⟨2,8523,8564,165,61,24,1⟩,
   ⟨3,464,465,165,55,16,1⟩,
   ⟨3,466,467,165,64,20,1⟩,
   ⟨4,106,106,165,120,10,1⟩]]
theorem k9 : c9.flatten.all okB = true := by decide +kernel

def c10 : List (List Blk) := [
  [⟨2,8565,8601,166,47,20,1⟩,
   ⟨2,8602,8644,166,52,24,1⟩,
   ⟨2,8645,8690,166,58,24,1⟩,
   ⟨3,468,469,166,49,16,1⟩,
   ⟨3,470,471,166,58,16,1⟩,
   ⟨3,472,473,166,68,16,1⟩,
   ⟨4,107,107,166,125,12,1⟩,
   ⟨10,7,7,166,363,6,2⟩],
  [⟨2,8691,8739,167,46,20,1⟩,
   ⟨2,8740,8783,167,51,24,1⟩,
   ⟨2,8784,8831,167,57,24,1⟩,
   ⟨3,474,475,167,52,16,1⟩,
   ⟨3,476,477,167,61,16,1⟩,
   ⟨4,108,108,167,131,12,1⟩,
   ⟨5,44,44,167,543,5,2⟩,
   ⟨6,24,24,167,335,5,2⟩],
  [⟨2,8832,8879,168,45,20,1⟩,
   ⟨2,8880,8923,168,50,24,1⟩,
   ⟨2,8924,8973,168,56,24,1⟩,
   ⟨3,478,479,168,46,16,1⟩,
   ⟨3,480,481,168,54,16,1⟩,
   ⟨3,482,483,168,63,16,1⟩,
   ⟨4,109,109,168,135,12,1⟩],
  [⟨2,8974,9021,169,44,20,1⟩,
   ⟨2,9022,9066,169,49,20,1⟩,
   ⟨2,9067,9118,169,55,24,1⟩,
   ⟨3,484,485,169,48,16,1⟩,
   ⟨3,486,487,169,56,16,1⟩,
   ⟨4,110,110,169,139,12,1⟩],
  [⟨2,9119,9154,170,42,20,1⟩,
   ⟨2,9155,9203,170,47,20,1⟩,
   ⟨2,9204,9248,170,52,24,1⟩,
   ⟨3,488,489,170,43,14,1⟩,
   ⟨3,490,491,170,50,16,1⟩,
   ⟨3,492,493,170,58,16,1⟩],
  [⟨2,9249,9288,171,40,20,1⟩,
   ⟨2,9289,9341,171,45,20,1⟩,
   ⟨2,9342,9388,171,50,24,1⟩,
   ⟨2,9389,9440,171,56,24,1⟩,
   ⟨3,494,495,171,44,16,1⟩,
   ⟨3,496,497,171,51,16,1⟩,
   ⟨4,111,111,171,83,10,1⟩,
   ⟨5,45,45,171,381,8,1⟩],
  [⟨2,9441,9491,172,44,20,1⟩,
   ⟨2,9492,9538,172,49,20,1⟩,
   ⟨2,9539,9593,172,55,24,1⟩,
   ⟨3,498,499,172,39,14,1⟩,
   ⟨3,500,501,172,45,16,1⟩,
   ⟨3,502,503,172,52,16,1⟩,
   ⟨4,112,112,172,85,10,1⟩,
   ⟨11,6,6,172,365,4,3⟩],
  [⟨2,9594,9631,173,42,20,1⟩,
   ⟨2,9632,9682,173,47,20,1⟩,
   ⟨2,9683,9730,173,52,24,1⟩,
   ⟨3,504,505,173,40,14,1⟩,
   ⟨3,506,507,173,46,16,1⟩,
   ⟨4,113,113,173,86,10,1⟩],
  [⟨2,9731,9772,174,40,20,1⟩,
   ⟨2,9773,9828,174,45,20,1⟩,
   ⟨2,9829,9877,174,50,24,1⟩,
   ⟨3,508,509,174,35,14,1⟩,
   ⟨3,510,511,174,40,16,1⟩,
   ⟨3,512,513,174,46,16,1⟩,
   ⟨4,114,114,174,87,10,1⟩,
   ⟨7,16,16,174,213,5,2⟩],
  [⟨2,9878,9926,175,39,20,1⟩,
   ⟨2,9927,9985,175,44,20,1⟩,
   ⟨2,9986,10035,175,49,20,1⟩,
   ⟨3,514,515,175,36,14,1⟩,
   ⟨3,516,517,175,41,14,1⟩,
   ⟨3,518,519,175,47,16,1⟩,
   ⟨4,115,115,175,88,10,1⟩,
   ⟨5,46,46,175,235,8,1⟩,
   ⟨6,25,25,175,293,5,2⟩],
  [⟨2,10036,10083,176,38,20,1⟩,
   ⟨2,10084,10133,176,42,20,1⟩,
   ⟨2,10134,10187,176,47,20,1⟩,
   ⟨3,520,521,176,36,14,1⟩,
   ⟨3,522,523,176,41,14,1⟩,
   ⟨4,116,116,176,88,10,1⟩],
  [⟨2,10188,10240,177,37,20,1⟩,
   ⟨2,10241,10294,177,41,20,1⟩,
   ⟨2,10295,10351,177,46,20,1⟩,
   ⟨3,524,525,177,31,14,1⟩,
   ⟨3,526,527,177,36,14,1⟩,
   ⟨3,528,529,177,41,14,1⟩,
   ⟨4,117,117,177,87,12,1⟩],
  [⟨2,10352,10400,178,36,20,1⟩,
   ⟨2,10401,10458,178,40,20,1⟩,
   ⟨2,10459,10517,178,45,20,1⟩,
   ⟨3,530,531,178,31,14,1⟩,
   ⟨3,532,533,178,36,14,1⟩,
   ⟨3,534,535,178,40,16,1⟩,
   ⟨4,118,118,178,86,12,1⟩,
   ⟨5,47,47,178,246,8,1⟩],
  [⟨2,10518,10562,179,35,16,1⟩,
   ⟨2,10563,10623,179,39,20,1⟩,
   ⟨2,10624,10686,179,44,20,1⟩,
   ⟨3,536,537,179,31,14,1⟩,
   ⟨3,538,539,179,35,14,1⟩,
   ⟨3,540,541,179,40,16,1⟩,
   ⟨9,9,9,179,162,6,2⟩]]
theorem k10 : c10.flatten.all okB = true := by decide +kernel

def c11 : List (List Blk) := [
  [⟨2,10687,10743,180,35,16,1⟩,
   ⟨2,10744,10805,180,39,20,1⟩,
   ⟨3,542,543,180,31,14,1⟩,
   ⟨3,544,545,180,35,14,1⟩,
   ⟨3,546,547,180,40,14,1⟩,
   ⟨4,119,119,180,49,10,1⟩,
   ⟨30,2,2,180,422,3,6⟩],
  [⟨2,10806,10848,181,30,16,1⟩,
   ⟨2,10849,10912,181,34,16,1⟩,
   ⟨2,10913,10974,181,38,20,1⟩,
   ⟨3,548,549,181,30,14,1⟩,
   ⟨3,550,551,181,34,14,1⟩,
   ⟨4,120,120,181,49,10,1⟩,
   ⟨5,48,48,181,250,8,1⟩],
  [⟨2,10975,11034,182,30,16,1⟩,
   ⟨2,11035,11099,182,34,16,1⟩,
   ⟨2,11100,11162,182,38,20,1⟩,
   ⟨3,552,553,182,26,14,1⟩,
   ⟨3,554,555,182,30,12,1⟩,
   ⟨3,556,557,182,34,14,1⟩,
   ⟨4,121,121,182,47,10,1⟩],
  [⟨2,11163,11222,183,30,16,1⟩,
   ⟨2,11223,11289,183,34,16,1⟩,
   ⟨2,11290,11353,183,38,20,1⟩,
   ⟨3,558,560,183,27,14,1⟩,
   ⟨3,561,562,183,31,14,1⟩,
   ⟨3,563,564,183,35,14,1⟩,
   ⟨4,122,122,183,46,10,1⟩,
   ⟨6,26,26,183,250,4,2⟩],
  [⟨2,11354,11414,184,30,16,1⟩,
   ⟨2,11415,11483,184,34,16,1⟩,
   ⟨2,11484,11548,184,38,20,1⟩,
   ⟨3,565,566,184,27,12,1⟩,
   ⟨3,567,568,184,30,14,1⟩,
   ⟨3,569,570,184,34,14,1⟩,
   ⟨4,123,123,184,45,10,1⟩],
  [⟨2,11549,11610,185,30,16,1⟩,
   ⟨2,11611,11679,185,34,16,1⟩,
   ⟨3,571,572,185,26,12,1⟩,
   ⟨3,573,574,185,29,14,1⟩,
   ⟨3,575,576,185,33,14,1⟩,
   ⟨4,124,124,185,43,10,1⟩,
   ⟨5,49,49,185,134,8,1⟩],
  [⟨2,11680,11745,186,27,16,1⟩,
   ⟨2,11746,11809,186,30,16,1⟩,
   ⟨2,11810,11879,186,34,16,1⟩,
   ⟨3,577,578,186,25,12,1⟩,
   ⟨3,579,580,186,28,14,1⟩,
   ⟨3,581,582,186,32,14,1⟩,
   ⟨4,125,125,186,42,10,1⟩,
   ⟨8,12,12,186,136,5,2⟩],
  [⟨2,11880,11947,187,27,16,1⟩,
   ⟨2,11948,12012,187,30,16,1⟩,
   ⟨2,12013,12083,187,34,16,1⟩,
   ⟨3,583,584,187,24,12,1⟩,
   ⟨3,585,586,187,27,12,1⟩,
   ⟨3,587,588,187,30,14,1⟩,
   ⟨4,126,126,187,40,10,1⟩],
  [⟨2,12084,12152,188,27,16,1⟩,
   ⟨2,12153,12218,188,30,16,1⟩,
   ⟨2,12219,12290,188,34,16,1⟩,
   ⟨3,589,590,188,23,12,1⟩,
   ⟨3,591,592,188,26,12,1⟩,
   ⟨3,593,594,188,29,14,1⟩,
   ⟨4,127,127,188,38,10,1⟩,
   ⟨5,50,50,188,125,8,1⟩,
   ⟨7,17,17,188,163,4,2⟩],
  [⟨2,12291,12360,189,27,16,1⟩,
   ⟨2,12361,12427,189,30,16,1⟩,
   ⟨3,595,596,189,22,12,1⟩,
   ⟨3,597,599,189,26,14,1⟩,
   ⟨4,128,128,189,36,10,1⟩],
  [⟨2,12428,12497,190,24,14,1⟩,
   ⟨2,12498,12572,190,27,16,1⟩,
   ⟨2,12573,12641,190,30,16,1⟩,
   ⟨3,600,601,190,20,12,1⟩,
   ⟨3,602,603,190,23,12,1⟩,
   ⟨3,604,605,190,25,12,1⟩,
   ⟨4,129,129,190,34,10,1⟩,
   ⟨6,27,27,190,239,4,2⟩],
  [⟨2,12642,12712,191,24,14,1⟩,
   ⟨2,12713,12788,191,27,16,1⟩,
   ⟨2,12789,12858,191,30,16,1⟩,
   ⟨3,606,608,191,20,12,1⟩,
   ⟨3,609,611,191,24,12,1⟩,
   ⟨3,612,613,191,27,12,1⟩,
   ⟨4,130,130,191,33,10,1⟩,
   ⟨5,51,51,191,113,8,1⟩],
  [⟨2,12859,12931,192,24,14,1⟩,
   ⟨2,12932,13007,192,27,16,1⟩,
   ⟨2,13008,13078,192,30,16,1⟩,
   ⟨3,614,616,192,22,10,1⟩,
   ⟨3,617,619,192,25,12,1⟩,
   ⟨4,131,131,192,31,10,1⟩],
  [⟨2,13079,13153,193,24,14,1⟩,
   ⟨2,13154,13231,193,27,16,1⟩,
   ⟨3,620,622,193,20,12,1⟩,
   ⟨3,623,624,193,23,12,1⟩,
   ⟨4,132,132,193,29,10,1⟩],
  [⟨2,13232,13317,194,22,14,1⟩,
   ⟨2,13318,13406,194,25,14,1⟩,
   ⟨2,13407,13484,194,28,16,1⟩,
   ⟨3,625,626,194,18,10,1⟩,
   ⟨3,627,629,194,20,12,1⟩,
   ⟨3,630,631,194,22,12,1⟩,
   ⟨4,133,133,194,27,10,1⟩,
   ⟨5,52,52,194,99,8,1⟩]]
theorem k11 : c11.flatten.all okB = true := by decide +kernel

def c12 : List (List Blk) := [
  [⟨2,13485,13578,195,23,14,1⟩,
   ⟨2,13579,13636,195,25,14,1⟩,
   ⟨3,632,634,195,18,10,1⟩,
   ⟨3,635,636,195,20,12,1⟩,
   ⟨3,637,639,195,23,12,1⟩,
   ⟨4,134,134,195,25,10,1⟩,
   ⟨19,3,3,195,226,3,4⟩],
  [⟨2,13637,13709,196,20,12,1⟩,
   ⟨2,13710,13812,196,23,14,1⟩,
   ⟨2,13813,13897,196,26,14,1⟩,
   ⟨3,640,641,196,18,10,1⟩,
   ⟨3,642,643,196,20,10,1⟩,
   ⟨3,644,646,196,23,12,1⟩,
   ⟨4,135,135,196,24,10,1⟩],
  [⟨2,13898,13945,197,20,12,1⟩,
   ⟨2,13946,14050,197,23,14,1⟩,
   ⟨2,14051,14136,197,26,14,1⟩,
   ⟨3,647,648,197,18,10,1⟩,
   ⟨3,649,651,197,20,12,1⟩,
   ⟨4,136,136,197,22,10,1⟩,
   ⟨5,53,53,197,84,8,1⟩,
   ⟨6,28,28,197,227,4,2⟩],
  [⟨2,14137,14185,198,20,12,1⟩,
   ⟨2,14186,14291,198,23,14,1⟩,
   ⟨3,652,653,198,16,10,1⟩,
   ⟨3,654,656,198,18,10,1⟩,
   ⟨3,657,658,198,20,10,1⟩,
   ⟨4,137,137,198,21,8,1⟩,
   ⟨15,4,4,198,170,4,3⟩],
  [⟨2,14292,14350,199,18,12,1⟩,
   ⟨2,14351,14429,199,20,12,1⟩,
   ⟨2,14430,14537,199,23,14,1⟩,
   ⟨3,659,661,199,16,10,1⟩,
   ⟨3,662,663,199,18,10,1⟩,
   ⟨3,664,666,199,20,12,1⟩,
   ⟨4,138,138,199,20,8,1⟩],
  [⟨2,14538,14597,200,18,12,1⟩,
   ⟨2,14598,14640,200,19,12,1⟩,
   ⟨2,14641,14752,200,22,14,1⟩,
   ⟨3,667,669,200,16,10,1⟩,
   ⟨3,670,671,200,18,10,1⟩,
   ⟨3,672,673,200,20,10,1⟩,
   ⟨4,139,139,200,18,8,1⟩,
   ⟨4,140,140,200,26,10,1⟩,
   ⟨5,54,54,200,68,8,1⟩],
  [⟨2,14753,14849,201,18,12,1⟩,
   ⟨2,14850,14930,201,20,12,1⟩,
   ⟨2,14931,15041,201,23,14,1⟩,
   ⟨3,674,676,201,16,10,1⟩,
   ⟨3,677,679,201,18,10,1⟩,
   ⟨4,141,141,201,24,10,1⟩,
   ⟨7,18,18,201,142,4,2⟩,
   ⟨31,2,2,201,301,3,5⟩],
  [⟨2,15042,15105,202,18,12,1⟩,
   ⟨2,15106,15187,202,20,12,1⟩,
   ⟨2,15188,15300,202,23,14,1⟩,
   ⟨3,680,683,202,15,10,1⟩,
   ⟨3,684,685,202,17,10,1⟩,
   ⟨3,686,688,202,19,10,1⟩,
   ⟨4,142,142,202,22,10,1⟩],
  [⟨2,15301,15365,203,18,12,1⟩,
   ⟨2,15366,15448,203,20,12,1⟩,
   ⟨3,689,691,203,15,10,1⟩,
   ⟨3,692,693,203,17,10,1⟩,
   ⟨4,143,143,203,20,10,1⟩,
   ⟨5,55,55,203,54,8,1⟩],
  [⟨2,15449,15522,204,16,10,1⟩,
   ⟨2,15523,15630,204,18,12,1⟩,
   ⟨2,15631,15715,204,20,12,1⟩,
   ⟨3,694,697,204,14,10,1⟩,
   ⟨3,698,700,204,16,10,1⟩,
   ⟨4,144,144,204,19,8,1⟩,
   ⟨6,29,29,204,147,6,1⟩],
  [⟨2,15716,15790,205,16,10,1⟩,
   ⟨2,15791,15899,205,18,12,1⟩,
   ⟨2,15900,15985,205,20,12,1⟩,
   ⟨3,701,703,205,13,10,1⟩,
   ⟨3,704,707,205,15,10,1⟩,
   ⟨4,145,145,205,17,8,1⟩],
  [⟨2,15986,16062,206,16,10,1⟩,
   ⟨2,16063,16173,206,18,12,1⟩,
   ⟨2,16174,16261,206,20,12,1⟩,
   ⟨3,708,711,206,13,8,1⟩,
   ⟨3,712,715,206,15,10,1⟩,
   ⟨4,146,146,206,15,8,1⟩,
   ⟨5,56,56,206,42,8,1⟩,
   ⟨8,13,13,206,108,4,2⟩,
   ⟨13,5,5,206,176,3,3⟩],
  [⟨2,16262,16339,207,16,10,1⟩,
   ⟨2,16340,16452,207,18,12,1⟩,
   ⟨3,716,719,207,13,8,1⟩,
   ⟨3,720,723,207,15,10,1⟩,
   ⟨4,147,147,207,14,8,1⟩],
  [⟨2,16453,16569,208,15,10,1⟩,
   ⟨2,16570,16682,208,17,12,1⟩,
   ⟨2,16683,16783,208,19,12,1⟩,
   ⟨3,724,728,208,13,10,1⟩,
   ⟨3,729,731,208,15,10,1⟩,
   ⟨4,148,148,208,13,8,1⟩,
   ⟨4,149,149,208,18,8,1⟩]]
theorem k12 : c12.flatten.all okB = true := by decide +kernel

def c13 : List (List Blk) := [
  [⟨2,16784,16855,209,15,10,1⟩,
   ⟨2,16856,16970,209,17,12,1⟩,
   ⟨3,732,734,209,12,8,1⟩,
   ⟨3,735,738,209,14,10,1⟩,
   ⟨4,150,150,209,16,8,1⟩,
   ⟨5,57,57,209,32,6,1⟩,
   ⟨10,8,8,209,76,4,2⟩],
  [⟨2,16971,17084,210,14,10,1⟩,
   ⟨2,17085,17200,210,16,10,1⟩,
   ⟨2,17201,17318,210,18,12,1⟩,
   ⟨3,739,742,210,12,8,1⟩,
   ⟨3,743,747,210,14,10,1⟩,
   ⟨4,151,151,210,15,8,1⟩,
   ⟨6,30,30,210,127,6,1⟩,
   ⟨9,10,10,210,77,3,2⟩],
  [⟨2,17319,17442,211,15,10,1⟩,
   ⟨2,17443,17560,211,17,12,1⟩,
   ⟨3,748,751,211,12,8,1⟩,
   ⟨3,752,755,211,14,10,1⟩,
   ⟨4,152,152,211,13,8,1⟩],
  [⟨2,17561,17679,212,14,10,1⟩,
   ⟨2,17680,17743,212,15,10,1⟩,
   ⟨2,17744,17864,212,17,12,1⟩,
   ⟨3,756,759,212,12,8,1⟩,
   ⟨3,760,764,212,14,10,1⟩,
   ⟨4,153,153,212,12,8,1⟩,
   ⟨5,58,58,212,23,6,1⟩],
  [⟨2,17865,17985,213,14,10,1⟩,
   ⟨2,17986,18106,213,16,10,1⟩,
   ⟨3,765,768,213,12,8,1⟩,
   ⟨3,769,773,213,14,10,1⟩,
   ⟨4,154,154,213,11,8,1⟩,
   ⟨7,19,19,213,118,3,2⟩],
  [⟨2,18107,18219,214,13,10,1⟩,
   ⟨2,18220,18361,214,15,10,1⟩,
   ⟨3,774,777,214,12,8,1⟩,
   ⟨4,155,155,214,10,6,1⟩,
   ⟨4,156,156,214,13,8,1⟩,
   ⟨5,59,59,214,30,8,1⟩],
  [⟨2,18362,18533,215,13,10,1⟩,
   ⟨2,18534,18678,215,15,10,1⟩,
   ⟨3,778,778,215,9,8,1⟩,
   ⟨3,779,784,215,11,8,1⟩,
   ⟨3,785,788,215,13,8,1⟩,
   ⟨4,157,157,215,12,8,1⟩],
  [⟨2,18679,18854,216,13,10,1⟩,
   ⟨2,18855,19002,216,15,10,1⟩,
   ⟨3,789,793,216,11,8,1⟩,
   ⟨4,158,158,216,11,8,1⟩],
  [⟨2,19003,19180,217,13,10,1⟩,
   ⟨2,19181,19329,217,15,10,1⟩,
   ⟨3,794,796,217,9,8,1⟩,
   ⟨3,797,802,217,11,8,1⟩,
   ⟨4,159,159,217,10,6,1⟩,
   ⟨5,60,60,217,21,6,1⟩,
   ⟨6,31,31,217,49,5,1⟩],
  [⟨2,19330,19512,218,13,10,1⟩,
   ⟨3,803,805,218,9,8,1⟩,
   ⟨3,806,811,218,11,8,1⟩,
   ⟨4,160,160,218,9,6,1⟩,
   ⟨4,161,161,218,12,8,1⟩],
  [⟨2,19513,19657,219,11,8,1⟩,
   ⟨2,19658,19850,219,13,10,1⟩,
   ⟨3,812,815,219,9,8,1⟩,
   ⟨3,816,821,219,11,8,1⟩,
   ⟨4,162,162,219,11,6,1⟩],
  [⟨2,19851,19998,220,11,8,1⟩,
   ⟨2,19999,20193,220,13,10,1⟩,
   ⟨3,822,824,220,9,8,1⟩,
   ⟨3,825,830,220,11,8,1⟩,
   ⟨4,163,163,220,10,6,1⟩,
   ⟨5,61,61,220,15,6,1⟩],
  [⟨2,20194,20344,221,11,8,1⟩,
   ⟨2,20345,20542,221,13,10,1⟩,
   ⟨3,831,834,221,9,8,1⟩,
   ⟨3,835,840,221,11,8,1⟩,
   ⟨4,164,164,221,8,6,1⟩],
  [⟨2,20543,20696,222,11,8,1⟩,
   ⟨2,20697,20898,222,13,10,1⟩,
   ⟨3,841,843,222,9,8,1⟩,
   ⟨3,844,850,222,11,8,1⟩,
   ⟨4,165,165,222,8,5,1⟩,
   ⟨4,166,166,222,10,6,1⟩,
   ⟨5,62,62,222,18,6,1⟩],
  [⟨2,20899,21055,223,11,8,1⟩,
   ⟨2,21056,21260,223,13,10,1⟩,
   ⟨3,851,853,223,9,8,1⟩,
   ⟨4,167,167,223,9,6,1⟩,
   ⟨6,32,32,223,32,5,1⟩,
   ⟨32,2,2,223,139,2,5⟩],
  [⟨2,21261,21420,224,11,8,1⟩,
   ⟨3,854,855,224,7,6,1⟩,
   ⟨3,856,858,224,8,6,1⟩,
   ⟨3,859,863,224,9,8,1⟩,
   ⟨4,168,168,224,8,6,1⟩,
   ⟨7,20,20,224,113,3,2⟩],
  [⟨2,21421,21549,225,9,8,1⟩,
   ⟨2,21550,21791,225,11,8,1⟩,
   ⟨3,864,865,225,7,6,1⟩,
   ⟨3,866,868,225,8,6,1⟩,
   ⟨3,869,873,225,9,8,1⟩,
   ⟨4,169,169,225,7,5,1⟩,
   ⟨4,170,170,225,9,6,1⟩,
   ⟨5,63,63,225,12,6,1⟩,
   ⟨8,14,14,225,81,3,2⟩]]
theorem k13 : c13.flatten.all okB = true := by decide +kernel

def c14 : List (List Blk) := [
  [⟨2,21792,21922,226,9,8,1⟩,
   ⟨2,21923,22168,226,11,8,1⟩,
   ⟨3,874,875,226,7,6,1⟩,
   ⟨3,876,878,226,8,6,1⟩,
   ⟨3,879,883,226,9,8,1⟩,
   ⟨4,171,171,226,8,6,1⟩,
   ⟨11,7,7,226,50,3,2⟩],
  [⟨2,22169,22303,227,9,8,1⟩,
   ⟨2,22304,22552,227,11,8,1⟩,
   ⟨3,884,885,227,7,6,1⟩,
   ⟨3,886,889,227,8,6,1⟩,
   ⟨4,172,172,227,7,6,1⟩,
   ⟨5,64,64,227,14,6,1⟩,
   ⟨12,6,6,227,48,3,2⟩],
  [⟨2,22553,22689,228,9,8,1⟩,
   ⟨2,22690,22944,228,11,8,1⟩,
   ⟨3,890,890,228,6,6,1⟩,
   ⟨3,891,895,228,7,6,1⟩,
   ⟨3,896,899,228,8,6,1⟩,
   ⟨4,173,173,228,6,6,1⟩,
   ⟨4,174,174,228,8,6,1⟩,
   ⟨20,3,3,228,90,3,3⟩],
  [⟨2,22945,23083,229,9,8,1⟩,
   ⟨2,23084,23342,229,11,8,1⟩,
   ⟨3,900,901,229,6,6,1⟩,
   ⟨3,902,906,229,7,6,1⟩,
   ⟨3,907,909,229,8,6,1⟩,
   ⟨4,175,175,229,7,5,1⟩,
   ⟨6,33,33,229,19,5,1⟩],
  [⟨2,23343,23484,230,9,8,1⟩,
   ⟨2,23485,23746,230,11,8,1⟩,
   ⟨3,910,911,230,6,6,1⟩,
   ⟨3,912,916,230,7,6,1⟩,
   ⟨3,917,920,230,8,6,1⟩,
   ⟨4,176,176,230,6,5,1⟩,
   ⟨5,65,65,230,9,6,1⟩],
  [⟨2,23747,23892,231,9,8,1⟩,
   ⟨3,921,922,231,6,6,1⟩,
   ⟨3,923,927,231,7,6,1⟩,
   ⟨4,177,177,231,6,5,1⟩,
   ⟨4,178,178,231,7,5,1⟩],
  [⟨2,23893,23940,232,7,6,1⟩,
   ⟨2,23941,24098,232,8,8,1⟩,
   ⟨2,24099,24307,232,9,8,1⟩,
   ⟨3,928,932,232,6,6,1⟩,
   ⟨3,933,938,232,7,6,1⟩,
   ⟨4,179,179,232,6,5,1⟩,
   ⟨5,66,66,232,10,6,1⟩],
  [⟨2,24308,24356,233,7,6,1⟩,
   ⟨2,24357,24517,233,8,8,1⟩,
   ⟨2,24518,24728,233,9,8,1⟩,
   ⟨3,939,943,233,6,6,1⟩,
   ⟨3,944,948,233,7,6,1⟩,
   ⟨4,180,180,233,6,5,1⟩,
   ⟨4,181,181,233,7,5,1⟩],
  [⟨2,24729,24779,234,7,6,1⟩,
   ⟨2,24780,24943,234,8,8,1⟩,
   ⟨2,24944,25158,234,9,8,1⟩,
   ⟨3,949,954,234,6,6,1⟩,
   ⟨3,955,959,234,7,6,1⟩,
   ⟨4,182,182,234,6,5,1⟩,
   ⟨6,34,34,234,20,5,1⟩],
  [⟨2,25159,25211,235,7,6,1⟩,
   ⟨2,25212,25376,235,8,8,1⟩,
   ⟨2,25377,25595,235,9,8,1⟩,
   ⟨3,960,965,235,6,6,1⟩,
   ⟨3,966,971,235,7,6,1⟩,
   ⟨4,183,183,235,5,5,1⟩,
   ⟨4,184,184,235,7,5,1⟩,
   ⟨5,67,67,235,7,5,1⟩,
   ⟨7,21,21,235,60,4,1⟩],
  [⟨2,25596,25649,236,7,6,1⟩,
   ⟨2,25650,25818,236,8,8,1⟩,
   ⟨2,25819,26040,236,9,8,1⟩,
   ⟨3,972,977,236,6,6,1⟩,
   ⟨4,185,185,236,6,5,1⟩],
  [⟨2,26041,26095,237,7,6,1⟩,
   ⟨2,26096,26266,237,8,8,1⟩,
   ⟨3,978,981,237,5,5,1⟩,
   ⟨3,982,988,237,6,6,1⟩,
   ⟨4,186,186,237,5,5,1⟩,
   ⟨5,68,68,237,7,5,1⟩,
   ⟨9,11,11,237,59,3,2⟩],
  [⟨2,26267,26331,238,6,6,1⟩,
   ⟨2,26332,26549,238,7,6,1⟩,
   ⟨2,26550,26723,238,8,8,1⟩,
   ⟨3,989,992,238,5,5,1⟩,
   ⟨3,993,999,238,6,6,1⟩,
   ⟨4,187,187,238,5,4,1⟩,
   ⟨4,188,188,238,6,5,1⟩],
  [⟨2,26724,26789,239,6,6,1⟩,
   ⟨2,26790,27011,239,7,6,1⟩,
   ⟨2,27012,27188,239,8,8,1⟩,
   ⟨3,1000,1004,239,5,5,1⟩,
   ⟨3,1005,1011,239,6,6,1⟩,
   ⟨4,189,189,239,5,4,1⟩],
  [⟨2,27189,27256,240,6,6,1⟩,
   ⟨2,27257,27481,240,7,6,1⟩,
   ⟨2,27482,27661,240,8,8,1⟩,
   ⟨3,1012,1015,240,5,5,1⟩,
   ⟨3,1016,1023,240,6,6,1⟩,
   ⟨4,190,190,240,4,5,1⟩,
   ⟨4,191,191,240,5,5,1⟩,
   ⟨5,69,69,240,5,4,1⟩,
   ⟨6,35,35,240,10,5,1⟩]]
theorem k14 : c14.flatten.all okB = true := by decide +kernel

def c15 : List (List Blk) := [
  [⟨2,27662,27730,241,6,6,1⟩,
   ⟨2,27731,27960,241,7,6,1⟩,
   ⟨3,1024,1027,241,5,5,1⟩,
   ⟨3,1028,1035,241,6,6,1⟩,
   ⟨4,192,192,241,5,4,1⟩,
   ⟨16,4,4,241,69,2,3⟩],
  [⟨2,27961,28213,242,6,6,1⟩,
   ⟨2,28214,28446,242,7,6,1⟩,
   ⟨3,1036,1039,242,5,5,1⟩,
   ⟨4,193,193,242,4,4,1⟩,
   ⟨4,194,194,242,5,4,1⟩,
   ⟨5,70,70,242,5,4,1⟩],
  [⟨2,28447,28705,243,6,6,1⟩,
   ⟨2,28706,28942,243,7,6,1⟩,
   ⟨3,1040,1042,243,4,5,1⟩,
   ⟨3,1043,1051,243,5,5,1⟩,
   ⟨4,195,195,243,4,5,1⟩,
   ⟨8,15,15,243,64,2,2⟩],
  [⟨2,28943,29205,244,6,6,1⟩,
   ⟨2,29206,29445,244,7,6,1⟩,
   ⟨3,1052,1054,244,4,5,1⟩,
   ⟨3,1055,1063,244,5,5,1⟩,
   ⟨4,196,196,244,4,4,1⟩,
   ⟨4,197,198,244,5,5,1⟩,
   ⟨5,71,71,244,5,4,1⟩,
   ⟨33,2,2,244,96,2,5⟩],
  [⟨2,29446,29714,245,6,6,1⟩,
   ⟨3,1064,1066,245,4,5,1⟩,
   ⟨3,1067,1076,245,5,5,1⟩,
   ⟨6,36,36,245,9,5,1⟩],
  [⟨2,29715,29887,246,5,5,1⟩,
   ⟨2,29888,30232,246,6,6,1⟩,
   ⟨3,1077,1079,246,4,5,1⟩,
   ⟨3,1080,1088,246,5,5,1⟩,
   ⟨4,199,200,246,4,4,1⟩,
   ⟨5,72,72,246,5,4,1⟩,
   ⟨7,22,22,246,15,4,1⟩],
  [⟨2,30233,30409,247,5,5,1⟩,
   ⟨2,30410,30758,247,6,6,1⟩,
   ⟨3,1089,1091,247,4,5,1⟩,
   ⟨3,1092,1101,247,5,5,1⟩,
   ⟨4,201,201,247,4,4,1⟩,
   ⟨4,202,203,247,5,5,1⟩,
   ⟨10,9,9,247,37,2,2⟩],
  [⟨2,30759,30939,248,5,5,1⟩,
   ⟨2,30940,31294,248,6,6,1⟩,
   ⟨3,1102,1104,248,4,5,1⟩,
   ⟨3,1105,1114,248,5,5,1⟩],
  [⟨2,31295,31480,249,5,5,1⟩,
   ⟨2,31481,31840,249,6,6,1⟩,
   ⟨3,1115,1117,249,4,5,1⟩,
   ⟨3,1118,1127,249,5,5,1⟩,
   ⟨4,204,204,249,3,4,1⟩,
   ⟨4,205,205,249,4,4,1⟩,
   ⟨5,73,73,249,4,4,1⟩],
  [⟨2,31841,32029,250,5,5,1⟩,
   ⟨2,32030,32395,250,6,6,1⟩,
   ⟨3,1128,1130,250,4,5,1⟩,
   ⟨4,206,207,250,4,4,1⟩],
  [⟨2,32396,32588,251,5,5,1⟩,
   ⟨2,32589,32961,251,6,6,1⟩,
   ⟨3,1131,1131,251,3,4,1⟩,
   ⟨3,1132,1143,251,4,5,1⟩,
   ⟨4,208,209,251,4,4,1⟩,
   ⟨5,74,74,251,4,4,1⟩,
   ⟨6,37,37,251,5,4,1⟩],
  [⟨2,32962,33157,252,5,5,1⟩,
   ⟨3,1144,1144,252,3,4,1⟩,
   ⟨3,1145,1156,252,4,5,1⟩,
   ⟨4,210,210,252,4,4,1⟩],
  [⟨2,33158,33291,253,4,5,1⟩,
   ⟨2,33292,33735,253,5,5,1⟩,
   ⟨3,1157,1158,253,3,4,1⟩,
   ⟨3,1159,1170,253,4,5,1⟩,
   ⟨4,211,211,253,3,4,1⟩,
   ⟨5,75,75,253,3,4,1⟩],
  [⟨2,33736,33873,254,4,5,1⟩,
   ⟨2,33874,34325,254,5,5,1⟩,
   ⟨3,1171,1171,254,3,4,1⟩,
   ⟨3,1172,1183,254,4,5,1⟩,
   ⟨4,212,213,254,3,4,1⟩],
  [⟨2,34326,34465,255,4,5,1⟩,
   ⟨2,34466,34924,255,5,5,1⟩,
   ⟨3,1184,1185,255,3,4,1⟩,
   ⟨3,1186,1197,255,4,5,1⟩,
   ⟨4,214,215,255,3,4,1⟩,
   ⟨5,76,76,255,3,4,1⟩],
  [⟨2,34925,35067,256,4,5,1⟩,
   ⟨2,35068,35535,256,5,5,1⟩,
   ⟨3,1198,1199,256,3,4,1⟩,
   ⟨3,1200,1211,256,4,5,1⟩,
   ⟨4,216,216,256,3,4,1⟩,
   ⟨6,38,38,256,4,3,1⟩,
   ⟨7,23,23,256,7,4,1⟩,
   ⟨14,5,5,256,24,2,2⟩],
  [⟨2,35536,35681,257,4,5,1⟩,
   ⟨2,35682,36155,257,5,5,1⟩,
   ⟨3,1212,1213,257,3,4,1⟩,
   ⟨3,1214,1225,257,4,5,1⟩,
   ⟨4,217,218,257,3,4,1⟩,
   ⟨5,77,77,257,3,4,1⟩]]
theorem k15 : c15.flatten.all okB = true := by decide +kernel

def c16 : List (List Blk) := [
  [⟨2,36156,36305,258,4,5,1⟩,
   ⟨2,36306,36787,258,5,5,1⟩,
   ⟨3,1226,1227,258,3,4,1⟩,
   ⟨3,1228,1240,258,4,5,1⟩,
   ⟨4,219,220,258,3,4,1⟩],
  [⟨2,36788,36939,259,4,5,1⟩,
   ⟨2,36940,37429,259,5,5,1⟩,
   ⟨3,1241,1241,259,3,4,1⟩,
   ⟨4,221,222,259,3,4,1⟩,
   ⟨5,78,78,259,3,3,1⟩,
   ⟨8,16,16,259,27,4,1⟩],
  [⟨2,37430,37586,260,4,5,1⟩,
   ⟨3,1242,1256,260,3,4,1⟩,
   ⟨4,223,224,260,3,4,1⟩],
  [⟨2,37587,37639,261,3,4,1⟩,
   ⟨2,37640,38243,261,4,5,1⟩,
   ⟨3,1257,1270,261,3,4,1⟩,
   ⟨4,225,226,261,3,4,1⟩,
   ⟨5,79,79,261,3,3,1⟩,
   ⟨6,39,39,261,3,3,1⟩],
  [⟨2,38244,38299,262,3,4,1⟩,
   ⟨2,38300,38913,262,4,5,1⟩,
   ⟨3,1271,1285,262,3,4,1⟩,
   ⟨4,227,228,262,3,4,1⟩,
   ⟨9,12,12,262,39,2,2⟩,
   ⟨21,3,3,262,39,2,3⟩],
  [⟨2,38914,38969,263,3,4,1⟩,
   ⟨2,38970,39594,263,4,5,1⟩,
   ⟨3,1286,1300,263,3,4,1⟩,
   ⟨5,80,80,263,3,3,1⟩],
  [⟨2,39595,39653,264,3,4,1⟩,
   ⟨2,39654,40286,264,4,5,1⟩,
   ⟨3,1301,1315,264,3,4,1⟩,
   ⟨4,229,230,264,2,3,1⟩],
  [⟨2,40287,40347,265,3,4,1⟩,
   ⟨2,40348,40992,265,4,5,1⟩,
   ⟨3,1316,1331,265,3,4,1⟩,
   ⟨4,231,232,265,2,3,1⟩,
   ⟨5,81,81,265,3,3,1⟩,
   ⟨6,40,40,265,3,4,1⟩,
   ⟨7,24,24,265,5,3,1⟩,
   ⟨34,2,2,265,56,2,4⟩],
  [⟨2,40993,41053,266,3,4,1⟩,
   ⟨2,41054,41710,266,4,5,1⟩,
   ⟨3,1332,1346,266,3,4,1⟩,
   ⟨4,233,234,266,2,3,1⟩],
  [⟨2,41711,41774,267,3,4,1⟩,
   ⟨2,41775,42439,267,4,5,1⟩,
   ⟨3,1347,1362,267,3,4,1⟩,
   ⟨4,235,236,267,2,3,1⟩,
   ⟨5,82,82,267,2,3,1⟩],
  [⟨2,42440,42506,268,3,4,1⟩,
   ⟨2,42507,43183,268,4,5,1⟩,
   ⟨3,1363,1378,268,3,4,1⟩,
   ⟨4,237,238,268,2,3,1⟩],
  [⟨2,43184,43251,269,3,4,1⟩,
   ⟨4,239,240,269,2,3,1⟩,
   ⟨5,83,83,269,2,3,1⟩],
  [⟨2,43252,44010,270,3,4,1⟩,
   ⟨3,1379,1387,270,2,3,1⟩,
   ⟨3,1388,1410,270,3,4,1⟩,
   ⟨4,241,242,270,2,3,1⟩,
   ⟨6,41,41,270,2,3,1⟩],
  [⟨2,44011,44782,271,3,4,1⟩,
   ⟨4,243,244,271,2,3,1⟩,
   ⟨5,84,84,271,2,3,1⟩],
  [⟨2,44783,45566,272,3,4,1⟩,
   ⟨3,1411,1420,272,2,3,1⟩,
   ⟨3,1421,1443,272,3,4,1⟩,
   ⟨4,245,246,272,2,3,1⟩],
  [⟨2,45567,46367,273,3,4,1⟩,
   ⟨4,247,248,273,2,3,1⟩,
   ⟨5,85,85,273,2,3,1⟩,
   ⟨11,8,8,273,25,2,2⟩],
  [⟨2,46368,47179,274,3,4,1⟩,
   ⟨3,1444,1453,274,2,3,1⟩,
   ⟨4,249,251,274,2,3,1⟩,
   ⟨7,25,25,274,3,3,1⟩],
  [⟨2,47180,48007,275,3,4,1⟩,
   ⟨3,1454,1470,275,2,3,1⟩,
   ⟨5,86,86,275,2,3,1⟩,
   ⟨6,42,42,275,2,3,1⟩,
   ⟨8,17,17,275,4,3,1⟩],
  [⟨2,48008,48850,276,3,4,1⟩,
   ⟨3,1471,1488,276,2,3,1⟩,
   ⟨4,252,255,276,2,3,1⟩],
  [⟨2,48851,49707,277,3,4,1⟩,
   ⟨3,1489,1505,277,2,3,1⟩,
   ⟨5,87,88,277,2,3,1⟩],
  [⟨2,49708,50579,278,3,4,1⟩,
   ⟨3,1506,1523,278,2,3,1⟩,
   ⟨4,256,260,278,2,3,1⟩],
  [⟨3,1524,1541,279,2,3,1⟩,
   ⟨6,43,43,279,2,3,1⟩],
  [⟨2,50580,51084,280,2,3,1⟩,
   ⟨2,51085,52371,280,3,4,1⟩,
   ⟨3,1542,1559,280,2,3,1⟩,
   ⟨4,261,264,280,2,3,1⟩,
   ⟨5,89,89,280,2,3,1⟩,
   ⟨10,10,10,280,31,2,2⟩]]
theorem k16 : c16.flatten.all okB = true := by decide +kernel

def c17 : List (List Blk) := [
  [⟨3,1560,1577,281,2,3,1⟩],
  [⟨2,52372,52896,282,2,3,1⟩,
   ⟨2,52897,54225,282,3,4,1⟩,
   ⟨4,265,269,282,2,3,1⟩,
   ⟨5,90,91,282,2,3,1⟩,
   ⟨13,6,6,282,19,2,2⟩],
  [⟨3,1578,1614,283,2,3,1⟩,
   ⟨7,26,26,283,2,2,1⟩],
  [⟨2,54226,54774,284,2,3,1⟩,
   ⟨6,44,44,284,1,2,1⟩,
   ⟨17,4,4,284,13,2,2⟩],
  [⟨2,54775,55737,285,2,3,1⟩,
   ⟨3,1615,1652,285,2,3,1⟩,
   ⟨4,270,270,285,1,2,1⟩,
   ⟨4,271,276,285,2,3,1⟩,
   ⟨9,13,13,285,5,3,1⟩],
  [⟨2,55738,56717,286,2,3,1⟩,
   ⟨5,92,92,286,1,2,1⟩,
   ⟨12,7,7,286,22,2,2⟩],
  [⟨2,56718,57715,287,2,3,1⟩,
   ⟨3,1653,1691,287,2,3,1⟩,
   ⟨5,93,93,287,1,2,1⟩,
   ⟨35,2,2,287,35,1,5⟩],
  [⟨2,57716,58730,288,2,3,1⟩,
   ⟨4,277,277,288,1,2,1⟩,
   ⟨4,278,283,288,2,3,1⟩,
   ⟨6,45,45,288,1,2,1⟩],
  [⟨2,58731,59766,289,2,3,1⟩,
   ⟨3,1692,1731,289,2,3,1⟩,
   ⟨5,94,94,289,1,2,1⟩,
   ⟨8,18,18,289,2,3,1⟩],
  [⟨2,59767,60817,290,2,3,1⟩],
  [⟨2,60818,61888,291,2,3,1⟩,
   ⟨3,1732,1772,291,2,3,1⟩,
   ⟨4,284,285,291,1,2,1⟩,
   ⟨5,95,95,291,1,2,1⟩,
   ⟨7,27,27,291,2,2,1⟩],
  [⟨2,61889,62977,292,2,3,1⟩,
   ⟨4,286,287,292,1,2,1⟩,
   ⟨5,96,96,292,1,2,1⟩,
   ⟨6,46,46,292,1,2,1⟩],
  [⟨4,288,290,293,1,2,1⟩],
  [⟨2,62978,65216,294,2,3,1⟩,
   ⟨3,1773,1781,294,1,2,1⟩,
   ⟨3,1782,1835,294,2,3,1⟩,
   ⟨4,291,292,294,1,2,1⟩,
   ⟨5,97,97,294,1,2,1⟩],
  [⟨4,293,295,295,1,2,1⟩],
  [⟨2,65217,67533,296,2,3,1⟩,
   ⟨4,296,297,296,1,2,1⟩,
   ⟨5,98,99,296,1,2,1⟩,
   ⟨6,47,47,296,1,2,1⟩,
   ⟨22,3,3,296,16,2,2⟩],
  [⟨3,1836,1844,297,1,2,1⟩,
   ⟨4,298,300,297,1,2,1⟩],
  [⟨2,67534,69935,298,2,3,1⟩,
   ⟨3,1845,1866,298,1,2,1⟩,
   ⟨4,301,303,298,1,2,1⟩],
  [⟨3,1867,1888,299,1,2,1⟩,
   ⟨5,100,101,299,1,2,1⟩,
   ⟨7,28,28,299,1,2,1⟩],
  [⟨2,69936,72420,300,2,3,1⟩,
   ⟨3,1889,1910,300,1,2,1⟩,
   ⟨4,304,308,300,1,2,1⟩,
   ⟨6,48,48,300,1,2,1⟩],
  [⟨3,1911,1933,301,1,2,1⟩],
  [⟨3,1934,1955,302,1,2,1⟩,
   ⟨4,309,314,302,1,2,1⟩,
   ⟨5,102,103,302,1,2,1⟩],
  [⟨2,72421,72945,303,1,2,1⟩,
   ⟨2,72946,76317,303,2,3,1⟩,
   ⟨3,1956,1978,303,1,2,1⟩,
   ⟨8,19,19,303,1,2,1⟩],
  [⟨3,1979,2002,304,1,2,1⟩,
   ⟨4,315,319,304,1,2,1⟩,
   ⟨6,49,49,304,1,2,1⟩],
  [⟨3,2003,2025,305,1,2,1⟩,
   ⟨5,104,105,305,1,2,1⟩,
   ⟨15,5,5,305,16,2,2⟩],
  [⟨2,76318,76885,306,1,2,1⟩,
   ⟨2,76886,80426,306,2,3,1⟩,
   ⟨3,2026,2049,306,1,2,1⟩,
   ⟨4,320,325,306,1,2,1⟩,
   ⟨9,14,14,306,1,2,1⟩],
  [⟨7,29,29,307,1,2,1⟩],
  [⟨3,2050,2098,308,1,2,1⟩,
   ⟨5,106,107,308,1,2,1⟩,
   ⟨6,50,50,308,1,2,1⟩,
   ⟨36,2,2,308,15,1,4⟩],
  [⟨2,80427,81036,309,1,2,1⟩,
   ⟨4,326,333,309,1,2,1⟩],
  [⟨2,81037,82469,310,1,2,1⟩,
   ⟨3,2099,2147,310,1,2,1⟩],
  [⟨2,82470,83929,311,1,2,1⟩,
   ⟨5,108,110,311,1,2,1⟩,
   ⟨10,11,11,311,1,2,1⟩],
  [⟨2,83930,85413,312,1,2,1⟩,
   ⟨3,2148,2198,312,1,2,1⟩,
   ⟨4,334,342,312,1,2,1⟩,
   ⟨6,51,51,312,1,2,1⟩]]
theorem k17 : c17.flatten.all okB = true := by decide +kernel

def c18 : List (List Blk) := [
  [⟨2,85414,86924,313,1,2,1⟩],
  [⟨2,86925,88462,314,1,2,1⟩,
   ⟨3,2199,2250,314,1,2,1⟩,
   ⟨11,9,9,314,2,2,1⟩],
  [⟨2,88463,90027,315,1,2,1⟩,
   ⟨4,343,352,315,1,2,1⟩,
   ⟨5,111,113,315,1,2,1⟩,
   ⟨7,30,30,315,1,2,1⟩],
  [⟨2,90028,91621,316,1,2,1⟩,
   ⟨6,52,53,316,1,2,1⟩,
   ⟨8,20,20,316,1,2,1⟩],
  [⟨3,2251,2331,317,1,2,1⟩],
  [⟨2,91622,94896,318,1,2,1⟩],
  [⟨4,353,364,319,1,2,1⟩],
  [⟨2,94897,98286,320,1,2,1⟩,
   ⟨3,2332,2414,320,1,2,1⟩,
   ⟨5,114,117,320,1,2,1⟩],
  [],
  [⟨2,98287,101797,322,1,2,1⟩,
   ⟨7,31,31,322,1,2,1⟩],
  [⟨3,2415,2500,323,1,2,1⟩,
   ⟨4,365,377,323,1,2,1⟩,
   ⟨6,54,55,323,1,2,1⟩],
  [⟨2,101798,105436,324,1,2,1⟩],
  [⟨5,118,121,325,1,2,1⟩],
  [⟨2,105437,109204,326,1,2,1⟩,
   ⟨9,15,15,326,1,2,1⟩,
   ⟨18,4,4,326,4,1,2⟩],
  [⟨3,2501,2620,327,1,2,1⟩],
  [⟨4,378,394,328,1,2,1⟩],
  [⟨2,109205,115112,329,1,2,1⟩,
   ⟨7,32,32,329,1,2,1⟩,
   ⟨8,21,21,329,1,2,1⟩,
   ⟨37,2,2,329,10,1,3⟩],
  [⟨6,56,57,330,1,2,1⟩,
   ⟨23,3,3,330,4,1,2⟩],
  [⟨3,2621,2746,331,1,2,1⟩,
   ⟨5,122,126,331,1,2,1⟩],
  [⟨2,115113,121341,332,1,2,1⟩],
  [⟨4,395,412,333,1,2,1⟩],
  [],
  [⟨2,121342,127915,335,1,2,1⟩],
  [⟨3,2747,2912,336,1,2,1⟩,
   ⟨7,33,33,336,0,1,1⟩],
  [⟨5,127,132,337,1,2,1⟩,
   ⟨6,58,58,337,0,1,1⟩,
   ⟨12,8,8,337,1,2,1⟩,
   ⟨14,6,6,337,1,2,1⟩],
  [],
  [⟨2,127916,137233,339,1,2,1⟩,
   ⟨4,413,434,339,1,2,1⟩,
   ⟨10,12,12,339,0,1,1⟩],
  [⟨6,59,59,340,0,1,1⟩],
  [⟨3,2913,3088,341,1,2,1⟩,
   ⟨8,22,22,341,0,1,1⟩],
  [],
  [⟨2,137234,147234,343,1,2,1⟩,
   ⟨6,60,60,343,0,1,1⟩,
   ⟨7,34,34,343,0,1,1⟩],
  [⟨5,133,133,344,0,1,1⟩],
  [⟨4,435,458,345,1,2,1⟩,
   ⟨5,134,134,345,0,1,1⟩,
   ⟨9,16,16,345,0,1,1⟩],
  [⟨6,61,61,346,0,1,1⟩,
   ⟨13,7,7,346,0,1,1⟩],
  [⟨3,3089,3314,347,1,2,1⟩,
   ⟨5,135,136,347,0,1,1⟩],
  [⟨2,147235,160772,348,1,2,1⟩],
  [⟨5,137,138,349,0,1,1⟩,
   ⟨6,62,62,349,0,1,1⟩,
   ⟨7,35,35,349,0,1,1⟩],
  [],
  [⟨5,139,140,351,0,1,1⟩,
   ⟨11,10,10,351,0,1,1⟩,
   ⟨38,2,2,351,6,1,3⟩],
  [⟨4,459,462,352,0,1,1⟩,
   ⟨6,63,63,352,0,1,1⟩,
   ⟨8,23,23,352,0,1,1⟩],
  [⟨2,160773,175562,353,1,2,1⟩,
   ⟨4,463,466,353,0,1,1⟩],
  [⟨3,3315,3346,354,0,1,1⟩,
   ⟨4,467,470,354,0,1,1⟩,
   ⟨5,141,143,354,0,1,1⟩],
  [⟨3,3347,3386,355,0,1,1⟩,
   ⟨6,64,64,355,0,1,1⟩,
   ⟨16,5,5,355,1,1,1⟩],
  [⟨3,3387,3426,356,0,1,1⟩,
   ⟨4,471,478,356,0,1,1⟩,
   ⟨7,36,36,356,0,1,1⟩],
  [⟨3,3427,3467,357,0,1,1⟩,
   ⟨5,144,146,357,0,1,1⟩],
  [⟨3,3468,3508,358,0,1,1⟩,
   ⟨4,479,487,358,0,1,1⟩,
   ⟨6,65,65,358,0,1,1⟩],
  [⟨2,175563,195128,359,1,2,1⟩,
   ⟨3,3509,3550,359,0,1,1⟩],
  [⟨3,3551,3592,360,0,1,1⟩,
   ⟨4,488,496,360,0,1,1⟩,
   ⟨5,147,149,360,0,1,1⟩],
  [⟨3,3593,3635,361,0,1,1⟩,
   ⟨6,66,67,361,0,1,1⟩],
  [⟨3,3636,3678,362,0,1,1⟩,
   ⟨4,497,505,362,0,1,1⟩,
   ⟨7,37,37,362,0,1,1⟩,
   ⟨9,17,17,362,0,1,1⟩]]
theorem k18 : c18.flatten.all okB = true := by decide +kernel

def c19 : List (List Blk) := [
  [⟨5,150,152,363,0,1,1⟩,
   ⟨8,24,24,363,0,1,1⟩],
  [⟨3,3679,3766,364,0,1,1⟩,
   ⟨10,13,13,364,0,1,1⟩,
   ⟨24,3,3,364,3,1,2⟩],
  [⟨4,506,518,365,0,1,1⟩],
  [⟨2,195129,198008,366,0,1,1⟩,
   ⟨3,3767,3856,366,0,1,1⟩],
  [⟨2,198009,201548,367,0,1,1⟩,
   ⟨5,153,157,367,0,1,1⟩,
   ⟨6,68,69,367,0,1,1⟩],
  [⟨2,201549,205153,368,0,1,1⟩,
   ⟨3,3857,3949,368,0,1,1⟩,
   ⟨4,519,532,368,0,1,1⟩,
   ⟨7,38,38,368,0,1,1⟩],
  [⟨2,205154,208816,369,0,1,1⟩,
   ⟨19,4,4,369,0,1,1⟩],
  [⟨2,208817,212552,370,0,1,1⟩,
   ⟨3,3950,4043,370,0,1,1⟩],
  [⟨2,212553,216354,371,0,1,1⟩,
   ⟨4,533,547,371,0,1,1⟩],
  [⟨2,216355,220224,372,0,1,1⟩,
   ⟨5,158,162,372,0,1,1⟩,
   ⟨39,2,2,372,3,1,2⟩],
  [⟨2,220225,224165,373,0,1,1⟩,
   ⟨3,4044,4189,373,0,1,1⟩,
   ⟨6,70,71,373,0,1,1⟩,
   ⟨7,39,39,373,0,1,1⟩,
   ⟨8,25,25,373,0,1,1⟩],
  [],
  [⟨2,224166,232252,375,0,1,1⟩,
   ⟨4,548,566,375,0,1,1⟩],
  [⟨3,4190,4341,376,0,1,1⟩],
  [⟨2,232253,240638,377,0,1,1⟩,
   ⟨5,163,168,377,0,1,1⟩],
  [⟨6,72,74,378,0,1,1⟩,
   ⟨9,18,18,378,0,1,1⟩],
  [⟨2,240639,249331,379,0,1,1⟩,
   ⟨3,4342,4497,379,0,1,1⟩,
   ⟨4,567,587,379,0,1,1⟩,
   ⟨7,40,41,379,0,1,1⟩],
  [],
  [⟨2,249332,258330,381,0,1,1⟩],
  [⟨5,169,174,382,0,1,1⟩,
   ⟨12,9,9,382,0,1,1⟩],
  [⟨3,4498,4715,383,0,1,1⟩,
   ⟨8,26,26,383,0,1,1⟩],
  [⟨2,258331,272456,384,0,1,1⟩,
   ⟨4,588,614,384,0,1,1⟩],
  [⟨11,11,11,385,0,1,1⟩],
  [⟨6,75,77,386,0,1,1⟩],
  [⟨2,272457,287349,387,0,1,1⟩,
   ⟨3,4716,4944,387,0,1,1⟩],
  [⟨5,175,182,388,0,1,1⟩,
   ⟨10,14,14,388,0,1,1⟩],
  [⟨4,615,642,389,0,1,1⟩],
  [⟨2,287350,303062,390,0,1,1⟩,
   ⟨7,42,43,390,0,1,1⟩],
  [],
  [⟨3,4945,5246,392,0,1,1⟩,
   ⟨15,6,6,392,0,1,1⟩],
  [⟨6,78,81,393,0,1,1⟩,
   ⟨8,27,27,393,0,1,1⟩],
  [⟨2,303063,325364,394,0,1,1⟩,
   ⟨9,19,19,394,0,1,1⟩],
  [⟨4,643,677,395,0,1,1⟩,
   ⟨5,183,191,395,0,1,1⟩],
  [],
  [⟨3,5247,5566,397,0,1,1⟩,
   ⟨25,3,3,397,0,1,1⟩],
  [⟨2,325365,349314,398,0,1,1⟩],
  [],
  [⟨7,44,45,400,0,1,1⟩],
  [⟨13,8,8,401,0,1,1⟩],
  [⟨4,678,720,402,0,1,1⟩,
   ⟨8,28,29,402,0,1,1⟩],
  [⟨2,349315,381762,403,0,1,1⟩,
   ⟨3,5567,5976,403,0,1,1⟩,
   ⟨5,192,202,403,0,1,1⟩,
   ⟨6,82,86,403,0,1,1⟩],
  [⟨17,5,5,404,0,1,1⟩],
  [],
  [⟨14,7,7,406,0,1,1⟩],
  [],
  [⟨2,381763,417233,408,0,1,1⟩],
  [⟨9,20,20,409,0,1,1⟩,
   ⟨10,15,15,409,0,1,1⟩],
  [⟨3,5977,6493,410,0,1,1⟩,
   ⟨4,721,773,410,0,1,1⟩,
   ⟨7,46,48,410,0,1,1⟩],
  [],
  [⟨5,203,216,412,0,1,1⟩],
  [],
  [⟨2,417234,464189,414,0,1,1⟩,
   ⟨6,87,91,414,0,1,1⟩],
  [⟨11,12,12,415,0,1,1⟩],
  [],
  [],
  [⟨3,6494,7140,418,0,1,1⟩],
  [⟨4,774,838,419,0,1,1⟩],
  [⟨8,30,31,420,0,1,1⟩],
  [⟨2,464190,525722,421,0,1,1⟩],
  [⟨5,217,232,422,0,1,1⟩,
   ⟨9,21,21,422,0,1,1⟩,
   ⟨12,10,10,422,0,1,1⟩],
  [],
  [⟨7,49,51,424,0,1,1⟩],
  [⟨6,92,98,425,0,1,1⟩],
  [],
  [⟨3,7141,7945,427,0,1,1⟩],
  [],
  [⟨2,525723,606148,429,0,1,1⟩,
   ⟨4,839,916,429,0,1,1⟩],
  [],
  [],
  [],
  [⟨5,233,248,433,0,1,1⟩]]
theorem k19 : c19.flatten.all okB = true := by decide +kernel

def c20 : List (List Blk) := [
  [],
  [],
  [],
  [⟨3,7946,8946,437,0,1,1⟩,
   ⟨7,52,52,437,0,1,1⟩],
  [⟨2,606149,711469,438,0,1,1⟩],
  [⟨6,99,101,439,0,1,1⟩],
  [⟨4,917,980,440,0,1,1⟩],
  [],
  [],
  [],
  [⟨5,249,255,444,0,1,1⟩],
  [],
  [],
  [],
  [⟨2,711470,850196,448,0,1,1⟩,
   ⟨3,8947,9970,448,0,1,1⟩],
  [⟨4,981,1023,449,0,1,1⟩],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [⟨2,850197,981268,459,0,1,1⟩,
   ⟨3,9971,10321,459,0,1,1⟩],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [⟨2,981269,1048575,468,0,1,1⟩]]
theorem k20 : c20.flatten.all okB = true := by decide +kernel

def table : List (List Blk) :=
  c0 ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ (c6 ++ (c7 ++ (c8 ++ (c9 ++ (c10 ++ (c11 ++ (c12 ++ (c13 ++ (c14 ++ (c15 ++ (c16 ++ (c17 ++ (c18 ++ (c19 ++ (c20))))))))))))))))))))

theorem table_ok : ∀ B ∈ table.flatten, okB B = true := by
  unfold table
  simp only [List.flatten_append, List.mem_append]
  rintro B (h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h)
  · exact List.all_eq_true.mp k0 B h
  · exact List.all_eq_true.mp k1 B h
  · exact List.all_eq_true.mp k2 B h
  · exact List.all_eq_true.mp k3 B h
  · exact List.all_eq_true.mp k4 B h
  · exact List.all_eq_true.mp k5 B h
  · exact List.all_eq_true.mp k6 B h
  · exact List.all_eq_true.mp k7 B h
  · exact List.all_eq_true.mp k8 B h
  · exact List.all_eq_true.mp k9 B h
  · exact List.all_eq_true.mp k10 B h
  · exact List.all_eq_true.mp k11 B h
  · exact List.all_eq_true.mp k12 B h
  · exact List.all_eq_true.mp k13 B h
  · exact List.all_eq_true.mp k14 B h
  · exact List.all_eq_true.mp k15 B h
  · exact List.all_eq_true.mp k16 B h
  · exact List.all_eq_true.mp k17 B h
  · exact List.all_eq_true.mp k18 B h
  · exact List.all_eq_true.mp k19 B h
  · exact List.all_eq_true.mp k20 B h

theorem table_grp : grp 0 table = true := by decide +kernel

theorem table_cov : ∀ n < 40, 2 ≤ n →
    cov n 2 (table.flatten.filter (fun B => Nat.beq B.n n)) = true := by decide +kernel

end OMA.P_sharp_exponent_for_absolute_disjunctiveness_R1_H2

theorem OMA.solution : OMA.R_sharp_exponent_for_absolute_disjunctiveness_R1.H2 :=
  OMA.P_sharp_exponent_for_absolute_disjunctiveness_R1_H2.finish
    OMA.P_sharp_exponent_for_absolute_disjunctiveness_R1_H2.table
    OMA.P_sharp_exponent_for_absolute_disjunctiveness_R1_H2.table_ok
    OMA.P_sharp_exponent_for_absolute_disjunctiveness_R1_H2.table_grp
    OMA.P_sharp_exponent_for_absolute_disjunctiveness_R1_H2.table_cov
