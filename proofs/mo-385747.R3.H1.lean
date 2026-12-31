import OMAReductions.R_mo_385747_R3

/-
十进制证明改编自 Woohyuk Cho 的 Exactly three digital rivers in base ten。
https://zenodo.org/records/25549638 (DigitalRivers-Companion, Lean sources).

MIT License

Copyright (c) 2026 Woohyuk Cho

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
namespace ZeroCycle.Short

structure Radix where
  b : Nat
  D : Nat
  minD : 5 ≤ D
  maxD : D ≤ 15
  base : b = D+1
  decimal : D = 9

namespace Radix
variable (R : Radix)

def startup (_ : Radix) : Nat := 0

set_option maxHeartbeats 2400000 in
theorem low : 5 ≤ R.D := R.minD
set_option maxHeartbeats 2400000 in
theorem large : 6 ≤ R.b := by rw [R.base];have := R.low;omega
set_option maxHeartbeats 2400000 in
theorem pos : 0 < R.b := Nat.lt_of_lt_of_le (by decide : 0 < 6) R.large
set_option maxHeartbeats 2400000 in
theorem nontriv : 1 < R.b := Nat.lt_of_lt_of_le (by decide : 1 < 6) R.large
set_option maxHeartbeats 2400000 in
theorem dPos : 0 < R.D := Nat.lt_of_lt_of_le (by decide : 0 < 5) R.low

set_option maxHeartbeats 2400000 in
theorem exponentBound : 2*R.startup+5 ≤ R.D := by
  unfold startup;have := R.low;omega

set_option maxHeartbeats 2400000 in
theorem pow_pos (k : Nat) : 0 < R.b^k := Nat.pow_pos R.pos
set_option maxHeartbeats 2400000 in
theorem pow_mono {i j : Nat} (h : i ≤ j) : R.b^i ≤ R.b^j := Nat.pow_le_pow_right R.pos h
set_option maxHeartbeats 2400000 in
theorem grows (n : Nat) : n < R.b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := Nat.mul_le_mul_left (R.b^n) R.large
    rw [Nat.pow_succ]
    omega

def s (x : Nat) : Nat :=
  if x = 0 then 0 else x%R.b + s (x/R.b)
termination_by x
decreasing_by exact Nat.div_lt_self (by omega) R.nontriv

def F (x : Nat) := x+R.s x
def T (d x : Nat) := R.F x+d

def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => iter f n (f x)

def Meet (e x y : Nat) := ∃ i j, iter (R.T e) i x = iter (R.T e) j y

set_option maxHeartbeats 2400000 in
theorem s_zero : R.s 0 = 0 := by rw [s]; simp
set_option maxHeartbeats 2400000 in
theorem s_div (x : Nat) : R.s x = R.s (x/R.b)+x%R.b := by
  by_cases h : x = 0
  · subst x; simp [R.s_zero]
  rw [s, if_neg h, Nat.add_comm]

set_option maxHeartbeats 2400000 in
theorem digit (p i : Nat) (hi : i < R.b) : R.s (R.b*p+i) = R.s p + i := by
  rw [R.s_div (R.b*p+i),Nat.mul_add_div R.pos,Nat.mul_add_mod,Nat.mod_eq_of_lt hi,
      Nat.div_eq_of_lt hi,Nat.add_zero]

set_option maxHeartbeats 2400000 in
theorem small (x : Nat) (h : x < R.b) : R.s x = x := by
  simpa [R.s_zero] using R.digit 0 x h

set_option maxHeartbeats 2400000 in
theorem s_pos (x : Nat) (hx : 0 < x) : 0 < R.s x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x < R.b
    · rwa [R.small x h]
    have t := ih (x/R.b) (Nat.div_lt_self hx R.nontriv)
      ((Nat.le_div_iff_mul_le R.pos).mpr (by rw [Nat.one_mul];omega))
    rw [R.s_div x];omega

set_option maxHeartbeats 2400000 in
theorem s_self (x : Nat) : R.s x ≤ x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x = 0
    · subst x;rw [R.s_zero]
    have t := ih (x/R.b) (Nat.div_lt_self (by omega) R.nontriv)
    have := Nat.div_add_mod x R.b
    have := Nat.le_mul_of_pos_left (x/R.b) R.pos
    rw [R.s_div x];omega

set_option maxHeartbeats 2400000 in
theorem lowDigits (m x : Nat) (hx : x < R.b^m) : R.s x ≤ R.D*m := by
  induction m generalizing x with
  | zero => rw [Nat.pow_zero] at hx;rw [show x = 0 by omega,R.s_zero];omega
  | succ m ih =>
    rw [Nat.pow_succ] at hx
    have := ih (x/R.b) ((Nat.div_lt_iff_lt_mul R.pos).mpr hx)
    have := Nat.mod_lt x R.pos
    have := R.base
    rw [R.s_div x,Nat.mul_succ];omega

set_option maxHeartbeats 2400000 in
theorem prefixSum (q m x : Nat) (hx : x < R.b^m) :
    R.s (q*R.b^m+x) = R.s q+R.s x := by
  induction m generalizing x with
  | zero =>
    rw [Nat.pow_zero] at hx
    simp [show x = 0 by omega,R.s_zero]
  | succ m ih =>
    rw [Nat.pow_succ] at hx
    have e : q*R.b^(m+1)+x = R.b*(q*R.b^m+x/R.b)+x%R.b := by
      rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_add, Nat.mul_comm R.b (q*R.b^m),Nat.add_assoc,Nat.div_add_mod]
    rw [e,R.digit _ _ (Nat.mod_lt _ R.pos),ih (x/R.b) ((Nat.div_lt_iff_lt_mul R.pos).mpr hx),
      R.s_div x,Nat.add_assoc]

set_option maxHeartbeats 2400000 in
theorem powSum (p : Nat) : R.s (R.b^p) = 1 := by
  simpa [R.small 1 R.nontriv,R.s_zero] using R.prefixSum 1 p 0 (R.pow_pos _)

set_option maxHeartbeats 2400000 in
theorem complement (m x : Nat) (hx : x < R.b^m) :
    R.s (R.b^m-1-x)+R.s x = R.D*m := by
  induction m generalizing x with
  | zero =>
    rw [Nat.pow_zero] at hx
    simp [show x = 0 by omega,R.s_zero]
  | succ m ih =>
    rw [Nat.pow_succ] at hx ⊢
    have hdiv := (Nat.div_lt_iff_lt_mul R.pos).mpr hx
    have hmod := Nat.mod_lt x R.pos
    have ha := R.base
    have hd := Nat.div_add_mod x R.b
    have l := Nat.mul_le_mul_left R.b hdiv
    rw [Nat.mul_succ] at l
    have e : R.b^m*R.b-1-x = R.b*(R.b^m-1-x/R.b)+(R.D-x%R.b) := by
      rw [Nat.mul_comm (R.b^m) R.b,Nat.mul_sub,Nat.mul_sub,Nat.mul_one]
      omega
    rw [e,R.digit _ _ (by omega),R.s_div x,Nat.mul_succ]
    have := ih _ hdiv
    omega

end Radix
end ZeroCycle.Short

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
theorem congrS (x : Nat) : ∃ j : Nat, x = R.s x+R.D*j := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x = 0
    · exact ⟨0,by simp [h,R.s_zero]⟩
    obtain ⟨j,e⟩ := ih (x/R.b) (Nat.div_lt_self (by omega) R.nontriv)
    refine ⟨x/R.b+j,?_⟩
    have hd := Nat.div_add_mod x R.b
    have hm : R.b*(x/R.b) = R.D*(x/R.b)+x/R.b := by
      generalize x/R.b = y
      rw [R.base,Nat.succ_mul]
    rw [R.s_div x,Nat.mul_add]
    omega

set_option maxHeartbeats 2400000 in
theorem nextDigit (x : Nat) : R.s (x+1) ≤ R.s x+1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have h := Nat.mod_lt x R.pos
    have d := Nat.div_add_mod x R.b
    rw [R.s_div x]
    by_cases r : x%R.b+1 < R.b
    · rw [show x+1 = R.b*(x/R.b)+(x%R.b+1) by omega,R.digit _ _ r,Nat.add_assoc]
    have := R.large
    have t := ih (x/R.b) (Nat.div_lt_self (by omega) R.nontriv)
    rw [show x+1 = R.b*(x/R.b+1)+0 by rw [Nat.mul_succ];omega,R.digit _ _ R.pos]
    omega

set_option maxHeartbeats 2400000 in
theorem addSmall (x y : Nat) : R.s (x+y) ≤ R.s x+y := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [← Nat.add_assoc]
    have := R.nextDigit (x+y)
    omega

set_option maxHeartbeats 2400000 in
theorem subadd (x y : Nat) : R.s (x+y) ≤ R.s x+R.s y := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    by_cases h : x = 0
    · simp [h,R.s_zero]
    have a := ih (x/R.b) (Nat.div_lt_self (by omega) R.nontriv) (y/R.b)
    have t := Nat.div_add_mod x R.b
    have u := Nat.div_add_mod y R.b
    have p := Nat.mod_lt x R.pos
    have q := Nat.mod_lt y R.pos
    have l := R.large
    by_cases e : x%R.b+y%R.b < R.b
    · rw [show x+y = R.b*(x/R.b+y/R.b)+(x%R.b+y%R.b) by rw [Nat.mul_add];omega,
        R.digit _ _ e,R.s_div x,R.s_div y]
      omega
    have m := R.nextDigit (x/R.b+y/R.b)
    rw [show x+y = R.b*(x/R.b+y/R.b+1)+(x%R.b+y%R.b-R.b) by rw [Nat.mul_succ,Nat.mul_add];omega,
        R.digit _ _ (by omega),R.s_div x,R.s_div y]
    omega

set_option maxHeartbeats 2400000 in
theorem twoDigitNext {x : Nat} (h : x+1 < R.b^2) :
    R.s x+1 ≤ R.s (x+1)+R.D := by
  have r := Nat.mod_lt x R.pos
  have d := Nat.div_add_mod x R.b
  have t := R.base
  rw [Nat.pow_two] at h
  by_cases a : x%R.b+1 < R.b
  · rw [show x+1 = R.b*(x/R.b)+(x%R.b+1) by omega,R.digit _ _ a,R.s_div x]
    omega
  have l : x/R.b+1 < R.b := by
    apply Nat.lt_of_mul_lt_mul_left (a := R.b)
    rw [Nat.mul_succ]
    omega
  rw [show x+1 = R.b*(x/R.b+1)+0 by rw [Nat.mul_succ];omega,
    R.digit _ _ R.pos,R.s_div x,R.small (x/R.b+1) l,R.small (x/R.b) (by omega)]
  omega

set_option maxHeartbeats 2400000 in
theorem monotoneOne {x : Nat} (h : x+R.D < R.b^3) : R.F x ≤ R.F (x+R.D) := by
  have p := Nat.div_add_mod x R.b
  have q := Nat.mod_lt x R.pos
  have a := R.base
  unfold F
  rw [R.s_div x]
  by_cases r : x%R.b = 0
  · rw [show x+R.D = R.b*(x/R.b)+R.D by omega,R.digit _ _ (by omega)]
    omega
  have l : x/R.b+1 < R.b^2 := by
    have t : R.b*(x/R.b+1) < R.b*R.b^2 := by
      rw [Nat.mul_succ,Nat.mul_comm R.b (R.b^2),← Nat.pow_succ,show Nat.succ 2 = 3 by rfl]
      omega
    exact Nat.lt_of_mul_lt_mul_left t
  have t := R.twoDigitNext l
  rw [show x+R.D = R.b*(x/R.b+1)+(x%R.b-1) by rw [Nat.mul_succ];omega,R.digit _ _ (by omega),Nat.mul_succ]
  omega

set_option maxHeartbeats 2400000 in
theorem monotoneMany (x j : Nat) (h : x+R.D*j < R.b^3) : R.F x ≤ R.F (x+R.D*j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,← Nat.add_assoc] at h ⊢
    exact Nat.le_trans (ih (by omega)) (R.monotoneOne h)

end ZeroCycle.Short.Radix
namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
theorem splitDigit (i p : Nat) : R.s i = R.s (i/R.b^p)+R.s (i%R.b^p) := by
  have t := R.prefixSum (i/R.b^p) p (i%R.b^p) (Nat.mod_lt _ (R.pow_pos p))
  rw [Nat.mul_comm,Nat.div_add_mod] at t
  exact t

end ZeroCycle.Short.Radix

namespace ZeroCycle.Short
def radix : Radix := ⟨10, 9, by decide, by decide, rfl, rfl⟩

end ZeroCycle.Short
namespace Classification.Decimal.Cell

def increments : Nat :=
  0x9238a181f79d71b8e28607de75c6da8a181f79d71b6998607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d28e28607de75c6da8a181f79d71b6998607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134918a181f79d71b6998607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d24508607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f81f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce7de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d79d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c75c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49a6585d65544d28e28607de75c6da8a181f79d71b6998607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134918a181f79d71b6998607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d24508607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f81f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce7de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d79d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c75c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894596175955134918a181f79d71b6998607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d24508607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f81f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce7de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d79d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c75c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2486585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2484185d65544d24508607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f81f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce7de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d79d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c75c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2486585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b28920761759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073d759551349140f81f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce7de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d79d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c75c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2486585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b28920761759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c65d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c63965544d24503ce7de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d79d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c75c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2486585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b28920761759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c65d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718559551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718535551349140f38d79d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c75c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2486585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b28920761759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c65d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718559551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c61445544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c61443144d24503ce34c75c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2486585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b28920761759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c65d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718559551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c61445544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b28920718510351349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b2892071851032d349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2486585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b28920761759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c65d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718559551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c61445544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b28920718510351349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b2892071851032ca2481c61440c24d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b2892071851032ca2481c61440c22924503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2486585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b28920761759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c65d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718559551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c61445544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b28920718510351349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b2892071851032ca2481c61440c24d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b2892071851032ca2481c61440c228920718510308149140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b2892071851032ca2481c61440c22892071851030812481c61440c2040

def ceiling (x : Nat) := Nat.add x (Nat.mod (Nat.shiftRight increments (Nat.mul 6 x)) 64)

def rates : Nat :=
  0x2af16ad2c99eb838357398976192c23ab034f94d172d21ba23cec16fa674a0d2d306593c52c88a64383c8bd81a7d2e8b96c44511f5e237db90f870106cb1082f8d7214cde2091a1303fb6841bdfda0c31ef0555d882558ec1056e80726050320a2015e4700993f00430b901d55100cd538059d480274cf01131a80785bc034a8201709900a14280468d401eddc00d810005e8700295b001217e007ea700376900183e000a9b2004a3d00207b000e35c006378002b8400130a0008544003a4e001982000b290004e2000222e000ef400068a8002dc80014080008c30003d58001ad8000bbe00052300023f0000fbc0006e200030300015100009380004080001c30000c5800056800025c000108000073800032800016200009b00004380001d80000d000005b000027800011400007800003500001700000a000004600001f00000d800005c000028000012000008000003800001800000a000004800002000000e00000600000280000100000080000030000018000008000004000002

def half (k : Nat) := Nat.mod (Nat.shiftRight rates (Nat.mul k 25)) 33554432

def schedule : Nat :=
  0x202a6080a98202a6080a98202a60809d6a0275a809d6a0139080106a0041a800fc2003f0800fc2003f07fef19ff4507fd141ff4507fd141fc9c47f2711fc9c47f2711fc9c47f05c1fc1707f05c1fc1707e5ae9f96ba7e5ae9f96ba7da849f6a127da849f52147ca541f29507c3e51efb047abb59eac427ab109e8f967a3e59e6c5679b159e6c2c79b0b1e6c2c79b0b1e4368790da1e320078c801e29ac78a6b1e29ac78a6b1e29ac78a6b1e0912782449e0912782449def5677bd59def5677bd59dd60876f131dbc4c76f131da0f67683d9da0f6767801d780874f5e9d3d5074f541ce66a72f5f1c9a3c7268f1c9a12726849c714e71c539c714e715e49c5792715e49c432c710cb1c432c710cb1c2596709659c1d3c7074f1c1d3c7074f1c0082700209c0082700209be2ec6f8bb1be2ec6f8bb1bc62c6ea259ba8966ea259ba8966e4521b91486e2319b178c6c5e31b17166ba3d1a85786a1539a854e697229a5c8a697229a2e6868b9a1a2e68684349a10d26841719f98467e6119f98467e6119f9846788e99e23a6788e99e23a66b5599ad5666b5599ad5666b5599ad5666b5599ad5666b55996aac65aab196aac65aab192de064b7819248e63bea98b2de62cb798a2a261b6f97fc0e5fee617fb985f35d97cd765eceb17b3ac5e6249798925e6249798925d6f1975bc65d6f1975bc65d37e974dfa5cf99173e645cf99173e645c12d9704b65c12d9704b65b9d516e7545b9d516e7545ae2216acf25ab3c96acf25a0f11675de59d7796644c58af795ef465750b15d42c55b5695157453eea94fbaa5382414e090528f114a3c4528f114982e5219894866251e6f9479be51e6f9479be50c9f14327c50c9f14327c5052c9414b2503eb940fae503eb9404764f3c013cf004f3c013cf004eb0c9377f04ddfc1377f04ddfc1355224d5489348664a7c6129f184a7ac1274aa4780b11c5124714491884646211917b2045790115e40457901116fe43e4d10f93443d0c10f43043d0c10f430439a890e6a2439a890e6a2439a890774841dd210774841dd21077484192d9064b64192d9064b640166100598401661005983e8870fa21c3e8870f672a3caf5cf2bd73b5ec0ea53637ee00dfb1837ec60dd112374448d6c0635b018d6702359c08d6702359c08d2baf349d70cea1a33a868cd788335e20cd788335e20cd788335e20ca9c33295c0ca5703295c0c559c315670c559c315670c33c02f8fb0be3ec2f8fb0ba63c2e98f0ba63c2e6a10b61922b2258ac3922b0e48a06a22707e095cec2573b0957e8255fa091c95247254918422321b88c86e2321b88c36a22f2d88bcb622f2d88bcb622f2d884682211a0884682211a088417e2105f88417e20ded481c412018ac8062b2018ac784df1e137c784df1dd3dc718031c600c6dc421b55a0678fe1970b8611ac17e3c04b95412d1404ad9c11e3f4474aa11d2a8474aa10e8d443a3510a1c0427b71056a43ebe40f64743a6b00e9ac0393e90d5e58344cf0d091c2fd2e0ba99c2cc310a57702831509ca9c2453d0833fc1fc91074cf8198d205d674165b5051df80ebcf0334000aa3a01964002b1b0028100006800000000000

def credit (j : Nat) := (schedule >>> (j*22))%4194304
def fee (x : Nat) := credit (x/24)
def top (j : Nat) := (j+1)*24-1
def goal : Nat := 2108000
def index (b n : Nat) := Nat.add b (Nat.add (Nat.div n 10) (Nat.mod n 10))

noncomputable def run (b : Nat) : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool)
    (fun x p => Nat.ble (fee x) p)
    (fun n rest x p =>
      bif Nat.ble goal p then true else
      let k := index b n
      let v := Nat.add (ceiling x) k
      bif Nat.ble v 52 then true else
      bif Nat.ble 10053 v then Nat.ble goal (Nat.add p (half k))
      else rest (Nat.sub v 53) (Nat.add p (Nat.mul 2 (half k))))

def round (x b q n : Nat) := x-(x+b+q+8*(100-n))%9

def phases : List Nat := [1,2,4,5,7,8]

noncomputable def fullCheck (j : Nat) :=
  (credit j==credit (j+1)) ||
  (List.range 104).all (fun b => phases.all fun q =>
    run b 100 (round (top j) b q 100) (credit j))

noncomputable def startCheck (n : Nat) :=
  (List.range 104).all fun b =>
    let k := index b n
    decide (104 ≤ k) || phases.all fun q =>
      run b n (round (19+k) b q n) (half k)

end Classification.Decimal.Cell
namespace Classification.Decimal

abbrev D := ZeroCycle.Short.radix

def dig (x : Nat) := x%10+x/10%10+x/100%10+x/1000%10+x/10000%10

set_option maxHeartbeats 2400000 in
theorem digEq (y : Nat) (hy : y < 100000) : D.s y = dig y := by
  have f (x : Nat) : D.s x = D.s (x/10)+x%10 := D.s_div x
  rw [f y,f (y/10),f (y/10/10),f (y/10/10/10),f (y/10/10/10/10)]
  rw [show y/10/10/10/10/10 = 0 by omega,D.s_zero]
  unfold dig;omega

end Classification.Decimal
namespace Classification.Decimal.Cell

private def shape (x : Nat) :=
  decide (x+dig x ≤ ceiling x) &&
  decide (ceiling x%9 = 2*x%9) &&
  decide (9 ≤ x → ceiling (x-9) ≤ ceiling x)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem shapeAll :
    (List.range 20).all (fun j => (List.range 500).all fun i => shape (500*j+i)) = true :=
  by decide +kernel

set_option maxHeartbeats 2400000 in
theorem shapeSpec {x : Nat} (hx : x < 10000) :
    x+D.s x ≤ ceiling x ∧ ceiling x%9 = 2*x%9 ∧ (9 ≤ x → ceiling (x-9) ≤ ceiling x) := by
  have h := List.all_eq_true.mp shapeAll (x/500) (List.mem_range.mpr (by omega))
  have g := List.all_eq_true.mp h (x%500) (List.mem_range.mpr (by omega))
  rw [Nat.div_add_mod] at g
  simp only [shape,Bool.and_eq_true,decide_eq_true_eq] at g
  rw [digEq x (by omega)]
  exact ⟨g.1.1,g.1.2,g.2⟩

set_option maxHeartbeats 2400000 in
theorem ceilingPhase {x : Nat} (hx : x < 10000) : ceiling x%9 = 2*x%9 :=
  (shapeSpec hx).2.1

set_option maxHeartbeats 2400000 in
theorem majorant {x y : Nat} (le : x ≤ y) (lim : y < 10000) (eq : x%9 = y%9) :
    x+D.s x ≤ ceiling y := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases e : x = y
    · subst y;exact (shapeSpec lim).1
    exact Nat.le_trans (ih (y-9) (by omega) (by omega) (by omega) (by omega))
      ((shapeSpec lim).2.2 (by omega))

structure DataOK : Prop where
  starts : ∀ n < 100, startCheck n = true
  blocks : ∀ j < 416, fullCheck j = true

def Account (b n x p : Nat) :=
  goal ≤ p ∨ ∃ y u, x ≤ y ∧ y < 10000 ∧ x%9 = y%9 ∧ u ≤ p ∧ run b n y u = true

variable {b n x y p q j : Nat}

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem orderCheck :
    (List.range 416).all (fun t => decide (credit t ≤ credit (t+1)) &&
      decide (credit t < goal → top t < 10000)) = true := by decide +kernel

set_option maxHeartbeats 2400000 in
theorem scheduleSpec (hj : j < 416) :
    credit j ≤ credit (j+1) ∧ (credit j < goal → top j < 10000) := by
  have g := List.all_eq_true.mp orderCheck j (List.mem_range.mpr hj)
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using g

set_option maxHeartbeats 2400000 in
theorem creditMono (le : x ≤ y) (hi : y ≤ 416) : credit x ≤ credit y := by
  induction y with
  | zero => rw [show x = 0 by omega]
  | succ y ih =>
    by_cases eq : x = y+1
    · rw [eq]
    exact Nat.le_trans (ih (by omega) (by omega)) (scheduleSpec hi).1

set_option maxHeartbeats 2400000 in
theorem feeMono (le : x ≤ y) (hi : y < 10000) : fee x ≤ fee y := by
  unfold fee
  exact creditMono (by omega) (by omega)

theorem freeEntry (hx : x ≤ 36) : fee x = 0 := by
  have z : fee 36 = 0 := by decide +kernel

  exact Nat.eq_zero_of_le_zero ((feeMono hx (by decide)).trans z.le)

theorem activeBin (hx : x < 10000) (low : fee x < goal) :
    ∃ j, j < 416 ∧ credit j = fee x ∧ credit j ≠ credit (j+1) ∧
      x ≤ top j ∧ top j < 10000 := by
  have last : credit 416 = goal := by decide +kernel
  suffices walk : ∀ n j, j+n = 416 → credit j = fee x → x ≤ top j →
      ∃ t, t < 416 ∧ credit t = fee x ∧ credit t ≠ credit (t+1) ∧
        x ≤ top t ∧ top t < 10000 from
    walk (416-x/24) (x/24) (by omega) rfl (by unfold top;omega)
  intro n
  induction n with
  | zero =>
    intro j lim e _
    rw [show j = 416 by omega,last] at e
    exact (Nat.ne_of_lt low e.symm).elim
  | succ n ih =>
    intro j lim e fit
    by_cases g : credit j = credit (j+1)
    · exact ih (j+1) (by rw [Nat.add_assoc,Nat.add_comm 1]; exact lim) (g.symm.trans e)
        (fit.trans (Nat.sub_le_sub_right (Nat.mul_le_mul_right 24 (Nat.le_succ _)) 1))
    have lt : j < 416 := lim ▸ Nat.lt_add_of_pos_right (Nat.succ_pos _)
    exact ⟨j,lt,e,g,fit,(scheduleSpec lt).2 (e.symm ▸ low)⟩

set_option maxHeartbeats 2400000 in
theorem finish (g : Account b 0 x p) : goal ≤ p ∨ fee x ≤ p := by
  rcases g with h|⟨z,u,le,lim,_,price,check⟩
  · exact .inl h
  change Nat.ble (fee z) u = true at check
  rw [Nat.ble_eq] at check
  exact .inr (Nat.le_trans (feeMono le lim) (Nat.le_trans check price))

set_option maxHeartbeats 2400000 in
theorem fullWord (data : DataOK) (hb : b < 104) (small : x < 10000)
    (mem : q∈phases) (eq : (x+b+q)%9 = 0) (low : fee x < goal) :
    Account b 100 x (fee x) := by
  obtain ⟨j,hj,e,ne,above,lim⟩ := activeBin small low
  have g := data.blocks j hj
  rw [fullCheck,Bool.or_eq_true,beq_iff_eq] at g
  have t := g.resolve_left ne
  simp only [List.all_eq_true,List.mem_range] at t
  have bound : round (top j) b q 100 ≤ top j := Nat.sub_le _ _
  exact .inr ⟨_,_,by unfold round;omega,Nat.lt_of_le_of_lt bound lim,
    by unfold round;omega,Nat.le_of_eq e,t b hb q mem⟩

set_option maxHeartbeats 2400000 in
theorem starting (data : DataOK) (len : n < 100) (hb : b < 104) (lo : x ≤ 19+index b n)
    (mem : q∈phases) (eq : (x+b+q+8*(100-n))%9 = 0) (cheap : index b n < 104) :
    Account b n x (half (index b n)) := by
  have g := data.starts n len
  rw [startCheck,List.all_eq_true] at g
  have t := g b (List.mem_range.mpr hb)
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at t
  have h := t.resolve_left (by omega)
  have bound : round (19+index b n) b q n ≤ 19+index b n := Nat.sub_le _ _
  exact .inr ⟨_,_,by unfold round;omega,by omega,by unfold round;omega,
    Nat.le_refl _,h q mem⟩

set_option maxHeartbeats 2400000 in
theorem advance (g : Account b (n+1) x p)
    (bound : y+53 ≤ x+D.s x+index b n)
    (phase : (y+53)%9 = (2*x+index b n)%9) :
    goal ≤ p+half (index b n) ∨
    (y < 10000 ∧ Account b n y (p+2*half (index b n))) := by
  rcases g with paid|⟨z,u,le,lim,eq,price,test⟩
  · exact .inl (by omega)
  have high := majorant le lim eq
  let v := ceiling z+index b n
  have lo : y+53 ≤ v := by unfold v;omega
  by_cases done : goal ≤ u
  · exact .inl (by omega)
  change (bif Nat.ble goal u then true else
    bif Nat.ble v 52 then true else
    bif Nat.ble 10053 v then Nat.ble goal (u+half (index b n))
    else run b n (v-53) (u+2*half (index b n))) = true at test
  simp only [Bool.cond_eq_ite, Nat.ble_eq, if_neg done, if_neg (by omega : ¬v ≤ 52)] at test

  by_cases overflowed : 10053 ≤ v
  · rw [if_pos overflowed,Nat.ble_eq] at test
    exact .inl (by omega)
  rw [if_neg overflowed] at test
  refine .inr ⟨by omega,.inr ⟨v-53,_,by omega,by omega,?_,?_,test⟩⟩
  · have residue := ceilingPhase lim
    unfold v at *;omega
  omega

end Classification.Decimal.Cell

namespace Classification.Decimal

set_option maxHeartbeats 2400000 in
theorem residue (v : Nat) : v%9 = D.s v%9 := by
  obtain ⟨k,g⟩ := D.congrS v
  change v = D.s v+9*k at g
  omega

set_option maxHeartbeats 2400000 in
theorem power (h : Nat) : 10^h%9 = 1 := by
  rw [residue,show D.s (10^h) = 1 from D.powSum h]

namespace Ascend

def allowed (c i x : Nat) := decide ((i+1+8*(x+c))%3 ≠ 0)

def sum (x : Nat) := x%10+x/10

set_option maxHeartbeats 2400000 in
theorem digit {x : Nat} (small : x < 100) : D.s x = sum x := by
  have e : D.s x = D.s (x/10)+x%10 := D.s_div _
  rw [e,D.small (x/10) (by change _ < 10;omega),sum,Nat.add_comm]

inductive Path (c : Nat) : Nat → Nat → Nat → Nat → Prop
  | refl (i x) : Path c i x i x
  | step {i x y j z : Nat} (eq : y+D.s i = x+D.s x+c) (rest : Path c (i+1) y j z) :
      Path c i x j z

variable {c C i x j y : Nat}

def Reaches100 (c C i x : Nat) :=
  ∃ j y, j ≤ C+100 ∧ C+100 ≤ y ∧ Path c (C+i) (C+x) j y

def Return (C c limit i x : Nat) :=
  ∃ j y, i < j ∧ j ≤ C+limit ∧ C ≤ y ∧ Path c i x j y

set_option maxHeartbeats 2400000 in
theorem Path.order (p : Path c i x j y) : i ≤ j := by
  induction p with
  | refl => omega
  | step => omega

set_option maxHeartbeats 2400000 in
theorem Path.trans {k z : Nat} (p : Path c i x j y) (q : Path c j y k z) :
    Path c i x k z := by
  induction p with
  | refl => exact q
  | step e _ ih => exact .step e (ih q)

set_option maxHeartbeats 2400000 in
theorem Path.strict (p : Path c i x j y) (chg : x < y) : i < j := by
  cases p with
  | refl => omega
  | step _ rest => exact rest.order

set_option maxHeartbeats 2400000 in
theorem nextPhase (ph : allowed c i x = true) (eq : y+D.s i = x+D.s x+c) :
    allowed c (i+1) y = true := by
  have := residue x
  have := residue i
  simp only [allowed,decide_eq_true_eq] at *
  omega

set_option maxHeartbeats 2400000 in
theorem Path.phase (p : Path c i x j y) (ph : allowed c i x = true) :
    allowed c j y = true := by
  induction p with
  | refl => exact ph
  | step eq _ ih => exact ih (nextPhase ph eq)

end Ascend
end Classification.Decimal

namespace Classification.Decimal.Envelope

def phase (c d i x : Nat) := (i+1+d+8*(x+c))%9
def Tagged (c d i x : Nat) := (phase c d i x)%3 ≠ 0

inductive Track (c d i x : Nat) : Nat → Nat → Prop
  | start : Track c d i x i x
  | step {j y z} (past : Track c d i x j y)
      (le : z+D.s j+d ≤ y+D.s y+c)
      (update : phase c d (j+1) z = 2*phase c d j y%9) :
      Track c d i x (j+1) z

variable {c d i j k x y z : Nat}

set_option maxHeartbeats 2400000 in
theorem Track.time (p : Track c d i x j y) : i ≤ j := by
  induction p with
  | start => omega
  | step => omega

set_option maxHeartbeats 2400000 in
theorem Track.tagged (p : Track c d i x j y) (tag : Tagged c d i x) :
    Tagged c d j y := by
  induction p with
  | start => exact tag
  | @step k v w _ _ e ih =>
    unfold Tagged at ih ⊢
    rw [e]
    have bound : phase c d k v < 9 := Nat.mod_lt _ (by decide)
    omega

set_option maxHeartbeats 2400000 in
theorem phases (tag : Tagged c d i x) : phase c d i x∈[1,2,4,5,7,8] := by
  have bound : phase c d i x < 9 := Nat.mod_lt _ (by decide)
  unfold Tagged at tag
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

end Classification.Decimal.Envelope
namespace Classification.Decimal.Cell
open Envelope

def Match (c A i b : Nat) := 35+c+D.s A = D.s (i/100)+b ∧ b < 104

def Live (c A i x U p : Nat) :=
  goal*U ≤ p ∨
  (35+c+D.s A < D.s (i/100) ∧ fee x*U ≤ p) ∨
  D.s (i/100)+104 ≤ 35+c+D.s A ∨
  ∃ b u, Match c A i b ∧ u*U ≤ p ∧ Account b (100-i%100) x u

variable {c A b i x U p : Nat}

set_option maxHeartbeats 2400000 in
theorem alignedIndex (time : i%100 = 0) (g : Match c A i b) :
    (x+b+phase c 0 i (10000*A+x))%9 = 0 := by
  have h := g.1
  have := residue A
  have := residue (i/100)
  unfold phase;omega

set_option maxHeartbeats 2400000 in
theorem restartWord (data : DataOK) (hx : x < 10000) (time : i%100 = 0)
    (tag : Tagged c 0 i (10000*A+x)) (creditPaid : fee x*U ≤ p) :
    Live c A i x U p := by
  by_cases paid : goal ≤ fee x
  · exact .inl (Nat.le_trans (Nat.mul_le_mul_right U paid) creditPaid)
  by_cases low : 35+c+D.s A < D.s (i/100)
  · exact .inr (.inl ⟨low,creditPaid⟩)
  by_cases high : D.s (i/100)+104 ≤ 35+c+D.s A
  · exact .inr (.inr (.inl high))
  let b := 35+c+D.s A-D.s (i/100)
  have g : Match c A i b := by unfold Match b;omega
  refine .inr (.inr (.inr ⟨b,fee x,g,creditPaid,?_⟩))
  rw [time,Nat.sub_zero]
  exact fullWord data g.2 hx (Envelope.phases tag) (alignedIndex time g) (by omega)

set_option maxHeartbeats 2400000 in
theorem changeWord (data : DataOK) (hx : x < 10000)
    (tag : Tagged c 0 (i+1) (10000*A+x))
    (matchB : Match c A i b) {u : Nat} (limit : u*U ≤ p)
    (current : Account b (99-i%100) x u) :
    Live c A (i+1) x U p := by
  by_cases last : i%100 = 99
  · rw [last,Nat.sub_self] at current
    rcases finish current with high|low
    · exact .inl (Nat.le_trans (Nat.mul_le_mul_right U high) limit)
    exact restartWord data hx (by omega) tag (Nat.le_trans (Nat.mul_le_mul_right U low) limit)
  have eq : Match c A (i+1) b := by
    unfold Match;rw [show (i+1)/100 = i/100 by omega];exact matchB
  refine .inr (.inr (.inr ⟨b,u,eq,limit,?_⟩))
  rw [show 100-(i+1)%100 = 99-i%100 by omega]
  exact current

set_option maxHeartbeats 2400000 in
theorem costIndex (g : Match c A i b) :
    index b (99-i%100) < 122 ∧ D.s A+c+53 = D.s i+index b (99-i%100) := by
  have f : D.s i = D.s (i/100)+D.s (i%100) := D.splitDigit i 2
  have l : D.s (99-i%100)+D.s (i%100) = 18 := D.complement 2 _ (by change _ < 100;omega)
  rw [Ascend.digit (x:=99-i%100) (by omega),Ascend.sum] at l
  unfold Match at g
  rw [show index b (99-i%100) = b + ((99-i%100)/10 + (99-i%100)%10) from rfl];omega

end Classification.Decimal.Cell

namespace Classification.Decimal.Cell

def price (h s : Nat) := 7^s*8^(9*h-s)
def wt (h x : Nat) := price h (D.s x)

def unit (h c A : Nat) := 8^(5-c)*wt h A
def clk (h c i : Nat) := 7^(5-c)*wt h i

variable {h i A k u v p l c : Nat}

set_option maxHeartbeats 2400000 in
theorem exchange (hu : u ≤ 9*h) (hv : v ≤ 9*h) (eq : u+p = v+k) :
    price h u*(7^p*8^k) = price h v*(7^k*8^p) := by
  have id (x y z : Nat) :
      price h x*(7^y*8^z) = 7^(x+y)*8^(9*h-x+z) := by
    rw [price,Nat.pow_add,Nat.pow_add]
    simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  rw [id,id,eq,show 9*h-u+k = 9*h-v+p by omega]

set_option maxHeartbeats 2400000 in
theorem smaller (le : u ≤ v) (hi : v ≤ 9*h) : price h v ≤ price h u := by
  have e := exchange hi (Nat.le_trans le hi) (by omega : v+0 = u+(v-u))
  simp only [Nat.pow_zero,Nat.one_mul,Nat.mul_one] at e
  have g := Nat.mul_le_mul_left (price h u) (Nat.pow_le_pow_left (by decide : 7 ≤ 8) (v-u))
  rw [← e] at g
  exact Nat.le_of_mul_le_mul_right g (Nat.pow_pos (by decide))

set_option maxHeartbeats 2400000 in
theorem ratio (hi : u+l ≤ 9*h) :
    price h (u+l)*8^l = price h u*7^l := by
  have g := exchange hi (show u ≤ 9*h by omega) (show u+l+0 = u+l by omega)
  simpa only [Nat.pow_zero,Nat.one_mul,Nat.mul_one] using g

set_option maxHeartbeats 2400000 in
private theorem shifted {d : Nat} (hu : u ≤ 9*h) (hv : v ≤ 9*h) (eq : u+p = v+d+k) :
    (8^d*price h u)*(7^p*8^k) = (7^d*price h v)*(7^k*8^p) := by
  have e := exchange hu hv (show u+p = v+(d+k) by omega)
  rw [Nat.pow_add,Nat.pow_add] at e
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] at e ⊢
  exact e

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem checkRates : (List.range 122).all (fun k =>
    decide (half k*8^58*7^k ≤ 5000*7^58*8^k) &&
    decide (104 ≤ k → goal ≤ half k)) = true := by decide +kernel

set_option maxHeartbeats 2400000 in
theorem costSpec (hk : k < 122) :
    half k*8^58*7^k ≤ 5000*7^58*8^k ∧ (104 ≤ k → goal ≤ half k) := by
  have t := List.all_eq_true.mp checkRates k (List.mem_range.mpr hk)
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using t

set_option maxHeartbeats 2400000 in
theorem charge (hc : c ≤ 5) (hk : k < 122) (hi : D.s i ≤ 9*h) (hA : D.s A ≤ 9*h)
    (eq : D.s A+c+53 = D.s i+k) : half k*unit h c A ≤ 5000*clk h c i := by
  have step := shifted hA hi (show D.s A+58 = D.s i+(5-c)+k by omega)
  have t := (costSpec hk).1
  have g := Nat.mul_le_mul_left (8^(5-c)*price h (D.s A)) t
  rw [Nat.mul_assoc (half k),Nat.mul_left_comm _ (half k),Nat.mul_assoc 5000,
    Nat.mul_left_comm _ 5000,step] at g
  rw [Nat.mul_comm (8^58),← Nat.mul_assoc (half k),← Nat.mul_assoc 5000] at g
  exact Nat.le_of_mul_le_mul_right g
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

set_option maxHeartbeats 2400000 in
theorem ratioBound {M N : Nat} (hi : D.s A ≤ 9*h) (gap : D.s i+(5-c)+l ≤ D.s A)
    (test : M*7^l ≤ N*8^l) : M*unit h c A ≤ N*clk h c i := by
  have g := Nat.mul_le_mul_left M (Nat.mul_le_mul_left (8^(5-c)) (smaller gap hi))
  have r := shifted (Nat.le_trans gap hi) (show D.s i ≤ 9*h by omega)
    (show D.s i+(5-c)+l+0 = D.s i+(5-c)+l by omega)
  simp only [Nat.pow_zero,Nat.one_mul,Nat.mul_one] at r
  have t := Nat.mul_le_mul_left (7^(5-c)*price h (D.s i)) test
  apply Nat.le_trans g
  suffices q : M*(8^(5-c)*price h (D.s i+(5-c)+l))*8^l ≤ N*(7^(5-c)*price h (D.s i))*8^l from
    Nat.le_of_mul_le_mul_right q (Nat.pow_pos (by decide))
  rw [Nat.mul_assoc M,r,Nat.mul_assoc N]
  rw [Nat.mul_left_comm _ M,Nat.mul_left_comm _ N] at t
  exact t

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem expensive (hc : c ≤ 5) (hi : D.s A ≤ 9*h) (gap : D.s i+51 ≤ D.s A+c) :
    goal*unit h c A ≤ 5000*clk h c i :=
  ratioBound hi (show D.s i+(5-c)+46 ≤ D.s A by omega) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem skipRate (hc : c ≤ 5) (hi : D.s A ≤ 9*h) (gap : D.s i+192+10*l ≤ D.s A) :
    2^l*(goal*unit h c A) ≤ 2*clk h c i := by
  rw [← Nat.mul_assoc]
  apply ratioBound hi (show D.s i+(5-c)+(187+10*l) ≤ D.s A by omega)
  have step := Nat.pow_le_pow_left (by decide : 2*7^10 ≤ 8^10) l
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at step
  have g := Nat.mul_le_mul (show goal*7^187 ≤ 2*8^187 by decide +kernel) step
  rw [Nat.pow_add,Nat.pow_add]
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] at g ⊢
  exact g

end Classification.Decimal.Cell

namespace Classification.Decimal.Cell
open Envelope
variable {c A h i x y p : Nat}

set_option maxHeartbeats 2400000 in
theorem through (data : DataOK) (hc : c ≤ 5) (hi : D.s i ≤ 9*h) (hA : D.s A ≤ 9*h)
    (live : Live c A i x (unit h c A) p) (hx : x < 10000)
    (step : y+D.s i ≤ x+D.s x+D.s A+c)
    (res : (y+D.s i)%9 = (2*x+D.s A+c)%9)
    (tag : Tagged c 0 (i+1) (10000*A+y)) :
    goal*unit h c A ≤ p+5000*clk h c i ∨
      (y < 10000 ∧ Live c A (i+1) y (unit h c A) (p+10000*clk h c i)) := by
  have split : D.s i = D.s (i/100)+D.s (i%100) := D.splitDigit i 2
  rcases live with paid|⟨low,lim⟩|high|⟨b,u,g,limit,current⟩
  · exact .inl (by omega)
  · have : D.s x ≤ 36 := D.lowDigits 4 _ hx
    have le : y ≤ x := by omega
    have small := Nat.lt_of_le_of_lt le hx
    have bound := Nat.le_trans (Nat.mul_le_mul_right (unit h c A) (feeMono le hx)) lim
    refine .inr ⟨small,?_⟩
    by_cases e : (i+1)%100 = 0
    · exact restartWord data small e tag (by omega)
    exact .inr (.inl ⟨by rw [show (i+1)/100 = i/100 by omega];exact low,by omega⟩)
  · have : D.s (i%100) ≤ 18 := D.lowDigits 2 _ (by change _ < 100;omega)
    have enough := expensive hc hA (by omega : D.s i+51 ≤ D.s A+c)
    exact .inl (by omega)
  have k := costIndex g
  have cost := charge hc k.1 hi hA k.2
  rw [show 100-i%100 = 99-i%100+1 by omega] at current
  have price : (y+53)%9 = (2*x+index b (99-i%100))%9 := by omega
  rcases advance current (y:=y) (by omega) price with done|⟨small,next⟩
  · have := Nat.mul_le_mul_right (unit h c A) done
    rw [Nat.add_mul] at this
    exact .inl (by omega)
  refine .inr ⟨small,changeWord data small tag g ?_ next⟩
  rw [Nat.add_mul,Nat.mul_assoc 2];omega

set_option maxHeartbeats 2400000 in
theorem offset (step : y+D.s i ≤ x+D.s x+c)
    (ph : phase c 0 (i+1) y = 2*phase c 0 i x%9)
    (low : 10000*A ≤ x) (lim : x < 10000*(A+1)) (out : 10000*A ≤ y) :
    (y-10000*A)+D.s i ≤ (x-10000*A)+D.s (x-10000*A)+D.s A+c ∧
    (y-10000*A+D.s i)%9 = (2*(x-10000*A)+D.s A+c)%9 := by
  have d : D.s (A*10000+(x-10000*A)) = D.s A+D.s (x-10000*A) :=
    D.prefixSum A 4 _ (by change _ < 10000;omega)
  rw [Nat.mul_comm A 10000,Nat.add_sub_of_le low] at d
  have := residue A
  have := residue i
  unfold phase at ph
  omega

set_option maxHeartbeats 2400000 in
theorem entrance (data : DataOK) (hc : c ≤ 5) (hi : D.s i ≤ 9*h) (hA : D.s A ≤ 9*h)
    (bound : y+D.s i ≤ D.s A+72+c) (small : y < 10000)
    (tag : Tagged c 0 (i+1) (10000*A+y)) :
    Live c A (i+1) y (unit h c A) (p+5000*clk h c i) := by
  have split : D.s i = D.s (i/100)+D.s (i%100) := D.splitDigit i 2
  by_cases low : 35+c+D.s A < D.s (i/100)
  · have cost : fee y = 0 := freeEntry (by omega)
    by_cases last : (i+1)%100 = 0
    · exact restartWord data small last tag (by rw [cost,Nat.zero_mul];omega)
    exact .inr (.inl ⟨by rw [show (i+1)/100 = i/100 by omega];exact low,
      by rw [cost,Nat.zero_mul];omega⟩)
  by_cases high : D.s i+51 ≤ D.s A+c
  · exact .inl (by have := expensive hc hA high;omega)
  let b := 35+c+D.s A-D.s (i/100)
  have : D.s (i%100) ≤ 18 := D.lowDigits 2 _ (by change _ < 100;omega)
  have g : Match c A i b := by unfold Match b;omega
  have k := costIndex g
  have rate := charge hc k.1 hi hA k.2
  have e : (y+b+phase c 0 (i+1) (10000*A+y)+8*(100-(99-i%100)))%9 = 0 := by
    have := residue A
    have := residue (i/100)
    have := g.1
    unfold phase;omega
  apply changeWord data small tag g (u:=half (index b (99-i%100))) (by omega)
  exact starting data (by omega) g.2 (by omega) (Envelope.phases tag) e (by omega)

end Classification.Decimal.Cell

namespace Classification.Octal.Cell

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n+f n

variable {h i j x y n k a M : Nat} {f g : Nat → Nat}

set_option maxHeartbeats 2400000 in
theorem add (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i+g i) n = total f n+total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih];omega

set_option maxHeartbeats 2400000 in
theorem times (u : Nat) (f : Nat → Nat) (n : Nat) :
    total (fun i => u*f i) n = u*total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih,Nat.mul_add]

set_option maxHeartbeats 2400000 in
theorem mono (le : ∀ i < n, f i ≤ g i) : total f n ≤ total g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (ih (fun _ h => le _ (by omega))) (le n (by omega))

set_option maxHeartbeats 2400000 in
theorem extendTotal (f : Nat → Nat) (le : n ≤ k) : total f n ≤ total f k := by
  induction k with
  | zero => rw [show n = 0 by omega]
  | succ k ih =>
    by_cases eq : n = k+1
    · rw [eq]
    rw [total];have := ih (by omega);omega

set_option maxHeartbeats 2400000 in
theorem truncate (le : k ≤ n) (empty : ∀ i, k ≤ i → i < n → f i = 0) :
    total f n = total f k := by
  induction n with
  | zero => rw [show k = 0 by omega]
  | succ n ih =>
    by_cases eq : k = n+1
    · rw [eq]
    rw [total,empty n (by omega) (by omega),Nat.add_zero]
    exact ih (by omega) (fun i a b => empty _ a (by omega))

set_option maxHeartbeats 2400000 in
theorem constantScale {f g : Nat → Nat} {v N : Nat}
    (eq : ∀ i < N, f i = v*g i) : total f N = v*total g N := by
  induction N with
  | zero => simp only [total,Nat.mul_zero]
  | succ n ih =>
    rw [total,total,eq n (by omega),ih (fun i h => eq i (by omega)),Nat.mul_add]

end Classification.Octal.Cell

namespace Classification.Octal.Grid
open Cell

def span (f : Nat → Nat) (i j : Nat) := total f j-total f i

variable {a h i j k x y M N : Nat} {f g : Nat → Nat}

set_option maxHeartbeats 2400000 in
theorem contained (f : Nat → Nat) (left : i ≤ j) (right : M ≤ N) :
    span f j M ≤ span f i N := by
  have := extendTotal f left
  have := extendTotal f right
  unfold span;omega

set_option maxHeartbeats 2400000 in
theorem join (f : Nat → Nat) (l : i ≤ j) (u : j ≤ k) :
    span f i k = span f i j+span f j k := by
  have := extendTotal f l
  have := extendTotal f u
  unfold span;omega

set_option maxHeartbeats 2400000 in
theorem spanMono (le : ∀ t, i ≤ t → t < j → f t ≤ g t) : span f i j ≤ span g i j := by
  induction j with
  | zero => simp [span,total]
  | succ j ih =>
    by_cases h : i ≤ j
    · rw [join f h (Nat.le_succ _),join g h (Nat.le_succ _)]
      have l := ih (fun t ht lt => le t ht (by omega))
      have e (v : Nat → Nat) : span v j (j+1) = v j := by rw [span,total];omega
      rw [e,e]
      exact Nat.add_le_add l (le j h (by omega))
    have := extendTotal f (show j+1 ≤ i by omega)
    unfold span;omega

set_option maxHeartbeats 2400000 in
theorem spanMul (f : Nat → Nat) (v i j : Nat) :
    span (fun t => v*f t) i j = v*span f i j := by
  rw [span,span,times,times,Nat.mul_sub]

set_option maxHeartbeats 2400000 in
theorem spanTotal (f : Nat → Nat) (i j : Nat) :
    span f i j ≤ total f j := Nat.sub_le _ _

set_option maxHeartbeats 2400000 in
theorem shift (f : Nat → Nat) (b i j : Nat) :
    span f (b+i) (b+j) = span (fun x => f (b+x)) i j := by
  have e (t : Nat) : total f (b+t) = total f b+total (fun x => f (b+x)) t := by
    induction t with
    | zero => simp only [Nat.add_zero,total]
    | succ t ih => rw [← Nat.add_assoc,total,ih,total,Nat.add_assoc]
  rw [span,e,e,span,Nat.add_sub_add_left]

end Classification.Octal.Grid

namespace Classification.Decimal.Cell
open Octal.Cell (total constantScale extendTotal)
open Octal.Grid (span shift spanMono spanMul join contained)

def den : Nat := 8^9
def factor (q : Nat) := 7^q*8^(9-q)
def radixSum := factor 0+factor 1+factor 2+factor 3+factor 4+factor 5+factor 6+factor 7+factor 8+factor 9

def Good (A : Nat) := ∀ x < 10000*A, x+D.s x ≤ 10000*A+D.s A+72

open Classical in
noncomputable def mass (h A : Nat) := if Good A then wt h A else 0

variable {k j n x h y p i A : Nat}

set_option maxHeartbeats 2400000 in
theorem goodMass (g : Good A) (h : Nat) : mass h A = wt h A := by
  unfold mass;rw [if_pos g]
end Classification.Decimal.Cell
namespace Classification.Decimal.Cell
def side (h c i x A : Nat) := if x/10000 = A then 5000*clk h c i else 0

noncomputable def skip (h c _i x y A : Nat) :=
  if x < 10000*A ∧ 10000*(A+1) ≤ y then goal*(8^(5-c)*mass h A) else 0

def State (h c A i x p : Nat) :=
  x < 10000*A ∨ goal*unit h c A ≤ p ∨
    (x < 10000*(A+1) ∧ Live c A i (x-10000*A) (unit h c A) p)

variable {c h A b i x y p : Nat}

set_option maxHeartbeats 2400000 in
theorem growLive (g : Live c A i x b p) (le : p ≤ y) : Live c A i x b y := by
  rcases g with done|⟨low,fee⟩|high|⟨v,u,h,t,r⟩
  · exact .inl (by omega)
  · exact .inr (.inl ⟨low,by omega⟩)
  · exact .inr (.inr (.inl high))
  exact .inr (.inr (.inr ⟨v,u,h,by omega,r⟩))

set_option maxHeartbeats 2400000 in
theorem sideEq (h c i : Nat) (loc : x/10000 = A) : side h c i x A = 5000*clk h c i := by
  rw [side,if_pos loc]

set_option maxHeartbeats 2400000 in
theorem update (data : DataOK) (hc : c ≤ 5) (g : Good A)
    (hi : D.s i ≤ 9*h) (hA : D.s A ≤ 9*h)
    (old : State h c A i x p)
    (t : y+D.s i ≤ x+D.s x+c)
    (q : Envelope.phase c 0 (i+1) y = 2*Envelope.phase c 0 i x%9)
    (tag : Envelope.Tagged c 0 (i+1) y) :
    State h c A (i+1) y (p+side h c i x A+side h c i y A+skip h c i x y A) := by
  by_cases left : y < 10000*A
  · exact .inl left
  right
  by_cases entry : x < 10000*A
  · by_cases overflowed : 10000*(A+1) ≤ y
    · left;rw [skip,if_pos ⟨entry,overflowed⟩,goodMass g,← unit];omega
    rw [sideEq h c i (by omega : y/10000 = A)]
    have := g x entry
    have valid : Envelope.Tagged c 0 (i+1) (10000*A+(y-10000*A)) := by
      rw [Nat.add_sub_of_le (Nat.le_of_not_lt left)];exact tag
    refine .inr ⟨by omega,growLive (entrance data hc hi hA (p:=p) (by omega) (by omega) valid) (by omega)⟩
  rcases old with l|done|⟨small,live⟩
  · omega
  · exact .inl (by omega)
  rw [sideEq h c i (by omega : x/10000 = A)]
  obtain ⟨s,e⟩ := offset t q (Nat.le_of_not_lt entry) small (Nat.le_of_not_lt left)
  have tr : Envelope.Tagged c 0 (i+1) (10000*A+(y-10000*A)) := by
    rw [Nat.add_sub_of_le (Nat.le_of_not_lt left)]
    exact tag
  rcases through data hc hi hA live (by omega) s e tr with paid|⟨lim,next⟩
  · exact .inl (by omega)
  rw [sideEq h c i (by omega : y/10000 = A)]
  exact .inr ⟨by omega,growLive next (by omega)⟩

end Classification.Decimal.Cell

namespace Classification.Decimal.Cell
open Octal.Grid Envelope
open Octal.Cell (total)
variable {c h i j k x y M N n : Nat}

set_option maxHeartbeats 2400000 in
theorem sumSide (h c i x n : Nat) : total (side h c i x) n ≤ 5000*clk h c i := by
  induction n with
  | zero => simp only [total];omega
  | succ n ih =>
    rw [total,side]
    split
    next eq =>
      have t : total (side h c i x) n = total (side h c i x) 0 := by
        apply Octal.Cell.truncate (Nat.zero_le _)
        intro t _ ht
        rw [side,if_neg (by omega)]
      rw [t,total];omega
    omega

set_option maxHeartbeats 2400000 in
theorem allSkip (hc : c ≤ 5) (lim : n ≤ 10^h)
    (step : y+D.s i ≤ x+D.s x+c) (gap : 10000*(n+k) ≤ y) :
    2^k*total (skip h c i x y) n ≤ 4*clk h c i := by
  induction n generalizing k with
  | zero => rw [total,Nat.mul_zero];omega
  | succ n ih =>
    have prev := ih (k:=k+1) (by omega) (by omega)
    rw [Nat.pow_succ',Nat.mul_assoc] at prev
    have extra : 2^k*skip h c i x y n ≤ 2*clk h c i := by
      rw [skip]
      split
      next e =>
        by_cases good : Good n
        · rw [goodMass good,← unit]
          have := good x e.1
          exact skipRate hc (D.lowDigits h _ lim) (by omega)
        rw [mass,if_neg good,Nat.mul_zero,Nat.mul_zero,Nat.mul_zero];omega
      rw [Nat.mul_zero];omega
    rw [total,Nat.mul_add];omega

set_option maxHeartbeats 2400000 in
theorem sumSkip (hc : c ≤ 5) (lim : n ≤ 10^h)
    (step : y+D.s i ≤ x+D.s x+c) :
    total (skip h c i x y) n ≤ 4*clk h c i := by
  let k := min n (y/10000)
  have z : ∀ t, k ≤ t → t < n → skip h c i x y t = 0 := by
    intro t l u
    rw [skip,if_neg (by unfold k at *;omega)]
  rw [Octal.Cell.truncate (Nat.min_le_left _ _) z]
  have g := allSkip (h:=h) (n:=k) (k:=0) hc (by unfold k;omega) step (by unfold k;omega)
  rwa [Nat.pow_zero,Nat.one_mul] at g

set_option maxHeartbeats 2400000 in
theorem ledger (data : DataOK) (hc : c ≤ 5) (lim : N ≤ 10^h)
    (small : x < 10000*M) (time : j ≤ 10^h)
    (tag : Tagged c 0 i x) (path : Track c 0 i x j y) :
    ∃ f : Nat → Nat, total f N ≤ 10004*span (clk h c) i j ∧
      ∀ A, M ≤ A → A < N → Good A → State h c A j y (f A) := by
  induction path with
  | start =>
    have z (t : Nat) : total (fun _ => 0) t = 0 := by induction t <;> simp_all only [total,Nat.add_zero]
    refine ⟨fun _ => 0,by rw [z];omega,fun A l _ _ => .inl (by omega)⟩
  | @step t v w past step phase ih =>
    obtain ⟨f,b,g⟩ := ih (by omega)
    let next := fun A => f A+side h c t v A+side h c t w A+skip h c t v w A
    refine ⟨next,?_,?_⟩
    · have := sumSide h c t v N
      have := sumSide h c t w N
      have := sumSkip hc lim (show w+D.s t ≤ v+D.s v+c from step)
      unfold next
      rw [Octal.Cell.add,Octal.Cell.add,Octal.Cell.add,join _ past.time (Nat.le_succ _)]
      rw [show span (clk h c) t (t+1) = clk h c t by rw [span,total];omega]
      omega
    intro A lo lt good
    exact update data hc good (D.lowDigits h t time) (D.lowDigits h A (by change A < 10^h;omega))
      (g A lo lt good) step phase ((Track.step past step phase).tagged tag)

set_option maxHeartbeats 2400000 in
theorem passage (data : DataOK) (hc : c ≤ 5) (lim : N ≤ 10^h)
    (small : x < 10000*M) (time : j ≤ 10^h) (top : 10000*N ≤ y)
    (tag : Tagged c 0 i x) (path : Track c 0 i x j y) :
    goal*8^(5-c)*span (mass h) M N ≤ 10004*7^(5-c)*span (wt h) i j := by
  obtain ⟨f,b,g⟩ := ledger data hc lim small time tag path
  have e : span (clk h c) i j = 7^(5-c)*span (wt h) i j := spanMul _ _ _ _
  rw [e,← Nat.mul_assoc 10004] at b
  apply Nat.le_trans _ (Nat.le_trans (spanTotal f M N) b)
  rw [← spanMul]
  apply spanMono
  intro A lo lt
  by_cases good : Good A
  · rw [goodMass good,Nat.mul_assoc,← unit]
    rcases g A lo lt good with left|paid|⟨inside,_⟩
    · omega
    · exact paid
    omega
  rw [mass,if_neg good,Nat.mul_zero];omega

end Classification.Decimal.Cell

/- 逐段验证区间估计。每段由内核求值，再用 List.all_append 合并。 -/

namespace Classification.Decimal.Cell

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_0 : (List.range' 0 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_3 : (List.range' 6 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_6 : (List.range' 12 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_9 : (List.range' 18 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_12 : (List.range' 24 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_15 : (List.range' 30 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_18 : (List.range' 36 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_21 : (List.range' 42 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_24 : (List.range' 48 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_27 : (List.range' 54 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_30 : (List.range' 60 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_33 : (List.range' 66 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_36 : (List.range' 72 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_39 : (List.range' 78 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_42 : (List.range' 84 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_45 : (List.range' 90 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_48 : (List.range' 96 2).all startCheck = true := by decide +kernel

end Classification.Decimal.Cell

namespace Classification.Decimal.Cell

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_1 : (List.range' 2 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_4 : (List.range' 8 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_7 : (List.range' 14 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_10 : (List.range' 20 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_13 : (List.range' 26 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_16 : (List.range' 32 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_19 : (List.range' 38 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_22 : (List.range' 44 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_25 : (List.range' 50 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_28 : (List.range' 56 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_31 : (List.range' 62 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_34 : (List.range' 68 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_37 : (List.range' 74 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_40 : (List.range' 80 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_43 : (List.range' 86 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_46 : (List.range' 92 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_49 : (List.range' 98 2).all startCheck = true := by decide +kernel

end Classification.Decimal.Cell

namespace Classification.Decimal.Cell

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_2 : (List.range' 4 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_5 : (List.range' 10 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_8 : (List.range' 16 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_11 : (List.range' 22 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_14 : (List.range' 28 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_17 : (List.range' 34 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_20 : (List.range' 40 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_23 : (List.range' 46 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_26 : (List.range' 52 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_29 : (List.range' 58 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_32 : (List.range' 64 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_35 : (List.range' 70 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_38 : (List.range' 76 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_41 : (List.range' 82 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_44 : (List.range' 88 2).all startCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start_47 : (List.range' 94 2).all startCheck = true := by decide +kernel

end Classification.Decimal.Cell

namespace Classification.Decimal.Cell

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_0 : (List.range' 0 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_7 : (List.range' 14 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_14 : (List.range' 28 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_21 : (List.range' 42 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_28 : (List.range' 56 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_35 : (List.range' 70 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_42 : (List.range' 84 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_49 : (List.range' 98 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_56 : (List.range' 112 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_63 : (List.range' 126 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_70 : (List.range' 140 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_77 : (List.range' 154 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_84 : (List.range' 168 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_91 : (List.range' 182 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_98 : (List.range' 196 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_105 : (List.range' 210 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_112 : (List.range' 224 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_119 : (List.range' 238 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_126 : (List.range' 252 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_133 : (List.range' 266 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_140 : (List.range' 280 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_147 : (List.range' 294 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_154 : (List.range' 308 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_161 : (List.range' 322 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_168 : (List.range' 336 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_175 : (List.range' 350 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_182 : (List.range' 364 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_189 : (List.range' 378 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_196 : (List.range' 392 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_203 : (List.range' 406 2).all fullCheck = true := by decide +kernel

end Classification.Decimal.Cell

namespace Classification.Decimal.Cell

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_1 : (List.range' 2 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_8 : (List.range' 16 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_15 : (List.range' 30 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_22 : (List.range' 44 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_29 : (List.range' 58 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_36 : (List.range' 72 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_43 : (List.range' 86 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_50 : (List.range' 100 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_57 : (List.range' 114 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_64 : (List.range' 128 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_71 : (List.range' 142 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_78 : (List.range' 156 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_85 : (List.range' 170 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_92 : (List.range' 184 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_99 : (List.range' 198 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_106 : (List.range' 212 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_113 : (List.range' 226 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_120 : (List.range' 240 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_127 : (List.range' 254 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_134 : (List.range' 268 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_141 : (List.range' 282 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_148 : (List.range' 296 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_155 : (List.range' 310 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_162 : (List.range' 324 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_169 : (List.range' 338 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_176 : (List.range' 352 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_183 : (List.range' 366 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_190 : (List.range' 380 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_197 : (List.range' 394 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_204 : (List.range' 408 2).all fullCheck = true := by decide +kernel

end Classification.Decimal.Cell

namespace Classification.Decimal.Cell

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_2 : (List.range' 4 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_9 : (List.range' 18 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_16 : (List.range' 32 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_23 : (List.range' 46 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_30 : (List.range' 60 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_37 : (List.range' 74 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_44 : (List.range' 88 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_51 : (List.range' 102 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_58 : (List.range' 116 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_65 : (List.range' 130 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_72 : (List.range' 144 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_79 : (List.range' 158 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_86 : (List.range' 172 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_93 : (List.range' 186 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_100 : (List.range' 200 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_107 : (List.range' 214 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_114 : (List.range' 228 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_121 : (List.range' 242 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_128 : (List.range' 256 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_135 : (List.range' 270 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_142 : (List.range' 284 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_149 : (List.range' 298 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_156 : (List.range' 312 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_163 : (List.range' 326 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_170 : (List.range' 340 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_177 : (List.range' 354 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_184 : (List.range' 368 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_191 : (List.range' 382 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_198 : (List.range' 396 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_205 : (List.range' 410 2).all fullCheck = true := by decide +kernel

end Classification.Decimal.Cell

namespace Classification.Decimal.Cell

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_3 : (List.range' 6 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_10 : (List.range' 20 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_17 : (List.range' 34 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_24 : (List.range' 48 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_31 : (List.range' 62 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_38 : (List.range' 76 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_45 : (List.range' 90 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_52 : (List.range' 104 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_59 : (List.range' 118 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_66 : (List.range' 132 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_73 : (List.range' 146 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_80 : (List.range' 160 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_87 : (List.range' 174 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_94 : (List.range' 188 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_101 : (List.range' 202 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_108 : (List.range' 216 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_115 : (List.range' 230 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_122 : (List.range' 244 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_129 : (List.range' 258 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_136 : (List.range' 272 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_143 : (List.range' 286 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_150 : (List.range' 300 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_157 : (List.range' 314 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_164 : (List.range' 328 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_171 : (List.range' 342 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_178 : (List.range' 356 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_185 : (List.range' 370 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_192 : (List.range' 384 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_199 : (List.range' 398 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_206 : (List.range' 412 2).all fullCheck = true := by decide +kernel

end Classification.Decimal.Cell

namespace Classification.Decimal.Cell

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_4 : (List.range' 8 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_11 : (List.range' 22 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_18 : (List.range' 36 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_25 : (List.range' 50 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_32 : (List.range' 64 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_39 : (List.range' 78 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_46 : (List.range' 92 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_53 : (List.range' 106 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_60 : (List.range' 120 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_67 : (List.range' 134 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_74 : (List.range' 148 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_81 : (List.range' 162 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_88 : (List.range' 176 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_95 : (List.range' 190 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_102 : (List.range' 204 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_109 : (List.range' 218 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_116 : (List.range' 232 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_123 : (List.range' 246 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_130 : (List.range' 260 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_137 : (List.range' 274 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_144 : (List.range' 288 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_151 : (List.range' 302 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_158 : (List.range' 316 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_165 : (List.range' 330 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_172 : (List.range' 344 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_179 : (List.range' 358 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_186 : (List.range' 372 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_193 : (List.range' 386 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_200 : (List.range' 400 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_207 : (List.range' 414 2).all fullCheck = true := by decide +kernel

end Classification.Decimal.Cell

namespace Classification.Decimal.Cell

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_5 : (List.range' 10 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_12 : (List.range' 24 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_19 : (List.range' 38 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_26 : (List.range' 52 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_33 : (List.range' 66 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_40 : (List.range' 80 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_47 : (List.range' 94 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_54 : (List.range' 108 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_61 : (List.range' 122 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_68 : (List.range' 136 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_75 : (List.range' 150 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_82 : (List.range' 164 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_89 : (List.range' 178 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_96 : (List.range' 192 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_103 : (List.range' 206 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_110 : (List.range' 220 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_117 : (List.range' 234 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_124 : (List.range' 248 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_131 : (List.range' 262 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_138 : (List.range' 276 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_145 : (List.range' 290 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_152 : (List.range' 304 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_159 : (List.range' 318 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_166 : (List.range' 332 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_173 : (List.range' 346 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_180 : (List.range' 360 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_187 : (List.range' 374 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_194 : (List.range' 388 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_201 : (List.range' 402 2).all fullCheck = true := by decide +kernel

end Classification.Decimal.Cell

namespace Classification.Decimal.Cell

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_6 : (List.range' 12 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_13 : (List.range' 26 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_20 : (List.range' 40 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_27 : (List.range' 54 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_34 : (List.range' 68 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_41 : (List.range' 82 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_48 : (List.range' 96 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_55 : (List.range' 110 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_62 : (List.range' 124 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_69 : (List.range' 138 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_76 : (List.range' 152 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_83 : (List.range' 166 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_90 : (List.range' 180 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_97 : (List.range' 194 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_104 : (List.range' 208 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_111 : (List.range' 222 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_118 : (List.range' 236 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_125 : (List.range' 250 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_132 : (List.range' 264 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_139 : (List.range' 278 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_146 : (List.range' 292 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_153 : (List.range' 306 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_160 : (List.range' 320 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_167 : (List.range' 334 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_174 : (List.range' 348 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_181 : (List.range' 362 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_188 : (List.range' 376 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_195 : (List.range' 390 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full_202 : (List.range' 404 2).all fullCheck = true := by decide +kernel

end Classification.Decimal.Cell

namespace Classification.Decimal.Cell

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem start : (List.range 100).all startCheck = true := by
  have e : List.range 100=
    List.range' 0 2 ++
    List.range' 2 2 ++
    List.range' 4 2 ++
    List.range' 6 2 ++
    List.range' 8 2 ++
    List.range' 10 2 ++
    List.range' 12 2 ++
    List.range' 14 2 ++
    List.range' 16 2 ++
    List.range' 18 2 ++
    List.range' 20 2 ++
    List.range' 22 2 ++
    List.range' 24 2 ++
    List.range' 26 2 ++
    List.range' 28 2 ++
    List.range' 30 2 ++
    List.range' 32 2 ++
    List.range' 34 2 ++
    List.range' 36 2 ++
    List.range' 38 2 ++
    List.range' 40 2 ++
    List.range' 42 2 ++
    List.range' 44 2 ++
    List.range' 46 2 ++
    List.range' 48 2 ++
    List.range' 50 2 ++
    List.range' 52 2 ++
    List.range' 54 2 ++
    List.range' 56 2 ++
    List.range' 58 2 ++
    List.range' 60 2 ++
    List.range' 62 2 ++
    List.range' 64 2 ++
    List.range' 66 2 ++
    List.range' 68 2 ++
    List.range' 70 2 ++
    List.range' 72 2 ++
    List.range' 74 2 ++
    List.range' 76 2 ++
    List.range' 78 2 ++
    List.range' 80 2 ++
    List.range' 82 2 ++
    List.range' 84 2 ++
    List.range' 86 2 ++
    List.range' 88 2 ++
    List.range' 90 2 ++
    List.range' 92 2 ++
    List.range' 94 2 ++
    List.range' 96 2 ++
    List.range' 98 2 := by decide +kernel
  rw [e]
  simp only [List.all_append,
    start_0,start_1,start_2,start_3,start_4,start_5,start_6,start_7,start_8,start_9,start_10,start_11,start_12,start_13,start_14,start_15,start_16,start_17,start_18,start_19,start_20,start_21,start_22,start_23,start_24,start_25,start_26,start_27,start_28,start_29,start_30,start_31,start_32,start_33,start_34,start_35,start_36,start_37,start_38,start_39,start_40,start_41,start_42,start_43,start_44,start_45,start_46,start_47,start_48,start_49,Bool.and_self]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem full : (List.range 416).all fullCheck = true := by
  have e : List.range 416=
    List.range' 0 2 ++
    List.range' 2 2 ++
    List.range' 4 2 ++
    List.range' 6 2 ++
    List.range' 8 2 ++
    List.range' 10 2 ++
    List.range' 12 2 ++
    List.range' 14 2 ++
    List.range' 16 2 ++
    List.range' 18 2 ++
    List.range' 20 2 ++
    List.range' 22 2 ++
    List.range' 24 2 ++
    List.range' 26 2 ++
    List.range' 28 2 ++
    List.range' 30 2 ++
    List.range' 32 2 ++
    List.range' 34 2 ++
    List.range' 36 2 ++
    List.range' 38 2 ++
    List.range' 40 2 ++
    List.range' 42 2 ++
    List.range' 44 2 ++
    List.range' 46 2 ++
    List.range' 48 2 ++
    List.range' 50 2 ++
    List.range' 52 2 ++
    List.range' 54 2 ++
    List.range' 56 2 ++
    List.range' 58 2 ++
    List.range' 60 2 ++
    List.range' 62 2 ++
    List.range' 64 2 ++
    List.range' 66 2 ++
    List.range' 68 2 ++
    List.range' 70 2 ++
    List.range' 72 2 ++
    List.range' 74 2 ++
    List.range' 76 2 ++
    List.range' 78 2 ++
    List.range' 80 2 ++
    List.range' 82 2 ++
    List.range' 84 2 ++
    List.range' 86 2 ++
    List.range' 88 2 ++
    List.range' 90 2 ++
    List.range' 92 2 ++
    List.range' 94 2 ++
    List.range' 96 2 ++
    List.range' 98 2 ++
    List.range' 100 2 ++
    List.range' 102 2 ++
    List.range' 104 2 ++
    List.range' 106 2 ++
    List.range' 108 2 ++
    List.range' 110 2 ++
    List.range' 112 2 ++
    List.range' 114 2 ++
    List.range' 116 2 ++
    List.range' 118 2 ++
    List.range' 120 2 ++
    List.range' 122 2 ++
    List.range' 124 2 ++
    List.range' 126 2 ++
    List.range' 128 2 ++
    List.range' 130 2 ++
    List.range' 132 2 ++
    List.range' 134 2 ++
    List.range' 136 2 ++
    List.range' 138 2 ++
    List.range' 140 2 ++
    List.range' 142 2 ++
    List.range' 144 2 ++
    List.range' 146 2 ++
    List.range' 148 2 ++
    List.range' 150 2 ++
    List.range' 152 2 ++
    List.range' 154 2 ++
    List.range' 156 2 ++
    List.range' 158 2 ++
    List.range' 160 2 ++
    List.range' 162 2 ++
    List.range' 164 2 ++
    List.range' 166 2 ++
    List.range' 168 2 ++
    List.range' 170 2 ++
    List.range' 172 2 ++
    List.range' 174 2 ++
    List.range' 176 2 ++
    List.range' 178 2 ++
    List.range' 180 2 ++
    List.range' 182 2 ++
    List.range' 184 2 ++
    List.range' 186 2 ++
    List.range' 188 2 ++
    List.range' 190 2 ++
    List.range' 192 2 ++
    List.range' 194 2 ++
    List.range' 196 2 ++
    List.range' 198 2 ++
    List.range' 200 2 ++
    List.range' 202 2 ++
    List.range' 204 2 ++
    List.range' 206 2 ++
    List.range' 208 2 ++
    List.range' 210 2 ++
    List.range' 212 2 ++
    List.range' 214 2 ++
    List.range' 216 2 ++
    List.range' 218 2 ++
    List.range' 220 2 ++
    List.range' 222 2 ++
    List.range' 224 2 ++
    List.range' 226 2 ++
    List.range' 228 2 ++
    List.range' 230 2 ++
    List.range' 232 2 ++
    List.range' 234 2 ++
    List.range' 236 2 ++
    List.range' 238 2 ++
    List.range' 240 2 ++
    List.range' 242 2 ++
    List.range' 244 2 ++
    List.range' 246 2 ++
    List.range' 248 2 ++
    List.range' 250 2 ++
    List.range' 252 2 ++
    List.range' 254 2 ++
    List.range' 256 2 ++
    List.range' 258 2 ++
    List.range' 260 2 ++
    List.range' 262 2 ++
    List.range' 264 2 ++
    List.range' 266 2 ++
    List.range' 268 2 ++
    List.range' 270 2 ++
    List.range' 272 2 ++
    List.range' 274 2 ++
    List.range' 276 2 ++
    List.range' 278 2 ++
    List.range' 280 2 ++
    List.range' 282 2 ++
    List.range' 284 2 ++
    List.range' 286 2 ++
    List.range' 288 2 ++
    List.range' 290 2 ++
    List.range' 292 2 ++
    List.range' 294 2 ++
    List.range' 296 2 ++
    List.range' 298 2 ++
    List.range' 300 2 ++
    List.range' 302 2 ++
    List.range' 304 2 ++
    List.range' 306 2 ++
    List.range' 308 2 ++
    List.range' 310 2 ++
    List.range' 312 2 ++
    List.range' 314 2 ++
    List.range' 316 2 ++
    List.range' 318 2 ++
    List.range' 320 2 ++
    List.range' 322 2 ++
    List.range' 324 2 ++
    List.range' 326 2 ++
    List.range' 328 2 ++
    List.range' 330 2 ++
    List.range' 332 2 ++
    List.range' 334 2 ++
    List.range' 336 2 ++
    List.range' 338 2 ++
    List.range' 340 2 ++
    List.range' 342 2 ++
    List.range' 344 2 ++
    List.range' 346 2 ++
    List.range' 348 2 ++
    List.range' 350 2 ++
    List.range' 352 2 ++
    List.range' 354 2 ++
    List.range' 356 2 ++
    List.range' 358 2 ++
    List.range' 360 2 ++
    List.range' 362 2 ++
    List.range' 364 2 ++
    List.range' 366 2 ++
    List.range' 368 2 ++
    List.range' 370 2 ++
    List.range' 372 2 ++
    List.range' 374 2 ++
    List.range' 376 2 ++
    List.range' 378 2 ++
    List.range' 380 2 ++
    List.range' 382 2 ++
    List.range' 384 2 ++
    List.range' 386 2 ++
    List.range' 388 2 ++
    List.range' 390 2 ++
    List.range' 392 2 ++
    List.range' 394 2 ++
    List.range' 396 2 ++
    List.range' 398 2 ++
    List.range' 400 2 ++
    List.range' 402 2 ++
    List.range' 404 2 ++
    List.range' 406 2 ++
    List.range' 408 2 ++
    List.range' 410 2 ++
    List.range' 412 2 ++
    List.range' 414 2 := by decide +kernel
  rw [e]
  simp only [List.all_append,
    full_0,full_1,full_2,full_3,full_4,full_5,full_6,full_7,full_8,full_9,full_10,full_11,full_12,full_13,full_14,full_15,full_16,full_17,full_18,full_19,full_20,full_21,full_22,full_23,full_24,full_25,full_26,full_27,full_28,full_29,full_30,full_31,full_32,full_33,full_34,full_35,full_36,full_37,full_38,full_39,full_40,full_41,full_42,full_43,full_44,full_45,full_46,full_47,full_48,full_49,full_50,full_51,full_52,full_53,full_54,full_55,full_56,full_57,full_58,full_59,full_60,full_61,full_62,full_63,full_64,full_65,full_66,full_67,full_68,full_69,full_70,full_71,full_72,full_73,full_74,full_75,full_76,full_77,full_78,full_79,full_80,full_81,full_82,full_83,full_84,full_85,full_86,full_87,full_88,full_89,full_90,full_91,full_92,full_93,full_94,full_95,full_96,full_97,full_98,full_99,full_100,full_101,full_102,full_103,full_104,full_105,full_106,full_107,full_108,full_109,full_110,full_111,full_112,full_113,full_114,full_115,full_116,full_117,full_118,full_119,full_120,full_121,full_122,full_123,full_124,full_125,full_126,full_127,full_128,full_129,full_130,full_131,full_132,full_133,full_134,full_135,full_136,full_137,full_138,full_139,full_140,full_141,full_142,full_143,full_144,full_145,full_146,full_147,full_148,full_149,full_150,full_151,full_152,full_153,full_154,full_155,full_156,full_157,full_158,full_159,full_160,full_161,full_162,full_163,full_164,full_165,full_166,full_167,full_168,full_169,full_170,full_171,full_172,full_173,full_174,full_175,full_176,full_177,full_178,full_179,full_180,full_181,full_182,full_183,full_184,full_185,full_186,full_187,full_188,full_189,full_190,full_191,full_192,full_193,full_194,full_195,full_196,full_197,full_198,full_199,full_200,full_201,full_202,full_203,full_204,full_205,full_206,full_207,Bool.and_self]

set_option maxHeartbeats 2400000 in
theorem certified : DataOK := by
  have s := start
  have f := full
  simp only [List.all_eq_true,List.mem_range] at s f
  exact ⟨s,f⟩

end Classification.Decimal.Cell

open Classification.Decimal Classification.Decimal.Envelope
open Classification.Octal.Cell (total)

theorem OMA.solution : OMA.R_mo_385747_R3.H1 := by
  intro s zero div T first step c h M N i j x y hc lim small time top ph tag path
  have sd : s = D.s := by
    funext a
    induction a using Nat.strongRecOn with
    | ind a ih =>
      by_cases e : a = 0
      · rw [e, zero, D.s_zero]
      rw [div, D.s_div a, ih (a/10) (Nat.div_lt_self (by omega) (by decide))]
      rfl
  have tt : T = total := by
    funext g n
    induction n with
    | zero => exact first g
    | succ n ih => rw [step, ih, total]
  subst s T
  have tr := path (Track c 0 i x) .start (fun _ _ _ p a b => .step p a b)
  exact Cell.passage Cell.certified hc lim small time top tag tr
