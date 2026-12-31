import OMAReductions.R_oeis_a230107_R1

-- Credit: @s618392 (step oeis-a230107.R1.H1 has the same statement; proof copied from merged proofs/oeis-a230107.R3.H3.lean, credit lines of its authors kept below)

/-
本文件改编自 Woohyuk Cho 的 Exactly three digital rivers in base ten
https://doi.org/10.5281/zenodo.25549638 ，DigitalRivers-Companion 中的 Lean 证明。
仅保留本分支所需的模块，展开局部记号并适配 Mathlib。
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

-- ZeroCycle.Short.Core
-- 分开处理低位数字与高位前缀。后面用十进制数字和的递推式把迭代转回上游的 step。
namespace ZeroCycle.Short

structure Radix where
  b : Nat
  D : Nat
  minD : 5 ≤ D
  maxD : D≤15
  decimal : D=9
  base : b = D+1

namespace Radix
variable (R : Radix)

def startup (_ : Radix) : Nat := 0

theorem low : 5 ≤ R.D := R.minD
theorem large : 6 ≤ R.b := by rw [R.base];have := R.low;omega
theorem pos : 0 < R.b := Nat.lt_of_lt_of_le (by decide : 0<6) R.large
theorem nontriv : 1 < R.b := Nat.lt_of_lt_of_le (by decide : 1<6) R.large
theorem dPos : 0 < R.D := Nat.lt_of_lt_of_le (by decide : 0<5) R.low

theorem exponentBound : 2*R.startup+5 ≤ R.D := by
  unfold startup;have := R.low;omega

theorem pow_pos (k : Nat) : 0 < R.b^k := Nat.pow_pos R.pos
theorem pow_mono {i j : Nat} (h : i ≤ j) : R.b^i ≤ R.b^j := Nat.pow_le_pow_right R.pos h
theorem grows (n : Nat) : n < R.b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := Nat.mul_le_mul_left (R.b^n) R.large
    rw [Nat.pow_succ]
    omega

def s (x : Nat) : Nat :=
  if x=0 then 0 else x%R.b + s (x/R.b)
termination_by x
decreasing_by exact Nat.div_lt_self (by omega) R.nontriv

def F (x : Nat) := x+R.s x
def T (d x : Nat) := R.F x+d

def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => iter f n (f x)

def Meet (e x y : Nat) := ∃ i j, iter (R.T e) i x = iter (R.T e) j y

theorem s_zero : R.s 0=0 := by rw [s]; simp
theorem s_div (x : Nat) : R.s x = R.s (x/R.b)+x%R.b := by
  by_cases h : x=0
  · subst x; simp [R.s_zero]
  rw [s, if_neg h, Nat.add_comm]

theorem digit (p i : Nat) (hi : i < R.b) : R.s (R.b*p+i) = R.s p + i := by
  rw [R.s_div (R.b*p+i),Nat.mul_add_div R.pos,Nat.mul_add_mod,Nat.mod_eq_of_lt hi,
      Nat.div_eq_of_lt hi,Nat.add_zero]

theorem small (x : Nat) (h : x < R.b) : R.s x = x := by
  simpa [R.s_zero] using R.digit 0 x h

theorem s_pos (x : Nat) (hx : 0 < x) : 0 < R.s x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x < R.b
    · rwa [R.small x h]
    have t := ih (x/R.b) (Nat.div_lt_self hx R.nontriv)
      ((Nat.le_div_iff_mul_le R.pos).mpr (by rw [Nat.one_mul];omega))
    rw [R.s_div x];omega

theorem s_self (x : Nat) : R.s x ≤ x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x = 0
    · subst x;rw [R.s_zero]
    have t := ih (x/R.b) (Nat.div_lt_self (by omega) R.nontriv)
    have := Nat.div_add_mod x R.b
    have := Nat.le_mul_of_pos_left (x/R.b) R.pos
    rw [R.s_div x];omega

theorem lowDigits (m x : Nat) (hx : x < R.b^m) : R.s x ≤ R.D*m := by
  induction m generalizing x with
  | zero => rw [Nat.pow_zero] at hx;rw [show x=0 by omega,R.s_zero];omega
  | succ m ih =>
    rw [Nat.pow_succ] at hx
    have := ih (x/R.b) ((Nat.div_lt_iff_lt_mul R.pos).mpr hx)
    have := Nat.mod_lt x R.pos
    have := R.base
    rw [R.s_div x,Nat.mul_succ];omega

theorem prefixSum (q m x : Nat) (hx : x < R.b^m) :
    R.s (q*R.b^m+x) = R.s q+R.s x := by
  induction m generalizing x with
  | zero =>
    rw [Nat.pow_zero] at hx
    simp [show x=0 by omega,R.s_zero]
  | succ m ih =>
    rw [Nat.pow_succ] at hx
    have e : q*R.b^(m+1)+x = R.b*(q*R.b^m+x/R.b)+x%R.b := by
      rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_add, Nat.mul_comm R.b (q*R.b^m),Nat.add_assoc,Nat.div_add_mod]
    rw [e,R.digit _ _ (Nat.mod_lt _ R.pos),ih (x/R.b) ((Nat.div_lt_iff_lt_mul R.pos).mpr hx),
      R.s_div x,Nat.add_assoc]

theorem powSum (p : Nat) : R.s (R.b^p) = 1 := by
  simpa [R.small 1 R.nontriv,R.s_zero] using R.prefixSum 1 p 0 (R.pow_pos _)

theorem complement (m x : Nat) (hx : x < R.b^m) :
    R.s (R.b^m-1-x)+R.s x = R.D*m := by
  induction m generalizing x with
  | zero =>
    rw [Nat.pow_zero] at hx
    simp [show x=0 by omega,R.s_zero]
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

-- ZeroCycle.Short.Digits
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem congrS (x : Nat) : ∃ j : Nat, x = R.s x+R.D*j := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x=0
    · exact ⟨0,by simp [h,R.s_zero]⟩
    obtain ⟨j,e⟩ := ih (x/R.b) (Nat.div_lt_self (by omega) R.nontriv)
    refine ⟨x/R.b+j,?_⟩
    have hd := Nat.div_add_mod x R.b
    have hm : R.b*(x/R.b) = R.D*(x/R.b)+x/R.b := by
      generalize x/R.b = y
      rw [R.base,Nat.succ_mul]
    rw [R.s_div x,Nat.mul_add]
    omega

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

theorem addSmall (x y : Nat) : R.s (x+y) ≤ R.s x+y := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [← Nat.add_assoc]
    have := R.nextDigit (x+y)
    omega

theorem subadd (x y : Nat) : R.s (x+y) ≤ R.s x+R.s y := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    by_cases h : x=0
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

theorem monotoneOne {x : Nat} (h : x+R.D < R.b^3) : R.F x ≤ R.F (x+R.D) := by
  have p := Nat.div_add_mod x R.b
  have q := Nat.mod_lt x R.pos
  have a := R.base
  unfold F
  rw [R.s_div x]
  by_cases r : x%R.b=0
  · rw [show x+R.D = R.b*(x/R.b)+R.D by omega,R.digit _ _ (by omega)]
    omega
  have l : x/R.b+1 < R.b^2 := by
    have t : R.b*(x/R.b+1) < R.b*R.b^2 := by
      rw [Nat.mul_succ,Nat.mul_comm R.b (R.b^2),← Nat.pow_succ,show Nat.succ 2=3 by rfl]
      omega
    exact Nat.lt_of_mul_lt_mul_left t
  have t := R.twoDigitNext l
  rw [show x+R.D = R.b*(x/R.b+1)+(x%R.b-1) by rw [Nat.mul_succ];omega,R.digit _ _ (by omega),Nat.mul_succ]
  omega

theorem monotoneMany (x j : Nat) (h : x+R.D*j < R.b^3) : R.F x ≤ R.F (x+R.D*j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,← Nat.add_assoc] at h ⊢
    exact Nat.le_trans (ih (by omega)) (R.monotoneOne h)

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Phase
namespace ZeroCycle.Short.Radix
variable (R : Radix)

def EqD (x y : Int) := ∃ n : Int, x = y+(R.D:Int)*n

variable {R}
theorem EqD.refl (x : Int) : R.EqD x x := ⟨0,by simp⟩
theorem EqD.symm {x y : Int} (h : R.EqD x y) : R.EqD y x := by
  obtain ⟨n,rfl⟩ := h
  exact ⟨-n,by rw [Int.mul_neg];omega⟩
theorem EqD.trans {x y z : Int} (a : R.EqD x y) (c : R.EqD y z) : R.EqD x z := by
  obtain ⟨n,rfl⟩ := a
  obtain ⟨m,rfl⟩ := c
  exact ⟨m+n,by rw [Int.mul_add];omega⟩
theorem EqD.add {x y z w : Int} (a : R.EqD x y) (c : R.EqD z w) :
    R.EqD (x+z) (y+w) := by
  obtain ⟨n,rfl⟩ := a
  obtain ⟨m,rfl⟩ := c
  exact ⟨n+m,by rw [Int.mul_add];omega⟩
theorem EqD.sub {x y z w : Int} (a : R.EqD x y) (c : R.EqD z w) :
    R.EqD (x-z) (y-w) := by
  obtain ⟨n,rfl⟩ := a
  obtain ⟨m,rfl⟩ := c
  exact ⟨n-m,by rw [Int.mul_sub];omega⟩
theorem EqD.offset {x y : Int} (a : R.EqD x y) (z : Int) : R.EqD (x+z) (y+z) :=
  a.add (.refl z)
theorem EqD.step {x y : Int} (a : R.EqD x y) (l : y < x) : y+(R.D:Int) ≤ x := by
  obtain ⟨n,rfl⟩ := a
  have p : 0<(R.D:Int) := by have := R.dPos;omega
  have hn : 1 ≤ n := by
    by_cases h : n≤0
    · have := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt p);rw [Int.mul_zero] at this;omega
    omega
  have := Int.mul_le_mul_of_nonneg_left hn (Int.le_of_lt p)
  rw [Int.mul_one] at this
  omega

theorem EqD.small {x y : Int} (a : R.EqD x y) (l : 0 ≤ x) (u : x < R.D)
    (l' : 0 ≤ y) (u' : y < R.D) : x = y := by
  by_cases h : y < x
  · have := a.step h;omega
  by_cases g : x < y
  · have := a.symm.step g;omega
  omega

variable (R)

theorem digitPhase (x : Nat) : R.EqD x (R.s x) := by
  obtain ⟨j,e⟩ := R.congrS x
  exact ⟨j,by omega⟩

theorem powPhase (m : Nat) : R.EqD (R.b^m:Nat) 1 := by
  have := R.digitPhase (R.b^m)
  rw [R.powSum] at this
  exact this

theorem monotone {x y : Nat} (a : R.EqD x y) (le : x ≤ y) (h : y < R.b^3) : R.F x ≤ R.F y := by
  obtain ⟨n,e⟩ := a.symm
  have nn : 0 ≤ n := by
    by_cases l : n ≤ -1
    · have p := R.dPos
      have := Int.mul_le_mul_of_nonneg_left l (by omega : (0:Int) ≤ R.D)
      rw [Int.mul_neg,Int.mul_one] at this
      omega
    omega
  have z : y = x+R.D*n.toNat := by
    have hn : (n.toNat:Int) = n := by omega
    have d : ((R.D*n.toNat:Nat):Int)=(R.D:Int)*n := by rw [Int.natCast_mul,hn]
    omega
  rw [z] at h ⊢
  exact R.monotoneMany _ _ h

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Signed
namespace ZeroCycle.Short.Radix
variable (R : Radix)

def k₀ := if R.D=5 then 5 else 6
def param (k : Nat) := R.D*k-1
def U (K : Nat) := R.b^(K/(2*R.D))
def W (K : Nat) := R.b^(K/(5*R.D))

def update (K e i : Nat) (x : Int) : Int :=
  if 0 ≤ x then x+R.s x.toNat-R.s i
  else x+K-R.s (-1-x).toNat-R.s (i+e)

def run (K e t : Nat) : Nat → Int → Int
  | 0, x => x
  | n+1, x => run K e t n (R.update K e (t+n) x)

def Trace (K e T : Nat) (y : Nat → Int) :=
  ∀ i < T, y i = R.update K e i (y (i+1))

def Within (K : Nat) (x : Int) := -(R.W K:Int) ≤ x ∧ x ≤ R.W K
def Collapse (K e : Nat) := ∃ v, ∀ x, R.Within K x → R.EqD x ((R.U K:Int)-2) → R.run K e 0 (R.U K) x = v

theorem runSplit (K e a n m : Nat) (y : Int) :
    R.run K e a (n+m) y = R.run K e a n (R.run K e (a+n) m y) := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc,run,ih,run,Nat.add_assoc]

theorem traceRun {K e T : Nat} {y : Nat → Int} (h : R.Trace K e T y)
    (a n : Nat) (hn : a+n ≤ T) : y a = R.run K e a n (y (a+n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,← Nat.add_assoc,h (a+n) (by omega) |>.symm]
    exact ih (by omega)

theorem sDiff (x : Nat) : ∃ m : Int, (R.s x:Int) = x+R.D*m := by
  obtain ⟨m,h⟩ := (R.digitPhase x).symm
  exact ⟨m,h⟩

theorem updatePhase {K e : Nat} (hp : R.EqD ((K:Int)+1) e) (t : Nat) (x : Int) :
    R.EqD (R.update K e t x - ((t:Int)-2)) (2*(x-((t+1:Nat)-2 : Int))) := by
  obtain ⟨m,g⟩ := hp
  unfold update
  split
  · obtain ⟨a,u⟩ := R.sDiff x.toNat
    obtain ⟨r,v⟩ := R.sDiff t
    exact ⟨a-r,by rw [Int.mul_sub (R.D:Int) a r];omega⟩
  obtain ⟨a,u⟩ := R.sDiff (-1-x).toNat
  obtain ⟨r,v⟩ := R.sDiff (t+e)
  exact ⟨m-a-r,by rw [Int.mul_sub (R.D:Int) (m-a) r,Int.mul_sub (R.D:Int) m a];omega⟩

theorem phaseStep {K e t : Nat} {x : Int} (hp : R.EqD ((K:Int)+1) e)
    (h : R.EqD x ((t+1:Nat)-2:Int)) : R.EqD (R.update K e t x) ((t:Int)-2) := by
  obtain ⟨n,l⟩ := R.updatePhase hp t x
  obtain ⟨m,q⟩ := h
  exact ⟨n+(m+m),by rw [Int.mul_add,Int.mul_add];omega⟩

theorem alignedTrace {K e T : Nat} {y : Nat → Int} (h : R.Trace K e T y)
    (hp : R.EqD ((K:Int)+1) e) (init : R.EqD (y T) ((T:Int)-2)) (t : Nat) (ht : t+R.startup ≤ T) :
    R.EqD (y t) ((t:Int)-2) := by
  have aux (n i : Nat) (hi : i+n = T) : R.EqD (y i) ((i:Int)-2) := by
    induction n generalizing i with
    | zero => rwa [show i = T by omega]
    | succ n ih => rw [h i (by omega)];exact R.phaseStep hp (ih (i+1) (by omega))
  exact aux (T-t) t (by omega)

theorem k₀_bounds : 5 ≤ R.k₀ ∧ R.k₀≤6 ∧ R.k₀ ≤ R.D ∧ R.D≤4*R.k₀ := by
  have := R.low
  have := R.maxD
  unfold k₀;split <;> omega

theorem param_eq {k : Nat} (h : 0 < k) : R.param k+1 = R.D*k := by
  have := Nat.mul_pos R.dPos h
  unfold param
  omega

theorem paramPhase {k : Nat} (h : 0 < k) : R.EqD ((R.param k:Int)+1) 0 :=
  ⟨k,by have := R.param_eq h;omega⟩

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.SeedCost
namespace ZeroCycle.Short.Radix
variable (R : Radix)

def M := R.b^2
def B := R.b^3

theorem square : R.M = R.D*R.D + 2*R.D+1 := by
  unfold M
  rw [Nat.pow_two,R.base]
  ring

theorem squareLarge : 7*R.D+1 ≤ R.M := by
  have := Nat.mul_le_mul_left R.D R.low
  rw [R.square]
  omega

def H := 28*R.D
def floor := R.H
def p₀ := if R.D=5 then 6 else 9
def cutoff := if R.D=5 then 40 else R.M+2*R.b
def Δ := if R.D=5 then 930 else (R.D*(R.p₀-1)+1)*(R.M+2*R.b)
def P := R.b^R.p₀

theorem Bmul : R.B = R.b*R.M := by rw [B,M,Nat.pow_succ,Nat.mul_comm]
theorem Blarge : 6*R.M ≤ R.B := by rw [R.Bmul];exact Nat.mul_le_mul_right _ R.large
theorem Lmul : R.b^4 = R.b*R.B := by rw [B,Nat.pow_succ,Nat.mul_comm]
theorem Llarge : 6*R.B ≤ R.b^4 := by rw [R.Lmul];exact Nat.mul_le_mul_right _ R.large
theorem Bphase : R.EqD R.B 1 := R.powPhase 3
theorem Mphase : R.EqD R.M 1 := R.powPhase 2
theorem bphase : R.EqD R.b 1 := by simpa using R.powPhase 1
theorem Hbounds : R.D*28 ≤ R.H ∧ R.H+2*R.D < R.B := by
  have := R.Blarge
  have := R.squareLarge
  unfold H;omega
end ZeroCycle.Short.Radix

-- ZeroCycle.Short.DigitKernel
namespace ZeroCycle.Short

def ds (b x : Nat) := x%b+x/b%b+x/b/b%b+x/b/b/b
def fx (b x : Nat) := x+ds b x

namespace Radix
variable (R : Radix)

theorem ds_eq (x : Nat) (h : x < R.b^4) : ds R.b x = R.s x := by
  have t : x/R.b/R.b/R.b < R.b := by
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,← Nat.mul_assoc]
    apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos (Nat.mul_pos R.pos R.pos) R.pos)).mpr
    rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_two] at h
    rwa [Nat.mul_comm R.b]
  rw [R.s_div x,R.s_div (x/R.b),R.s_div (x/R.b/R.b),R.small _ t]
  unfold ds
  omega

theorem fx_eq (x : Nat) (h : x < R.b^4) : fx R.b x = R.F x := by unfold fx F;rw [R.ds_eq _ h]

theorem divPhase (x : Nat) : R.EqD x (x%R.D:Nat) :=
  ⟨(x/R.D:Nat),by have := Nat.div_add_mod x R.D;omega⟩

end Radix

def top (d y t : Nat) := y-((y+d*(t+1)-t)%d)
def boundF (d b y : Nat) :=
  if y < b^3 then fx b y
  else max (fx b y) (max (fx b (y-d)) (max (fx b (y-2*d)) (fx b (y-3*d))))

def upper (d b y t : Nat) := boundF d b (top d y t)

namespace Radix
variable (R : Radix)

theorem round (x y t : Nat) (u : x ≤ y) (p : R.EqD x t) :
    x ≤ top R.D y t ∧ R.EqD x (top R.D y t) := by
  have l := Nat.le_mul_of_pos_left (t+1) R.dPos
  let n := y+R.D*(t+1)-t
  have g := Nat.div_add_mod n R.D
  have q := Nat.mod_lt n R.dPos
  obtain ⟨m,e⟩ := p
  have w : R.EqD x ((y:Int)-(n%R.D:Nat)) := by
    refine ⟨m+(t+1:Nat)-(n/R.D:Nat),?_⟩
    rw [Int.mul_sub,Int.mul_add,← Int.natCast_mul,← Int.natCast_mul]
    unfold n at *;omega
  have a : (x:Int)≤(y:Int)-(n%R.D:Nat) := by
    by_cases z : (y:Int)-(n%R.D:Nat) < x
    · have := w.step z;omega
    omega
  change x ≤ y-n%R.D ∧ R.EqD x (y-n%R.D:Nat)
  exact ⟨by omega,by rwa [show ((y-n%R.D:Nat):Int)=(y:Int)-(n%R.D:Nat) by omega]⟩

theorem boundF_ok {x y : Nat} (p : R.EqD x y) (u : x ≤ y) (h : y < R.b^4) :
    R.F x ≤ boundF R.D R.b y := by
  unfold boundF
  rw [R.fx_eq y h]
  split
  next s => exact R.monotone p u s
  have t := R.lowDigits 4 x (by omega)
  rw [R.fx_eq _ (by omega),R.fx_eq _ (by omega),R.fx_eq _ (by omega)]
  have e : x = y ∨ x = y-R.D ∨ x = y-2*R.D ∨ x = y-3*R.D ∨ x+4*R.D ≤ y := by
    obtain ⟨m,z⟩ := p.symm
    have d := R.dPos
    by_cases q : m≥4
    · have := Int.mul_le_mul_of_nonneg_left q (by omega : 0≤(R.D:Int))
      omega
    by_cases l : m≤0
    · have := Int.mul_le_mul_of_nonneg_left l (by omega : 0≤(R.D:Int))
      rw [Int.mul_zero] at this;omega
    rcases (show m=1 ∨ m=2 ∨ m=3 by omega) with a|a|a <;> rw [a] at z <;> omega
  rcases e with rfl|e|e|e|e
  · omega
  · rw [e];omega
  · rw [e];omega
  · rw [e];omega
  unfold F;omega

theorem upper_ok {x y t : Nat} (p : R.EqD x t) (u : x ≤ y) (h : y < R.b^4) :
    R.F x ≤ upper R.D R.b y t := by
  obtain ⟨l,w⟩ := R.round _ _ _ u p
  exact R.boundF_ok w l (by unfold top;omega)

end Radix
end ZeroCycle.Short

-- ZeroCycle.Short.Walk
namespace ZeroCycle.Short

def scan (g : Nat → Nat → Nat) (U : Nat) : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | n+1, i, x => if U < x then U+1 else scan g U n (i+1) (g i x)

def fstep (d H e c : Nat) (lag : Bool) (i x : Nat) : Nat :=
  let y := if lag then min x (i-d) else x
  max H (upper d (d+1) y (i+c+1-e)+e-(ds (d+1) i+c))

def B (d : Nat) := (d+1)^3
def cap (d : Nat) := B d+(d+1)^2+(d+1)

def middle (d i x : Nat) :=
  max (if i < d then B d+1 else 0) (fstep d (28*d) 0 1 false i x)

def length (d : Nat) := if d=5 then 40 else (d+1)^2+2*(d+1)
def entry (d : Nat) := d*(if d=5 then 6 else 9)

def fcheck (d : Nat) :=
  decide (scan (fstep d (28*d) 0 0 false) (cap d) (B d) 0 (28*d) ≤ B d+1) &&
  decide (scan (fstep d (28*d) 1 0 true) (cap d) (B d) 0 (28*d) ≤ 28*d) &&
  decide (scan (fstep d (entry d) 1 0 false) (cap d) (B d-length d) (length d) (entry d) ≤ 28*d) &&
  decide (scan (middle d) (cap d) (B d) 0 (B d+1) ≤ B d+1) &&
  decide (scan (fstep d (28*d) 0 d false) (2*B d) (B d) 0 (cap d) ≤ 28*d) &&
  decide (scan (fstep d (28*d) 0 (d-1) false) (2*B d) (B d) 0 (cap d) ≤ 28*d)

def rstep (d H c N i x : Nat) :=
  let j := N-1-i
  max H (upper d (d+1) x (j+d-c-1)+c-ds (d+1) j)

def rcheck (d : Nat) :=
  let M := (d+1)^2
  let low := M+4*d-3
  decide (scan (rstep d M 0 M) low M 0 low ≤ low) &&
  decide (scan (rstep d M 1 M) (2*M+2*d) M 0 low ≤ 2*M+2*d) &&
  decide (scan (rstep d (2*M) 0 (B d)) (4*M) (B d) 0 (4*M) ≤ 4*M) &&
  decide (scan (rstep d (2*M) 1 (B d)) (2*B d) (B d) 0 (4*M) ≤ 2*B d)

def Walk (g : Nat → Nat → Nat) (U i t x y : Nat) :=
  ∃ f : Nat → Nat, f i = x ∧ f t ≤ y ∧ (∀ j, i ≤ j → j ≤ t → f j ≤ U) ∧
     ∀ j, i ≤ j → j < t → f (j+1) = g j (f j)

theorem scan_ok {g : Nat → Nat → Nat} {U n i t x y : Nat}
    (h : scan g U n i x ≤ y) (s : y ≤ U) (e : i+n = t) : Walk g U i t x y := by
  induction n generalizing i x with
  | zero =>
    rw [scan] at h
    exact ⟨fun _ => x,rfl,h,fun _ _ _ => Nat.le_trans h s,fun _ _ _ => by omega⟩
  | succ n ih =>
    rw [scan] at h
    split at h
    · omega
    obtain ⟨f,a,b,c,d⟩ := ih h (by omega)
    refine ⟨fun j => if j = i then x else f j,by simp,by simp [show t ≠ i by omega,b],?_,?_⟩
    · intro j l u;dsimp;split
      · omega
      exact c _ (by omega) u
    intro j l u
    dsimp
    rw [if_neg (by omega : j+1 ≠ i)]
    by_cases p : j = i
    · subst j;simp [a]
    rw [if_neg p]
    exact d j (by omega) u

end ZeroCycle.Short

-- ZeroCycle.Short.Inputs2
namespace ZeroCycle.Short

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
theorem f9 : fcheck 9 = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
theorem r9 : rcheck 9 = true := by decide +kernel

end ZeroCycle.Short

-- ZeroCycle.Short.Flow
namespace ZeroCycle.Short.Radix
variable (R : Radix)

def Flow (c l n : Nat) (v : Nat → Nat) :=
  ∀ i, l ≤ i → i < n → v (i+1)+R.s i+c = R.F (v i)

def Aligned (c l n : Nat) (v : Nat → Nat) :=
  ∀ i, l ≤ i → i ≤ n → R.EqD (v i) ((i:Int)+c+1)

def Word (H U n : Nat) (aligned : Bool) :=
  ∀ (c l t : Nat) (v : Nat → Nat), l ≤ t → t ≤ n → v l ≤ H →
    R.Flow c l t v → (aligned = true → R.Aligned c l t v) →
    v t ≤ U ∧ (t = n → v t ≤ H)

def Diagonal (l n : Nat) (v : Nat → Nat) :=
  ∀ i, l ≤ i → i < n → v (i+1)+R.s i = R.F (v i)+1
def InPhase (l n : Nat) (v : Nat → Nat) :=
  ∀ i, l ≤ i → i ≤ n → R.EqD (v i) i

def ceiling := R.B+R.M+R.b

theorem size : R.H < R.B ∧ R.B+1 ≤ R.ceiling ∧ R.ceiling≤2*R.B ∧ 2*R.B < R.b^4 ∧
    R.cutoff ≤ R.B ∧ R.D*R.p₀ ≤ R.H := by
  have := R.Blarge
  have := R.Llarge
  have := R.squareLarge
  have := R.Hbounds
  have := R.base
  have := R.low
  unfold cutoff p₀ ceiling H at *
  split <;> omega

structure Part (e c l t : Nat) (v : Nat → Nat) : Prop where
  phase : ∀ i, l ≤ i → i < t → R.EqD (v i) ((i:Int)+c+1-e)
  step : ∀ i, l ≤ i → i < t → v (i+1)+R.s i+c ≤ R.F (v i)+e

theorem compare {e c l t H U a X Y : Nat} {v : Nat → Nat} {lag : Bool}
    (tr : R.Part e c l t v) (le : l ≤ t) (endp : t ≤ R.B)
    (start : a ≤ l) (init : v l ≤ H) (low : H ≤ X) (he : e≤1)
    (strict : lag = true → ∀ i, l ≤ i → i < t → v i+R.D ≤ i)
    (sm : U≤2*R.B)
    (word : Walk (fstep R.D H e c lag) U a R.B X Y) :
    v t ≤ U ∧ (t = R.B → v t ≤ Y) := by
  obtain ⟨f,p,q,r,w⟩ := word
  have aux (i : Nat) (hi : l ≤ i) (hu : i ≤ t) : v i ≤ f i := by
    induction hi with
    | refl =>
      by_cases z : l = a
      · subst l;omega
      have m := w (l-1) (by omega) (by omega)
      rw [show l-1+1 = l by omega] at m
      dsimp only [fstep] at m
      omega
    | @step i hi ih =>
      change l ≤ i at hi
      have a := tr.phase i hi hu
      have st := tr.step i hi hu
      let y := if lag then min (f i) (i-R.D) else f i
      have hx : v i ≤ y := by
        have := ih (by omega)
        unfold y
        split
        next z => have := strict z i hi hu;omega
        omega
      have top := r i (by omega) (by omega)
      have sy : y < R.b^4 := by have := R.size;unfold y;split <;> omega
      rw [show (i:Int)+c+1-e=((i+c+1-e:Nat):Int) by omega] at a
      have z := R.upper_ok a hx sy
      change v (i+1) ≤ f (i+1)
      rw [w i (by omega) (by omega)]
      dsimp only [fstep]
      rw [← R.base,R.ds_eq i (by have := R.size;omega)]
      unfold y at z
      omega
  have := aux t le (by omega)
  exact ⟨by have := r t (by omega) (by omega);omega,by intro h;subst t;omega⟩

theorem Part.shift {R : Radix} {e c l t j : Nat} {v : Nat → Nat}
    (tr : R.Part e (c+j) l t v) : R.Part e c (l+j) (t+j) (fun i => v (i-j)) := by
  constructor
  · intro i hi hu
    have p := tr.phase (i-j) (by omega) (by omega)
    rw [show ((i-j:Nat):Int)+(c+j:Nat)+1-e=(i:Int)+c+1-e by omega] at p
    exact p
  intro i hi hu
  have w := tr.step (i-j) (by omega) (by omega)
  have s := R.addSmall (i-j) j
  rw [Nat.sub_add_cancel (by omega)] at s
  rw [show i+1-j = i-j+1 by omega]
  omega

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Words
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem checked (d : Nat) (e : d=9) : fcheck d = true ∧ rcheck d = true := by
  subst d; exact ⟨f9,r9⟩

structure Inputs : Prop where
  start : Walk (fstep R.D R.H 0 0 false) R.ceiling 0 R.B R.H (R.B+1)
  lag : Walk (fstep R.D R.H 1 0 true) R.ceiling 0 R.B R.H R.H
  late : Walk (fstep R.D (R.D*R.p₀) 1 0 false) R.ceiling R.cutoff R.B (R.D*R.p₀) R.H
  mid : Walk (middle R.D) R.ceiling 0 R.B (R.B+1) (R.B+1)
  end0 : Walk (fstep R.D R.H 0 R.D false) (2*R.B) 0 R.B R.ceiling R.H
  end1 : Walk (fstep R.D R.H 0 (R.D-1) false) (2*R.B) 0 R.B R.ceiling R.H

theorem inputs : R.Inputs := by
  have t := (checked R.D R.decimal).1
  simp only [fcheck,Bool.and_eq_true,decide_eq_true_eq] at t
  unfold cap entry length ZeroCycle.Short.B at t
  rw [← R.base] at t
  obtain ⟨⟨⟨⟨⟨a,u⟩,v⟩,w⟩,x⟩,y⟩ := t
  have h := R.size
  have h' := R.size
  unfold ceiling H cutoff Radix.B M at h
  exact ⟨scan_ok a (by omega) (by unfold Radix.B;omega),scan_ok u (by omega) (by unfold Radix.B;omega),
    scan_ok v (by omega) (by unfold cutoff Radix.B M;omega),scan_ok w (by omega) (by unfold Radix.B;omega),
    scan_ok x (by omega) (by unfold Radix.B;omega),scan_ok y (by omega) (by unfold Radix.B;omega)⟩

theorem middleWord {l t : Nat} {v : Nat → Nat}
    (tr : R.Part 0 1 l t v) (le : l ≤ t) (endp : t ≤ R.B)
    (init : v l ≤ R.H ∨ l ≤ R.D ∧ v l ≤ R.B+1) :
    v t ≤ R.ceiling ∧ (t = R.B → v t ≤ R.B+1) := by
  obtain ⟨f,p,q,r,w⟩ := R.inputs.mid
  have h := R.size
  have aux (i : Nat) (hi : l ≤ i) (hu : i ≤ t) : v i ≤ f i := by
    induction hi with
    | refl =>
      by_cases z : l=0
      · subst l;omega
      have m := w (l-1) (by omega) (by omega)
      rw [show l-1+1 = l by omega] at m
      dsimp only [middle,fstep] at m
      have eq : ZeroCycle.Short.B R.D = R.B := by unfold ZeroCycle.Short.B Radix.B;rw [← R.base]
      rw [eq] at m
      unfold H at init
      split at m <;> omega
    | @step i hi ih =>
      change l ≤ i at hi
      have a := tr.phase i hi hu
      have st := tr.step i hi hu
      have top := r i (by omega) (by omega)
      rw [show (i:Int)+(1:Nat)+1-(0:Nat)=((i+1+1-0:Nat):Int) by omega] at a
      have z := R.upper_ok a (ih (by omega)) (by omega)
      change v (i+1) ≤ f (i+1)
      rw [w i (by omega) (by omega)]
      dsimp only [middle,fstep]
      rw [if_neg (by decide : ¬false = true),← R.base,R.ds_eq i (by omega)]
      omega
  have := aux t le (by omega)
  exact ⟨by have := r t (by omega) (by omega);omega,by intro e;subst t;omega⟩
end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Segment
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem partMiddle {l t j : Nat} {v : Nat → Nat} (hj : j ≤ R.D)
    (tr : R.Part 0 (1+j) l t v) (le : l ≤ t) (endp : t ≤ R.B)
    (init : v l ≤ R.H ∨ l=0 ∧ v l ≤ R.B+1) :
    v t ≤ R.ceiling ∧ (t = R.B → v t ≤ R.B+1) := by
  have h := R.size
  have small (i : Nat) (hi : l ≤ i) (hu : i ≤ t) (short : i+j ≤ R.B) :
      v i ≤ R.ceiling ∧ (i+j = R.B → v i ≤ R.B+1) := by
    have w := R.middleWord (l:= l+j) (t:= i+j) (v:= fun u => v (u-j))
      ⟨fun u m n => tr.shift.phase u m (by omega),fun u m n => tr.shift.step u m (by omega)⟩
      (by omega) short (by simp only [Nat.add_sub_cancel];omega)
    simp only [Nat.add_sub_cancel] at w
    exact w
  by_cases a : t+j ≤ R.B
  · have := small t le (by omega) a;omega
  suffices v t ≤ R.B+1 by omega
  have aux (i : Nat) (l' : l ≤ i) (u : i ≤ t) (g : R.B ≤ i+j) : v i ≤ R.B+1 := by
    induction l' with
    | refl => omega
    | @step i hi ih =>
      change l ≤ i at hi
      change R.B ≤ i+1+j at g
      change v (i+1)≤_
      by_cases win : R.B = i+1+j
      · exact (small (i+1) (by omega) u (by omega)).2 win.symm
      have p : v i ≤ R.B+1 := by
        exact ih (by omega) (by omega)
      have r := tr.step i hi u
      have c := R.complement 3 i (by change i < R.B;omega)
      change R.s (R.B-1-i)+_=_ at c
      have := R.s_self (R.B-1-i)
      have m : R.s (v i)≤3*R.D := by
        by_cases low : v i < R.B
        · have := R.lowDigits 3 _ low;omega
        have := R.Blarge
        have := R.squareLarge
        have z := R.prefixSum 1 3 (v i-R.B) (by change _ < R.B;omega)
        change R.s (1*R.B+_)=_ at z
        rw [Nat.one_mul,Nat.add_sub_of_le (by omega),R.small 1 R.nontriv] at z
        have := R.s_self (v i-R.B)
        have := R.low
        omega
      unfold F at r
      omega
  exact aux _ le (by omega) (by omega)

theorem partBlock {q e l t : Nat} {v : Nat → Nat} (he : e≤1)
    (hq : e ≤ q) (high : q ≤ R.D)
    (tr : R.Part 0 (q-e) l t v) (le : l ≤ t) (endp : t ≤ R.B)
    (init : v l ≤ R.H ∨ l=0 ∧ e < q ∧ v l ≤ R.B+1) :
    v t≤2*R.B ∧ (t = R.B → v t ≤ R.B+1 ∧ (q = R.D → v t ≤ R.H)) := by
  have := R.size
  have d := R.low
  by_cases last : q = R.D
  · have h : Walk (fstep R.D R.H 0 (q-e) false) (2*R.B) 0 R.B R.ceiling R.H := by
      rcases (show e=0 ∨ e=1 by omega) with a|a
      · rw [last,a,Nat.sub_zero];exact R.inputs.end0
      rw [last,a];exact R.inputs.end1
    by_cases fresh : v l ≤ R.H
    · have := R.compare tr le endp (by omega) fresh (by omega) (by omega)
        (by simp) (by omega) h
      omega
    have z : l=0 := by omega
    obtain ⟨f,p,u,r,w⟩ := h
    have aux (i : Nat) (hi : l ≤ i) (hu : i ≤ t) : v i ≤ f i := by
      induction hi with
      | refl => subst l;omega
      | @step i hi ih =>
        change l ≤ i at hi
        have a := tr.phase i hi hu
        have st := tr.step i hi hu
        have lim := r i (by omega) (by omega)
        rw [show (i:Int)+(q-e:Nat)+1-(0:Nat)=((i+(q-e)+1-0:Nat):Int) by omega] at a
        have bnd := R.upper_ok a (ih (by omega)) (by omega)
        change v (i+1) ≤ f (i+1)
        rw [w _ (by omega) (by omega)]
        dsimp only [fstep]
        rw [if_neg (by decide : ¬false = true),← R.base,R.ds_eq i (by omega)]
        omega
    have := aux t le (by omega)
    have := r t (by omega) (by omega)
    exact ⟨by omega,by intro h;subst t;omega⟩
  by_cases first : q = e
  · rw [first,Nat.sub_self] at tr
    have := R.compare tr le endp (by omega) (by omega) (by omega) (by omega)
      (by simp) (by omega) R.inputs.start
    omega
  rw [show q-e=1+(q-e-1) by omega] at tr
  have := R.partMiddle (by omega) tr le endp (by omega)
  omega
end ZeroCycle.Short.Radix

-- ZeroCycle.Short.LagWord
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem blocks {e l t : Nat} {v : Nat → Nat} (he : e≤1) (tr : R.Part e 0 l t v)
    (init : v l ≤ R.H)
    (first : ∀ j, l ≤ j → j ≤ t → j ≤ R.B → v j≤2*R.B ∧
      (j = R.B → v j ≤ R.B+1 ∧ (e=1 → v j ≤ R.H)))
    (le : l ≤ t) (endp : t ≤ R.b^4) :
    v t≤2*R.B ∧ (t = R.b^4 → v t ≤ R.H) := by
  have size := R.size
  have d := R.low
  have base := R.base
  have aux (q j : Nat) (hq : q ≤ R.D) (lj : l ≤ j) (jt : j ≤ t) (uj : j≤(q+1)*R.B) :
      v j≤2*R.B ∧ (j=(q+1)*R.B → v j ≤ R.B+1 ∧ (q = R.D ∨ q=0 ∧ e=1 → v j ≤ R.H)) := by
    induction q generalizing j with
    | zero =>
      rw [Nat.zero_add,Nat.one_mul] at uj ⊢
      have := first j lj jt uj
      omega
    | succ q ih =>
      let m := q+1
      change m ≤ R.D at hq
      change j≤(m+1)*R.B at uj
      change _ ∧ (j=(m+1)*R.B → v j ≤ R.B+1 ∧ (m = R.D ∨ m=0 ∧ e=1 → v j ≤ R.H))
      have mi : m = q+1 := rfl
      let a := m*R.B
      have lim : (m+1)*R.B = a+R.B := Nat.succ_mul _ _
      by_cases low : j < a
      · have z := ih j (by omega) lj jt (Nat.le_of_lt low)
        omega
      let w := fun i => v (a+i)
      have len : j-a ≤ R.B := by omega
      have start : w (l-a) ≤ R.H ∨ l-a=0 ∧ e < m ∧ w (l-a) ≤ R.B+1 := by
        unfold w
        by_cases ll : a ≤ l
        · rw [Nat.add_sub_of_le ll];omega
        rw [show l-a=0 by omega,Nat.add_zero]
        have z := ih a (by omega) (by omega) (by omega) (Nat.le_refl _)
        change _ ∧ (a = a → _ ∧ _) at z
        have u := z.2 rfl
        omega
      have cost (i : Nat) (hi : i < R.B) : R.s (a+i) = m+R.s i := by
        have c := R.prefixSum m 3 i hi
        rw [R.small m (by omega)] at c
        exact c
      have s : R.Part 0 (m-e) (l-a) (j-a) w := by
        constructor
        · intro i li ui
          have p := tr.phase (a+i) (by omega) (by omega)
          obtain ⟨z,g⟩ := p
          obtain ⟨n,t⟩ := R.digitPhase a
          have r := cost 0 (by have := R.Blarge;have := R.squareLarge;omega)
          rw [Nat.add_zero,R.s_zero] at r
          unfold w
          exact ⟨n+z,by rw [Int.mul_add];omega⟩
        intro i li ui
        have step := tr.step (a+i) (by omega) (by omega)
        rw [cost _ (by omega)] at step
        unfold w
        rw [← Nat.add_assoc]
        omega
      have z := R.partBlock (by omega : e≤1) (by omega : e ≤ m) hq s (by omega) len start
      unfold w at z
      rw [Nat.add_sub_of_le (by omega : a ≤ j)] at z
      omega
  have p := R.Lmul
  have h : R.b^4=(R.D+1)*R.B := by rw [← base];exact p
  have := aux R.D t (by omega) le (by omega) (by omega)
  omega

theorem lagWord {l t : Nat} {v : Nat → Nat} (tr : R.Diagonal l t v)
    (al : R.InPhase l t v) (init : v l ≤ R.H)
    (kind : (∀ i, l ≤ i → i ≤ t → v i < i) ∨ (R.cutoff ≤ l ∧ v l ≤ R.D*R.p₀))
    (le : l ≤ t) (endp : t ≤ R.b^4) :
    v t≤2*R.B ∧ (t = R.b^4 → v t ≤ R.H) := by
  have p : R.Part 1 0 l t v := by
    constructor
    · intro i li ui;simpa using al i li (Nat.le_of_lt ui)
    intro i li ui;have := tr i li ui;omega
  apply R.blocks (by decide) p init _ le endp
  intro j lj jt u
  have s : R.Part 1 0 l j v :=
    ⟨fun i a g => p.phase i a (by omega),fun i a g => p.step i a (by omega)⟩
  have size := R.size
  rcases kind with strict|late
  · have h := R.compare s lj u (Nat.zero_le _) init (by omega) (by decide)
      (by
        intro _ i a g
        have := (al _ a (by omega)).symm.step (by have := strict _ a (by omega);omega)
        omega) size.2.2.1 R.inputs.lag
    omega
  have h := R.compare s lj u late.1 late.2 (by omega) (by decide) (by simp) size.2.2.1 R.inputs.late
  omega

theorem smallWord : R.Word R.H (2*R.B) (R.b^4) true := by
  intro c l t v le endp init flow phase
  have p : R.Part 0 (0+c) l t v := by
    constructor
    · intro i a g;simpa using phase rfl i a (Nat.le_of_lt g)
    intro i a g;have := flow _ a g;omega
  have shift := p.shift
  have sz := R.size
  have small (j : Nat) (lo : l ≤ j) (hi : j ≤ t) (short : j+c ≤ R.b^4) :
      v j≤2*R.B ∧ (j+c = R.b^4 → v j ≤ R.H) := by
    let w := fun i => v (i-c)
    have tr : R.Part 0 0 (l+c) (j+c) w :=
      ⟨fun i a g => shift.phase i a (by omega),fun i a g => shift.step i a (by omega)⟩
    have h : w (l+c) ≤ R.H := by unfold w;rwa [Nat.add_sub_cancel]
    have q := R.blocks (by decide) tr h (by
      intro i li ui lt
      have s : R.Part 0 0 (l+c) i w :=
        ⟨fun u a g => tr.phase u a (by omega),fun u a g => tr.step u a (by omega)⟩
      have := R.compare s li lt (Nat.zero_le _) h (by omega) (by decide) (by simp)
        sz.2.2.1 R.inputs.start
      omega) (by omega) short
    unfold w at q
    rw [Nat.add_sub_cancel] at q
    exact q
  by_cases early : t+c ≤ R.b^4
  · have := small t le (by omega) early;omega
  have close (i : Nat) (hi : l ≤ i) (hu : i ≤ t) (e : R.b^4 ≤ i+c) : v i ≤ R.H := by
    induction hi with
    | refl => exact init
    | @step i hi ih =>
      change l ≤ i at hi
      change v (i+1)≤_
      by_cases q : R.b^4 ≤ i+c
      · have m := ih (by omega) q
        have w := R.lowDigits 4 _ (show v i < R.b^4 by omega)
        have g := R.complement 4 i (by omega)
        have := R.s_self (R.b^4-1-i)
        have := flow i hi hu
        unfold F at *
        omega
      exact (small (i+1) (by omega) hu (by omega)).2 (by omega)
  have := close _ le (by omega) (by omega)
  omega

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Support
namespace ZeroCycle.Short.Radix
variable (R : Radix)

def Eligible (flag : Bool) (e c i x : Nat) :=
  flag = true → R.EqD x ((i:Int)+c+1-e)

def Advance (f : Nat → Nat → Prop) (flag : Bool) (e c i : Nat) :=
  ∀ x, f i x → R.Eligible flag e c i x → ∀ y,
    y+R.s i+c = R.F x+e → f (i+1) y

def Cycle (H U N : Nat) (flag : Bool) :=
  ∀ c : Nat, ∃ f : Nat → Nat → Prop,
    (∀ i, i ≤ N → ∀ x ≤ H, f i x) ∧
    (∀ i, i ≤ N → ∀ x, f i x → x ≤ U) ∧
    (∀ x, f N x → x ≤ H) ∧
    ∀ i < N, R.Advance f flag 0 c i

def Orbit (H U e c a : Nat) (flag : Bool) :=
  ∃ f : Nat → Nat → Prop, ∀ i, a ≤ i →
    (∀ x ≤ H, f i x) ∧ (∀ x, f i x → x ≤ U) ∧ R.Advance f flag e c i

def Fwd (H U : Nat) := ∀ c, R.Orbit H U 0 c 0 true
def Late (H U a : Nat) := R.Orbit H U 1 0 a true
def LateAligned (H U a : Nat) := R.Orbit H U 1 0 a true

theorem nextPhase {i x y c : Nat} (p : R.EqD x ((i:Int)+c+1))
    (h : y+R.s i+c = R.F x) : R.EqD y (((i+1:Nat):Int)+c+1) := by
  obtain ⟨m,e⟩ := p
  obtain ⟨r,f⟩ := R.sDiff x
  obtain ⟨q,g⟩ := R.sDiff i
  unfold F at h
  exact ⟨m+m+r-q,by rw [Int.mul_sub,Int.mul_add,Int.mul_add];omega⟩

theorem cycleOfWord {H U N : Nat} {flag : Bool} (le : H ≤ U) (h : R.Word H U N flag) : R.Cycle H U N flag := by
  intro c
  let f := fun i x => x ≤ H ∨ ∃ (l : Nat) (v : Nat → Nat), l ≤ i ∧ v l ≤ H ∧ R.Flow c l i v ∧
      (flag = true → R.Aligned c l i v) ∧ v i = x
  refine ⟨f,?_,?_,?_,?_⟩
  · intro i _ x hx
    exact .inl hx
  · intro i hi x hx
    rcases hx with s|hx
    · exact Nat.le_trans s (by omega)

    obtain ⟨l,v,hl,hv,tr,phase,rfl⟩ := hx
    exact (h c _ _ _ hl hi hv tr phase).1
  · intro x hx
    rcases hx with l|hx
    · exact l
    obtain ⟨l,v,hl,hv,tr,phase,rfl⟩ := hx
    exact (h c _ _ _ hl (by omega) hv tr phase).2 rfl
  intro i hi x hx eligible y step
  apply Or.inr
  have old : ∃ (l : Nat) (v : Nat → Nat), l ≤ i ∧ v l ≤ H ∧ R.Flow c l i v ∧
      (flag = true → R.Aligned c l i v) ∧ v i = x := by
    rcases hx with l|r
    · exact ⟨i,fun _ => x,by omega,l,fun _ _ _ => by omega,
        fun hf j hj hu => by
          rw [show j = i by omega]
          have t := eligible hf
          simpa using t,rfl⟩
    exact r
  obtain ⟨l,v,hl,hv,tr,phase,rfl⟩ := old
  let w := fun j => if j = i+1 then y else v j
  refine ⟨l,w,by omega,by unfold w;rw [if_neg (by omega : l ≠ i+1)];exact hv,?_,?_,by simp [w]⟩
  · intro j hj hu
    by_cases p : j = i
    · subst j
      simp [w]
      rw [Nat.add_zero] at step
      exact step
    unfold w
    rw [if_neg (by omega : j+1 ≠ i+1),if_neg (by omega : j ≠ i+1)]
    exact tr _ hj (by omega)
  intro hf j hj hu
  by_cases p : j = i+1
  · subst j
    rw [show w (i+1) = y by simp [w]]
    exact R.nextPhase (phase hf _ hl (by omega)) step
  unfold w
  rw [if_neg p]
  exact phase hf _ hj (by omega)

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Periodic
namespace ZeroCycle.Short.Radix
variable (R : Radix)

def Periodic (H U e c a p : Nat) (flag : Bool) :=
  ∃ f : Nat → Nat → Prop, ∀ i, a ≤ i →
    (∀ x ≤ H, f i x) ∧ (∀ x, f i x → x ≤ U) ∧ R.Advance f flag e c i ∧
      (i%R.b^p=0 → ∀ x, f i x → x ≤ H)

theorem periodic {H U p : Nat} {flag : Bool} (cy : R.Cycle H U (R.b^p) flag) (e c a : Nat)
    (ha : ∀ i, a ≤ i → e ≤ R.s (i/R.b^p)) : R.Periodic H U e c a p flag := by
  let N := R.b^p
  let f (i : Nat) := Classical.choose (cy (c+R.s (i/N)-e))
  have spec (i : Nat) := Classical.choose_spec (cy (c+R.s (i/N)-e))
  have np : 0 < N := R.pow_pos p
  refine ⟨fun i x => f i (i%N) x ∧ (i%N=0 → x ≤ H),?_⟩
  intro i hi
  have h := spec i
  have m := Nat.mod_lt i np
  refine ⟨fun x l => ⟨h.1 _ (Nat.le_of_lt m) _ l,fun _ => l⟩,
    fun x l => h.2.1 _ (Nat.le_of_lt m) _ l.1,?_,fun e x l => l.2 e⟩
  intro x hx el y eq
  have d := R.prefixSum (i/N) p (i%N) m
  change R.s (i/N*N+i%N)=_ at d
  rw [Nat.mul_comm,Nat.div_add_mod] at d
  have hc : e ≤ R.s (i/N) := ha i hi
  have ready : R.Eligible flag 0 (c+R.s (i/N)-e) (i%N) x := by
    intro hf
    obtain ⟨j,t⟩ := el hf
    obtain ⟨u,q⟩ := R.sDiff i
    obtain ⟨w,z⟩ := R.sDiff (i%N)
    exact ⟨j+w-u,by rw [Int.mul_sub,Int.mul_add];omega⟩
  have l := h.2.2.2 (i%N) m x hx.1 ready y (by omega)
  by_cases last : i%N+1 = N
  · rw [last] at l
    have := h.2.2.1 _ l
    exact ⟨(spec (i+1)).1 ((i+1)%N) (Nat.le_of_lt (Nat.mod_lt _ np)) _ this,fun _ => this⟩
  have dv : (i+1)/N = i/N := by
    have e1 := Nat.div_add_mod i N
    apply Nat.le_antisymm _ ((Nat.le_div_iff_mul_le np).mpr (by rw [Nat.mul_comm]; omega))
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul np).mpr
    rw [Nat.succ_mul,Nat.mul_comm (i/N)]
    omega
  have r : (i+1)%N = i%N+1 := by
    rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega : i%N+1 < N)]
  refine ⟨?_,fun e => by rw [r] at e; omega⟩
  dsimp only [f]
  rw [dv,r]
  exact l

theorem cycleOrbit {H U p : Nat} {flag : Bool} (cy : R.Cycle H U (R.b^p) flag) (e c a : Nat)
    (ha : ∀ i, a ≤ i → e ≤ R.s (i/R.b^p)) : R.Orbit H U e c a flag := by
  obtain ⟨f,hf⟩ := R.periodic cy e c a ha
  exact ⟨f,fun i h => ⟨(hf i h).1,(hf i h).2.1,(hf i h).2.2.1⟩⟩

theorem lateCycle {H U p : Nat} {flag : Bool} (cy : R.Cycle H U (R.b^p) flag) (c : Nat) :
    R.Orbit H U 1 c (R.b^p) flag := by
  apply R.cycleOrbit cy
  intro i hi
  exact R.s_pos _ ((Nat.le_div_iff_mul_le (R.pow_pos p)).mpr (by simpa using hi))

theorem starCycle : R.Cycle R.floor (2*R.B) (R.b^4) true := by
  exact R.cycleOfWord (by unfold floor;have := R.Hbounds;omega) R.smallWord

theorem Hcycle : R.Cycle R.H (2*R.B) (R.b^4) true := R.starCycle

theorem Hlate : R.LateAligned R.H (2*R.B) (R.b^4) := R.lateCycle R.Hcycle 0

theorem Hforward (c : Nat) : R.Orbit R.H (2*R.B) 0 c 0 true :=
  R.cycleOrbit R.Hcycle 0 c 0 (fun _ _ => Nat.zero_le _)

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Power
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem lowInclusive {x u : Nat} (hu : 1 ≤ u) (hx : x ≤ R.b^u) : R.s x ≤ R.D*u := by
  by_cases h : x = R.b^u
  · rw [h,R.powSum]
    exact Nat.mul_pos R.dPos hu
  exact R.lowDigits _ _ (by omega)

theorem closeCycle {H u j : Nat} (h : R.Fwd H (R.b^u)) (hu : 1 ≤ u)
    (hj : 2*u+1 ≤ j) : R.Cycle H (R.b^u) (R.b^j) true := by
  intro c
  obtain ⟨f,hf⟩ := h c
  let N := R.b^j
  refine ⟨fun i x => f i x ∧ x ≤ H+(N-i),?_,?_,?_,?_⟩
  · exact fun i _ x hx => ⟨(hf i (Nat.zero_le i)).1 x hx,by omega⟩
  · exact fun i _ x hx => (hf i (Nat.zero_le i)).2.1 x hx.1
  · intro x hx
    have := hx.2
    unfold N at *
    omega
  intro i e x hx el y eq
  have l := hf i (by omega)
  have d := l.2.1 x hx.1
  have t := l.2.2 x hx.1 el y eq
  refine ⟨t,?_⟩
  have a := (hf (i+1) (by omega)).2.1 _ t
  by_cases late : N-1-i ≤ R.b^u
  · have z := R.lowInclusive hu late
    have k := R.lowInclusive hu d
    have w := R.complement j i e
    have := hx.2
    have pos := R.dPos
    have p := Nat.mul_le_mul_left R.D hj
    rw [Nat.mul_succ,Nat.mul_left_comm R.D 2] at p
    unfold F N at *
    omega
  omega

theorem liftFwd (H P U a j : Nat) (ha : H+R.D*a*R.b^j < R.b^a)
    (hh : R.D*a ≤ P) (hq : U < R.b^a) (h : R.Cycle P U (R.b^j) true) :
    R.Fwd H (R.b^a+U) := by
  intro c
  obtain ⟨f,hf⟩ := R.lateCycle h c
  let N := R.b^j
  refine ⟨fun i x => if i < N then x ≤ H+R.D*a*i else x < R.b^a ∨ f i (x-R.b^a),?_⟩
  intro i _
  dsimp only
  change H+R.D*a*N < R.b^a at ha
  by_cases hi : i < N
  · have t := Nat.mul_le_mul_left (R.D*a) hi
    rw [Nat.mul_succ] at t
    refine ⟨?_,?_,?_⟩
    · intro x hx
      rw [if_pos hi];omega
    · intro x hx
      rw [if_pos hi] at hx
      omega
    intro x hx el y eq
    rw [if_pos hi] at hx
    have d := R.lowDigits a x (by omega)
    unfold F at eq
    split
    · rw [Nat.mul_succ]; omega
    exact Or.inl (by omega)
  have t := hf i (by omega)
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rw [if_neg hi];exact .inl (by omega)
  · intro x hx
    rw [if_neg hi] at hx
    rcases hx with l|r
    · omega
    have := t.2.1 _ r
    omega
  intro x hx el y eq
  rw [if_neg hi] at hx
  rw [if_neg (by omega : ¬i+1 < N)]
  by_cases sm : x < R.b^a
  · have := R.lowDigits a x sm
    apply Or.inr
    apply (hf (i+1) (by omega)).1
    unfold F at eq
    omega
  by_cases done : y < R.b^a
  · exact .inl done
  have r := hx.resolve_left sm
  have z := t.2.1 _ r
  have e := R.prefixSum 1 a (x-R.b^a) (by omega)
  rw [Nat.one_mul,R.small 1 R.nontriv,show R.b^a+(x-R.b^a) = x by omega] at e
  apply Or.inr
  apply t.2.2 _ r _ _ (by unfold F at *;omega)
  intro _
  obtain ⟨m,z⟩ := el rfl
  obtain ⟨n,u⟩ := R.powPhase a
  exact ⟨m-n,by rw [Int.mul_sub];omega⟩

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.FwdBounds
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem fwdMono {H U A C : Nat} (f : R.Fwd H U) (l : A ≤ H) (u : U ≤ C) :
    R.Fwd A C := by
  intro c
  obtain ⟨g,h⟩ := f c
  refine ⟨g,fun i hi => ?_⟩
  obtain ⟨p,q,d⟩ := h i hi
  exact ⟨fun x hx => p x (by omega), fun x hx => Nat.le_trans (q x hx) u, d⟩

theorem powStrict {i j : Nat} (h : i < j) : R.b^i < R.b^j := by
  have p := R.pow_mono h
  have t := Nat.mul_le_mul_left (R.b^i) R.large
  have := R.pow_pos i
  rw [Nat.pow_succ] at p
  omega

theorem double {i j : Nat} (h : i < j) : 2*R.b^i < R.b^j := by
  have p := R.pow_mono h
  have t := Nat.mul_le_mul_left (R.b^i) R.large
  have := R.pow_pos i
  rw [Nat.pow_succ] at p
  omega

theorem baseGrowth' : R.b^7+R.D*8*R.b^4 < R.b^8 := by
  have l : R.b^3+R.D*8 < R.b^4 := by
    have := R.squareLarge
    have := R.Blarge
    have := R.Llarge
    change R.B + _ < _
    omega
  have h := Nat.mul_lt_mul_of_pos_right l (R.pow_pos 4)
  rw [Nat.add_mul,← Nat.pow_add,← Nat.pow_add] at h
  exact h

theorem midFwd : R.Fwd (R.b^7) (R.b^9) := by
  have a : 2*R.B < R.b^8 := R.double (by decide : 3<8)
  have r := R.liftFwd _ _ _ _ _ R.baseGrowth' (by unfold floor H;have := R.base;omega)
    a R.starCycle
  exact R.fwdMono r (Nat.le_refl _) (by have := R.double (by decide : 8<9);omega)

theorem linearGrowth (n : Nat) (hn : 3 ≤ n) : 16*n+16 < R.b^n := by
  induction hn with
  | refl => change _ < R.B;have := R.Blarge;have := R.squareLarge;have := R.low;omega
  | @step n _ ih =>
    have := Nat.mul_le_mul_left (R.b^n) R.large
    rw [Nat.pow_succ];omega

theorem forward (p : Nat) (hp : 3 ≤ p) : R.Fwd (R.b^p) (R.b^(4*p)) := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases sm : p≤7
    · exact R.fwdMono R.midFwd (R.pow_mono sm) (R.pow_mono (by omega))
    let q := (p+4)/4
    let j := 3*p+1
    let a := 4*p-1
    have l : 1+R.D*a ≤ R.b^q := by
      by_cases e : q=3
      · rw [e]
        change _ ≤ R.B
        have := Nat.mul_le_mul_left R.D (by unfold a q at *;omega : a≤43)
        have := R.squareLarge
        have := R.Blarge
        by_cases low : R.D≤5
        · omega
        have g := Nat.mul_le_mul_right R.M (by have := R.base;omega : 7 ≤ R.b)
        rw [← R.Bmul] at g
        omega
      have aux := R.linearGrowth (q-1) (by unfold q at *;omega)
      have b1 := Nat.mul_le_mul_left R.D (by unfold a q at *; omega : a+1 ≤ R.b^(q-1))
      have b2 := Nat.mul_le_mul_right (R.b^(q-1)) (by have := R.base;omega : R.D ≤ R.b)
      rw [Nat.mul_comm R.b,← Nat.pow_succ,show (q-1).succ = q by unfold q;omega] at b2
      rw [Nat.mul_succ] at b1
      have := R.dPos
      omega
    have t : R.b^p+R.D*a*R.b^j < R.b^a := by
      have w := R.pow_mono (by unfold j;omega : p ≤ j)
      have z := Nat.mul_le_mul_right (R.b^j) l
      rw [Nat.add_mul,Nat.one_mul,← Nat.pow_add] at z
      have := R.powStrict (by unfold q j a;omega : q+j < a)
      omega
    have cyc := R.closeCycle (ih q (by unfold q;omega) (by unfold q;omega)) (by unfold q;omega)
      (by unfold q j;omega : 2*(4*q)+1 ≤ j)
    have u := R.powStrict (by unfold q a;omega : 4*q < a)
    have r := R.liftFwd _ _ _ _ _ t (by omega) u cyc
    exact R.fwdMono r (Nat.le_refl _) (by have := R.double (by unfold a;omega : a<4*p);omega)

theorem latePower (p : Nat) (hp : 3 ≤ p) :
    R.Late (R.b^p) (R.b^(4*p)) (R.b^(8*p+1)) :=
  R.lateCycle (R.closeCycle (R.forward p hp) (by omega) (by omega)) 0

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Reverse
namespace ZeroCycle.Short.Radix
variable (R : Radix)

def Rev (C : Int) (H U : Nat) (aligned : Bool) :=
  ∀ c : Int, c ≤ C → ∃ f : Nat → Nat, ∀ i,
    H ≤ f i ∧ f i ≤ U ∧ ∀ x ≤ f (i+1),
      (aligned = true → R.EqD x ((i:Int)-c-1)) →
      (R.F x:Int)+c ≤ (f i:Int)+R.s i

theorem revMono {C C' : Int} {H H' U U' : Nat} {flag : Bool} (r : R.Rev C H U flag)
    (c : C' ≤ C) (l : H' ≤ H) (u : U ≤ U') : R.Rev C' H' U' flag := by
  intro j hj
  obtain ⟨f,hf⟩ := r j (by omega)
  exact ⟨f,fun i => ⟨Nat.le_trans l (hf i).1,Nat.le_trans (hf i).2.1 u,(hf i).2.2⟩⟩

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Boost
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem splitDigit (i p : Nat) : R.s i = R.s (i/R.b^p)+R.s (i%R.b^p) := by
  have t := R.prefixSum (i/R.b^p) p (i%R.b^p) (Nat.mod_lt _ (R.pow_pos p))
  rw [Nat.mul_comm,Nat.div_add_mod] at t
  exact t

theorem splitPhase (i p : Nat) : R.EqD i ((R.s (i/R.b^p):Int)+↑(i%R.b^p)) := by
  have a := R.digitPhase i
  rw [R.splitDigit i p, Int.natCast_add] at a
  exact a.trans ((EqD.refl _).add (R.digitPhase _).symm)

theorem costMod {p i : Nat} (hi : R.b^p ≤ i) : 1+R.s (i%R.b^p) ≤ R.s i := by
  have a := R.s_pos (i/R.b^p) ((Nat.le_div_iff_mul_le (R.pow_pos p)).mpr (by simpa using hi))
  rw [R.splitDigit i p]
  omega

theorem resetCost {u j : Nat} {c : Int} (hu : 1 ≤ u)
    (h : 2*((R.D*u:Nat):Int)+c+1 ≤ (R.D*j:Nat))
    {i x : Nat} (q : x ≤ R.b^u) (l : R.b^j ≤ i) (r : R.b^j-1-i%R.b^j ≤ R.b^u) :
    (R.F x:Int)+c+1 ≤ x+R.s i := by
  have a := R.costMod l
  have e := R.complement j _ (Nat.mod_lt i (R.pow_pos j))
  have f := R.lowInclusive hu q
  have g := R.lowInclusive hu r
  unfold F
  omega

theorem boost {C : Int} {H u j v : Nat} {flag : Bool}
    (hu : 1 ≤ u) (hj : u ≤ j) (hv : j ≤ v) (h : 2*((R.D*u:Nat):Int)+C+1 ≤ (R.D*j:Nat))
    (size : R.D*v+C.toNat+2 < R.b^(v-j))
    (r : R.Rev (C-1) H (R.b^u) flag) : R.Rev C H (R.b^v) flag := by
  intro c hc
  let Q := R.b^u
  let N := R.b^j
  let L := R.D*v+C.toNat
  have pos : 0 < N := R.pow_pos j
  have fit := R.pow_mono hj
  have r' (a : Nat) := r (c-(a+1:Nat)) (by omega)
  let f (a : Nat) := Classical.choose (r' a)
  have hf (a i : Nat) := Classical.choose_spec (r' a) i
  let k := fun i => R.s (i/N)-1
  let w := fun t => Q+t+1-N
  let g := fun i => if i < N then Q+(N-i)*L else max (f (k i) (i%N)) (w (i%N))
  have m (i : Nat) : i%N < N := Nat.mod_lt _ pos
  have top (i : Nat) : g i ≤ Q+(N-i)*L := by
    have h := (hf (k i) (i%N)).2.1
    change f (k i) (i%N) ≤ Q at h
    have := m i
    unfold g w
    split <;> omega
  have bound (i : Nat) : g i ≤ R.b^v := by
    have d := Nat.mul_le_mul_left N (Nat.le_of_lt size)
    rw [show R.D*v+C.toNat+2 = L+2 by rfl,Nat.mul_add,Nat.mul_comm N L] at d
    have e : N*R.b^(v-j) = R.b^v := by unfold N;rw [← Nat.pow_add,Nat.add_sub_of_le hv]
    rw [e] at d
    have l := Nat.mul_le_mul_right L (Nat.sub_le N i)
    rw [Nat.mul_comm N L] at l
    have := top i
    change Q ≤ N at fit
    omega
  refine ⟨g,fun i => ⟨?_,bound i,?_⟩⟩
  · have a := hf (k i) (i%N)
    have t : H ≤ f (k i) (i%N) := a.1
    have y : H ≤ Q := Nat.le_trans a.1 a.2.1
    unfold g
    split <;> omega
  intro x hx ph
  by_cases early : i < N
  · have a := top (i+1)
    have l := R.lowInclusive (by omega : 1 ≤ v) (Nat.le_trans hx (bound _))
    unfold g
    rw [if_pos early,show N-i = N-(i+1)+1 by omega,Nat.succ_mul]
    unfold L F at *
    omega
  have xq : x ≤ Q := by
    have := top (i+1)
    rw [Nat.sub_eq_zero_of_le (by omega : N ≤ i+1),Nat.zero_mul] at this
    omega
  have small (t : Nat) (ht : i%N+t+1 = N) (xt : x ≤ w (i%N)+1) (l : t ≤ Q) :
      (R.F x:Int)+c ≤ (g i:Int)+R.s i := by
    have a := R.resetCost (c:= C) hu h xq (by omega : R.b^j ≤ i)
      (by change N-1-i%N ≤ Q;omega)
    unfold g
    rw [if_neg early]
    omega
  by_cases last : i%N+1 = N
  · have q : w (i%N) = Q := by unfold w;omega
    exact small 0 (by omega) (by omega) (Nat.zero_le _)
  have dv : (i+1)/N = i/N := by
    have e := Nat.div_add_mod i N
    have := m i
    apply Nat.le_antisymm _ ((Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm];omega))
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [Nat.succ_mul,Nat.mul_comm (i/N)]
    omega
  have rem : (i+1)%N = i%N+1 := by
    have := m i
    rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega : i%N+1 < N)]
  have a : k (i+1) = k i := by unfold k;rw [dv]
  unfold g at hx
  rw [if_neg (by omega : ¬i+1 < N),rem,a] at hx
  by_cases sm : x ≤ f (k i) (i%N+1)
  · have e := R.s_pos (i/N) ((Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.one_mul];omega))
    have d : k i+1 = R.s (i/N) := by unfold k;omega
    have ready : flag = true → R.EqD x (((i%N:Nat):Int)- (c-((k i+1:Nat):Int))-1) := by
      intro fl
      obtain ⟨n,w⟩ := ph fl
      obtain ⟨a,z⟩ := R.splitPhase i j
      change (i:Int)=(R.s (i/N):Int)+((i%N:Nat):Int)+R.D*a at z
      exact ⟨a+n,by rw [Int.mul_add];omega⟩
    have q := (hf (k i) (i%N)).2.2 _ sm ready
    change (R.F x:Int)+(c-((k i+1:Nat):Int)) ≤ (f (k i) (i%N):Int)+R.s (i%N) at q
    have eq := R.splitDigit i j
    change R.s i = R.s (i/N)+R.s (i%N) at eq
    unfold g
    rw [if_neg early]
    omega
  have := m i
  unfold w at hx
  apply small (N-1-i%N) (by omega) (by unfold w;omega)
  omega

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Initial
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem divProduct {K m : Nat} (h : 0 < m) :
    m*(K/m) ≤ K ∧ K < m*(K/m)+m := by
  have := Nat.div_add_mod K m
  have := Nat.mod_lt K h
  omega

theorem wordLength {K : Nat} (hk : 100*R.D ≤ K+1) :
    K+1 < R.W K ∧ R.b*R.W K ≤ R.U K ∧ R.startup ≤ R.W K := by
  have d := R.low
  have l := R.base
  have a := divProduct (K:= K) (by omega : 0<5*R.D)
  have g := divProduct (K:= K) (by omega : 0<2*R.D)
  let n := K/(5*R.D)
  have h : 19 ≤ n := (Nat.le_div_iff_mul_le (by omega : 0<5*R.D)).mpr (by omega)
  have eq : n+1 ≤ K/(2*R.D) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<2*R.D)).mpr
    change 5*R.D*n≤_ ∧ _ at a
    rw [Nat.mul_assoc] at a
    rw [Nat.succ_mul,Nat.mul_comm n,Nat.mul_assoc]
    omega
  have pow : R.W K*R.b ≤ R.U K := by
    unfold W U
    rw [← Nat.pow_succ]
    exact R.pow_mono eq
  have z := R.linearGrowth (n-1) (by omega)
  have p := Nat.mul_lt_mul_of_pos_left (show 5*(n+1)+2 < R.b^(n-1) by omega) R.pos
  rw [Nat.mul_comm R.b (R.b^(n-1)),← Nat.pow_succ,show (n-1).succ = n by omega] at p
  have q := Nat.mul_le_mul_right (5*(n+1)+2) (show R.D ≤ R.b by omega)
  change 5*R.D*n ≤ K ∧ K<5*R.D*n+5*R.D at a
  rw [Nat.mul_assoc 5 R.D] at a
  rw [Nat.mul_add,Nat.mul_left_comm R.D 5,Nat.mul_succ] at q
  have e : K+1 < R.W K := by change _ < R.b^n;omega
  rw [Nat.mul_comm] at pow
  have := R.exponentBound
  exact ⟨e,pow,by omega⟩

theorem initialStep {K e : Nat} (hk : 100*R.D ≤ K+1) (he : e≤1) (i n : Nat)
    (hi : R.U K-R.W K ≤ i) (hu : i < R.U K) (hn : n < R.W K)
    (y : Int) (hl : -(K/2:Nat)-(n:Int)-1 ≤ y) (hy : y≤(K:Int)+n+1) :
    -(K/2:Nat)-(n:Int) ≤ R.update K e i y ∧ R.update K e i y ≤ (K:Int)+n := by
  have w := R.wordLength hk
  have d := R.low
  have l := R.large
  have a := divProduct (K:= K) (by omega : 0<5*R.D)
  have g := divProduct (K:= K) (by omega : 0<2*R.D)
  rw [Nat.mul_assoc 5 R.D] at a
  rw [Nat.mul_assoc 2 R.D] at g
  have z := Nat.mul_le_mul_left (R.W K) l

  have x := R.lowDigits (K/(5*R.D)) (R.U K-1-i) (by change _ < R.W K;omega)
  have c := R.complement (K/(2*R.D)) i hu
  change R.s (R.U K-1-i)+_=_ at c
  have ci := R.lowInclusive (by apply (Nat.le_div_iff_mul_le (by omega : 0<2*R.D)).mpr;omega :
      1 ≤ K/(2*R.D)) (x:= i+e) (by change _ ≤ R.U K;omega)
  have y1 := R.lowDigits (K/(5*R.D)+1) y.toNat (by
    rw [Nat.pow_succ];change _ < R.W K*R.b;omega)
  have y2 := R.lowDigits (K/(5*R.D)+1) (-1-y).toNat (by
    rw [Nat.pow_succ];change _ < R.W K*R.b;omega)
  rw [Nat.mul_succ] at y1 y2
  unfold update
  split <;> omega

theorem initial {K e : Nat} (hk : 100*R.D ≤ K+1) (he : e≤1) {y : Nat → Int}
    (tr : R.Trace K e (R.U K) y) (hy : R.Within K (y (R.U K))) :
    -((K/2:Nat):Int) ≤ y (R.U K-R.W K) ∧ y (R.U K-R.W K) ≤ K := by
  have w := R.wordLength hk
  have l := Nat.le_mul_of_pos_left (R.W K) R.pos
  let t := R.U K-R.W K
  have aux (n : Nat) (hn : n ≤ R.W K)
      (hl : -((K/2:Nat):Int)-n ≤ y (t+n)) (hu : y (t+n)≤(K:Int)+n) :
      -((K/2:Nat):Int) ≤ y t ∧ y t ≤ K := by
    induction n with
    | zero => rw [Nat.add_zero] at *;omega
    | succ n ih =>
      have p := R.initialStep hk he (t+n) n (by unfold t;omega) (by unfold t;omega) hn
        (y (t+(n+1))) (by omega) (by omega)
      rw [← Nat.add_assoc,← tr (t+n) (by unfold t;omega)] at p
      exact ih (by omega) p.1 p.2
  unfold Within at hy
  have eq : t+R.W K = R.U K := by unfold t;omega
  exact aux (R.W K) (by omega) (by rw [eq];omega) (by rw [eq];omega)

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.GapCheck
namespace ZeroCycle.Short

def bias (d : Nat) := 2*B d+1
def gapLen (d : Nat) := (if d=5 then 2 else 4)*B d
def gapTarget (d : Nat) := if d=5 then 930 else (d*8+1)*((d+1)^2+2*(d+1))
def fx5 (b x : Nat) := x+x%b+ds b (x/b)
def upRound (d y i : Nat) := y+(i+d*(y+1)-y)%d

def lowerF (d b z : Nat) :=
  min (fx5 b z) (min (fx5 b (z+d)) (min (fx5 b (z+2*d))
    (min (fx5 b (z+3*d)) (fx5 b (z+4*d)))))

def nextGap (d i n : Nat) :=
  let b := d+1
  let W := bias d
  let z := upRound d (min (n-W) (b^5-8*d)) i
  let pos := W+d-1+lowerF d b z
  let neg := 2*B d+d*((if d=5 then 6 else 9)+1)-2-
    upper d b (2*B d-n) (d-1-i%d)
  (if W ≤ n then pos else min pos neg)-ds b i

def descend (d a : Nat) : Nat → Nat → Nat
  | 0,x => x
  | i+1,x => descend d a i (nextGap d (a+i) x)

def gapOK (d : Nat) := decide (bias d+gapTarget d ≤ descend d 0 (gapLen d) 0)
inductive Slice (d a n x y : Nat) : Prop where
  | check : descend d a n x = y → Slice d a n x y

theorem gapConcat {d a n m x y z : Nat}
    (l : Slice d a n y z) (r : Slice d (a+n) m x y) :
    Slice d a (n+m) x z := by
  obtain ⟨l⟩ := l
  obtain ⟨r⟩ := r
  constructor
  subst z y
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc,descend,ih,descend.eq_2 d (a+n),Nat.add_assoc]

theorem gapFinish {d n z : Nat} (s : Slice d 0 n 0 z)
    (h : gapLen d = n) (q : bias d+gapTarget d ≤ z) : gapOK d = true := by
  obtain ⟨e⟩ := s
  unfold gapOK
  rw [h,e]
  exact decide_eq_true q

end ZeroCycle.Short

-- ZeroCycle.Short.Gap2
namespace ZeroCycle.Short

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9_3872 : Slice 9 3872 128 0 1993 := .check (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9_3744 : Slice 9 3744 128 1993 1991 := .check (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9_3616 : Slice 9 3616 128 1991 2007 := .check (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9_3488 : Slice 9 3488 128 2007 1996 := .check (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9_3360 : Slice 9 3360 128 1996 2003 := .check (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9_3232 : Slice 9 3232 128 2003 2118 := .check (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9_3104 : Slice 9 3104 128 2118 3070 := .check (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9_2976 : Slice 9 2976 128 3070 3806 := .check (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9_2848 : Slice 9 2848 128 3806 3993 := .check (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9_2720 : Slice 9 2720 128 3993 4000 := .check (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9_2592 : Slice 9 2592 128 4000 4088 := .check (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9_2464 : Slice 9 2464 128 4088 4446 := .check (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9_2336 : Slice 9 2336 128 4446 5281 := .check (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9_2208 : Slice 9 2208 128 5281 6692 := .check (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9_2080 : Slice 9 2080 128 6692 8274 := .check (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9_1952 : Slice 9 1952 128 8274 10000 := .check (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9_1824 : Slice 9 1824 128 10000 11213 := .check (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9_1696 : Slice 9 1696 128 11213 11994 := .check (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9_1568 : Slice 9 1568 128 11994 12091 := .check (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9_1440 : Slice 9 1440 128 12091 12647 := .check (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9_1312 : Slice 9 1312 128 12647 13563 := .check (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9_1184 : Slice 9 1184 128 13563 15001 := .check (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9_1056 : Slice 9 1056 128 15001 16583 := .check (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9_928 : Slice 9 928 128 16583 18165 := .check (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9_800 : Slice 9 800 128 18165 19558 := .check (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9_672 : Slice 9 672 128 19558 21212 := .check (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9_544 : Slice 9 544 128 21212 22317 := .check (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9_416 : Slice 9 416 128 22317 23413 := .check (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9_288 : Slice 9 288 128 23413 25022 := .check (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9_160 : Slice 9 160 128 25022 26874 := .check (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9_32 : Slice 9 32 128 26874 29248 := .check (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9_0 : Slice 9 0 32 29248 30071 := .check (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem gap9 : gapOK 9 = true :=
  gapFinish (gapConcat (gapConcat (gapConcat (gapConcat (gapConcat gap9_0 gap9_32) (gapConcat gap9_160 gap9_288)) (gapConcat (gapConcat gap9_416 gap9_544) (gapConcat gap9_672 gap9_800))) (gapConcat (gapConcat (gapConcat gap9_928 gap9_1056) (gapConcat gap9_1184 gap9_1312)) (gapConcat (gapConcat gap9_1440 gap9_1568) (gapConcat gap9_1696 gap9_1824)))) (gapConcat (gapConcat (gapConcat (gapConcat gap9_1952 gap9_2080) (gapConcat gap9_2208 gap9_2336)) (gapConcat (gapConcat gap9_2464 gap9_2592) (gapConcat gap9_2720 gap9_2848))) (gapConcat (gapConcat (gapConcat gap9_2976 gap9_3104) (gapConcat gap9_3232 gap9_3360)) (gapConcat (gapConcat gap9_3488 gap9_3616) (gapConcat gap9_3744 gap9_3872))))) (by decide) (by decide)

end ZeroCycle.Short

-- ZeroCycle.Short.SeedCheck
namespace ZeroCycle.Short

def seedK (d : Nat) := d*(if d=5 then 5 else 6)-1

def tick (d i x : Nat) :=
  let A := 2*B d+2*d
  let p := if A ≤ x then x+ds (d+1) (x-A) else x+seedK d-ds (d+1) (A-1-x)
  if x≤3*B d ∧ ds (d+1) i ≤ p then p-ds (d+1) i else 4*B d

def walk (d t : Nat) : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => walk d t n (tick d (t+n) x)

def member (d mask t x : Nat) : Bool :=
  if mask=0 then decide (2*d ≤ x ∧ x≤2*B d+2*(d+1)^2+4*d)
  else decide (x%d = t%d) && (mask >>> (x/d))%2 == 1

def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && every p n

theorem everyOk {p : Nat → Bool} {n : Nat} (h : every p n = true) (x : Nat) (l : x < n) :
    p x = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [every,Bool.and_eq_true] at h
    by_cases e : x = n
    · rw [e];exact h.1
    exact ih h.2 (by omega)

def seedCheck (d t n src dst : Nat) :=
  every (fun i =>
    let x := d*i+(t+n)%d
    let y := walk d t n x
    !member d src (t+n) x || (decide (y≤3*B d) && member d dst t y))
    (3*B d/d+1)

namespace Radix
variable (R : Radix)

theorem B_eq : ZeroCycle.Short.B R.D = R.B := by unfold B ZeroCycle.Short.B;rw [R.base]

theorem tickOk (i x : Nat) (hi : i < R.B) (l : tick R.D i x≤3*R.B) :
    x≤3*R.B ∧ (tick R.D i x:Int)-(2*R.B+2*R.D) = R.update (R.param R.k₀) 0 i ((x:Int)-(2*R.B+2*R.D)) := by
  have size := R.Llarge
  have q := R.squareLarge
  have t := R.Blarge
  have d := R.low
  simp only [tick,R.B_eq,← R.base] at l ⊢
  rw [R.ds_eq i (by omega)] at l ⊢
  unfold update
  rw [Nat.add_zero]
  by_cases h : (2*R.B+2*R.D) ≤ x
  · rw [if_pos h] at l ⊢
    split at l
    next p =>
      rw [if_pos p,if_pos (by omega : 0≤(x:Int)-(2*R.B+2*R.D)),
        show ((x:Int)-(2*R.B+2*R.D)).toNat = x-(2*R.B+2*R.D) by omega]
      rw [R.ds_eq (x-(2*R.B+2*R.D)) (by omega)] at p ⊢
      omega
    omega
  rw [if_neg h] at l ⊢
  split at l
  next p =>
    rw [if_pos p,if_neg (by omega : ¬0≤(x:Int)-(2*R.B+2*R.D)),show (-1-((x:Int)-(2*R.B+2*R.D))).toNat=(2*R.B+2*R.D)-1-x by omega]
    rw [R.ds_eq ((2*R.B+2*R.D)-1-x) (by omega)] at p ⊢
    have e : seedK R.D = R.param R.k₀ := rfl
    have := R.lowDigits 4 ((2*R.B+2*R.D)-1-x) (by omega)
    have := Nat.mul_le_mul_left R.D R.k₀_bounds.1
    have := R.param_eq (by have := R.k₀_bounds;omega : 0 < R.k₀)
    omega
  omega

def SeedCert (v : Int) (t mask : Nat) := ∀ x≤3*R.B, x%R.D = t%R.D →
  member R.D mask t x = true → R.run (R.param R.k₀) 0 0 t ((x:Int)-(2*R.B+2*R.D)) = v

theorem walkOk {t n x : Nat} (h : t+n ≤ R.B) (l : walk R.D t n x≤3*R.B) :
    x≤3*R.B ∧ R.run (R.param R.k₀) 0 0 (t+n) ((x:Int)-(2*R.B+2*R.D))=
      R.run (R.param R.k₀) 0 0 t ((walk R.D t n x:Int)-(2*R.B+2*R.D)) := by
  induction n generalizing x with
  | zero => exact ⟨l,rfl⟩
  | succ n ih =>
    rw [walk] at l ⊢
    obtain ⟨g,s⟩ := ih (by omega) l
    obtain ⟨u,e⟩ := R.tickOk _ _ (by omega) g
    refine ⟨u,?_⟩
    rw [← Nat.add_assoc,run,Nat.zero_add,← e,s]

theorem seedStep (d t n src dst : Nat) (eq : R.D = d) (ok : seedCheck d t n src dst = true)
    (nz : dst≠0) (len : t+n ≤ R.B) {v : Int} (c : R.SeedCert v t dst) : R.SeedCert v (t+n) src := by
  subst d
  intro x hx he u
  rw [← R.B_eq] at hx
  have z := everyOk ok (x/R.D) (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le R.dPos).mpr (Nat.le_trans (Nat.div_mul_le_self x R.D) hx)))
  simp only [← he,Nat.div_add_mod,u,Bool.not_true,Bool.false_or,Bool.and_eq_true,
    decide_eq_true_eq,R.B_eq] at z
  rw [(R.walkOk len z.1).2]
  exact c _ z.1 (by
    have r := z.2
    simp [member,nz] at r
    exact r.1) z.2

theorem seedFinal (d t src z : Nat) (eq : R.D = d)
    (ok : every (fun i => let x := d*i+t%d; !member d src t x || x== z) (3*ZeroCycle.Short.B d/d+1) = true) :
    R.SeedCert (R.run (R.param R.k₀) 0 0 t ((z:Int)-(2*R.B+2*R.D))) t src := by
  subst d
  intro x hx he u
  rw [← R.B_eq] at hx
  have a := everyOk ok (x/R.D) (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le R.dPos).mpr
    (Nat.le_trans (Nat.div_mul_le_self x R.D) hx)))
  simp only [← he,Nat.div_add_mod,u,Bool.not_true,Bool.false_or,beq_iff_eq] at a
  rw [a]

def Seed := ∃ v, R.SeedCert v R.B 0
end Radix
end ZeroCycle.Short

-- ZeroCycle.Short.GapBound
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem fx5_eq (x : Nat) (h : x < R.b^5) : fx5 R.b x = R.F x := by
  have t := R.ds_eq (x/R.b) ((Nat.div_lt_iff_lt_mul R.pos).mpr (by rwa [Nat.pow_succ] at h))
  unfold fx5 F
  rw [R.s_div x,t]
  omega

theorem lowerF_ok {x y i : Nat} (p : R.EqD x i) (l : y ≤ x) (u : y ≤ R.b^5-8*R.D) :
    lowerF R.D R.b (upRound R.D y i) ≤ R.F x := by
  let m := i+R.D*(y+1)-y
  let z := upRound R.D y i
  have e : z = y+m%R.D := rfl
  have t := Nat.mod_lt m R.dPos
  have sz := R.squareLarge
  have := R.Blarge
  have := R.Llarge
  have := R.pow_mono (by decide : 4≤5)
  have h : z+4*R.D < R.b^5 := by omega
  have a : R.EqD z i := by
    have := Nat.le_mul_of_pos_left (y+1) R.dPos
    have w := Nat.div_add_mod m R.D
    have r : m+y = i+R.D*(y+1) := by unfold m;omega
    exact ⟨((y+1:Nat):Int)-(m/R.D:Nat),by rw [Int.mul_sub,← Int.natCast_mul,← Int.natCast_mul];omega⟩
  have f := p.trans a.symm
  have zx : z ≤ x := by
    by_cases q : x < z
    · have := f.symm.step (by omega);omega
    omega
  change lowerF R.D R.b z≤_
  unfold lowerF
  rw [R.fx5_eq _ (by omega),R.fx5_eq _ (by omega),R.fx5_eq _ (by omega),
      R.fx5_eq _ (by omega),R.fx5_eq _ (by omega)]
  have d : x = z ∨ x = z+R.D ∨ x = z+2*R.D ∨ x = z+3*R.D ∨ x = z+4*R.D ∨ z+5*R.D ≤ x := by
    obtain ⟨n,g⟩ := f
    have := R.dPos
    by_cases sm : n≤0
    · have := Int.mul_le_mul_of_nonneg_left sm (by omega : 0≤(R.D:Int));rw [Int.mul_zero] at this;omega
    by_cases big : 5 ≤ n
    · have := Int.mul_le_mul_of_nonneg_left big (by omega : 0≤(R.D:Int));omega
    rcases (show n=1 ∨ n=2 ∨ n=3 ∨ n=4 by omega) with q|q|q|q <;> rw [q] at g <;> omega
  rcases d with q|q|q|q|q|q
  · rw [q];omega
  · rw [q];omega
  · rw [q];omega
  · rw [q];omega
  · rw [q];omega
  have := R.lowDigits 5 z (by omega)
  unfold F
  omega

def span := (if R.D=5 then 2 else 4)*R.B

structure Rising (y : Nat → Int) : Prop where
  low : ∀ i ≤ R.span, -2*(R.B:Int)-1 ≤ y i
  phase : ∀ i < R.span, R.EqD (y (i+1)) i
  negative : ∀ i < R.span, y (i+1)<0 →
    y (i+1)+(R.D*(R.p₀+1):Nat)-2-R.s (-1-y (i+1)).toNat ≤ y i+R.s i
  positive : ∀ i < R.span, 0 ≤ y (i+1) →
    y (i+1)+R.D-1+R.s (y (i+1)).toNat ≤ y i+R.s i

theorem limitPos {W D' t r i n a : Nat} {y z : Int} (w : 0 < W) (p : 0 ≤ y)
    (f : r ≤ y.toNat+t) (l : y+D'-1+t ≤ z+i) (h : 0 ≤ z+W) :
    (↑((if W ≤ n then W+D'-1+r else min (W+D'-1+r) a)-i):Int) ≤ z+W := by
  split <;> omega

theorem limitNeg {W B' K t r i n a : Nat} {y z : Int} (p : y<0)
    (f : (-1-y).toNat+t ≤ r) (l : y+K-2-t ≤ z+i) (h : 0 ≤ z+W) (w : W = B'+1)
    (s : n < W) :
    (↑((if W ≤ n then a else min a (B'+K-2-r))-i):Int) ≤ z+W := by
  rw [if_neg (by omega : ¬W ≤ n)]
  omega

set_option maxRecDepth 8192 in
theorem nextGap_ok {v : Nat → Int} (r : R.Rising v) {i n : Nat}
    (hi : i < R.span) (hn : (n:Int) ≤ v (i+1)+bias R.D) :
    (nextGap R.D i n:Int) ≤ v i+bias R.D := by
  have ph := r.phase _ hi
  have := R.low
  have := R.Blarge
  have := R.Llarge
  have := R.squareLarge
  have w : bias R.D=2*R.B+1 := by rw [bias,R.B_eq]
  have span : R.span≤4*R.B := by unfold span;split <;> omega
  have l := r.low i (by omega)
  unfold nextGap
  dsimp only
  rw [← R.base,R.ds_eq _ (by omega),R.B_eq]
  by_cases pos : 0 ≤ v (i+1)
  · have g := r.positive _ hi pos
    rw [show v (i+1)=((v (i+1)).toNat:Int) by omega] at ph
    have t := R.lowerF_ok ph (Nat.le_trans (Nat.min_le_left (n-bias R.D) (R.b^5-8*R.D)) (by omega)) (Nat.min_le_right _ _)
    unfold F at t
    exact limitPos (by omega) pos t g (by omega)
  have t := r.negative _ hi (by omega)
  have d := r.low (i+1) hi
  have p : R.EqD (-1-v (i+1)).toNat (R.D-1-i%R.D:Nat) := by
    obtain ⟨a,h⟩ := ph
    obtain ⟨m,k⟩ := R.divPhase i
    have := Nat.mod_lt i R.dPos
    exact ⟨-a-m-1,by rw [Int.mul_sub,Int.mul_sub,Int.mul_neg,Int.mul_one];omega⟩
  have e := R.upper_ok p (by omega : (-1-v (i+1)).toNat≤2*R.B-n) (by omega)
  unfold F at e
  exact limitNeg (by omega : v (i+1)<0) e t (by omega) w (by omega)
end ZeroCycle.Short.Radix

-- ZeroCycle.Short.TerminalGap
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem gapChecked : gapOK R.D = true := by
  rw [R.decimal]; exact gap9

theorem terminalGap {y : Nat → Int} (r : R.Rising y) : (R.Δ:Int) ≤ y 0 := by
  have a := of_decide_eq_true R.gapChecked
  have aux (j n : Nat) (hi : j ≤ R.span) (hn : (n:Int) ≤ y j+bias R.D) :
      (descend R.D 0 j n:Int) ≤ y 0+bias R.D := by
    induction j generalizing n with
    | zero => exact hn
    | succ j ih =>
      rw [descend,Nat.zero_add]
      exact ih _ (by omega) (R.nextGap_ok r hi hn)
  have g := aux R.span 0 (by omega) (by
    have := r.low _ (Nat.le_refl _)
    rw [bias,R.B_eq]
    omega)
  have e : gapLen R.D = R.span := by unfold gapLen span;rw [R.B_eq]
  have w : gapTarget R.D = R.Δ := by
    unfold gapTarget Δ p₀ M
    rw [← R.base]
    split <;> rfl
  rw [e,w] at a
  omega

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.CapLate
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem lateWeaken {H U N : Nat} (h : R.Late H U N) : R.LateAligned H U N := by
  exact h

theorem delayBound (k p j : Nat) (h : R.D*(k+1)+1 ≤ R.b^p)
    (e : p+1+j ≤ k-1) : 2*(R.D*(k+1)+1)*R.b^j ≤ R.b^(k-1) := by
  have a := Nat.mul_le_mul_left 2 h
  have d := R.double (by omega : p < p+1)
  have t := Nat.mul_le_mul_right (R.b^j) (show 2*(R.D*(k+1)+1) ≤ R.b^(p+1) by omega)
  rw [← Nat.pow_add] at t
  exact Nat.le_trans t (R.pow_mono e)

theorem capLate (k : Nat) (hk : 28 ≤ k) :
    ∃ H U J, R.LateAligned H U J ∧ R.D*(k+1) ≤ H ∧ 2*U ≤ R.b^k ∧
      2*(R.D*(k+1)+1)*J ≤ R.b^(k-1) ∧ J < R.b^k := by
  by_cases mid : k≤45
  · have z := R.closeCycle R.midFwd (by decide) (by decide : 2*9+1≤19)
    have v := R.lateCycle z 0
    have a : R.D*(k+1)+1 ≤ R.b^7 := by
      have l := Nat.mul_le_mul_left R.D (by omega : k+1≤46)
      have := R.pow_mono (by decide : 4≤7)
      have := R.Llarge
      have := R.Blarge
      have := R.squareLarge
      omega
    exact ⟨_,_,_,v,by omega,Nat.le_of_lt (R.double (by omega)),R.delayBound k 7 19 a (by omega),
      R.powStrict (by omega)⟩
  let p := 4+(k-46)/16
  have l := R.linearGrowth (p-1) (by unfold p;omega)
  have a : R.D*(k+1)+1 ≤ R.b^p := by
    have e := Nat.mul_le_mul_left R.D (by unfold p at *;omega : k+2 ≤ R.b^(p-1))
    rw [show k+2 = k+1+1 by omega,Nat.mul_succ] at e
    have t := Nat.mul_le_mul_right (R.b^(p-1)) (by have := R.base;omega : R.D ≤ R.b)
    rw [Nat.mul_comm R.b (R.b^(p-1)),← Nat.pow_succ,show (p-1).succ = p by unfold p;omega] at t
    have := R.low
    omega
  exact ⟨_,_,_,R.lateWeaken (R.latePower p (by unfold p;omega)),by omega,
    Nat.le_of_lt (R.double (by unfold p;omega)),R.delayBound _ _ _ a (by unfold p;omega),
    R.powStrict (by unfold p;omega)⟩

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Strict
namespace ZeroCycle.Short.Radix
variable (R : Radix)

structure Lag (k : Nat) (y : Nat → Int) : Prop where
  below : ∀ i ≤ R.b^k, y i < i
  inside : ∀ i < R.b^k, 0 ≤ y i → y (i+1)+R.s i=(R.F (y i).toNat:Int)+1
  enter : ∀ i < R.b^k, y i<0 → y (i+1)+R.s i≤((R.D*k:Nat):Int)-1
  aligned : ∀ i ≤ R.b^k, 0 ≤ y i → R.EqD (y i) i

theorem lagUpper {k : Nat} {y : Nat → Int} (h : R.Lag k y) (i : Nat) (hi : i < R.b^k) :
    y (i+1)+R.s i ≤ max (((R.D*k:Nat):Int)-1) ((R.F (y i).toNat:Int)+1) := by
  by_cases p : 0 ≤ y i
  · have := h.inside i hi p;omega
  have := h.enter i hi (by omega);omega

theorem digitUnder {k d x : Nat} (hd : d ≤ R.b) (hx : x < d*R.b^k) :
    R.s x ≤ R.D*k+d-1 := by
  have a := R.splitDigit x k
  have q : x/R.b^k < d := (Nat.div_lt_iff_lt_mul (R.pow_pos _)).mpr hx
  have c := R.lowDigits k (x%R.b^k) (Nat.mod_lt _ (R.pow_pos _))
  rw [R.small (x/R.b^k) (by omega)] at a
  omega

theorem lagBase {k : Nat} {y : Nat → Int} (l : 5 ≤ k) (u : k≤28) (h : R.Lag k y) : y (R.b^k) ≤ 2*R.B := by
  let v := fun i => (y i).toNat
  have hH : R.D*k ≤ R.H := by unfold H;have := Nat.mul_le_mul_left R.D u;omega
  have e := R.pow_mono (by omega : 4 ≤ k)
  have aux (i : Nat) (hi : i ≤ R.b^4) (pos : 0 ≤ y i) :
      ∃ l ≤ i, v l ≤ R.H ∧ R.Diagonal l i v ∧ R.InPhase l i v ∧ ∀ j, l ≤ j → j ≤ i → v j < j := by
    have base (j : Nat) (hj : j ≤ R.b^4) (hn : 0 ≤ y j) :
        R.EqD (v j) j ∧ v j < j := by
      have t := h.aligned j (by omega) hn
      have u := h.below j (by omega)
      unfold v
      rw [show ((y j).toNat:Int) = y j by omega]
      exact ⟨t,by omega⟩
    induction i with
    | zero => have := h.below 0 (by omega);omega
    | succ i ih =>
      obtain ⟨p,l⟩ := base _ hi pos
      by_cases neg : y i<0
      · have w := h.enter i (by omega) neg
        refine ⟨i+1,by omega,by unfold v;omega,fun j a b' => by omega,?_,?_⟩
        · intro j a c;rw [show j = i+1 by omega];exact p
        intro j a c;rw [show j = i+1 by omega];exact l
      obtain ⟨j,u,a,g,s,d⟩ := ih (by omega) (by omega)
      refine ⟨j,by omega,a,?_,?_,?_⟩
      · intro t ht ht'
        by_cases z : t = i
        · subst t
          have w := h.inside i (by omega) (by omega)
          unfold v;omega
        exact g _ ht (by omega)
      · intro t ht ht'
        by_cases z : t = i+1
        · subst t;exact p
        exact s _ ht (by omega)
      intro t ht ht'
      by_cases z : t = i+1
      · subst t;exact l
      exact d _ ht (by omega)
  obtain ⟨f,hf⟩ := R.Hlate
  have run (i : Nat) (hi : R.b^4 ≤ i) (hu : i ≤ R.b^k) : f i (v i) := by
    induction hi with
    | refl =>
      apply (hf _ (by omega)).1
      by_cases pos : 0 ≤ y (R.b^4)
      · obtain ⟨i,l,a,g,s,d⟩ := aux _ (by omega) pos
        exact (R.lagWord g s a (Or.inl d) l (by omega)).2 rfl
      unfold v;omega
    | @step i hi ih =>
      change R.b^4 ≤ i at hi
      change f (i+1) (v (i+1))
      by_cases neg : y i<0
      · have := h.enter i hu neg
        apply (hf _ (by omega)).1
        unfold v;omega
      by_cases ex : y (i+1)<0
      · apply (hf _ (by omega)).1;unfold v;omega
      apply (hf i hi).2.2 _ (ih (by omega))
      · intro _
        have p := h.aligned i (by omega) (by omega)
        unfold v
        rw [show ((y i).toNat:Int) = y i by omega,show (i:Int)+↑(0:Nat)+1-↑(1:Nat) = i by omega]
        exact p
      have := h.inside i hu (by omega)
      unfold v
      omega
  have t := (hf _ e).2.1 _ (run _ e (by omega))
  unfold v at t
  omega

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.LagShift
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem prefixPower (k : Nat) :
    R.b^(k+1) = R.D*R.b^k+R.b^k := by
  rw [Nat.pow_succ,Nat.mul_comm]
  conv => lhs;arg 1;rw [R.base]
  rw [Nat.succ_mul]

theorem subLag {k d : Nat} {y : Nat → Int} (hk : 3 ≤ k) (hd : 1 ≤ d) (hd' : d ≤ R.D)
    (h : R.Lag (k+1) y) : R.Lag k (fun i => y (d*R.b^k+i)-(d*R.b^k:Nat)) := by
  let P := d*R.b^k
  have big : R.B ≤ R.b^k := R.pow_mono hk
  have l := R.squareLarge
  have m := R.Blarge
  have pos := R.low
  have z := R.base
  have a : R.b^k ≤ P := Nat.le_mul_of_pos_left _ hd
  have e : P+R.b^k ≤ R.b^(k+1) := by
    rw [R.prefixPower]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hd') _
  have cost (i : Nat) (hi : i < R.b^k) : R.s (P+i) = d+R.s i := by
    unfold P
    rw [R.prefixSum d k i hi,R.small d (by omega)]
  change R.Lag k (fun i => y (P+i)-P)
  constructor
  · intro i hi
    have := h.below (P+i) (by omega)
    omega
  · intro i hi lo
    have u := h.below (P+i) (by omega)
    have t := h.inside (P+i) (by omega) (by omega)
    let x := (y (P+i)-P).toNat
    have q := cost x (by unfold x;omega)
    rw [show P+x=(y (P+i)).toNat by unfold x;omega] at q
    rw [cost _ hi] at t
    rw [← Nat.add_assoc]
    unfold F x at *
    omega
  · intro i hi lo
    rw [← Nat.add_assoc]
    have t := R.lagUpper h (P+i) (by omega)
    have q := R.digitUnder (d:= d) (k:= k) (x:=(y (P+i)).toNat) (by omega)
      (by change _ < P;omega)
    rw [cost _ hi,Nat.mul_succ] at t
    unfold F at t
    omega
  intro i hi lo
  obtain ⟨n,t⟩ := h.aligned (P+i) (by omega) (by omega)
  exact ⟨n,by omega⟩

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Cap
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem lagHigh {k : Nat} (hk : 28 ≤ k) {y : Nat → Int} (h : R.Lag k y) :
    2*y (R.b^k)+((R.b^(k-1):Nat):Int) ≤ 2*((R.b^k:Nat):Int) := by
  induction hk generalizing y with
  | refl =>
    have t := R.lagBase (by decide) (by decide) h
    have e : 2*R.B < R.b^27 := R.double (by decide : 3<27)
    have := R.double (by decide : 27<28)
    change 2*y (R.b^28)+((R.b^27:Nat):Int) ≤ _
    omega
  | @step k hk ih =>
    change 28 ≤ k at hk
    change R.Lag (k+1) y at h
    let N := R.b^k
    let C := R.D*N
    let L := R.D*(k+1)+1
    have eq : R.b^(k+1) = C+N := R.prefixPower k
    have d := R.low
    have l := R.base
    have cn : N ≤ C := Nat.le_mul_of_pos_left _ R.dPos
    have np : 0 < N := R.pow_pos _
    have gap : R.b^(k-1) ≤ N := R.pow_mono (by omega)
    obtain ⟨H,U,J,⟨f,hf⟩,hh,hu,hj,hl⟩ := R.capLate k hk
    rw [Nat.mul_assoc] at hj
    change 2*U ≤ N at hu
    change J < N at hl
    have start : 2*y C+((R.b^(k-1):Nat):Int) ≤ 2*(C:Int) := by
      have sub := R.subLag (d:= R.D-1) (by omega) (by omega) (by omega) h
      have t := ih sub
      have q : (R.D-1)*R.b^k+R.b^k = C := by rw [← Nat.succ_mul,show (R.D-1).succ = R.D by omega]
      change 2*(y ((R.D-1)*R.b^k+R.b^k)-((R.D-1)*R.b^k:Nat))+_ ≤ _ at t
      rw [q] at t
      unfold N at *
      omega
    have early (i : Nat) (hi : i ≤ J) :
        2*y (C+i)+((R.b^(k-1):Nat):Int) ≤ 2*(C:Int)+2*((L*i:Nat):Int) := by
      induction i with
      | zero => rw [Nat.add_zero,Nat.mul_zero];omega
      | succ i ih' =>
        have t := R.lagUpper h (C+i) (by omega)
        have u := h.below (C+i) (by omega)
        have q := R.lowDigits (k+1) (y (C+i)).toNat (by omega)
        have w := ih' (by omega)
        rw [← Nat.add_assoc,Nat.mul_succ]
        unfold F at t
        unfold L at *
        omega
    let z := fun i => (y (C+i)-C).toNat
    have late (j : Nat) (hj' : J ≤ j) (hj'' : j ≤ N) : f j (z j) := by
      induction hj' with
      | refl =>
        have t := early J (by omega)
        apply (hf J (by omega)).1
        unfold z L at *
        omega
      | @step i hi ih' =>
        change J ≤ i at hi
        change f (i+1) (z (i+1))
        have t := ih' (by omega)
        have a := hf i hi
        have r := hf (i+1) (by omega)
        have u := a.2.1 _ t
        have m := R.lagUpper h (C+i) (by omega)
        have cost : R.s (C+i) = R.D+R.s i := by
          unfold C N
          rw [R.prefixSum R.D k i hj'',R.small R.D (by omega)]
        by_cases sm : y (C+i) < C
        · have w := h.below (C+i) (by omega)
          have p := R.lowDigits (k+1) (y (C+i)).toNat (by omega)
          apply r.1
          unfold z
          rw [← Nat.add_assoc]
          unfold F at m
          omega
        by_cases stop : y (C+i+1) < C
        · apply r.1
          unfold z
          rw [← Nat.add_assoc]
          omega
        have e := h.inside (C+i) (by omega) (by omega)
        have q := R.prefixSum R.D k (z i) (by change _ < N;omega)
        change R.s (C+z i)=_ at q
        rw [show C+z i=(y (C+i)).toNat by unfold z;omega,R.small R.D (by omega)] at q
        apply a.2.2 _ t
        · intro _
          obtain ⟨m,p⟩ := h.aligned (C+i) (by omega) (by omega)
          exact ⟨m,by unfold z;omega⟩
        unfold z
        rw [← Nat.add_assoc]
        unfold F z at *
        omega
    have e := late N (by omega) (by omega)
    have t := (hf N (by omega)).2.1 _ e
    unfold z at t
    rw [eq,show k.succ-1 = k by omega]
    change 2*y (C+N)+(N:Int)≤_
    omega

theorem lagCap {k : Nat} (hk : 5 ≤ k) {y : Nat → Int} (h : R.Lag k y) :
    2*y (R.b^k)+((R.b^(k-1):Nat):Int) ≤ 2*((R.b^k:Nat):Int) := by
  by_cases u : k≤28
  · have := R.lagBase hk u h
    have := R.double (by omega : 3 < k-1)
    have := R.double (by omega : k-1 < k)
    unfold B at *
    omega
  exact R.lagHigh (by omega) h

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Long
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem exactMod {i j : Nat} (h : i ≤ j) : R.b^j%R.b^i=0 := by
  have e : R.b^j = R.b^i*R.b^(j-i) := by rw [← Nat.pow_add,Nat.add_sub_of_le h]
  rw [e,Nat.mul_mod_right]

theorem longFlow {H U p n l t c : Nat} {v : Nat → Nat} {flag : Bool}
    (cy : R.Cycle H U (R.b^p) flag)
    (h : R.Flow c l t v) (align : flag = true → R.Aligned c l t v)
    (init : v l ≤ H) (lt : l ≤ t) (hn : p ≤ n) :
    v t ≤ U ∧ (t = R.b^n → v t ≤ H) := by
  obtain ⟨f,hf⟩ := R.periodic cy 0 c 0 (fun _ _ => Nat.zero_le _)
  have run (i : Nat) (hi : l ≤ i) (u : i ≤ t) : f i (v i) := by
    induction hi with
    | refl => exact (hf _ (Nat.zero_le _)).1 _ init
    | @step i hi ih =>
      apply (hf i (Nat.zero_le _)).2.2.1 _ (ih (by omega))
      · intro e
        simpa using align e i hi (Nat.le_of_lt u)
      exact h _ hi u
  have a := run t lt (by omega)
  have d := hf t (by omega)
  exact ⟨d.2.1 _ a,fun e => d.2.2.2 (by rw [e];exact R.exactMod hn) _ a⟩

theorem longLag {n l t : Nat} {v : Nat → Nat}
    (h : R.Diagonal l t v) (al : R.InPhase l t v)
    (init : v l ≤ R.H) (kind : (∀ i, l ≤ i → i ≤ t → v i < i) ∨ (R.cutoff ≤ l ∧ v l ≤ R.D*R.p₀))
    (lt : l ≤ t) (hn : 4 ≤ n) :
    v t≤2*R.B ∧ (t = R.b^n → v t ≤ R.H) := by
  by_cases early : t < R.b^4
  · have := R.lagWord h al init kind lt (Nat.le_of_lt early)
    have := R.pow_mono hn
    omega
  obtain ⟨f,hf⟩ := R.periodic R.Hcycle 1 0 (R.b^4) (by
    intro i hi
    exact R.s_pos _ ((Nat.le_div_iff_mul_le (R.pow_pos _)).mpr (by simpa using hi)))
  let j := max l (R.b^4)
  have j0 : R.b^4 ≤ j := Nat.le_max_right _ _
  have j1 : l ≤ j := Nat.le_max_left _ _
  have start : v j ≤ R.H := by
    by_cases e : R.b^4 ≤ l
    · rwa [show j = l by unfold j;omega]
    rw [show j = R.b^4 by unfold j;omega]
    exact (R.lagWord (l:= l) (t:= R.b^4) (v:= v) (fun i h1 h2 => h i h1 (by omega))
      (fun i h1 h2 => al i h1 (by omega)) init
      (kind.imp_left (fun p i a d => p _ a (by omega))) (by omega) (by omega)).2 rfl
  have run (i : Nat) (hi : j ≤ i) (u : i ≤ t) : f i (v i) := by
    induction hi with
    | refl => exact (hf _ j0).1 _ start
    | @step i hi ih =>
      change j ≤ i at hi
      apply (hf i (by omega)).2.2.1 _ (ih (by omega))
      · intro _
        simpa using al i (by omega) (Nat.le_of_lt u)
      exact h i (by omega) u
  have a := run t (by unfold j;omega) (by omega)
  have d := hf t (by omega)
  exact ⟨d.2.1 _ a,fun e => d.2.2.2 (by rw [e];exact R.exactMod hn) _ a⟩

theorem latest (P : Nat → Prop) {l t : Nat} (lt : l ≤ t) (e : P t) :
    ∃ i, l ≤ i ∧ i ≤ t ∧ (i = l ∨ ¬P (i-1)) ∧ ∀ j, i ≤ j → j ≤ t → P j := by
  classical
  induction lt with
  | refl =>
    exact ⟨_,Nat.le_refl _,Nat.le_refl _,Or.inl rfl,fun j l u => by rw [show j=_ by exact Nat.le_antisymm u l]; exact e⟩
  | @step t h ih =>
    by_cases a : P t
    · obtain ⟨i,u,v,g,f⟩ := ih a
      refine ⟨i,u,by omega,g,?_⟩
      intro j hj u
      by_cases q : j = t+1
      · subst j; exact e
      exact f j hj (by omega)
    exact ⟨t+1,by change l ≤ t at h;omega,Nat.le_refl _,Or.inr (by simpa),fun j l u => by
      rw [show j=_ by exact Nat.le_antisymm u l];exact e⟩

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.TrapStart
namespace ZeroCycle.Short.Radix
variable (R : Radix)

def trapH := 3*(R.b^R.k₀-1)

theorem pBound : 6 ≤ R.p₀ ∧ R.p₀≤9 ∧ R.k₀+1 ≤ R.p₀ := by
  unfold p₀ k₀;split <;> omega

theorem gapSize :
    R.trapH+R.b^5 < R.P ∧ R.Δ+2*R.B ≤ R.b^5 ∧ R.trapH+(R.D*R.p₀+1)*R.span+R.Δ < R.P := by
  have l := R.low
  have u := R.maxD
  unfold trapH P Δ span M B k₀ p₀
  rw [R.base]
  rcases (show R.D=5 ∨ R.D=6 ∨ R.D=7 ∨ R.D=8 ∨ R.D=9 ∨ R.D=10 ∨ R.D=11 ∨ R.D=12 ∨ R.D=13 ∨ R.D=14 ∨ R.D=15 by omega) with
    e|e|e|e|e|e|e|e|e|e|e <;> rw [e] <;> decide +kernel

theorem shortGrowth {v : Nat → Nat} {l t : Nat} (lt : l ≤ t)
    (h : R.Diagonal l t v) (init : v l ≤ R.trapH)
    (span : t-l ≤ R.span) : v t+R.Δ ≤ R.P := by
  have budget := R.gapSize.2.2
  have aux (j : Nat) (u : l ≤ j) (w : j ≤ t) :
      v j ≤ R.trapH+(R.D*R.p₀+1)*(j-l) := by
    induction u with
    | refl => exact Nat.le_trans init (Nat.le_add_right _ _)
    | @step i hi ih =>
      change l ≤ i at hi
      have a := ih (by omega)
      have p := Nat.mul_lt_mul_of_pos_left (by omega : i-l < R.span)
        (by omega : 0 < R.D*R.p₀+1)
      have bnd := R.lowDigits R.p₀ (v i) (by change _ < R.P;omega)
      have e := h i hi w
      unfold F at e
      rw [show i.succ-l = i-l+1 by omega,Nat.mul_succ,Nat.succ_eq_add_one]
      omega
  have := aux t lt (by omega)
  have := Nat.mul_le_mul_left (R.D*R.p₀+1) span
  omega

theorem subTrap {A l : Nat} {v : Nat → Nat} (e : A+R.b^5 = R.P) (low : v l < A)
    (h : R.Diagonal l R.P v) (phase : R.InPhase l R.P v) (p : 6 ≤ R.p₀)
    (lag : ∀ i, l ≤ i → i ≤ R.P → v i < i)
    (cost : ∀ i < R.b^5, R.s (A+i) = R.D*(R.p₀-5)+R.s i) :
    R.Lag 5 (fun i => if l ≤ A+i then (v (A+i):Int)-A else -1) := by
  have pos := R.pow_pos 5
  let N := R.b^5
  let y := fun i => if l ≤ A+i then (v (A+i):Int)-A else -1
  have z : R.Lag 5 y := by
    constructor
    · intro i hi
      change i ≤ N at hi
      unfold y
      split
      · have := lag (A+i) (by omega) (by omega);omega
      omega
    · intro i hi a
      change i < N at hi
      have lower : l ≤ A+i := by by_cases r : l ≤ A+i; exact r; unfold y at a; rw [if_neg r] at a;omega
      have u := lag (A+i) lower (by omega)
      have bnd := h (A+i) lower (by omega)
      unfold y at a ⊢
      rw [if_pos lower] at a
      rw [if_pos lower,if_pos (by omega : l ≤ A+(i+1))]
      have t := cost ((v (A+i):Int)-A).toNat (by omega)
      rw [show A+((v (A+i):Int)-A).toNat = v (A+i) by omega] at t
      rw [cost i hi] at bnd
      unfold F at *
      rw [← Nat.add_assoc];omega
    · intro i hi a
      change i < N at hi
      have bnd := R.lowDigits 5 i hi
      unfold y at a ⊢
      by_cases w : l ≤ A+i
      · rw [if_pos w] at a
        rw [if_pos (by omega : l ≤ A+(i+1)),← Nat.add_assoc]
        have t := h (A+i) w (by omega)
        have c := R.complement R.p₀ (v (A+i)) (by change _ < R.P;omega)
        change R.s (R.P-1-v (A+i))+_ = R.D*R.p₀ at c
        have f := R.s_pos (R.P-1-v (A+i)) (by omega)
        rw [cost i hi] at t
        unfold F at t
        rw [Nat.mul_sub] at t
        have := Nat.mul_le_mul_left R.D (by omega : 5 ≤ R.p₀)
        omega
      split
      · rw [show A+(i+1) = l by omega];omega
      omega
    intro i hi a
    change i ≤ N at hi
    have lower : l ≤ A+i := by by_cases r : l ≤ A+i; exact r; unfold y at a; rw [if_neg r] at a;omega
    obtain ⟨j,u⟩ := phase (A+i) lower (by omega)
    unfold y
    rw [if_pos lower]
    exact ⟨j,by omega⟩
  exact z

theorem firstTrap {l : Nat} {v : Nat → Nat} (lt : l ≤ R.P)
    (h : R.Diagonal l R.P v) (phase : R.InPhase l R.P v)
    (lag : ∀ i, l ≤ i → i ≤ R.P → v i < i) (init : v l ≤ R.trapH) :
    v R.P + R.Δ ≤ R.P := by
  let N := R.b^5
  let q := R.b^(R.p₀-5)-1
  let A := q*N
  have p := R.pBound
  have pos : 0 < N := R.pow_pos 5
  have e : A+N = R.P := by
    unfold A q
    rw [← Nat.succ_mul,show (R.b^(R.p₀-5)-1).succ = R.b^(R.p₀-5) by have := R.pow_pos (R.p₀-5);omega]
    unfold N P
    rw [← Nat.pow_add,Nat.sub_add_cancel (by omega : 5 ≤ R.p₀)]
  have gap := R.gapSize
  have low : R.trapH < A := by unfold N at *;omega
  have d := R.low
  have cq : R.s q = R.D*(R.p₀-5) := by
    have := R.complement (R.p₀-5) 0 (R.pow_pos _)
    rw [Nat.sub_zero,R.s_zero] at this
    unfold q;omega
  have cost (i : Nat) (hi : i < N) : R.s (A+i) = R.D*(R.p₀-5)+R.s i := by
    unfold A N
    rw [R.prefixSum _ _ i hi,cq]
  let y := fun i => if l ≤ A+i then (v (A+i):Int)-A else -1
  have z : R.Lag 5 y := R.subTrap e (by omega) h phase p.1 lag cost
  have a := R.lagBase (by decide) (by decide) z
  change y N ≤ _ at a
  unfold y at a
  rw [e,if_pos lt] at a
  unfold N at *
  omega
end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Delay
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem Hentry : R.D*R.p₀ ≤ R.H := by
  exact R.size.2.2.2.2.2

theorem Psize : 2*R.B < R.P := R.double (by have := R.pBound;omega : 3 < R.p₀)

def expense (i : Nat) :=
  if R.D=5 then 26-5*(ds 6 i/5) else R.D*(R.p₀-1)+1

def spent : Nat → Nat
  | 0 => 0
  | i+1 => spent i+R.expense i

def sixSum : Nat → Nat
  | 0 => 0
  | i+1 => sixSum i+(26-5*(ds 6 i/5))

theorem smallSpend (i : Nat) (hi : i < R.cutoff) : R.spent i < R.Δ := by
  by_cases s : R.D=5
  · have eq : R.spent i = sixSum i := by
      clear hi
      induction i with
      | zero => rfl
      | succ i ih => rw [spent,sixSum,expense,if_pos s,ih]
    rw [eq,Δ,if_pos s]
    rw [cutoff,if_pos s] at hi
    have check : every (fun n => decide (sixSum n<930)) 40 = true := by decide +kernel
    exact of_decide_eq_true (everyOk check _ hi)
  have eq : R.spent i=(R.D*(R.p₀-1)+1)*i := by
    clear hi
    induction i with
    | zero => rw [spent,Nat.mul_zero]
    | succ i ih => rw [spent,expense,if_neg s,ih,Nat.mul_succ]
  rw [eq,Δ,if_neg s]
  rw [cutoff,if_neg s] at hi
  exact Nat.mul_lt_mul_of_pos_left hi (by omega)

theorem slowAt {Q i x : Nat} (hq : R.EqD Q 1) (hx : x < R.P)
    (hi : i < R.cutoff) (phase : R.EqD x ((Q+i:Nat):Int)) :
    R.F x ≤ x+R.s i+R.expense i := by
  let w := R.P-1-x
  have d := R.low
  have l := R.pBound
  have eq : R.EqD (R.P:Int) 1 := R.powPhase _
  have a : R.EqD ((R.s w:Int)+R.s i) (-1) := by
    obtain ⟨r,e⟩ := hq
    obtain ⟨m,q⟩ := eq
    obtain ⟨j,t⟩ := phase
    obtain ⟨k,u⟩ := R.sDiff w
    obtain ⟨s,f⟩ := R.sDiff i
    refine ⟨m-r-j+k+s,?_⟩
    rw [Int.mul_add,Int.mul_add,Int.mul_sub,Int.mul_sub]
    unfold w at *
    omega
  have min := a.step (by omega)
  have c := R.complement R.p₀ x hx
  change R.s w + R.s x = _ at c
  have bnd := Nat.mul_le_mul_left R.D (show 1 ≤ R.p₀ by omega)
  unfold F expense
  split
  next e =>
    rw [cutoff,if_pos e] at hi
    have bs : R.b=6 := by rw [R.base,e]
    have eq := R.ds_eq i (by rw [bs];omega)
    rw [bs] at eq
    rw [eq]
    obtain ⟨m,h⟩ := a
    rw [e] at h c
    rw [p₀,if_pos e] at c
    omega
  rw [Nat.mul_sub,Nat.mul_one]
  omega

theorem delayed {l t Q : Nat} {v : Nat → Nat}
    (hq : R.EqD Q 1) (cost : ∀ j < Q, R.s (Q+j)=1+R.s j)
    (flow : R.Diagonal l t v) (ph : R.InPhase l t v)
    (init : v l ≤ R.trapH) (prior : l ≤ Q → v Q+R.Δ ≤ R.P)
    (i : Nat) (u : i ≤ Q) (low : l ≤ Q+i) (high : Q+i ≤ t) (atP : R.P ≤ v (Q+i)) :
    R.cutoff ≤ i := by
  have f : R.trapH+R.Δ ≤ R.P := by have := R.gapSize;omega
  have aux (j : Nat) (hj : j ≤ i) (a : l ≤ Q+j) (sm : j < R.cutoff) :
      v (Q+j)+R.Δ ≤ R.P+R.spent j := by
    induction j with
    | zero => rw [Nat.add_zero,spent,Nat.add_zero];exact prior a
    | succ j ih =>
      by_cases first : l = Q+(j+1)
      · rw [← first];omega
      have h := ih (by omega) (by omega) (by omega)
      have m := R.smallSpend j (by omega)
      have bnd := R.slowAt hq (by omega : v (Q+j) < R.P) (by omega : j < R.cutoff)
        (ph (Q+j) (by omega) (by omega))
      have e := flow (Q+j) (by omega) (by omega)
      rw [cost j (by omega)] at e
      rw [← Nat.add_assoc,spent]
      omega
  by_cases h : i < R.cutoff
  · have := aux _ (by omega) low h
    have := R.smallSpend i h
    omega
  omega

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.TrapBlock
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem blockPhase {d j : Nat} (hd : d < R.b) :
    R.EqD ((d*R.b^j:Nat):Int) d := by
  have h := R.prefixSum d j 0 (R.pow_pos j)
  rw [Nat.add_zero,R.s_zero,Nat.add_zero,R.small _ hd] at h
  have t := R.digitPhase (d*R.b^j)
  rwa [h] at t

theorem trapBlock {l t n : Nat} {v : Nat → Nat} (hn : R.p₀ ≤ n)
    (flow : R.Diagonal l t v) (ph : R.InPhase l t v) (init : v l ≤ R.trapH)
    (d : Nat) (hd : 1 ≤ d) (hu : d ≤ R.D)
    (prior : l ≤ d*R.b^n → if d=1 then v (d*R.b^n)+R.Δ ≤ R.P else v (d*R.b^n) ≤ R.P+R.H) :
    ∀ i ≤ R.b^n, l ≤ d*R.b^n+i → d*R.b^n+i ≤ t →
      v (d*R.b^n+i) ≤ R.P+2*R.B ∧ (i = R.b^n → v (d*R.b^n+i) ≤ R.P+R.H) := by
  let Q := R.b^n
  let A := d*Q
  have dlt : d < R.b := by rw [R.base];omega
  have p := R.pBound
  have hb := R.Psize
  have hH := R.Hentry
  have h1 := R.Hbounds
  have h2 := R.Blarge
  have h3 := R.gapSize.2.2
  have clock (i : Nat) (h : i < Q) : R.s (A+i) = d+R.s i := by
    unfold A Q
    rw [R.prefixSum _ _ _ h,R.small d dlt]
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi lo up
    change v (A+i)≤_ ∧ (i = Q → v (A+i)≤_)
    by_cases low : v (A+i) < R.P
    · omega
    obtain ⟨j,hj,ji,e,high⟩ := latest (fun r => R.P ≤ v (A+r))
      (l:= l-A) (t:= i) (by change l ≤ A+i at lo;omega) (by omega)
    change l ≤ A+i at lo
    change A+i ≤ t at up
    have hja : l ≤ A+j := by omega
    have entry : v (A+j) ≤ R.P+R.H ∧ (d=1 → v (A+j) ≤ R.P+R.D*R.p₀) := by
      by_cases z : j=0
      · rw [z,Nat.add_zero] at hja ⊢
        have := prior hja
        change (if d=1 then v A+R.Δ ≤ R.P else v A ≤ R.P+R.H) at this
        split at this <;> omega
      by_cases f : j = l-A
      · rw [show A+j = l by omega]
        omega
      have e' := e.resolve_left f
      have prev := flow (A+(j-1)) (by omega) (by omega)
      rw [show A+(j-1)+1 = A+j by omega] at prev
      have w := R.lowDigits R.p₀ (v (A+(j-1))) (by change _ < R.P;omega)
      rw [clock _ (by omega : j-1 < Q)] at prev
      unfold F at prev
      omega
    let x := fun r => v (A+r)-R.P
    have x0 : x j ≤ R.H := by unfold x;omega
    have small (r : Nat) (a : j ≤ r) (k : r < i) : x r < R.P := by
      have t := (ih r k (by omega) (by change l ≤ A+r;omega) (by change A+r≤_;omega)).1
      change v (A+r)≤_ at t
      unfold x
      omega
    have align (r : Nat) (a : j ≤ r) (k : r ≤ i) : R.EqD (x r) ((r:Int)+d-1) := by
      have h := high r a k
      obtain ⟨m,u⟩ := ph (A+r) (by omega) (by omega)
      obtain ⟨q,y⟩ := R.blockPhase (j:= n) dlt
      obtain ⟨s,z⟩ := R.powPhase R.p₀
      change (A:Int)=_ at y
      change (R.P:Int)=_ at z
      exact ⟨q+m-s,by rw [Int.mul_sub,Int.mul_add];unfold x;omega⟩
    have step (r : Nat) (a : j ≤ r) (k : r < i) :
        x (r+1)+R.s r+d = R.F (x r)+2 := by
      have u := flow (A+r) (by omega) (by omega)
      rw [clock r (by change _ < R.b^n;omega)] at u
      have s := R.prefixSum 1 R.p₀ _ (small r a k)
      rw [Nat.one_mul,R.small 1 R.nontriv] at s
      change R.s (R.P+x r)=_ at s
      have h := high r a (by omega)
      have h' := high (r+1) (by omega) (by omega)
      rw [show R.P+x r = v (A+r) by unfold x;omega] at s
      unfold F x at *
      rw [← Nat.add_assoc A r 1] at h' ⊢
      omega
    have done : x i ≤ 2*R.B ∧ (i = R.b^n → x i ≤ R.H) := by
      by_cases first : d=1
      · have eq : A = Q := by unfold A;rw [first,Nat.one_mul]
        have late : R.cutoff ≤ j := by
          apply R.delayed (Q:= A) _ _ flow ph init _ j _ hja (by omega) (high j (by omega) ji)
          · have r := R.blockPhase (j:= n) dlt
            change R.EqD A d at r
            rw [first] at r;exact r
          · intro r l
            rw [clock r (by omega),first]
          · intro g
            have f := prior g
            rw [if_pos first] at f
            exact f
          change i ≤ Q at hi
          omega
        refine R.longLag ?_ ?_ x0 (Or.inr ⟨late,by unfold x;omega⟩) ji (by omega)
        · intro r a k;have := step r a k;omega
        intro r a k
        have u := align r a k
        rwa [show (r:Int)+d-1 = r by omega] at u
      apply R.longFlow (c:= d-2) R.Hcycle _ _ x0 ji (by omega)
      · intro r a k;have := step r a k;omega
      intro _ r a k
      have u := align r a k
      rwa [show (r:Int)+d-1=(r:Int)+(d-2:Nat)+1 by omega] at u
    unfold x Q at *
    omega

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Trap
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem trapEnd {v : Nat → Nat} {l j : Nat} (hj : R.p₀ ≤ j) (cover : l+R.span ≤ R.b^(j+1))
    (flow : R.Diagonal l (R.b^(j+1)) v) (phase : R.InPhase l (R.b^(j+1)) v)
    (high : ∀ i ≤ R.span, v (R.b^(j+1)-i) ≤ R.P+2*R.B) :
    v (R.b^(j+1))+R.Δ ≤ R.P := by
  let T := R.b^(j+1)
  let y := fun i => (R.P:Int)-1-v (T-i)
  have u := R.Psize
  have d := R.low
  have t := R.Llarge
  have a := R.pBound
  have sm : R.span≤4*R.B := by unfold span;split <;> omega
  have m := Nat.mul_le_mul_left R.D (show R.p₀+1 ≤ j+1 by omega)
  rw [Nat.mul_succ R.D R.p₀] at m
  have g : R.Rising y := by
    constructor
    · intro i hi
      have := high i hi
      unfold y T;omega
    · intro i hi
      let r := T-(i+1)
      obtain ⟨p,e⟩ := phase r (by unfold r T;omega) (by unfold r T;omega)
      obtain ⟨q,c⟩ := R.powPhase R.p₀
      obtain ⟨k,h⟩ := R.powPhase (j+1)
      change (R.P:Int)=_ at c
      change (T:Int)=_ at h
      unfold y r at *
      exact ⟨q-p-k,by rw [Int.mul_sub,Int.mul_sub];omega⟩
    · intro i hi neg
      let r := T-(i+1)
      have eq : r+1 = T-i := by unfold r T;omega
      have hr : l ≤ r ∧ r < T := by unfold r T;omega
      have e := flow r hr.1 hr.2
      have c := R.complement (j+1) i (by omega)
      rw [show R.b^(j+1)-1-i = r by unfold r T;omega] at c
      have v1 := R.lowDigits 4 i (by omega)
      have v2 := high (i+1) hi
      change v r ≤ _ at v2
      change (R.P:Int)-1-v r<0 at neg
      let w := v r-R.P
      have low : w < R.P ∧ w < R.b^4 := by unfold w;omega
      have z := R.prefixSum 1 R.p₀ w low.1
      change R.s (1*R.P+w)=_ at z
      rw [show 1*R.P+w = v r by unfold w;omega,R.small 1 R.nontriv] at z
      change (R.P:Int)-1-v r+(R.D*(R.p₀+1):Nat)-2-
        R.s (-1-((R.P:Int)-1-v r)).toNat ≤ (R.P:Int)-1-v (T-i)+R.s i
      rw [show (-1-((R.P:Int)-1-v r)).toNat = w by unfold w;omega,Nat.mul_succ]
      rw [eq] at e
      unfold F at e
      omega
    intro i hi pos
    let r := T-(i+1)
    have eq : r+1 = T-i := by unfold r T;omega
    have hr : l ≤ r ∧ r < T := by unfold r T;omega
    change 0≤(R.P:Int)-1-v r at pos
    have e := flow r hr.1 hr.2
    have c := R.complement (j+1) i (by omega)
    rw [show R.b^(j+1)-1-i = r by unfold r T;omega] at c
    have z := R.complement R.p₀ (v r) (by change _ < R.P;omega)
    change R.s (R.P-1-v r)+_=_ at z
    rw [eq] at e
    unfold F at e
    change (R.P:Int)-1-v r+R.D-1+R.s ((R.P:Int)-1-v r).toNat ≤ _
    rw [show ((R.P:Int)-1-v r).toNat = R.P-1-v r by omega]
    unfold y
    omega
  have t' := R.terminalGap g
  unfold y T at t'
  rw [Nat.sub_zero] at t'
  omega

theorem trap {l n : Nat} {v : Nat → Nat} (hn : R.p₀ ≤ n) (lt : l ≤ R.b^n)
    (flow : R.Diagonal l (R.b^n) v) (phase : R.InPhase l (R.b^n) v)
    (lag : ∀ i, l ≤ i → i ≤ R.b^n → v i < i) (init : v l ≤ R.trapH) :
    v (R.b^n)+R.Δ ≤ R.P := by
  induction hn with
  | refl => exact R.firstTrap lt flow phase lag init
  | @step n hn ih =>
    change R.p₀ ≤ n at hn
    change l ≤ R.b^(n+1) at lt
    have len := R.pow_mono (by omega : n ≤ n+1)
    have start (h : l ≤ R.b^n) : v (R.b^n)+R.Δ ≤ R.P :=
      ih h (fun i a u => flow _ a (by change _ < R.b^(n+1);omega))
        (fun i a u => phase _ a (by change _ ≤ R.b^(n+1);omega))
        (fun i a u => lag _ a (by change _ ≤ R.b^(n+1);omega))
    let Q := R.b^n
    have endEq : R.b^(n+1)=(R.D+1)*Q := by rw [← R.base,Nat.pow_succ,Nat.mul_comm]
    have pos := R.dPos
    have blocks (d : Nat) (hd : 1 ≤ d) (hu : d ≤ R.D) :
        ∀ i ≤ Q, l ≤ d*Q+i → v (d*Q+i) ≤ R.P+2*R.B ∧
          (i = Q → v (d*Q+i) ≤ R.P+R.H) := by
      induction hd with
      | refl =>
        intro i hi a
        apply R.trapBlock hn flow phase init 1 (by omega) hu _ i hi a
        · have f := Nat.mul_le_mul_right Q pos
          change 1*Q ≤ R.D*Q at f
          change 1*Q+i ≤ R.b^(n+1)
          rw [endEq,Nat.succ_mul R.D]
          omega
        simp only [Nat.one_mul,if_true]
        exact start
      | @step d hd prev =>
        intro i hi a
        change 1 ≤ d at hd
        apply R.trapBlock hn flow phase init (d+1) (by omega) hu _ i hi a
        · have f := Nat.mul_le_mul_right Q hu
          change d.succ*Q+i ≤ R.b^(n+1)
          rw [endEq,Nat.succ_mul R.D]
          omega
        intro h
        rw [if_neg (by omega : d+1≠1)]
        change v ((d+1)*Q)≤_
        rw [Nat.succ_mul]
        rw [Nat.succ_mul] at h
        exact (prev (by omega) Q (by omega) h).2 rfl
    by_cases late : R.b^(n+1) < l+R.span
    · exact R.shortGrowth (t:= R.b^(n+1)) lt flow init (by have := R.gapSize;omega)
    apply R.trapEnd hn (by omega) flow phase
    intro i hi
    have q : R.P ≤ Q := R.pow_mono hn
    have a := R.gapSize
    have q' : R.span ≤ Q := by
      have := R.Llarge
      have m : R.b^4 ≤ Q := R.pow_mono (by have := R.pBound;omega)
      unfold span;split <;> omega
    have e : R.b^(n+1)-i = R.D*Q+(Q-i) := by rw [endEq,Nat.succ_mul R.D];omega
    rw [e]
    exact (blocks R.D pos (by omega) _ (by omega) (by omega)).1

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Seed2
-- 这里只保留模数 9 的初始证书。每一步都由内核检查编码集合的转移。
namespace ZeroCycle.Short.Radix

set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem seed9 (R : Radix) (eq : R.D=9) : R.Seed := by
  have h : R.B=1000 := by rw [B,R.base,eq]; decide
  refine ⟨R.run (R.param R.k₀) 0 0 884 ((2027:Int)-(2*R.B+2*R.D)),?_⟩
  conv => arg 3; rw [h]
  apply R.seedStep 9 998 2 0x0 0x1e7f9ffebfb7edfb7edfb7edfb7fdff7fffb7edfb7edfb7edfb7fdff7fdfea eq (by decide +kernel) (by decide) (by omega)
  apply R.seedStep 9 994 4 0x1e7f9ffebfb7edfb7edfb7edfb7fdff7fffb7edfb7edfb7edfb7fdff7fdfea 0x1e1ffefa9daaead6b6adb76ddb76dfb7a9daaead6b6adb76ddb76dfb7ec80 eq (by decide +kernel) (by decide) (by omega)
  apply R.seedStep 9 986 8 0x1e1ffefa9daaead6b6adb76ddb76dfb7a9daaead6b6adb76ddb76dfb7ec80 0x47cb354c6b19565b36acba6ec9d2db54c6b19565b36acba6ec9f220000 eq (by decide +kernel) (by decide) (by omega)
  apply R.seedStep 9 970 16 0x47cb354c6b19565b36acba6ec9d2db54c6b19565b36acba6ec9f220000 0xed28441984671991248753a5554b84419846719912496400000000000 eq (by decide +kernel) (by decide) (by omega)
  apply R.seedStep 9 938 32 0xed28441984671991248753a5554b84419846719912496400000000000 0x620863086244208c831888c8248400000000000000000000000000000 eq (by decide +kernel) (by decide) (by omega)
  apply R.seedStep 9 884 54 0x620863086244208c831888c8248400000000000000000000000000000 0x200000000000000000000000000000000000000000000000000000000 eq (by decide +kernel) (by decide) (by omega)
  exact R.seedFinal 9 884 0x200000000000000000000000000000000000000000000000000000000 2027 eq (by decide +kernel)

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Seed
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem seed : R.Seed := by
  exact R.seed9 R.decimal

theorem seedRun : ∃ v, ∀ x : Int, -2*(R.B:Int) ≤ x ∧ x≤2*(R.M:Int)+2*R.D ∧ R.EqD x (-1) →
    R.run (R.param R.k₀) 0 0 R.B x = v := by
  obtain ⟨v,h⟩ := R.seed
  refine ⟨v,?_⟩
  rintro x ⟨lo,hi,ph⟩
  let z := (x+(2*R.B+2*R.D)).toNat
  have a : (z:Int) = x+(2*R.B+2*R.D) := by unfold z;omega
  have hz : R.EqD z R.B := by
    obtain ⟨n,q⟩ := R.Bphase
    obtain ⟨m,t⟩ := ph
    exact ⟨n+m+2,by rw [Int.mul_add,Int.mul_add];omega⟩
  have mod : z%R.D = R.B%R.D := by
    have t := (R.divPhase z).symm.trans (hz.trans (R.divPhase R.B))
    have := Nat.mod_lt z R.dPos
    have := Nat.mod_lt R.B R.dPos
    have := t.small (by omega) (by omega) (by omega) (by omega)
    omega
  have := R.Blarge
  have := R.squareLarge
  have e := h z (by omega) mod (by
    simp only [member,if_true,decide_eq_true_eq,R.B_eq,← R.base]
    unfold M at *;omega)
  rwa [show (z:Int)-(2*R.B+2*R.D) = x by omega] at e
end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Setup
namespace ZeroCycle.Short.Radix
variable (R : Radix)

structure Setup (k N c M K e U : Nat) : Prop where
  hk : 5 ≤ k
  hn : N = R.b^k
  hc : c=1 ∨ c = R.D
  hm : M = c*N
  he : e≤1
  kl : M ≤ K+2
  ku : K ≤ M
  phase : R.EqD ((K:Int)+1) e
  rev : R.Rev c (R.D*k+R.D) U true
  small : U < N

variable {R} {k N c M K e U : Nat}
theorem Setup.bounds (s : R.Setup k N c M K e U) :
    N ≤ M ∧ M ≤ R.D*N ∧ 100*R.D ≤ K+1 ∧ 32*(R.D*(k+2)+1) ≤ N := by
  have l := s.hk
  have d := R.low
  have q := R.base
  have cl := s.hc
  have a := Nat.mul_le_mul_right N (show c ≤ R.D by omega)
  have h := Nat.le_mul_of_pos_left N (by omega : 0 < c)
  rw [← s.hm] at h a
  have pow := R.linearGrowth (k-2) (by omega)
  have u : 5*(k+3) ≤ R.b^(k-2) := by omega
  have v := Nat.mul_le_mul_left R.M u
  have eq : R.M*R.b^(k-2) = N := by
    unfold Radix.M
    rw [← Nat.pow_add,show 2+(k-2) = k by omega,s.hn]
  rw [eq,Nat.mul_left_comm R.M 5] at v
  have w := Nat.mul_le_mul_right (k+3) R.squareLarge
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 7,show k+3 = k+2+1 by omega,Nat.mul_succ R.D] at w
  rw [← show k+3 = k+2+1 by omega] at w
  have t := s.kl
  have := Nat.mul_le_mul_left R.D (by omega : 7 ≤ k+2)
  omega

theorem Setup.time (s : R.Setup k N c M K e U) :
    (2*R.D+1)*N+R.startup+2 ≤ R.U K-R.W K := by
  have u := s.bounds
  have w := R.wordLength u.2.2.1
  have l := s.hk
  have d := R.low
  have q := R.base
  have p : R.b^(k+2) ≤ R.W K := R.pow_mono
    ((Nat.le_div_iff_mul_le (by omega : 0<5*R.D)).mpr (by
      have := s.kl
      rw [Nat.mul_comm (k+2),Nat.mul_assoc]
      omega))
  have a : (2*R.D+1)*N ≤ R.W K := by
    rw [Nat.add_comm,Nat.pow_add,← s.hn] at p
    have z : 2*R.D+1 ≤ R.b^2 := by change _ ≤ R.M;have := R.squareLarge;omega
    exact Nat.le_trans (Nat.mul_le_mul_right N z) p
  have := Nat.mul_le_mul_right (R.W K) R.large
  omega

theorem Setup.cost (s : R.Setup k N c M K e U) (i : Nat) (hi : i≤(2*R.D+1)*N+1) :
    R.s i ≤ R.D*(k+2) := by
  have a := s.bounds
  have d := R.low
  have v := Nat.mul_le_mul_right N (show 2*R.D+2 ≤ R.b^2 by change _ ≤ R.M;have := R.squareLarge;omega)
  rw [show 2*R.D+2=2*R.D+1+1 by omega,Nat.succ_mul] at v
  apply R.lowDigits
  rw [Nat.add_comm,Nat.pow_add,← s.hn]
  omega

theorem Setup.digit (s : R.Setup k N c M K e U) {i : Nat} (hi : i < M) :
    R.s i ≤ R.D*k+R.D := by
  have a := s.bounds
  have p := R.base
  have h : i < R.b^(k+1) := by
    rw [Nat.pow_succ,← s.hn,Nat.mul_comm]
    have w : R.b*N = R.D*N+N := by rw [p,Nat.succ_mul]
    omega
  have := R.lowDigits _ _ h
  rwa [Nat.mul_succ] at this

theorem Setup.pc (s : R.Setup k N c M K e U) : R.s M = c := by
  have := R.base
  have := s.hc
  have := R.low
  have t := R.prefixSum c k 0 (R.pow_pos _)
  rw [← s.hn,Nat.add_zero,R.small c (by omega),R.s_zero,Nat.add_zero,← s.hm] at t
  exact t

theorem Setup.raw (s : R.Setup k N c M K e U) {y : Nat → Int}
    (tr : R.Trace K e (R.U K) y) (hy : R.Within K (y (R.U K)))
    (aligned : R.EqD (y (R.U K)) ((R.U K:Int)-2)) :
    ∀ i ≤ R.U K-R.W K, -((K/2:Nat):Int) ≤ y i ∧ y i ≤ (M:Int)+U ∧ R.EqD (y i) ((i:Int)-2) := by
  have a := s.bounds
  have w := R.wordLength a.2.2.1
  have d := R.low
  have p := R.base
  have hK := s.ku
  have g := divProduct (K:= K) (by omega : 0<2*R.D)
  rw [Nat.mul_assoc] at g
  have init := R.initial a.2.2.1 s.he tr hy
  obtain ⟨f,hf⟩ := s.rev c (by omega)
  let T := R.U K-R.W K
  have phase (i : Nat) (hi : i ≤ T) := R.alignedTrace tr s.phase aligned i (by unfold T at *;have := s.time;omega)
  have both (n i : Nat) (e' : i+n = T) :
      -((K/2:Nat):Int) ≤ y i ∧ y i ≤ (M:Int)+f i := by
    induction n generalizing i with
    | zero =>
      rw [Nat.add_zero] at e'
      subst i
      unfold T at *
      omega
    | succ n ih =>
      have prev := ih (i+1) (by omega)
      have l := hf i
      have r := hf (i+1)
      have lt : i < R.U K := by unfold T at *;omega
      have t := R.lowDigits (K/(2*R.D)) i lt
      have ce := s.he
      have ci := R.lowInclusive (by apply (Nat.le_div_iff_mul_le (by omega : 0<2*R.D)).mpr;omega :
        1 ≤ K/(2*R.D)) (x:= i+e) (by change _ ≤ R.U K;omega)
      have u := s.digit (i:=(-1-y (i+1)).toNat) (by omega)
      have hk := s.kl
      have ex : R.D*(k+2) = R.D*k+R.D*2 := Nat.mul_add _ _ _
      rw [tr _ lt]
      unfold update
      split
      next pos =>
        refine ⟨by omega,?_⟩
        by_cases low : (y (i+1)).toNat < M
        · have := s.digit low;omega
        let z := (y (i+1)).toNat-M
        have hz : z ≤ f (i+1) := by unfold z;omega
        have eq : M+z=(y (i+1)).toNat := by unfold z;omega
        have h := R.subadd M z
        rw [eq,s.pc] at h
        have ready : R.EqD z ((i:Int)-c-1) := by
          obtain ⟨r,s1⟩ := phase (i+1) (by omega)
          obtain ⟨q,s2⟩ := R.digitPhase M
          rw [s.pc] at s2
          exact ⟨r-q,by rw [Int.mul_sub];omega⟩
        have := l.2.2 z hz (fun _ => ready)
        unfold F at *
        omega
      omega
  intro i hi
  have := both (T-i) i (by unfold T;omega)
  have := (hf i).2.1
  exact ⟨by omega,by omega,phase i hi⟩

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Paired
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem pairedDigits {k N c d a : Nat} (hn : N = R.b^k)
    (rule : ∀ r < c, r ≤ d ∧ r < R.b ∧ R.s (d-r)+r = a)
    (i : Nat) (hi : i < c*N) :
    R.s ((d+1)*N-1-i)+R.s i = R.D*k+a := by
  have pos : 0 < N := by rw [hn]; exact R.pow_pos _
  let r := i/N
  let u := i%N
  have rr : r < c := (Nat.div_lt_iff_lt_mul pos).mpr hi
  obtain ⟨l,m,s⟩ := rule _ rr
  have ru : u < N := Nat.mod_lt _ pos
  have p : i = r*N+u := by unfold r u;rw [Nat.mul_comm,Nat.div_add_mod]
  have w := R.prefixSum r k u (by omega)
  rw [← hn,← p,R.small r m] at w
  have z := R.prefixSum (d-r) k (N-1-u) (by omega)
  have h := Nat.mul_le_mul_right N l
  rw [← hn,show (d-r)*N+(N-1-u)=(d+1)*N-1-i by rw [Nat.sub_mul,Nat.succ_mul];omega] at z
  have t := R.complement k u (by omega)
  rw [← hn] at t
  omega

theorem pairedState {k N c : Nat} (hn : N = R.b^k) (hc : 1 ≤ c) (hu : c ≤ R.D)
    (i : Nat) (hi : i < c*N) :
    R.s (c*N-1-i)+R.s i = R.D*k+c-1 := by
  have h := R.pairedDigits (k:= k) (d:= c-1) (a:= c-1) hn (c:= c) (by
    intro r l
    have := R.base
    rw [R.small (c-1-r) (by omega)]
    omega) i hi
  rw [Nat.sub_add_cancel hc] at h
  omega

theorem pairedClock {k N c : Nat} (hn : N = R.b^k) (hu : c ≤ R.D)
    (i : Nat) (hi : i < c*N) : R.s ((c+1)*N-1-i)+R.s i = R.D*k+c := by
  apply R.pairedDigits hn _ i hi
  intro r l
  have := R.base
  rw [R.small (c-r) (by omega)]
  omega

theorem pairedOuter {k N : Nat} (hn : N = R.b^k)
    (i : Nat) (hi : i < R.D*N) : R.s ((2*R.D+1)*N-1-i)+R.s i = R.D*k+R.D := by
  apply R.pairedDigits hn _ i hi
  intro r l
  have := R.base
  have := R.low
  rw [show 2*R.D-r = R.b*1+(R.D-1-r) by omega,R.digit _ _ (by omega),R.small 1 (by omega)]
  omega

variable {R} {k N c M K e U : Nat}
structure TraceBounds (s : R.Setup k N c M K e U) (y : Nat → Int) : Prop where
  steps : R.Trace K e (R.U K) y
  phase : ∀ i≤(2*R.D+1)*N, R.EqD (y i) ((i:Int)-2)
  high : ∀ i≤(2*R.D+1)*N, y i≤(M:Int)+U
  low : ∀ i≤(2*R.D+1)*N, -(R.s i:Int) ≤ y i

theorem Setup.boundsFor (s : R.Setup k N c M K e U) {y : Nat → Int}
    (tr : R.Trace K e (R.U K) y) (hy : R.Within K (y (R.U K)))
    (aligned : R.EqD (y (R.U K)) ((R.U K:Int)-2)) :
    TraceBounds s y := by
  have h := s.raw tr hy aligned
  have l := s.time
  have m := s.bounds
  have q := s.kl
  have u := s.ku
  refine ⟨tr,fun i hi => (h i (by omega)).2.2,fun i hi => (h i (by omega)).2.1,?_⟩
  intro i hi
  have ub := (h (i+1) (by omega)).1
  have a := s.digit (i:=(-1-y (i+1)).toNat) (by omega)
  have g := s.cost (i+e) (by have := s.he;omega)
  have z : R.D*(k+2) = R.D*k+R.D*2 := Nat.mul_add _ _ _
  rw [tr i (by omega)]
  unfold update
  split <;> omega

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Entries
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem costReset {k N : Nat} (hk : 5 ≤ k) (hn : N = R.b^k) (i : Nat) (hi : i≤2*N) :
    R.s i ≤ R.D*k+1 := by
  have d := R.low
  have a := R.base
  by_cases h : i<2*N
  · have := R.digitUnder (d:=2) (k:= k) (x:= i) (by omega) (by omega)
    omega
  have p := R.prefixSum 2 k 0 (R.pow_pos k)
  rw [← hn,Nat.add_zero,R.small 2 (by omega),R.s_zero,show 2*N = i by omega] at p
  have := Nat.mul_le_mul_left R.D hk
  omega

theorem costInterior {k N : Nat} (hn : N = R.b^k) (hk : 5 ≤ k) (i : Nat) (l : i≤(2*R.D+1)*N) :
    R.s i ≤ R.D*k+R.D := by
  have p : 0 < N := hn.symm ▸ R.pow_pos _
  have d := R.low
  have z := R.base
  by_cases g : i=(2*R.D+1)*N
  · have r := R.prefixSum (2*R.D+1) k 0 (R.pow_pos _)
    rw [← hn,Nat.add_zero,← g,R.s_zero] at r
    have f := R.digit 1 R.D (by omega)
    rw [Nat.mul_one,show R.b+R.D=2*R.D+1 by omega,R.small 1 (by omega)] at f
    have := Nat.mul_le_mul_left R.D hk;omega
  have u : i/N<2*R.D+1 := (Nat.div_lt_iff_lt_mul p).mpr (by omega)
  have w := R.splitDigit i k
  have m := R.lowDigits k (i%N) (by rw [← hn];exact Nat.mod_lt _ p)
  rw [← hn] at w
  by_cases small : i/N < R.b
  · rw [R.small _ small] at w;omega
  have e := R.digit 1 (i/N-R.b) (by omega)
  rw [Nat.mul_one,Nat.add_sub_of_le (by omega),R.small 1 (by omega)] at e
  omega

theorem resetDigit {k w : Nat} (hk : 5 ≤ k) (h : w ≤ R.D*k+R.D) : R.s w ≤ R.D*(k-3) := by
  have t (j : Nat) (hj : 1 ≤ j) : j+5 ≤ R.b^j := by
    induction hj with
    | refl => simpa using R.large
    | @step i _ ih =>
      have := Nat.mul_le_mul_left (R.b^i) R.large
      rw [Nat.pow_succ];omega
  have l := Nat.mul_le_mul_left R.D (t (k-4) (by omega))
  rw [show k-4+5 = k+1 by omega,Nat.mul_succ] at l
  have u := Nat.mul_lt_mul_of_pos_right (by have := R.base;omega : R.D < R.b) (R.pow_pos (k-4))
  rw [Nat.mul_comm R.b,← Nat.pow_succ,show (k-4).succ = k-3 by omega] at u
  exact R.lowDigits _ _ (by omega)

structure Track (k M U : Nat) (v : Nat → Int) : Prop where
  diag : ∀ i < M, 0 ≤ v i → v i < M → v (i+1)+R.s i=(R.F (v i).toNat:Int)+1
  phase : ∀ i ≤ M, R.EqD (v i) i
  above : ∀ i < M, v i<0 → v (i+1)+R.s i+R.F (-1-v i).toNat=((R.D*k:Nat):Int)-1
  reset : ∀ i < M, (M:Int) ≤ v i → 1 ≤ v (i+1) ∧ v (i+1)≤((3*(R.D*k):Nat):Int)
  tiny : ∀ i < M, (M:Int) ≤ v i → k = R.k₀ → M = R.b^k → v (i+1) ≤ R.H
  lower : ∀ i ≤ M, -1-(U:Int) ≤ v i
  last : v M ≤ M

theorem Track.restart {R : Radix} {k M U : Nat} {v : Nat → Int} (h : R.Track k M U v)
    (i : Nat) (hi : i < M) (outside : v i<0 ∨ (M:Int) ≤ v i) :
    v (i+1)≤((3*(R.D*k):Nat):Int) ∧ (k = R.k₀ → M = R.b^k → v (i+1) ≤ R.H) := by
  rcases outside with a|a
  · have t := h.above i hi a
    have p := Nat.mul_le_mul_left R.D R.k₀_bounds.2.1
    unfold H
    refine ⟨by omega,?_⟩
    intro hk _
    subst k;omega
  exact ⟨(h.reset i hi a).2,h.tiny i hi a⟩
end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Track
namespace ZeroCycle.Short.Radix
variable (R : Radix)

variable {R} {k N c M K e U : Nat}

theorem makeTrack {s : R.Setup k N c M K e U} {y : Nat → Int} (tr : TraceBounds s y)
    (d : Nat) (hd : M+N ≤ d) (limit : d≤(2*R.D+1)*N)
    (ph : R.EqD d ((c:Int)+1))
    (cost : ∀ i < M, R.s (d-1-i)+R.s i = R.D*k+c)
    (endpt : R.s (d-M)=1)
    (tiny : M = N → d=2*N) :
    R.Track k M U (fun i => (M:Int)-1-y (d-i)) := by
  have hi := s.bounds
  have hl := s.kl
  have hu := s.ku
  have hq := s.hn
  have hn := s.small
  have l := s.hk
  have w := R.low
  have z := R.base
  have a := s.hm
  have m := s.time
  have e' := s.he
  have c1 : 1 ≤ c ∧ c ≤ R.D := by have := s.hc;omega
  have dk : 5*R.D ≤ R.D*k := by have := Nat.mul_le_mul_left R.D l;omega
  have p : R.D*(k+2) = R.D*k+2*R.D := by rw [Nat.mul_add];omega
  let v := fun i => y (d-i)
  have hs (i : Nat) (u : i < M) : v (i+1) = R.update K e (d-1-i) (v i) := by
    unfold v
    rw [show d-(i+1) = d-1-i by omega,tr.steps _ (by omega),show d-1-i+1 = d-i by omega]
  change R.Track k M U (fun i => (M:Int)-1-v i)
  constructor
  · intro i u h g

    have t := R.pairedState (c:= c) hq c1.1 c1.2 (i:=((M:Int)-1-v i).toNat) (by omega)
    rw [← a,show M-1-((M:Int)-1-v i).toNat=(v i).toNat by omega] at t
    have := cost i u
    rw [hs i u]
    unfold F update
    rw [if_pos (by omega : 0 ≤ v i)]
    omega
  · intro i u
    obtain ⟨r,g⟩ := tr.phase (d-i) (by omega)
    obtain ⟨n,x⟩ := R.digitPhase M
    rw [s.pc] at x
    obtain ⟨j,bnd⟩ := ph
    exact ⟨n-r-j,by rw [Int.mul_sub,Int.mul_sub];unfold v;omega⟩
  · intro i u h

    have high : v i ≤ (M:Int)+U := tr.high (d-i) (by omega)
    let t := (-1-((M:Int)-1-v i)).toNat
    have f := R.prefixSum c k t (by unfold t;omega)
    rw [← hq,← a,show M+t=(v i).toNat by unfold t;omega,R.small c (by omega)] at f
    unfold t at f
    have := cost i u
    rw [hs i u]
    unfold F update
    rw [if_pos (by omega : 0 ≤ v i)]
    omega
  · intro i u h

    have q := R.costInterior hq l (d-i) (by omega)
    have p1 := R.costInterior hq l (d-1-i+e) (by omega)
    have lo : -(R.s (d-i):Int) ≤ v i := tr.low _ (by omega)
    have small := R.resetDigit l (w:=(-1-v i).toNat) (by omega)
    have e1 := R.s_pos (d-1-i+e) (by omega)
    rw [Nat.mul_sub,show R.D*3=3*R.D by omega] at small
    rw [hs i u]
    unfold update
    rw [if_neg (by omega : ¬0 ≤ v i)]
    omega
  · intro i u h base eq

    have x := tiny (by omega)
    have v1 := R.costReset l hq (d-i) (by omega)
    have v2 := R.costReset l hq (d-1-i+e) (by omega)
    have lo : -(R.s (d-i):Int) ≤ v i := tr.low _ (by omega)
    have small := R.resetDigit l (w:=(-1-v i).toNat) (by omega)
    have := Nat.mul_le_mul_left R.D (by rw [base];exact R.k₀_bounds.2.1 : k≤6)
    rw [Nat.mul_sub] at small
    rw [hs i u]
    unfold update
    rw [if_neg (by omega : ¬0 ≤ v i)]
    unfold H
    omega
  · intro i _
    have high : v i ≤ (M:Int)+U := tr.high (d-i) (by omega)
    omega
  have lo : -(R.s (d-M):Int) ≤ v M := tr.low _ (by omega)
  omega
end ZeroCycle.Short.Radix

-- ZeroCycle.Short.ReverseWords
namespace ZeroCycle.Short.Radix
variable (R : Radix)

structure Back (H U N A c : Nat) (g : Nat → Nat) : Prop where
  last : g N = A
  low : ∀ i ≤ N, H ≤ g i
  high : ∀ i ≤ N, g i ≤ U
  step : ∀ i < N, ∀ x ≤ g (i+1), R.EqD x ((i:Int)-c-1) → R.F x+c ≤ g i+R.s i

theorem back {H U N A c : Nat} (l : H ≤ A) (sm : U < R.b^4) (hn : N < R.b^4) (hc : c≤1)
    (w : Walk (rstep R.D H c N) U 0 N A U) : ∃ g, R.Back H U N A c g := by
  obtain ⟨f,p,_,u,a⟩ := w
  let g := fun i => f (N-i)
  refine ⟨g,by unfold g;rw [Nat.sub_self,p],?_,fun i _ => u _ (by omega) (by omega),?_⟩
  · intro i hi
    unfold g
    by_cases e : i = N
    · rw [e,Nat.sub_self,p];omega
    have t := a (N-i-1) (by omega) (by omega)
    rw [show N-i-1+1 = N-i by omega] at t
    dsimp only [rstep] at t
    omega
  intro i hi x hx ph
  have h := a (N-(i+1)) (by omega) (by omega)
  dsimp only [rstep] at h
  rw [show N-(i+1)+1 = N-i by omega,show N-1-(N-(i+1)) = i by omega,
    ← R.base,R.ds_eq i (by omega)] at h
  have t : R.EqD x ((i+R.D-c-1:Nat):Int) := by
    obtain ⟨m,e⟩ := ph
    have := R.low
    exact ⟨m-1,by rw [Int.mul_sub,Int.mul_one];omega⟩
  have := R.upper_ok t hx (Nat.lt_of_le_of_lt (u _ (by omega) (by omega)) sm)
  unfold g at *
  omega

theorem makeRev {H U n A : Nat} (l : H ≤ A) (sm : ∀ x ≤ A,R.s x ≤ R.D*n) (h : A ≤ U) (hi : U < R.b^4) (hn : R.b^n < R.b^4)
    (z : Walk (rstep R.D H 0 (R.b^n)) A 0 (R.b^n) A A)
    (w : Walk (rstep R.D H 1 (R.b^n)) U 0 (R.b^n) A U) : R.Rev 1 H U true := by
  obtain ⟨g,t⟩ := R.back l (by omega) hn (by decide) z
  obtain ⟨a,p⟩ := R.back l hi hn (by decide) w
  intro c hc
  let N := R.b^n
  have pos : 0 < N := R.pow_pos n
  let offset := fun i => ((R.s (i/N):Int)-c).toNat
  let f := fun i => if (R.s (i/N):Int) < c then a (i%N)
                     else if i%N+offset i < N then g (i%N+offset i) else A
  have limits (i : Nat) : H ≤ f i ∧ f i ≤ U ∧ (c≤(R.s (i/N):Int) → f i ≤ A) := by
    have r := Nat.mod_lt i pos
    have u := p.high _ (Nat.le_of_lt r)
    have v := p.low _ (Nat.le_of_lt r)
    unfold f
    split
    · omega
    split
    next q =>
      have := t.high _ (Nat.le_of_lt q)
      have := t.low _ (Nat.le_of_lt q)
      omega
    omega
  refine ⟨f,fun i => ⟨(limits i).1,(limits i).2.1,?_⟩⟩
  intro x hx ready
  obtain ⟨m,e⟩ := ready rfl
  have r := Nat.mod_lt i pos
  have cst : R.s i = R.s (i/N)+R.s (i%N) := R.splitDigit i n
  obtain ⟨v,q⟩ := R.splitPhase i n
  change (i:Int)=((R.s (i/N):Int)+(i%N:Nat))+_ at q
  have wrap (h : i%N+1 = N) : x ≤ A := by
    have pp : 1≤(i+1)/N := (Nat.le_div_iff_mul_le pos).mpr (by
      have := Nat.mod_le i N;omega)
    exact Nat.le_trans hx ((limits _).2.2 (by have := R.s_pos _ pp;omega))
  have more (h : i%N+1 < N) : (i+1)/N = i/N ∧ (i+1)%N = i%N+1 := by
    have z := Nat.div_add_mod i N
    have m := Nat.div_add_mod (i+1) N
    rw [← Nat.mod_add_mod i N 1,Nat.mod_eq_of_lt h] at m
    exact ⟨Nat.mul_left_cancel pos (by omega),by rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt h]⟩
  by_cases one : (R.s (i/N):Int) < c
  · have u : x ≤ a (i%N+1) := by
      by_cases last : i%N+1 = N
      · rw [last,p.last];exact wrap last
      obtain ⟨f1,f2⟩ := more (by omega)
      unfold f at hx
      rwa [f1,f2,if_pos one] at hx
    have z := p.step _ r x u ⟨v+m,by rw [Int.mul_add];omega⟩
    unfold f
    rw [if_pos one]
    omega
  have nn : c≤(R.s (i/N):Int) := by omega
  have off : (offset i:Int) = R.s (i/N)-c := by unfold offset;omega
  have lim : x ≤ A := by
    by_cases last : i%N+1 = N
    · exact wrap last
    have t := (more (by omega)).1
    exact Nat.le_trans hx ((limits _).2.2 (by rw [t];omega))
  unfold f
  rw [if_neg one]
  split
  next short =>
    have u : x ≤ g (i%N+offset i+1) := by
      by_cases last : i%N+offset i+1 = N
      · rw [last,t.last];exact lim
      obtain ⟨f1,f2⟩ := more (by omega)
      have e : offset (i+1) = offset i := by unfold offset;rw [f1]
      unfold f at hx
      rw [f1,f2,e,if_neg one,if_pos (by omega : i%N+1+offset i < N),
        show i%N+1+offset i = i%N+offset i+1 by omega] at hx
      exact hx
    have z := t.step _ short x u ⟨v+m,by rw [Int.mul_add];omega⟩
    have := R.addSmall (i%N) (offset i)
    omega
  have k := R.complement n (i%N) r
  have := R.s_self (N-1-i%N)
  change R.s (N-1-i%N)+_=_ at k
  have := sm x lim
  unfold F
  omega
theorem revOne : R.Rev 1 R.M (2*R.M+2*R.D) true ∧ R.Rev 1 (2*R.M) (2*R.B) true := by
  have t := (checked R.D R.decimal).2
  simp only [rcheck,Bool.and_eq_true,decide_eq_true_eq] at t
  unfold ZeroCycle.Short.B at t
  rw [← R.base] at t
  obtain ⟨⟨⟨a,c⟩,e⟩,g⟩ := t
  have l := R.squareLarge
  have s := R.Blarge
  have u := R.Llarge
  have := R.low
  constructor
  · refine R.makeRev (n:=2) (A:= R.M+4*R.D-3) (by omega) ?_ (by omega) (by omega)
      (by change R.M<_;omega) ?_ ?_
    · intro x hx
      by_cases low : x < R.M
      · exact R.lowDigits 2 x low
      have f := R.prefixSum 1 2 (x-R.M) (by change _ < R.M;omega)
      change R.s (1*R.M+_)=_ at f
      rw [Nat.one_mul,Nat.add_sub_of_le (by omega),R.small 1 R.nontriv] at f
      have g := R.s_div (x-R.M)
      have := R.base
      have := Nat.mod_lt (x-R.M) R.pos
      have t := (Nat.div_lt_iff_lt_mul R.pos).mpr (by omega : x-R.M<4*R.b)
      rw [R.small ((x-R.M)/R.b) (by omega)] at g
      omega
    · exact scan_ok a (by omega) (Nat.zero_add _)
    exact scan_ok c (by omega) (Nat.zero_add _)
  apply R.makeRev (n:=3) (A:=4*R.M) (by omega) (by intro x hx;exact R.lowDigits 3 x (by change _ < R.B;omega))
    (by omega) (by omega) (by change R.B<_;omega)
  · exact scan_ok e (by omega) (Nat.zero_add _)
  exact scan_ok g (by omega) (Nat.zero_add _)

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Coefficients
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem pivotRev {C : Int} {flag : Bool} {P H L U : Nat} (start : H ≤ P+L)
    (bound : ∀ x < P, (R.F x:Int)+C ≤ (P:Int)+L)
    (r : R.Rev (C+R.s P) L U flag) : R.Rev C H (P+U) flag := by
  intro c hc
  obtain ⟨f,h⟩ := r (c+R.s P) (by omega)
  refine ⟨fun i => P+f i,?_⟩
  intro i
  have a := h i
  dsimp only
  refine ⟨by omega,by omega,?_⟩
  intro x hx ph
  by_cases low : x < P
  · have := bound x low;omega
  let z := x-P
  have eq : P+z = x := by unfold z;omega
  have t := R.subadd P z
  rw [eq] at t
  have ready : flag = true → R.EqD z ((i:Int)-(c+R.s P)-1) := by
    intro fl
    obtain ⟨m,hx⟩ := ph fl
    obtain ⟨n,w⟩ := R.digitPhase P
    exact ⟨m-n,by rw [Int.mul_sub];omega⟩
  have w := a.2.2 z (by omega) ready
  unfold F at *
  omega

theorem powPivot {C : Int} {flag : Bool} {H L U : Nat} (a : Nat)
    (start : H ≤ R.b^a+L) (cap : ((R.D*a:Nat):Int)+C ≤ L)
    (r : R.Rev (C+1) L U flag) : R.Rev C H (R.b^a+U) flag := by
  apply R.pivotRev start _ (by rw [R.powSum];exact r)
  intro x hx
  have := R.lowDigits a x hx
  unfold F
  omega

theorem scaledGrowth {n j : Nat} (hj : 0 < j) (h : n < R.b^j) :
    R.D*n+R.D+4 < R.b^(j+1) := by
  have t := Nat.mul_le_mul_left R.D h
  rw [Nat.mul_succ] at t
  have hp : 4 < R.b^j := by
    have := R.pow_mono hj
    rw [Nat.pow_one] at this
    have := R.large;omega
  have eq : R.b^j*R.b = R.D*R.b^j+R.b^j := by
    conv => lhs;rw [Nat.mul_comm];arg 1;rw [R.base]
    rw [Nat.succ_mul]
  rw [Nat.pow_succ]
  omega

def level : Nat → Nat
  | 0 => 6
  | n+1 => 2*level n+n+9

theorem levelEq (n : Nat) : level n+n+10 = 16*2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [level,Nat.pow_succ];omega

theorem alignedLarge (n : Nat) (hn : n ≤ R.D+1) :
    R.Rev ((n:Int)+1) R.M (R.b^(level n)) true := by
  induction n with
  | zero =>
    have a := R.double (by decide : 3<6)
    change 2*R.B < R.b^6 at a
    have := R.Blarge
    have := R.squareLarge
    exact R.revMono R.revOne.1 (by omega) (by omega) (by rw [level];omega)
  | succ n ih =>
    have l : 1 ≤ level n := by
      cases n with
      | zero => decide
      | succ n => rw [level];omega
    have d := R.low
    let j := 2*level n+2
    have size : level (n+1) < R.b^(n+2) := by
      have t := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (show 2 ≤ R.b by have := R.large;omega) n)
      have w := Nat.mul_le_mul_left (R.b^n) (show 32 ≤ R.b^2 by change _ ≤ R.M;have := R.squareLarge;omega)
      have q := levelEq (n+1)
      rw [Nat.pow_succ] at q
      rw [Nat.pow_add]
      omega
    apply R.boost (u:= level n) (j:= j) l (by unfold j;omega) (by unfold j;rw [level];omega)
    · unfold j
      rw [Nat.mul_add R.D,Nat.mul_left_comm R.D 2]
      omega
    · have t := R.scaledGrowth (by omega : 0 < n+2) size
      have q := R.pow_mono (by unfold j;rw [level];omega : n+2+1 ≤ level (n+1)-j)
      omega
    · rw [show (n.succ:Int)+1-1=(n:Int)+1 by omega]
      exact ih (by omega)

theorem bigAligned : R.Rev ((R.D:Int)+2) R.M (R.b^(2^(R.D+5))) true := by
  have h := R.alignedLarge (R.D+1) (by omega)
  apply R.revMono h (by omega) (by omega)
  apply R.pow_mono
  have e := levelEq (R.D+1)
  rw [show R.D+5 = R.D+1+4 by omega,Nat.pow_add]
  omega

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.AlignedBound
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem logBudget (p : Nat) (h : 18 ≤ p) : R.D*(p+1) ≤ R.b^(p/6) := by
  have g (m : Nat) (hm : 2 ≤ m) : 6*(m+2) ≤ R.b^m := by
    induction hm with
    | refl => change _ ≤ R.M;have := R.squareLarge;have := R.low;omega
    | @step m _ ih =>
      have := Nat.mul_le_mul_left (R.b^m) R.large
      rw [Nat.pow_succ];omega
  have z := Nat.mul_le_mul_left R.b (by have := g (p/6-1) (by omega);omega : p+1 ≤ R.b^(p/6-1))
  rw [Nat.mul_comm R.b (R.b^(p/6-1)),← Nat.pow_succ,show (p/6-1).succ = p/6 by omega] at z
  have := Nat.mul_le_mul_right (p+1) (show R.D ≤ R.b by have := R.base;omega)
  omega

theorem narrow (p : Nat) (l : 3 ≤ p) (u : p<18) :
    R.Rev 1 (R.D*(p+1)) (R.b^p) true := by
  have a := R.low
  have d := R.squareLarge
  have s := R.Blarge
  have g := R.Llarge
  have t : R.B ≤ R.b^p := R.pow_mono l
  by_cases small : R.D*(p+1) ≤ R.M
  · exact R.revMono R.revOne.1 (by omega) small (by omega)
  have strict : 3 < p := by
    by_cases z : p=3
    · subst p;omega
    omega
  have := R.double strict
  unfold B at s
  by_cases medium : R.D*(p+1)≤2*R.M
  · exact R.revMono R.revOne.2 (by omega) medium (by unfold B;omega)
  change 6*R.M ≤ R.B at s
  have e := Nat.mul_le_mul_left R.D (by omega : p+1≤18)
  have hi : 14 ≤ p := by
    by_cases z : p+1≤14
    · have := Nat.mul_le_mul_left R.D z;omega
    omega
  have two : R.Rev 2 R.M (R.b^11) true := by
    apply R.boost (u:=3) (j:=7) (by decide) (by decide) (by decide)
    · omega
    · change R.D*11+2+2 < R.b^4;omega
    exact R.revMono R.revOne.1 (by omega) (by omega) (by change _ ≤ R.B;omega)
  have q := R.powPivot (C:=1) (H:= R.D*(p+1)) 3 (by change _ ≤ R.B+R.M;omega) (by omega) two
  exact R.revMono q (by omega) (by omega) (by have := R.double (by omega : 11 < p);have := R.pow_mono (by decide : 3≤11);omega)

theorem smallRevStep (p : Nat) (hp : 3 ≤ p)
    (r : R.Rev 1 (R.D*p) (R.b^p) true) :
    R.Rev 1 (R.b^p) (R.b^(6*p)) true := by
  have s : R.Rev 0 (R.b^p) (R.b^(p+1)) true := by
    have t := R.powPivot (C:=0) (H := R.b^p) p (by omega : R.b^p ≤ R.b^p+R.D*p) (by omega) r
    apply R.revMono t (by omega) (by omega)
    have := Nat.mul_le_mul_left (R.b^p) R.large
    rw [Nat.pow_succ]
    omega
  let j := 2*(p+1)+1
  have l := R.low
  apply R.boost (u:= p+1) (j:= j) (by omega) (by unfold j;omega) (by unfold j;omega)
  · unfold j
    rw [Nat.mul_succ R.D (2*(p+1)),Nat.mul_left_comm R.D 2]
    omega
  · have e := R.linearGrowth p (by omega)
    have q := R.scaledGrowth (by omega : 0 < p) (by omega : 6*p < R.b^p)
    have := R.pow_mono (by unfold j;omega : p+1≤6*p-j)
    omega
  exact s

theorem alignedPower (p : Nat) (hp : 2 ≤ p) : R.Rev 1 (R.b^p) (R.b^(6*p)) true := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    have d := R.squareLarge
    by_cases e : p=2
    · subst p
      have w : 2*R.B < R.b^(6*2) := R.double (by decide : 3 < 6*2)
      have := R.Blarge
      exact R.revMono R.revOne.1 (by omega) (Nat.le_refl _) (by omega)
    apply R.smallRevStep _ (by omega)
    have := Nat.mul_le_mul_left R.D (by omega : p ≤ p+1)
    by_cases short : p<18
    · exact R.revMono (R.narrow p (by omega) short) (by omega) (by omega) (by omega)
    apply R.revMono (ih (p/6) (by omega) (by omega)) (by omega)
    · have := R.logBudget p (by omega);omega
    have := R.pow_mono (by omega : 6*(p/6) ≤ p)
    omega

theorem carryAligned (p : Nat) (hp : 3 ≤ p) :
    R.Rev 1 (R.D*(p+1)) (R.b^p) true := by
  by_cases h : p<18
  · exact R.narrow p hp h
  apply R.revMono (R.alignedPower (p/6) (by omega)) (by omega) (R.logBudget p (by omega))
  have := R.pow_mono (by omega : 6*(p/6) ≤ p)
  omega
end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Unaligned
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem ilog (x : Nat) (h : 0 < x) : ∃ m, R.b^m ≤ x ∧ x < R.b^(m+1) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases l : x < R.b
    · exact ⟨0,by simpa,by simpa⟩
    obtain ⟨m,a,u⟩ := ih (x/R.b) (Nat.div_lt_self h R.nontriv)
      ((Nat.le_div_iff_mul_le R.pos).mpr (by rw [Nat.one_mul];omega))
    refine ⟨m+1,?_,?_⟩
    · rw [Nat.pow_succ]
      exact (Nat.le_div_iff_mul_le R.pos).mp a
    rw [Nat.pow_succ R.b (m+1)]
    exact (Nat.div_lt_iff_lt_mul R.pos).mp u

theorem boostFour {H u : Nat} {c : Int} (hu : 4 ≤ u) (hc : c≤2*R.D+1)
    (h : R.Rev (c-1) H (R.b^u) false) : R.Rev c H (R.b^(4*u)) false := by
  have d := R.low
  apply R.boost (u:= u) (j:=2*u+3) (by omega) (by omega) (by omega) _ _ h
  · rw [Nat.mul_add R.D,Nat.mul_left_comm R.D 2]
    omega
  have a := R.linearGrowth u (by omega)
  have p := R.scaledGrowth (by omega : 0 < u) (by omega : 4*u+3 < R.b^u)
  have q := R.pow_mono (by omega : u+1 ≤ 4*u-(2*u+3))
  rw [Nat.mul_add R.D] at p
  omega

theorem coarse {H n : Nat} (hn : 4 ≤ n) (hh : H ≤ R.b^n) (j : Nat)
    (hj : j ≤ R.D*n+2*R.D+1) :
    R.Rev ((j:Int)-(R.D*n:Nat)) H (R.b^(4^j*n)) false := by
  induction j with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    intro c hc
    refine ⟨fun _ => H,?_⟩
    intro i
    dsimp only
    refine ⟨by omega,hh,?_⟩
    intro x hx _
    have := R.lowInclusive (by omega : 1 ≤ n) (Nat.le_trans hx hh)
    unfold F
    omega
  | succ j ih =>
    have w := Nat.le_mul_of_pos_left n (Nat.pow_pos (by decide : 0<4) (n := j))
    rw [Nat.pow_succ 4,Nat.mul_comm (4^j),Nat.mul_assoc]
    apply R.boostFour (by omega) (by omega)
    rw [show (j.succ:Int)-(R.D*n:Nat)-1=(j:Int)-(R.D*n:Nat) by omega]
    exact ih (by omega)

theorem largeLength {m : Nat} (hm : R.B ≤ m) :
    let n := m/(4*R.D)
    4 ≤ n ∧ R.D*(m+3) ≤ R.b^n ∧ R.D*n+2*R.D+1+n+4 ≤ m ∧ 8 ≤ m := by
  let n := m/(4*R.D)
  have d := R.low
  have l := R.base
  have big := R.Blarge
  have sm := R.squareLarge
  have p : 0<4*R.D := by omega
  have h : 5 ≤ n := (Nat.le_div_iff_mul_le p).mpr (by omega)
  have a : m < (n+1)*(4*R.D) := (Nat.div_lt_iff_lt_mul p).mp
    (by change n < n+1;omega)
  have c := Nat.mul_le_mul_left n d
  have e : n*(4*R.D) ≤ m := (Nat.le_div_iff_mul_le p).mp (Nat.le_refl _)
  have f : m+3 ≤ R.b*(4*n+7) := by
    rw [l]
    calc
      m+3 ≤ (n+1)*(4*R.D)+3 := by omega
      _ ≤ (R.D+1)*(4*n+7) := by ring_nf; omega
  have g : 4*n+7 < R.b^(n-2) := by
    have := R.linearGrowth (n-2) (by omega)
    omega
  have w := Nat.mul_le_mul_left R.b (Nat.le_of_lt g)
  have z := Nat.mul_le_mul (by omega : R.D ≤ R.b) (Nat.le_trans f w)
  rw [← Nat.mul_assoc,← Nat.pow_two,← Nat.pow_add,show 2+(n-2) = n by omega] at z
  refine ⟨by omega,z,?_,by omega⟩
  change R.D*n+2*R.D+1+n+4 ≤ m
  rw [Nat.mul_left_comm n 4,Nat.mul_comm n R.D] at e
  rw [Nat.mul_comm n R.D] at c
  omega

theorem unalignedLarge {X : Nat} (hx : R.b^R.B ≤ X) :
    ∃ L, 20*R.D*L ≤ X ∧ R.Rev (2*R.D) X (R.b^L) false := by
  obtain ⟨m,a,u⟩ := R.ilog X (Nat.lt_of_lt_of_le (R.pow_pos _) hx)
  have hm : R.B ≤ m := by
    by_cases h : R.B ≤ m
    · exact h
    have := R.pow_mono (by omega : m+1 ≤ R.B)
    omega
  let n := m/(4*R.D)
  obtain ⟨hn,g,t,l⟩ := R.largeLength hm
  let j := R.D*n+2*R.D+1
  have e : j+n+4 ≤ m := t
  change R.D*(m+3) ≤ R.b^n at g
  have w := R.coarse (n:= n) hn g j (Nat.le_refl _)
  change R.Rev ((j:Int)-(R.D*n:Nat)) _ _ false at w
  rw [show (j:Int)-(R.D*n:Nat)=2*R.D+1 by unfold j;omega] at w
  have r := R.powPivot (C:=2*R.D) (H:= X) (m+1)
    (by omega : X ≤ R.b^(m+1)+R.D*(m+3)) (by rw [Nat.mul_add,Nat.mul_add R.D m];omega) w
  have d := R.low
  have big := R.Blarge
  have sm := R.squareLarge
  refine ⟨R.b^(m-3),?_,?_⟩
  · have d' : 20*R.D ≤ R.b^3 := by change _ ≤ R.B;omega
    have q := Nat.mul_le_mul_right (R.b^(m-3)) d'
    rw [← Nat.pow_add,show 3+(m-3) = m by omega] at q
    omega
  have l1 := R.linearGrowth (m-3) (by omega)
  have p := Nat.pow_le_pow_left (by have := R.large;omega : 4 ≤ R.b) j
  have k := Nat.mul_le_mul p (Nat.le_of_lt (R.grows n))
  rw [← Nat.pow_add] at k
  have z := R.powStrict (by omega : j+n < m-3)
  have m1 := R.double (by omega : m+1 < R.b^(m-3))
  have m2 := R.double (by omega : 4^j*n < R.b^(m-3))
  exact R.revMono r (by omega) (by omega) (by omega)
end ZeroCycle.Short.Radix

-- ZeroCycle.Short.ShortGuard
namespace ZeroCycle.Short

def carryTick (d K i r : Nat) :=
  let j := K-1-i
  max (K-2) (upper d (d+1) (r-1) j) - ds (d+1) j

def carryLimit (d l u : Nat) :=
  min ((d-1)*(d*(l-u))) (if u=2 then (d+1)^2+2*d else (d+1)^u-1)

def carryTest (d l h u : Nat) :=
  let L := carryLimit d l u
  decide (L<(d+1)^4) && decide (scan (carryTick d (d*h)) L (d*h) 0 0 ≤ L)

def shortTests (d : Nat) :=
  carryTest d 4 4 2 && carryTest d 5 9 2 && carryTest d 10 17 3 &&
  carryTest d 18 26 4 && carryTest d 27 32 4 &&
  decide ((d+1)^3+2*(d+1)^2+2*d+1≤(d-1)*(d*28))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem carryTests (d : Nat) (hd : 5 ≤ d) (hu : d≤15) : shortTests d = true := by
  rcases (show d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 ∨ d=10 ∨ d=11 ∨ d=12 ∨ d=13 ∨ d=14 ∨ d=15 by omega) with
    h|h|h|h|h|h|h|h|h|h|h <;> subst d <;> decide +kernel

namespace Radix
variable (R : Radix)

def Guard (k : Nat) :=
  ∃ (U u : Nat) (f : Nat → Nat), U+1 ≤ R.b^k ∧ (∀ x < U, R.s x ≤ R.D*u) ∧
    U≤(R.D-1)*(R.D*(k-u)) ∧ u ≤ k ∧
    (∀ i < R.D*k, f i ≤ U ∧ R.D*k ≤ f i+2+R.s i) ∧
    ∀ i, i+1 < R.D*k → ∀ x < f (i+1), R.EqD x i → R.F x ≤ f i+R.s i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem finiteGuard {l h u k : Nat} (lo : l ≤ k) (hi : k ≤ h) (hk : 4 ≤ k) (hu : u≤4)
    (test : carryTest R.D l h u = true) (r : h≤32) : R.Guard k := by
  let U := carryLimit R.D l u
  simp only [carryTest,Bool.and_eq_true,decide_eq_true_eq] at test
  have p := R.pow_mono hk
  have d := R.low
  have a := R.base
  have g := R.Blarge
  have m := R.squareLarge
  have bnd := R.Llarge
  have fits : U < R.b^4 := by rw [a];exact test.1
  have e : U≤(R.D-1)*(R.D*(k-u)) := Nat.le_trans (Nat.min_le_left _ _)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
  have lmt := Nat.mul_le_mul_left R.D r
  obtain ⟨w,s,_,cap,z⟩ := scan_ok test.2 (Nat.le_refl _) (Nat.zero_add _)
  let f := fun i => w (R.D*h-i)
  have len := Nat.mul_le_mul_left R.D hi
  have step (i : Nat) (lt : i < R.D*k) :
      f i = max (R.D*h-2) (upper R.D R.b (f (i+1)-1) i)-R.s i := by
    have t := z (R.D*h-(i+1)) (by omega) (by omega)
    dsimp only [carryTick] at t
    rw [show R.D*h-(i+1)+1 = R.D*h-i by omega,show R.D*h-1-(R.D*h-(i+1)) = i by omega,
      ← R.base,R.ds_eq _ (by omega)] at t
    exact t
  have bound (i : Nat) : f i ≤ U := cap _ (by omega) (by omega)
  refine ⟨U,u,f,by omega,?_,e,by omega,fun i lt => ⟨bound _,by have := step _ lt;omega⟩,?_⟩
  · intro x hx
    have h : x<(if u=2 then R.b^2+2*R.D else R.b^u-1) := by
      unfold U carryLimit at hx
      rw [← R.base] at hx
      omega
    by_cases t : u=2
    · rw [if_pos t] at h
      subst u
      by_cases sm : x < R.b^2
      · exact R.lowDigits _ _ sm
      have v := R.prefixSum 1 2 (x-R.b^2) (by change _ < R.M;unfold M at *;omega)
      rw [Nat.one_mul,Nat.add_sub_of_le (by omega),R.small 1 R.nontriv] at v
      have j := R.s_div (x-R.b^2)
      have q := (Nat.div_lt_iff_lt_mul R.pos).mpr (by omega : x-R.b^2<2*R.b)
      rw [R.small ((x-R.b^2)/R.b) (by omega)] at j
      have := Nat.mod_lt (x-R.b^2) R.pos
      omega
    rw [if_neg t] at h
    exact R.lowDigits _ _ (by omega)
  intro i lt x hx ph
  have := bound (i+1)
  have := R.upper_ok ph (by omega : x ≤ f (i+1)-1) (by omega)
  have := step i (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem smallGuard {k : Nat} (hk : 4 ≤ k) (le : k≤32) : R.Guard k := by
  have p := carryTests R.D R.low R.maxD
  simp only [shortTests,Bool.and_eq_true] at p
  obtain ⟨⟨⟨⟨⟨a,c⟩,e⟩,g⟩,h⟩,_⟩ := p
  by_cases z : k≤4
  · exact R.finiteGuard hk z hk (by decide) a (by decide)
  by_cases w : k≤9
  · exact R.finiteGuard (by omega) w hk (by decide) c (by decide)
  by_cases v : k≤17
  · exact R.finiteGuard (by omega) v hk (by decide) e (by decide)
  by_cases s : k≤26
  · exact R.finiteGuard (by omega) s hk (by decide) g (by decide)
  exact R.finiteGuard (by omega) le hk (by decide) h (by decide)
end Radix
end ZeroCycle.Short

-- ZeroCycle.Short.Guards
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem guardOfRev {U u k : Nat} (h : R.Rev (-1) (R.D*k) U true)
    (room : U+2 ≤ R.b^k) (digits : U+1 ≤ R.b^u)
    (gap : U+1≤(R.D-1)*(R.D*(k-u))) (short : u ≤ k) : R.Guard k := by
  obtain ⟨f,g⟩ := h (-1) (by decide)
  refine ⟨U+1,u,fun i => f i+1,by omega,fun x hx => R.lowDigits _ _ (by omega),
    gap,short,?_,?_⟩
  · intro i _;have := g i;dsimp only;omega
  intro i _ x hx ph
  dsimp only at hx ⊢
  have := (g i).2.2 x (by omega) (fun _ => by rw [show (i:Int)-(-1)-1 = i by omega];exact ph)
  omega

theorem moderate {k : Nat} (hk : 33 ≤ k) (e : R.D*k ≤ R.B) : R.Guard k := by
  have g := carryTests R.D R.low R.maxD
  simp only [shortTests,Bool.and_eq_true,decide_eq_true_eq] at g
  have gap := g.2
  rw [← R.base] at gap
  have a := R.powPivot (C:=-1) (H:= R.D*k) 3 (by change R.D*k ≤ R.B+_;omega)
    (by have := R.squareLarge;omega) (R.revMono R.revOne.1 (by omega : (-1:Int)+1 ≤ 1)
      (Nat.le_refl _) (Nat.le_refl _))
  have := R.Blarge
  have := R.squareLarge
  have := R.Llarge
  have := R.low
  have := R.pow_mono (by omega : 4 ≤ k)
  have bnd := Nat.mul_le_mul_left (R.D-1) (Nat.mul_le_mul_left R.D (by omega : 28 ≤ k-4))
  unfold M B at *
  exact R.guardOfRev (u:=4) a (by omega) (by omega) (by omega) (by omega)

theorem carryLength (k p : Nat) (low : 3 ≤ p) (h : R.b^p ≤ R.D*k) : 8*(p+2)+2 ≤ k := by
  by_cases small : p=3
  · subst p
    change R.B≤_ at h
    have g := R.Blarge
    have m := R.squareLarge
    exact Nat.le_of_mul_le_mul_left (by omega : R.D*42 ≤ R.D*k) R.dPos
  have d := R.base
  have e := R.pow_pos (p-1)
  have t : R.b*R.b^(p-1) = R.b^p := by
    rw [Nat.mul_comm,← Nat.pow_succ,show (p-1).succ = p by omega]
  have m : k > R.b^(p-1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:= R.D)
    have q := congrArg (fun x => x*R.b^(p-1)) d

    rw [Nat.succ_mul] at q
    omega
  have := R.linearGrowth (p-1) (by omega)
  omega

theorem gapArithmetic (k p : Nat) (l : 8*(p+2)+2 ≤ k) :
    (R.b+1)*(R.D*k)+2 ≤ 2*((R.D-1)*(R.D*(k-(p+2)))) := by
  have d := R.low
  have q := R.base
  have a := Nat.mul_le_mul_left R.D l
  have b1 := Nat.mul_le_mul_left (R.D-4) a
  have b2 := Nat.mul_le_mul_right (R.D*(p+2)) (by omega : 2*(R.D-1)≤8*(R.D-4))
  have t := Nat.le_mul_of_pos_left (R.D*2) (by omega : 0 < R.D-4)
  rw [Nat.mul_add R.D, Nat.mul_left_comm R.D 8,Nat.mul_add (R.D-4),
    Nat.mul_left_comm (R.D-4) 8] at b1
  rw [Nat.mul_assoc 2,Nat.mul_assoc 8] at b2
  rw [Nat.mul_sub R.D k (p+2),Nat.mul_sub (R.D-1) (R.D*k) (R.D*(p+2))]
  rw [Nat.sub_mul R.D 4 (R.D*k)] at b1
  rw [Nat.sub_mul R.D 1 (R.D*k),Nat.one_mul,q,Nat.add_mul,Nat.add_mul]
  omega

theorem guards (k : Nat) (hk : 4 ≤ k) : R.Guard k := by
  by_cases tiny : k≤32
  · exact R.smallGuard hk tiny
  by_cases sm : R.D*k ≤ R.B
  · exact R.moderate (by omega) sm
  obtain ⟨p,l,r⟩ := R.ilog (R.D*k) (Nat.mul_pos R.dPos (by omega))
  have low : 3 ≤ p := by
    by_cases t : p+1≤3
    · have a : R.b^(p+1) ≤ R.B := R.pow_mono t;omega
    omega
  have e := R.carryLength k p low l
  have f := R.gapArithmetic k p e
  have g := R.carryAligned p low
  have d := R.low
  have q := R.base
  have w := R.pow_pos p
  have bnd := R.pow_mono (by omega : p+2 ≤ k)
  have j := R.double (by omega : p+1 < p+2)
  have v := R.double (by omega : p < p+1)
  have aux {P : Nat} (small : R.D*k ≤ P) (hi : P ≤ R.b^(p+1)) (s : R.s P≤2)
      (slope : 2*(P+R.b^p) ≤ (R.b+1)*(R.D*k)) : R.Guard k := by
    apply R.guardOfRev (k:= k) (U:= P+R.b^p) (u:= p+2) _ (by omega) (by omega) (by omega) (by omega)
    apply R.pivotRev (by omega : R.D*k ≤ P+R.D*(p+1))
    · intro x hx
      have := R.lowDigits (p+1) x (by omega)
      unfold F;omega
    exact R.revMono g (by omega) (Nat.le_refl _) (Nat.le_refl _)
  by_cases lt : R.D*k≤2*R.b^p
  · have u := R.prefixSum 2 p 0 w
    rw [Nat.add_zero,R.small 2 (by omega),R.s_zero,Nat.add_zero] at u
    have m := Nat.mul_le_mul (by omega : 6 ≤ R.b+1) l
    exact aux lt (by omega) (by omega) (by omega)
  have m := Nat.mul_le_mul_left (R.b+1) (by omega : 2*R.b^p ≤ R.D*k)
  rw [Nat.mul_left_comm (R.b+1) 2,Nat.add_mul] at m
  have pwr : R.b*R.b^p = R.b^(p+1) := by rw [Nat.mul_comm,← Nat.pow_succ]
  exact aux (Nat.le_of_lt r) (Nat.le_refl _) (by rw [R.powSum];omega) (by omega)
end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Boundary
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem separate (m d i v : Nat) (hd : d ≤ R.D) (hlt : i < v) (hv : v < d*R.b^m) :
    ∃ k p : Nat, p*R.b^k ≤ i ∧ i < (p+1)*R.b^k ∧ (p+1)*R.b^k ≤ v ∧
      (p+1)*R.b^k+R.b^k ≤ d*R.b^m ∧ R.s (p+1) = R.s p+1 ∧ R.s p+1 ≤ R.s v := by
  have g := R.base
  induction m generalizing i v with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at hv
    refine ⟨0,i,?_⟩
    simp only [Nat.pow_zero,Nat.mul_one,R.small (i+1) (by omega),R.small i (by omega),R.small v (by omega)]
    simp;omega
  | succ m ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc] at hv ⊢
    have l := Nat.div_add_mod i R.b
    have u := Nat.div_add_mod v R.b
    have r := Nat.mod_lt v R.pos
    by_cases h : i/R.b = v/R.b
    · refine ⟨0,i,?_⟩
      have a := R.s_div i
      have h' := R.s_div v
      have c := R.digit (i/R.b) (i%R.b+1) (by rw [h] at l;omega)
      rw [show R.b*(i/R.b)+(i%R.b+1) = i+1 by omega] at c
      rw [h] at l a c
      simp only [Nat.pow_zero,Nat.mul_one]
      omega
    have klt : i/R.b ≤ v/R.b := (Nat.le_div_iff_mul_le R.pos).mpr (by rw [Nat.mul_comm];omega)
    obtain ⟨k,p,lo,hi,e,t,hp,hs⟩ := ih (i/R.b) (v/R.b) (by omega)
      ((Nat.div_lt_iff_lt_mul R.pos).mpr hv)
    have l' := (Nat.le_div_iff_mul_le R.pos).mp lo
    have h' := (Nat.div_lt_iff_lt_mul R.pos).mp hi
    have e' := (Nat.le_div_iff_mul_le R.pos).mp e
    have t' := Nat.mul_le_mul_right R.b t
    rw [Nat.add_mul] at t'
    refine ⟨k+1,p,?_,?_,?_,?_,hp,by rw [R.s_div v];omega⟩
    · rw [Nat.pow_succ,← Nat.mul_assoc];exact l'
    · rw [Nat.pow_succ,← Nat.mul_assoc];exact h'
    · rw [Nat.pow_succ,← Nat.mul_assoc];exact e'
    rw [Nat.pow_succ,← Nat.mul_assoc]
    exact t'

theorem leftDigits {p k t : Nat} (ht : p*R.b^k ≤ t) (hc : t<(p+1)*R.b^k) :
    R.s t + R.s ((p+1)*R.b^k-1-t) = R.s p+R.D*k := by
  rw [Nat.succ_mul] at hc ⊢
  have e := R.prefixSum p k (t-p*R.b^k) (by omega)
  rw [show p*R.b^k+(t-p*R.b^k) = t by omega] at e
  have c := R.complement k (t-p*R.b^k) (by omega)
  rw [show R.b^k-1-(t-p*R.b^k) = p*R.b^k+R.b^k-1-t by omega] at c
  omega

def Follows (v : Nat → Nat) (l : Nat) :=
  ∀ i, l ≤ i → v (i+1) = R.F (v i)+1-R.s i
def Safe (v : Nat → Nat) (l n : Nat) :=
  ∀ i, l ≤ i → i < n → R.s i ≤ R.F (v i)+1

theorem nextAligned {v : Nat → Nat} {l i : Nat} (h : R.Follows v l) (hl : l ≤ i)
    (al : R.EqD (v i) i) (ok : R.s i ≤ R.F (v i)+1) : R.EqD (v (i+1)) (i+1:Nat) := by
  have g := h i hl
  obtain ⟨m,e⟩ := al
  obtain ⟨q,t⟩ := R.sDiff i
  obtain ⟨r,u⟩ := R.sDiff (v i)
  unfold F at *
  exact ⟨m+m+r-q,by rw [Int.mul_sub,Int.mul_add,Int.mul_add];omega⟩

theorem along {v : Nat → Nat} {l t i : Nat} (h : R.Follows v l) (hl : l ≤ t)
    (al : R.EqD (v t) t) (hi : t ≤ i) (safe : R.Safe v t i) : R.EqD (v i) i := by
  induction hi with
  | refl => exact al
  | @step j hj ih =>
    change t ≤ j at hj
    exact R.nextAligned h (by omega) (ih (fun s a u => safe s a (by omega))) (safe _ hj (by omega))

theorem prepend {v : Nat → Nat} {t i : Nat} (h : R.s t ≤ R.F (v t)+1) (q : R.Safe v (t+1) i) :
    R.Safe v t i := by
  intro j l u
  by_cases e : j = t
  · exact e.symm ▸ h
  exact q j (by omega) u

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.CarryEnd
namespace ZeroCycle.Short.Radix
variable (R : Radix)

def Recovered (v : Nat → Nat) (l n : Nat) :=
  ∃ t, l ≤ t ∧ t ≤ n ∧ t ≤ v t ∧ R.Safe v l t

theorem backStep {v : Nat → Nat} {t n : Nat} (h : R.s t ≤ R.F (v t)+1)
    (g : R.Recovered v (t+1) n) : R.Recovered v t n := by
  obtain ⟨i,l,u,a,s⟩ := g
  exact ⟨i,by omega,u,a,R.prepend h s⟩

theorem finishAt {v : Nat → Nat} {t n : Nat} (l : t ≤ n) (a : t ≤ v t) :
    R.Recovered v t n := ⟨t,by omega,l,a,fun i h h' => by omega⟩

theorem carryEnd {k p C l U u : Nat} {v : Nat → Nat}
    (hp : R.s (p+1) = R.s p+1) (hc : C=(p+1)*R.b^k)
    (hs : R.Follows v l) (hl : l ≤ C) (hbound : C ≤ v C+U) (ha : R.EqD (v C) C)
    (room : U+1 ≤ R.b^k) (digits : ∀ x < U, R.s x ≤ R.D*u)
    (gap : U≤(R.D-1)*(R.D*(k-u))) (short : u ≤ k) (len : R.D ≤ R.b^k) :
    R.Recovered v C (C+R.b^k) := by
  let δ := R.D*(k-u)
  have de : δ+R.D*u = R.D*k := by
    unfold δ;rw [← Nat.mul_add,Nat.sub_add_cancel short]
  have cap : U ≤ (R.D-1)*δ := gap
  have big := R.low
  have eq : C = p*R.b^k+R.b^k := by rw [hc,Nat.succ_mul]
  have aux (n j : Nat) (e : j+n = R.D-1) (a : R.EqD (v (C+j)) (C+j:Nat))
      (hb : C+j+j*δ ≤ v (C+j)+U) : R.Recovered v (C+j) (C+R.b^k) := by
    induction n generalizing j with
    | zero =>
      rw [Nat.add_zero] at e
      subst j
      exact R.finishAt (by omega) (by omega)
    | succ n ih =>
      by_cases met : C+j ≤ v (C+j)
      · exact R.finishAt (by omega) met
      have lag := a.symm.step (by omega)
      have left : v (C+j) < C := by omega
      let x := C-1-v (C+j)
      have hx : x < U := by unfold x;omega
      have d := R.leftDigits (p:= p) (k:= k) (t:= v (C+j)) (by omega) (by omega)
      rw [← hc] at d
      change R.s (v (C+j))+R.s x=_ at d
      have clk : R.s (C+j) = R.s p+1+j := by
        rw [hc,R.prefixSum _ _ _ (by omega),hp,R.small j (by have := R.base;omega)]
      have t := digits x hx
      have safe : R.s (C+j) ≤ R.F (v (C+j))+1 := by unfold F;omega
      have next := R.nextAligned hs (by omega) a safe
      have raw : v (C+j)+δ ≤ v (C+j+1)+j := by
        have := hs (C+j) (by omega)
        unfold F at *
        omega
      have q : R.EqD ((v (C+j):Int)+δ+1) (v (C+j+1)) := by
        obtain ⟨m,g⟩ := a
        obtain ⟨r,h⟩ := next
        exact ⟨m+(k-u:Nat)-r,by rw [Int.mul_sub,Int.mul_add];unfold δ;omega⟩
      have faster : v (C+j)+δ+1 ≤ v (C+j+1) := by
        by_cases z : v (C+j+1) < v (C+j)+δ+1
        · have := q.step (by omega);omega
        omega
      apply R.backStep safe
      apply ih (j+1) (by omega) next
      rw [← Nat.add_assoc C,Nat.succ_mul]
      omega
  exact aux (R.D-1) 0 (by omega) ha (by simp;exact hbound)

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Carry
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem beforeCarry {k p C l U t j u : Nat} {v : Nat → Nat} {f : Nat → Nat}
    (hp : R.s (p+1) = R.s p+1) (hc : C=(p+1)*R.b^k)
    (hs : R.Follows v l) (hl : l ≤ t) (ht : t+j = C) (bound : C ≤ v t+f j)
    (al : R.EqD (v t) t) (size : ∀ i ≤ j, f i ≤ U)
    (step : ∀ i < j, ∀ x < f (i+1), R.EqD x i → R.F x ≤ f i+R.s i)
    (room : U+1 ≤ R.b^k) (digits : ∀ x < U, R.s x ≤ R.D*u)
    (gap : U≤(R.D-1)*(R.D*(k-u))) (short : u ≤ k) (len : R.D ≤ R.b^k) :
    R.Recovered v t (C+R.b^k) := by
  induction j generalizing t with
  | zero =>
    rw [Nat.add_zero] at ht
    subst t
    have := size 0 (by omega)
    exact R.carryEnd hp hc hs hl (by omega) al room digits gap short len
  | succ j ih =>
    by_cases met : t ≤ v t
    · exact R.finishAt (by omega) met
    have lo := size (j+1) (by omega)
    have hi := size j (by omega)
    have eq : C = p*R.b^k+R.b^k := by rw [hc,Nat.succ_mul]
    have a := R.leftDigits (p:= p) (k:= k) (t:= v t) (by omega) (by omega)
    have d := R.leftDigits (p:= p) (k:= k) (t:= t) (by omega) (by omega)
    rw [← hc] at a d
    rw [show C-1-t = j by omega] at d
    let x := C-1-v t
    have ph : R.EqD x j := by
      obtain ⟨n,e⟩ := al
      exact ⟨-n,by rw [Int.mul_neg]; unfold x;omega⟩
    have bnd := step j (by omega) x (by unfold x;omega) ph
    unfold F x at bnd
    have e : C+R.s t ≤ R.F (v t)+1+f j := by unfold F;omega
    have safe : R.s t ≤ R.F (v t)+1 := by omega
    exact R.backStep safe (ih (t:= t+1) (by omega) (by omega) (by rw [hs t hl];omega)
      (R.nextAligned hs hl al safe) (fun i a => size i (by omega)) (fun i a => step i (by omega)))

theorem largeLoss {k p C l t j : Nat} {v : Nat → Nat} (hk : 4 ≤ k)
    (hp : R.s (p+1) = R.s p+1) (hc : C=(p+1)*R.b^k)
    (hs : R.Follows v l) (hl : l ≤ t) (ht : t+j = C) (bound : C+R.s j+2 ≤ v t+R.D*k) (hj : j < R.D*k)
    (al : R.EqD (v t) t) : R.Recovered v t (C+R.b^k) := by
  obtain ⟨U,u,f,room,digits,gap,short,size,step⟩ := R.guards k hk
  have len : R.D ≤ R.b^k := by
    have := R.pow_mono (by omega : 1 ≤ k)
    rw [Nat.pow_one] at this
    have := R.base
    omega
  have := size j hj
  exact R.beforeCarry (f:= f) hp hc hs hl ht (by omega) al
    (fun i hi => (size i (by omega)).1)
    (fun i hi => step i (by omega)) room digits gap short len

theorem smallLoss {p C l t j : Nat} {v : Nat → Nat} (hp : R.s (p+1) = R.s p+1)
    (hc : C=(p+1)*R.b^3) (hs : R.Follows v l) (hl : l ≤ t) (ht : t+j = C)
    (bound : t ≤ v t+R.D) (al : R.EqD (v t) t) (hj : j < R.D) :
    R.Recovered v t (C+R.b^3) := by
  let f := fun i : Nat => if i=0 then 2*R.D else R.D+i
  have d := R.low
  have q := R.base
  have m := R.squareLarge
  have g := R.Blarge
  change 6*R.M ≤ R.b^3 at g
  apply R.beforeCarry (U:=2*R.D) (u:=2) (f:= f) hp hc hs hl ht _ al _ _ (by omega) _ _ (by omega) (by omega)
  · unfold f; split <;> omega
  · intro i hi;unfold f;split <;> omega
  · intro i hi x hx a
    unfold f at *
    rw [if_neg (by omega : i+1≠0)] at hx
    have p : R.EqD x ((R.D+i:Nat):Int) := by
      obtain ⟨n,e⟩ := a
      exact ⟨n-1,by rw [Int.mul_sub,Int.mul_one];omega⟩
    have l := R.monotone p (by omega) (by omega)
    rw [R.small i (by omega)]
    by_cases z : i=0
    · subst i;rw [if_pos rfl]
      unfold F at l ⊢
      rw [Nat.add_zero,R.small R.D (by omega)] at l
      omega
    rw [if_neg z]
    have bnd := R.digit 1 (i-1) (by omega)
    rw [Nat.mul_one,show R.b+(i-1) = R.D+i by omega,R.small 1 (by omega)] at bnd
    unfold F at *
    omega
  · intro x hx;exact R.lowDigits 2 x (by change x < R.M;omega)
  have := Nat.mul_le_mul_right R.D (show 2 ≤ R.D-1 by omega)
  rw [show 3-2=1 by decide,Nat.mul_one]
  omega

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.ReturnTheorem
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem advanceCheckpoint {m d : Nat} (hd : d ≤ R.D)
    {v : Nat → Nat} {start : Nat} (hs : R.Follows v start) (t : Nat) (hl : start ≤ t)
    (al : R.EqD (v t) t) (ht : t ≤ v t) (hv : v t < d*R.b^m) :
    ∃ i, t < i ∧ i ≤ d*R.b^m ∧ i ≤ v i ∧ R.Safe v t i := by
  have hsafe : R.s t ≤ R.F (v t)+1 := by have := R.s_self t;unfold F;omega
  by_cases h : t+1 ≤ v (t+1)
  · exact ⟨t+1,by omega,by omega,h,R.prepend hsafe (fun i l r => by omega)⟩
  have gt : t < v t := by
    have e := hs t hl
    by_cases he : v t = t
    · unfold F at e;rw [he] at e;omega
    omega
  have gap := al.step (by omega)
  have next := R.nextAligned hs hl al hsafe
  have lag := next.symm.step (by omega)
  obtain ⟨k,p,lo,hi,r,w,hp,hs'⟩ := R.separate m d _ _ hd gt hv
  let C := (p+1)*R.b^k
  let j := C-1-t
  have a := R.leftDigits lo hi
  change R.s t+R.s j=_ at a
  have e := hs t hl
  unfold F at e
  have size := R.low
  have hk : 3 ≤ k := by
    by_cases l : k≤2
    · have := Nat.mul_le_mul_left R.D l;omega
    omega
  have g : R.Recovered v (t+1) (C+R.b^k) := by
    by_cases small : k=3
    · subst k
      have p' : t+1 ≤ v (t+1)+R.D := by
        by_cases low : v (t+1)+R.D < t+1
        · have ex : R.EqD ((v (t+1):Int)+R.D) ((t+1:Nat):Int) := by
            obtain ⟨m,z⟩ := next
            exact ⟨m+1,by rw [Int.mul_add,Int.mul_one];omega⟩
          have := ex.symm.step (by omega)
          omega
        omega
      have close : v t ≤ t+R.D := by
        by_cases high : t+R.D < v t
        · have x : R.EqD (v t) ((t:Int)+R.D) := by
            obtain ⟨m,w⟩ := al
            exact ⟨m-1,by rw [Int.mul_sub,Int.mul_one];omega⟩
          have := x.step (by omega)
          omega
        omega
      exact R.smallLoss hp (C:= C) rfl hs (by omega) (j:= j) (by unfold j C;omega)
        p' next (by unfold j C;omega)
    exact R.largeLoss (by omega : 4 ≤ k) hp (C:= C) rfl hs (by omega : start ≤ t+1)
      (j:= j) (by unfold j C;omega) (by unfold C;omega) (by unfold j C;omega) next
  obtain ⟨i,l,u,q,s⟩ := g
  unfold C at u
  exact ⟨i,l,by omega,q,R.prepend hsafe s⟩

theorem alignedReturn {m d : Nat} (hd : d ≤ R.D)
    {v : Nat → Nat} {start : Nat} (hs : R.Follows v start) (t : Nat) (hl : start ≤ t)
    (al : R.EqD (v t) t) (ht : t ≤ v t) (hb : t ≤ d*R.b^m) :
    ∃ i, t ≤ i ∧ i ≤ d*R.b^m ∧ d*R.b^m ≤ v i ∧ R.Safe v t i := by
  generalize eq : d*R.b^m-t = fuel
  induction fuel using Nat.strongRecOn generalizing t with
  | ind fuel ih =>
  by_cases h : d*R.b^m ≤ v t
  · exact ⟨t,by omega,hb,h,fun i l r => by omega⟩
  obtain ⟨i,l,r,u,w⟩ := R.advanceCheckpoint hd hs t hl al ht (by omega : v t < d*R.b^m)
  obtain ⟨j,a,g,c,p⟩ := ih (d*R.b^m-i) (by omega) i (by omega) (R.along hs hl al (by omega) w) u r rfl
  refine ⟨j,by omega,g,c,?_⟩
  intro z hz hz'
  by_cases he : z < i
  · exact w z hz he
  exact p z (by omega) hz'

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Stage
namespace ZeroCycle.Short.Radix
variable (R : Radix)

variable {R} {k N c M K e U : Nat} {y : Nat → Int}

theorem mainTrack {s : R.Setup k N c M K e U} (tr : TraceBounds s y) :
    R.Track k M U (fun i => (M:Int)-1-y (M+N-i)) := by
  have p := R.low
  have d := R.base
  have l := s.bounds
  have a := s.hc
  have eq := s.hm
  apply makeTrack tr _ (by omega) _ _ _ _ (by omega)
  · rw [Nat.succ_mul,Nat.mul_assoc]
    omega
  · rw [Int.natCast_add]
    have g := R.digitPhase M
    rw [s.pc] at g
    have h := R.powPhase k
    rw [← s.hn] at h
    exact g.add h
  · intro i hi
    rw [eq,← Nat.succ_mul]
    exact R.pairedClock s.hn (by omega) _ (by omega)
  have h := R.powSum k
  rw [← s.hn] at h
  rwa [Nat.add_sub_cancel_left]

theorem outerTrack {s : R.Setup k N R.D M K e U} (tr : TraceBounds s y) :
    R.Track k M U (fun i => (M:Int)-1-y ((2*R.D+1)*N-i)) := by
  have p := R.low
  have d := R.base
  have l := s.bounds
  have eq := s.hm
  have q : (2*R.D+1)*N=2*M+N := by rw [Nat.succ_mul,Nat.mul_assoc,← eq]
  have lt : N < M := by
    have := Nat.mul_le_mul_right N p
    omega
  apply makeTrack tr _ (by omega) (by omega) _ _ _ (by omega)
  · have a := R.digitPhase M
    rw [s.pc] at a
    obtain ⟨m,u⟩ := a
    obtain ⟨n,e⟩ := R.powPhase k
    rw [← s.hn] at e
    exact ⟨m+m+n+1,by rw [Int.mul_add,Int.mul_add,Int.mul_add,Int.mul_one];omega⟩
  · intro i hi
    exact R.pairedOuter s.hn i (by omega)
  have a : (2*R.D+1)*N-M = R.b^(k+1) := by rw [R.prefixPower k,← s.hn,← eq];omega
  rw [a,R.powSum]

variable (R)
def path (l x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => if i < l then x else R.F (path l x i)+1-R.s i

theorem pathStart (l x : Nat) : R.path l x l = x := by
  cases l with
  | zero => rfl
  | succ l => rw [path,if_pos (by omega)]

def Inside (v : Nat → Int) (M : Nat) (i : Nat) := 0 ≤ v i ∧ v i < M

theorem force {d m l M : Nat} {v : Nat → Int} (eq : M = d*R.b^m) (hd : d ≤ R.D)
    (h : ∀ i, l ≤ i → i < M → Inside v M i → v (i+1)+R.s i=(R.F (v i).toNat:Int)+1)
    (ready : R.EqD (v l) l) (hl : l ≤ M) (hc : (l:Int) ≤ v l) :
    ∃ i, l ≤ i ∧ i ≤ M ∧ (M:Int) ≤ v i := by
  let w := R.path l (v l).toNat
  have f : R.Follows w l := by
    intro i hi
    unfold w
    rw [path,if_neg (by omega)]
  have p : w l=(v l).toNat := R.pathStart _ _
  have a : R.EqD (w l) l := by
    rw [p,show ((v l).toNat:Int) = v l by omega]
    exact ready
  obtain ⟨j,u,r,g,safe⟩ := R.alignedReturn hd f l (by omega) a (by omega) (by omega : l ≤ d*R.b^m)
  by_cases ex : ∃ i, l ≤ i ∧ i ≤ M ∧ (M:Int) ≤ v i
  · exact ex
  have ub (i : Nat) (hi : l ≤ i) (hb : i ≤ M) : v i < M := by
    by_cases hx : (M:Int) ≤ v i
    · exact (ex ⟨i,hi,hb,hx⟩).elim
    omega
  have matchPath (i : Nat) (hi : l ≤ i) (hj : i ≤ j) : v i = w i := by
    induction hi with
    | refl => omega
    | @step i hi ih =>
      change l ≤ i at hi
      have t := ih (by omega)
      have c := h i hi (by omega) ⟨by omega,ub i hi (by omega)⟩
      rw [show (v i).toNat = w i by omega] at c
      have hstep := f i hi
      have hs := safe i hi hj
      change v (i+1) = w (i+1)
      omega
  exact ⟨j,u,by omega,by have := matchPath j u (by omega);omega⟩
end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Suffix
namespace ZeroCycle.Short.Radix
variable (R : Radix)

variable {R} {k M U c l : Nat} {v : Nat → Int}

theorem Track.forced (h : R.Track k M U v) (eq : M = c*R.b^k)
    (hc : c ≤ R.D) (hl : l ≤ M) (p : (l:Int) ≤ v l) :
    ∃ i, l ≤ i ∧ i ≤ M ∧ (M:Int) ≤ v i :=
  R.force eq hc (fun i _ hi a => h.diag i hi a.1 a.2) (h.phase _ hl) hl p

theorem Track.suffix (h : R.Track k M U v) (eq : M = c*R.b^k)
    (hc : c ≤ R.D) (final : Inside v M M) :
    ∃ j, 1 ≤ j ∧ j ≤ M ∧ (∀ i, j ≤ i → i ≤ M → Inside v M i) ∧
      v j≤((3*(R.D*k):Nat):Int) ∧ (k = R.k₀ → M = R.b^k → v j ≤ R.H) ∧
      R.Diagonal j M (fun i => (v i).toNat) ∧ R.InPhase j M (fun i => (v i).toNat) ∧
      ∀ i, j ≤ i → i ≤ M → (v i).toNat < i := by
  obtain ⟨j,_,hj,g,w⟩ := latest (Inside v M) (Nat.zero_le M) final
  have no (i : Nat) (a : j ≤ i) (u : i ≤ M) : v i < i := by
    by_cases yes : (i:Int) ≤ v i
    · obtain ⟨t,m,l,r⟩ := h.forced eq hc u yes
      have := (w t (by omega) l).2
      omega
    omega
  have pos : 1 ≤ j := by have := no j (by omega) hj;have := (w _ (by omega) hj).1;omega
  have out := g.resolve_left (by omega)
  unfold Inside at out
  have re := h.restart (j-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel pos] at re
  refine ⟨j,pos,hj,w,re.1,re.2,?_,?_,?_⟩
  · intro i a u
    have e := w i a (by omega)
    have t := h.diag i u e.1 e.2
    have := (w (i+1) (by omega) u).1
    dsimp only
    omega
  · intro i a u
    have := (w i a u).1
    rw [show ((v i).toNat:Int) = v i by omega]
    exact h.phase _ u
  intro i a u
  have := no i a u
  omega

theorem Track.single (h : R.Track k M U v) (eq : M = R.b^k) (hk : 5 ≤ k)
    (small : k = R.k₀) : v M = M ∨ v M ≤ R.H := by
  by_cases inside : Inside v M M
  · obtain ⟨j,_,a,_,_,f,g,p,t⟩ := h.suffix (c:=1) (by rw [Nat.one_mul,eq])
      R.dPos inside
    have bnd := R.longLag (n:= k) g p (by have := f small eq;omega) (.inl t) a (by omega)
    have := bnd.2 eq
    omega
  unfold Inside at inside
  have := h.last
  omega

theorem Track.intermediate (h : R.Track k M U v) (eq : M = R.b^k)
    (hk : R.p₀ ≤ k) (sz : 3*(R.D*k) = R.trapH) : v M = M ∨ v M ≤ R.P := by
  by_cases inside : Inside v M M
  · subst M
    obtain ⟨j,_,a,_,f,_,g,p,t⟩ := h.suffix (c:=1) (Nat.one_mul _).symm
      R.dPos inside
    have := R.trap hk a g p t (by omega)
    omega
  unfold Inside at inside
  have := h.last
  have q : 0 < R.P := R.pow_pos _
  omega

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Tail
namespace ZeroCycle.Short.Radix
variable (R : Radix)

variable {R} {k N c M K e U : Nat}

theorem Setup.tailTime (s : R.Setup k N c M K e U) : N≤(2*R.D+1)*N ∧ N < R.U K := by
  have p := Nat.le_mul_of_pos_left N (show 0<2*R.D+1 by omega)
  have := s.time
  omega

theorem Setup.lastDigit (s : R.Setup k N c M K e U) : R.s N=1 := by rw [s.hn,R.powSum]

theorem tailUpdate {s : R.Setup k N c M K e U} {y : Nat → Int} (tr : TraceBounds s y)
    (i j : Nat) (eq : i+j+1 = N) (_neg : y (i+1) < M)
    (w : Nat) (hw : (w:Int) = M-1-y (i+1)) (small : w < N) :
    (M:Int)-1-y i=(R.F w:Int)-(R.s j+(c-1):Nat) := by
  have mn := s.bounds
  have c' := s.hc
  have cl := R.dPos
  have h := s.hn
  have g := R.complement k j (by omega)
  rw [show R.b^k-1-j = i by omega] at g
  have u := R.pairedState (c:= c) s.hn (by omega) (by omega) w (by rw [← s.hm];omega)
  rw [← s.hm,show M-1-w=(y (i+1)).toNat by omega] at u
  have := s.tailTime
  rw [tr.steps i (by omega)]
  unfold update F
  rw [if_pos (by omega : 0 ≤ y (i+1))]
  omega

theorem tailHigh {s : R.Setup k N c M K e U} {y : Nat → Int} (tr : TraceBounds s y)
    (i : Nat) (hi : i < N) (pos : (M:Int) ≤ y (i+1)) :
    (M:Int)-1-y i ≤ (R.s i:Int)-2 := by
  have := s.bounds
  have t := R.s_pos (y (i+1)).toNat (by omega)
  have := s.tailTime
  rw [tr.steps i (by omega)]
  unfold update
  rw [if_pos (by omega : 0 ≤ y (i+1))]
  omega

theorem tailBound {s : R.Setup k N c M K e U} {y : Nat → Int} (tr : TraceBounds s y)
    {H V : Nat} {flag : Bool} (clock : R.Orbit H V 0 (c-1) 0 flag)
    (floor : R.D*k+3 ≤ H) (sm : V < N)
    (near : (M:Int)-1-y N = M ∨ (M:Int)-1-y N ≤ H)
    (t : Nat) (ht : t < N) : (M:Int)-1-y t ≤ V := by
  obtain ⟨f,hf⟩ := clock
  let w := fun j => ((M:Int)-1-y (N-j)).toNat
  have p := s.tailTime
  have m := s.bounds
  have hl := s.kl
  have ce := s.he
  have d := R.low
  have cl := s.hc
  have h := s.hn
  have aux (j : Nat) (hj : j ≤ N) : f j (w j) ∨ j=0 ∧ y N= -1 := by
    induction j with
    | zero =>
      rcases near with n|n
      · exact .inr ⟨rfl,by omega⟩
      exact .inl ((hf 0 (by omega)).1 _ (by unfold w;rw [Nat.sub_zero];omega))
    | succ j ih =>
      apply Or.inl
      let i := N-(j+1)
      have eq : i+j+1 = N := by unfold i;omega
      have hi : N-j = i+1 := by omega
      have a := hf j (by omega)
      have g := hf (j+1) (by omega)
      have l := R.lowInclusive (x:= i+e) (by have := s.hk;omega : 1 ≤ k) (by omega)
      change f (j+1) ((M:Int)-1-y i).toNat
      rcases ih (by omega) with r|⟨e',u⟩
      · have bnd := a.2.1 _ r
        have t : w j = ((M:Int)-1-y (i+1)).toNat := by unfold w;rw [hi]
        by_cases low : y (i+1) < M
        · have eqw : (w j:Int) = M-1-y (i+1) := by omega
          have he := tailUpdate tr i j eq low _ eqw (by omega)
          by_cases z : (M:Int)-1-y i<0
          · exact g.1 _ (by omega)
          apply a.2.2 _ r
          · intro _
            obtain ⟨u,l⟩ := tr.phase (i+1) (by omega)
            obtain ⟨q,z⟩ := R.digitPhase M
            rw [s.pc] at z
            obtain ⟨n,t⟩ := R.digitPhase N
            rw [s.lastDigit] at t
            exact ⟨q-u-n,by rw [Int.mul_sub,Int.mul_sub];omega⟩
          omega
        have b1 := tailHigh tr i (by omega) (by omega)
        have b2 := R.lowDigits k i (by omega)
        exact g.1 _ (by omega)
      rw [tr.steps _ (by omega),show i+1 = N by omega,u]
      unfold update
      rw [if_neg (by decide),show (-1-(-1:Int)).toNat=0 by decide,R.s_zero]
      apply g.1;omega
  have r := (aux (N-t) (by omega)).resolve_right (by omega)
  have u := (hf _ (Nat.zero_le _)).2.1 _ r
  unfold w at u
  rw [show N-(N-t) = t by omega] at u
  omega
end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Copy
namespace ZeroCycle.Short.Radix
variable (R : Radix)

def offset (c k : Nat) := c*R.b^(k-1)

variable {R} {k N c M K e U : Nat}

theorem Setup.offsetTime (s : R.Setup k N c M K e U) :
    R.offset c k + R.b^(k-1) ≤ N := by
  have h := s.hk
  have d := R.low
  have := s.hc
  have m := Nat.mul_le_mul_right (R.b^(k-1)) (by have := R.base;omega : c+1 ≤ R.b)
  rw [Nat.succ_mul,Nat.mul_comm R.b,← Nat.pow_succ,show (k-1).succ = k by omega,← s.hn] at m
  exact m

theorem Setup.offsetDigits (s : R.Setup k N c M K e U) (i : Nat) (hi : i < R.b^(k-1)) :
    R.s (R.offset c k+i) = c+R.s i := by
  have := s.hc
  have := R.low
  have := R.base
  unfold offset
  rw [R.prefixSum _ _ _ hi,R.small c (by omega)]

theorem copyPhase {s : R.Setup k N c M K e U} {y : Nat → Int} (tr : TraceBounds s y)
    (i : Nat) (hi : i < R.b^(k-1)) :
    R.EqD (y (R.offset c k+i)-M) ((i:Int)-2) := by
  have a := s.offsetTime
  have m := s.tailTime
  obtain ⟨j,l⟩ := tr.phase (R.offset c k+i) (by omega)
  obtain ⟨q,p⟩ := R.digitPhase M
  have d := s.offsetDigits 0 (R.pow_pos _)
  rw [R.s_zero,Nat.add_zero] at d
  obtain ⟨w,h⟩ := R.digitPhase (R.offset c k)
  rw [d] at h
  rw [s.pc] at p
  exact ⟨w+j-q,by rw [Int.mul_sub,Int.mul_add];omega⟩

theorem copy {s : R.Setup k N c M K e U} {y : Nat → Int} (tr : TraceBounds s y)
    {n : Nat} (hn : n < R.b^(k-1)) (lo : ∀ i < N, (M:Int)-1-y i < N) :
    R.Trace (R.param k) 0 n (fun i => y (R.offset c k+i)-M) := by
  intro i hi
  have a := s.offsetTime
  have m := s.tailTime
  have mn := s.bounds
  let t := R.offset c k+i
  have lt : t+1 < N := by unfold t;omega
  have bnd := lo (t+1) lt
  have ht := tr.high (t+1) (by omega)
  have us := s.small
  have cl := s.hc
  have d := R.low
  have l := R.base
  let z := y (t+1)-(M:Int)
  have eqz : z = y (t+1)-(M:Int) := rfl
  have cost : R.s t = c+R.s i := s.offsetDigits i (by omega)
  have pre := R.param_eq (by have := s.hk;omega : 0 < k)
  change y t-M = R.update _ _ _ z
  rw [tr.steps t (by omega)]
  unfold update
  rw [if_pos (by omega : 0 ≤ y (t+1)),cost]
  split
  next pos =>
    have g := R.prefixSum c k z.toNat (by rw [← s.hn];omega)
    rw [← s.hn,← s.hm,show M+z.toNat=(y (t+1)).toNat by omega,R.small c (by omega)] at g
    omega
  next neg =>
    have f := R.pairedState (c:= c) s.hn (by omega) (by omega) (i:=(-1-z).toNat)
      (by rw [← s.hm];omega)
    rw [← s.hm,show M-1-(-1-z).toNat=(y (t+1)).toNat by omega] at f
    rw [Nat.add_zero i]
    omega

theorem collapseVia {s : R.Setup k N c M K e U} {n : Nat} (hn : n < R.b^(k-1))
    (P : Int → Prop) (sync : ∃ v, ∀ z, P z → R.EqD z ((n:Int)-2) → R.run (R.param k) 0 0 n z = v)
    (window : ∀ y : Nat → Int, TraceBounds s y →
      (∀ i < N, (M:Int)-1-y i < N) ∧ P (y (R.offset c k+n)-M)) : R.Collapse K e := by
  obtain ⟨v,hv⟩ := sync
  let a := R.offset c k
  have len := s.offsetTime
  have time := s.tailTime
  refine ⟨R.run K e 0 a ((M:Int)+v),?_⟩
  intro x hx aligned
  let y := fun t => R.run K e t (R.U K-t) x
  have tr : R.Trace K e (R.U K) y := by
    intro i hi
    unfold y
    rw [show R.U K-i=1+(R.U K-(i+1)) by omega,R.runSplit,run,run,Nat.add_zero]
  have bnd := s.boundsFor tr (by unfold y;rw [Nat.sub_self,run];exact hx)
    (by unfold y;rw [Nat.sub_self,run];exact aligned)
  obtain ⟨l,z⟩ := window y bnd
  have small := copy bnd hn l
  have hz := R.traceRun small 0 n (by omega)
  rw [Nat.zero_add,Nat.add_zero,hv _ z (copyPhase bnd n hn)] at hz
  have finish := R.traceRun tr 0 a (by unfold a;omega)
  rw [Nat.zero_add,show y a=(M:Int)+v by unfold a;omega] at finish
  exact finish

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.FirstDescent
namespace ZeroCycle.Short.Radix
variable (R : Radix)

def nextScale (k : Nat) := (R.b^k-1)/R.D
def k₁ := R.nextScale R.k₀
def k₂ := R.nextScale R.k₁

theorem scaleEq (k : Nat) : R.D*R.nextScale k+1 = R.b^k := by
  obtain ⟨n,h⟩ := R.congrS (R.b^k)
  rw [R.powSum] at h
  unfold nextScale
  rw [h,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ R.dPos,Nat.add_comm]

theorem scaleGrowth (k : Nat) (h : 1 ≤ k) : R.b^(k-1) ≤ R.nextScale k := by
  have e := R.prefixPower (k-1)
  rw [Nat.sub_add_cancel h] at e
  have a := R.scaleEq k
  have p := R.pow_pos (k-1)
  exact Nat.le_of_mul_le_mul_left (by omega : R.D*R.b^(k-1) ≤ R.D*R.nextScale k) R.dPos

theorem singleSetup {k V : Nat} (hk : 5 ≤ k) (r : R.Rev 1 (R.D*k+R.D) V true)
    (sm : V < R.b^k) : R.Setup k (R.b^k) 1 (R.b^k) (R.param (R.nextScale k)) 0 V := by
  have a := R.scaleGrowth k (by omega)
  have p := R.pow_pos (k-1)
  have t := R.param_eq (by omega : 0 < R.nextScale k)
  have s := R.scaleEq k
  exact ⟨hk,rfl,Or.inl rfl,(Nat.one_mul _).symm,by decide,by omega,by omega,
    R.paramPhase (by omega),r,sm⟩

theorem seedSetup :
    R.Setup R.k₀ (R.b^R.k₀) 1 (R.b^R.k₀) (R.param R.k₁) 0 (2*R.M+2*R.D) := by
  have l := R.k₀_bounds
  have p := Nat.mul_le_mul_left R.D l.2.1
  have := R.squareLarge
  have := R.Blarge
  have g : R.B ≤ R.b^R.k₀ := R.pow_mono (by omega : 3 ≤ R.k₀)
  exact R.singleSetup (by omega) (R.revMono R.revOne.1 (by omega) (by omega) (by omega)) (by omega)
end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Bridge
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem first : R.Collapse (R.param R.k₁) 0 := by
  have l := R.k₀_bounds
  have d := R.low
  have g := R.Hbounds
  have q : R.B < R.b^(R.k₀-1) := R.powStrict (by omega : 3 < R.k₀-1)
  have h : 2*R.B < R.b^R.k₀ := R.double (by omega : 3 < R.k₀)
  let input := fun x : Int => -2*(R.B:Int) ≤ x ∧ x≤2*(R.M:Int)+2*R.D ∧ R.EqD x (-1)
  obtain ⟨value,sync⟩ := R.seedRun
  apply collapseVia (s:= R.seedSetup) q input
    ⟨value,fun x hx _ => sync x hx⟩
  intro y tr
  have u := (mainTrack tr).single rfl l.1 rfl
  rw [show R.b^R.k₀+R.b^R.k₀-R.b^R.k₀ = R.b^R.k₀ by omega] at u
  have v := tailBound (flag:= true) tr (R.Hforward 0)
    (by have := Nat.mul_le_mul_left R.D l.2.1;unfold H;omega) h u
  have a := copyPhase tr R.B q
  obtain ⟨r,e⟩ := R.Bphase
  obtain ⟨m,t⟩ := a
  have top := tr.high (R.offset 1 R.k₀ + R.B)
    (by have := R.seedSetup.offsetTime;have := R.seedSetup.tailTime;omega)
  have f := v (R.offset 1 R.k₀ + R.B) (by have := R.seedSetup.offsetTime;omega)
  have lo : -2*(R.B:Int) ≤ y (R.offset 1 R.k₀+R.B)-(R.b^R.k₀:Nat) := by
    by_cases low : y (R.offset 1 R.k₀+R.B)-(R.b^R.k₀:Nat)< -2*(R.B:Int)
    · have gap : R.EqD (-2*(R.B:Int)+1) (y (R.offset 1 R.k₀+R.B)-(R.b^R.k₀:Nat)) :=
        ⟨-r-r-r-m,by rw [Int.mul_sub,Int.mul_sub,Int.mul_sub,Int.mul_neg];omega⟩
      have := gap.step (by omega);omega
    omega
  exact ⟨fun i hi => Int.lt_of_le_of_lt (v _ hi) (by omega),
    lo,by omega,⟨r+m,by rw [Int.mul_add];omega⟩⟩

theorem k₁big : 64*(R.k₀+4) ≤ R.k₁ := by
  have l := R.k₀_bounds
  have t := Nat.pow_le_pow_left R.large 4
  have := R.pow_mono (by omega : 4 ≤ R.k₀-1)
  have e : R.b^(R.k₀-1) ≤ R.k₁ := R.scaleGrowth _ (by omega)
  omega

theorem clockSmall {k : Nat} (l : 5 ≤ k) : R.U (R.param k) < R.b^(k-1) := by
  apply R.powStrict
  have p := R.low
  have z := R.param_eq (by omega : 0 < k)
  have a := Nat.mul_le_mul_left R.D (show 2*2 ≤ k by omega)
  apply (Nat.div_lt_iff_lt_mul (by omega : 0<2*R.D)).mpr
  rw [Nat.mul_comm (k-1),Nat.mul_assoc,Nat.mul_sub,Nat.mul_one]
  omega

theorem clockLarge {k n : Nat} (h : 5*(n+1) ≤ k) :
    R.b^n ≤ R.W (R.param k) := by
  have p := R.low
  have e := R.param_eq (by omega : 0 < k)
  have t := Nat.mul_le_mul_left R.D h
  rw [Nat.mul_left_comm R.D 5,Nat.mul_succ R.D n] at t
  apply R.pow_mono
  apply (Nat.le_div_iff_mul_le (by omega : 0<5*R.D)).mpr
  rw [Nat.mul_comm n,Nat.mul_assoc]
  omega

theorem copyCollapse {k N c M K e U : Nat} (s : R.Setup k N c M K e U)
    (prior : R.Collapse (R.param k) 0) (ub : U ≤ R.W (R.param k))
    (lower : ∀ y, TraceBounds s y → ∀ i < N,
      (M:Int)-1-y i < N ∧ (M:Int)-y i ≤ R.W (R.param k)) :
    R.Collapse K e := by
  have q := R.clockSmall s.hk
  apply collapseVia (s:= s) q (R.Within (R.param k)) prior
  intro y tr
  have l := lower _ tr
  have t := s.offsetTime
  have a := s.tailTime
  have g := (l (R.offset c k + R.U (R.param k)) (by omega)).2
  have w := tr.high (R.offset c k + R.U (R.param k)) (by omega)
  exact ⟨fun i hi => (l i hi).1,by unfold Within;omega⟩

theorem second : R.Collapse (R.param R.k₂) 0 := by
  have l := R.k₀_bounds
  have m := R.k₁big
  have d := R.low
  have z : R.D*R.k₁+1 = R.b^R.k₀ := R.scaleEq _
  have p := R.pBound
  have g := R.pow_pos R.k₀
  have t := Nat.mul_le_mul_left R.D (show 1 ≤ R.k₁ by omega)
  have w := R.pow_mono (by omega : R.k₀+1 ≤ R.p₀)
  rw [Nat.pow_succ] at w
  have j := Nat.mul_le_mul_left (R.b^R.k₀) R.large
  have small := R.powStrict (by omega : 6*R.p₀ < R.k₁)
  have setup := R.singleSetup (k:= R.k₁) (by omega)
    (R.revMono (R.alignedPower R.p₀ (by omega)) (by omega) (by omega) (Nat.le_refl _)) small
  have size := R.clockLarge (by omega : 5*(6*R.p₀+1) ≤ R.k₁)
  apply R.copyCollapse setup R.first size
  intro y tr
  have a := (mainTrack tr).intermediate rfl (by omega) (by unfold trapH;omega)
  rw [show R.b^R.k₁+R.b^R.k₁-R.b^R.k₁ = R.b^R.k₁ by omega] at a
  have bnd := R.powStrict (by omega : 4*R.p₀<6*R.p₀)
  have v := tailBound tr (R.forward R.p₀ (by omega) 0)
    (by omega) (by omega) a
  intro i hi
  have := v i hi
  omega
end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Tower
namespace ZeroCycle.Short.Radix
variable (R : Radix)

def scale : Nat → Nat
  | 0 => R.k₂
  | r+1 => R.b^(scale r)

theorem taller (k : Nat) : k < R.b^k := R.grows k

theorem wide : R.B < R.k₁-1 ∧ 2^(R.D+5)+4 ≤ R.k₁ := by
  have a := R.k₀_bounds
  have e : R.b^(R.k₀-1) ≤ R.k₁ := R.scaleGrowth _ (by omega)
  have t : 2*R.B < R.b^(R.k₀-1) := R.double (by omega : 3 < R.k₀-1)

  have l := R.low
  have u := R.maxD
  have g : 2^(R.D+5)+4 ≤ R.k₁ := by
    unfold k₁ nextScale k₀
    rw [R.base]
    rcases (show R.D=5 ∨ R.D=6 ∨ R.D=7 ∨ R.D=8 ∨ R.D=9 ∨ R.D=10 ∨ R.D=11 ∨ R.D=12 ∨ R.D=13 ∨ R.D=14 ∨ R.D=15 by omega) with
      h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide +kernel
  have := R.Blarge
  have := R.squareLarge
  omega

theorem scaleBig (r : Nat) : R.b^R.B < R.scale r ∧ 100+r ≤ R.scale r := by
  induction r with
  | zero =>
    have h := R.wide
    have u := R.k₁big
    have a : R.b^(R.k₁-1) ≤ R.k₂ := R.scaleGrowth _ (by omega)
    have t := R.powStrict h.1
    have := R.linearGrowth (R.k₁-1) (by omega)
    rw [scale]
    omega
  | succ r ih =>
    have := R.grows (R.scale r)
    rw [scale]
    omega

theorem unphasedExp (a : Nat) (ha : R.b^R.B ≤ a) :
    ∃ V, 2*V ≤ R.b^a ∧ R.Rev (2*R.D) (R.D*a+2*R.D) V false := by
  have d := R.low
  have g := Nat.le_mul_of_pos_left a R.dPos
  obtain ⟨j,l,h⟩ := R.unalignedLarge (by omega : R.b^R.B ≤ R.D*a+2*R.D)
  rw [Nat.mul_assoc,show 2*R.D = R.D*2 by omega,← Nat.mul_add] at l
  have z : R.D*(20*j) ≤ R.D*(a+2) := by rw [Nat.mul_left_comm]; exact l
  have t := Nat.le_of_mul_le_mul_left z R.dPos
  have p := R.pow_pos R.B
  exact ⟨_,Nat.le_of_lt (R.double (by omega)),h⟩

theorem exitExp (a : Nat) (ha : R.b^R.B ≤ a) :
    ∃ V, 2*V ≤ R.b^a ∧ R.Rev (2*R.D) (R.D*a+2*R.D) V true := by
  obtain ⟨v,u,g⟩ := R.unphasedExp a ha
  refine ⟨v,u,?_⟩
  intro c hc
  obtain ⟨f,hf⟩ := g c hc
  exact ⟨f,fun i => ⟨(hf i).1,(hf i).2.1,
    fun x hx _ => (hf i).2.2 _ hx (by intro; contradiction)⟩⟩

theorem bottomSize :
    2*(1+R.b^R.k₀+R.b^(2^(R.D+5))) ≤ R.k₂ := by
  have a := R.k₁big
  have w := R.wide
  have l : R.b^(R.k₁-1) ≤ R.k₂ := R.scaleGrowth _ (by omega)
  have p := R.pow_mono (by omega : R.k₀ ≤ R.k₁-2)
  have q := R.pow_mono (by omega : 2^(R.D+5) ≤ R.k₁-2)
  have g := Nat.mul_le_mul_left (R.b^(R.k₁-2)) R.large
  rw [← Nat.pow_succ,show (R.k₁-2).succ = R.k₁-1 by omega] at g
  have := R.pow_pos (R.k₁-2)
  omega

theorem bottomBound :
    ∃ V, 2*V≤2*(R.D*R.k₂)+R.k₂ ∧ R.Rev R.D (R.D*R.k₂+R.D) V true := by
  have a := R.k₀_bounds
  have d := R.low
  have e := R.square
  have m := Nat.mul_le_mul_left R.D a.2.1
  have := Nat.mul_le_mul_left R.D a.2.2.1
  have t : R.D*R.k₁+1 = R.b^R.k₀ := R.scaleEq _
  have u : R.D*R.k₂+1 = R.b^R.k₁ := R.scaleEq _
  have p := R.powPivot (C:=(R.D:Int)+1) (H:= R.D*R.k₁+R.D) R.k₀
    (by omega : R.D*R.k₁+R.D ≤ R.b^R.k₀+R.M) (by omega)
    (R.revMono R.bigAligned (by omega) (Nat.le_refl _) (Nat.le_refl _))
  have q := R.powPivot (C:=(R.D:Int)) (H:= R.D*R.k₂+R.D) R.k₁
    (by omega : R.D*R.k₂+R.D ≤ R.b^R.k₁+(R.D*R.k₁+R.D)) (by omega) p
  exact ⟨_,by have := R.bottomSize;omega,q⟩

theorem special (r : Nat) :
    ∃ V, 2*V ≤ 2*(R.D*R.scale r)+R.scale r ∧ R.Rev R.D (R.D*R.scale r+R.D) V true := by
  cases r with
  | zero => exact R.bottomBound
  | succ r =>
    rw [scale]
    let a := R.scale r
    obtain ⟨v,u,g⟩ := R.exitExp a (Nat.le_of_lt (R.scaleBig _).1)
    have d := R.low
    have p := R.base
    have e : R.s (R.D*R.b^a) = R.D := by
      simpa [R.small R.D (by omega),R.s_zero] using R.prefixSum R.D a 0 (R.pow_pos a)
    have t := R.pivotRev (C:=(R.D:Int)) (P:= R.D*R.b^a) (H:= R.D*R.b^a+R.D)
      (by omega : R.D*R.b^a+R.D ≤ R.D*R.b^a+(R.D*a+2*R.D)) (by
        intro x hx
        have := R.digitUnder (by omega : R.D ≤ R.b) hx
        unfold F
        omega) (by rw [e];exact R.revMono g (by omega) (Nat.le_refl _) (Nat.le_refl _))
    exact ⟨_,by unfold a at *;omega,t⟩

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Sizes
namespace ZeroCycle.Short.Radix
variable (R : Radix)

structure Size (k H U J : Nat) : Prop where
  floor : 4*(R.D*k)+4*R.D+R.startup+10 ≤ H
  peak : 8*(U+1) ≤ R.b^(k-3)
  delay : 4*(J+R.startup+5)*(R.D*k+2*R.D+1) ≤ R.b^(k-3)
  late : R.Late H U J
  forward : R.Fwd H U
  periodEq : J = R.b^(8*(k/128)+1)
  cycle : R.Cycle H U (R.b^(8*(k/128)+1)) true
  period : ∀ c, R.Periodic H U 1 c J (8*(k/128)+1) true
  window : ∃ A V, R.Fwd A V ∧ U+2*(R.D*k)+2*R.D+8 ≤ A ∧ A ≤ V ∧
    V+1 ≤ R.W (R.param k) ∧ V+1 ≤ R.W (R.D*k) ∧ V+1 < R.b^k
  short : 8*(k/128)+1 ≤ k-1

theorem huge (n : Nat) (hn : 5 ≤ n) : 1024*n+1024 ≤ R.b^n := by
  induction hn with
  | refl =>
    have u := Nat.pow_le_pow_left R.large 5
    omega
  | @step k _ ih =>
    have := Nat.mul_le_mul_left (R.b^k) R.large
    rw [Nat.pow_succ];omega

theorem veryBig (k : Nat) (hk : R.b^R.B ≤ k) : 10000 ≤ k ∧ 100*R.D ≤ k := by
  have a := R.Blarge
  have := R.squareLarge
  have := R.low
  have := R.huge R.B (by omega)
  omega

theorem towerSize (k : Nat) (hk : R.b^R.B ≤ k) : ∃ H U J, R.Size k H U J := by
  have big := R.veryBig k hk
  let p := k/128
  have hp : 50 ≤ p := by unfold p;omega
  have l := R.low
  have d := R.base
  have a := R.exponentBound
  unfold startup at a
  let H := R.b^p
  let U := R.b^(4*p)
  let J := R.b^(8*p+1)
  have floor : 4*(R.D*k)+4*R.D+R.startup+10 ≤ H := by
    have h := R.huge (p-1) (by omega)
    have t := Nat.mul_le_mul_left R.D (by unfold p at *;omega : 4*k+6 ≤ R.b^(p-1))
    have v := Nat.mul_le_mul_right (R.b^(p-1)) (by omega : R.D ≤ R.b)
    rw [Nat.mul_comm R.b,← Nat.pow_succ,show (p-1).succ = p by omega] at v
    rw [Nat.mul_add,Nat.mul_left_comm R.D 4] at t
    unfold H startup
    omega
  have h1 : H ≤ U := R.pow_mono (by omega)
  have h2 : U ≤ J := R.pow_mono (by omega)
  have h3 : U*R.b^2 ≤ R.b^(k-3) := by
    unfold U;rw [← Nat.pow_add];apply R.pow_mono;unfold p;omega
  have u := Nat.mul_le_mul_left U (Nat.pow_le_pow_left R.large 2)
  have t := R.pow_pos (4*p)
  have late := R.latePower p (by omega)
  have cyc := R.closeCycle (R.forward p (by omega)) (by omega) (by omega : 2*(4*p)+1≤8*p+1)
  refine ⟨H,U,J,floor,by change 0 < U at t;omega,?_,late,R.forward p (by omega),rfl,cyc,
    fun c => R.periodic cyc 1 c J (fun i hi => R.s_pos _ ((Nat.le_div_iff_mul_le
      (R.pow_pos _)).mpr (by rw [Nat.one_mul];exact hi))),?_,by omega⟩
  · have z := Nat.mul_le_mul_left J R.large
    have := R.grows (8*p+1)
    change _ < J at this
    have m := Nat.mul_le_mul (by unfold startup;omega : 4*(J+R.startup+5) ≤ J*R.b)
      (by omega : R.D*k+2*R.D+1 ≤ H)
    apply Nat.le_trans m
    unfold J H
    rw [← Nat.pow_succ,← Nat.pow_add]
    exact R.pow_mono (by unfold p;omega)
  have q := R.clockLarge (by unfold p at *;omega : 5*(20*p+1+1) ≤ k)
  have r := R.powStrict (by omega : 20*p<20*p+1)
  have f : R.W (R.param k) ≤ R.W (R.D*k) := R.pow_mono ((Nat.le_div_iff_mul_le
    (show 0<5*R.D by omega)).mpr (by
      rw [Nat.mul_comm]
      exact Nat.le_trans (divProduct (by omega : 0<5*R.D)).1 (Nat.sub_le _ _)))
  have v : R.W (R.D*k) < R.b^k := by
    apply R.powStrict
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<5*R.D)).mpr
    rw [Nat.mul_comm k,Nat.mul_assoc]
    have := Nat.mul_pos R.dPos (by omega : 0 < k)
    omega
  have aux : U*R.b ≤ R.b^(5*p) := by
    unfold U;rw [← Nat.pow_succ]; apply R.pow_mono;omega
  have := Nat.mul_le_mul_left U R.large
  have w := R.forward (5*p) (by omega)
  rw [show 4*(5*p)=20*p by omega] at w
  exact ⟨_,_,w,by omega,R.pow_mono (by omega),by omega,by omega,by omega⟩
end ZeroCycle.Short.Radix

-- ZeroCycle.Short.FirstWord
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem segmentCap {k q : Nat} (hk : 8 ≤ k) (hq : 1 ≤ q) (hu : q ≤ R.D)
    (v : Nat → Nat) (h : R.Diagonal (q*R.b^k) (q*R.b^k+R.b^k) v)
    (al : R.InPhase (q*R.b^k) (q*R.b^k+R.b^k) v)
    (lag : ∀ i, q*R.b^k ≤ i → i ≤ q*R.b^k+R.b^k → v i < i) :
    2*v (q*R.b^k+R.b^k)+R.b^(k-1) ≤ 2*(q*R.b^k+R.b^k) := by
  let A := q*R.b^k
  let y := fun i => (v (A+i):Int)-A
  have d := R.base
  have c (i : Nat) (hi : i < R.b^k) : R.s (A+i) = q+R.s i := by
    unfold A; rw [R.prefixSum _ _ _ hi,R.small q (by omega)]
  change R.Diagonal A (A+R.b^k) v at h
  change R.InPhase A (A+R.b^k) v at al
  change ∀ i, A ≤ i → i ≤ A+R.b^k → v i < i at lag
  have t : R.Lag k y := by
    constructor
    · intro i hi
      have := lag (A+i) (by omega) (by omega)
      unfold y;omega
    · intro i hi l
      have a := lag (A+i) (by omega) (by omega)
      have e := h (A+i) (by omega) (by omega)
      have u := c (y i).toNat (by unfold y;omega)
      rw [show A+(y i).toNat = v (A+i) by unfold y at *;omega] at u
      rw [c i hi] at e
      unfold y F at *
      rw [← Nat.add_assoc]
      omega
    · intro i hi l
      have e := h (A+i) (by omega) (by omega)
      have p := R.digitUnder (k:= k) (d:= q) (by omega) (by unfold y A at *;omega : v (A+i) < q*R.b^k)
      rw [c i hi] at e
      unfold y F at *
      rw [← Nat.add_assoc]
      omega
    intro i hi _
    obtain ⟨m,w⟩ := al (A+i) (by omega) (by omega)
    exact ⟨m,by unfold y;omega⟩
  have := R.lagCap (by omega) t
  unfold y A at *
  omega

variable {R} {k M U H V J : Nat} {v : Nat → Int}

theorem Size.bounds (z : R.Size k H V J) (hk : 10 ≤ k) :
    8*(V+1) ≤ R.b^(k-1) ∧ J < R.b^k ∧ H ≤ V := by
  have p := R.pow_mono (by omega : k-3 ≤ k-1)
  have q := R.pow_mono (by omega : k-1 ≤ k)
  have a := z.peak
  have d := z.delay
  have e := Nat.le_mul_of_pos_right (4*(J+R.startup+5)) (by omega : 0 < R.D*k+2*R.D+1)
  obtain ⟨f,g⟩ := z.forward 0
  have l := g 0 (by omega)
  exact ⟨by omega,by omega,l.2.1 _ (l.1 H (by omega))⟩

theorem Track.lateEnd (h : R.Track k M U v) (z : R.Size k H V J)
    (i : Nat) (hi : J ≤ i) (hu : i ≤ M) (outside : v i<0 ∨ (M:Int) ≤ v i) :
    v M = M ∨ v M ≤ V := by
  obtain ⟨f,hf⟩ := z.late
  have floor := z.floor
  by_cases e : i = M
  · subst i
    have := h.last
    omega
  have aux (t : Nat) (l : i+1 ≤ t) (u : t ≤ M) : f t (v t).toNat := by
    induction l with
    | refl =>
      have := (h.restart i (by omega) outside).1
      exact (hf _ (by omega)).1 _ (by omega)
    | @step j hj ih =>
      change i+1 ≤ j at hj
      change f (j+1) (v (j+1)).toNat
      by_cases o : v j<0 ∨ (M:Int) ≤ v j
      · have := (h.restart j u o).1
        exact (hf _ (by omega)).1 _ (by omega)
      by_cases neg : v (j+1)<0
      · exact (hf _ (by omega)).1 _ (by omega)
      have t := h.diag j u (by omega) (by omega)
      apply (hf j (by omega)).2.2 _ (ih (by omega)) (by
        intro _
        rw [show ((v j).toNat:Int) = v j by omega]
        simpa using h.phase j (by omega))
      omega
  have := (hf M (by omega)).2.1 _ (aux _ (by omega) (by omega))
  omega

theorem Track.firstEnd (h : R.Track k M U v) (z : R.Size k H V J)
    (hk : 10 ≤ k) (hm : M = R.D*R.b^k) :
    v M = M ∨ 2*v M+(R.b^(k-1):Nat)≤2*(M:Int) := by
  have l := R.low
  have d := R.base
  have m := R.pow_mono (by omega : k-1 ≤ k)
  have w := z.bounds hk
  let A := (R.D-1)*R.b^k
  have e : A+R.b^k = M := by unfold A;rw [← Nat.succ_mul,show (R.D-1).succ = R.D by omega,hm]
  have p : R.b^k ≤ A := Nat.le_mul_of_pos_left _ (by omega : 0 < R.D-1)
  by_cases ex : ∃ i, A ≤ i ∧ i ≤ M ∧ (v i<0 ∨ (M:Int) ≤ v i)
  · obtain ⟨i,a,u,o⟩ := ex
    have := h.lateEnd z i (by omega) u o
    omega
  have inside (i : Nat) (a : A ≤ i) (u : i ≤ M) : Inside v M i := by
    by_cases bnd : v i<0 ∨ (M:Int) ≤ v i
    · exact (ex ⟨i,a,u,bnd⟩).elim
    unfold Inside;omega
  let x := fun i => (v i).toNat
  have gx (i : Nat) (a : A ≤ i) (u : i ≤ M) : (x i:Int) = v i := by
    have := (inside _ a u).1
    unfold x;omega
  have flow : R.Diagonal A M x := by
    intro i a u
    have t := h.diag i u (inside _ a (by omega)).1 (inside _ a (by omega)).2
    have f := gx (i+1) (by omega) u
    unfold x at *
    omega
  have al : R.InPhase A M x := by intro i a u;rw [gx i a u];exact h.phase i u
  have lag (i : Nat) (a : A ≤ i) (u : i ≤ M) : x i < i := by
    by_cases q : i ≤ x i
    · have := gx i a u
      obtain ⟨j,t,r,g⟩ := h.forced hm (Nat.le_refl _) u (by omega)
      have := (inside j (by omega) r).2
      omega
    omega
  have cap := R.segmentCap (k:= k) (q:= R.D-1) (by omega) (by omega) (by omega) x
    (by rw [e];exact flow) (by rw [e];exact al) (by rw [e];exact lag)
  rw [e] at cap
  have := gx M (by omega) (by omega)
  omega
end ZeroCycle.Short.Radix

-- ZeroCycle.Short.SecondWord
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem digitScale {k x : Nat} (hk : 10000 ≤ k) (hx : x≤2*(R.D*k)) :
    8*R.s x ≤ R.D*k := by
  have a := R.huge (k/8-1) (by omega)
  have q := Nat.mul_lt_mul_of_pos_left (by omega : 2*k < R.b^(k/8-1)) R.pos
  rw [Nat.mul_comm R.b (R.b^(k/8-1)),← Nat.pow_succ,show (k/8-1).succ = k/8 by omega] at q
  have p := Nat.mul_le_mul_right (2*k) (show R.D ≤ R.b by rw [R.base];omega)
  rw [Nat.mul_left_comm R.D] at p
  have d := R.lowDigits (k/8) x (by omega)
  have l := Nat.mul_le_mul_left R.D (by omega : 8*(k/8) ≤ k)
  rw [Nat.mul_left_comm R.D] at l
  omega

variable {R} {k M U H V J : Nat} {v : Nat → Int}

theorem Track.watch (h : R.Track k M U v) (hk : 10000 ≤ k) (hm : M = R.D*R.b^k)
    (u : 2*U≤2*(R.D*k)+k)
    (init : v 0 = M ∨ 2*v 0+(R.b^(k-1):Nat)≤2*(M:Int)) :
    ∃ i ≤ M, (i:Int) ≤ v i ∧ 2*v i+(R.b^(k-1):Nat)≤2*(M:Int) := by
  have a := R.linearGrowth k (by omega)
  have d := R.low
  have l := Nat.mul_le_mul_left R.D (Nat.le_of_lt a)
  rw [Nat.mul_add,Nat.mul_left_comm R.D 16 k] at l
  have p := Nat.mul_le_mul_right (R.b^k) d
  have q := R.pow_mono (by omega : k-1 ≤ k)
  have km := Nat.mul_le_mul_right k d
  by_cases e : v 0 = M
  · obtain ⟨r,t⟩ := h.reset 0 (by omega) (by omega)
    rw [Nat.zero_add] at r t
    exact ⟨1,by omega,by omega,by omega⟩
  by_cases g : 0 ≤ v 0
  · exact ⟨0,by omega,by omega,by omega⟩
  have step := h.above 0 (by omega) (by omega)
  rw [R.s_zero,Nat.zero_add] at step
  by_cases ok : 0 ≤ v 1
  · have ph := h.phase 1 (by omega)
    by_cases z : v 1<1
    · have := ph.symm.step (by omega)
      omega
    exact ⟨1,by omega,by omega,by omega⟩
  have s := h.above 1 (by omega) (by omega)
  rw [R.small 1 R.nontriv,show 1+1=2 by rfl] at s
  have := h.lower 0 (by omega)
  have t := R.digitScale hk (x:=(-1-v 0).toNat) (by omega)
  unfold F at step
  have t' := R.digitScale hk (x:=(-1-v 1).toNat) (by omega)
  unfold F at s
  exact ⟨2,by omega,by omega,by omega⟩

theorem Track.secondEnd (h : R.Track k M U v) (z : R.Size k H V J)
    (hk : 10000 ≤ k) (hm : M = R.D*R.b^k)
    (u : 2*U≤2*(R.D*k)+k)
    (init : v 0 = M ∨ 2*v 0+(R.b^(k-1):Nat)≤2*(M:Int)) : v M = M ∨ v M ≤ V := by
  obtain ⟨i,hi,l,w⟩ := h.watch hk hm u init
  obtain ⟨j,hj,r,g⟩ := h.forced hm (Nat.le_refl _) hi l
  have d := R.low
  have a := R.linearGrowth k (by omega)
  have m := Nat.mul_le_mul_left R.D (Nat.le_of_lt a)
  rw [Nat.mul_add,Nat.mul_left_comm R.D 16 k] at m
  have q := Nat.mul_le_mul_right (R.b^k) d
  have p := R.pow_mono (by omega : k-1 ≤ k)
  let L := R.D*k+2*R.D+1
  have grow (t : Nat) (ht : i ≤ t) (hu : t ≤ M) :
      2*v t+(R.b^(k-1):Nat)≤2*(M:Int)+2*((L*t:Nat):Int) := by
    induction ht with
    | refl => omega
    | @step t ht ih =>
      have f := ih (by omega)
      rw [Nat.mul_succ,Nat.succ_eq_add_one]
      by_cases out : v t<0 ∨ (M:Int) ≤ v t
      · have := (h.restart t hu out).1
        omega
      have e := h.diag t hu (by omega) (by omega)
      have s := R.digitUnder (d:= R.D) (k:= k) (x:=(v t).toNat) (by rw [R.base];omega) (by omega)
      unfold F L at *
      omega
  have late : J ≤ j := by
    by_cases early : j < J
    · have bound := grow j hj r
      have e := Nat.mul_le_mul_left L (show j ≤ J+R.startup+5 by omega)
      have t := z.delay
      change 4*(J+R.startup+5)*L≤_ at t
      rw [Nat.mul_assoc,Nat.mul_comm (J+R.startup+5) L] at t
      have f := R.powStrict (by omega : k-3 < k-1)
      omega
    omega
  exact h.lateEnd z j late r (.inr g)

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Ascent
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem space {k : Nat} (hk : 10000 ≤ k) :
    2*(R.D*k)+k < R.W (R.param k) ∧ R.W (R.param k) < R.b^k := by
  have u := R.clockLarge (by omega : 5*(k/6+1) ≤ k)
  have m := R.huge (k/6-1) (by omega)
  have l := R.base
  have d := Nat.mul_lt_mul_of_pos_left (show 4*k < R.b^(k/6-1) by omega) R.pos
  rw [Nat.mul_comm R.b (R.b^(k/6-1)),← Nat.pow_succ,show (k/6-1).succ = k/6 by omega] at d
  have q : R.b*(4*k) = R.D*(4*k)+4*k := by rw [l,Nat.succ_mul]
  rw [Nat.mul_left_comm R.D] at q
  have w := R.clockSmall (by omega : 5 ≤ k)
  have e : R.W (R.param k) ≤ R.U (R.param k) :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ R.pos) (R.wordLength (by
      have := R.param_eq (by omega : 0 < k)
      have := Nat.mul_le_mul_left R.D (by omega : 100 ≤ k)
      omega : 100*R.D ≤ R.param k+1)).2.1
  have := R.pow_mono (by omega : k-1 ≤ k)
  omega

theorem ascent {r K e : Nat} (he : e≤1) (eq : K+1 = R.D*R.b^(R.scale r)+e)
    (ih : R.Collapse (R.param (R.scale r)) 0) : R.Collapse K e := by
  let k := R.scale r
  let N := R.b^k
  let T := R.D*N
  change K+1 = T+e at eq
  have p : R.b^R.B ≤ k := Nat.le_of_lt (R.scaleBig _).1
  have l := (R.veryBig k p).1
  have big := R.space l
  have d := R.low
  have q := R.base
  obtain ⟨U,ub,rev⟩ := R.special r
  change 2*U≤2*(R.D*k)+k at ub
  have setup : R.Setup k N R.D T K e U :=
    ⟨by omega,rfl,.inr rfl,rfl,he,by omega,by omega,
      ⟨N,by unfold T at *;omega⟩,rev,by unfold N;omega⟩
  obtain ⟨H,V,J,z⟩ := R.towerSize k p
  apply R.copyCollapse setup ih (by omega)
  intro y tr
  have g := mainTrack tr
  have f := outerTrack tr
  have h := f.firstEnd z (by omega) rfl
  have eq1 : (2*R.D+1)*N-T = T+N := by unfold T;rw [Nat.succ_mul,Nat.mul_assoc];omega
  rw [eq1] at h
  have t := g.secondEnd z (by omega) rfl ub (by simpa only [Nat.sub_zero] using h)
  rw [Nat.add_sub_cancel_left] at t
  obtain ⟨A,W,fw,floor,_,hw,_,sm⟩ := z.window
  change W+1 < N at sm
  have bnd := tailBound tr (fw (R.D-1)) (by omega) (by omega) (by omega)
  intro i hi
  have := bnd i hi
  change W+1 < N at sm
  omega

theorem signed (r : Nat) : R.Collapse (R.param (R.scale r)) 0 ∧
    R.Collapse (R.D*R.b^(R.scale r)) 1 := by
  have odd (j : Nat) : R.Collapse (R.param (R.scale j)) 0 := by
    induction j with
    | zero => exact R.second
    | succ j ih =>
      rw [scale]
      exact R.ascent (by decide) (R.param_eq (R.pow_pos _)) ih
  exact ⟨odd r,R.ascent (by decide) rfl (odd r)⟩

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Translate
namespace ZeroCycle.Short.Radix
variable (R : Radix)

structure Neutral (A : Nat) (v : Nat → Nat) : Prop where
  below : ∀ i ≤ A, v i < A
  flow : ∀ i < A, v (i+1)+(R.D-2)+R.s i = R.F (v i)
  phase : ∀ i ≤ A, R.EqD (v i) ((i:Int)-1)

theorem twoBlocks {h x : Nat} (hx : x<2*R.b^h) :
    R.s ((R.D-1)*R.b^h+x) = R.D-1+R.s x := by
  have d := R.low
  have q := R.base
  by_cases l : x < R.b^h
  · rw [R.prefixSum _ _ _ l,R.small (R.D-1) (by omega)]
  have z := R.prefixSum 1 h (x-R.b^h) (by omega)
  rw [Nat.one_mul,Nat.add_sub_of_le (by omega : R.b^h ≤ x),R.small 1 (by omega)] at z
  have e : (R.D-1)*R.b^h+R.b^h = R.D*R.b^h := by rw [← Nat.succ_mul,show (R.D-1).succ = R.D by omega]
  rw [show (R.D-1)*R.b^h+x = R.D*R.b^h+(x-R.b^h) by omega,R.prefixSum R.D h _ (by omega),R.small R.D (by omega)]
  omega

theorem translateStep {h A Q L : Nat} (hq : Q = R.b^(h-1)) (ha : A = R.D*Q+Q) (hl : L=(R.D-1)*Q)
    {v : Nat → Nat} (n : R.Neutral A v)
    (i : Nat) (hi : i < A) (l : L ≤ v i) :
    (v (i+1):Int)-L+R.s i=(R.F (v i-L):Int)+1 := by
  have d := R.low
  have u := n.1 i (by omega)
  have q : L+Q = R.D*Q := by rw [hl,← Nat.succ_mul,show (R.D-1).succ = R.D by omega]
  have g := R.twoBlocks (h:= h-1) (x:= v i-L) (by omega)
  rw [← hq,← hl,Nat.add_sub_of_le l] at g
  have := n.2 i hi
  unfold F at *
  omega

theorem translateAlign {h A Q L : Nat} (hq : Q = R.b^(h-1)) (hl : L=(R.D-1)*Q)
    {v : Nat → Nat} (n : R.Neutral A v)
    (i : Nat) (hi : i ≤ A) (_l : R.startup ≤ i) :
    R.EqD ((v i:Int)-L) i := by
  have d := R.low
  have p := R.blockPhase (j:= h-1) (by have := R.base;omega : R.D-1 < R.b)
  rw [← hq,← hl] at p
  obtain ⟨u,t⟩ := p
  obtain ⟨a,e⟩ := n.phase i hi
  exact ⟨a-u-1,by rw [Int.mul_sub,Int.mul_sub,Int.mul_one];omega⟩

theorem belowTranslate {h A Q L : Nat} (hq : Q = R.b^(h-1)) (ha : A = R.D*Q+Q)
    (hl : L=(R.D-1)*Q) (size : R.startup < Q) {v : Nat → Nat} (n : R.Neutral A v)
    (i : Nat) (hi : i ≤ Q) : v i < L+i := by
  have d := R.low
  have q := R.base
  have t : L+Q = R.D*Q := by rw [hl,← Nat.succ_mul,show (R.D-1).succ = R.D by omega]
  have large : 2*Q < A := by have := Nat.mul_le_mul_right Q d;omega
  let x := fun r => (v r:Int)-L
  by_cases early : L+i ≤ v i
  · have r := R.translateAlign hq hl n i (by omega) (by unfold startup;omega)
    obtain ⟨w,l,g,z⟩ := R.force (v:= x) (M:=2*Q) (d:=2) (m:= h-1) (by rw [hq])
      (by omega) (by
        intro j _ bnd e
        have c := R.translateStep hq ha hl n j (by omega) (by have := e.1;unfold x at *;omega)
        unfold x
        rwa [show ((v j:Int)-L).toNat = v j-L by omega])
      r (by omega) (by unfold x;omega)
    have := n.1 w (by omega)
    unfold x at z
    omega
  omega
end ZeroCycle.Short.Radix

-- ZeroCycle.Short.TranslatedGap
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem translatedGap {h A Q : Nat} (hh : 10000 ≤ h) (hq : Q = R.b^(h-1)) (ha : A = R.D*Q+Q)
    {v : Nat → Nat} (n : R.Neutral A v) :
    2*v Q+R.b^(h-3)≤2*(R.D*Q) := by
  let N := R.b^(h-2)
  let C := R.D*N
  let L := (R.D-1)*Q
  have e : C+N = Q := by
    unfold C N
    rw [← R.prefixPower,show h-2+1 = h-1 by omega,hq]
  have d := R.low
  have a := R.base
  have big := R.exponentBound
  have g : L+Q = R.D*Q := by unfold L;rw [← Nat.succ_mul,show (R.D-1).succ = R.D by omega]
  have p : N ≤ C := Nat.le_mul_of_pos_left _ R.dPos
  have time : R.b ≤ N := by simpa [N] using R.pow_mono (by omega : 1 ≤ h-2)
  have l : Q < A := by have := Nat.mul_le_mul_right Q d;omega
  let x := fun i => (v (C+i):Int)-L-C
  have bound (i : Nat) (hi : i ≤ N) : v (C+i) < L+(C+i) :=
    R.belowTranslate hq ha rfl (by omega) n _ (by omega)
  have cost (i : Nat) (hi : i < N) : R.s (C+i) = R.D+R.s i := by
    unfold C N
    rw [R.prefixSum _ _ _ hi,R.small R.D (by omega)]
  have lag : R.Lag (h-2) x := by
    constructor
    · intro i hi
      have := bound i hi
      unfold x;omega
    · intro i hi lo
      change i < N at hi
      have t := R.translateStep hq ha (L:= L) rfl n (C+i) (by omega) (by unfold x at *;omega)
      have y := bound i (by omega)
      have eq := cost (x i).toNat (by unfold x;omega)
      rw [show C+(x i).toNat = v (C+i)-L by unfold x at *;omega] at eq
      rw [cost _ hi] at t
      unfold F x at *
      rw [← Nat.add_assoc]
      omega
    · intro i hi lo
      change i < N at hi
      have t := n.2 (C+i) (by omega)
      rw [cost _ hi] at t
      unfold F at t
      unfold x at *
      rw [← Nat.add_assoc]
      by_cases low : v (C+i) < L
      · have m := R.digitUnder (d:= R.D-1) (k:= h-1) (x:= v (C+i)) (by omega) (by rw [← hq];exact low)
        rw [show h-1 = h-2+1 by omega,Nat.mul_succ] at m
        omega
      have c := R.translateStep hq ha (L:= L) rfl n (C+i) (by omega) (by omega)
      have m := R.digitUnder (d:= R.D) (k:= h-2) (x:= v (C+i)-L) (by omega)
        (by change _ < C;omega)
      rw [cost _ hi] at c
      unfold F at c
      omega
    intro i hi _
    change i ≤ N at hi
    obtain ⟨m,t⟩ := R.translateAlign hq (L:= L) rfl n (C+i) (by omega) (by omega)
    exact ⟨m,by unfold x;omega⟩
  have z := R.lagCap (by omega) lag
  change 2*((v (C+N):Int)-L-C)+_≤2*(N:Int) at z
  rw [e,show h-2-1 = h-3 by omega] at z
  omega

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Neutral
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem neutralBlock {h H U J Q : Nat} (hh : 10000 ≤ h) (s : R.Size h H U J)
    (hq : Q = R.b^(h-1)) (eq : R.b^h = R.D*Q+Q) {v : Nat → Nat} (tr : R.Neutral (R.b^h) v)
    (d : Nat) (hd : 1 ≤ d) (hu : d ≤ R.D)
    (prior : if d=1 then 2*v (d*Q)+R.b^(h-3)≤2*(R.D*Q) else v (d*Q) ≤ R.D*Q+H) :
    v ((d+1)*Q) ≤ R.D*Q+H := by
  let L := R.D*Q
  let a := if d=1 then J else 0
  let w := fun i => v (d*Q+i)-L
  let p := 8*(h/128)+1
  have hJ : J = R.b^p := by
    exact s.periodEq
  have ps : p ≤ h-1 := s.short
  have l : J ≤ Q := by rw [hJ,hq];exact R.pow_mono ps
  have low := R.low
  have base := R.base
  have floor := s.floor
  have u := s.peak
  have delay := s.delay
  have q := R.pow_mono (by omega : h-3 ≤ h-1)
  have dim := Nat.mul_le_mul_right Q hu
  have len (i : Nat) (hi : i < Q) : d*Q+i < R.b^h := by omega
  have al : a ≤ Q := by unfold a;split <;> omega
  have first : w a ≤ H := by
    unfold a w
    split at prior
    next first =>
      rw [if_pos first]
      have early (i : Nat) (hi : i ≤ J) : v (d*Q+i) ≤ v (d*Q)+(R.D*h)*i := by
        induction i with
        | zero => simp
        | succ i ih =>
          have bnd := ih (by omega)
          have c := tr.2 _ (len i (by omega))
          have := R.lowDigits h _ (tr.1 _ (by have := len i (by omega);omega : d*Q+i ≤ R.b^h))
          rw [← Nat.add_assoc,Nat.mul_succ]
          unfold F at c
          omega
      have y := early J (by omega)
      have m' := Nat.mul_le_mul (show 2*J≤4*(J+R.startup+5) by omega)
        (show R.D*h ≤ R.D*h+2*R.D+1 by omega)
      rw [Nat.mul_assoc 2,Nat.mul_comm J] at m'
      unfold L;omega
    next other =>
      rw [if_neg other,Nat.add_zero]
      unfold L;omega
  have support : ∃ f : Nat → Nat → Prop, ∀ i, a ≤ i →
      (∀ x ≤ H,f i x) ∧ (∀ x, f i x → x ≤ U) ∧
      (∀ x, f i x → R.EqD x ((i:Int)+d-1) → ∀ y, y+R.s i+d = R.F x+2 → f (i+1) y) ∧
      (i%R.b^p=0 → ∀ x,f i x → x ≤ H) := by
    by_cases one : d=1
    · obtain ⟨f,g⟩ := s.period 0
      refine ⟨f,fun i hi => ?_⟩
      rw [show a = J by simp [a,one]] at hi
      have c := g i hi
      exact ⟨c.1,c.2.1,fun x hx ph y hy => c.2.2.1 x hx (by intro _; obtain ⟨m,xh⟩ := ph;exact ⟨m,by omega⟩) y
        (by omega),c.2.2.2⟩
    obtain ⟨f,g⟩ := R.periodic s.cycle 0 (d-2) 0 (fun _ _ => Nat.zero_le _)
    refine ⟨f,fun i _ => ?_⟩
    have c := g i (by omega)
    exact ⟨c.1,c.2.1,fun x hx ph y hy => c.2.2.1 x hx (by intro _; obtain ⟨m,xh⟩ := ph;exact ⟨m,by omega⟩) y
      (by omega),c.2.2.2⟩
  obtain ⟨f,hf⟩ := support
  have run (i : Nat) (hi : a ≤ i) (bnd : i ≤ Q) : f i (w i) := by
    induction hi with
    | refl => exact (hf a (by omega)).1 _ first
    | @step i hi ih =>
      change a ≤ i at hi
      change f (i+1) (w (i+1))
      have m := ih (by omega)
      have g := hf i hi
      have r := hf (i+1) (by omega)
      have x := g.2.1 _ m
      have cost := R.prefixSum d (h-1) i (by omega)
      rw [← hq,R.small d (by omega)] at cost
      have e := tr.2 _ (len i bnd)
      rw [cost] at e
      by_cases next : v (d*Q+i+1) < L
      · apply r.1;unfold w;rw [← Nat.add_assoc];omega
      by_cases sm : v (d*Q+i) < L
      · have := R.lowDigits h (v (d*Q+i)) (tr.1 _ (Nat.le_of_lt (len i bnd)))
        apply r.1
        unfold w
        rw [← Nat.add_assoc]
        unfold F at e;omega
      have t := R.prefixSum R.D (h-1) (w i) (by omega)
      rw [← hq,show R.D*Q+w i = v (d*Q+i) by unfold w L at *;omega,R.small R.D (by omega)] at t
      apply g.2.2.1 _ m
      · obtain ⟨m,q⟩ := tr.phase (d*Q+i) (Nat.le_of_lt (len i bnd))
        have t1 := R.blockPhase (j:= h-1) (by omega : d < R.b)
        rw [← hq] at t1
        obtain ⟨n,z⟩ := t1
        exact ⟨n+m-Q,by rw [Int.mul_sub,Int.mul_add];unfold w L at *;omega⟩
      unfold F w at *
      rw [← Nat.add_assoc]
      omega
  have atQ := (hf Q al).2.2.2 (by rw [hq];exact R.exactMod ps) _ (run Q al (by omega))
  unfold w L at atQ
  rw [Nat.succ_mul]
  omega

theorem neutral {h H U J : Nat} (hh : 10000 ≤ h) (s : R.Size h H U J)
    {v : Nat → Nat} (tr : R.Neutral (R.b^h) v) : v (R.b^h) ≤ R.D*R.b^(h-1)+H := by
  let Q := R.b^(h-1)
  have eq : R.b^h = R.D*Q+Q := by
    have := R.prefixPower (h-1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ h)] at this
  have g := R.translatedGap hh (Q:= Q) rfl eq tr
  have blocks (d : Nat) (l : 1 ≤ d) (u : d ≤ R.D) : v ((d+1)*Q) ≤ R.D*Q+H := by
    induction l with
    | refl => exact R.neutralBlock hh s rfl eq tr _ (by omega) u (by simpa using g)
    | @step d l ih =>
      change 1 ≤ d at l
      exact R.neutralBlock hh s rfl eq tr (d+1) (by omega) u (by rw [if_neg (by omega : d+1≠1)];exact ih (by omega))
  have t := blocks R.D R.dPos (by omega)
  rw [Nat.succ_mul,← eq] at t
  exact t
end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Geometry
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem iter_add (f : Nat → Nat) (m n x : Nat) :
    iter f (m+n) x = iter f n (iter f m x) := by
  induction m generalizing x with
  | zero => simp [iter]
  | succ m ih =>
    rw [Nat.add_right_comm m 1 n]
    simp only [iter]
    exact ih _

def Reaches (d x v : Nat) := ∃ i, iter (R.T d) i x = v

theorem reachRefl (d x : Nat) : R.Reaches d x x := ⟨0,rfl⟩
theorem reachStep (d x : Nat) : R.Reaches d x (R.T d x) := ⟨1,rfl⟩

theorem reachTrans {d x y z : Nat} (a : R.Reaches d x y) (g : R.Reaches d y z) :
    R.Reaches d x z := by
  obtain ⟨i,e⟩ := a
  obtain ⟨j,l⟩ := g
  exact ⟨i+j,by rw [iter_add,e,l]⟩

theorem entry {d N B x : Nat} (hp : 0 < d ∨ 0 < x) (hx : x ≤ N)
    (hb : ∀ i < N, R.s i + d ≤ B+1) : ∃ y ≤ B, R.Reaches d x (N+y) := by
  by_cases h : x = N
  · subst x;exact ⟨0,Nat.zero_le _,R.reachRefl _ _⟩
  have step : x < R.T d x := by
    unfold T F
    rcases hp with h'|h'
    · omega
    have := R.s_pos x h'
    omega
  by_cases hs : R.T d x ≤ N
  · obtain ⟨y,l,e⟩ := entry (x:= R.T d x) (by omega) hs hb
    exact ⟨y,l,R.reachTrans (R.reachStep _ _) e⟩
  have := hb x (by omega)
  refine ⟨R.T d x-N,?_,?_⟩
  · unfold T F at *;omega
  rw [Nat.add_sub_of_le (by omega : N ≤ R.T d x)]
  exact R.reachStep _ _
termination_by N-x
decreasing_by omega

def drift (h : Nat) := R.b^h-R.D*h-2

def row (h p q : Nat) (y : Int) :=
  ((((p*R.b^h+q)*R.b^h:Nat):Int)+y).toNat

def mirror (h : Nat) (v : Int) := ((R.b^h:Nat):Int)-1-v

theorem shiftRow (h p q : Nat) (y : Int) :
    R.row h p q ((R.b^h:Nat)+y) = R.row h p (q+1) y := by
  unfold row
  rw [← Nat.add_assoc,Nat.succ_mul]
  omega

theorem shiftBlock (h p : Nat) (y : Int) :
    R.row h p (R.b^h) y = R.row h (p+1) 0 y := by
  unfold row
  rw [Nat.succ_mul,Nat.add_zero]

theorem rowPositive {h p q : Nat} {a : Int} (hh : R.D*h+2 ≤ R.b^h) (hp : (R.s p:Int)+a=2)
    (hq : q < R.b^h) {y : Int} (hl : 0 ≤ y) (hu : y<(R.b^h:Nat)) :
    R.T (R.drift h) (R.row h p q y) =
      R.row h p (q+1) ((R.F y.toNat:Int)+R.s q-(R.D*h:Nat)-a) := by
  unfold T row F drift
  rw [show (((p*R.b^h+q)*R.b^h:Nat)+y).toNat=(p*R.b^h+q)*R.b^h+y.toNat by omega,
    R.prefixSum _ h _ (by omega),R.prefixSum _ h q hq,
    ← Nat.add_assoc (p*R.b^h) q 1,Nat.succ_mul (p*R.b^h+q)]
  omega

theorem rowMirror {h p q : Nat} {a : Int} (hh : R.D*h+2 ≤ R.b^h) (hp : (R.s p:Int)+a=2)
    (hq : q < R.b^h) {v : Int} (hl : 0 ≤ v) (hu : v<(R.b^h:Nat)) :
    R.T (R.drift h) (R.row h p q (R.mirror h v)) =
      R.row h p (q+1) (R.mirror h ((R.F v.toNat:Int)+a-R.s q)) := by
  rw [R.rowPositive hh hp hq (by unfold mirror;omega) (by unfold mirror;omega)]
  have c := R.complement h v.toNat (by omega)
  congr 1
  unfold F mirror
  rw [show (((R.b^h:Nat):Int)-1-v).toNat = R.b^h-1-v.toNat by omega]
  omega

theorem negRow {h p q : Nat} {a : Int} (hh : R.D*h+2 ≤ R.b^h) (hp : (R.s p:Int)+a=2)
    (hq : q < R.b^h) {y : Int} (hl : -(R.b^h:Nat) ≤ y) (hu : y<0) :
    R.T (R.drift h) (R.row h p (q+1) y) =
      R.row h p (q+1+1) (-1-((R.F (-1-y).toNat:Int)+a-R.s q)) := by
  rw [← R.shiftRow,← R.shiftRow h p (q+1)]
  rw [show ((R.b^h:Nat):Int)+y = R.mirror h (-1-y) by unfold mirror;omega,
    R.rowMirror hh hp hq (by omega) (by omega)]
  unfold mirror;congr 1;omega

theorem neutralPrefix : (R.s R.D:Int)+(2-(R.D:Int))=2 := by rw [R.small R.D (by rw [R.base];omega)];omega
theorem activePrefix : (R.s R.b:Int)+1=2 := by
  have t : R.s R.b=1 := by simpa using R.powSum 1
  omega
theorem finalPrefix : (R.s (R.b+1):Int)+(0:Int)=2 := by
  have t := R.digit 1 1 R.nontriv
  rw [Nat.mul_one,R.small 1 R.nontriv] at t
  omega

theorem driftPhase {h : Nat} (hh : R.D*h+2 ≤ R.b^h) : R.EqD (R.drift h) (-1) := by
  obtain ⟨m,g⟩ := R.powPhase h
  exact ⟨m-h,by rw [Int.mul_sub];unfold drift;omega⟩

theorem zeroStep {d x : Nat} (e : R.EqD ((x:Int)+d) 0) :
    R.EqD ((R.T d x:Int)+d) 0 := by
  obtain ⟨m,w⟩ := e
  obtain ⟨n,r⟩ := R.sDiff x
  unfold T F
  exact ⟨m+m+n,by rw [Int.mul_add,Int.mul_add];omega⟩

theorem zeroReach {d x y : Nat} (r : R.Reaches d x y) (e : R.EqD ((x:Int)+d) 0) :
    R.EqD ((y:Int)+d) 0 := by
  obtain ⟨i,rfl⟩ := r
  induction i generalizing x with
  | zero => exact e
  | succ i ih => exact ih (R.zeroStep e)

theorem localPhase {d x : Nat} (r : R.EqD d (-1)) (e : R.EqD ((x:Int)+d) 0) :
    R.EqD x 1 := by
  have t := e.sub r
  rwa [show (x:Int)+d-d = x by omega,show (0:Int)- -1=1 by omega] at t

theorem reachPhase {h x y : Nat} (hh : R.D*h+2 ≤ R.b^h) (r : R.Reaches (R.drift h) x y)
    (e : R.EqD x 1) : R.EqD y 1 :=
  R.localPhase (R.driftPhase hh) (R.zeroReach r (by
    have := e.add (R.driftPhase hh);simpa using this))

theorem byPower (x h : Nat) : R.EqD (x*R.b^h:Nat) x := by
  obtain ⟨m,e⟩ := R.powPhase h
  have := congrArg (fun y : Int => (x:Int)*y) e
  refine ⟨(x:Int)*m,?_⟩

  rw [Int.mul_add,Int.mul_one,Int.mul_left_comm (x:Int) R.D] at this
  rw [Int.natCast_mul]
  exact this

theorem rowPhase {h p q : Nat} {x : Int} (e : R.EqD (R.row h p q x) 1) :
    R.EqD x (1-(R.s p:Int)-q) := by
  have d := R.low
  have nz : 0 < R.row h p q x := by
    by_cases z : R.row h p q x=0
    · have := e.small (by omega) (by omega) (by omega) (by omega)
      omega
    omega
  obtain ⟨w,l⟩ := e
  obtain ⟨u,g⟩ := R.byPower (p*R.b^h+q) h
  obtain ⟨v,t⟩ := (R.byPower p h).trans (R.digitPhase p)
  unfold row at *
  exact ⟨w-u-v,by rw [Int.mul_sub,Int.mul_sub];omega⟩

theorem activePhase {h q x : Nat} (e : R.EqD (R.row h R.b q (R.mirror h x)) 1) :
    R.EqD x q := by
  obtain ⟨m,p⟩ := R.rowPhase e
  obtain ⟨u,t⟩ := R.powPhase h
  have := R.activePrefix
  unfold mirror at p
  exact ⟨u-m,by rw [Int.mul_sub];omega⟩

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Scene
namespace ZeroCycle.Short.Radix
variable (R : Radix)

structure Scene (k h H U J : Nat) : Prop where
  hk : R.b^R.B ≤ k
  eq : h = R.b^k
  size : R.Size h H U J

theorem tall (k : Nat) (hk : R.b^R.B ≤ k) : 32*(R.D*k)+32*R.D+128 ≤ R.b^k := by
  have d := R.veryBig k hk
  have l := R.huge (k-1) (by omega)
  have a := Nat.mul_le_mul_left R.D (show 32*k+64 ≤ R.b^(k-1) by omega)
  have g := Nat.mul_le_mul_right (R.b^(k-1)) (show R.D ≤ R.b by rw [R.base];omega)
  rw [Nat.mul_comm R.b,← Nat.pow_succ,show (k-1).succ = k by omega] at g
  rw [Nat.mul_add,Nat.mul_left_comm R.D] at a
  have := R.low
  omega

variable {R} {k h H U J : Nat}

theorem Scene.large (c : R.Scene k h H U J) :
    32*(R.D*k)+32*R.D+128 ≤ h ∧ 32*(R.D*h)+32*R.D+128 ≤ R.b^h ∧
    10000 ≤ k ∧ 10000 ≤ h ∧ 100*R.D ≤ k ∧ 100*R.D ≤ h ∧ h ≤ R.D*h ∧ 5 ≤ R.D := by
  have a := R.veryBig k c.hk
  have g := R.tall k c.hk
  rw [← c.eq] at g
  have t := Nat.le_mul_of_pos_left k R.dPos
  have p := R.tall h (by have := c.hk;omega)
  have u := Nat.le_mul_of_pos_left h R.dPos
  have := R.low
  omega

theorem Scene.bound (c : R.Scene k h H U J) :
    ∃ g : Nat → Nat, ∀ t, R.D*k+2*R.D ≤ g t ∧ 2*g t ≤ h ∧
      ∀ x ≤ g (t+1), R.F x+2*R.D ≤ g t+R.s t := by
  obtain ⟨V,a,rev⟩ := R.unphasedExp k c.hk
  rw [← c.eq] at a
  obtain ⟨g,hg⟩ := rev _ (Int.le_refl _)
  refine ⟨g,fun t => ⟨(hg t).1,by have := hg t;omega,?_⟩⟩
  intro x hx
  have := (hg t).2.2 x hx (by intro;contradiction)
  omega

theorem Scene.growth (c : R.Scene k h H U J) (g : Nat → Nat)
    (hg : ∀ t, R.D*k+2*R.D ≤ g t ∧ 2*g t ≤ h ∧
      ∀ x ≤ g (t+1), R.F x+2*R.D ≤ g t+R.s t)
    (t x : Nat) (hx : x ≤ R.D*h+g (t+1)) : R.F x+R.D ≤ R.D*h+g t+R.s t := by
  have a := c.large
  have d := R.base
  have l := hg t
  by_cases low : x < R.D*h
  · have bnd := R.digitUnder (d:= R.D) (k:= k) (by omega) (x:= x) (by rw [← c.eq];omega)
    unfold F;omega
  have p := R.prefixSum R.D k 0 (R.pow_pos _)
  rw [← c.eq,Nat.add_zero,R.small R.D (by omega),R.s_zero,Nat.add_zero] at p
  have eq := R.subadd (R.D*h) (x-R.D*h)
  rw [Nat.add_sub_of_le (by omega : R.D*h ≤ x),p] at eq
  have := l.2.2 (x-R.D*h) (by omega)
  unfold F at *
  omega

theorem Scene.close (c : R.Scene k h H U J) :
    H ≤ U ∧ 8*(U+1) ≤ R.b^(h-1) ∧ J < R.b^h ∧ 4*(J+R.startup+5)*(R.D*h+2*R.D+1) ≤ R.b^(h-3) := by
  have := c.large
  have u := c.size.bounds (by omega)
  exact ⟨u.2.2,u.1,u.2.1,c.size.delay⟩

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Control
namespace ZeroCycle.Short.Radix
variable (R : Radix)

def shift (h i : Nat) (a y : Int) :=
  if 0 ≤ y then (R.F y.toNat:Int)+R.s (i+1)-(R.D*h:Nat)-a
  else -1-((R.F (-1-y).toNat:Int)+a-R.s i)

def Rolling (i A V : Nat) (a : Int) (f : Nat → Nat → Prop) :=
  ∀ j, i ≤ j → (∀ x ≤ A, f j x) ∧ (∀ x, f j x → x ≤ V) ∧
    ∀ x, f j x → R.EqD x ((j:Int)+1-a) → f (j+1) ((R.F x:Int)+a-R.s j).toNat

variable {R} {k h H U J : Nat} {f : Nat → Nat → Prop} {g : Nat → Nat}

theorem Scene.step (c : R.Scene k h H U J)
    (hg : ∀ t, R.D*k+2*R.D ≤ g t ∧ 2*g t ≤ h ∧
      ∀ x ≤ g (t+1), R.F x+2*R.D ≤ g t+R.s t)
    {a : Int} (ha : 2-(R.D:Int) ≤ a) (hb : a≤1)
    {i A V : Nat} (hf : R.Rolling i A V a f)
    (floor : R.D*h+1 ≤ A) (j : Nat) (hj : i ≤ j) (hu : j+1 < R.b^h)
    (x : Int) (l : f j (-1-x).toNat) (u : x≤(R.D*h:Nat)+(g (R.b^h-(j+1)):Int))
    (phase : R.EqD x (a-2-j)) :
    let y := R.shift h j a x
    f (j+1) (-1-y).toNat ∧ y≤(R.D*h:Nat)+(g (R.b^h-(j+1+1)):Int) := by
  have big := c.large
  let t := R.b^h-1-(j+1)
  have e := R.complement h (j+1) hu
  change R.s t + R.s (j+1)=_ at e
  have d := hf j hj
  have d' := hf (j+1) (by omega)
  have q := hg t
  rw [show R.b^h-(j+1) = t+1 by unfold t;omega] at u
  rw [show R.b^h-(j+1+1) = t by unfold t;omega]
  dsimp only
  unfold shift
  split
  · have s := c.growth g hg t x.toNat (by omega)
    exact ⟨d'.1 _ (by omega),by omega⟩
  have s := R.lowDigits h j (by omega)
  obtain ⟨n,w⟩ := phase
  have r := d.2.2 _ l ⟨-n,by rw [Int.mul_neg];omega⟩
  rw [show (-1-(-1-((R.F (-1-x).toNat:Int)+a-R.s j))).toNat =
      ((R.F (-1-x).toNat:Int)+a-R.s j).toNat by omega]
  exact ⟨r,by omega⟩

theorem Scene.physical (c : R.Scene k h H U J)
    {p : Nat} {a : Int} (hp : (R.s p:Int)+a=2) {j : Nat} (hj : j+1 < R.b^h)
    {x : Int} (l : -(R.b^h:Nat) ≤ x) (u : x<(R.b^h:Nat)) :
    R.T (R.drift h) (R.row h p (j+1) x) = R.row h p (j+1+1) (R.shift h j a x) := by
  have := c.large
  unfold shift
  split
  · exact R.rowPositive (by omega) hp hj (by omega) u
  exact R.negRow (by omega) hp (by omega) l (by omega)

theorem Scene.rolling (c : R.Scene k h H U J) (i : Nat) {a : Int}
    (ha : a=2-(R.D:Int) ∨ a=1) (late : a=1 → J ≤ i) :
    ∃ f, R.Rolling i H U a f := by
  rcases ha with e|e
  · obtain ⟨f,hf⟩ := c.size.forward (R.D-2)
    have := R.low
    refine ⟨f,fun j _ => ⟨(hf _ (Nat.zero_le j)).1,(hf _ (Nat.zero_le j)).2.1,?_⟩⟩
    intro x hx phase
    by_cases l : (R.F x:Int)+a < R.s j
    · apply (hf _ (Nat.zero_le _)).1;omega
    exact (hf j (by omega)).2.2 _ hx (by intro _;obtain ⟨m,ph⟩ := phase;exact ⟨m,by omega⟩) _ (by omega)
  obtain ⟨f,hf⟩ := c.size.late
  refine ⟨f,?_⟩
  intro j hj
  have h := hf j (by have := late e;omega)
  refine ⟨h.1,h.2.1,?_⟩
  intro x hx phase
  by_cases l : (R.F x:Int)+a < R.s j
  · apply (hf (j+1) (by have := late e;omega)).1;omega
  exact h.2.2 _ hx (by intro _;obtain ⟨m,ph⟩ := phase;exact ⟨m,by omega⟩) _ (by omega)

theorem Scene.control (c : R.Scene k h H U J)
    {p : Nat} {a : Int} (hp : (R.s p:Int)+a=2)
    (ha : a=2-(R.D:Int) ∨ a=1) (i : Nat) (hi : i < R.b^h) (late : a=1 → J ≤ i)
    (y : Int) (hl : -1-(R.D*h:Nat) ≤ y) (hu : y≤(R.D*h:Nat)+(R.D:Int))
    (ph : R.EqD (R.row h p (i+1) y) 1) :
    ∃ w, -1-(U:Int) ≤ w ∧ 2*w≤2*((R.D*h:Nat):Int)+h ∧
      R.Reaches (R.drift h) (R.row h p (i+1) y) (R.row h p (R.b^h) w) := by
  have big := c.large
  have small := c.close
  have floor := c.size.floor
  have le := R.pow_mono (by omega : h-1 ≤ h)
  obtain ⟨f,hf⟩ := c.rolling i ha late
  obtain ⟨g,hg⟩ := c.bound
  have aux (n j : Nat) (hj : i ≤ j) (e : j+1+n = R.b^h)
      (x : Int) (l : f j (-1-x).toNat) (u : x≤(R.D*h:Nat)+(g (R.b^h-(j+1)):Int))
      (phase : R.EqD (R.row h p (j+1) x) 1) :
      ∃ w, -1-(U:Int) ≤ w ∧ 2*w≤2*((R.D*h:Nat):Int)+h ∧
        R.Reaches (R.drift h) (R.row h p (j+1) x) (R.row h p (R.b^h) w) := by
    have l' := (hf j hj).2.1 _ l
    have u' := hg (R.b^h-(j+1))
    induction n generalizing j x with
    | zero =>
      exact ⟨x,by omega,by omega,by rw [← e];exact R.reachRefl _ _⟩
    | succ n ih =>
      have align := R.rowPhase phase
      rw [show 1-(R.s p:Int)-(j+1:Nat) = a-2-j by omega] at align
      have s := c.step hg (by omega : 2-(R.D:Int) ≤ a) (by omega) hf (by omega) j hj (by omega) x l u align
      have phys := c.physical hp (by omega : j+1 < R.b^h) (by omega : -(R.b^h:Nat) ≤ x) (by omega)
      obtain ⟨w,lw,uw,r⟩ := ih (j+1) (by omega) (by omega) _ s.1 s.2
        (R.reachPhase (by omega) ⟨1,phys⟩ phase)
        ((hf _ (by omega)).2.1 _ s.1) (hg _)
      exact ⟨w,lw,uw,R.reachTrans ⟨1,phys⟩ r⟩
  have := hg (R.b^h-(i+1))
  exact aux (R.b^h-(i+1)) i (by omega) (by omega) y ((hf _ (Nat.le_refl _)).1 _ (by omega)) (by omega) ph
end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Travel
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem earliest (p : Nat → Prop) (l B : Nat) (ex : ∃ i, l ≤ i ∧ i ≤ B ∧ p i) :
    ∃ i, l ≤ i ∧ i ≤ B ∧ p i ∧ ∀ j, l ≤ j → j < i → ¬p j := by
  classical
  induction B with
  | zero =>
    obtain ⟨i,h,u,c⟩ := ex
    exact ⟨i,h,u,c,fun j _ _ => by omega⟩
  | succ B ih =>
    by_cases e : ∃ i, l ≤ i ∧ i ≤ B ∧ p i
    · obtain ⟨i,h,u,c,d⟩ := ih e
      exact ⟨i,h,by omega,c,d⟩
    obtain ⟨i,h,u,c⟩ := ex
    exact ⟨i,h,u,c,fun j u v w => e ⟨j,u,by omega,w⟩⟩

theorem travel {h p l t : Nat} {a : Int} (hh : R.D*h+2 ≤ R.b^h) (hp : (R.s p:Int) + a = 2)
    (hb : a ≤ 1) (hl : l ≤ t) (ht : t ≤ R.b^h) (v : Nat → Int)
    (step : ∀ i, l ≤ i → i < t → 0 ≤ v i ∧ v i < (R.b^h : Nat) ∧
      v (i+1) = (R.F (v i).toNat:Int)+a-R.s i) :
    R.Reaches (R.drift h) (R.row h p l (R.mirror h (v l))) (R.row h p t (R.mirror h (v t))) ∧
    v t ≤ v l + ((R.D*h+1)*t : Nat) := by
  induction hl with
  | refl => exact ⟨R.reachRefl _ _,by omega⟩
  | @step i hl ih =>
    change l ≤ i at hl
    obtain ⟨a,u,e⟩ := step i hl (by omega)
    obtain ⟨r,bound⟩ := ih (by omega) (fun j hj hj' => step j hj (by omega))
    have d := R.lowDigits h (v i).toNat (by omega)
    rw [Nat.succ_eq_add_one,e,Nat.mul_succ]
    exact ⟨R.reachTrans r ⟨1,R.rowMirror hh hp ht a u⟩, by unfold F; omega⟩

theorem activeExit {h l x : Nat} (hh : R.D*h+2 ≤ R.b^h) (phase : R.EqD x l) (hl : l ≤ x) (hx : x < R.b^h) :
    ∃ t w : Nat, l < t ∧ t ≤ R.b^h ∧ R.b^h ≤ w ∧ w ≤ R.b^h+R.D*h ∧
      R.b^h ≤ x+(R.D*h+1)*t ∧
      R.Reaches (R.drift h) (R.row h R.b l (R.mirror h x)) (R.row h R.b t (R.mirror h w)) := by
  let v := R.path l x
  have f : R.Follows v l := by intro i hi; unfold v; rw [path,if_neg (by omega)]
  have start : v l = x := R.pathStart _ _
  obtain ⟨i,a,d,c,safe⟩ := R.alignedReturn (d := 1) (m := h) R.dPos
    f l (by omega) (by rwa [start]) (by omega) (by omega)
  obtain ⟨t,g,u0,e,lt⟩ := earliest (fun j => R.b^h ≤ v j) l i ⟨i,a,by omega,by omega⟩
  have r : l < t := by by_cases q : l = t; subst t; omega; omega
  have m := R.travel (p := R.b) (a := 1) hh R.activePrefix (by decide) g (by omega : t ≤ R.b^h)
    (fun j => (v j:Int)) (by
      intro j h1 h2
      have h3 := lt j h1 h2
      have h4 := f j h1
      have h5 := safe j h1 (by omega)
      simp only [show (v j:Int).toNat = v j by omega]
      omega)

  rw [start] at m
  have u := lt (t-1) (by omega) (by omega)
  have q := R.lowDigits h (v (t-1)) (by omega)
  have z := f (t-1) (by omega)
  rw [show t-1+1 = t by omega] at z
  unfold F at z
  exact ⟨t,v t,r,by omega,e,by omega,by omega,m.1⟩

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Active
namespace ZeroCycle.Short.Radix
variable (R : Radix)

def Band (h U : Nat) (y : Int) :=
  -1-(U:Int) ≤ y ∧ 2*y≤2*((R.D*h:Nat):Int)+h

def Landed (h U x : Nat) :=
  ∃ y, R.Band h U y ∧ R.Reaches (R.drift h) x (R.row h (R.b+1) 0 y)

theorem land {h U x y : Nat} (r : R.Reaches (R.drift h) x y) (g : R.Landed h U y) :
    R.Landed h U x := by
  obtain ⟨w,h,s⟩ := g
  exact ⟨w,h,R.reachTrans r s⟩

variable {R} {k h H U J : Nat}

theorem Scene.landExit (c : R.Scene k h H U J) {q x : Nat}
    (ph : R.EqD (R.row h R.b q (R.mirror h x)) 1) (hl : q ≤ x) (hx : x < R.b^h) (u : 2*x+R.b^(h-1)≤2*R.b^h) :
    R.Landed h U (R.row h R.b q (R.mirror h x)) := by
  have hh := c.large
  obtain ⟨t,w,lt,ht,a,r,d,e⟩ := R.activeExit (h:= h) (by omega) (R.activePhase ph) hl hx
  have late : J ≤ t-1 := by
    by_cases early : t ≤ J
    · have g := c.size.delay
      have p := R.pow_mono (by omega : h-3 ≤ h-1)
      have m := Nat.mul_le_mul (by omega : 4*t ≤ 4*(J+R.startup+5)) (by omega : R.D*h+1 ≤ R.D*h+2*R.D+1)
      rw [Nat.mul_assoc 4,Nat.mul_comm t] at m
      have := R.pow_pos (h-1)
      omega
    omega
  obtain ⟨y,l,v,hr⟩ := c.control R.activePrefix (.inr rfl)
    (t-1) (by omega) (fun _ => late) (R.mirror h w)
    (by unfold mirror;omega) (by unfold mirror;omega)
    (by rw [show t-1+1 = t by omega];exact R.reachPhase (by omega) e ph)
  rw [show t-1+1 = t by omega,R.shiftBlock] at hr
  exact ⟨y,⟨l,v⟩,R.reachTrans e hr⟩

theorem Scene.activeSmall (c : R.Scene k h H U J) (q : Nat) (hq : q≤1)
    (y : Int) (hl : 0 ≤ y) (hu : 2*y≤2*((R.D*h:Nat):Int)+h) (ph : R.EqD (R.row h R.b q y) 1) :
    R.Landed h U (R.row h R.b q y) := by
  have hh := c.large
  have shape := R.base
  have p := R.pow_mono (by omega : h-1 ≤ h)
  have hd : R.b^(k+1) = R.D*h+h := by rw [R.prefixPower,← c.eq]
  have d := R.lowDigits (k+1) y.toNat (by omega)
  rw [Nat.mul_succ] at d
  let z := (R.F y.toNat:Int)+R.s q-(R.D*h:Nat)-1
  have e : R.Reaches (R.drift h) (R.row h R.b q y) (R.row h R.b (q+1) z) :=
    ⟨1,R.rowPositive (by omega) R.activePrefix (by omega) hl (by omega)⟩
  have clean := R.reachPhase (by omega) e ph
  apply R.land e
  have sq := R.small q (by omega)
  by_cases neg : z<0
  · let w := (-1-z).toNat
    rw [← R.shiftRow,show ((R.b^h:Nat):Int)+z = R.mirror h w by unfold mirror w;omega] at clean ⊢
    have hw : q ≤ w ∧ w ≤ R.D*h := by
      have g := R.activePhase clean
      have a : q ≤ w := by
        by_cases t : w < q
        · have := g.symm.step (by omega);omega
        omega
      unfold w z at *;omega
    exact c.landExit clean hw.1 (by omega) (by omega)
  have low : 0 ≤ z := by omega
  have up : 2*z≤(h:Int)+2*((R.D*k:Nat):Int)+2*R.D := by unfold z F;omega
  have t := R.lowDigits k z.toNat (by rw [← c.eq];omega)
  have sq' := R.small (q+1) (by omega)
  let v := (R.F z.toNat:Int)+R.s (q+1)-(R.D*h:Nat)-1
  have r : R.Reaches (R.drift h) (R.row h R.b (q+1) z) (R.row h R.b (q+1+1) v) :=
    ⟨1,R.rowPositive (by omega) R.activePrefix (by omega) low (by omega)⟩
  have clean' := R.reachPhase (by omega) r clean
  apply R.land r
  have hv : -1-(R.D*h:Nat) ≤ v ∧ v≤-1-((q+1:Nat):Int) := by unfold v F;omega
  let w := (-1-v).toNat
  rw [← R.shiftRow,show ((R.b^h:Nat):Int)+v = R.mirror h w by unfold mirror w;omega] at clean' ⊢
  exact c.landExit clean' (by unfold w;omega) (by unfold w;omega) (by unfold w;omega)

theorem Scene.activeLarge (c : R.Scene k h H U J) (y : Int)
    (hl : (R.b^(h-1):Nat)≤2*(y+1)) (hy : 0 ≤ y) (hu : y<(R.b^h:Nat)) (ph : R.EqD (R.row h R.b 0 y) 1) :
    R.Landed h U (R.row h R.b 0 y) := by
  let v := (R.mirror h y).toNat
  have e : y = R.mirror h v := by unfold v mirror;omega
  rw [e] at ph ⊢
  exact c.landExit ph (by omega) (by unfold v mirror;omega) (by unfold v mirror;omega)
end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Blocks
namespace ZeroCycle.Short.Radix
variable (R : Radix)

variable {h k H U J : Nat}
theorem neutralBound (c : R.Scene k h H U J) (i : Nat) (hi : i < R.b^h) (y : Int)
    (hl : -1-((R.D*h:Nat):Int) ≤ y) (hu : y ≤ ((R.D*h:Nat):Int)+R.D) (ph : R.EqD (R.row h R.D (i+1) y) 1) :
    R.Landed h U (R.row h R.D (i+1) y) := by
  obtain ⟨w,l,u,r⟩ := c.control R.neutralPrefix (.inl rfl)
    i hi (by have := R.low;omega) y hl hu ph
  apply R.land r
  have hh := c.large
  have clean := R.reachPhase (by omega) r ph
  have base := R.base
  have z := c.close
  by_cases pos : 0 ≤ w
  · rw [R.shiftBlock,← base] at clean ⊢
    exact c.activeSmall 0 (by decide) w pos u clean
  have pow : R.b^(h-1) ≤ R.b^h := R.pow_mono (by omega)
  let v := -1-((R.F (-1-w).toNat:Int)+(2-(R.D:Int))-R.s (R.b^h-1))
  have e : R.Reaches (R.drift h) (R.row h R.D (R.b^h) w) (R.row h R.D (R.b^h+1) v) := by
    have t := R.negRow (by omega) R.neutralPrefix (by omega : R.b^h-1 < R.b^h)
      (by omega : -(R.b^h:Nat) ≤ w) (by omega)
    rw [show R.b^h-1+1 = R.b^h by omega] at t
    exact ⟨1,t⟩
  have clean' := R.reachPhase (by omega) e clean
  apply R.land e
  have s1 := R.complement h 0 (by omega)
  rw [Nat.sub_zero,R.s_zero] at s1
  have s2 := R.lowDigits h (-1-w).toNat (by omega)
  have hv : -1-(U:Int) ≤ v ∧ v ≤ ((R.D*h:Nat):Int)+R.D := by unfold v F; omega
  rw [← R.shiftRow,R.shiftBlock,← base] at clean' ⊢
  by_cases p : 0 ≤ v
  · rw [R.shiftRow] at clean' ⊢
    exact c.activeSmall 1 (by decide) v p (by omega) clean'
  exact c.activeLarge _ (by omega) (by omega) (by omega) clean'

def cruise (x : Nat) : Nat → Int
  | 0 => x
  | i+1 => (R.F (cruise x i).toNat:Int)+(2-(R.D:Int))-R.s i

theorem neutralStart (c : R.Scene k h H U J) (x : Nat) (hx : x < R.b^h) (ph : R.EqD (R.row h R.D 0 (R.mirror h x)) 1) :
    R.Landed h U (R.row h R.D 0 (R.mirror h x)) := by
  have hh := c.large
  have base := R.base
  have z := c.close
  let A := R.b^h
  let v := R.cruise x
  have start : v 0 = x := rfl
  have step (i : Nat) : v (i+1) = (R.F (v i).toNat:Int)+(2-(R.D:Int))-R.s i := rfl
  have move (t : Nat) (ht : t ≤ A) (good : ∀ i < t, 0 ≤ v i ∧ v i < A) :
      R.Reaches (R.drift h) (R.row h R.D 0 (R.mirror h x)) (R.row h R.D t (R.mirror h (v t))) := by
    have move := R.travel (by omega) R.neutralPrefix (by omega) (by omega : 0 ≤ t) ht v
      (fun i _ hi => ⟨(good i hi).1,(good i hi).2,by rw [step]⟩)
    rw [start] at move
    exact move.1
  by_cases ex : ∃ i, 0 ≤ i ∧ i ≤ A ∧ ¬(0 ≤ v i ∧ v i < A)
  · obtain ⟨t,_,ht,bad,before⟩ := earliest _ _ _ ex
    have good (i : Nat) (hi : i < t) : 0 ≤ v i ∧ v i < A := by
      have := before i (by omega) hi
      omega
    have clean := R.reachPhase (by omega) (move t ht good) ph
    apply R.land (move t ht good)
    have hp : 0 < t := by by_cases q : t=0; subst t; unfold A at *; omega; omega
    have pr := good (t-1) (by omega)
    have e := step (t-1)
    rw [show t-1+1 = t by omega] at e
    change x < A at hx
    have d := R.lowDigits h (v (t-1)).toNat (by change _ < A; omega)
    have m := R.lowDigits h (t-1) (by change _ < A; omega)
    unfold F at e
    by_cases pos : 0 ≤ v t
    · have posBound := R.neutralBound c (t-1) (by change _ < A; omega) (R.mirror h (v t))
        (by unfold mirror A at *; omega) (by unfold mirror A at *; omega)
      rw [show t-1+1 = t by omega] at posBound
      exact posBound clean
    let y := -1-v t
    have l : 0 ≤ y ∧ y ≤ ((R.D*h:Nat):Int)+R.D := by unfold y; omega
    rw [show R.mirror h (v t) = ((R.b^h:Nat):Int)+y by unfold mirror y; omega,R.shiftRow] at clean ⊢
    by_cases last : t = R.b^h
    · rw [last,← R.shiftRow,R.shiftBlock,← base,R.shiftRow] at clean ⊢
      exact c.activeSmall 1 (by decide) y l.1 (by omega) clean
    exact R.neutralBound c t (by unfold A at *; omega) y (by omega) l.2 clean
  have good (i : Nat) (hi : i ≤ A) : 0 ≤ v i ∧ v i < A := by
    by_cases localBound : 0 ≤ v i ∧ v i < A
    · exact localBound
    exact (ex ⟨i,by omega,hi,localBound⟩).elim
  have clean := R.reachPhase (by omega) (move A (by omega) (fun i hi => good i (by omega))) ph
  apply R.land (move A (by omega) (fun i hi => good i (by omega)))
  have neutral : R.Neutral (R.b^h) (fun i => (v i).toNat) := by
    constructor
    · intro i hi
      have := good i hi
      change (v i).toNat < A
      omega
    · intro i hi
      have := good (i+1) hi
      have := step i
      omega
    intro i hi
    have e := R.rowPhase (R.reachPhase (by omega) (move i hi (fun j hj => good j (by omega))) ph)
    obtain ⟨n,eq⟩ := e
    obtain ⟨u,t⟩ := R.powPhase h
    have := R.neutralPrefix
    have := good i hi
    unfold mirror at eq
    exact ⟨u+1-n,by rw [Int.mul_sub,Int.mul_add,Int.mul_one];omega⟩
  have endpoint := R.neutral (by omega) c.size neutral
  have eq : R.b^h = R.D*R.b^(h-1)+R.b^(h-1) := by
    have := R.prefixPower (h-1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ h)] at this
  have u := good A (by omega)
  unfold A at *
  rw [R.shiftBlock,← base] at clean ⊢
  exact c.activeLarge _ (by unfold mirror; omega) (by unfold mirror; omega)
    (by unfold mirror; omega) clean

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Physical
namespace ZeroCycle.Short.Radix
variable (R : Radix)

variable {R} {k h H U J : Nat}

theorem Scene.through (c : R.Scene k h H U J) (x : Nat) (hx : x ≤ R.D*(R.b^h*R.b^h)) (ph : R.EqD x 1) :
    R.Landed h U x := by
  have a := c.large
  have entryBound (i : Nat) (l : i < R.D*(R.b^h*R.b^h)) : R.s i + R.drift h ≤ R.b^h+R.D*h+R.D+1 := by
    have p := R.digitUnder (d:= R.D) (k:= h+h) (x:= i) (by rw [R.base];omega) (by rwa [Nat.pow_add])
    rw [Nat.mul_add] at p
    unfold drift
    omega
  obtain ⟨u,hu,e⟩ := R.entry (Or.inl (by unfold drift;omega)) hx entryBound
  have clean := R.reachPhase (by omega) e ph
  apply R.land e
  rw [show R.D*(R.b^h*R.b^h)+u = R.row h R.D 0 u by unfold row;rw [Nat.add_zero,Nat.mul_assoc];omega] at clean ⊢
  by_cases low : u < R.b^h
  · have t : (u:Int) = R.mirror h (R.b^h-1-u : Nat) := by unfold mirror;omega
    rw [t] at clean ⊢
    exact R.neutralStart c _ (by omega) clean
  have eq : (u:Int)=((R.b^h:Nat):Int)+(u-R.b^h:Nat) := by omega
  rw [eq,R.shiftRow] at clean ⊢
  exact R.neutralBound c 0 (R.pow_pos _) _ (by omega) (by omega) clean

theorem Scene.lastEntry (c : R.Scene k h H U J) {y : Int} (hy : R.Band h U y) :
    ∃ z : Int, -1-(U:Int)-(R.D*h:Nat)-1 ≤ z ∧ z≤(R.D*h:Nat) ∧
      R.T (R.drift h) (R.row h (R.b+1) 0 y) = R.row h (R.b+1) 1 z := by
  have l := c.large
  have u := c.close
  have le := R.pow_mono (by omega : h-1 ≤ h)
  unfold Band at hy
  by_cases pos : 0 ≤ y
  · have d := R.lowDigits (k+1) y.toNat (by rw [R.prefixPower,← c.eq];omega)
    rw [Nat.mul_succ] at d
    refine ⟨_,?_,?_,R.rowPositive (by omega) R.finalPrefix (R.pow_pos h) pos (by omega)⟩
    · omega
    rw [R.s_zero]
    unfold F
    omega
  have t := R.negRow (by omega) R.activePrefix (by omega : R.b^h-1 < R.b^h)
    (by omega : -(R.b^h:Nat) ≤ y) (by omega)
  rw [show R.b^h-1+1 = R.b^h by omega,← R.shiftRow h R.b (R.b^h),R.shiftBlock,
    R.shiftBlock,R.shiftRow] at t
  have e := R.complement h 0 (R.pow_pos _)
  rw [Nat.sub_zero,R.s_zero] at e
  have g := R.lowDigits h (-1-y).toNat (by omega)
  exact ⟨_,by unfold F;omega,by omega,t⟩

theorem Scene.finalShift (_c : R.Scene k h H U J) (i t : Nat) (e : i+1+t+1 = R.b^h) (x : Int) :
    R.shift h i 0 x = R.update (R.D*h) 1 t x := by
  have a := R.complement h i (by omega)
  have g := R.complement h (i+1) (by omega)
  rw [show R.b^h-1-i = t+1 by omega] at a
  rw [show R.b^h-1-(i+1) = t by omega] at g
  unfold shift update F
  split <;> omega

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Last
namespace ZeroCycle.Short.Radix
variable (R : Radix)

variable {R} {k h H U J : Nat}

theorem Scene.last (c : R.Scene k h H U J) {y : Int} (hy : R.Band h U y)
    (ph : R.EqD (R.row h (R.b+1) 0 y) 1) :
    ∃ z : Int, R.Trace (R.D*h) 1 (R.b^h-1)
      (fun t => R.run (R.D*h) 1 t (R.b^h-1-t) z) ∧
      ∀ t ≤ R.b^h-1, R.Within (R.D*h) (R.run (R.D*h) 1 t (R.b^h-1-t) z) ∧
      R.Reaches (R.drift h) (R.row h (R.b+1) 0 y)
        (R.row h (R.b+1) (R.b^h-t) (R.run (R.D*h) 1 t (R.b^h-1-t) z)) := by
  have big := c.large
  obtain ⟨z,lo,up,init⟩ := c.lastEntry hy
  let x := fun t => R.run (R.D*h) 1 t (R.b^h-1-t) z
  have tr : R.Trace (R.D*h) 1 (R.b^h-1) x := by
    intro i hi
    unfold x
    rw [show R.b^h-1-i=1+(R.b^h-1-(i+1)) by omega,R.runSplit,run,run,Nat.add_zero]
  obtain ⟨A,V,fw,af,av,_,vw,vs⟩ := c.size.window
  obtain ⟨f,hf⟩ := fw 0
  have roll : R.Rolling 0 A V 0 f := by
    intro i hi
    have r := hf i hi
    refine ⟨r.1,r.2.1,?_⟩
    intro u hu align
    by_cases l : R.F u < R.s i
    · apply (hf (i+1) (by omega)).1;omega
    exact r.2.2 _ hu (by intro _;simpa using align) _ (by omega)
  obtain ⟨g,hg⟩ := c.bound
  let start := R.row h (R.b+1) 0 y
  have aux (n t : Nat) (e : n+1+t = R.b^h) :
      f n (-1-x t).toNat ∧ x t≤(R.D*h:Nat)+(g t:Int) ∧
      R.Reaches (R.drift h) start (R.row h (R.b+1) (n+1) (x t)) := by
    induction n generalizing t with
    | zero =>
      have hz : x t = z := by unfold x;rw [show R.b^h-1-t=0 by omega,run]
      rw [hz]
      exact ⟨(hf 0 (by omega)).1 _ (by omega),by omega,1,init⟩
    | succ n ih =>
      obtain ⟨a,u,r⟩ := ih (t+1) (by omega)
      have t1 := (hf n (by omega)).2.1 _ a
      have t2 := hg (t+1)
      have eq := c.finalShift n t (by omega) (x (t+1))
      rw [← tr t (by omega)] at eq
      have bnd := c.step hg (by omega : 2-(R.D:Int)≤0) (by omega) roll
        (by omega) n (by omega) (by omega) (x (t+1)) a (by rw [show R.b^h-(n+1) = t+1 by omega];exact u)
        (by
          have q := R.rowPhase (R.reachPhase (by omega) r ph)
          have := R.finalPrefix
          rwa [show 1-(R.s (R.b+1):Int)-(n+1:Nat)=0-2-n by omega] at q)
      dsimp only at bnd
      rw [eq,show R.b^h-(n+1+1) = t by omega] at bnd
      have phys := c.physical R.finalPrefix (by omega : n+1 < R.b^h)
        (by omega : -(R.b^h:Nat) ≤ x (t+1)) (by omega)
      rw [eq] at phys
      exact ⟨bnd.1,bnd.2,R.reachTrans r ⟨1,phys⟩⟩
  refine ⟨z,tr,?_⟩
  intro t ht
  obtain ⟨m,p,r⟩ := aux (R.b^h-1-t) t (by omega)
  have l := (hf _ (Nat.zero_le _)).2.1 _ m
  have := hg t
  rw [show R.b^h-1-t+1 = R.b^h-t by omega] at r
  change R.Within (R.D*h) (x t) ∧ _
  exact ⟨by unfold Within;omega,r⟩

theorem Scene.common (c : R.Scene k h H U J)
    (hc : R.Collapse (R.D*h) 1) :
    ∃ Z < R.b^(2*h+2), ∀ x ≤ R.D*(R.b^h*R.b^h), R.EqD x 1 → R.Reaches (R.drift h) x Z := by
  have big := c.large
  have d := R.base
  have len : R.U (R.D*h) ≤ R.b^h-1 := by
    have l : R.D*h/(2*R.D) < h := (Nat.div_lt_iff_lt_mul (by omega : 0<2*R.D)).mpr (by
      rw [Nat.mul_comm h,Nat.mul_assoc];omega)
    have : R.U (R.D*h) < R.b^h := R.powStrict l
    omega
  obtain ⟨v,hv⟩ := hc
  let Z := R.row h (R.b+1) (R.b^h) v
  have ready (x : Nat) (hx : x ≤ R.D*(R.b^h*R.b^h)) (px : R.EqD x 1) :
      R.Reaches (R.drift h) x Z ∧ v<(R.b^h:Nat) := by
    obtain ⟨y,hy,hr⟩ := c.through _ hx px
    obtain ⟨z,tr,hz⟩ := c.last hy (R.reachPhase (by omega) hr px)
    obtain ⟨a,r⟩ := hz 0 (by omega)
    have g := R.traceRun tr 0 (R.U (R.D*h)) (by omega)
    have q := R.rowPhase (R.reachPhase (by omega) (R.reachTrans hr (hz _ len).2) px)
    have p := R.finalPrefix
    obtain ⟨m,e⟩ := R.powPhase h
    have al := q.trans (show R.EqD _ ((R.U (R.D*h):Int)-2) from ⟨-m,by rw [Int.mul_neg];omega⟩)
    rw [Nat.zero_add,hv _ (hz _ len).1 al] at g
    rw [Nat.sub_zero,g] at r

    have w : R.W (R.D*h) < R.b^h := R.powStrict
      ((Nat.div_lt_iff_lt_mul (by omega : 0<5*R.D)).mpr
        (by rw [Nat.mul_comm h,Nat.mul_assoc];omega))
    rw [g] at a
    exact ⟨R.reachTrans hr r,by unfold Within at a;omega⟩
  refine ⟨Z,?_,fun x l e => (ready _ l e).1⟩
  have hv' := (ready 1 (Nat.mul_pos R.dPos (Nat.mul_pos (R.pow_pos _) (R.pow_pos _))) (.refl _)).2
  have p := R.pow_pos h
  have m := Nat.le_mul_of_pos_left (R.b^h) p
  have a : R.b+3 < R.b^2 := by change _ < R.M;have := R.squareLarge;omega
  have u := Nat.mul_le_mul_right (R.b^h*R.b^h) (Nat.le_of_lt a)
  unfold Z row
  rw [show 2*h+2 = h+h+2 by omega,Nat.pow_add,Nat.pow_add,
    Nat.mul_comm _ (R.b^2),Nat.add_mul,Nat.mul_assoc]
  rw [Nat.add_mul R.b 3] at u
  rw [Nat.add_mul R.b 1,Nat.one_mul]
  omega

end ZeroCycle.Short.Radix

-- ZeroCycle.Short.Prefix
-- 在共同的高位前缀下提升低位的迭代，再为任意有界的起点集构造一个公共值。
namespace ZeroCycle.Short.Radix
variable (R : Radix)

def ones : Nat → Nat
  | 0 => 0
  | n+1 => R.b*ones n+1

theorem onesSpec (n : Nat) : R.s (R.ones n) = n ∧ R.ones n < R.b^n ∧ n ≤ R.ones n := by
  induction n with
  | zero => simp [ones,R.s_zero]
  | succ n ih =>
    have a := Nat.mul_le_mul_left R.b ih.2.1
    rw [Nat.mul_succ] at a
    have := Nat.le_mul_of_pos_left (R.ones n) R.pos
    have := R.large
    rw [ones,R.digit _ _ R.nontriv,Nat.pow_succ,Nat.mul_comm (R.b^n)]
    omega

theorem iterLower (e x n : Nat) : x ≤ iter (R.T e) n x := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [iter]
    exact Nat.le_trans (by unfold T F;omega : x ≤ R.T e x) (ih _)

theorem prefixStep (e P L x : Nat) (hx : x < R.b^L) :
    R.T e (P*R.b^L+x) = P*R.b^L+R.T (e+R.s P) x := by
  unfold T F
  rw [R.prefixSum _ _ _ hx]
  omega

theorem prefixReach {e P L x z : Nat} (h : R.Reaches (e+R.s P) x z) (hz : z < R.b^L) :
    R.Reaches e (P*R.b^L+x) (P*R.b^L+z) := by
  obtain ⟨n,eq⟩ := h
  refine ⟨n,?_⟩
  induction n generalizing x with
  | zero =>
    change x = z at eq
    rw [eq]
    rfl
  | succ n ih =>
    have := R.iterLower (e+R.s P) x (n+1)
    rw [iter,R.prefixStep _ _ _ _ (by omega)]
    exact ih eq

theorem Scene.cover {k h H U J : Nat} (c : R.Scene k h H U J)
    (hc : R.Collapse (R.D*h) 1) (n e : Nat) (hn : n ≤ h) (he : e < R.drift h) :
    ∃ Z, ∀ x ≤ n, (0 < e ∨ 0 < x) → R.EqD ((x:Int)+e) 0 → R.Reaches e x Z := by
  have a := c.large
  let d := R.drift h
  let L := 2*h+2
  let P := R.ones (d-e)
  let N := P*R.b^L
  obtain ⟨weight,small,bnd⟩ := R.onesSpec (d-e)
  have pp : 0 < P := by unfold P d at *;omega
  have upper : n ≤ N := by
    have := Nat.le_mul_of_pos_left (R.b^L) pp
    have := R.grows L
    unfold N L at *
    omega
  have budget : R.D*(d-e+L)+e ≤ R.D*(R.b^h*R.b^h)+1 := by
    have s := Nat.mul_le_mul_left (R.b^h) (by omega : 2 ≤ R.b^h)
    have t : d+L ≤ R.b^h*R.b^h := by unfold d L drift;omega
    have c' := Nat.mul_le_mul_left R.D t
    have f := Nat.le_mul_of_pos_left e R.dPos
    have w : R.D*(d-e+L)+R.D*e = R.D*(d+L) := by
      rw [← Nat.mul_add,show d-e+L+e = d+L by unfold d;omega]
    omega
  obtain ⟨v,hv,g⟩ := c.common hc
  refine ⟨N+v,?_⟩
  intro x hx hp ph
  have digit (i : Nat) (lt : i < N) : R.s i+e ≤ R.D*(R.b^h*R.b^h)+1 := by
    have l : i < R.b^(d-e+L) := by
      rw [Nat.pow_add]
      exact Nat.lt_of_lt_of_le lt (Nat.mul_le_mul_right _ (Nat.le_of_lt small))
    have := R.lowDigits _ _ l
    omega
  obtain ⟨y,hy,t⟩ := R.entry hp (by omega) digit
  have loc : R.Reaches (e+R.s P) y v := by
    rw [show e+R.s P = R.drift h by unfold P;rw [weight];unfold d;omega]
    apply g _ hy
    apply R.localPhase (R.driftPhase (h:= h) (by omega))
    obtain ⟨i,m⟩ := R.zeroReach t ph
    obtain ⟨j,q⟩ := (R.byPower P L).trans (R.digitPhase P)
    have eq : R.s P+e = R.drift h := by unfold P;rw [weight];unfold d;omega
    change (↑(P*R.b^L+y:Nat):Int)+e=_ at m
    exact ⟨i-j,by rw [Int.mul_sub];omega⟩
  exact R.reachTrans t (R.prefixReach loc hv)

theorem driftCover (n e : Nat) :
    ∃ Z, ∀ x ≤ n, (0 < e ∨ 0 < x) → R.EqD ((x:Int)+e) 0 → R.Reaches e x Z := by
  let r := n+e
  let k := R.scale r
  let h := R.b^k
  have kbig : R.b^R.B ≤ k := Nat.le_of_lt (R.scaleBig _).1
  have g : 100+r ≤ k := (R.scaleBig _).2
  have hh : k < h := R.grows _
  obtain ⟨H,U,J,s⟩ := R.towerSize h (by omega)
  have c : R.Scene k h H U J := ⟨kbig,rfl,s⟩
  have a := c.large
  apply Scene.cover R c (R.signed r).2 n e
  · unfold r at *;omega
  unfold drift
  unfold r at *
  omega

theorem claim (e x y : Nat) (hx : 0 < e ∨ 0 < x) (hy : 0 < e ∨ 0 < y)
    (px : R.EqD ((x:Int)+e) 0) (py : R.EqD ((y:Int)+e) 0) : R.Meet e x y := by
  obtain ⟨v,h⟩ := R.driftCover (x+y) e
  obtain ⟨i,l⟩ := h x (by omega) hx px
  obtain ⟨j,r⟩ := h y (by omega) hy py
  exact ⟨i,j,l.trans r.symm⟩

end ZeroCycle.Short.Radix

-- ZeroCycle.Short
namespace ZeroCycle.Short
namespace Radix
variable (R : Radix)

theorem doublePhase (e x i : Nat) :
    R.EqD ((iter (R.T e) i x:Int)+e) ((2^i*(x+e):Nat):Int) := by
  induction i with
  | zero => simp only [iter,Nat.pow_zero,Nat.one_mul,Int.natCast_add];exact .refl _
  | succ i ih =>
    rw [iter_add _ i 1,Nat.pow_succ,Nat.mul_comm (2^i),Nat.mul_assoc]
    let y := iter (R.T e) i x
    obtain ⟨m,f⟩ := ih
    obtain ⟨n,g⟩ := R.sDiff y
    change (y:Int)+e=_ at f
    change R.EqD ((R.T e y:Int)+e) _
    unfold T F
    exact ⟨m+m+n,by rw [Int.mul_add,Int.mul_add];omega⟩

theorem eventual (e x i : Nat) (p : R.D ∣ 2^i*(x+e)) :
    R.EqD ((iter (R.T e) i x:Int)+e) 0 := by
  apply (R.doublePhase e x i).trans
  obtain ⟨m,f⟩ := p
  exact ⟨m,by rw [f,Int.natCast_mul,Int.zero_add]⟩

theorem basin (e x y : Nat) (hx : 0 < e ∨ 0 < x) (hy : 0 < e ∨ 0 < y)
    (px : ∃ i : Nat, R.D ∣ 2^i*(x+e)) (py : ∃ j : Nat, R.D ∣ 2^j*(y+e)) :
    R.Meet e x y := by
  obtain ⟨i,p⟩ := px
  obtain ⟨j,q⟩ := py
  have l := R.iterLower e x i
  have u := R.iterLower e y j
  obtain ⟨r,t,z⟩ := R.claim e _ _ (by omega) (by omega) (R.eventual e x i p) (R.eventual e y j q)
  exact ⟨i+r,j+t,by rw [iter_add,iter_add _ j,z]⟩

end Radix

end ZeroCycle.Short

open OMA.S_oeis_a230107

private theorem digitRec (x : ℕ) :
    (Nat.digits 10 x).sum = (Nat.digits 10 (x / 10)).sum + x % 10 := by
  by_cases h : x = 0
  · simp [h]
  rw [Nat.digits_def' (by decide : 2 ≤ 10) (Nat.pos_of_ne_zero h), List.sum_cons, Nat.add_comm]

namespace ZeroCycle.Short

private abbrev ten : Radix := ⟨10,9,by decide,by decide,by decide,by decide⟩

private theorem agree (x : ℕ) : ten.s x = (Nat.digits 10 x).sum := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x = 0
    · rw [h, ten.s_zero]; rfl
    rw [ten.s_div, digitRec x, ih _ (Nat.div_lt_self (by omega) ten.nontriv)]

theorem convertIter (i x : ℕ) : Radix.iter (ten.T 0) i x = step^[i] x := by
  have e : ten.T 0 = step := by
    funext t
    unfold Radix.T Radix.F step
    rw [agree]; rfl
  rw [e]
  induction i generalizing x with
  | zero => rfl
  | succ i ih => exact ih (step x)

theorem nine : OMA.R_oeis_a230107_R1.H1 := by
  intro n hn h
  obtain ⟨i,j,g⟩ := ten.basin 0 n 9 (.inr hn) (.inr (by decide))
    ⟨0,show 9 ∣ 2^0*(n+0) by simpa using h⟩ ⟨0,by decide⟩
  exact ⟨i,j,by rw [← convertIter, ← convertIter j, g]⟩

end ZeroCycle.Short

theorem OMA.solution : OMA.R_oeis_a230107_R1.H1 := ZeroCycle.Short.nine
