import OMAStatements.S_oeis_a065075
import Mathlib

/-!
# Every nonmultiple of three occurs in OEIS A065075

Franklin T. Adams-Watters's question, https://oeis.org/A065075.
The formal statement in this repository is due to @bear20252026.

Write s for the decimal digit sum. The running total starts at 1 and
moves by x ↦ x + s(x). To prescribe the digit sum of a visited point,
we first force the orbit into one of six possible positions at a large
decimal scale. The entry estimates are adapted from Woohyuk Cho's
Exactly three digital rivers in base ten, version 1, 23 December 2026,
especially Sections 7 and 8, https://doi.org/10.5281/zenodo.25549638.
The accompanying MIT-licensed Lean sources are adapted below, including
a new verification of the decimal tables using upper bounds on blocks.

The argument after entry (namespace RiverBand) changes the terminal
parameters. We vary a third switch and the location of a decimal carry.
Seven overlapping intervals close under multiplication of the scale by
ten. Twenty more intervals and finite trajectories handle the initial
range. The final argument returns to the actual index in A065075.
-/

/-!
# Decimal digital rivers · radix and terminal recurrence

Adapted from the Lean development by Woohyuk Cho
(https://zenodo.org/records/25549638, A096303/generalization, zero_cycle and all_bases).
The included definitions and lemmas are credited to that author. The files are
selected for the unit-class descent and adapted to Lean 4.33.1.
Some applications below use different terminal digits.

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
section
namespace ZeroCycle.Short
structure Radix where
  b : Nat
  D : Nat
  minD : 5≤D
  maxD : D≤15
  base : b=D+1

namespace Radix
variable (R : Radix)

/-- The phase is prescribed from the first row. -/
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
theorem s_div (x : Nat) : R.s x=R.s (x/R.b)+x%R.b := by
  by_cases h : x=0
  · subst x; simp [R.s_zero]
  rw [s, if_neg h, Nat.add_comm]

theorem digit (p i : Nat) (hi : i<R.b) : R.s (R.b*p+i) = R.s p + i := by
  rw [R.s_div (R.b*p+i),Nat.mul_add_div R.pos,Nat.mul_add_mod,Nat.mod_eq_of_lt hi,
      Nat.div_eq_of_lt hi,Nat.add_zero]

theorem small (x : Nat) (h : x<R.b) : R.s x=x := by
  simpa [R.s_zero] using R.digit 0 x h

theorem s_pos (x : Nat) (hx : 0<x) : 0<R.s x := by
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
    have e : q*R.b^(m+1)+x=R.b*(q*R.b^m+x/R.b)+x%R.b := by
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
    have e : R.b^m*R.b-1-x=R.b*(R.b^m-1-x/R.b)+(R.D-x%R.b) := by
      rw [Nat.mul_comm (R.b^m) R.b,Nat.mul_sub,Nat.mul_sub,Nat.mul_one]
      omega
    rw [e,R.digit _ _ (by omega),R.s_div x,Nat.mul_succ]
    have := ih _ hdiv
    omega

end Radix
end ZeroCycle.Short
end

-- ZeroCycle.Short.Digits
section
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem congrS (x : Nat) : ∃ j : Nat, x=R.s x+R.D*j := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x=0
    · exact ⟨0,by simp [h,R.s_zero]⟩
    obtain ⟨j,e⟩ := ih (x/R.b) (Nat.div_lt_self (by omega) R.nontriv)
    refine ⟨x/R.b+j,?_⟩
    have hd := Nat.div_add_mod x R.b
    have hm : R.b*(x/R.b)=R.D*(x/R.b)+x/R.b := by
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
    by_cases r : x%R.b+1<R.b
    · rw [show x+1=R.b*(x/R.b)+(x%R.b+1) by omega,R.digit _ _ r,Nat.add_assoc]
    have := R.large
    have t := ih (x/R.b) (Nat.div_lt_self (by omega) R.nontriv)
    rw [show x+1=R.b*(x/R.b+1)+0 by rw [Nat.mul_succ];omega,R.digit _ _ R.pos]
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
    by_cases e : x%R.b+y%R.b<R.b
    · rw [show x+y=R.b*(x/R.b+y/R.b)+(x%R.b+y%R.b) by rw [Nat.mul_add];omega,
        R.digit _ _ e,R.s_div x,R.s_div y]
      omega
    have m := R.nextDigit (x/R.b+y/R.b)
    rw [show x+y=R.b*(x/R.b+y/R.b+1)+(x%R.b+y%R.b-R.b) by rw [Nat.mul_succ,Nat.mul_add];omega,
        R.digit _ _ (by omega),R.s_div x,R.s_div y]
    omega

theorem twoDigitNext {x : Nat} (h : x+1<R.b^2) :
    R.s x+1 ≤ R.s (x+1)+R.D := by
  have r := Nat.mod_lt x R.pos
  have d := Nat.div_add_mod x R.b
  have t := R.base
  rw [Nat.pow_two] at h
  by_cases a : x%R.b+1<R.b
  · rw [show x+1=R.b*(x/R.b)+(x%R.b+1) by omega,R.digit _ _ a,R.s_div x]
    omega
  have l : x/R.b+1<R.b := by
    apply Nat.lt_of_mul_lt_mul_left (a := R.b)
    rw [Nat.mul_succ]
    omega
  rw [show x+1=R.b*(x/R.b+1)+0 by rw [Nat.mul_succ];omega,
    R.digit _ _ R.pos,R.s_div x,R.small (x/R.b+1) l,R.small (x/R.b) (by omega)]
  omega

theorem monotoneOne {x : Nat} (h : x+R.D<R.b^3) : R.F x ≤ R.F (x+R.D) := by
  have p := Nat.div_add_mod x R.b
  have q := Nat.mod_lt x R.pos
  have a := R.base
  unfold F
  rw [R.s_div x]
  by_cases r : x%R.b=0
  · rw [show x+R.D=R.b*(x/R.b)+R.D by omega,R.digit _ _ (by omega)]
    omega
  have l : x/R.b+1<R.b^2 := by
    have t : R.b*(x/R.b+1)<R.b*R.b^2 := by
      rw [Nat.mul_succ,Nat.mul_comm R.b (R.b^2),← Nat.pow_succ,show Nat.succ 2=3 by rfl]
      omega
    exact Nat.lt_of_mul_lt_mul_left t
  have t := R.twoDigitNext l
  rw [show x+R.D=R.b*(x/R.b+1)+(x%R.b-1) by rw [Nat.mul_succ];omega,R.digit _ _ (by omega),Nat.mul_succ]
  omega

theorem monotoneMany (x j : Nat) (h : x+R.D*j < R.b^3) : R.F x ≤ R.F (x+R.D*j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,← Nat.add_assoc] at h ⊢
    exact Nat.le_trans (ih (by omega)) (R.monotoneOne h)

end ZeroCycle.Short.Radix
end

-- ZeroCycle.Short.Phase
section
namespace ZeroCycle.Short.Radix
variable (R : Radix)

/-- Equality modulo R.D, with a signed witness. -/
def EqD (x y : Int) := ∃ n : Int, x=y+(R.D:Int)*n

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
theorem EqD.step {x y : Int} (a : R.EqD x y) (l : y<x) : y+(R.D:Int) ≤ x := by
  obtain ⟨n,rfl⟩ := a
  have p : 0<(R.D:Int) := by have := R.dPos;omega
  have hn : 1≤n := by
    by_cases h : n≤0
    · have := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt p);rw [Int.mul_zero] at this;omega
    omega
  have := Int.mul_le_mul_of_nonneg_left hn (Int.le_of_lt p)
  rw [Int.mul_one] at this
  omega

theorem EqD.small {x y : Int} (a : R.EqD x y) (l : 0 ≤ x) (u : x < R.D)
    (l' : 0 ≤ y) (u' : y < R.D) : x=y := by
  by_cases h : y<x
  · have := a.step h;omega
  by_cases g : x<y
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

theorem phaseRep (x : Int) : ∃ r : Nat, r < R.D ∧ R.EqD r x := by
  have p : 0<(R.D:Int) := by have := R.dPos;omega
  have h := Int.emod_lt_of_pos x p
  have l := Int.emod_nonneg x (by omega : (R.D:Int)≠0)
  refine ⟨(x%R.D).toNat,by omega, -(x/R.D),?_⟩
  rw [Int.mul_neg]
  have := Int.emod_add_mul_ediv x R.D
  omega

theorem monotone {x y : Nat} (a : R.EqD x y) (le : x≤y) (h : y<R.b^3) : R.F x ≤ R.F y := by
  obtain ⟨n,e⟩ := a.symm
  have nn : 0 ≤ n := by
    by_cases l : n ≤ -1
    · have p := R.dPos
      have := Int.mul_le_mul_of_nonneg_left l (by omega : (0:Int) ≤ R.D)
      rw [Int.mul_neg,Int.mul_one] at this
      omega
    omega
  have z : y=x+R.D*n.toNat := by
    have hn : (n.toNat:Int)=n := by omega
    have d : ((R.D*n.toNat:Nat):Int)=(R.D:Int)*n := by rw [Int.natCast_mul,hn]
    omega
  rw [z] at h ⊢
  exact R.monotoneMany _ _ h

end ZeroCycle.Short.Radix
end

-- ZeroCycle.Short.Geometry
section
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

def Reaches (d x v : Nat) := ∃ i, iter (R.T d) i x=v

theorem reachRefl (d x : Nat) : R.Reaches d x x := ⟨0,rfl⟩
theorem reachStep (d x : Nat) : R.Reaches d x (R.T d x) := ⟨1,rfl⟩

theorem reachTrans {d x y z : Nat} (a : R.Reaches d x y) (g : R.Reaches d y z) :
    R.Reaches d x z := by
  obtain ⟨i,e⟩ := a
  obtain ⟨j,l⟩ := g
  exact ⟨i+j,by rw [iter_add,e,l]⟩

theorem entry {d N B x : Nat} (hp : 0<d ∨ 0<x) (hx : x≤N)
    (hb : ∀ i<N, R.s i + d ≤ B+1) : ∃ y≤B, R.Reaches d x (N+y) := by
  by_cases h : x=N
  · subst x;exact ⟨0,Nat.zero_le _,R.reachRefl _ _⟩
  have step : x<R.T d x := by
    unfold T F
    rcases hp with h'|h'
    · omega
    have := R.s_pos x h'
    omega
  by_cases hs : R.T d x≤N
  · obtain ⟨y,l,e⟩ := entry (x:=R.T d x) (by omega) hs hb
    exact ⟨y,l,R.reachTrans (R.reachStep _ _) e⟩
  have := hb x (by omega)
  refine ⟨R.T d x-N,?_,?_⟩
  · unfold T F at *;omega
  rw [Nat.add_sub_of_le (by omega : N≤R.T d x)]
  exact R.reachStep _ _
termination_by N-x
decreasing_by omega

theorem byPower (x h : Nat) : R.EqD (x*R.b^h:Nat) x := by
  obtain ⟨m,e⟩ := R.powPhase h
  have := congrArg (fun y : Int => (x:Int)*y) e
  refine ⟨(x:Int)*m,?_⟩
  rw [Int.mul_add,Int.mul_one,Int.mul_left_comm (x:Int) R.D] at this
  rw [Int.natCast_mul]
  exact this

end ZeroCycle.Short.Radix
end

-- ZeroCycle.Short.Prefix
section
namespace ZeroCycle.Short.Radix
variable (R : Radix)

def ones : Nat → Nat
  | 0 => 0
  | n+1 => R.b*ones n+1

theorem onesSpec (n : Nat) : R.s (R.ones n)=n ∧ R.ones n<R.b^n ∧ n≤R.ones n := by
  induction n with
  | zero => simp [ones,R.s_zero]
  | succ n ih =>
    have a := Nat.mul_le_mul_left R.b ih.2.1
    rw [Nat.mul_succ] at a
    have := Nat.le_mul_of_pos_left (R.ones n) R.pos
    have := R.large
    rw [ones,R.digit _ _ R.nontriv,Nat.pow_succ,Nat.mul_comm (R.b^n)]
    omega

theorem iterLower (e x n : Nat) : x≤ iter (R.T e) n x := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [iter]
    exact Nat.le_trans (by unfold T F;omega : x≤R.T e x) (ih _)

theorem prefixStep (e P L x : Nat) (hx : x<R.b^L) :
    R.T e (P*R.b^L+x)=P*R.b^L+R.T (e+R.s P) x := by
  unfold T F
  rw [R.prefixSum _ _ _ hx]
  omega

theorem prefixReach {e P L x z : Nat} (h : R.Reaches (e+R.s P) x z) (hz : z<R.b^L) :
    R.Reaches e (P*R.b^L+x) (P*R.b^L+z) := by
  obtain ⟨n,eq⟩ := h
  refine ⟨n,?_⟩
  induction n generalizing x with
  | zero =>
    change x=z at eq
    rw [eq]
    rfl
  | succ n ih =>
    have := R.iterLower (e+R.s P) x (n+1)
    rw [iter,R.prefixStep _ _ _ _ (by omega)]
    exact ih eq

end ZeroCycle.Short.Radix
end

-- ZeroCycle.Short
section
namespace ZeroCycle.Short
def radix (b : Nat) (hb : 6≤b) (ub : b≤16) : Radix := ⟨b,b-1,by omega,by omega,by omega⟩

end ZeroCycle.Short
end

-- Classification.Chain
section
namespace Classification.Gate

open ZeroCycle.Short
variable (R : Radix)

/-- The first passage from the current block to the next. The last
    input, as opposed to the output, must still be in the block. -/
def Cross (k d u v : Nat) : Prop :=
  ∃ t, R.Reaches d u t ∧ t<R.b^k ∧ R.T d t=R.b^k+v

theorem crossLift {k e q u v : Nat} (h : Cross R k (e+R.s q) u v) :
    R.Reaches e (q*R.b^k+u) ((q+1)*R.b^k+v) := by
  obtain ⟨t,r,lt,eq⟩ := h
  apply R.reachTrans (R.prefixReach r lt)
  refine ⟨1,?_⟩
  change R.T e _=_
  rw [R.prefixStep _ _ _ _ lt,eq,Nat.succ_mul,Nat.add_assoc]

/-- A path in local coordinates. With j+1 blocks remaining, the
    active coefficient is a+j. The last drift d applies after the carry. -/
def Chain (h a d : Nat) : Nat → Nat → Nat → Prop
  | 0,u,J => R.Reaches d u J ∧ J<R.b^(h+h)
  | j+1,u,J => ∃ v, Cross R (h+h) (R.b^h-R.D*h-(a+j)) u v ∧ Chain h a d j v J

theorem chainLift {e M h a d j u J : Nat}
    (large : 5≤M) (post : e+R.s (M+1)=d)
    (coeff : ∀ i≤4, e+R.s (M-i)+R.D*h+(a+i)=R.b^h)
    (hj : j≤4) (path : Chain R h a d j u J) :
    R.Reaches e ((M+1-j)*R.b^(h+h)+u) ((M+1)*R.b^(h+h)+J) := by
  induction j generalizing u with
  | zero =>
    rw [Chain,← post] at path
    exact R.prefixReach path.1 path.2
  | succ j ih =>
    rw [Chain] at path
    obtain ⟨v,t,r⟩ := path
    have loc : R.b^h-R.D*h-(a+j)=e+R.s (M-j) := by have := coeff j (by omega);omega
    rw [loc] at t
    rw [show M+1-(j+1)=M-j by omega]
    apply R.reachTrans (crossLift R t)
    rw [show M-j+1=M+1-j by omega]
    exact ih (by omega) r

end Classification.Gate
end

-- Classification.Clock
section
namespace Classification.Clock
variable (R : ZeroCycle.Short.Radix)
def drift (h a : Nat) := R.b^h-R.D*h-a
end Classification.Clock
end

-- Classification.Terminal
section
namespace Classification.Terminal
open ZeroCycle.Short
variable (R : Radix)

/-- There are m full rows left before the carry. Carry offsets and
    the common target use the new drift d. -/
def Tail (h a d J : Nat) : Nat → Nat → Prop
  | 0,y => y<R.b^h ∧ R.Reaches d y J ∧ J<R.b^(h+h)
  | m+1,y => y<R.b^h ∧ ∃ z, y+R.s y=z+a+R.s m ∧ Tail h a d J m z

def row (h m y : Nat) := (R.b^h-m)*R.b^h+y

def mark (h t w : Nat) := (R.b^h-t)*R.b^h-1-w

variable {h a d u J m y z t w : Nat}

theorem before (left : m+1≤R.b^h) (small : y<R.b^h) :
    row R h (m+1) y<R.b^(h+h) := by
  have g := Nat.mul_le_mul_right (R.b^h) (show R.b^h-(m+1)+1≤R.b^h by omega)
  rw [Nat.succ_mul] at g
  rw [row,Nat.pow_add];omega

theorem rowStep (fit : R.D*h+a≤R.b^h) (left : m+1≤R.b^h) (small : y<R.b^h)
    (eq : y+R.s y=z+a+R.s m) :
    R.T (Clock.drift R h a) (row R h (m+1) y)=row R h m z := by
  have comp := R.complement h m left
  unfold row Radix.T Radix.F Clock.drift
  rw [R.prefixSum _ _ _ small,show R.b^h-(m+1)=R.b^h-1-m by omega,
    show R.b^h-m=R.b^h-1-m+1 by omega,Nat.succ_mul]
  omega

theorem lift (fit : R.D*h+a≤R.b^h) (left : m+1≤R.b^h)
    (reach : R.Reaches (Clock.drift R h a) u (row R h (m+1) y))
    (p : Tail R h a d J (m+1) y) : Gate.Chain R h a d 1 u J := by
  induction m generalizing y with
  | zero =>
    rw [Tail] at p
    obtain ⟨small,z,eq,t⟩ := p
    rw [Tail] at t
    rw [Gate.Chain]
    refine ⟨z,⟨_,reach,before R left small,?_⟩,?_⟩
    · have g := rowStep R fit left small eq
      rw [show row R h 0 z=R.b^(h+h)+z by rw [row,Nat.sub_zero,← Nat.pow_add]] at g
      exact g
    rw [Gate.Chain];exact t.2
  | succ m ih =>
    rw [Tail] at p
    obtain ⟨small,z,eq,t⟩ := p
    apply ih (by omega) (y:=z) _ t
    exact R.reachTrans reach ⟨1,rowStep R fit left small eq⟩

theorem resetStep (fit : R.D*h+a≤R.b^h) (early : t<R.b^h) (small : w<R.b^h)
    (eq : y+a+1+w+R.s w+R.s t=R.D*h) (pos : 1≤t) :
    R.T (Clock.drift R h a) (mark R h t w)=row R h (t-1) y := by
  have c := R.complement h t early
  have f := R.complement h w small
  have g : R.b^h-t=R.b^h-1-t+1 := by omega
  have id : mark R h t w=(R.b^h-1-t)*R.b^h+(R.b^h-1-w) := by
    rw [mark,g,Nat.succ_mul];omega
  unfold Radix.T Radix.F Clock.drift row
  rw [id,R.prefixSum _ _ _ (by omega),show R.b^h-(t-1)=R.b^h-t+1 by omega,
    Nat.succ_mul,g,Nat.succ_mul]
  omega

theorem fromMark (fit : R.D*h+a≤R.b^h) (early : t<R.b^h) (remaining : 2≤t)
    (small : w<R.b^h) (eq : y+a+1+w+R.s w+R.s t=R.D*h)
    (hit : R.Reaches (Clock.drift R h a) u (mark R h t w))
    (tail : Tail R h a d J (t-1) y) : Gate.Chain R h a d 1 u J := by
  have step : R.Reaches (Clock.drift R h a) u (row R h (t-1) y) :=
    R.reachTrans hit ⟨1,resetStep R fit early small eq (by omega)⟩
  rw [show t-1=t-2+1 by omega] at step tail
  exact lift R fit (by omega) step tail

end Classification.Terminal
end

-- Classification.Decimal.Scale
section
namespace Classification.Decimal

abbrev D := ZeroCycle.Short.radix 10 (by decide) (by decide)

def dig (x : Nat) := x%10+x/10%10+x/100%10+x/1000%10+x/10000%10

theorem digEq (y : Nat) (hy : y<100000) : D.s y=dig y := by
  have f (x : Nat) : D.s x=D.s (x/10)+x%10 := D.s_div x
  rw [f y,f (y/10),f (y/10/10),f (y/10/10/10),f (y/10/10/10/10)]
  rw [show y/10/10/10/10/10=0 by omega,D.s_zero]
  unfold dig;omega

end Classification.Decimal
end

-- ZeroCycle.Short.SeedCost
section
namespace ZeroCycle.Short.Radix
variable (R : Radix)

def M := R.b^2
def B := R.b^3

theorem square : R.M = R.D*R.D + 2*R.D+1 := by
  unfold M
  rw [Nat.pow_two,R.base]
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

theorem squareLarge : 7*R.D+1 ≤ R.M := by
  have := Nat.mul_le_mul_left R.D R.low
  rw [R.square]
  omega


theorem Bmul : R.B = R.b*R.M := by rw [B,M,Nat.pow_succ,Nat.mul_comm]
theorem Blarge : 6*R.M ≤ R.B := by rw [R.Bmul];exact Nat.mul_le_mul_right _ R.large
end ZeroCycle.Short.Radix
end

-- ZeroCycle.Short.Power
section
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem lowInclusive {x u : Nat} (hu : 1 ≤ u) (hx : x ≤ R.b^u) : R.s x ≤ R.D*u := by
  by_cases h : x=R.b^u
  · rw [h,R.powSum]
    exact Nat.mul_pos R.dPos hu
  exact R.lowDigits _ _ (by omega)

end ZeroCycle.Short.Radix
end

-- ZeroCycle.Short.FwdBounds
section
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem powStrict {i j : Nat} (h : i< j) : R.b^i < R.b^j := by
  have p := R.pow_mono h
  have t := Nat.mul_le_mul_left (R.b^i) R.large
  have := R.pow_pos i
  rw [Nat.pow_succ] at p
  omega

theorem double {i j : Nat} (h : i< j) : 2*R.b^i < R.b^j := by
  have p := R.pow_mono h
  have t := Nat.mul_le_mul_left (R.b^i) R.large
  have := R.pow_pos i
  rw [Nat.pow_succ] at p
  omega

theorem linearGrowth (n : Nat) (hn : 3≤ n) : 16*n+16 < R.b^n := by
  induction hn with
  | refl => change _ < R.B;have := R.Blarge;have := R.squareLarge;have := R.low;omega
  | @step n _ ih =>
    have := Nat.mul_le_mul_left (R.b^n) R.large
    rw [Nat.pow_succ];omega

end ZeroCycle.Short.Radix
end

-- ZeroCycle.Short.Reverse
section
namespace ZeroCycle.Short.Radix
variable (R : Radix)

/-- At index i, use f(i+1) before the update and f(i) afterward. -/
def Rev (C : Int) (H U : Nat) (aligned : Bool) :=
  ∀ c : Int, c≤ C → ∃ f : Nat → Nat, ∀ i,
    H≤ f i ∧ f i≤ U ∧ ∀ x≤ f (i+1),
      (aligned=true → R.EqD x ((i:Int)-c-1)) →
      (R.F x:Int)+c ≤ (f i:Int)+R.s i

theorem revMono {C C' : Int} {H H' U U' : Nat} {flag : Bool} (r : R.Rev C H U flag)
    (c : C'≤ C) (l : H'≤ H) (u : U≤ U') : R.Rev C' H' U' flag := by
  intro j hj
  obtain ⟨f,hf⟩ := r j (by omega)
  exact ⟨f,fun i => ⟨Nat.le_trans l (hf i).1,Nat.le_trans (hf i).2.1 u,(hf i).2.2⟩⟩


end ZeroCycle.Short.Radix
end

-- ZeroCycle.Short.Boost
section
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem splitDigit (i p : Nat) : R.s i=R.s (i/R.b^p)+R.s (i%R.b^p) := by
  have t := R.prefixSum (i/R.b^p) p (i%R.b^p) (Nat.mod_lt _ (R.pow_pos p))
  rw [Nat.mul_comm,Nat.div_add_mod] at t
  exact t

theorem splitPhase (i p : Nat) : R.EqD i ((R.s (i/R.b^p):Int)+↑(i%R.b^p)) := by
  have a := R.digitPhase i
  rw [R.splitDigit i p, Int.natCast_add] at a
  exact a.trans ((EqD.refl _).add (R.digitPhase _).symm)

theorem costMod {p i : Nat} (hi : R.b^p ≤ i) : 1+R.s (i%R.b^p)≤ R.s i := by
  have a := R.s_pos (i/R.b^p) ((Nat.le_div_iff_mul_le (R.pow_pos p)).mpr (by simpa using hi))
  rw [R.splitDigit i p]
  omega

theorem resetCost {u j : Nat} {c : Int} (hu : 1≤ u)
    (h : 2*((R.D*u:Nat):Int)+c+1 ≤ (R.D*j:Nat))
    {i x : Nat} (q : x≤ R.b^u) (l : R.b^j≤ i) (r : R.b^j-1-i%R.b^j ≤ R.b^u) :
    (R.F x:Int)+c+1 ≤ x+R.s i := by
  have a := R.costMod l
  have e := R.complement j _ (Nat.mod_lt i (R.pow_pos j))
  have f := R.lowInclusive hu q
  have g := R.lowInclusive hu r
  unfold F
  omega

theorem boost {C : Int} {H u j v : Nat} {flag : Bool}
    (hu : 1≤ u) (hj : u≤ j) (hv : j≤ v) (h : 2*((R.D*u:Nat):Int)+C+1 ≤ (R.D*j:Nat))
    (size : R.D*v+C.toNat+2 < R.b^(v-j))
    (r : R.Rev (C-1) H (R.b^u) flag) : R.Rev C H (R.b^v) flag := by
  intro c hc
  let Q := R.b^u
  let N := R.b^j
  let L := R.D*v+C.toNat
  have pos : 0< N := R.pow_pos j
  have fit := R.pow_mono hj
  have r' (a : Nat) := r (c-(a+1:Nat)) (by omega)
  let f (a : Nat) := Classical.choose (r' a)
  have hf (a i : Nat) := Classical.choose_spec (r' a) i
  let k := fun i => R.s (i/N)-1
  let w := fun t => Q+t+1-N
  let g := fun i => if i< N then Q+(N-i)*L else max (f (k i) (i%N)) (w (i%N))
  have m (i : Nat) : i%N< N := Nat.mod_lt _ pos
  have top (i : Nat) : g i ≤ Q+(N-i)*L := by
    have h := (hf (k i) (i%N)).2.1
    change f (k i) (i%N) ≤ Q at h
    have := m i
    unfold g w
    split <;> omega
  have bound (i : Nat) : g i ≤ R.b^v := by
    have d := Nat.mul_le_mul_left N (Nat.le_of_lt size)
    rw [show R.D*v+C.toNat+2=L+2 by rfl,Nat.mul_add,Nat.mul_comm N L] at d
    have e : N*R.b^(v-j)=R.b^v := by unfold N;rw [← Nat.pow_add,Nat.add_sub_of_le hv]
    rw [e] at d
    have l := Nat.mul_le_mul_right L (Nat.sub_le N i)
    rw [Nat.mul_comm N L] at l
    have := top i
    change Q≤ N at fit
    omega
  refine ⟨g,fun i => ⟨?_,bound i,?_⟩⟩
  · have a := hf (k i) (i%N)
    have t : H≤ f (k i) (i%N) := a.1
    have y : H≤ Q := Nat.le_trans a.1 a.2.1
    unfold g
    split <;> omega
  intro x hx ph
  by_cases early : i< N
  · have a := top (i+1)
    have l := R.lowInclusive (by omega : 1≤ v) (Nat.le_trans hx (bound _))
    unfold g
    rw [if_pos early,show N-i=N-(i+1)+1 by omega,Nat.succ_mul]
    unfold L F at *
    omega
  have xq : x≤ Q := by
    have := top (i+1)
    rw [Nat.sub_eq_zero_of_le (by omega : N≤ i+1),Nat.zero_mul] at this
    omega
  have small (t : Nat) (ht : i%N+t+1=N) (xt : x ≤ w (i%N)+1) (l : t≤ Q) :
      (R.F x:Int)+c ≤ (g i:Int)+R.s i := by
    have a := R.resetCost (c:=C) hu h xq (by omega : R.b^j ≤ i)
      (by change N-1-i%N ≤ Q;omega)
    unfold g
    rw [if_neg early]
    omega
  by_cases last : i%N+1=N
  · have q : w (i%N)=Q := by unfold w;omega
    exact small 0 (by omega) (by omega) (Nat.zero_le _)
  have dv : (i+1)/N=i/N := by
    have e := Nat.div_add_mod i N
    have := m i
    apply Nat.le_antisymm _ ((Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm];omega))
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [Nat.succ_mul,Nat.mul_comm (i/N)]
    omega
  have rem : (i+1)%N=i%N+1 := by
    have := m i
    rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega : i%N+1< N)]
  have a : k (i+1)=k i := by unfold k;rw [dv]
  unfold g at hx
  rw [if_neg (by omega : ¬i+1< N),rem,a] at hx
  by_cases sm : x≤ f (k i) (i%N+1)
  · have e := R.s_pos (i/N) ((Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.one_mul];omega))
    have d : k i+1=R.s (i/N) := by unfold k;omega
    have ready : flag=true → R.EqD x (((i%N:Nat):Int)- (c-((k i+1:Nat):Int))-1) := by
      intro fl
      obtain ⟨n,w⟩ := ph fl
      obtain ⟨a,z⟩ := R.splitPhase i j
      change (i:Int)=(R.s (i/N):Int)+((i%N:Nat):Int)+R.D*a at z
      exact ⟨a+n,by rw [Int.mul_add];omega⟩
    have q := (hf (k i) (i%N)).2.2 _ sm ready
    change (R.F x:Int)+(c-((k i+1:Nat):Int)) ≤ (f (k i) (i%N):Int)+R.s (i%N) at q
    have eq := R.splitDigit i j
    change R.s i=R.s (i/N)+R.s (i%N) at eq
    unfold g
    rw [if_neg early]
    omega
  have := m i
  unfold w at hx
  apply small (N-1-i%N) (by omega) (by unfold w;omega)
  omega

end ZeroCycle.Short.Radix
end

-- ZeroCycle.Short.Coefficients
section
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem pivotRev {C : Int} {flag : Bool} {P H L U : Nat} (start : H≤ P+L)
    (bound : ∀ x< P, (R.F x:Int)+C ≤ (P:Int)+L)
    (r : R.Rev (C+R.s P) L U flag) : R.Rev C H (P+U) flag := by
  intro c hc
  obtain ⟨f,h⟩ := r (c+R.s P) (by omega)
  refine ⟨fun i => P+f i,?_⟩
  intro i
  have a := h i
  dsimp only
  refine ⟨by omega,by omega,?_⟩
  intro x hx ph
  by_cases low : x< P
  · have := bound x low;omega
  let z := x-P
  have eq : P+z=x := by unfold z;omega
  have t := R.subadd P z
  rw [eq] at t
  have ready : flag=true → R.EqD z ((i:Int)-(c+R.s P)-1) := by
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

theorem scaledGrowth {n j : Nat} (hj : 0< j) (h : n < R.b^j) :
    R.D*n+R.D+4 < R.b^(j+1) := by
  have t := Nat.mul_le_mul_left R.D h
  rw [Nat.mul_succ] at t
  have hp : 4 < R.b^j := by
    have := R.pow_mono hj
    rw [Nat.pow_one] at this
    have := R.large;omega
  have eq : R.b^j*R.b=R.D*R.b^j+R.b^j := by
    conv => lhs;rw [Nat.mul_comm];arg 1;rw [R.base]
    rw [Nat.succ_mul]
  rw [Nat.pow_succ]
  omega

end ZeroCycle.Short.Radix
end

-- ZeroCycle.Short.Unaligned
section
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem ilog (x : Nat) (h : 0< x) : ∃ m, R.b^m ≤ x ∧ x < R.b^(m+1) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases l : x< R.b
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
  apply R.boost (u:=u) (j:=2*u+3) (by omega) (by omega) (by omega) _ _ h
  · rw [Nat.mul_add R.D,Nat.mul_left_comm R.D 2]
    omega
  have a := R.linearGrowth u (by omega)
  have p := R.scaledGrowth (by omega : 0< u) (by omega : 4*u+3 < R.b^u)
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
    have := R.lowInclusive (by omega : 1≤ n) (Nat.le_trans hx hh)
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
    4≤ n ∧ R.D*(m+3) ≤ R.b^n ∧ R.D*n+2*R.D+1+n+4≤ m ∧ 8≤ m := by
  let n := m/(4*R.D)
  have d := R.low
  have l := R.base
  have big := R.Blarge
  have sm := R.squareLarge
  have p : 0<4*R.D := by omega
  have h : 5≤ n := (Nat.le_div_iff_mul_le p).mpr (by omega)
  have a : m < (n+1)*(4*R.D) := (Nat.div_lt_iff_lt_mul p).mp
    (by change n< n+1;omega)
  have c := Nat.mul_le_mul_left n d
  have e : n*(4*R.D) ≤ m := (Nat.le_div_iff_mul_le p).mp (Nat.le_refl _)
  have f : m+3 ≤ R.b*(4*n+7) := by
    rw [l]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at a ⊢
    omega
  have g : 4*n+7 < R.b^(n-2) := by
    have := R.linearGrowth (n-2) (by omega)
    omega
  have w := Nat.mul_le_mul_left R.b (Nat.le_of_lt g)
  have z := Nat.mul_le_mul (by omega : R.D≤ R.b) (Nat.le_trans f w)
  rw [← Nat.mul_assoc,← Nat.pow_two,← Nat.pow_add,show 2+(n-2)=n by omega] at z
  refine ⟨by omega,z,?_,by omega⟩
  change R.D*n+2*R.D+1+n+4≤ m
  rw [Nat.mul_left_comm n 4,Nat.mul_comm n R.D] at e
  rw [Nat.mul_comm n R.D] at c
  omega

theorem unalignedLarge {X : Nat} (hx : R.b^R.B ≤ X) :
    ∃ L, 20*R.D*L ≤ X ∧ R.Rev (2*R.D) X (R.b^L) false := by
  obtain ⟨m,a,u⟩ := R.ilog X (Nat.lt_of_lt_of_le (R.pow_pos _) hx)
  have hm : R.B ≤ m := by
    by_cases h : R.B≤ m
    · exact h
    have := R.pow_mono (by omega : m+1≤ R.B)
    omega
  let n := m/(4*R.D)
  obtain ⟨hn,g,t,l⟩ := R.largeLength hm
  let j := R.D*n+2*R.D+1
  have e : j+n+4≤ m := t
  change R.D*(m+3) ≤ R.b^n at g
  have w := R.coarse (n:=n) hn g j (Nat.le_refl _)
  change R.Rev ((j:Int)-(R.D*n:Nat)) _ _ false at w
  rw [show (j:Int)-(R.D*n:Nat)=2*R.D+1 by unfold j;omega] at w
  have r := R.powPivot (C:=2*R.D) (H:=X) (m+1)
    (by omega : X ≤ R.b^(m+1)+R.D*(m+3)) (by rw [Nat.mul_add,Nat.mul_add R.D m];omega) w
  have d := R.low
  have big := R.Blarge
  have sm := R.squareLarge
  refine ⟨R.b^(m-3),?_,?_⟩
  · have d' : 20*R.D≤ R.b^3 := by change _ ≤ R.B;omega
    have q := Nat.mul_le_mul_right (R.b^(m-3)) d'
    rw [← Nat.pow_add,show 3+(m-3)=m by omega] at q
    omega
  have l1 := R.linearGrowth (m-3) (by omega)
  have p := Nat.pow_le_pow_left (by have := R.large;omega : 4≤ R.b) j
  have k := Nat.mul_le_mul p (Nat.le_of_lt (R.grows n))
  rw [← Nat.pow_add] at k
  have z := R.powStrict (by omega : j+n< m-3)
  have m1 := R.double (by omega : m+1 < R.b^(m-3))
  have m2 := R.double (by omega : 4^j*n < R.b^(m-3))
  exact R.revMono r (by omega) (by omega) (by omega)
end ZeroCycle.Short.Radix
end

-- ZeroCycle.Short.Tower
section
namespace ZeroCycle.Short.Radix
variable (R : Radix)

theorem unphasedExp (a : Nat) (ha : R.b^R.B ≤ a) :
    ∃ V, 2*V≤ R.b^a ∧ R.Rev (2*R.D) (R.D*a+2*R.D) V false := by
  have d := R.low
  have g := Nat.le_mul_of_pos_left a R.dPos
  obtain ⟨j,l,h⟩ := R.unalignedLarge (by omega : R.b^R.B ≤ R.D*a+2*R.D)
  rw [Nat.mul_assoc,show 2*R.D=R.D*2 by omega,← Nat.mul_add] at l
  have z : R.D*(20*j) ≤ R.D*(a+2) := by rw [Nat.mul_left_comm]; exact l
  have t := Nat.le_of_mul_le_mul_left z R.dPos
  have p := R.pow_pos R.B
  exact ⟨_,Nat.le_of_lt (R.double (by omega)),h⟩

end ZeroCycle.Short.Radix
end

-- Classification.Statement
section
namespace Classification

/-- The sum of the base-b digits. Values at b < 2 are unused. -/
def digits (b n : Nat) : Nat :=
  if _h : 2≤ b ∧ 0< n then digits b (n/b) + n%b else 0
decreasing_by exact Nat.div_lt_self _h.2 _h.1

def step (b d x : Nat) := x+digits b x+d

/-- Iterate from the starting point x for n steps. -/
def term (b d x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => step b d (term b d x n)

def Permitted (d x : Nat) := 0< d ∨ 0< x
def Meet (b d x y : Nat) := ∃ i j, term b d x i= term b d y j
end Classification
end

-- Classification.Core
section
namespace Classification

theorem digits_zero (b : Nat) : digits b 0=0 := by rw [digits,dif_neg (by omega)]

theorem digits_eq {b : Nat} (hb : 2≤ b) (x : Nat) :
    digits b x= digits b (x/b)+x%b := by
  by_cases e : x=0
  · simp [e,digits_zero]
  rw [digits,dif_pos (by omega)]

theorem digits_unique {b : Nat} (hb : 2≤ b) {s : Nat → Nat}
    (zero : s 0=0) (div : ∀ x, s x= s (x/b)+x%b) : digits b= s := by
  funext x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : x=0
    · rw [e,digits_zero,zero]
    rw [digits_eq hb,ih (x/b) (Nat.div_lt_self (by omega) hb),← div]

theorem term_eq {b : Nat} (hb : 2≤ b) {s : Nat → Nat} {d : Nat}
    (zero : s 0=0) (div : ∀ x, s x= s (x/b)+x%b)
    {f : Nat → Nat} (fn : ∀ x, f x= x+s x+d)
    {it : Nat → Nat → Nat} (ini : ∀ x, it 0 x= x)
    (next : ∀ n x, it (n+1) x= f (it n x)) (x n : Nat) :
    term b d x n= it n x := by
  induction n with
  | zero => exact (ini x).symm
  | succ n ih => rw [term,step,ih,next,fn,digits_unique hb zero div]

theorem digits_mod {b : Nat} (hb : 2≤ b) (x : Nat) : digits b x%(b-1)= x%(b-1) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : x=0
    · simp [e,digits_zero]
    rw [digits_eq hb,← Nat.mod_add_mod,ih _ (Nat.div_lt_self (by omega) hb),Nat.mod_add_mod]
    have h : x=(b-1)*(x/b)+(x/b+x%b) := by
      have := Nat.div_add_mod x b
      rw [← Nat.add_assoc,← Nat.succ_mul,show (b-1).succ= b by omega]
      exact this.symm
    conv => rhs; arg 1; rw [h]
    rw [Nat.add_mod ((b-1)*(x/b)),Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod]

theorem shifted {b : Nat} (hb : 2≤ b) (d x n : Nat) :
    (term b d x n+d)%(b-1)=(2^n*(x+d))%(b-1) := by
  induction n with
  | zero => simp [term]
  | succ n ih =>
    rw [term,step,Nat.pow_succ,Nat.mul_comm (2^n),Nat.mul_assoc,← Nat.mul_mod_mod,← ih,Nat.mul_mod_mod]
    let y := term b d x n
    have e : (y+digits b y)%(b-1)=(y+y)%(b-1) := by
      rw [← Nat.add_mod_mod,digits_mod hb,Nat.add_mod_mod]
    rw [show 2*(term b d x n+d)= y+y+d+d by unfold y;omega,
      Nat.add_assoc _ d d,Nat.add_assoc (y+y) d d,← Nat.mod_add_mod,e,Nat.mod_add_mod]
end Classification
end

-- Classification.Labels
section
namespace Classification

/-- A label on residues with a bounded witness for each pair of equal labels. -/
structure CycleTable (m : Nat) (label : Nat → Nat) (period : Nat) : Prop where
  stable : ∀ u : Fin m, label ((2*u.val)%m)= label u.val
  covers : ∀ u v : Fin m, label u.val= label v.val →
    ¬ ∀ i : Fin period, (2^i.val*u.val)%m≠v.val

variable {m p b d x y : Nat} {l : Nat → Nat}

theorem CycleTable.power (t : CycleTable m l p) (hm : 0< m) (x i : Nat) :
    l ((2^i*x)%m)= l (x%m) := by
  induction i with
  | zero => rw [Nat.pow_zero,Nat.one_mul]
  | succ i ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^i),Nat.mul_assoc,← Nat.mul_mod_mod]
    exact (t.stable ⟨_,Nat.mod_lt _ hm⟩).trans ih

theorem CycleTable.invariant (t : CycleTable m l p) (hb : 2≤ b) (hm : 0< m)
    (dvd : m ∣ b-1) (d x i : Nat) :
    l ((term b d x i+d)%m)= l ((x+d)%m) := by
  rw [← Nat.mod_mod_of_dvd _ dvd,shifted hb,Nat.mod_mod_of_dvd _ dvd,t.power hm]

def decLabel (r : Nat) := Nat.gcd 9 r
theorem table10 : CycleTable 9 decLabel 6 := by constructor <;> decide

theorem decimalLabel (v : Nat) : decLabel (v%9) = Nat.gcd v 9 := by
  unfold decLabel
  rw [Nat.gcd_comm v 9,Nat.gcd_rec 9 v,Nat.gcd_comm]
end Classification
end

-- Classification.Gate
section
namespace Classification

def OneLabel (b d m : Nat) (l : Nat → Nat) (c : Nat) : Prop :=
  ∀ x y, Permitted d x → Permitted d y →
    l ((x+d)%m)= c → l ((y+d)%m)= c → Meet b d x y

namespace Gate
open ZeroCycle.Short
variable (R : Radix)
variable {e x y n q k w m p c : Nat} {l : Nat → Nat}

theorem termIter (d x n : Nat) :
    term R.b d x n= Radix.iter (R.T d) n x := by
  apply term_eq R.nontriv R.s_zero R.s_div (f:= R.T d)
    (fun _ => rfl) (fun _ => rfl)
  intro i z
  rw [Radix.iter_add _ i 1]
  rfl

theorem labelPrefix (hm : m ∣ R.b-1) (e q k u : Nat) :
    (q*R.b^k+u+e)%m=(u+(e+R.s q))%m := by
  have a := digits_mod R.nontriv (q*R.b^k)
  rw [digits_unique R.nontriv R.s_zero R.s_div] at a
  have g : R.s (q*R.b^k)= R.s q := by
    simpa only [Nat.add_zero,R.s_zero] using R.prefixSum q k 0 (R.pow_pos _)
  rw [g] at a
  have h : R.s q%m=(q*R.b^k)%m := by
    rw [← Nat.mod_mod_of_dvd _ hm,a,Nat.mod_mod_of_dvd _ hm]
  rw [Nat.add_assoc,← Nat.mod_add_mod,← h,Nat.mod_add_mod,
    show R.s q+(u+e)= u+(e+R.s q) by omega]

/-- Run the suffix until its first exit. The output is allowed outside
    the suffix, even when it lies in the next block. -/
theorem exitLift (e q k u v : Nat) (hu : u< R.b^k)
    (hit : R.Reaches (e+R.s q) u v) (hv : R.b^k≤ v) :
    ∃ z, R.b^k≤ z ∧ z≤ v ∧ R.Reaches e (q*R.b^k+u) (q*R.b^k+z) ∧
      R.Reaches (e+R.s q) z v := by
  obtain ⟨i,h⟩ := hit
  induction i generalizing u with
  | zero => change u= v at h; omega
  | succ i ih =>
    rw [Radix.iter] at h
    let t := R.T (e+R.s q) u
    have s : R.Reaches e (q*R.b^k+u) (q*R.b^k+t) := ⟨1,R.prefixStep e q k u hu⟩
    by_cases ht : t< R.b^k
    · obtain ⟨z,a,f,g,r⟩ := ih t ht h
      exact ⟨z,a,f,R.reachTrans s g,r⟩
    have a := R.iterLower (e+R.s q) t i
    change Radix.iter _ i t= v at h
    rw [h] at a
    exact ⟨t,by omega,a,s,i,h⟩

/-- One preliminary block sharpens the initial digit-length bound
    to a bound using only the local drift and the suffix length. -/
theorem arrival (hx : Permitted e x) (hcut : x< q*R.b^k)
    (outer : ∀ i< q*R.b^k, R.s i+e≤ R.b^k)
    (inner : e+R.s q+R.D*k≤ w+1) :
    ∃ u≤ w, R.Reaches e x ((q+1)*R.b^k+u) := by
  have pos := R.pow_pos k
  obtain ⟨v,hv,g⟩ := R.entry (B:= R.b^k-1) hx (Nat.le_of_lt hcut)
    (fun i hi => by have := outer i hi;omega)
  have a : 0< e+R.s q ∨ 0< v := by
    have hq : 0< q := by
      by_cases z : q=0
      · rw [z,Nat.zero_mul] at hcut;omega
      omega
    have := R.s_pos _ hq
    omega
  obtain ⟨u,hu,t⟩ := R.entry (d:= e+R.s q) (N:= R.b^k) (B:= w) a (by omega)
    (fun i hi => by have := R.lowDigits _ _ hi;omega)
  obtain ⟨z,hz,zu,reach,_⟩ := exitLift R _ q k v _ (by omega) t (by omega)
  refine ⟨z-R.b^k,by omega,?_⟩
  rw [Nat.succ_mul,Nat.add_assoc,Nat.add_sub_of_le hz]
  exact R.reachTrans g reach

/-- A certificate with a finite band of offsets at one boundary. -/
structure Band (e n q k w : Nat) : Prop where
  cutoff : n< q*R.b^k
  outer : ∀ i< q*R.b^k, R.s i+e≤ R.b^k
  inner : e+R.s q+R.D*k≤ w+1

theorem enter (table : CycleTable m l p) (hm : 0< m) (dvd : m ∣ R.b-1)
    (h : Band R e n q k w) (hx : Permitted e x) (hxn : x≤ n)
    (lab : l ((x+e)%m)= c) :
    ∃ u≤ w, R.Reaches e x ((q+1)*R.b^k+u) ∧ l ((u+(e+R.s (q+1)))%m)= c ∧
      ∃ i : Nat, 0< i ∧ ((q+1)*R.b^k+u+e)%(R.b-1)=(2^i*(x+e))%(R.b-1) := by
  obtain ⟨u,hu,i,r⟩ := arrival R hx (Nat.lt_of_le_of_lt hxn h.cutoff) h.outer h.inner
  refine ⟨u,hu,⟨i,r⟩,?_,i,?_,?_⟩
  · rw [← labelPrefix R dvd,← r,← termIter,table.invariant R.nontriv hm dvd,lab]
  · by_cases hi : i=0
    · subst i
      change x=(q+1)*R.b^k+u at r
      rw [Nat.succ_mul] at r
      have := h.cutoff
      omega
    omega
  rw [← r,← termIter,shifted R.nontriv]

/-- A shifted residue after at least one step. In radix seven this
    rules out the odd residues, including at the first controlled entry. -/
def Doubled (base u : Nat) := ∃ z : Nat, u%(base-1)=2*z%(base-1)
end Gate
end Classification
end

-- ZeroCycle.Short.doublePhase
section
namespace ZeroCycle.Short.Radix
variable (R : Radix)
theorem doublePhase (e x i : Nat) :
    R.EqD ((iter (R.T e) i x:Int)+e) ((2^i*(x+e):Nat):Int) := by
  induction i with
  | zero => simp only [iter,Nat.pow_zero,Nat.one_mul,Int.natCast_add];exact .refl _
  | succ i ih =>
    rw [iter_add _ i 1,Nat.pow_succ,Nat.mul_comm (2^i),Nat.mul_assoc]
    let y := iter (R.T e) i x
    obtain ⟨m,f⟩ := ih
    obtain ⟨n,g⟩ := (R.digitPhase y).symm
    change (y:Int)+e=_ at f
    change R.EqD ((R.T e y:Int)+e) _
    unfold T F
    exact ⟨m+m+n,by rw [Int.mul_add,Int.mul_add];omega⟩

end ZeroCycle.Short.Radix
end

-- Classification.Clock
section
namespace Classification.Clock

open ZeroCycle.Short
variable (R : Radix)

/-- An assigned row i and signed distance w from its rightmost point. -/
def pos (h i : Nat) (w : Int) : Nat := (((i+1)*R.b^h:Nat)-1-w : Int).toNat

def Valid (h : Nat) (w : Int) : Prop := -(R.b^h:Nat) ≤ w ∧ w < (R.b^h:Nat)


/-- Tentative distance, before deciding whether to repeat row i. -/
def trial (h a i : Nat) (w : Int) : Int :=
  if 0≤ w then w+R.s w.toNat+a-R.s i
  else w+(R.D*h:Nat)+a-R.s (-1-w).toNat-R.s (i+1)

variable {h a i j : Nat} {w z : Int}

theorem posEq (i : Nat) (hw : w<(R.b^h:Nat)) :
    (pos R h i w : Int)=((i+1)*R.b^h:Nat)-1-w := by
  have := Nat.le_mul_of_pos_left (R.b^h) (by omega : 0< i+1)
  unfold pos;omega

theorem reset (h i : Nat) (z : Int) :
    pos R h i (z-(R.b^h:Nat))= pos R h (i+1) z := by
  unfold pos
  rw [Nat.succ_mul (i+1)]
  congr 1;omega

theorem start (h u : Nat) : pos R h 0 ((R.b^h:Nat)-1-(u:Int))= u := by
  unfold pos
  rw [Nat.one_mul]
  omega

theorem step (fit : R.D*h+a≤ R.b^h) (ok : Valid R h w) (i : Nat) :
    R.T (drift R h a) (pos R h i w)= pos R h (i+1) (trial R h a i w) := by
  obtain ⟨low,high⟩ := ok
  have eq := posEq R i high
  unfold Radix.T Radix.F drift trial
  split
  · have hu : w.toNat< R.b^h := by omega
    have t := R.complement h w.toNat hu
    have id : pos R h i w= i*R.b^h+(R.b^h-1-w.toNat) := by
      rw [Nat.succ_mul] at eq
      omega
    rw [id,R.prefixSum _ _ _ (by omega)]
    unfold pos
    rw [Nat.succ_mul (i+1),Nat.succ_mul i]
    omega
  · have hu : (-1-w).toNat< R.b^h := by omega
    have id : pos R h i w=(i+1)*R.b^h+(-1-w).toNat := by omega
    rw [id,R.prefixSum _ _ _ hu]
    unfold pos
    rw [Nat.succ_mul (i+1)]
    omega

theorem repeatSmall (fit : R.D*h+a≤ R.b^h) (ok : Valid R h w)
    (big : (R.b^h:Nat)≤ trial R h a i w) :
    0≤ w ∧ 0≤ trial R h a i w-(R.b^h:Nat) ∧
    trial R h a i w-(R.b^h:Nat)<(R.D*h+a:Nat) ∧
    Valid R h (trial R h a i w-(R.b^h:Nat)) := by
  obtain ⟨low,high⟩ := ok
  have := R.lowDigits h w.toNat (by omega)
  unfold Valid trial at *
  split at big <;> rename_i g
  · rw [if_pos g];omega
  omega

/-- Only the input must fit. Continuation to a further move will
    require validity of the new distance. -/
inductive Move (h a i : Nat) (w : Int) : Nat → Int → Prop
  | advance (ok : Valid R h w) (small : trial R h a i w<(R.b^h:Nat)) :
      Move h a i w (i+1) (trial R h a i w)
  | repeatRow (ok : Valid R h w) (big : (R.b^h:Nat)≤ trial R h a i w) :
      Move h a i w i (trial R h a i w-(R.b^h:Nat))

theorem moveStep (fit : R.D*h+a≤ R.b^h) (u : Move R h a i w j z) :
    R.T (drift R h a) (pos R h i w)= pos R h j z := by
  cases u with
  | advance ok _ => exact step R fit ok _
  | repeatRow ok _ => rw [step R fit ok,reset]

end Classification.Clock
end

-- Classification.Run
section
namespace Classification.Clock
open ZeroCycle.Short
variable (R : Radix)

/-- Input u, assigned index i, number of repeats r, and signed distance w.
    The physical time from entry is i+r. -/
inductive Run (h a u : Nat) : Nat → Nat → Int → Prop
  | init : Run h a u 0 0 ((R.b^h:Nat)-1-(u:Int))
  | advance {i r w} (past : Run h a u i r w) (ok : Valid R h w)
      (small : trial R h a i w<(R.b^h:Nat)) :
      Run h a u (i+1) r (trial R h a i w)
  | repeatRow {i r w} (past : Run h a u i r w) (ok : Valid R h w)
      (big : (R.b^h:Nat)≤ trial R h a i w) :
      Run h a u i (r+1) (trial R h a i w-(R.b^h:Nat))

variable {h a i r u : Nat} {w : Int}

theorem runTime (fit : R.D*h+a≤ R.b^h) (p : Run R h a u i r w) :
    Radix.iter (R.T (drift R h a)) (i+r) u= pos R h i w := by
  induction p with
  | init => exact (start R _ _).symm
  | @advance i r w _ ok _ ih =>
    rw [Nat.add_right_comm,Radix.iter_add _ (i+r) 1,ih]
    exact step R fit ok _
  | @repeatRow i r w _ ok _ ih =>
    rw [← Nat.add_assoc,Radix.iter_add _ (i+r) 1,ih,reset]
    exact step R fit ok _

theorem runHigh (fit : R.D*h+a≤ R.b^h) (p : Run R h a u i r w) :
    w<(R.b^h:Nat) := by
  cases p with
  | init => omega
  | advance _ _ small => exact small
  | repeatRow _ ok big => exact (repeatSmall R fit ok big).2.2.2.2

/-- The unnormalized phase is the negative of the shifted physical
    residue. The exponent counts both kinds of steps. -/
theorem phase (fit : R.D*h+a≤ R.b^h) (p : Run R h a u i r w) :
    R.EqD (w-i+a-1) (-((2^(i+r)*(u+drift R h a):Nat):Int)) := by
  have doubled := R.doublePhase (drift R h a) u (i+r)
  rw [runTime R fit p] at doubled
  obtain ⟨j,e⟩ := doubled
  obtain ⟨k,f⟩ := R.byPower (i+1) h
  obtain ⟨l,g⟩ := R.powPhase h
  have z := posEq R i (runHigh R fit p)
  have d : drift R h a+R.D*h+a= R.b^h := by unfold drift;omega
  refine ⟨k+l-h-j,?_⟩
  rw [Int.mul_sub,Int.mul_sub,Int.mul_add]
  omega

theorem cross (fit : R.D*h+a≤ R.b^h) (p : Run R h a u i r w)
    (ok : Valid R h w) (lt : pos R h i w< R.b^(h+h))
    {v : Nat} (out : pos R h (i+1) (trial R h a i w)= R.b^(h+h)+v) :
    Gate.Cross R (h+h) (drift R h a) u v :=
  ⟨_,⟨i+r,runTime R fit p⟩,lt,(step R fit ok i).trans out⟩

/-- Only the last two assigned rows can give first entry under
    the signed bounds. In the earlier case the output distance is negative. -/
theorem earlyCross (fit : R.D*h+a≤ R.b^h) (p : Run R h a u i r w)
    (ok : Valid R h w) (last : i+2= R.b^h) (out : trial R h a i w<0) :
    Gate.Cross R (h+h) (drift R h a) u (-1-trial R h a i w).toNat := by
  apply cross R fit p ok
  · have t := posEq R i ok.2
    have eq := Nat.succ_mul (i+1) (R.b^h)
    rw [show (i+1).succ= R.b^h from last] at eq
    rw [Nat.pow_add]
    have := ok.1
    omega
  unfold pos
  rw [show i+1+1= R.b^h from last,Nat.pow_add]
  omega

theorem lateCross (fit : R.D*h+a≤ R.b^h) (p : Run R h a u i r w)
    (ok : Valid R h w) (last : i+1= R.b^h) (nonneg : 0≤ w)
    (out : trial R h a i w<(R.b^h:Nat)) :
    Gate.Cross R (h+h) (drift R h a) u ((R.b^h:Nat)-1-trial R h a i w).toNat := by
  apply cross R fit p ok
  · have t := posEq R i ok.2
    rw [last] at t
    rw [Nat.pow_add];omega
  unfold pos
  rw [Nat.succ_mul (i+1),last,Nat.pow_add]
  omega

end Classification.Clock
end

-- Classification.Safe
section
namespace Classification.Clock
open ZeroCycle.Short
variable (R : Radix)

variable {h a u i r V : Nat} {w : Int}

/-- A reverse bound for y=-1-w. The clock descends from P-1 to zero.
    The bound is independent of the initial phase. -/
theorem below (fit : R.D*h+a≤ R.b^h) (init : u≤ R.b^h+R.D*h)
    (bound : R.Rev (2*R.D) (R.D*h) V false)
    (p : Run R h a u i r w) (hi : i< R.b^h) : -1-w≤(V:Int) := by
  obtain ⟨f,hf⟩ := bound (-(a:Int)) (by omega)
  suffices t : -1-w≤(f (R.b^h-1-i):Int) by
    have := (hf (R.b^h-1-i)).2.1
    omega
  induction p with
  | init =>
    have := (hf (R.b^h-1-0)).1
    omega
  | @repeatRow i r w _ ok big _ =>
    have := (repeatSmall R fit ok big).2.1
    omega
  | @advance i r w _ _ _ ih =>
    have past := ih (by omega)
    let t := R.b^h-1-(i+1)
    have eq : R.b^h-1-i= t+1 := by unfold t;omega
    rw [eq] at past
    have dig := R.complement h (i+1) hi
    change R.s t+_= R.D*h at dig
    change -1-trial R h a i w≤(f t:Int)
    unfold trial
    split
    · have := R.lowDigits h i (by omega)
      have := (hf t).1
      omega
    have g := (hf t).2.2 (-1-w).toNat (by omega) (by intro e;contradiction)
    unfold Radix.F at g
    omega

theorem safe (large : R.b^R.B≤ h) (fit : R.D*h+a≤ R.b^h) (init : u≤ R.b^h+R.D*h)
    (p : Run R h a u i r w) (hi : i< R.b^h) :
    Valid R h w ∧ 2*(-1-w)≤(R.b^h:Nat) := by
  obtain ⟨V,lim,t⟩ := R.unphasedExp h large
  have := below R fit init (R.revMono t (by omega) (by omega) (Nat.le_refl _)) p hi
  have := runHigh R fit p
  have := R.pow_pos h
  unfold Valid;omega

/-- All assigned indices up to P-2 correspond to inputs below B.
    On the last row, the sign determines whether we have crossed. -/
theorem inside (hi : i< R.b^h) (ok : Valid R h w) :
    pos R h i w< R.b^(h+h) ↔ i+1< R.b^h ∨ 0≤ w := by
  have p := posEq R i ok.2
  rw [Nat.pow_add]
  by_cases t : i+1< R.b^h
  · have := Nat.mul_le_mul_right (R.b^h) t
    rw [Nat.succ_mul (i+1)] at this
    have := ok.1
    omega
  rw [show i+1= R.b^h by omega] at p
  omega

/-- A repeat starts strictly inside its row and cannot itself be the
    last step out of the block. -/
theorem repeatInside (hi : i< R.b^h) (fit : R.D*h+a≤ R.b^h) (ok : Valid R h w)
    (big : (R.b^h:Nat)≤ trial R h a i w) :
    pos R h (i+1) (trial R h a i w)< R.b^(h+h) := by
  obtain ⟨_,g,_,o⟩ := repeatSmall R fit ok big
  rw [← reset]
  exact (inside R hi o).mpr (.inr g)

end Classification.Clock
end

-- Classification.Passage
section
namespace Classification.Clock
open ZeroCycle.Short
variable (R : Radix)

variable {h a u i r : Nat} {w : Int}

structure Setup (h a u : Nat) : Prop where
  large : R.b^R.B≤ h
  coeff : a≤2*R.D
  init : u≤ R.b^h+R.D*h

theorem twice (s : Setup R h a u) : 2*(R.D*h+a)≤ R.b^h := by
  obtain ⟨V,lim,t⟩ := R.unphasedExp h s.large
  obtain ⟨f,g⟩ := t 0 (by omega)
  have := g 0
  have := s.coeff
  omega

theorem fits (s : Setup R h a u) : R.D*h+a≤ R.b^h := by have := twice R s;omega

/-- Leave the current assigned row after zero or one extra step. -/
theorem ready (s : Setup R h a u) (hi : i< R.b^h) (p : Run R h a u i r w) :
    ∃ r' z, r≤ r' ∧ r'≤ r+1 ∧ Run R h a u i r' z ∧
      trial R h a i z<(R.b^h:Nat) := by
  by_cases small : trial R h a i w<(R.b^h:Nat)
  · exact ⟨r,w,Nat.le_refl _,by omega,p,small⟩
  have ok := (safe R s.large (fits R s) s.init p hi).1
  have big := Int.le_of_not_gt small
  let z := trial R h a i w-(R.b^h:Nat)
  refine ⟨r+1,z,by omega,Nat.le_refl _,.repeatRow p ok big,?_⟩
  obtain ⟨_,low,ub,val⟩ := repeatSmall R (fits R s) ok big
  change 0≤ z at low
  change z<(R.D*h+a:Nat) at ub
  have g : z<(R.b^h:Nat) := val.2
  have := R.lowDigits h z.toNat (by omega)
  have := twice R s
  rw [trial,if_pos low]
  omega

theorem visit (s : Setup R h a u) (hi : i< R.b^h) :
    ∃ r≤ i, ∃ w, Run R h a u i r w := by
  induction i with
  | zero => exact ⟨0,Nat.le_refl _,_,.init⟩
  | succ i ih =>
    obtain ⟨r,hr,w,p⟩ := ih (by omega)
    obtain ⟨r',z,_,lim,t,small⟩ := ready R s (by omega) p
    have ok := (safe R s.large (fits R s) s.init t (by omega)).1
    exact ⟨r',by omega,_,.advance t ok small⟩

/-- An exit recorded with both a first-passage witness and the exact
    physical time. -/
def Exit (h a u n v : Nat) :=
  Gate.Cross R (h+h) (drift R h a) u v ∧
  Radix.iter (R.T (drift R h a)) n u= R.b^(h+h)+v

theorem lastNegative (s : Setup R h a u) (last : i+1= R.b^h)
    (p : Run R h a u i r w) (neg : w<0) :
    Exit R h a u (i+r) (-1-w).toNat := by
  constructor
  · cases p with
    | init => have := R.pow_pos R.B; have := s.large;have := R.grows h;omega
    | advance past ok _ => exact earlyCross R (fits R s) past ok last neg
    | repeatRow _ ok big => have := (repeatSmall R (fits R s) ok big).2.1;omega
  rw [runTime R (fits R s) p,pos,last,Nat.pow_add];omega

theorem lastPositive (s : Setup R h a u) (last : i+1= R.b^h)
    (p : Run R h a u i r w) (posw : 0≤ w) (small : trial R h a i w<(R.b^h:Nat)) :
    Exit R h a u (i+r+1) ((R.b^h:Nat)-1-trial R h a i w).toNat := by
  have ok := (safe R s.large (fits R s) s.init p (by omega)).1
  refine ⟨lateCross R (fits R s) p ok last posw small,?_⟩
  rw [Radix.iter_add _ (i+r) 1,runTime R (fits R s) p]
  change R.T _ _=_
  rw [step R (fits R s) ok,pos,Nat.succ_mul (i+1),last,Nat.pow_add]
  omega

theorem passage (s : Setup R h a u) :
    ∃ n v, R.b^h-1≤ n ∧ n≤2*R.b^h ∧ v≤ R.b^h+R.D*h ∧ Exit R h a u n v := by
  let i := R.b^h-1
  have hi : i< R.b^h := by have := R.pow_pos h;unfold i;omega
  have last : i+1= R.b^h := by unfold i at *;omega
  obtain ⟨r,hr,w,p⟩ := visit R s hi
  obtain ⟨k,z,_,hk,t,small⟩ := ready R s hi p
  by_cases neg : z<0
  · have := (safe R s.large (fits R s) s.init t hi).2
    exact ⟨_,_,by omega,by omega,by omega,lastNegative R s last t neg⟩
  have nonneg : 0≤ z := by omega
  refine ⟨i+k+1,_,by omega,by omega,?_,lastPositive R s last t nonneg small⟩
  have := R.lowDigits h i hi
  rw [trial,if_pos nonneg]
  omega

end Classification.Clock
end

-- Classification.Transport
section
namespace Classification.Clock
open ZeroCycle.Short
variable (R : Radix)

variable {h a u v n m p c j d τ e J : Nat} {l : Nat → Nat}

/-- One physical block contributes one to the residue modulo R.b-1. -/
theorem blockResidue (k v d : Nat) :
    (R.b^k+v+d)%(R.b-1)=(v+(d+1))%(R.b-1) := by
  have eq := digits_mod R.nontriv (R.b^k)
  rw [digits_unique R.nontriv R.s_zero R.s_div,R.powSum] at eq
  rw [Nat.add_assoc,← Nat.mod_add_mod,← eq,Nat.mod_add_mod,
      show 1+(v+d)= v+(d+1) by omega]

def Admits (m : Nat) (l : Nat → Nat) (c h a u : Nat) : Prop :=
  u≤ R.b^h+R.D*h ∧ l ((u+drift R h a)%m)= c ∧ Gate.Doubled R.b (u+drift R h a)

theorem transport (t : CycleTable m l p) (hm : 0< m) (dvd : m ∣ R.b-1)
    (s : Setup R h (a+1) u) (input : Admits R m l c h (a+1) u)
    (hn : 0< n) (hv : v≤ R.b^h+R.D*h) (out : Exit R h (a+1) u n v) :
    Admits R m l c h a v := by
  have inc : drift R h a= drift R h (a+1)+1 := by
    have := fits R s
    unfold drift;omega
  have eq : term R.b (drift R h (a+1)) u n= R.b^(h+h)+v :=
    (Gate.termIter R _ _ _).trans out.2
  refine ⟨hv,?_,?_⟩
  · rw [inc,← Nat.mod_mod_of_dvd _ dvd,← blockResidue R (h+h),Nat.mod_mod_of_dvd _ dvd,
      ← eq,t.invariant R.nontriv hm dvd,input.2.1]
  refine ⟨2^(n-1)*(u+drift R h (a+1)),?_⟩
  rw [inc,← blockResidue R (h+h),← eq,shifted R.nontriv,
    ← Nat.mul_assoc,← Nat.pow_succ',show (n-1).succ= n by omega]

/-- Every legitimate input has a first passage in this time range.
    An output estimate can therefore be proved for an arbitrary such witness. -/
def Passes (h a u n v : Nat) : Prop :=
  R.b^h-1≤ n ∧ n≤2*R.b^h ∧ v≤ R.b^h+R.D*h ∧ Exit R h a u n v

theorem next (t : CycleTable m l p) (hm : 0< m) (dvd : m ∣ R.b-1)
    (large : R.b^R.B≤ h) (coeff : a+1≤2*R.D)
    (input : Admits R m l c h (a+1) u) :
    ∃ n v, Passes R h (a+1) u n v ∧ Admits R m l c h a v := by
  have s : Setup R h (a+1) u := ⟨large,coeff,input.1⟩
  obtain ⟨n,v,hn,lim,hv,g⟩ := passage R s
  have := R.pow_pos R.B
  have := R.grows h
  exact ⟨n,v,⟨hn,lim,hv,g⟩,transport R t hm dvd s input (by omega) hv g⟩

end Classification.Clock
end

-- Classification.LastRow
section
namespace Classification.Clock
open ZeroCycle.Short
variable (R : Radix)

variable {k d u x y h a i r n : Nat} {w : Int}

/-- The monotonicity needed here is along an orbit. No monotonicity
    of T as a function of the starting point is used. -/
theorem crossUnique (g : Gate.Cross R k d u x) (f : Gate.Cross R k d u y) : x= y := by
  obtain ⟨t,⟨i,rfl⟩,ht,et⟩ := g
  obtain ⟨s,⟨j,rfl⟩,hs,es⟩ := f
  have bound (m n v : Nat)
      (out : R.T d (Radix.iter (R.T d) m u)= R.b^k+v)
      (lt : Radix.iter (R.T d) n u< R.b^k) : n≤ m := by
    by_cases le : n≤ m
    · exact le
    have eq : n= m+1+(n-(m+1)) := by omega
    have low := R.iterLower d (R.b^k+v) (n-(m+1))
    rw [eq,Radix.iter_add,Radix.iter_add _ m 1] at lt
    change Radix.iter (R.T d) (n-(m+1)) (R.T d (Radix.iter (R.T d) m u)) < R.b^k at lt
    rw [out] at lt
    omega
  have := bound i j x et hs
  have := bound j i y es ht
  rw [show i= j by omega] at et
  omega

def output (h a : Nat) (w : Int) : Nat :=
  if w<0 then (-1-w).toNat else ((R.b^h:Nat)-1-w-R.s w.toNat-a+(R.D*h:Nat) : Int).toNat

theorem endFormula (s : Setup R h a u) (last : i+1= R.b^h)
    (p : Run R h a u i r w) (small : trial R h a i w<(R.b^h:Nat)) :
    Gate.Cross R (h+h) (drift R h a) u (output R h a w) := by
  unfold output
  split
  next neg => exact (lastNegative R s last p neg).1
  next nonneg =>
    have g : 0≤ w := by omega
    have dig := R.complement h 0 (R.pow_pos _)
    rw [R.s_zero,Nat.add_zero,Nat.sub_zero,show R.b^h-1= i by omega] at dig
    have t := (lastPositive R s last p g small).1
    rw [trial,if_pos g,dig] at t
    rw [show ((R.b^h:Nat)-1-w-R.s w.toNat-a+(R.D*h:Nat) : Int)=
      (R.b^h:Nat)-1-(w+R.s w.toNat+a-(R.D*h:Nat)) by omega]
    exact t

theorem identify (s : Setup R h a u) (last : i+1= R.b^h)
    (p : Run R h a u i r w) (small : trial R h a i w<(R.b^h:Nat))
    (hit : Passes R h a u n x) : x= output R h a w :=
  crossUnique R hit.2.2.2.1 (endFormula R s last p small)

/-- Every crossing admits a comparison path and the exact output
    formula at its last assigned row. -/
theorem recover (s : Setup R h a u) (hit : Passes R h a u n x) :
    ∃ r≤ R.b^h, ∃ w, Run R h a u (R.b^h-1) r w ∧ trial R h a (R.b^h-1) w<(R.b^h:Nat) ∧
      x= output R h a w := by
  have := R.pow_pos h
  have hi : R.b^h-1< R.b^h := by omega
  obtain ⟨j,lim,z,t⟩ := visit R s hi
  obtain ⟨r,w,_,upper,p,small⟩ := ready R s hi t
  exact ⟨r,by omega,w,p,small,identify R s (by omega) p small hit⟩

end Classification.Clock
end

-- Classification.Reverse
section
namespace Classification.Reverse
open ZeroCycle.Short
variable (R : Radix)

theorem growth (t : Nat) (ht : 5≤ t) : 300*t+600< R.b^t := by
  have g := R.linearGrowth (t-2) (by omega)
  have m := Nat.mul_le_mul (show 6≤ R.b from R.large) R.large
  rw [← Nat.pow_two R.b] at m
  have w := Nat.mul_le_mul m (Nat.le_of_lt g)
  rw [← Nat.pow_add,show 2+(t-2)= t by omega] at w
  omega

/-- Raise the coefficient by one while multiplying the exponent by four.
    Here the coefficient is allowed to be arbitrarily large but fixed. -/
theorem raise {u H C : Nat} (hu : 5≤ u) (hc : C+2≤ u)
    (r : R.Rev C H (R.b^u) false) : R.Rev (C+1:Nat) H (R.b^(4*u)) false := by
  apply R.boost (u:= u) (j:=3*u) (by omega) (by omega) (by omega)
  · rw [Nat.mul_left_comm R.D 3]
    have := Nat.le_mul_of_pos_left u R.dPos
    omega
  · rw [show 4*u-3*u= u by omega]
    have := growth R u hu
    have := Nat.mul_le_mul_right (4*u) R.maxD
    omega
  rw [show ((C+1:Nat):Int)-1=(C:Int) by omega]
  exact r

/-- Uniform comparison for starts bounded by one power, with a loss
    of one digit. The induction raises the coefficient twice at a
    smaller scale before pivoting around the original power. -/
theorem powerBound (C : Nat) : ∃ T, ∀ t≥ T, R.Rev C (R.b^t) (R.b^(t+1)) false := by
  induction C with
  | zero =>
    refine ⟨R.b^R.B,?_⟩
    intro t ht
    obtain ⟨V,lim,g⟩ := R.unphasedExp t ht
    have := R.low
    have := R.double (by omega : t< t+1)
    have pivot := R.powPivot (C:=0) (H:= R.b^t) (L:= R.D*t+2*R.D) (U:= V) t
      (by omega) (by omega) (R.revMono g (by omega) (by omega) (by omega))
    exact R.revMono pivot (by omega) (by omega) (by omega)
  | succ C ih =>
    obtain ⟨T,hT⟩ := ih
    refine ⟨16*(T+C+8),?_⟩
    intro t ht
    let s := t/16-1
    have l : T+C+7≤ s := by unfold s;omega
    have u : 16*(s+1)≤ t ∧ t<16*(s+2) := by unfold s;omega
    have small : R.D*t+(C+1)≤ R.b^s := by
      have := growth R s (by omega)
      have := Nat.mul_le_mul_right t R.maxD
      omega
    have r := raise R (by omega) (by omega) (hT s (by omega))
    have rr := raise R (by omega) (by omega) r
    have lim : R.b^(4*(4*(s+1)))≤ R.b^t := R.pow_mono (by omega)
    have cap : R.Rev (((C+1:Nat):Int)+1) (R.b^s) (R.b^t) false :=
      R.revMono rr (by omega) (by omega) lim
    have pivot := R.powPivot (C:=(C+1:Nat)) (H:= R.b^t) t (by omega) (by omega) cap
    have := R.double (by omega : t< t+1)
    exact R.revMono pivot (by omega) (by omega) (by omega)

end Classification.Reverse
end

-- Classification.Sharp
section
namespace Classification.Reverse
open ZeroCycle.Short
variable (R : Radix)

/-- Split H after the first r digits, rounding down. Only the high
    digits of the pivot increase the coefficient. -/
theorem truncate {H C t r : Nat} (size : H< R.b^(t+r))
    (room : R.D*(t+r)+C≤ R.b^t) (bound : R.Rev ((C+R.D*r:Nat):Int) (R.b^t) (R.b^(t+1)) false) :
    R.Rev C H (H+R.b^(t+1)) false := by
  let q := H/R.b^t
  let K := q*R.b^t
  have qsmall : q< R.b^r := by
    apply (Nat.div_lt_iff_lt_mul (R.pow_pos _)).mpr
    rw [← Nat.pow_add,Nat.add_comm r];exact size
  have g : R.s K≤ R.D*r := by
    have e : R.s K= R.s q := by
      simpa only [Nat.add_zero,R.s_zero] using R.prefixSum q t 0 (R.pow_pos _)
    rw [e];exact R.lowDigits _ _ qsmall
  have sum : K+H%R.b^t= H := by
    unfold K q
    rw [Nat.mul_comm,Nat.div_add_mod]
  have below : K≤ H := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq sum)
  have := Nat.mod_lt H (R.pow_pos t)
  have cap : R.Rev ((C:Int)+R.s K) (R.b^t) (R.b^(t+1)) false :=
    R.revMono bound (by omega) (by omega) (by omega)
  have cover : ∀ x< K, (R.F x:Int)+C≤(K:Int)+(R.b^t:Nat) := by
    intro x hx
    have := R.lowDigits (t+r) x (by omega)
    unfold Radix.F;omega
  have pivot := R.pivotRev (H:= H) (by omega) cover cap
  exact R.revMono pivot (by omega) (by omega) (by omega)

/-- For every fixed coefficient bound and precision, the excess
    is at most H/R.b^q once H is sufficiently large. -/
theorem sharp (C q : Nat) :
    ∃ H₀, ∀ H≥ H₀, ∃ E, R.b^q*E≤ H ∧ R.Rev C H (H+E) false := by
  let r := q+2
  obtain ⟨T,power⟩ := powerBound R (C+R.D*r)
  refine ⟨R.b^(T+C+2*r+6),?_⟩
  intro H hH
  obtain ⟨m,lo,hi⟩ := R.ilog H (Nat.lt_of_lt_of_le (R.pow_pos _) hH)
  have long : T+C+2*r+6≤ m := by
    by_cases small : m< T+C+2*r+6
    · have := R.pow_mono (show m+1≤ T+C+2*r+6 from small);omega
    omega
  let t := m+1-r
  have big : T+C+r+6≤ t := by unfold t;omega
  have eq : t+r= m+1 := by unfold t;omega
  have room : R.D*(t+r)+C≤ R.b^t := by
    have := growth R t (by omega)
    have := Nat.mul_le_mul_right (t+r) R.maxD
    omega
  refine ⟨R.b^(t+1),?_,truncate R (r:= r) (by rw [eq];exact hi) room (power t (by omega))⟩
  rw [← Nat.pow_add,show q+(t+1)= m by unfold r at eq;omega]
  exact lo

/-- Uniform version of the signed lower bound on every row before
    leaving the physical block. The negative magnitude is -1-w. -/
theorem signed (q : Nat) : ∃ h₀, ∀ h≥ h₀, ∃ E, R.b^q*E≤ R.D*h ∧
    ∀ a u i r w, R.D*h+a≤ R.b^h → u≤ R.b^h+R.D*h → i< R.b^h →
    Clock.Run R h a u i r w → -1-w≤(R.D*h+E:Nat) := by
  obtain ⟨T,g⟩ := sharp R (2*R.D) q
  refine ⟨T,?_⟩
  intro h ht
  obtain ⟨E,lim,rev⟩ := g (R.D*h) (Nat.le_trans ht (Nat.le_mul_of_pos_left _ R.dPos))
  exact ⟨E,lim,fun _ _ _ _ _ fit init hi p =>
    Clock.below R fit init (R.revMono rev (by omega) (by omega) (Nat.le_refl _)) p hi⟩

end Classification.Reverse
end

-- Classification.Recovery
section
namespace Classification.Clock
open ZeroCycle.Short
variable (R : Radix)

theorem smallDigits (h y : Nat) (hh : 40≤ h) (hy : y≤2*(R.D*h)) :
    8*R.s y≤ R.D*h := by
  have g := Reverse.growth R (h/8) (by omega)
  have := Nat.mul_le_mul_right h R.maxD
  have e := Nat.mul_le_mul_left 8 (R.lowDigits (h/8) y (by omega))
  rw [Nat.mul_left_comm 8 R.D] at e
  exact Nat.le_trans e (Nat.mul_le_mul_left R.D (by omega))

/-- If the distance is negative, the next assigned row always
    advances. This statement makes no assumption on the clock digits. -/
theorem negAdvance {h a u i r : Nat} {w : Int}
    (s : Setup R h a u) (hi : i< R.b^h) (p : Run R h a u i r w) (neg : w<0) :
    Run R h a u (i+1) r (trial R h a i w) := by
  apply Run.advance p (safe R s.large (fits R s) s.init p hi).1
  have := fits R s
  rw [trial,if_neg (by omega)]
  omega

/-- Near a sparse clock prefix a negative input reaches a nonnegative
    value within two steps. A second step, when needed, gives a
    checkpoint of height at least H/4. -/
theorem recoverTwo : ∃ T, ∀ h≥ T, ∀ a u i r w, Setup R h a u → i+1< R.b^h →
    Run R h a u i r w → w<0 →
    8*(R.s (i+1)+R.s (i+2)+2)≤ R.D*h →
    (∃ z, Run R h a u (i+1) r z ∧ 0≤ z) ∨
    (∃ z, Run R h a u (i+2) r z ∧ (R.D*h:Nat)≤4*z) := by
  obtain ⟨T,g⟩ := Reverse.signed R 1
  refine ⟨T+40,?_⟩
  intro h hh a u i r w s hi path neg costs
  obtain ⟨E,lim,m⟩ := g h (by omega)
  rw [Nat.pow_one] at lim
  have := Nat.mul_le_mul_right E R.large
  have low := m a u i r w (fits R s) s.init (by omega) path
  have t := smallDigits R h (-1-w).toNat (by omega) (by omega)
  let z := trial R h a i w
  have zrun : Run R h a u (i+1) r z := negAdvance R s (by omega) path neg
  by_cases pos : 0≤ z
  · exact .inl ⟨z,zrun,pos⟩
  have eq : z= w+(R.D*h:Nat)+a-R.s (-1-w).toNat-R.s (i+1) := by
    unfold z;rw [trial,if_neg (by omega)]
  have t' := smallDigits R h (-1-z).toNat (by omega) (by omega)
  refine .inr ⟨_,negAdvance R s hi zrun (by omega),?_⟩
  rw [trial,if_neg pos,show i+1+1= i+2 from rfl]
  omega

end Classification.Clock
end

-- Classification.Decimal.Path
section
namespace Classification.Decimal

theorem residue (v : Nat) : v%9= D.s v%9 := by
  obtain ⟨k,g⟩ := D.congrS v
  change v= D.s v+9*k at g
  omega

theorem power (h : Nat) : 10^h%9=1 := by
  rw [residue,show D.s (10^h)=1 from D.powSum h]

namespace Ascend

def allowed (c i x : Nat) := decide ((i+1+8*(x+c))%3≠0)

def sum (x : Nat) := x%10+x/10

theorem digit {x : Nat} (small : x<100) : D.s x= sum x := by
  have e : D.s x= D.s (x/10)+x%10 := D.s_div _
  rw [e,D.small (x/10) (by change _<10;omega),sum,Nat.add_comm]

inductive Path (c : Nat) : Nat → Nat → Nat → Nat → Prop
  | refl (i x) : Path c i x i x
  | step {i x y j z : Nat} (eq : y+D.s i= x+D.s x+c) (rest : Path c (i+1) y j z) :
      Path c i x j z

variable {c C i x j y : Nat}

def Reaches100 (c C i x : Nat) :=
  ∃ j y, j≤ C+100 ∧ C+100≤ y ∧ Path c (C+i) (C+x) j y

def Return (C c limit i x : Nat) :=
  ∃ j y, i< j ∧ j≤ C+limit ∧ C≤ y ∧ Path c i x j y

theorem Path.order (p : Path c i x j y) : i≤ j := by
  induction p with
  | refl => omega
  | step => omega

theorem Path.trans {k z : Nat} (p : Path c i x j y) (q : Path c j y k z) :
    Path c i x k z := by
  induction p with
  | refl => exact q
  | step e _ ih => exact .step e (ih q)

theorem Path.strict (p : Path c i x j y) (chg : x< y) : i< j := by
  cases p with
  | refl => omega
  | step _ rest => exact rest.order

theorem nextPhase (ph : allowed c i x= true) (eq : y+D.s i= x+D.s x+c) :
    allowed c (i+1) y= true := by
  have := residue x
  have := residue i
  simp only [allowed,decide_eq_true_eq] at *
  omega

theorem Path.phase (p : Path c i x j y) (ph : allowed c i x= true) :
    allowed c j y= true := by
  induction p with
  | refl => exact ph
  | step eq _ ih => exact ih (nextPhase ph eq)

end Ascend
end Classification.Decimal
end

-- Classification.Decimal.Track
section
namespace Classification.Decimal.Envelope

def phase (c d i x : Nat) := (i+1+d+8*(x+c))%9
def Tagged (c d i x : Nat) := (phase c d i x)%3≠0

/-- Nonnegative path with an upper inequality at coefficient c-d.
    The phase still doubles exactly, even for a translated path. -/
inductive Track (c d i x : Nat) : Nat → Nat → Prop
  | start : Track c d i x i x
  | step {j y z} (past : Track c d i x j y)
      (le : z+D.s j+d≤ y+D.s y+c)
      (update : phase c d (j+1) z=2*phase c d j y%9) :
      Track c d i x (j+1) z

variable {c d i j k x y z : Nat}

theorem Track.time (p : Track c d i x j y) : i≤ j := by
  induction p with
  | start => omega
  | step => omega

theorem Track.tagged (p : Track c d i x j y) (tag : Tagged c d i x) :
    Tagged c d j y := by
  induction p with
  | start => exact tag
  | @step k v w _ _ e ih =>
    unfold Tagged at ih ⊢
    rw [e]
    have bound : phase c d k v<9 := Nat.mod_lt _ (by decide)
    omega

theorem phases (tag : Tagged c d i x) : phase c d i x∈[1,2,4,5,7,8] := by
  have bound : phase c d i x<9 := Nat.mod_lt _ (by decide)
  unfold Tagged at tag
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem Track.same (p : Track c d i x j y) (e : j= i) : y= x := by
  cases p with
  | start => rfl
  | step t _ _ => have := t.time;omega

theorem Track.append (p : Track c d i x j y) (q : Track c d j y k z) :
    Track c d i x k z := by
  induction q with
  | start => exact p
  | step _ le e ih => exact .step ih le e

theorem Track.cutAt (p : Track c d i x j y) (lo : i≤ k) (hi : k≤ j) :
    ∃ v, Track c d i x k v ∧ Track c d k v j y := by
  induction p with
  | start =>
    rw [show k= i by omega];exact ⟨_,.start,.start⟩
  | @step t v w past le e ih =>
    by_cases g : k≤ t
    · obtain ⟨z,q,r⟩ := ih g
      exact ⟨z,q,.step r le e⟩
    rw [show k= t+1 by omega];exact ⟨_,.step past le e,.start⟩

theorem fromPath (p : Ascend.Path c i x j y) : Track c 0 i x j y := by
  induction p with
  | refl => exact .start
  | @step i x y j z e _ ih =>
    apply Track.append (j:= i+1) (y:= y) _ ih
    apply Track.step .start (by omega)
    have := residue x
    have := residue i
    unfold phase;omega

/-- Any segment starting at any clock, with the stated initial height.
    The end allowance also applies to a fresh start at the last clock. -/
def Bound (c d N H V W : Nat) :=
  ∀ {i j x y}, j≤ N → x≤ H → Tagged c d i x → Track c d i x j y →
    y≤ V ∧ (j= N → y≤ W)

theorem previous {n : Nat} (p : Track c d i x n y) (eq : n= j+1) (lt : i< n) :
    ∃ z, Track c d i x j z ∧ y+D.s j+d≤ z+D.s z+c ∧
      phase c d (j+1) y=2*phase c d j z%9 := by
  cases p with
  | start => omega
  | step t h q =>
    cases Nat.succ.inj eq
    exact ⟨_,t,h,q⟩

theorem originPhase (Q n d c i x : Nat) :
    phase c d (Q*10^n+i) x= phase c (d+D.s Q) i x := by
  have r := Nat.mul_mod Q (10^n) 9
  rw [power n,Nat.mul_one,Nat.mod_mod] at r
  have := residue Q
  unfold phase;omega

/-- A prefix removed from the clock contributes only its digit sum.
    Here j is the local output clock. -/
theorem removeClock {Q n : Nat}
    (p : Track c d (Q*10^n+i) x (Q*10^n+j) y) (lim : j≤10^n) :
    Track c (d+D.s Q) i x j y := by
  induction j generalizing y with
  | zero =>
    have := p.time
    have t : i=0 := by omega
    subst i
    rw [p.same rfl]
    exact .start
  | succ j ih =>
    by_cases eq : i= j+1
    · subst i;rw [p.same rfl];exact .start
    rw [← Nat.add_assoc] at p
    have := p.time
    obtain ⟨v,past,le,e⟩ := previous p rfl (by omega)
    have g : D.s (Q*10^n+j)= D.s Q+D.s j := D.prefixSum Q n j lim
    rw [g] at le
    rw [Nat.add_assoc (Q*10^n) j 1,originPhase,originPhase] at e
    exact .step (ih past (by omega)) (by omega) e

variable {c' d' B H V W n Q J L R : Nat}

/-- Local estimate on an absolute interval of clocks with a fixed
    position threshold. The input can enter at any time in the interval. -/
def Block (c d J L B H V W : Nat) :=
  ∀ ⦃i j x y⦄, J≤ i → j≤ J+L → x≤ B+H → Tagged c d i x → Track c d i x j y →
    y≤ B+V ∧ (j= J+L → y≤ B+W)

theorem excessPhase (balance : c'+d= c+D.s B+d') (le : B≤ x) :
    phase c d i x= phase c' d' i (x-B) := by
  have := residue B
  unfold phase;omega

/-- Use the last entry above B. Subadditivity suffices above the
    threshold, even when the excess spans more than one suffix. -/
theorem excess (balance : c'+d= c+D.s B+d')
    (inject : ∀ z< B, z+D.s z+c≤ B+H+d)
    (small : x≤ B+H) (tag : Tagged c d i x)
    (p : Track c d i x j y) (top : B≤ y) :
    ∃ k v, v≤ H ∧ Tagged c' d' k v ∧ Track c' d' k v j (y-B) := by
  induction p with
  | start =>
    unfold Tagged at tag
    rw [excessPhase balance top] at tag
    exact ⟨i,x-B,by omega,tag,.start⟩
  | @step t v w past step e ih =>
    by_cases before : v< B
    · have b := inject v before
      have g := (Track.step past step e).tagged tag
      unfold Tagged at g
      rw [excessPhase balance top] at g
      exact ⟨t+1,w-B,by omega,g,.start⟩
    have low : B≤ v := by omega
    obtain ⟨k,z,sz,h,r⟩ := ih low
    have b := D.subadd B (v-B)
    rw [Nat.add_sub_of_le low] at b
    rw [excessPhase balance top,excessPhase balance low] at e
    exact ⟨k,z,sz,h,.step r (by omega) e⟩

theorem translate (balance : c'+(d+D.s Q)= c+D.s B+d')
    (inject : ∀ z< B, z+D.s z+c≤ B+H+(d+D.s Q))
    (g : Bound c' d' (10^n) H V W) :
    Block c d (Q*10^n) (10^n) B H V W := by
  intro i j x y hi hj small tag p
  by_cases top : B≤ y
  · have lo := p.time
    have hp : Track c d (Q*10^n+(i-Q*10^n)) x (Q*10^n+(j-Q*10^n)) y := by
      rw [Nat.add_sub_of_le hi,Nat.add_sub_of_le (by omega)]
      exact p
    have tagged : Tagged c (d+D.s Q) (i-Q*10^n) x := by
      unfold Tagged
      rw [← originPhase,Nat.add_sub_of_le hi];exact tag
    obtain ⟨k,z,sz,t,r⟩ := excess balance inject small tagged (removeClock hp (by omega)) top
    have b := g (by omega) sz t r
    exact ⟨by omega,fun e => by have := b.2 (by omega);omega⟩
  omega

/-- Join n+1 adjacent clock blocks. The origins of the position
    windows can stay fixed (R=0) or advance at a fixed speed. -/
theorem concat (step : W≤ R+H)
    (blocks : ∀ t≤ n, Block c d (J+t*L) L (B+t*R) H V W) :
    Block c d J ((n+1)*L) B H (n*R+V) (n*R+W) := by
  induction n with
  | zero =>
    simpa only [Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.one_mul] using
      blocks 0 (Nat.le_refl _)
  | succ n ih =>
    have left := ih (fun t ht => blocks t (by omega))
    have right := blocks (n+1) (by omega)
    intro i j x y hi hj hx tag p
    rw [Nat.succ_mul (n+1),← Nat.add_assoc J] at hj ⊢
    by_cases late : J+(n+1)*L≤ i
    · have u := right late hj (by omega) tag p
      rw [Nat.add_assoc B,Nat.add_assoc B] at u
      exact u
    by_cases early : j< J+(n+1)*L
    · have b := left hi (by omega) hx tag p
      rw [Nat.succ_mul n R]
      omega
    obtain ⟨z,l,r⟩ := p.cutAt (by omega : i≤ J+(n+1)*L) (by omega)
    have lim := (left hi (Nat.le_refl _) hx tag l).2 rfl
    have u := right (Nat.le_refl _) hj (by rw [Nat.succ_mul n R];omega) (l.tagged tag) r
    rw [Nat.add_assoc B,Nat.add_assoc B] at u
    exact u

/-- A peak and return estimate on a word works at every longer
    power of ten, uniformly over the additional clock cost. -/
theorem extendPower {m : Nat} (hm : n≤ m)
    (localRule : ∀ b, Bound c b (10^n) H V H) :
    Bound c d (10^m) H V H := by
  let t := 10^(m-n)-1
  have size : (t+1)*10^n=10^m := by
    unfold t
    rw [Nat.sub_add_cancel (Nat.pow_pos (by decide : 0<10)),← Nat.pow_add,
      Nat.sub_add_cancel hm]
  have blocks (q : Nat) (_ : q≤ t) :
      Block c d (0+q*10^n) (10^n) (0+q*0) H V H := by
    rw [Nat.zero_add,Nat.mul_zero,Nat.zero_add]
    apply translate (c':= c) (d':= d+D.s q) _ _ (localRule _)
    · rw [D.s_zero];omega
    intro;omega
  have g := concat (R:=0) (by omega) blocks
  rw [size,Nat.mul_zero,Nat.zero_add,Nat.zero_add] at g
  intro i j x y time hx tag path
  have e := g (Nat.zero_le i) (by omega) (by omega) tag path
  simpa only [Nat.zero_add] using e

end Classification.Decimal.Envelope
end

-- Classification.Decimal.Peak
section
namespace Classification.Decimal.Envelope

variable {c d i j x y H V W n m k q : Nat}

/-- The entry can be in the middle of the delayed region, so require
    the delay estimate on all prefixes ending in that region. -/
def Delay (c d H P T : Nat) :=
  ∀ ⦃i j x y⦄, j≤ T → x≤ H → Tagged c d i x → Track c d i x j y → y< P

theorem basicDelay (room : H+(9*k+c)*q<10^k) : Delay c d H (10^k) q := by
  intro i j x y early hx _ path
  suffices y≤ H+(9*k+c)*j by
    have := Nat.mul_le_mul_left (9*k+c) early
    omega
  induction path with
  | start => omega
  | @step t v w past le _ ih =>
    have b := ih (by omega)
    have := Nat.mul_le_mul_left (9*k+c) (show t≤ q by omega)
    have : D.s v≤9*k := D.lowDigits k v (by change v<10^k;omega)
    rw [Nat.mul_succ]
    omega

/-- Once enough high clock digits are present, the excess over a power
    reduces to a comparison with the coefficient one. -/
theorem peak (_hc : c≤2)
    (len : n≤ m) (later : q<10^(m-n)) (initial : H≤10^k)
    (floor : 9*k≤ W)
    (wait : Delay c d H (10^k) (q*10^n))
    (charge : ∀ t, q≤ t → t<10^(m-n) → c+1≤1+d+D.s t)
    (bound : ∀ b, Bound 1 b (10^n) W V W)
    (time : j≤10^m) (small : x≤ H) (tag : Tagged c d i x) (p : Track c d i x j y) :
    y≤10^k+V := by
  let z := 10^(m-n)-q-1
  have span : q*10^n+(z+1)*10^n=10^m := by
    rw [← Nat.add_mul,show q+(z+1)=10^(m-n) by unfold z;omega,← Nat.pow_add,Nat.sub_add_cancel len]
  have family (t : Nat) (ht : t≤ z) :
      Block c d (q*10^n+t*10^n) (10^n) (10^k+t*0) W V W := by
    rw [Nat.mul_zero,Nat.add_zero,← Nat.add_mul]
    have ch := charge (q+t) (by omega) (by unfold z at ht;omega)
    let cost := 1+d+D.s (q+t)-(c+1)
    apply translate (c':=1) (d':= cost) _ _ (bound cost)
    · rw [show D.s (10^k)=1 from D.powSum k];unfold cost;omega
    intro v hv
    have : D.s v≤9*k := D.lowDigits k v hv
    omega
  have r := concat (R:=0) (by omega) family
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at r
  by_cases late : q*10^n≤ i
  · exact (r late (by omega) (by omega) tag p).1
  by_cases early : j≤ q*10^n
  · have := wait early small tag p;omega
  obtain ⟨v,l,u⟩ := p.cutAt (by omega : i≤ q*10^n) (by omega)
  have lim := wait (Nat.le_refl _) small tag l
  exact (r (Nat.le_refl _) (by omega) (by omega) (l.tagged tag) u).1

/-- If the last V steps strictly decrease whenever their output is
    above B+W, a peak bound B+V forces the final bound B+W. -/
theorem drain {B N : Nat}
    (initial : H≤ B+W)
    (cap : ∀ ⦃i j x y⦄, j≤ N → x≤ H → Tagged c d i x → Track c d i x j y → y≤ B+V)
    (fall : ∀ t v z, t< N → N≤ t+V → v≤ B+V → B+W< z →
      z+D.s t+d≤ v+D.s v+c → z< v)
    (small : x≤ H) (tag : Tagged c d i x) (p : Track c d i x N y) :
    y≤ B+W := by
  suffices g : ∀ k z, k≤ N → Track c d i x k z → B+W< z →
      z+k≤ B+N from by
    by_cases e : B+W< y
    · have := g N y (Nat.le_refl _) p e
      omega
    omega
  intro k
  induction k with
  | zero =>
    intro z _ path hi
    have e := path.time
    have := path.same (by omega)
    omega
  | succ k ih =>
    intro z time path high
    have e := path.time
    by_cases eq : k+1= i
    · have := path.same eq;omega
    obtain ⟨v,t,le,_⟩ := previous path rfl (by omega)
    have top := cap (by omega) small tag t
    by_cases endPart : N≤ k+V
    · have less := fall k v z time endPart top high le
      have := ih v (by omega) t (by omega)
      omega
    have := cap time small tag path
    omega

end Classification.Decimal.Envelope
end

-- Classification.Decimal.Floors
section
namespace Classification.Decimal.Envelope
variable {d p n H V : Nat}

private theorem lastDigits {t m k : Nat} (time : t<10^m) (late : 10^m≤ t+10^k) :
    9*m≤ D.s t+9*k := by
  have e : D.s (10^m-1-t)+D.s t=9*m := D.complement m t time
  have : D.s (10^m-1-t)≤9*k := D.lowDigits k _ (by change _<10^k;omega)
  omega

theorem growth (p : Nat) (g : 3≤ p) : 27*p+130≤10^p := by
  induction p with
  | zero => omega
  | succ p ih =>
    by_cases h : 3≤ p
    · have := ih h
      rw [Nat.pow_succ];omega
    rw [show p=2 by omega];decide

/-- Raise a smaller floor estimate. The first word is bounded by
    summing worst-case increments. Subsequent words lose at least one
    digit of clock cost to the prefix. -/
theorem floorStep
    (size : n≤2*p+9) (low : 9*(p+4)≤ H) (peakSize : V≤10^(p+4))
    (early : 10^p+(9*(p+4)+1)*10^n<10^(p+4))
    (b : ∀ cost, Bound 1 cost (10^n) H V H) :
    Bound 1 d (10^(2*p+10)) (10^p) (2*10^(p+4)) (10^p) := by
  have cap : ∀ ⦃i j x y⦄, j≤10^(2*p+10) → x≤10^p → Tagged 1 d i x →
      Track 1 d i x j y → y≤0+2*10^(p+4) := by
    intro i j x y time hx tag path
    have quick : Delay 1 d (10^p) (10^(p+4)) (1*10^n) := by
      apply basicDelay
      rw [Nat.one_mul]
      exact early
    have charge (t : Nat) (ht : 1≤ t) (_ : t<10^(2*p+10-n)) :
        1+1≤1+d+D.s t := by
      have := D.s_pos t ht;omega
    have enough : 1<10^(2*p+10-n) := by
      have : 10^1≤10^(2*p+10-n) :=
        Nat.pow_le_pow_right (by decide : 0<10) (by omega : 1≤2*p+10-n)
      omega
    have := peak (by decide : 1≤2) (by omega) enough (by omega) low
      quick charge b time hx tag path
    omega
  intro i j x y time hx tag path
  refine ⟨by have := cap time hx tag path;omega,?_⟩
  intro endTime
  subst j
  rw [← Nat.zero_add (10^p)]
  apply drain (B:=0) (W:=10^p) (by omega) cap _ hx tag path
  intro t v z lt late hv _ step
  have g : 2*10^(p+4)<10^(p+5) := D.double (by omega : p+4< p+5)
  have lo := lastDigits lt (by omega : 10^(2*p+10)≤ t+10^(p+5))
  have q : v/10^(p+4)≤2 := by
    have e : v/10^(p+4)<3 := (Nat.div_lt_iff_lt_mul
      (show 0<10^(p+4) from D.pow_pos _)).mpr (by have : 0<10^(p+4) := D.pow_pos _;omega)
    omega
  have split : D.s v= D.s (v/10^(p+4))+D.s (v%10^(p+4)) := D.splitDigit v (p+4)
  rw [D.small (v/10^(p+4)) (by change _<10;omega)] at split
  have : D.s (v%10^(p+4))≤9*(p+4) := D.lowDigits _ _ (Nat.mod_lt _ (D.pow_pos _))
  omega

theorem floors (weakWord : ∀ d, Bound 1 d 10000 240 1330 240) (hp : 3≤ p) (d : Nat) :
    Bound 1 d (10^(2*p+10)) (10^p) (2*10^(p+4)) (10^p) := by
  induction p using Nat.strongRecOn generalizing d with
  | ind p ih =>
    by_cases small : p≤15
    · apply floorStep (n:=4) (H:=240) (V:=1330) (by omega) (by omega) _ _ weakWord
      · have : 10^7≤10^(p+4) := D.pow_mono (by omega : 7≤ p+4)
        omega
      rw [Nat.pow_add]
      have big : 10^3≤10^p := D.pow_mono hp
      omega
    let t := (p-7)/3
    have ht : 3≤ t ∧ t< p ∧ p≤3*t+9 ∧ 3*t+10≤ p+3 := by unfold t;omega
    have budget : 9*(p+4)+1≤10^t := by have := growth t ht.1;omega
    apply floorStep (n:=2*t+10) (H:=10^t) (V:=2*10^(t+4)) (by omega) (by omega)
      (Nat.le_of_lt (D.double (by omega : t+4< p+4))) _ (ih t ht.2.1 ht.1)
    have u := Nat.mul_le_mul_right (10^(2*t+10)) budget
    rw [← Nat.pow_add] at u
    have : 10^(t+(2*t+10))≤10^(p+3) := D.pow_mono (by omega : t+(2*t+10)≤ p+3)
    have : 10^p≤10^(p+3) := D.pow_mono (by omega : p≤ p+3)
    have : 2*10^(p+3)<10^(p+4) := D.double (by omega : p+3< p+4)
    omega

theorem longFloor (weakWord : ∀ d, Bound 1 d 10000 240 1330 240) (hp : 3≤ p) (hn : 2*p+10≤ n) (d : Nat) :
    Bound 1 d (10^n) (10^p) (2*10^(p+4)) (10^p) :=
  extendPower hn (floors weakWord hp)

end Classification.Decimal.Envelope
end

-- Data
section
namespace Classification.Decimal.Cell

/-- A six-bit increment for the upper envelope in each residue class. -/
def increments : Nat :=
  0x9238a181f79d71b8e28607de75c6da8a181f79d71b6998607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d28e28607de75c6da8a181f79d71b6998607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134918a181f79d71b6998607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d24508607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f81f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce7de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d79d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c75c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49a6585d65544d28e28607de75c6da8a181f79d71b6998607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134918a181f79d71b6998607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d24508607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f81f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce7de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d79d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c75c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894596175955134918a181f79d71b6998607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d24508607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f81f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce7de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d79d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c75c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2486585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2484185d65544d24508607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f81f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce7de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d79d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c75c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2486585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b28920761759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073d759551349140f81f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce7de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d79d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c75c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2486585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b28920761759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c65d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c63965544d24503ce7de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d79d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c75c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2486585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b28920761759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c65d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718559551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718535551349140f38d79d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c75c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2486585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b28920761759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c65d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718559551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c61445544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c61443144d24503ce34c75c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2486585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b28920761759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c65d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718559551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c61445544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b28920718510351349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b2892071851032d349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2486585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b28920761759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c65d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718559551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c61445544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b28920718510351349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b2892071851032ca2481c61440c24d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b2892071851032ca2481c61440c22924503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2486585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b28920761759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c65d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718559551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c61445544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b28920718510351349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b2892071851032ca2481c61440c24d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b2892071851032ca2481c61440c228920718510308149140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b2892071851032ca2481c61440c22892071851030812481c61440c2040

def ceiling (x : Nat) := x+(increments >>> (6*x))%64

/-- Index k represents the signed increment k-53, with half-prices
    floor(5000 * (7/8)^(58-k)) for coefficient five. -/
def rates : Nat :=
  0x2af16ad2c99eb838357398976192c23ab034f94d172d21ba23cec16fa674a0d2d306593c52c88a64383c8bd81a7d2e8b96c44511f5e237db90f870106cb1082f8d7214cde2091a1303fb6841bdfda0c31ef0555d882558ec1056e80726050320a2015e4700993f00430b901d55100cd538059d480274cf01131a80785bc034a8201709900a14280468d401eddc00d810005e8700295b001217e007ea700376900183e000a9b2004a3d00207b000e35c006378002b8400130a0008544003a4e001982000b290004e2000222e000ef400068a8002dc80014080008c30003d58001ad8000bbe00052300023f0000fbc0006e200030300015100009380004080001c30000c5800056800025c000108000073800032800016200009b00004380001d80000d000005b000027800011400007800003500001700000a000004600001f00000d800005c000028000012000008000003800001800000a000004800002000000e00000600000280000100000080000030000018000008000004000002

def half (k : Nat) := (rates >>> (k*25))%33554432

def schedule : Nat :=
  0x202a6080a98202a6080a98202a60809d6a0275a809d6a0139080106a0041a800fc2003f0800fc2003f07fef19ff4507fd141ff4507fd141fc9c47f2711fc9c47f2711fc9c47f05c1fc1707f05c1fc1707e5ae9f96ba7e5ae9f96ba7da849f6a127da849f52147ca541f29507c3e51efb047abb59eac427ab109e8f967a3e59e6c5679b159e6c2c79b0b1e6c2c79b0b1e4368790da1e320078c801e29ac78a6b1e29ac78a6b1e29ac78a6b1e0912782449e0912782449def5677bd59def5677bd59dd60876f131dbc4c76f131da0f67683d9da0f6767801d780874f5e9d3d5074f541ce66a72f5f1c9a3c7268f1c9a12726849c714e71c539c714e715e49c5792715e49c432c710cb1c432c710cb1c2596709659c1d3c7074f1c1d3c7074f1c0082700209c0082700209be2ec6f8bb1be2ec6f8bb1bc62c6ea259ba8966ea259ba8966e4521b91486e2319b178c6c5e31b17166ba3d1a85786a1539a854e697229a5c8a697229a2e6868b9a1a2e68684349a10d26841719f98467e6119f98467e6119f9846788e99e23a6788e99e23a66b5599ad5666b5599ad5666b5599ad5666b5599ad5666b55996aac65aab196aac65aab192de064b7819248e63bea98b2de62cb798a2a261b6f97fc0e5fee617fb985f35d97cd765eceb17b3ac5e6249798925e6249798925d6f1975bc65d6f1975bc65d37e974dfa5cf99173e645cf99173e645c12d9704b65c12d9704b65b9d516e7545b9d516e7545ae2216acf25ab3c96acf25a0f11675de59d7796644c58af795ef465750b15d42c55b5695157453eea94fbaa5382414e090528f114a3c4528f114982e5219894866251e6f9479be51e6f9479be50c9f14327c50c9f14327c5052c9414b2503eb940fae503eb9404764f3c013cf004f3c013cf004eb0c9377f04ddfc1377f04ddfc1355224d5489348664a7c6129f184a7ac1274aa4780b11c5124714491884646211917b2045790115e40457901116fe43e4d10f93443d0c10f43043d0c10f430439a890e6a2439a890e6a2439a890774841dd210774841dd21077484192d9064b64192d9064b640166100598401661005983e8870fa21c3e8870f672a3caf5cf2bd73b5ec0ea53637ee00dfb1837ec60dd112374448d6c0635b018d6702359c08d6702359c08d2baf349d70cea1a33a868cd788335e20cd788335e20cd788335e20ca9c33295c0ca5703295c0c559c315670c559c315670c33c02f8fb0be3ec2f8fb0ba63c2e98f0ba63c2e6a10b61922b2258ac3922b0e48a06a22707e095cec2573b0957e8255fa091c95247254918422321b88c86e2321b88c36a22f2d88bcb622f2d88bcb622f2d884682211a0884682211a088417e2105f88417e20ded481c412018ac8062b2018ac784df1e137c784df1dd3dc718031c600c6dc421b55a0678fe1970b8611ac17e3c04b95412d1404ad9c11e3f4474aa11d2a8474aa10e8d443a3510a1c0427b71056a43ebe40f64743a6b00e9ac0393e90d5e58344cf0d091c2fd2e0ba99c2cc310a57702831509ca9c2453d0833fc1fc91074cf8198d205d674165b5051df80ebcf0334000aa3a01964002b1b0028100006800000000000

def credit (j : Nat) := (schedule >>> (j*22))%4194304
def fee (x : Nat) := credit (x/24)
def top (j : Nat) := (j+1)*24-1
def goal : Nat := 2108000
def index (b n : Nat) := b+(n/10+n%10)

def run (b : Nat) : Nat → Nat → Nat → Bool
  | 0,x,p => decide (fee x≤ p)
  | n+1,x,p =>
    if goal≤ p then true else
    let k := index b n
    let v := ceiling x+k
    if v<53 then true
    else if 10053≤ v then decide (goal≤ p+half k)
    else run b n (v-53) (p+2*half k)

def round (x b q n : Nat) := x-(x+b+q+8*(100-n))%9

def phases : List Nat := [1,2,4,5,7,8]

def fullCheck (j : Nat) :=
  (credit j== credit (j+1)) ||
  (List.range 104).all (fun b => phases.all fun q =>
    run b 100 (round (top j) b q 100) (credit j))

def startCheck (n : Nat) :=
  (List.range 104).all fun b =>
    let k := index b n
    decide (104≤ k) || phases.all fun q =>
      run b n (round (19+k) b q n) (half k)

end Classification.Decimal.Cell
end

-- Octal total and constant scale
section
namespace Classification.Octal.Cell

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n+f n

variable {h i j x y n k a M : Nat} {f g : Nat → Nat}

theorem add (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i+g i) n= total f n+total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih];omega

theorem times (u : Nat) (f : Nat → Nat) (n : Nat) :
    total (fun i => u*f i) n= u*total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih,Nat.mul_add]

theorem mono (le : ∀ i< n, f i≤ g i) : total f n≤ total g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (ih (fun _ h => le _ (by omega))) (le n (by omega))

theorem extendTotal (f : Nat → Nat) (le : n≤ k) : total f n≤ total f k := by
  induction k with
  | zero => rw [show n=0 by omega]
  | succ k ih =>
    by_cases eq : n= k+1
    · rw [eq]
    rw [total];have := ih (by omega);omega

theorem truncate (le : k≤ n) (empty : ∀ i, k≤ i → i< n → f i=0) :
    total f n= total f k := by
  induction n with
  | zero => rw [show k=0 by omega]
  | succ n ih =>
    by_cases eq : k= n+1
    · rw [eq]
    rw [total,empty n (by omega) (by omega),Nat.add_zero]
    exact ih (by omega) (fun i a b => empty _ a (by omega))

theorem constantScale {f g : Nat → Nat} {v N : Nat}
    (eq : ∀ i< N, f i= v*g i) : total f N= v*total g N := by
  induction N with
  | zero => simp only [total,Nat.mul_zero]
  | succ n ih =>
    rw [total,total,eq n (by omega),ih (fun i h => eq i (by omega)),Nat.mul_add]

end Classification.Octal.Cell
end

-- Octal intervals
section
namespace Classification.Octal.Grid
open Cell

/-- The weight of a half-open interval, with zero for reversed ends. -/
def span (f : Nat → Nat) (i j : Nat) := total f j-total f i

variable {a h i j k x y M N : Nat} {f g : Nat → Nat}

theorem contained (f : Nat → Nat) (left : i≤ j) (right : M≤ N) :
    span f j M≤ span f i N := by
  have := extendTotal f left
  have := extendTotal f right
  unfold span;omega

theorem join (f : Nat → Nat) (l : i≤ j) (u : j≤ k) :
    span f i k= span f i j+span f j k := by
  have := extendTotal f l
  have := extendTotal f u
  unfold span;omega

theorem spanMono (le : ∀ t, i≤ t → t< j → f t≤ g t) : span f i j≤ span g i j := by
  induction j with
  | zero => simp [span,total]
  | succ j ih =>
    by_cases h : i≤ j
    · rw [join f h (Nat.le_succ _),join g h (Nat.le_succ _)]
      have l := ih (fun t ht lt => le t ht (by omega))
      have e (v : Nat → Nat) : span v j (j+1)= v j := by rw [span,total];omega
      rw [e,e]
      exact Nat.add_le_add l (le j h (by omega))
    have := extendTotal f (show j+1≤ i by omega)
    unfold span;omega

theorem spanMul (f : Nat → Nat) (v i j : Nat) :
    span (fun t => v*f t) i j= v*span f i j := by
  rw [span,span,times,times,Nat.mul_sub]

theorem spanTotal (f : Nat → Nat) (i j : Nat) :
    span f i j≤ total f j := Nat.sub_le _ _

theorem shift (f : Nat → Nat) (b i j : Nat) :
    span f (b+i) (b+j)= span (fun x => f (b+x)) i j := by
  have e (t : Nat) : total f (b+t)= total f b+total (fun x => f (b+x)) t := by
    induction t with
    | zero => simp only [Nat.add_zero,total]
    | succ t ih => rw [← Nat.add_assoc,total,ih,total,Nat.add_assoc]
  rw [span,e,e,span,Nat.add_sub_add_left]

end Classification.Octal.Grid
end

-- Account
section
namespace Classification.Decimal.Cell

private def shape (x : Nat) :=
  decide (x+dig x≤ ceiling x) &&
  decide (ceiling x%9=2*x%9) &&
  decide (9≤ x → ceiling (x-9)≤ ceiling x)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem shapeAll :
    (List.range 20).all (fun j => (List.range 500).all fun i => shape (500*j+i))= true :=
  by decide +kernel

theorem shapeSpec {x : Nat} (hx : x<10000) :
    x+D.s x≤ ceiling x ∧ ceiling x%9=2*x%9 ∧ (9≤ x → ceiling (x-9)≤ ceiling x) := by
  have h := List.all_eq_true.mp shapeAll (x/500) (List.mem_range.mpr (by omega))
  have g := List.all_eq_true.mp h (x%500) (List.mem_range.mpr (by omega))
  rw [Nat.div_add_mod] at g
  simp only [shape,Bool.and_eq_true,decide_eq_true_eq] at g
  rw [digEq x (by omega)]
  exact ⟨g.1.1,g.1.2,g.2⟩

theorem ceilingPhase {x : Nat} (hx : x<10000) : ceiling x%9=2*x%9 :=
  (shapeSpec hx).2.1

theorem majorant {x y : Nat} (le : x≤ y) (lim : y<10000) (eq : x%9= y%9) :
    x+D.s x≤ ceiling y := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases e : x= y
    · subst y;exact (shapeSpec lim).1
    exact Nat.le_trans (ih (y-9) (by omega) (by omega) (by omega) (by omega))
      ((shapeSpec lim).2.2 (by omega))

/-- Partial words charge the entering half-step. Full words resume
    at the last bin with the current credit. -/
structure DataOK : Prop where
  starts : ∀ n<100, startCheck n= true
  blocks : ∀ j<416, fullCheck j= true

/-- Both kinds of word use the envelope of a fixed residue class. -/
def Account (b n x p : Nat) :=
  goal≤ p ∨ ∃ y u, x≤ y ∧ y<10000 ∧ x%9= y%9 ∧ u≤ p ∧ run b n y u= true

variable {b n x y p q j : Nat}

private theorem orderCheck :
    (List.range 416).all (fun t => decide (credit t≤ credit (t+1)) &&
      decide (credit t< goal → top t<10000))= true := by decide +kernel

theorem scheduleSpec (hj : j<416) :
    credit j≤ credit (j+1) ∧ (credit j< goal → top j<10000) := by
  have g := List.all_eq_true.mp orderCheck j (List.mem_range.mpr hj)
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using g

theorem creditMono (le : x≤ y) (hi : y≤416) : credit x≤ credit y := by
  induction y with
  | zero => rw [show x=0 by omega]
  | succ y ih =>
    by_cases eq : x= y+1
    · rw [eq]
    exact Nat.le_trans (ih (by omega) (by omega)) (scheduleSpec hi).1

theorem feeMono (le : x≤ y) (hi : y<10000) : fee x≤ fee y := by
  unfold fee
  exact creditMono (by omega) (by omega)

theorem freeEntry (hx : x≤36) : fee x=0 := by
  have z : fee 36=0 := by decide +kernel
  have := feeMono hx (by decide)
  omega

theorem top_step (j : Nat) : top j ≤ top (j+1) := by unfold top; omega

theorem activeBin (hx : x<10000) (low : fee x< goal) :
    ∃ j, j<416 ∧ credit j= fee x ∧ credit j≠credit (j+1) ∧
      x≤ top j ∧ top j<10000 := by
  have last : credit 416= goal := by decide +kernel
  suffices walk : ∀ n j, j+n=416 → credit j= fee x → x≤ top j →
      ∃ t, t<416 ∧ credit t= fee x ∧ credit t≠credit (t+1) ∧
        x≤ top t ∧ top t<10000 from
    walk (416-x/24) (x/24) (by omega) rfl (by unfold top;omega)
  intro n
  induction n with
  | zero =>
    intro j lim e _
    rw [show j=416 by omega,last] at e
    omega
  | succ n ih =>
    intro j lim e fit
    by_cases g : credit j= credit (j+1)
    · exact ih (j+1) (by omega) (g.symm.trans e) (Nat.le_trans fit (top_step j))
    exact ⟨j,by omega,e,g,fit,(scheduleSpec (by omega : j<416)).2 (by omega)⟩

theorem finish (g : Account b 0 x p) : goal≤ p ∨ fee x≤ p := by
  rcases g with h|⟨z,u,le,lim,_,price,check⟩
  · exact .inl h
  rw [run,decide_eq_true_eq] at check
  exact .inr (Nat.le_trans (feeMono le lim) (Nat.le_trans check price))

theorem fullWord (data : DataOK) (hb : b<104) (small : x<10000)
    (mem : q∈phases) (eq : (x+b+q)%9=0) (low : fee x< goal) :
    Account b 100 x (fee x) := by
  obtain ⟨j,hj,e,ne,above,lim⟩ := activeBin small low
  have g := data.blocks j hj
  rw [fullCheck,Bool.or_eq_true,beq_iff_eq] at g
  have t := g.resolve_left ne
  simp only [List.all_eq_true,List.mem_range] at t
  have bound : round (top j) b q 100≤ top j := Nat.sub_le _ _
  exact .inr ⟨_,_,by unfold round;omega,Nat.lt_of_le_of_lt bound lim,
    by unfold round;omega,Nat.le_of_eq e,t b hb q mem⟩

theorem starting (data : DataOK) (len : n<100) (hb : b<104) (lo : x≤19+index b n)
    (mem : q∈phases) (eq : (x+b+q+8*(100-n))%9=0) (cheap : index b n<104) :
    Account b n x (half (index b n)) := by
  have g := data.starts n len
  rw [startCheck,List.all_eq_true] at g
  have t := g b (List.mem_range.mpr hb)
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at t
  have h := t.resolve_left (by omega)
  have bound : round (19+index b n) b q n≤19+index b n := Nat.sub_le _ _
  exact .inr ⟨_,_,by unfold round;omega,by omega,by unfold round;omega,
    Nat.le_refl _,h q mem⟩

theorem advance (g : Account b (n+1) x p)
    (bound : y+53≤ x+D.s x+index b n)
    (phase : (y+53)%9=(2*x+index b n)%9) :
    goal≤ p+half (index b n) ∨
    (y<10000 ∧ Account b n y (p+2*half (index b n))) := by
  rcases g with paid|⟨z,u,le,lim,eq,price,test⟩
  · exact .inl (by omega)
  have high := majorant le lim eq
  let v := ceiling z+index b n
  have lo : y+53≤ v := by unfold v;omega
  by_cases done : goal≤ u
  · exact .inl (by omega)
  rw [run,if_neg done] at test
  change (if v<53 then true else if 10053≤ v then decide (goal≤ u+half (index b n))
    else run b n (v-53) (u+2*half (index b n)))= true at test
  rw [if_neg (by omega : ¬v<53)] at test
  by_cases overflow : 10053≤ v
  · rw [if_pos overflow,decide_eq_true_eq] at test
    exact .inl (by omega)
  rw [if_neg overflow] at test
  refine .inr ⟨by omega,.inr ⟨v-53,_,by omega,by omega,?_,?_,test⟩⟩
  · have residue := ceilingPhase lim
    unfold v at *;omega
  omega

end Classification.Decimal.Cell
end

-- Live
section
namespace Classification.Decimal.Cell
open Envelope

/-- b is the effective coefficient for the whole 100-word, biased by 35. -/
def Match (c A i b : Nat) := 35+c+D.s A= D.s (i/100)+b ∧ b<104

/-- At a word boundary we know the bin price. Within a word we
    retain the upper trajectory. Extreme coefficients need no table. -/
def Live (c A i x U p : Nat) :=
  goal*U≤ p ∨
  (35+c+D.s A< D.s (i/100) ∧ fee x*U≤ p) ∨
  D.s (i/100)+104≤35+c+D.s A ∨
  ∃ b u, Match c A i b ∧ u*U≤ p ∧ Account b (100-i%100) x u

variable {c A b i x U p : Nat}

theorem alignedIndex (time : i%100=0) (g : Match c A i b) :
    (x+b+phase c 0 i (10000*A+x))%9=0 := by
  have h := g.1
  have := residue A
  have := residue (i/100)
  unfold phase;omega

theorem restartWord (data : DataOK) (hx : x<10000) (time : i%100=0)
    (tag : Tagged c 0 i (10000*A+x)) (creditPaid : fee x*U≤ p) :
    Live c A i x U p := by
  by_cases paid : goal≤ fee x
  · exact .inl (Nat.le_trans (Nat.mul_le_mul_right U paid) creditPaid)
  by_cases low : 35+c+D.s A< D.s (i/100)
  · exact .inr (.inl ⟨low,creditPaid⟩)
  by_cases high : D.s (i/100)+104≤35+c+D.s A
  · exact .inr (.inr (.inl high))
  let b := 35+c+D.s A-D.s (i/100)
  have g : Match c A i b := by unfold Match b;omega
  refine .inr (.inr (.inr ⟨b,fee x,g,creditPaid,?_⟩))
  rw [time,Nat.sub_zero]
  exact fullWord data g.2 hx (Envelope.phases tag) (alignedIndex time g) (by omega)

theorem changeWord (data : DataOK) (hx : x<10000)
    (tag : Tagged c 0 (i+1) (10000*A+x))
    (matchB : Match c A i b) {u : Nat} (limit : u*U≤ p)
    (current : Account b (99-i%100) x u) :
    Live c A (i+1) x U p := by
  by_cases last : i%100=99
  · rw [last,Nat.sub_self] at current
    rcases finish current with high|low
    · exact .inl (Nat.le_trans (Nat.mul_le_mul_right U high) limit)
    exact restartWord data hx (by omega) tag (Nat.le_trans (Nat.mul_le_mul_right U low) limit)
  have eq : Match c A (i+1) b := by
    unfold Match;rw [show (i+1)/100= i/100 by omega];exact matchB
  refine .inr (.inr (.inr ⟨b,u,eq,limit,?_⟩))
  rw [show 100-(i+1)%100=99-i%100 by omega]
  exact current

theorem costIndex (g : Match c A i b) :
    index b (99-i%100)<122 ∧ D.s A+c+53= D.s i+index b (99-i%100) := by
  have f : D.s i= D.s (i/100)+D.s (i%100) := D.splitDigit i 2
  have l : D.s (99-i%100)+D.s (i%100)=18 := D.complement 2 _ (by change _<100;omega)
  rw [Ascend.digit (x:=99-i%100) (by omega),Ascend.sum] at l
  unfold Match at g
  unfold index;omega

end Classification.Decimal.Cell
end

-- Rate
section
namespace Classification.Decimal.Cell

def price (h s : Nat) := 7^s*8^(9*h-s)
def wt (h x : Nat) := price h (D.s x)

def unit (h c A : Nat) := 8^(5-c)*wt h A
def clk (h c i : Nat) := 7^(5-c)*wt h i

variable {h i A k u v p l c : Nat}

theorem exchange (hu : u≤9*h) (hv : v≤9*h) (eq : u+p= v+k) :
    price h u*(7^p*8^k)= price h v*(7^k*8^p) := by
  have id (x y z : Nat) :
      price h x*(7^y*8^z)=7^(x+y)*8^(9*h-x+z) := by
    rw [price,Nat.pow_add,Nat.pow_add]
    simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  rw [id,id,eq,show 9*h-u+k=9*h-v+p by omega]

theorem smaller (le : u≤ v) (hi : v≤9*h) : price h v≤ price h u := by
  have e := exchange hi (Nat.le_trans le hi) (by omega : v+0= u+(v-u))
  simp only [Nat.pow_zero,Nat.one_mul,Nat.mul_one] at e
  have g := Nat.mul_le_mul_left (price h u) (Nat.pow_le_pow_left (by decide : 7≤8) (v-u))
  rw [← e] at g
  exact Nat.le_of_mul_le_mul_right g (Nat.pow_pos (by decide))

theorem ratio (hi : u+l≤9*h) :
    price h (u+l)*8^l= price h u*7^l := by
  have g := exchange hi (show u≤9*h by omega) (show u+l+0= u+l by omega)
  simpa only [Nat.pow_zero,Nat.one_mul,Nat.mul_one] using g

/-- Moving the coefficient from c to five shifts the exponent on the
    clock side by 5-c. -/
private theorem shifted {d : Nat} (hu : u≤9*h) (hv : v≤9*h) (eq : u+p= v+d+k) :
    (8^d*price h u)*(7^p*8^k)=(7^d*price h v)*(7^k*8^p) := by
  have e := exchange hu hv (show u+p= v+(d+k) by omega)
  rw [Nat.pow_add,Nat.pow_add] at e
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] at e ⊢
  exact e

private theorem checkRates : (List.range 122).all (fun k =>
    decide (half k*8^58*7^k≤5000*7^58*8^k) &&
    decide (104≤ k → goal≤ half k))= true := by decide +kernel

theorem costSpec (hk : k<122) :
    half k*8^58*7^k≤5000*7^58*8^k ∧ (104≤ k → goal≤ half k) := by
  have t := List.all_eq_true.mp checkRates k (List.mem_range.mpr hk)
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using t

/-- k represents the effective single-step coefficient plus 53.
    All comparisons use the same integer denominator. -/
theorem charge (hc : c≤5) (hk : k<122) (hi : D.s i≤9*h) (hA : D.s A≤9*h)
    (eq : D.s A+c+53= D.s i+k) : half k*unit h c A≤5000*clk h c i := by
  have step := shifted hA hi (show D.s A+58= D.s i+(5-c)+k by omega)
  have t := (costSpec hk).1
  have g := Nat.mul_le_mul_left (8^(5-c)*price h (D.s A)) t
  rw [Nat.mul_assoc (half k),Nat.mul_left_comm _ (half k),Nat.mul_assoc 5000,
    Nat.mul_left_comm _ 5000,step] at g
  rw [Nat.mul_comm (8^58),← Nat.mul_assoc (half k),← Nat.mul_assoc 5000] at g
  exact Nat.le_of_mul_le_mul_right g
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

theorem ratioBound {M N : Nat} (hi : D.s A≤9*h) (gap : D.s i+(5-c)+l≤ D.s A)
    (test : M*7^l≤ N*8^l) : M*unit h c A≤ N*clk h c i := by
  have g := Nat.mul_le_mul_left M (Nat.mul_le_mul_left (8^(5-c)) (smaller gap hi))
  have r := shifted (Nat.le_trans gap hi) (show D.s i≤9*h by omega)
    (show D.s i+(5-c)+l+0= D.s i+(5-c)+l by omega)
  simp only [Nat.pow_zero,Nat.one_mul,Nat.mul_one] at r
  have t := Nat.mul_le_mul_left (7^(5-c)*price h (D.s i)) test
  apply Nat.le_trans g
  suffices q : M*(8^(5-c)*price h (D.s i+(5-c)+l))*8^l≤ N*(7^(5-c)*price h (D.s i))*8^l from
    Nat.le_of_mul_le_mul_right q (Nat.pow_pos (by decide))
  rw [Nat.mul_assoc M,r,Nat.mul_assoc N]
  rw [Nat.mul_left_comm _ M,Nat.mul_left_comm _ N] at t
  exact t

theorem expensive (hc : c≤5) (hi : D.s A≤9*h) (gap : D.s i+51≤ D.s A+c) :
    goal*unit h c A≤5000*clk h c i :=
  ratioBound hi (show D.s i+(5-c)+46≤ D.s A by omega) (by decide +kernel)

theorem skipRate (hc : c≤5) (hi : D.s A≤9*h) (gap : D.s i+192+10*l≤ D.s A) :
    2^l*(goal*unit h c A)≤2*clk h c i := by
  rw [← Nat.mul_assoc]
  apply ratioBound hi (show D.s i+(5-c)+(187+10*l)≤ D.s A by omega)
  have step := Nat.pow_le_pow_left (by decide : 2*7^10≤8^10) l
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at step
  have g := Nat.mul_le_mul (show goal*7^187≤2*8^187 by decide +kernel) step
  rw [Nat.pow_add,Nat.pow_add]
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] at g ⊢
  exact g

end Classification.Decimal.Cell
end

-- Step
section
namespace Classification.Decimal.Cell
open Envelope
variable {c A h i x y p : Nat}

theorem through (data : DataOK) (hc : c≤5) (hi : D.s i≤9*h) (hA : D.s A≤9*h)
    (live : Live c A i x (unit h c A) p) (hx : x<10000)
    (step : y+D.s i≤ x+D.s x+D.s A+c)
    (res : (y+D.s i)%9=(2*x+D.s A+c)%9)
    (tag : Tagged c 0 (i+1) (10000*A+y)) :
    goal*unit h c A≤ p+5000*clk h c i ∨
      (y<10000 ∧ Live c A (i+1) y (unit h c A) (p+10000*clk h c i)) := by
  have split : D.s i= D.s (i/100)+D.s (i%100) := D.splitDigit i 2
  rcases live with paid|⟨low,lim⟩|high|⟨b,u,g,limit,current⟩
  · exact .inl (by omega)
  · have : D.s x≤36 := D.lowDigits 4 _ hx
    have le : y≤ x := by omega
    have small := Nat.lt_of_le_of_lt le hx
    have bound := Nat.le_trans (Nat.mul_le_mul_right (unit h c A) (feeMono le hx)) lim
    refine .inr ⟨small,?_⟩
    by_cases e : (i+1)%100=0
    · exact restartWord data small e tag (by omega)
    exact .inr (.inl ⟨by rw [show (i+1)/100= i/100 by omega];exact low,by omega⟩)
  · have : D.s (i%100)≤18 := D.lowDigits 2 _ (by change _<100;omega)
    have enough := expensive hc hA (by omega : D.s i+51≤ D.s A+c)
    exact .inl (by omega)
  have k := costIndex g
  have cost := charge hc k.1 hi hA k.2
  rw [show 100-i%100=99-i%100+1 by omega] at current
  have price : (y+53)%9=(2*x+index b (99-i%100))%9 := by omega
  rcases advance current (y:= y) (by omega) price with done|⟨small,next⟩
  · have := Nat.mul_le_mul_right (unit h c A) done
    rw [Nat.add_mul] at this
    exact .inl (by omega)
  refine .inr ⟨small,changeWord data small tag g ?_ next⟩
  rw [Nat.add_mul,Nat.mul_assoc 2];omega

theorem offset (step : y+D.s i≤ x+D.s x+c)
    (ph : phase c 0 (i+1) y=2*phase c 0 i x%9)
    (low : 10000*A≤ x) (lim : x<10000*(A+1)) (out : 10000*A≤ y) :
    (y-10000*A)+D.s i≤(x-10000*A)+D.s (x-10000*A)+D.s A+c ∧
    (y-10000*A+D.s i)%9=(2*(x-10000*A)+D.s A+c)%9 := by
  have d : D.s (A*10000+(x-10000*A))= D.s A+D.s (x-10000*A) :=
    D.prefixSum A 4 _ (by change _<10000;omega)
  rw [Nat.mul_comm A 10000,Nat.add_sub_of_le low] at d
  have := residue A
  have := residue i
  unfold phase at ph
  omega

/-- The incoming half-price also applies to an entry at the end of a word. -/
theorem entrance (data : DataOK) (hc : c≤5) (hi : D.s i≤9*h) (hA : D.s A≤9*h)
    (bound : y+D.s i≤ D.s A+72+c) (small : y<10000)
    (tag : Tagged c 0 (i+1) (10000*A+y)) :
    Live c A (i+1) y (unit h c A) (p+5000*clk h c i) := by
  have split : D.s i= D.s (i/100)+D.s (i%100) := D.splitDigit i 2
  by_cases low : 35+c+D.s A< D.s (i/100)
  · have cost : fee y=0 := freeEntry (by omega)
    by_cases last : (i+1)%100=0
    · exact restartWord data small last tag (by rw [cost,Nat.zero_mul];omega)
    exact .inr (.inl ⟨by rw [show (i+1)/100= i/100 by omega];exact low,
      by rw [cost,Nat.zero_mul];omega⟩)
  by_cases high : D.s i+51≤ D.s A+c
  · exact .inl (by have := expensive hc hA high;omega)
  let b := 35+c+D.s A-D.s (i/100)
  have : D.s (i%100)≤18 := D.lowDigits 2 _ (by change _<100;omega)
  have g : Match c A i b := by unfold Match b;omega
  have k := costIndex g
  have rate := charge hc k.1 hi hA k.2
  have e : (y+b+phase c 0 (i+1) (10000*A+y)+8*(100-(99-i%100)))%9=0 := by
    have := residue A
    have := residue (i/100)
    have := g.1
    unfold phase;omega
  apply changeWord data small tag g (u:= half (index b (99-i%100))) (by omega)
  exact starting data (by omega) g.2 (by omega) (Envelope.phases tag) e (by omega)

end Classification.Decimal.Cell
end

-- Weight
section
namespace Classification.Decimal.Cell
open Octal.Cell (total constantScale extendTotal)
open Octal.Grid (span shift spanMono spanMul join contained)

def den : Nat := 8^9
def factor (q : Nat) := 7^q*8^(9-q)
def radixSum := factor 0+factor 1+factor 2+factor 3+factor 4+factor 5+factor 6+factor 7+factor 8+factor 9

def Good (A : Nat) := ∀ x<10000*A, x+D.s x≤10000*A+D.s A+72

open Classical in
noncomputable def mass (h A : Nat) := if Good A then wt h A else 0

variable {k j n x h y p i A : Nat}

theorem goodMass (g : Good A) (h : Nat) : mass h A= wt h A := by
  unfold mass;rw [if_pos g]

theorem most (hx : x<10^k) : wt k x≤ den^k := by
  have g := smaller (Nat.zero_le _) (show D.s x≤9*k from D.lowDigits k x hx)
  simpa only [wt,price,Nat.pow_zero,Nat.one_mul,Nat.sub_zero,den,Nat.pow_mul] using g

theorem weightSplit (hj : j<10) (hx : x<10^k) :
    wt (k+1) (j*10^k+x)= factor j*wt k x := by
  have s : D.s (j*10^k+x)= D.s j+D.s x := D.prefixSum j k _ hx
  have h : D.s x≤9*k := D.lowDigits k _ hx
  unfold wt price factor
  rw [s,D.small j hj,show 9*(k+1)-(j+D.s x)=9-j+(9*k-D.s x) by omega,
    Nat.pow_add,Nat.pow_add]
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem weightLong (n : Nat) (hx : x<10^k) :
    wt (n+k) x= den^n*wt k x := by
  have h : D.s x≤9*k := D.lowDigits k _ hx
  unfold wt price den
  rw [show 9*(n+k)-D.s x=9*n+(9*k-D.s x) by rw [Nat.mul_add];omega,
    Nat.pow_add,← Nat.pow_mul]
  simp only [Nat.mul_comm,Nat.mul_left_comm]

theorem massLong (n : Nat) (hx : x<10^k) :
    mass (n+k) x= den^n*mass k x := by
  unfold mass
  split
  · exact weightLong n hx
  rw [Nat.mul_zero]

theorem totalSplit (hj : j<10) (hn : n≤10^k) :
    total (wt (k+1)) (j*10^k+n)= total (wt (k+1)) (j*10^k)+factor j*total (wt k) n := by
  induction n with
  | zero => simp only [total,Nat.mul_zero,Nat.add_zero]
  | succ n ih =>
    rw [← Nat.add_assoc,total,ih (by omega),weightSplit hj hn,total, Nat.mul_add,Nat.add_assoc]

theorem whole (k : Nat) : total (wt k) (10^k)= radixSum^k := by
  induction k with
  | zero =>
    change total (wt 0) 1=_
    rw [total,total,wt,D.s_zero];decide
  | succ k ih =>
    have g (j : Nat) (hj : j<10) :
        total (wt (k+1)) ((j+1)*10^k)= total (wt (k+1)) (j*10^k)+factor j*radixSum^k := by
      rw [Nat.succ_mul,totalSplit hj (Nat.le_refl _),ih]
    rw [Nat.pow_succ',g 9 (by decide),g 8 (by decide),g 7 (by decide),g 6 (by decide),g 5 (by decide),
      g 4 (by decide),g 3 (by decide),g 2 (by decide),g 1 (by decide),g 0 (by decide),
      Nat.zero_mul,total,Nat.zero_add]
    simp only [← Nat.add_mul]
    exact Nat.pow_succ'.symm

theorem shortTotal (n k : Nat) : total (wt (n+k)) (10^k)= den^n*radixSum^k := by
  rw [← whole k]
  exact constantScale (fun _ h => weightLong n h)

theorem goodTotal (n k : Nat) :
    total (mass (n+k)) (10^k)= den^n*total (mass k) (10^k) :=
  constantScale (fun _ h => massLong n h)

theorem splitPrice (hp : p<10^n) (hx : x<10^k) :
    wt (n+k) (p*10^k+x)= wt n p*wt k x := by
  have e : D.s (p*10^k+x)= D.s p+D.s x := D.prefixSum _ _ _ hx
  have a : D.s p≤9*n := D.lowDigits n _ hp
  have b : D.s x≤9*k := D.lowDigits k _ hx
  unfold wt price
  rw [e,show 9*(n+k)-(D.s p+D.s x)=9*n-D.s p+(9*k-D.s x) by rw [Nat.mul_add];omega,
    Nat.pow_add,Nat.pow_add]
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem weightWord (hp : p<10^n) (hx : x≤10^k) :
    span (wt (n+k)) (p*10^k) (p*10^k+x)= wt n p*total (wt k) x := by
  have e := shift (wt (n+k)) (p*10^k) 0 x
  simp only [Nat.add_zero,span,total,Nat.sub_zero] at e
  unfold span
  rw [e]
  exact constantScale (fun _ t => splitPrice hp (Nat.lt_of_lt_of_le t hx))

theorem weightScale (k : Nat) (hi : i≤10^n) :
    total (wt (n+k)) (i*10^k)= total (wt n) i*radixSum^k := by
  induction i with
  | zero => simp [total]
  | succ i ih =>
    have t := weightWord (k:= k) (show i<10^n from hi) (Nat.le_refl _)
    rw [whole,span] at t
    have := extendTotal (wt (n+k)) (Nat.le_add_right (i*10^k) (10^k))
    rw [Nat.succ_mul,total,Nat.add_mul,← ih (by omega)]
    omega

theorem spanScale (k : Nat) (l : i≤ j) (hi : j≤10^n) :
    span (wt (n+k)) (i*10^k) (j*10^k)= span (wt n) i j*radixSum^k := by
  rw [span,weightScale k (Nat.le_trans l hi),weightScale k hi,← Nat.sub_mul,span]

/-- Inside one copy the old estimate applies verbatim.  Earlier
    copies require only a bound on their digit sums. -/
private theorem prefixGood (hx : x<10^k) (old : Good x)
    (earlier : ∀ z< p*10^(4+k), D.s z≤10000*x+D.s p+72) :
    Good (p*10^k+x) := by
  intro z lt
  have e : D.s (p*10^k+x)= D.s p+D.s x := D.prefixSum p k _ hx
  have origin : 10000*(p*10^k+x)= p*10^(4+k)+10000*x := by
    rw [Nat.mul_add,Nat.pow_add,Nat.mul_left_comm 10000 p]
  rw [e,origin]
  rw [origin] at lt
  by_cases before : z< p*10^(4+k)
  · have := earlier z before
    omega
  let u := z-p*10^(4+k)
  have a : u<10000*x := by unfold u;omega
  have h : u<10^(4+k) := by rw [Nat.pow_add];change u<10000*10^k;omega
  have t : D.s (p*10^(4+k)+u)= D.s p+D.s u := D.prefixSum p (4+k) u h
  have := old _ a
  rw [show z= p*10^(4+k)+u by unfold u;omega,t]
  omega

/-- Even when k=4 and x=0, the leading digit of an earlier copy
    is strictly below j, and its remaining eight digits cost at most 72. -/
theorem preserve (hj : j<10) (hx : x<10^k) (safe : k-4≤ x) (old : Good x) :
    Good (j*10^k+x) := by
  apply prefixGood hx old
  intro z hz
  let q := z/10^(4+k)
  let r := z%10^(4+k)
  have pos : 0<10^(4+k) := D.pow_pos _
  have hq : q< j := (Nat.div_lt_iff_lt_mul pos).mpr hz
  have hr : r<10^(4+k) := Nat.mod_lt _ pos
  have eq : q*10^(4+k)+r= z := by unfold q r;rw [Nat.mul_comm,Nat.div_add_mod]
  have d : D.s (q*10^(4+k)+r)= D.s q+D.s r := D.prefixSum q _ _ hr
  have b : D.s r≤9*(4+k) := D.lowDigits _ _ hr
  rw [← eq,d,D.small q (by change q<10;omega),D.small j hj]
  omega

theorem copyGood (hk : 40≤ k) (hp : p<10^8) (safe : 10^(k-12)≤ x) (lt : x<10^k)
    (g : Good x) : Good (p*10^k+x) := by
  apply prefixGood lt g
  intro z hz
  have b := Nat.mul_le_mul_right (10^(4+k)) (Nat.le_of_lt hp)
  rw [← Nat.pow_add,show 8+(4+k)= k+12 by omega] at b
  have : k-12<10^(k-12) := D.grows _
  have : D.s z≤9*(k+12) := D.lowDigits (k+12) z (by change z<10^(k+12);omega)
  omega

theorem massCopy (hj : j<10) (hx : x<10^k) (safe : k-4≤ x) :
    factor j*mass k x≤ mass (k+1) (j*10^k+x) := by
  by_cases g : Good x
  · rw [goodMass g,goodMass (preserve hj hx safe g),weightSplit hj hx]
  rw [mass,if_neg g,Nat.mul_zero];omega

theorem piece (hj : j<10) (hn : n≤10^k) :
    total (mass (k+1)) (j*10^k)+factor j*total (mass k) n ≤
      total (mass (k+1)) (j*10^k+n)+factor j*(den^k*min n (k-4)) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have past := ih (by omega)
    rw [← Nat.add_assoc (j*10^k) n 1,total,total,Nat.mul_add]
    by_cases safe : k-4≤ n
    · have := massCopy hj (show n<10^k from hn) safe
      rw [Nat.min_eq_right (by omega : k-4≤ n+1)]
      rw [Nat.min_eq_right safe] at past
      omega
    have h : mass k n≤ den^k := by
      unfold mass;split
      · exact most hn
      omega
    have := Nat.mul_le_mul_left (factor j) h
    rw [Nat.min_eq_left (by omega : n+1≤ k-4),Nat.mul_succ,Nat.mul_add]
    rw [Nat.min_eq_left (by omega : n≤ k-4)] at past
    omega

def loss (k : Nat) := den^k*(k-4)

theorem copies (k : Nat) :
    radixSum*total (mass k) (10^k)≤ total (mass (k+1)) (10^(k+1))+radixSum*loss k := by
  have one (j : Nat) (hj : j<10) :
      total (mass (k+1)) (j*10^k)+factor j*total (mass k) (10^k)≤
        total (mass (k+1)) ((j+1)*10^k)+factor j*loss k := by
    have g := piece hj (Nat.le_refl (10^k))
    have grow : k<10^k := D.grows k
    rw [Nat.min_eq_right (by omega : k-4≤10^k)] at g
    rw [Nat.succ_mul];exact g
  have first := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (one 0 (by decide)) (one 1 (by decide)))
    (Nat.add_le_add (one 2 (by decide)) (one 3 (by decide))))
    (Nat.add_le_add (Nat.add_le_add (one 4 (by decide)) (one 5 (by decide)))
      (Nat.add_le_add (one 6 (by decide)) (one 7 (by decide))))
  have sum := Nat.add_le_add first (Nat.add_le_add (one 8 (by decide)) (one 9 (by decide)))
  simp only [Nat.zero_mul,total,Nat.reduceAdd] at sum
  rw [show 10^(k+1)=10*10^k from Nat.pow_succ']
  unfold radixSum
  simp only [Nat.add_mul]
  omega

def margin (k : Nat) := den^k*(2*k-7)

theorem baseMass : radixSum^4≤ total (mass 4) (10^4) := by
  rw [← whole 4]
  apply Octal.Cell.mono
  intro x lt
  have g : Good x := by
    intro z hz
    have : D.s z≤72 := D.lowDigits 8 z (by change z<10^8;omega)
    omega
  rw [goodMass g]

theorem marginStep {k : Nat} (hk : 4≤ k) :
    margin (k+1)+radixSum*loss k≤ radixSum*margin k := by
  unfold margin loss
  rw [Nat.pow_succ, Nat.mul_assoc (den^k),Nat.mul_left_comm radixSum,
    Nat.mul_left_comm radixSum]
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  have grow : 4*den≤ radixSum := by decide +kernel
  have g := Nat.mul_le_mul_right (k-3) grow
  rw [Nat.mul_assoc 4] at g
  have h := Nat.mul_le_mul_left den (show 2*(k+1)-7≤4*(k-3) by omega)
  rw [Nat.mul_left_comm den 4] at h
  have top := Nat.le_trans h g
  rw [show 2*k-7= k-3+(k-4) by omega,Nat.mul_add radixSum]
  exact Nat.add_le_add_right top _

theorem initialStep {k : Nat} (eq : k=4) :
    999*radixSum^k+1000*margin k≤1000*total (mass k) (10^k) := by
  rw [eq]
  have numeric : 999*radixSum^4+1000*margin 4≤1000*radixSum^4 := by decide +kernel
  exact Nat.le_trans numeric (Nat.mul_le_mul_left 1000 baseMass)

theorem withMargin {k : Nat} (hk : 4≤ k) :
    999*radixSum^k+1000*margin k≤1000*total (mass k) (10^k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : k=3
    · exact initialStep (by omega : k.succ=4)
    have h := Nat.mul_le_mul_left radixSum (ih (by omega))
    rw [Nat.mul_add,Nat.mul_left_comm radixSum 999,Nat.mul_left_comm radixSum 1000,
      Nat.mul_left_comm radixSum 1000 (total _ _)] at h
    have := marginStep (by omega : 4≤ k)
    have := copies k
    rw [show radixSum^k.succ= radixSum*radixSum^k from Nat.pow_succ']
    omega

theorem lower {k : Nat} (hk : 4≤ k) :
    999*radixSum^k≤1000*total (mass k) (10^k) :=
  Nat.le_trans (Nat.le_add_right _ _) (withMargin hk)

theorem goodBound {k : Nat} (hk : 4≤ k) (n : Nat) :
    999*(den^n*radixSum^k)≤1000*total (mass (n+k)) (10^k) := by
  have g := Nat.mul_le_mul_left (den^n) (lower hk)
  rw [goodTotal,Nat.mul_left_comm 999,Nat.mul_left_comm 1000]
  exact g

theorem keep (hk : 40≤ k) :
    998*radixSum^k≤1000*span (mass k) (10^(k-12)) (10^k) := by
  have base := lower (show 4≤ k by omega)
  have lim : total (mass k) (10^(k-12))≤ total (wt k) (10^(k-12)) := by
    apply Octal.Cell.mono
    intro t _
    unfold mass;split <;> omega
  have e := shortTotal 12 (k-12)
  rw [Nat.add_sub_of_le (show 12≤ k by omega)] at e
  have extra := Nat.mul_le_mul_right (radixSum^(k-12))
    (show 1000*den^12≤ radixSum^12 by decide +kernel)
  rw [Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le (show 12≤ k by omega)] at extra
  unfold span;omega

theorem each (hk : 40≤ k) (hn : n≤8) (hp : p<10^n) :
    998*radixSum^k*wt n p≤1000*span (mass (n+k)) (p*10^k+10^(k-12)) ((p+1)*10^k) := by
  have le := Nat.mul_le_mul_left (wt n p) (keep hk)
  rw [Nat.mul_comm (wt n p),Nat.mul_left_comm _ 1000] at le
  rw [Nat.succ_mul p,shift]
  apply Nat.le_trans le
  apply Nat.mul_le_mul_left
  rw [← spanMul]
  apply spanMono
  intro t low high
  by_cases g : Good t
  · rw [goodMass g,goodMass (copyGood hk (Nat.lt_of_lt_of_le hp (D.pow_mono hn)) low high g),splitPrice hp high]
  rw [mass,if_neg g,Nat.mul_zero];omega

theorem range (hk : 40≤ k) (hn : n≤8) (lt : x< y) (lim : y≤10^n) :
    998*radixSum^k*span (wt n) x y≤
      1000*span (mass (n+k)) (x*10^k+10^(k-12)) (y*10^k) := by
  induction y with
  | zero => omega
  | succ y ih =>
    have step := each hk hn (show y<10^n from lim)
    have e : span (wt n) y (y+1)= wt n y := by rw [span,total];omega
    by_cases last : x= y
    · subst x;rw [e];exact step
    have t := ih (by omega) (by omega)
    have a := Nat.mul_le_mul_right (10^k) (show x+1≤ y by omega)
    rw [Nat.succ_mul x] at a
    have s : 10^(k-12)≤10^k := D.pow_mono (Nat.sub_le _ _)
    have u : y*10^k≤(y+1)*10^k := Nat.mul_le_mul_right _ (Nat.le_succ _)
    rw [join _ (show x≤ y by omega) (Nat.le_succ _),e,Nat.mul_add,
      join (mass (n+k)) (show x*10^k+10^(k-12)≤ y*10^k by omega) u,Nat.mul_add]
    exact Nat.add_le_add t (Nat.le_trans step (Nat.mul_le_mul_left _
      (contained _ (Nat.le_add_right _ _) (Nat.le_refl _))))

/-- Exact evaluation by decimal digits avoids reducing a sum
    with tens of thousands of summands in each numerical test. -/
def quick : Nat → Nat → Nat
  | 0,n => if n=0 then 0 else 1
  | k+1,n =>
    let d := n/10^k
    total factor d*radixSum^k + factor d*quick k (n%10^k)

theorem quickCorrect (hi : x≤10^k) : quick k x= total (wt k) x := by
  induction k generalizing x with
  | zero =>
    rcases (show x=0 ∨ x=1 by omega) with rfl|rfl
    · rfl
    exact (whole 0).symm
  | succ k ih =>
    let d := x/10^k
    let r := x%10^k
    have pos : 0<10^k := D.pow_pos _
    have lim : r<10^k := Nat.mod_lt _ pos
    have e : d*10^k+r= x := by unfold d r;rw [Nat.mul_comm,Nat.div_add_mod]
    have small : d≤10 := by
      by_cases lt : d≤10
      · exact lt
      have b := Nat.mul_le_mul_right (10^k) (show 11≤ d by omega)
      rw [Nat.pow_succ] at hi
      omega
    have part (t : Nat) (h : t≤10) :
        total (wt (k+1)) (t*10^k)= total factor t*radixSum^k := by
      induction t with
      | zero => simp [total]
      | succ t it =>
        rw [Nat.succ_mul,totalSplit h (Nat.le_refl _),it (by omega),whole,
          total,Nat.add_mul]
    rw [quick]
    change total factor d*_+factor d*quick k r=_
    rw [ih (Nat.le_of_lt lim)]
    by_cases lt : d<10
    · conv => rhs;arg 2;rw [← e]
      rw [totalSplit lt (Nat.le_of_lt lim),part d small]
    have z : r=0 := by
      have := (show x≤10*10^k by rw [← Nat.pow_succ'];exact hi)
      rw [show d=10 by omega] at e;omega
    rw [z,Nat.add_zero] at e
    rw [z,total,Nat.mul_zero,Nat.add_zero,← part d small,e]

end Classification.Decimal.Cell
end

-- State
section
namespace Classification.Decimal.Cell
def side (h c i x A : Nat) := if x/10000= A then 5000*clk h c i else 0

noncomputable def skip (h c _i x y A : Nat) :=
  if x<10000*A ∧ 10000*(A+1)≤ y then goal*(8^(5-c)*mass h A) else 0

/-- The cell is either not yet reached, already paid, or currently
    being traversed with the required local budget. -/
def State (h c A i x p : Nat) :=
  x<10000*A ∨ goal*unit h c A≤ p ∨
    (x<10000*(A+1) ∧ Live c A i (x-10000*A) (unit h c A) p)

variable {c h A b i x y p : Nat}

theorem growLive (g : Live c A i x b p) (le : p≤ y) : Live c A i x b y := by
  rcases g with done|⟨low,fee⟩|high|⟨v,u,h,t,r⟩
  · exact .inl (by omega)
  · exact .inr (.inl ⟨low,by omega⟩)
  · exact .inr (.inr (.inl high))
  exact .inr (.inr (.inr ⟨v,u,h,by omega,r⟩))

theorem sideEq (h c i : Nat) (loc : x/10000= A) : side h c i x A=5000*clk h c i := by
  rw [side,if_pos loc]

theorem update (data : DataOK) (hc : c≤5) (g : Good A)
    (hi : D.s i≤9*h) (hA : D.s A≤9*h)
    (old : State h c A i x p)
    (t : y+D.s i≤ x+D.s x+c)
    (q : Envelope.phase c 0 (i+1) y=2*Envelope.phase c 0 i x%9)
    (tag : Envelope.Tagged c 0 (i+1) y) :
    State h c A (i+1) y (p+side h c i x A+side h c i y A+skip h c i x y A) := by
  by_cases left : y<10000*A
  · exact .inl left
  right
  by_cases entry : x<10000*A
  · by_cases overflow : 10000*(A+1)≤ y
    · left;rw [skip,if_pos ⟨entry,overflow⟩,goodMass g,← unit];omega
    rw [sideEq h c i (by omega : y/10000= A)]
    have := g x entry
    have valid : Envelope.Tagged c 0 (i+1) (10000*A+(y-10000*A)) := by
      rw [Nat.add_sub_of_le (Nat.le_of_not_lt left)];exact tag
    refine .inr ⟨by omega,growLive (entrance data hc hi hA (p:= p) (by omega) (by omega) valid) (by omega)⟩
  rcases old with l|done|⟨small,live⟩
  · omega
  · exact .inl (by omega)
  rw [sideEq h c i (by omega : x/10000= A)]
  obtain ⟨s,e⟩ := offset t q (Nat.le_of_not_lt entry) small (Nat.le_of_not_lt left)
  have tr : Envelope.Tagged c 0 (i+1) (10000*A+(y-10000*A)) := by
    rw [Nat.add_sub_of_le (Nat.le_of_not_lt left)]
    exact tag
  rcases through data hc hi hA live (by omega) s e tr with paid|⟨lim,next⟩
  · exact .inl (by omega)
  rw [sideEq h c i (by omega : y/10000= A)]
  exact .inr ⟨by omega,growLive next (by omega)⟩

end Classification.Decimal.Cell
end

-- Passage
section
namespace Classification.Decimal.Cell
open Octal.Grid Envelope
open Octal.Cell (total)
variable {c h i j k x y M N n : Nat}

theorem sumSide (h c i x n : Nat) : total (side h c i x) n≤5000*clk h c i := by
  induction n with
  | zero => simp only [total];omega
  | succ n ih =>
    rw [total,side]
    split
    next eq =>
      have t : total (side h c i x) n= total (side h c i x) 0 := by
        apply Octal.Cell.truncate (Nat.zero_le _)
        intro t _ ht
        rw [side,if_neg (by omega)]
      rw [t,total];omega
    omega

theorem allSkip (hc : c≤5) (lim : n≤10^h)
    (step : y+D.s i≤ x+D.s x+c) (gap : 10000*(n+k)≤ y) :
    2^k*total (skip h c i x y) n≤4*clk h c i := by
  induction n generalizing k with
  | zero => rw [total,Nat.mul_zero];omega
  | succ n ih =>
    have prev := ih (k:= k+1) (by omega) (by omega)
    rw [Nat.pow_succ',Nat.mul_assoc] at prev
    have extra : 2^k*skip h c i x y n≤2*clk h c i := by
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

theorem sumSkip (hc : c≤5) (lim : n≤10^h)
    (step : y+D.s i≤ x+D.s x+c) :
    total (skip h c i x y) n≤4*clk h c i := by
  let k := min n (y/10000)
  have z : ∀ t, k≤ t → t< n → skip h c i x y t=0 := by
    intro t l u
    rw [skip,if_neg (by unfold k at *;omega)]
  rw [Octal.Cell.truncate (Nat.min_le_left _ _) z]
  have g := allSkip (h:= h) (n:= k) (k:=0) hc (by unfold k;omega) step (by unfold k;omega)
  rwa [Nat.pow_zero,Nat.one_mul] at g

theorem ledger (data : DataOK) (hc : c≤5) (lim : N≤10^h)
    (small : x<10000*M) (time : j≤10^h)
    (tag : Tagged c 0 i x) (path : Track c 0 i x j y) :
    ∃ f : Nat → Nat, total f N≤10004*span (clk h c) i j ∧
      ∀ A, M≤ A → A< N → Good A → State h c A j y (f A) := by
  induction path with
  | start =>
    have z (t : Nat) : total (fun _ => 0) t=0 := by induction t <;> simp_all only [total,Nat.add_zero]
    refine ⟨fun _ => 0,by rw [z];omega,fun A l _ _ => .inl (by omega)⟩
  | @step t v w past step phase ih =>
    obtain ⟨f,b,g⟩ := ih (by omega)
    let next := fun A => f A+side h c t v A+side h c t w A+skip h c t v w A
    refine ⟨next,?_,?_⟩
    · have := sumSide h c t v N
      have := sumSide h c t w N
      have := sumSkip hc lim (show w+D.s t≤ v+D.s v+c from step)
      unfold next
      rw [Octal.Cell.add,Octal.Cell.add,Octal.Cell.add,join _ past.time (Nat.le_succ _)]
      rw [show span (clk h c) t (t+1)= clk h c t by rw [span,total];omega]
      omega
    intro A lo lt good
    exact update data hc good (D.lowDigits h t time) (D.lowDigits h A (by change A<10^h;omega))
      (g A lo lt good) step phase ((Track.step past step phase).tagged tag)

/-- Only the steps from i to j pay for the cells from M to N.
    Both ends are allowed to lie strictly inside the ambient word. -/
theorem passage (data : DataOK) (hc : c≤5) (lim : N≤10^h)
    (small : x<10000*M) (time : j≤10^h) (top : 10000*N≤ y)
    (tag : Tagged c 0 i x) (path : Track c 0 i x j y) :
    goal*8^(5-c)*span (mass h) M N≤10004*7^(5-c)*span (wt h) i j := by
  obtain ⟨f,b,g⟩ := ledger data hc lim small time tag path
  have e : span (clk h c) i j=7^(5-c)*span (wt h) i j := spanMul _ _ _ _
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
end

-- Budget
section
namespace Classification.Decimal.Cell
open Octal.Grid
open Octal.Cell (total)

/-- Split off the four clock digits and charge the omitted initial
    interval at its full weight. Both costs scale by the same power
    of the digit weight sum as the lower bound for the good cells. -/
private theorem budgetCore {k a b : Nat} (hk : 4≤ k)
    (test : 1000*(10004*a*(quick 4 1010*radixSum^2))+goal*b*(1000*den^6) <
      goal*b*(999*(den^4*radixSum^2))) :
    10004*a*total (wt (4+k)) (101*10^(k+1)) <
      goal*b*span (mass (4+k)) (10^(k-2)) (10^k) := by
  have clock : total (wt (4+k)) (101*10^(k+1))= quick 4 1010*radixSum^k := by
    rw [Nat.pow_succ',← Nat.mul_assoc,weightScale k (by decide),quickCorrect (by decide)]
  have lost : total (mass (4+k)) (10^(k-2))≤ den^6*radixSum^(k-2) := by
    rw [← shortTotal,show 6+(k-2)=4+k by omega]
    apply Octal.Cell.mono
    intro i _
    unfold mass
    split <;> omega
  have scale := Nat.mul_lt_mul_of_pos_right test
    (show 0< radixSum^(k-2) from Nat.pow_pos (by decide))
  rw [Nat.add_mul] at scale
  simp only [Nat.mul_assoc _ _ (radixSum^(k-2)),← Nat.pow_add,
    Nat.add_sub_of_le (show 2≤ k by omega)] at scale
  have upper := Nat.mul_le_mul_left (goal*b) (Nat.mul_le_mul_left 1000 lost)
  have lower := Nat.mul_le_mul_left (goal*b) (goodBound hk 4)
  rw [Nat.mul_left_comm (goal*b) 1000] at lower
  rw [Nat.mul_left_comm (goal*b) 1000 (total _ _)] at upper
  rw [clock,span,Nat.mul_sub]
  omega

theorem budget {k : Nat} (hk : 4≤ k) :
    10004*7^3*total (wt (4+k)) (101*10^(k+1)) <
      goal*8^3*span (mass (4+k)) (10^(k-2)) (10^k) :=
  budgetCore hk (by decide +kernel)

theorem budget3 {k : Nat} (hk : 4≤ k) :
    10004*7^2*total (wt (4+k)) (101*10^(k+1)) <
      goal*8^2*span (mass (4+k)) (10^(k-2)) (10^k) :=
  budgetCore hk (by decide +kernel)

theorem budget4 {k : Nat} (hk : 4≤ k) :
    10004*7*total (wt (4+k)) (101*10^(k+1)) <
      goal*8*span (mass (4+k)) (10^(k-2)) (10^k) :=
  budgetCore hk (by decide +kernel)

end Classification.Decimal.Cell
end

-- Delay
section
namespace Classification.Decimal.Cell
open Envelope Octal.Grid
open Octal.Cell (total extendTotal)

theorem delayCore {k c : Nat} (data : DataOK) (hk : 4≤ k) (hc : c≤5)
    (test : 10004*7^(5-c)*total (wt (4+k)) (101*10^(k+1)) <
      goal*8^(5-c)*span (mass (4+k)) (10^(k-2)) (10^k)) :
    Delay c 0 (10^(k+1)) (10^(4+k)) (101*10^(k+1)) := by
  intro i j x y time low tag path
  have size : 10^k≤10^(4+k) := D.pow_mono (by omega : k≤4+k)
  have big : 10000*10^k=10^(4+k) := by rw [Nat.pow_add]
  have gap : 10^(k+1)<10000*10^(k-2) := by
    change _<10^4*10^(k-2)
    rw [← Nat.pow_add]
    exact D.powStrict (by omega : k+1<4+(k-2))
  have lim : j≤10^(4+k) := by rw [Nat.pow_succ'] at time;omega
  by_cases top : 10^(4+k)≤ y
  · have g := passage data hc size (Nat.lt_of_le_of_lt low gap) lim
      (by rw [big];exact top : 10000*10^k≤ y) tag path
    have cost := Nat.le_trans (spanTotal (wt (4+k)) i j) (extendTotal _ time)
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans g (Nat.mul_le_mul_left _ cost)) test)
  omega

theorem delay {m c : Nat} (data : DataOK) (hm : 8≤ m) (hc : 2≤ c ∧ c≤4) :
    Delay c 0 (10^(m-3)) (10^m) (101*10^(m-3)) := by
  have t : 4≤ m-4 := by omega
  have g : Delay c 0 (10^(m-4+1)) (10^(4+(m-4))) (101*10^(m-4+1)) := by
    apply delayCore data t (by omega)
    rcases (show c=2 ∨ c=3 ∨ c=4 by omega) with rfl|rfl|rfl
    · exact budget t
    · exact budget3 t
    · exact budget4 t
  rw [Nat.add_sub_of_le (by omega : 4≤ m),show m-4+1= m-3 by omega] at g
  exact g

end Classification.Decimal.Cell
end

-- Upper trajectory
section
namespace Classification.Decimal.Cell

/-- Two upper hulls of the one-step update, in the ordinary order
    and on each of the three residue classes. Entries encode H(x)-x. -/
private def plain : Nat := 0x9238a181f7e08628e28607de79f8218a181f79d75e7e08607de75c71d79f81f79d71b6dc75e7de75c6da69b71d79d71b69965a6dc75c6da65861969b71b6996175d865a6da6dc75e7e08628e28607de79f8218a181f79d75e7e08607de75c71d79f81f79d71b6dc75e7de75c6da69b71d79d71b69965a6dc75c6da65861969b71b6996175d865a6da6585d659761969969b71d79f8218a181f79d75e7e08607de75c71d79f81f79d71b6dc75e7de75c6da69b71d79d71b69965a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d865865a6dc75e7e08607de75c71d79f81f79d71b6dc75e7de75c6da69b71d79d71b69965a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d86585d655451559761761969b71d79f81f79d71b6dc75e7de75c6da69b71d79d71b69965a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65d865a6dc75e7de75c6da69b71d79d71b69965a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d249351559559761969b71d79d71b69965a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45545565d865a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351351559761969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24d45565d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24524d45565d865a6dc75e7e08628e28607de79f8218a181f79d75e7e08607de75c71d79f81f79d71b6dc75e7de75c6da69b71d79d71b69965a6dc75c6da65861969b71b6996175d865a6da6585d659761969969b71d79f8218a181f79d75e7e08607de75c71d79f81f79d71b6dc75e7de75c6da69b71d79d71b69965a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d865865a6dc75e7e08607de75c71d79f81f79d71b6dc75e7de75c6da69b71d79d71b69965a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d86585d655451559761761969b71d79f81f79d71b6dc75e7de75c6da69b71d79d71b69965a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65d865a6dc75e7de75c6da69b71d79d71b69965a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d249351559559761969b71d79d71b69965a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45545565d865a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351351559761969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24d45565d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f4114914935155976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149141149351559761969b71d79f8218a181f79d75e7e08607de75c71d79f81f79d71b6dc75e7de75c6da69b71d79d71b69965a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d865865a6dc75e7e08607de75c71d79f81f79d71b6dc75e7de75c6da69b71d79d71b69965a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d86585d655451559761761969b71d79f81f79d71b6dc75e7de75c6da69b71d79d71b69965a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65d865a6dc75e7de75c6da69b71d79d71b69965a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d249351559559761969b71d79d71b69965a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45545565d865a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351351559761969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24d45565d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f4114914935155976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04504524d45565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04503d04524d45565d865a6dc75e7e08607de75c71d79f81f79d71b6dc75e7de75c6da69b71d79d71b69965a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d86585d655451559761761969b71d79f81f79d71b6dc75e7de75c6da69b71d79d71b69965a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65d865a6dc75e7de75c6da69b71d79d71b69965a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d249351559559761969b71d79d71b69965a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45545565d865a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351351559761969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24d45565d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f4114914935155976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04504524d45565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f4114935155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f38f41149351559761969b71d79f81f79d71b6dc75e7de75c6da69b71d79d71b69965a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65d865a6dc75e7de75c6da69b71d79d71b69965a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d249351559559761969b71d79d71b69965a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45545565d865a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351351559761969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24d45565d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f4114914935155976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04504524d45565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f4114935155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f38d30b2cc34e3ce3d04524d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f38d30b2cc34e3ce34e3d04524d45565d865a6dc75e7de75c6da69b71d79d71b69965a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d249351559559761969b71d79d71b69965a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45545565d865a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351351559761969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24d45565d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f4114914935155976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04504524d45565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f4114935155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f38d30b2cc34e3ce3d04524d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f38d30b2cc34e3ce34c2ca28b30d38d38f4114935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f38d30b2cc34e3ce34c2ca28b30d38d30d38f41149351559761969b71d79d71b69965a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45545565d865a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351351559761969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24d45565d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f4114914935155976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04504524d45565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f4114935155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f38d30b2cc34e3ce3d04524d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f38d30b2cc34e3ce34c2ca28b30d38d38f4114935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f38d30b2cc34e3ce34c2ca28b30d38d30b28924a2cc34c34e3d04524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f38d30b2cc34e3ce34c2ca28b30d38d30b28924a2cc34c2cc34e3d04524d45565d865a6dc75c6da65861969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351351559761969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24d45565d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f4114914935155976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04504524d45565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f4114935155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f38d30b2cc34e3ce3d04524d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f38d30b2cc34e3ce34c2ca28b30d38d38f4114935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f38d30b2cc34e3ce34c2ca28b30d38d30b28924a2cc34c34e3d04524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f38d30b2cc34e3ce34c2ca28b30d38d30b28924a2cc34c2ca24820928b30b30d38f41149351349140f3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f38d30b2cc34e3ce34c2ca28b30d38d30b28924a2cc34c2ca24820928b30b28b30d38f41149351559761969b71b6996175d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24d45565d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f4114914935155976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04504524d45565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f4114935155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f38d30b2cc34e3ce3d04524d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f38d30b2cc34e3ce34c2ca28b30d38d38f4114935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f38d30b2cc34e3ce34c2ca28b30d38d30b28924a2cc34c34e3d04524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f38d30b2cc34e3ce34c2ca28b30d38d30b28924a2cc34c2ca24820928b30b30d38f41149351349140f3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f38d30b2cc34e3ce34c2ca28b30d38d30b28924a2cc34c2ca24820928b30b2892071c824a2ca2cc34e3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f38d30b2cc34e3ce34c2ca28b30d38d30b28924a2cc34c2ca24820928b30b2892071c824a2ca24a2cc34e3d04524d45565d865a6da6585d65976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f4114914935155976196996175955565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04504524d45565d86585d65545155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f4114935155976175955134d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f38d30b2cc34e3ce3d04524d45565d65544d24935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f38d30b2cc34e3ce34c2ca28b30d38d38f4114935155955134914524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f38d30b2cc34e3ce34c2ca28b30d38d30b28924a2cc34c34e3d04524d45544d245041149351349140f3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f38d30b2cc34e3ce34c2ca28b30d38d30b28924a2cc34c2ca24820928b30b30d38f41149351349140f3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f38d30b2cc34e3ce34c2ca28b30d38d30b28924a2cc34c2ca24820928b30b2892071c824a2ca2cc34e3d04524d24503ce38f41149140f38d34e3d04503ce34c30d38f40f38d30b2cc34e3ce34c2ca28b30d38d30b28924a2cc34c2ca24820928b30b2892071c824a2ca2481c618720928928b30d38f41149140f38d34e3d04503ce34c30d38f40f38d30b2cc34e3ce34c2ca28b30d38d30b28924a2cc34c2ca24820928b30b2892071c824a2ca2481c61872092892071851461c82481c61440c2040
private def thirds : Nat := 0x9238a181f7a07de8e28607de75f79d8a181f79d71e75c8607de75c6dd71b81f79d71b69c6da7de75c6da65b69979d71b69961a65875c6da6585d961771b6996175985d66da65875c6e07de8e28607de75f79d8a181f79d71e75c8607de75c6dd71b81f79d71b69c6da7de75c6da65b69979d71b69961a65875c6da6585d961771b6996175985d66da6585d655759569961771b69f79d8a181f79d71e75c8607de75c6dd71b81f79d71b69c6da7de75c6da65b69979d71b69961a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d66da65e75c8607de75c6dd71b81f79d71b69c6da7de75c6da65b69979d71b69961a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d65544d551361759569961d71b81f79d71b69c6da7de75c6da65b69979d71b69961a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65546585dc6da7de75c6da65b69979d71b69961a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d245349159551361759b69979d71b69961a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d25d655a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349159551961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24505544d85d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503d44d25d655a65875c6e07de8e28607de75f79d8a181f79d71e75c8607de75c6dd71b81f79d71b69c6da7de75c6da65b69979d71b69961a65875c6da6585d961771b6996175985d66da6585d655759569961771b69f79d8a181f79d71e75c8607de75c6dd71b81f79d71b69c6da7de75c6da65b69979d71b69961a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d66da65e75c8607de75c6dd71b81f79d71b69c6da7de75c6da65b69979d71b69961a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d65544d551361759569961d71b81f79d71b69c6da7de75c6da65b69979d71b69961a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65546585dc6da7de75c6da65b69979d71b69961a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d245349159551361759b69979d71b69961a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d25d655a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349159551961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24505544d85d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f5134975956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f39349159551961771b69f79d8a181f79d71e75c8607de75c6dd71b81f79d71b69c6da7de75c6da65b69979d71b69961a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d66da65e75c8607de75c6dd71b81f79d71b69c6da7de75c6da65b69979d71b69961a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d65544d551361759569961d71b81f79d71b69c6da7de75c6da65b69979d71b69961a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65546585dc6da7de75c6da65b69979d71b69961a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d245349159551361759b69979d71b69961a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d25d655a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349159551961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24505544d85d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f5134975956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce4d24565546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce3524505544d85d66da65e75c8607de75c6dd71b81f79d71b69c6da7de75c6da65b69979d71b69961a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d65544d551361759569961d71b81f79d71b69c6da7de75c6da65b69979d71b69961a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65546585dc6da7de75c6da65b69979d71b69961a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d245349159551361759b69979d71b69961a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d25d655a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349159551961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24505544d85d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f5134975956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce4d24565546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d4914155136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d31140f51349759569961d71b81f79d71b69c6da7de75c6da65b69979d71b69961a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65546585dc6da7de75c6da65b69979d71b69961a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d245349159551361759b69979d71b69961a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d25d655a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349159551961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24505544d85d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f5134975956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce4d24565546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d4914155136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d30b28c2ca3ce34c4503d44d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d30b28c2ca3ce34c2d03ce4d24565546585dc6da7de75c6da65b69979d71b69961a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d245349159551361759b69979d71b69961a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d25d655a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349159551961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24505544d85d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f5134975956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce4d24565546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d4914155136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d30b28c2ca3ce34c4503d44d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d30b28c2ca3ce34c2ca24b28938d30b40f3934915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d30b28c2ca3ce34c2ca24b28938d30b28f38d49141551361759b69979d71b69961a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d25d655a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349159551961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24505544d85d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f5134975956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce4d24565546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d4914155136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d30b28c2ca3ce34c4503d44d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d30b28c2ca3ce34c2ca24b28938d30b40f3934915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d30b28c2ca3ce34c2ca24b28938d30b28920a24834c2ca3ce3524505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d30b28c2ca3ce34c2ca24b28938d30b28920a24834c2ca24e34c4503d44d25d655a65875c6da6585d961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349159551961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24505544d85d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f5134975956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce4d24565546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d4914155136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d30b28c2ca3ce34c4503d44d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d30b28c2ca3ce34c2ca24b28938d30b40f3934915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d30b28c2ca3ce34c2ca24b28938d30b28920a24834c2ca3ce3524505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d30b28c2ca3ce34c2ca24b28938d30b28920a24834c2ca2481c920730b28938d31140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d30b28c2ca3ce34c2ca24b28938d30b28920a24834c2ca2481c920730b28920d30b40f39349159551961771b6996175985d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24505544d85d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f5134975956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce4d24565546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d4914155136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d30b28c2ca3ce34c4503d44d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d30b28c2ca3ce34c2ca24b28938d30b40f3934915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d30b28c2ca3ce34c2ca24b28938d30b28920a24834c2ca3ce3524505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d30b28c2ca3ce34c2ca24b28938d30b28920a24834c2ca2481c920730b28938d31140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d30b28c2ca3ce34c2ca24b28938d30b28920a24834c2ca2481c920730b2892071881c62ca24834c2d03ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d30b28c2ca3ce34c2ca24b28938d30b28920a24834c2ca2481c920730b2892071881c62ca2481cc2ca3ce3524505544d85d66da6585d65575956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f5134975956996175955165546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce4d24565546585d65544d55136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d4914155136175955134944d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d30b28c2ca3ce34c4503d44d25d65544d24534915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d30b28c2ca3ce34c2ca24b28938d30b40f3934915955134914124505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d30b28c2ca3ce34c2ca24b28938d30b28920a24834c2ca3ce3524505544d24503d140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d30b28c2ca3ce34c2ca24b28938d30b28920a24834c2ca2481c920730b28938d31140f51349140f3903ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d30b28c2ca3ce34c2ca24b28938d30b28920a24834c2ca2481c920730b2892071881c62ca24834c2d03ce4d24503ce34f38d49140f38d30e34c4503ce34c2cd30b40f38d30b28c2ca3ce34c2ca24b28938d30b28920a24834c2ca2481c920730b2892071881c62ca2481c614718528920730b28f38d49140f38d30e34c4503ce34c2cd30b40f38d30b28c2ca3ce34c2ca24b28938d30b28920a24834c2ca2481c920730b2892071881c62ca2481c61471852892071851061442481c61440c2040

def hull (fine : Bool) (x : Nat) :=
  x + ((if fine then thirds else plain) >>> (6*x))%64

private def hullTest (x : Nat) :=
  decide (ceiling x ≤ hull false x) && decide (ceiling x ≤ hull true x) &&
  decide (hull false (x-1) ≤ hull false x) &&
  decide (3 ≤ x → hull true (x-3) ≤ hull true x) &&
  decide (hull true x % 3 = 2*x % 3)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem allHull :
    (List.range 20).all (fun t => (List.range 500).all fun i =>
      hullTest (500*t+i)) = true := by decide +kernel

variable {x y p r n l u b : Nat}

theorem hullSpec (lim : x < 10000) :
    (((ceiling x ≤ hull false x ∧ ceiling x ≤ hull true x) ∧
    hull false (x-1) ≤ hull false x) ∧ (3 ≤ x → hull true (x-3) ≤ hull true x)) ∧
    hull true x % 3 = 2*x % 3 := by
  have z := List.all_eq_true.mp allHull (x/500) (List.mem_range.mpr (by omega))
  have h := List.all_eq_true.mp z (x%500) (List.mem_range.mpr (by omega))
  rw [Nat.div_add_mod] at h
  simpa only [hullTest,Bool.and_eq_true,decide_eq_true_eq] using h

theorem hullMajor {fine : Bool} (le : x ≤ y) (lim : y < 10000)
    (align : fine = true → x%3 = y%3) : ceiling x ≤ hull fine y := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases hit : x= y
    · subst y
      cases fine
      · exact (hullSpec lim).1.1.1.1
      exact (hullSpec lim).1.1.1.2
    cases fine
    · exact Nat.le_trans (ih (y-1) (by omega) (by omega) (by omega) (by simp))
        (hullSpec lim).1.1.2
    have := align rfl
    exact Nat.le_trans (ih (y-3) (by omega) (by omega) (by omega) (by intro; omega))
      ((hullSpec lim).1.2 (by omega))

private theorem sortedRates :
    (List.range 121).all (fun i => decide (half i ≤ half (i+1))) = true := by decide +kernel

theorem halfMono (le : l ≤ u) (hi : u < 122) : half l ≤ half u := by
  induction u with
  | zero => rw [show l=0 by omega]
  | succ u ih =>
    by_cases eq : l = u+1
    · rw [eq]
    have e := List.all_eq_true.mp sortedRates u (List.mem_range.mpr (by omega))
    exact Nat.le_trans (ih (by omega) (by omega)) (of_decide_eq_true e)

theorem solvent (b n : Nat) (small : x < 10000) (fin : goal ≤ p) :
    run b n x p = true := by
  cases n with
  | zero =>
    rw [run,decide_eq_true_eq]
    have f : credit 416 = goal := by decide +kernel
    exact Nat.le_trans (creditMono (show x/24 ≤ 416 by omega) (Nat.le_refl _))
      (Nat.le_trans (Nat.le_of_eq f) fin)
  | succ n => rw [run,if_pos fin]

/-- A single upper trajectory for a range of coefficients. The smaller
    coefficient supplies the credits and the larger one controls position. -/
def guide (fine : Bool) (l u : Nat) : Nat → Nat → Nat → Bool
  | 0,y,r => decide (fee y ≤ r)
  | n+1,y,r =>
    if goal ≤ r then true else
    let v := hull fine y + index u n
    if v < 53 then true
    else if 10053 ≤ v then decide (goal ≤ r+half (index l n))
    else guide fine l u n (v-53) (r+2*half (index l n))

theorem guideSound {fine : Bool} (lo : l ≤ b) (hi : b ≤ u) (hb : b < 104)
    (hn : n ≤ 100) (le : x ≤ y) (lim : y < 10000) (money : r ≤ p)
    (align : fine = true → b = u ∧ x%3 = y%3)
    (g : guide fine l u n y r = true) : run b n x p = true := by
  induction n generalizing x y p r with
  | zero =>
    rw [run,decide_eq_true_eq]
    rw [guide,decide_eq_true_eq] at g
    exact Nat.le_trans (feeMono le lim) (Nat.le_trans g money)
  | succ n ih =>
    by_cases paid : goal ≤ p
    · exact solvent _ _ (by omega) paid
    rw [guide,if_neg (by omega : ¬ goal ≤ r)] at g
    rw [run,if_neg paid]
    let v := hull fine y + index u n
    let t := ceiling x + index b n
    have cost := halfMono (show index l n ≤ index b n by unfold index; omega)
      (by unfold index; omega)
    have upper : t ≤ v := Nat.add_le_add (hullMajor le lim (fun h => (align h).2))
      (by unfold index; omega)
    change (if v < 53 then true else if 10053 ≤ v then decide (goal ≤ r+half (index l n))
      else guide fine l u n (v-53) (r+2*half (index l n))) = true at g
    change (if t < 53 then true else if 10053 ≤ t then decide (goal ≤ p+half (index b n))
      else run b n (t-53) (p+2*half (index b n))) = true
    by_cases out : t < 53
    · rw [if_pos out]
    rw [if_neg out]
    rw [if_neg (by omega : ¬ v < 53)] at g
    by_cases large : 10053 ≤ v
    · rw [if_pos large,decide_eq_true_eq] at g
      split
      · rw [decide_eq_true_eq]; omega
      exact solvent _ _ (by omega) (by omega)
    rw [if_neg large] at g
    rw [if_neg (by omega : ¬ 10053 ≤ t)]
    refine ih (by omega) (by omega) (by omega) (by omega) ?_ g
    intro same
    obtain ⟨e,a⟩ := align same
    refine ⟨e,?_⟩
    have h := (hullSpec lim).2
    have f := ceilingPhase (show x < 10000 by omega)
    have leftAvail : 53 ≤ t := by omega
    have rightAvail : 53 ≤ v := by omega
    unfold t at leftAvail ⊢
    unfold v at rightAvail ⊢
    rw [same] at rightAvail
    rw [e] at leftAvail
    rw [same,e]
    omega

end Classification.Decimal.Cell
end

-- Coefficient partition
section
namespace Classification.Decimal.Cell

/-- At length 100 the initial row is a full bin. Otherwise it is
    an initial suffix ending at the next word boundary. -/
def origin (j n b : Nat) := if n=100 then top j else 19+index b n
def purse (j n b : Nat) := if n=100 then credit j else half (index b n)
def limit (n : Nat) := if n=100 then 104 else 104-(n/10+n%10)
def exactPhase (j n b q : Nat) := run b n (round (origin j n b) b q n) (purse j n b)

def trail (F : Nat → Nat) (b : Nat) : Nat → Nat → Nat :=
  Nat.rec id fun n next y =>
    next (F y + index b n + 53*(y/10000) - 53)

def wage (b : Nat) : Nat → Nat :=
  Nat.rec 0 fun i p => p+2*half (index b i)

def cheap (F : Nat → Nat) (l u n x p : Nat) :=
  let y := trail F u n x
  decide (y<10000) && decide (fee y ≤ p+wage l n)

def fast (b n x p : Nat) := cheap ceiling b b n x p || run b n x p

theorem trail_ge (F : Nat → Nat) (grow : ∀ y, y ≤ F y) (b n x : Nat) (hx : 10000 ≤ x) :
    10000 ≤ trail F b n x := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    change 10000 ≤ trail F b n (F x + index b n + 53*(x/10000) - 53)
    exact ih _ (by have := grow x; omega)

private theorem trail_next (F : Nat → Nat) (u n x : Nat) (hx : x < 10000) :
    trail F u (n+1) x = trail F u n (F x + index u n - 53) := by
  change trail F u n (F x + index u n + 53*(x/10000) - 53) = _
  rw [Nat.div_eq_of_lt hx,Nat.mul_zero,Nat.add_zero]

private theorem wage_next (l n : Nat) : wage l (n+1) = wage l n+2*half (index l n) := rfl

theorem cheap_sound (F : Nat → Nat) (grow : ∀ x, x ≤ F x) (l u : Nat) (G : Nat → Nat → Nat → Bool)
    (zero : ∀ x p, G 0 x p = decide (fee x ≤ p))
    (step : ∀ n x p, G (n+1) x p =
      if goal ≤ p then true else
      let v := F x + index u n
      if v < 53 then true else if 10053 ≤ v then decide (goal ≤ p+half (index l n))
      else G n (v-53) (p+2*half (index l n)))
    (n x p : Nat) (h : cheap F l u n x p = true) : G n x p = true := by
  simp only [cheap,Bool.and_eq_true,decide_eq_true_eq] at h
  induction n generalizing x p with
  | zero =>
    rw [zero,decide_eq_true_eq]
    exact h.2
  | succ n ih =>
    have hx : x < 10000 := lt_of_not_ge (fun g => (not_lt_of_ge (trail_ge F grow u (n+1) x g)) h.1)
    rw [trail_next _ _ _ _ hx,wage_next] at h
    let v := F x + index u n
    have small : v-53 < 10000 := lt_of_not_ge (fun g => (not_lt_of_ge (trail_ge F grow u n _ g)) h.1)
    rw [step]
    by_cases paid : goal ≤ p
    · exact if_pos paid
    rw [if_neg paid]
    change (if v < 53 then true else if 10053 ≤ v then decide (goal ≤ p+half (index l n))
      else G n (v-53) (p+2*half (index l n))) = true
    by_cases low : v < 53
    · exact if_pos low
    rw [if_neg low,if_neg (by omega : ¬ 10053 ≤ v)]
    exact ih _ _ ⟨h.1, h.2.trans (by omega)⟩

theorem fast_run (b n x p : Nat) (h : fast b n x p = true) : run b n x p = true := by
  rw [fast,Bool.or_eq_true] at h
  exact h.elim (cheap_sound ceiling (fun _ => Nat.le_add_right _ _) b b (run b) (fun _ _ => rfl)
    (fun _ _ _ => rfl) n x p) id

def fastGuide (f : Bool) (l u n x p : Nat) :=
  cheap (hull f) l u n x p || guide f l u n x p

theorem fast_guide (f : Bool) (l u n x p : Nat) (h : fastGuide f l u n x p = true) :
    guide f l u n x p = true := by
  rw [fastGuide,Bool.or_eq_true] at h
  exact h.elim (cheap_sound (hull f) (fun _ => Nat.le_add_right _ _) l u (guide f l u)
    (fun _ _ => rfl) (fun _ _ _ => rfl) n x p) id


def fastPhase (j n b q : Nat) := fast b n (round (origin j n b) b q n) (purse j n b)
theorem fast_phase {j n b q : Nat} (h : fastPhase j n b q = true) :
    exactPhase j n b q = true := fast_run _ _ _ _ h

def classTest (j n b q : Nat) (small : Bool) :=
  let x := origin j n b
  if small then
    fastGuide true b b n (x-(x+b+q+8*(100-n))%3) (purse j n b)
  else fastPhase j n b q && fastPhase j n b (q+3) && fastPhase j n b (q+6)

def strip (j n l u m : Nat) :=
  if m=0 then fastGuide false l u n (origin j n u) (purse j n l)
  else decide (l= u) && classTest j n l 1 (decide (m ≤ 2)) &&
    classTest j n l 2 (decide (m%2=1))

/-- Each ten-bit instruction supplies an inclusive upper endpoint
    in its seven low bits. The other bits choose the comparison. -/
def partitionTest (j n : Nat) : Nat → Nat → Nat → Bool
  | 0,l,_ => decide (limit n ≤ l)
  | d+1,l,w =>
    if limit n ≤ l then true else
    let u := w%128
    decide (l ≤ u ∧ u < 104) && strip j n l u (w/128%8) &&
      partitionTest j n d (u+1) (w/1024)

variable {j n l u m b r q w d : Nat}

theorem originBounds (hj : j < 416) (hn : n ≤ 100) (hb : b < 104) :
    9 ≤ origin j n b ∧ origin j n b < 10000 := by
  unfold origin index top
  split <;> omega

theorem classSound {small : Bool} (hj : j < 416) (hn : n ≤ 100) (hb : b < 104)
    (ok : classTest j n b r small = true) (mem : q= r ∨ q= r+3 ∨ q= r+6) :
    exactPhase j n b q = true := by
  cases small with
  | false =>
    simp only [classTest,Bool.false_eq_true,if_false,Bool.and_eq_true] at ok
    rcases mem with rfl|rfl|rfl
    · exact fast_phase ok.1.1
    · exact fast_phase ok.1.2
    exact fast_phase ok.2
  | true =>
    simp only [classTest,if_true] at ok
    have h := originBounds hj hn hb
    unfold exactPhase
    refine guideSound (Nat.le_refl _) (Nat.le_refl _) hb hn ?_ ?_ (Nat.le_refl _) ?_ (fast_guide _ _ _ _ _ _ ok)
    · unfold round
      omega
    · omega
    intro _
    unfold round
    exact ⟨rfl,by omega⟩

theorem stripSound (hj : j < 416) (hn : n ≤ 100) (lo : l ≤ b) (hi : b ≤ u)
    (hu : u < 104) (ok : strip j n l u m = true) (mem : q ∈ phases) :
    exactPhase j n b q = true := by
  have hb : b < 104 := by omega
  unfold strip at ok
  split at ok
  · unfold exactPhase
    refine guideSound lo hi hb hn ?_ (originBounds hj hn hu).2 ?_ (by simp) (fast_guide _ _ _ _ _ _ ok)
    · unfold round origin index
      split <;> omega
    unfold purse
    split
    · exact Nat.le_refl _
    exact halfMono (by unfold index; omega) (by unfold index; omega)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨eq,one⟩,two⟩ := ok
  rw [show b= l by omega]
  simp only [phases,List.mem_cons,List.not_mem_nil,or_false] at mem
  by_cases first : q=1 ∨ q=1+3 ∨ q=1+6
  · exact classSound hj hn (by omega) one first
  exact classSound hj hn (by omega) two (by omega)

theorem partitionSound (hj : j < 416) (hn : n ≤ 100)
    (ok : partitionTest j n d l w = true) (lo : l ≤ b) (hi : b < limit n)
    (mem : q ∈ phases) : exactPhase j n b q = true := by
  induction d generalizing l w with
  | zero =>
    rw [partitionTest,decide_eq_true_eq] at ok
    omega
  | succ d ih =>
    rw [partitionTest,if_neg (by omega : ¬ limit n ≤ l)] at ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨_,lim⟩,block⟩,tail⟩ := ok
    by_cases h : b ≤ w%128
    · exact stripSound hj hn lo h lim block mem
    exact ih tail (by omega)

end Classification.Decimal.Cell
end

-- Partition data
section
namespace Classification.Decimal.Cell

/-- Rows are 22 instructions of ten bits each, indexed by the bin or length.
    Every use checks the endpoints, membership, and the selected trajectories. -/
private def fullWords : Nat := 0x670f40f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c6507c160480f0000000000000000000000000000670e81e065962541404c12044100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c280681604c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670a0190500f0000000000000000000000000000000000000000000670881805010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670ac1d0649725815050100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c2606c17058130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067164240709805c140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c3e0881c2689906015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c4f0901d2681905c14000000000000000000000000000000000670a8200749b26819060150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670d0220789c26c1a064160000000000000000000000000000670f02407c1d2709b068190601500000000000000000000000670b8230809f87a1d8709b268990601600000000000000000000000670b8230809f87a1d8709b268990601600000000000000000000000000000000000000000000000000000000000000000000000000019c5e0a4220821f87a1d2709b2681905c0d00000000000000000000000000000000000000000000000000000000000000000000670c424085a087e1e8759c66c9a6649805d912400f00000000000000000000000000000000000000000000000000000000000000000000000006714428088a087e1e8759c26c9a6641824410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c31090218821f8799d6709b6689906215250930480f00000000000000000000000000000000000000000000000000000000000000000000670c0240862087e1e6749c66c9a065162549404c11000000000000000000000000000000000000000000000000000000000000000000000019c31090218821f87a1d2719b26819658950501100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670c8240862047c9e2749c06d9825c16054120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c530a0222819f2789d2701b2649805c1300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670e425284a027c9e2741c268990601300000000000000000000000670b023085a027c9e0751b26819060150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670ac23284a027c9e0749b26819060140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c2c08ca10801f0789b06817000000000000000000000000019c2b08ca12809f0789c26c1a064150000000000000000000019c2d090a2284a007e1e8749c26c1a0641700000000000000000000000670b424288a12801f8789d2701b06818000000000000000000000000000000000000000000000000000000000000000000006716c2a0912388a212821f8789d2709b268990601600000000000000019c4c0a42488e228862087e1e2749c26c9a064170000000000000670e02789223889a18821f8799d2709b2681906010000000000000000000000000000000000000000000000000000000000000000000000019c3a09ca488e226862087e1e2749c26c1a060100000000000000000000000000000000000000000000000000000000000000000019c3109a2488e228862087e1e6759c26c1a26418248110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670c4262922348a218821f67a1d2701b26819450130481000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670e0278922388a218821f6799d2719b268198589505093048100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c610ac25090a328a218821f8789d6709b06897058150501100000000000000000000000000000000000000000000000000000000000000000000670c426090a3088a16819f6789d2701b6609705813000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670c426090228852087c9e2741c2649805c14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000671542a09423284a027c1e2741c2689906015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670e027090a2284a007c9e0749b268190601500000000000000000000000670dc2709022284a007c1e2709b068170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000671542a094a2284a007c9c06c1700000000000000000000000000000000000000000000000000000000000000000000000000000000000671582a094a22842007c9c06c1600000000000000019c3b0a02528e22484a087e1e2749c06c1a0641600000000000000000000000000000000000000000000000000000000000000000000000000019c590ac2628ca22842087c9e2741c06c19000000000000000000670c827090a3288a18821f2789d0701b0641700000000000000019c370a0258922388a218821f67a1d2709b0681700000000000000019c370a0258922388a218821f2789d2709b0681800000000000000000000000000000000000000000000000000000000000000000000671742c09ca58922388a218821f8799d2701b0640f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c5c0b0278962488e228862087e1e6749c06c9a0659304811000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c450a8268962488e228862087e1e2741c26c1a6549404c12000000000000000000000000000000000000000000000000000000000000000671782c09e25890a388a218821f6789d0709b06895050130000019c500ac268962488e228862087d9e2759c06c962549404c1100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670c8280942408da2885a067c9e0741c2601705813000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c2e09ca50902388a218809f6789d0719a2641805c130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670c828094a3288a10801f2709b06817000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006710c2a098a3288a10801f2749c06c180000000000000000000000000000000000000000000000000000000000000000000000000000000019c320a02528ca2084202741c06c1800000000000000000000000670bc27090a3288a10809e2741c0681700000000000000019c400a826290a3288a18821f2789d0701b0681800000000000000000000000000000000000000000000000000000000000000000000000000019c3f0a826290a3288218809f2781d0701900000000000000019c320a025890a328a218809f2789d0701b0681800000000000000019c330a426895a448e228862087d9e2749c06c1900000000000000019c330a4268962448e228862087d9e2749c06c19000000000000000000000000000000000000000000000000000000000000000000000019c340a4a68962428e228862087c9e2741c0681000000000000000000000000000000000000000000000000000000000000000000000670cc2989a25891a388a218819f6789d0709b068120000000000000000000000000000000000000000000000000000000000000000019c340a626695a488e228862067c9e2759c06c9404c1100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c4d0b02789a258922388a216819f2799d2701b8609725815050120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670b828098a52922388a218809f6789d0709805c14000000000000000000000000000000000000000000000000000000000000000000000019c2e0a0260942488e22685a027c9e07499060150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000671342c09c260922388a212809f0799b2681906015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000671302c09c2588da22842027c1e2709b06816000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670c028098a428ca2284a007c9d2701b06816000000000000000000000000019c320a426091a3288210809d07018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c4b0b027290a3288a10809e2741c06c17000000000000000000000000019c390a826290a3288212781d0701900000000000000000000000000000000000000000000000000000000000000000000000000000000000670e82a098a428c220849e0741800000000000000000000000670e02a098a428ca20849f2781d06c180000000000000000000019c620b828294a428c228809f2781d0701a0000000000000000000019c3d0ac27494a428c22884a027c1e0701a000000000000000000000000000000000000000000000000000000000000000000000019c320a5268962428e22884a027c9e2741c06c1900000000000000019c350a82789a258922388a212809f2789d0701a0000000000000670d02a89e26895a488e22885a027c9e2741c06c13000000000000000000000000000000000000000000000000000000000000000000000019c340a8a789a256922388a212809f2781d06c110000000000000000000000000000000000000000000000000000000000000006712c2d0a62789a258922388a216819f2789d2701b2541400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c350a8a78992589223889a18809f0789d07016054130000019c590b82989e264962488e228862027d9e2741c25c1605414000000000000000000000000000000000000000000000000000000000000000670d42a89e262962488e22685a027d9e2741c05c16054130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c470b42809ca62962488e22884a067c9e0749a2641805c14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c460b42809c260962488e22284a027c1e26c1a0641500000000000000000000000000000000000000000000000000000000000000000000000000019c300a4270962428d22284a007c9b068170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670c42909c25290a3288210801f06c16000000000000000000671182d0a026290a3288a12801f2749c06c18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670d02a09ca5290a3088a10809e2741c06c1800000000000000000000000670cc2a09c25290a32882127c9e0741a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670ec2b0a0a5290a30889f0781a00000000000000000000000000000000000000000000000000000000000000000000000000000000000670d02a09ca5290230889f0781900000000000000019c340a82729a25490a388a212809f2781d0701900000000000000000000000000000000000000000000000000000000000000000000000000019c3e0b028298a529023888a12801f0781c0000000000000000000019c360ac28298a529023888a12801f0741a00000000000000019c350ac2889e268962488e22684a027c9e0741a00000000000000019c350ac2889e268962488e22284a027c9e0741b00000000000000000000000000000000000000000000000000000000000000000000671602f0a8a889e268962488e22885a027c1e07012000000000000000000000000000000000000000000000000000000000000000000000019c360aca889e266962488da2685a027c1e070140000000000000670d82b8a227898a58922388a216809f0789d07014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c400b4298a22789a258922388a212801f2781d66097058150000019c400b4298a22789a258922388a212819f2781d8649805c16000000000000000000000000000000000000000000000000000000000000000671282e0a62889e268962488e22684a067c1e2649805c160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670d42b0a0a729a2589223888a10809f0781a064150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c310a8a809ca68962488ca2684a007d9d2701b0681600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c310a828298a5290a30882107c1d070190000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c320a828298a5290230892027c9e0741a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c340ac28298a5290a308a212809f0781b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c310a827298a529023688a12801f0741a000000000000000000670fc2d0a4272982529023888a12801f0781b00000000000000000000000000000000000000000000000000000000000000000000000000019c370b02929ca66942488ca22842007c1c000000000000000000670d02b0a227298a589223288a10801f0781b00000000000000019c360b0298a1a749a2589223888a12809f0781c00000000000000019c360b0298a22749a2589223888a12809f0781c000000000000000000000000000000000000000000000000000000000000000000000019c390b4298a22729a25891a3288a12801f0741300000000000000000000000000000000000000000000000000000000000019c540c02b8a62889e268962488da2684a067c9e075972581500000000000000000000000000000000000000000000000000000000000000000000670dc2c8a5a869e268962488da2284a067c1e25c160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067154300ae298a22789a25891a3688a16809f07899060150000000067154300ae294a22789a25891a3688a12801f26899060150000019c420b82a2a62869e268962468ca2684a007d1c26c9a06417000000000000000000000000000000000000000000000000000000000000000671282f0a8292a0a789a2589223289a12801f6709b0681700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670c82b0a42789925290a3288212741c06c1800000000000000000000000670c82b0a42769925290a3288210741a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c320ac290a0a6694a428ca20849f2781d0701900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670cc2b0a4a7298a5290230889f078190000000000000000000019c350b02909da6294a408d212801f0781b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c360b02929ca6294a408ca12801f0741a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c3d0b42929c2629424288a10801b00000000000000000000000670ec2d0a4a7298a5090a22842007c1b000000000000000000670d82c0a4a829ca60962488ca22842007c1d0000000000000000000019c400b82a2a0a729825890a3288210801e00000000000000000000000000000000000000000000000000000000000000000000670f82e0a9298a22729a25890a3288a12809f0781c00000000000000019c380b42a8a62889e268962428ca2284a007c1d0000000000000670dc2d8aa298a1a789a25891a3288a12801f07816000000000000000000000000000000000000000000000000000000000000000000000019c370b4aa8a62869e268962428ca228420078160000000000000000000000000000000000000000000000000000000000000000019c370b4aa8a62889e268962468da22842027c1e2601700000000000000000000000000000000000000000000000000000000000000000000670ec2e8aa298a22789a25890a3288a10801f2601700067158310b0aa8a52889e26895a488ca2084a007e1b468190601600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c380b4aa8a4a849e26895a468ca2084a007c9b068180000000000000670e02d0aa292a22789a25691a3288210809b0681600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067184320b02a2a42829da6695a428ca20859e2741c06c190000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c370b42a0a227298a5290230889e0741b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c570c42b0a427298250902207819000000000000000000000006718c320ac2929ca6094240889f0781b000000000000000000000000019c630c82b0a4a7298a50902307c1c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670dc2d0a8a829ca6094a408ca12801f0781b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c530c42b0a02709825090a10801b00000000000000000000000670dc2d0a8a829ca629424288a10801c000000000000000000000000000000000000000000000000000000000000000000000000000000671042f0aca829c26094a3288210801d00000000000000000000000670dc2d0a8a829c26094a3288210801c000000000000000000671042f0ac292a0a729825890a3288210801c000000000000000000000000019c330b0290a0a70992428c220801e0000000000000000000019c5d0c82c2a62829c26894a428c220841e0000000000000000000019c520c42c2a4a829c26894a428c220801d000000000019c370b8ab8aa298a22789a2589223288a10809f0781d0000000000000670e02e2ae2a8a62889e268962468da22842027c1e0000000000000670e02e0ae2a8a62889e26895a428ca22842007c160000000000000670e02e0ae2a8a62889e26894a428ca2084a007c150000000000000670f42f0ae2a8a62889e26894a428ca2084a007c150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c390ba2b8a9a92a22789a25691a3289a108017000000000000000000000000000000000000000000000000000000000000000000000019c3d0bcab2a8a92a227898a5290a3088a10801800000000000000019c3d0bcab2a8a90a0a7898a529023088a10801900000000000000019c3e0bc2b2a8a90a227698a5290a3088a10801800000000000000019c3d0bc2b0a8a94a227899a5290a3688210681700000000000000019c3c0bc2b2a8a92a227899a5290a32882106c1800000000000000019c390b8ab4a8a92a227899a5290232882106c1a00000000000000000000000000000000000000000000000000000000000000000000670e82e0acaa2a42889ca6294a468ca20841d06c1800000000000000019c380b82b0a8298a227698a5290a30881d07019000000000019c630cc2d0ac2a0a62889da6694a428c222781d0701a00000000000000019c340b42b0a8298a227698a5090a30881e0741b0000019c630cc2d0acaa0a62889e26294a428c2227c1e0741c06c190000000000000670d02d0ac2a0a62889e26295a428c2227c1e074190000000000000670d02d0ac2a0a62889ca6894a408ca027c1e0741b000000000019c490c42c0ac2a8a62889da6894a408e212809f0781b0000000067124310b02b0aa298a1a729a2529023684a007c1e0741a0000000000000670d02d0ae298a227299a529023284a027c1e0741a000000000019c420c02c0ac2a8a62889e2629424888a12801f0781c00000000000000019c340b42b0aa298a227898a509222284a007c1c000000000019c3e0bc2c0aa298a1a7898a509123688a10801f0781b000000000019c3d0bc2c0aa296a1a7898a509223288a12801f0781b0000000000000670f42f0b22a8a62889da6094a488ca22842007c1d0000000000000670ec2f0b0aa8a62889ca60962468ca22842007c1d00000000000000019c3c0bc2c2aa298a22729825891a3288210801d0000000000000670f02f0b22a8a4a889ca60962428ca20842007c1c00000000000000019c360b82c8aa298a1a729a25890a3288210801e00000000000000019c530c82d2ae2a8a62869c26895a428c220841f000000000000000000670dc2e0adaa8a62829c26895a428c220841e00000000000000019c370b82b8aa298a0a789a25290a3088210801d000000000000000000670dc2e8ae2a8a5a829e26895a428ca20841e00000000000000000067118310b62b8aa296a227899a529023088200000000000000000000019c370ba2b6aa296a227898a5290230881f0000000000000000000019c380ba2b6aa292a227898a5290230881f0000000000000000000000000000000000000000000000000000000
private def startWords : Nat := 0x154360ba2b8aa294a227898a5290230881f000000000000000000560fc300b22b8aa292a227898a5290230881f00000000000000000057110310b52b8aa292a227898a5290230881f000000000000000000580e82f0b1ab8aa292a227898a5290230881f000000000000000000590e42f8b0ab8a9a90a227898a5290230881f0000000000000000005a0e42f2b22b8a8a98a227898a5290230881f0000000000000000000016c380bcac8ae2a2a62889d262942408c1f00000000000000000000170390bcac8ae2a2a62889da62942408c1f0000000000000000005d144330b8ac8ae2a2a62889ca62942408c1f0000000000000000005e148330b82c6ae2a2a62889ca62942408c1f00000000000000000056148330ba2c4ae2a2a62889ca62942408c1f0000000000000000005711c320b62c8ae2a2a62889da6294240881f000000000000000000580fc312b52c8ad2a2a62889ca6294240881f000000000000000000590fc312b62c8adaa2a62889ca6294240881f0000000000000000005a0fc310b62c8acaa2a62889ca62942408c1f0000000000000000005b0e4302b62c8acaa8a62889ca62942408c1f0000000000000000005c0e4302b62c8acaa8a62849ca60942408c1f0000000000000000005d0e4302b62c8acaa8a62869ca60942408c1f000000000000000178570d02e2b62c8acaa8a62869ca60942408c1f0000000000000000005f158340ba2d8b0ab0aa298a0a72982508c1f00000000000000000057130330ba2d8b0ab8aa298a0a72982508c1f00000000000000000058128330ba2d8b0ab2aa298a0a72982508c1f000000000000000164420c8ae2b62c2acaa8a62829ca60942408c1f000000000000000168430c8ae8b62c0acaa8a62829ca60942408c1f0000000000000000005b0dc300ba2d8b02b8aa298a127298250901f000000000000000170590d42f2ba2d2b0ab8aa298a0a7298250901f000000000000000174570d42f2b9ad2b0ab8aa294a0a7298250901f0000000000000000005e0e0302ba2d2b0ab8aa292a0a7298250901f0000000000000000005f0e0302ba2d0b22b8aa292a0a7298250901f00000000000000000060134340bc2e2b42c8ae2a8a4a829c260901f00000000000000000058128340be2e2b42c8ae2a8a52829c260901f000000000000000000590f8320be2e2b42c2ae2a8a5a829c260901f0000000000000001683a0c42f2b8ad2b0ab8aa292a0a7098250901f00000000000000016c3c0c8af8b82d0b1ab8aa292a0a7098250901f0000000000000001703a0c42f2b82d2b22b8aa292a0a7098250901f0000000000000000005d0ec312bcae0b4ac8ae2a8a4a829c260941f0000000000000000005e0e8312bcae0b4ac8ae2a4a4a829c260941f0000000000000000005f0ec310bc2e0b62c8ae2a8a4a829c260941f000000000000000000600e8312bc2e0b62c8ae2a6a4a829c260941f000000000000000184400cc302bc2e0b5ac8ae2a2a4a809c260941f000000000000000164490d0302bc2e2b62c4ae2a2a4a809c260941f0000000000000000005a100330c02f0b4ac8ae2a6a4a809c260941f0000000000000000005b0f8320c02f2b4ac8ae2a2a4a809c26094200000000000000000005c0f4320c02f2b5ac8ae2a2a4a829c26094200000000000000000005d0e8320c02f2b4ac8ae2a2a4a829c260942000000000000000000000178410cc300b8ad8b22b8a8a92a0a7098200000000000000000000017c4a0d4310b8ad8b22b4a8a92a0270982000000000000000000000180480d4310b8ad8b22b8a8a92a0270982000000000000000000000184420cc300b8ad8b22b8a8a92a0270982000000000000000000000188480d4312ba2d4b22b6a8a90a0270982000000000000000000000168450d0312ba2d2b22b2a8a90a027098200000000000000000000016c3e0cc302b8ad8b22b6a8a90a027094200000000000000000005c130360c82f2b8ad8b22b2a8a90a027098210000000000000000005d120350c82f2b8ad8b22b2a8a92a027098210000000000000000005e104340c42f2b8ad8b22b4a8a92a027098210000000000000000000017c520dc322bcae8b62c8acaa2a4a809c2100000000000000000000180520dc320bcae8b62c2acaa0a42809c21000000000000000000001843d0d0302bcae8b62c2acaa0a42809c21000000000000000000001884d0d8312bcae8b62c6acaa2a42809c210000000000000000000018c500dc310bc2e4b62c2acaa0a42809c210000000000000000000016c3c0d0302be2e2b62c2acaa0a42809c210000000000000000005c160380c8302bcae8b62c2acaa0a4a809c2100000000000000000000174390cc300bcae8b62c2acaa2a4a809c22000000000000000000001783a0c8302bcae8b62c2acaa2a4a809c220000000000000000000017c3a0c8b02be2e8b62c2acaa2a42809c22000000000000000000001805b0e4320c0af8ba2d8b0ab2a8a90a02200000000000000000000184590e0320c0af8ba2d8b0ab2a8290a022000000000000000000001885a0e0322c02f8ba2d4b0ab2a8290a0220000000000000000000018c400d4310c0af8b9ad6b0ab2a8290a0220000000000000000000000064124370c8308bd2e2b4ac2ac2a0a022000000000000000000000005c15c380c8308bcae6b4ac4ac2a0a022000000000000000000000005d0e8330c4302bdae2b62c2ac2a0a02200000000000000000000178420d8322c0af6ba2d2b0ab0a8a90a0230000000000000000005f168390cc312c0af2ba2d2b0ab0a8a90a02300000000000000000060120370ccb12c0af2ba2d8b0ab0a8290a02300000000000000000000000610ec342c4306be2e8b52c2acaa0a42300000000000000000000188480dc330c4b04be2e8b5ac0ac2a0a4230000000000000000000000063100350c8310c1af6ba2d0b02a0a423000000000000000000001904c0e0330c6308be2e6b42c2ac2a0a4230000000000000000000000065134380cc310c12f2b8ad0b02b0a423000000000000000000000005d140380cc310c0af8b8ad0b02b0a4230000000000000000005e15c3a0d0320c4b06bcae0b4ac0ac2a0a4230000000000000000005f1703b0d0b20c5b06bc2e2b4ac0ac2a0a4240000000000000000000000060114370ccb18c02f2b4ac2ac2a0a425000000000000000000001843d0d4332c6300be2e6b4ac2ac2a0a42500000000000000000000000621743a0d0b24c4308b8ad2b02b0a82300000000000000000000000630ec350c8b10c22f2ba2d2b02b0a82300000000000000000000000640f8362ccb20c6306bcae2b42c0ac240000000000000000000000065108370ccb20c4b02bdae2b42c0ac24000000000000000000000006615c3a0d4b30c8302bcae0b42c09823000000000000000000000005e130392d0330c4b08bcae0b42c09823000000000000000000000000017c470e4350ce322c5b00bc2d09c2300000000000000000000000000006010c380d4332c8b10c02e0a023000000000000000000000000000000000610fc380d4b30c8300a423000000000000000000000000000000000001883f0e4350c4ab0a823000000000000000000000000000000000631503d0dcb30c9ad0b023000000000000000000000000000000000001904c0f4362bc2e0a8240000000000000000000000000000000000000000194420e4340ac24000000000000000000000000000000000000000000066110390b82300000000000000000000000000000000000000000000019c4c0d01c

def checkFull (j : Nat) :=
  (credit j == credit (j+1)) ||
    partitionTest j 100 22 0 ((fullWords >>> (220*j)) % (2^220))

def checkStart (n : Nat) :=
  partitionTest 0 n 22 0 ((startWords >>> (220*n)) % (2^220))

theorem fullSound {j : Nat} (hj : j < 416) (h : checkFull j = true) :
    fullCheck j = true := by
  rw [checkFull,Bool.or_eq_true] at h
  rw [fullCheck,Bool.or_eq_true]
  rcases h with easy|test
  · exact .inl easy
  right
  simp only [List.all_eq_true,List.mem_range]
  intro b hb q hq
  have pr := partitionSound hj (Nat.le_refl _) test (Nat.zero_le b)
    (show b < limit 100 by simpa only [limit,if_true] using hb) hq
  simpa only [exactPhase,origin,purse,if_true] using pr

theorem startSound {n : Nat} (hn : n < 100) (h : checkStart n = true) :
    startCheck n = true := by
  rw [startCheck,List.all_eq_true]
  intro b hb
  rw [Bool.or_eq_true,decide_eq_true_eq]
  by_cases done : 104 ≤ index b n
  · exact .inl done
  right
  rw [List.all_eq_true]
  intro q hq
  have ne : n ≠ 100 := by omega
  have high : b < limit n := by
    rw [limit,if_neg ne]
    unfold index at done
    omega
  have pr := partitionSound (by decide : 0 < 416) (Nat.le_of_lt hn) h (Nat.zero_le b) high hq
  simpa only [exactPhase,origin,purse,if_neg ne] using pr

end Classification.Decimal.Cell
end

-- Exact partition replay
section
namespace Classification.Decimal.Cell

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem short_pass_0 : (List.range' 0 41).all checkStart = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem short_pass_1 : (List.range' 41 15).all checkStart = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem short_pass_2 : (List.range' 56 11).all checkStart = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem short_pass_3 : (List.range' 67 8).all checkStart = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem short_pass_4 : (List.range' 75 7).all checkStart = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem short_pass_5 : (List.range' 82 6).all checkStart = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem short_pass_6 : (List.range' 88 6).all checkStart = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem short_pass_7 : (List.range' 94 5).all checkStart = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem short_pass_8 : (List.range' 99 1).all checkStart = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem short_pass : (List.range 100).all checkStart = true := by
  have e : List.range 100 =
    List.range' 0 41 ++
    List.range' 41 15 ++
    List.range' 56 11 ++
    List.range' 67 8 ++
    List.range' 75 7 ++
    List.range' 82 6 ++
    List.range' 88 6 ++
    List.range' 94 5 ++
    List.range' 99 1 := by decide +kernel
  rw [e]
  simp only [List.all_append,short_pass_0,short_pass_1,short_pass_2,short_pass_3,short_pass_4,short_pass_5,
    short_pass_6,short_pass_7,short_pass_8,Bool.and_self]

theorem start : (List.range 100).all startCheck = true := by
  rw [List.all_eq_true]
  intro z hz
  exact startSound (List.mem_range.mp hz) (List.all_eq_true.mp short_pass z hz)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_0 : (List.range' 0 6).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_1 : (List.range' 6 5).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_2 : (List.range' 11 5).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_3 : (List.range' 16 5).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_4 : (List.range' 21 7).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_5 : (List.range' 28 7).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_6 : (List.range' 35 6).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_7 : (List.range' 41 6).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_8 : (List.range' 47 24).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_9 : (List.range' 71 7).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_10 : (List.range' 78 6).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_11 : (List.range' 84 19).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_12 : (List.range' 103 11).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_13 : (List.range' 114 8).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_14 : (List.range' 122 8).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_15 : (List.range' 130 25).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_16 : (List.range' 155 6).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_17 : (List.range' 161 6).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_18 : (List.range' 167 17).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_19 : (List.range' 184 15).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_20 : (List.range' 199 8).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_21 : (List.range' 207 7).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_22 : (List.range' 214 21).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_23 : (List.range' 235 10).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_24 : (List.range' 245 6).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_25 : (List.range' 251 24).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_26 : (List.range' 275 11).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_27 : (List.range' 286 6).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_28 : (List.range' 292 20).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_29 : (List.range' 312 13).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_30 : (List.range' 325 8).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_31 : (List.range' 333 13).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_32 : (List.range' 346 22).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_33 : (List.range' 368 28).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem word_pass_34 : (List.range' 396 20).all checkFull = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem word_pass : (List.range 416).all checkFull = true := by
  have e : List.range 416 =
    List.range' 0 6 ++
    List.range' 6 5 ++
    List.range' 11 5 ++
    List.range' 16 5 ++
    List.range' 21 7 ++
    List.range' 28 7 ++
    List.range' 35 6 ++
    List.range' 41 6 ++
    List.range' 47 24 ++
    List.range' 71 7 ++
    List.range' 78 6 ++
    List.range' 84 19 ++
    List.range' 103 11 ++
    List.range' 114 8 ++
    List.range' 122 8 ++
    List.range' 130 25 ++
    List.range' 155 6 ++
    List.range' 161 6 ++
    List.range' 167 17 ++
    List.range' 184 15 ++
    List.range' 199 8 ++
    List.range' 207 7 ++
    List.range' 214 21 ++
    List.range' 235 10 ++
    List.range' 245 6 ++
    List.range' 251 24 ++
    List.range' 275 11 ++
    List.range' 286 6 ++
    List.range' 292 20 ++
    List.range' 312 13 ++
    List.range' 325 8 ++
    List.range' 333 13 ++
    List.range' 346 22 ++
    List.range' 368 28 ++
    List.range' 396 20 := by decide +kernel
  rw [e]
  simp only [List.all_append,word_pass_0,word_pass_1,word_pass_2,word_pass_3,word_pass_4,word_pass_5,
    word_pass_6,word_pass_7,word_pass_8,word_pass_9,word_pass_10,word_pass_11,
    word_pass_12,word_pass_13,word_pass_14,word_pass_15,word_pass_16,word_pass_17,
    word_pass_18,word_pass_19,word_pass_20,word_pass_21,word_pass_22,word_pass_23,
    word_pass_24,word_pass_25,word_pass_26,word_pass_27,word_pass_28,word_pass_29,
    word_pass_30,word_pass_31,word_pass_32,word_pass_33,word_pass_34,Bool.and_self]

theorem full : (List.range 416).all fullCheck = true := by
  rw [List.all_eq_true]
  intro z hz
  exact fullSound (List.mem_range.mp hz) (List.all_eq_true.mp word_pass z hz)

theorem certified : DataOK := by
  have s := start
  have f := full
  simp only [List.all_eq_true,List.mem_range] at s f
  exact ⟨s,f⟩

end Classification.Decimal.Cell
end

-- Application scale
section
namespace Classification.Decimal
structure Scale where
  l : Nat
  h : Nat
  size : l< h
  high : 20000≤10^h
  large : 9*h+2≤10^h
end Classification.Decimal
end

-- Classification.Decimal.Merge
section
namespace Classification.Decimal

def Hit (s : Scale) (u t w : Nat) :=
  D.Reaches (Clock.drift D s.h 2) u (Terminal.mark D s.h t w)

def Marks (s : Scale) (u : Nat) :=
  Hit s u 672 0 ∨
  Hit s u 742 3 ∨
  Hit s u 744 10 ∨
  Hit s u 746 16 ∨
  Hit s u 747 3 ∨
  Hit s u 762 6
end Classification.Decimal
end

-- Classification.Decimal.Blocks
section
namespace Classification.Decimal

def Entry (s : Scale) (j u : Nat) :=
  Clock.Admits D 9 decLabel 1 s.h (2+j) u

def Transfer (s : Scale) (j u v : Nat) :=
  (∃ n, Clock.Passes D s.h (2+(j+1)) u n v) ∧ Entry s j v

/-- For all sufficiently large scales, three successive transfers put the
    unit class in the last block on a path to one of the six marks. -/
def ToMarks :=
  ∃ L, ∀ s : Scale, L≤ s.l → ∀ u v w z,
    Entry s 3 u → Transfer s 2 u v → Transfer s 1 v w →
    Transfer s 0 w z → Marks s z

theorem carry {s : Scale} {j u : Nat} (big : D.b^D.B≤ s.h)
    (hj : j<3) (input : Entry s (j+1) u) :
    ∃ v, Transfer s j u v ∧
      Gate.Cross D (s.h+s.h) (Clock.drift D s.h (2+j+1)) u v := by
  have cap : 2+j+1≤2*D.D := by change 2+j+1≤2*9;omega
  obtain ⟨n,v,path,entry⟩ := Clock.next D (a:=2+j) table10 (by decide) (by decide)
    big cap input
  exact ⟨v,⟨⟨n,path⟩,entry⟩,path.2.2.2.1⟩
end Classification.Decimal
end

-- Classification.Decimal.Entry
section
namespace Classification.Decimal

/-- Entry into the last block. The upper end of the right interval
    comes from the uniform passage theorem. -/
def Near (h M u : Nat) := 8*u≤9*(9*h) ∨ 10^h≤ u+M

/-- A comparison started at time 0 or 1, or with a large enough
    nonnegative value at time 2. -/
def Early (M i x : Nat) := i≤2 ∧ (i=2 → 10≤ x) ∧ x≤ M

variable {s : Scale} {u M i x h : Nat}

theorem prepareSigned {w : Int}
    (hh : 40≤ h) (wide : 2*(9*h)≤ M) (fit : M<10^h)
    (low : -(9*h:Nat)-1≤ w) (high : w≤ M)
    (g : D.Reaches (Clock.drift D h 2) u (Clock.pos D h 0 w)) :
    ∃ i x, Early M i x ∧ D.Reaches (Clock.drift D h 2) u (Clock.pos D h i x) := by
  by_cases hz : 0≤ w
  · exact ⟨0,w.toNat,⟨by decide,by omega,by omega⟩,by rw [Int.toNat_of_nonneg hz];exact g⟩
  have room : D.D*h+2≤ D.b^h := by change 9*h+2≤10^h;omega
  have v : Clock.Valid D h w := by
    change -((10^h:Nat):Int)≤ w ∧ w<((10^h:Nat):Int);omega
  let z := Clock.trial D h 2 0 w
  have r : D.Reaches (Clock.drift D h 2) u (Clock.pos D h 1 z) :=
    D.reachTrans g ⟨1,Clock.step D room v 0⟩
  have eq : z= w+(9*h:Nat)+2-D.s (-1-w).toNat-1 := by
    unfold z
    rw [Clock.trial,if_neg hz,show D.s (0+1)=1 from D.small 1 D.nontriv]
    rfl
  have sm : 8*D.s (-1-w).toNat≤9*h :=
    Clock.smallDigits D h _ hh (by change _≤2*(9*h);omega)
  by_cases pos : 0≤ z
  · exact ⟨1,z.toNat,⟨by decide,by omega,by omega⟩,by rw [Int.toNat_of_nonneg pos];exact r⟩
  have vz : Clock.Valid D h z := by
    change -((10^h:Nat):Int)≤ z ∧ z<((10^h:Nat):Int);omega
  let y := Clock.trial D h 2 1 z
  have e : y= z+(9*h:Nat)+2-D.s (-1-z).toNat-2 := by
    unfold y
    rw [Clock.trial,if_neg pos,show D.s (1+1)=2 from D.small 2 (by decide)]
    rfl
  have sz : 8*D.s (-1-z).toNat≤9*h :=
    Clock.smallDigits D h _ hh (by change _≤2*(9*h);omega)
  have large : 10≤ y := by omega
  refine ⟨2,y.toNat,⟨by decide,by omega,by omega⟩,?_⟩
  rw [Int.toNat_of_nonneg (by omega : 0≤ y)]
  exact D.reachTrans r ⟨1,Clock.step D room vz 1⟩

theorem prepare (hh : 40≤ h) (wide : 2*(9*h)≤ M) (fit : M<10^h)
    (upper : u≤10^h+9*h) (near : Near h M u) :
    ∃ i x, Early M i x ∧ D.Reaches (Clock.drift D h 2) u (Clock.pos D h i x) := by
  rcases near with left|right
  · let y := D.T (Clock.drift D h 2) u
    have eq : y= u+D.s u+(10^h-9*h-2) := rfl
    have dig : 8*D.s u≤9*h := Clock.smallDigits D h u hh (by change u≤2*(9*h);omega)
    apply prepareSigned (w:=((10^h:Nat):Int)-1-y) hh wide fit (by omega) (by omega)
    rw [show Clock.pos D h 0 (((10^h:Nat):Int)-1-y)= y from Clock.start D h y]
    exact D.reachStep _ _
  apply prepareSigned (w:=((10^h:Nat):Int)-1-u) hh wide fit (by omega) (by omega)
  rw [show Clock.pos D h 0 (((10^h:Nat):Int)-1-u)= u from Clock.start D h u]
  exact D.reachRefl _ _

/-- The physical unit label at entry implies the comparison phase
    is nonzero modulo three at any reachable point of the block. -/
theorem preparedLabel (entry : Entry s 0 u) (hx : x<10^s.h)
    (g : D.Reaches (Clock.drift D s.h 2) u (Clock.pos D s.h i x)) :
    Ascend.allowed 2 i x= true := by
  have label : decLabel ((Clock.pos D s.h i x+Clock.drift D s.h 2)%9)=1 := by
    obtain ⟨k,eq⟩ := g
    rw [← eq,← Gate.termIter,table10.invariant (by decide : 2≤ D.b) (by decide)
        (by decide : 9 ∣ D.b-1)]
    exact entry.2.1
  rw [decimalLabel] at label
  have pos := Clock.posEq D i (h:= s.h) (w:= x) (by change (x:Int)<((10^s.h:Nat):Int);omega)
  change (Clock.pos D s.h i x:Int)=(((i+1)*10^s.h:Nat):Int)-1-x at pos
  have m := Nat.mul_mod (i+1) (10^s.h) 9
  have hp := power s.h
  rw [hp,Nat.mul_one,Nat.mod_mod] at m
  have fit := s.large
  rw [Ascend.allowed,decide_eq_true_eq]
  intro bad
  have div : 3 ∣ Clock.pos D s.h i x+Clock.drift D s.h 2 := by
    change 3 ∣ Clock.pos D s.h i x+(10^s.h-9*s.h-2)
    omega
  have common := Nat.dvd_gcd div (by decide : 3 ∣ 9)
  rw [label] at common
  omega

end Classification.Decimal
end

-- Classification.Decimal.Word
section
namespace Classification.Decimal.Window

def credit (x : Nat) := x+2+(if x<10000 then 35 else dig (x-10000))
def cost (i x : Nat) := dig i+(if x<10000 then dig (9999-x) else 0)

def endpoint (i x : Nat) : Bool :=
  (i+672==10000 && x==20000) ||
  (i+742==10000 && x==20003) ||
  (i+744==10000 && x==20010) ||
  (i+746==10000 && x==20016) ||
  (i+747==10000 && x==20003) ||
  (i+762==10000 && x==20006)

def run (f : Nat → Nat → Bool) : Nat → Nat → Nat → Bool
  | 0,i,x => f i x
  | n+1,i,x =>
    if x<20000 then
      decide (cost i x≤ credit x) && run f n (i+1) (credit x-cost i x)
    else f i x

def arrives (t : Nat) (v : List Nat) (i x : Nat) : Bool :=
  i== t && decide (x∈v)

def eligible (x : Nat) := x%3≠0

end Classification.Decimal.Window
end

-- Classification.Decimal.Local
section
namespace Classification.Decimal.Window

def point (h i x : Nat) :=
  Clock.pos D h (10^h-10000+i) ((10^h-20000+x:Nat):Int)

variable {h i x : Nat}

/-- The last 10000-clock window has four free decimal digits. -/
private theorem clockSum (room : 20000≤10^h) (hi : i<10000) :
    D.s (10^h-10000+i)+36=9*h+dig i := by
  have whole : D.s (10^h-1-(9999-i))+D.s (9999-i)=9*h :=
    D.complement h _ (by change _<10^h;omega)
  have low : D.s (9999-i)+D.s i=36 := D.complement 4 i hi
  rw [show 10^h-1-(9999-i)=10^h-10000+i by omega] at whole
  rw [← digEq i (by omega)]
  omega

/-- Below the clock origin the position prefix loses a further unit. -/
private theorem below (room : 20000≤10^h) (hx : x<10000) :
    D.s (10^h-20000+x)+1+dig (9999-x)=9*h := by
  let y := 10000+(9999-x)
  have whole : D.s (10^h-1-y)+D.s y=9*h :=
    D.complement h _ (by change y<10^h;unfold y;omega)
  have part : D.s y= D.s 1+D.s (9999-x) :=
    D.prefixSum 1 4 _ (by change _<10000;omega)
  rw [part,D.small 1 D.nontriv,digEq (9999-x) (by omega),
    show 10^h-1-y=10^h-20000+x by unfold y;omega] at whole
  omega

theorem localStep (room : 20000≤10^h) (fit : 9*h+2≤10^h)
    (hi : i<10000) (hx : x<20000) (ok : cost i x≤ credit x) :
    D.T (Clock.drift D h 2) (point h i x)= point h (i+1) (credit x-cost i x) := by
  have v : Clock.Valid D h ((10^h-20000+x:Nat):Int) := by
    change -((10^h:Nat):Int)≤_ ∧ _<((10^h:Nat):Int)
    omega
  have time := clockSum room hi
  rw [point,Clock.step D fit v,point,← Nat.add_assoc (10^h-10000)]
  congr 1
  rw [Clock.trial,if_pos (by omega),Int.toNat_natCast]
  unfold credit cost at *
  by_cases small : x<10000
  · have b := below room small
    simp only [if_pos small] at *
    omega
  have b := clockSum (i:= x-10000) room (by omega)
  rw [show 10^h-10000+(x-10000)=10^h-20000+x by omega] at b
  simp only [if_neg small] at *
  omega

theorem endEq {t w : Nat} (room : 20000≤10^h) (hi : i+t=10000)
    (hx : x=20000+w) : point h i x= Terminal.mark D h t w := by
  unfold point Clock.pos Terminal.mark
  change (((((10^h-10000+i+1)*10^h:Nat):Int)-1-((10^h-20000+x:Nat):Int)).toNat)=
    (10^h-t)*10^h-1-w
  rw [Nat.succ_mul (10^h-10000+i),show 10^h-10000+i=10^h-t by omega]
  omega

end Classification.Decimal.Window
end

-- Classification.Decimal.Run
section
namespace Classification.Decimal.Window
variable {s : Scale} {i x u : Nat}

theorem runSound {n : Nat} {f : Nat → Nat → Bool} (room : 20000≤10^s.h)
    (lim : i+n≤10000) (g : run f n i x= true)
    (hit : D.Reaches (Clock.drift D s.h 2) u (point s.h i x)) :
    ∃ j y, f j y= true ∧ D.Reaches (Clock.drift D s.h 2) u (point s.h j y) := by
  induction n generalizing i x with
  | zero => exact ⟨i,x,g,hit⟩
  | succ n ih =>
    rw [run] at g
    split at g
    next small =>
      obtain ⟨costOk,next⟩ := Bool.and_eq_true _ _ |>.mp g
      have eq := localStep room s.large (by omega : i<10000) small (of_decide_eq_true costOk)
      exact ih (i:= i+1) (by omega) next (D.reachTrans hit ⟨1,eq⟩)
    exact ⟨i,x,g,hit⟩

theorem endpointSound (room : 20000≤10^s.h)
    (g : endpoint i x= true)
    (hit : D.Reaches (Clock.drift D s.h 2) u (point s.h i x)) : Marks s u := by
  have h (t w : Nat) (time : i+t=10000) (out : x=20000+w) : Hit s u t w := by
    rw [endEq room time out] at hit
    exact hit
  simp only [endpoint,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at g
  rcases g with ((((g|g)|g)|g)|g)|g
  · exact .inl (h 672 0 (by omega) (by omega))
  · exact .inr (.inl (h 742 3 (by omega) (by omega)))
  · exact .inr (.inr (.inl (h 744 10 (by omega) (by omega))))
  · exact .inr (.inr (.inr (.inl (h 746 16 (by omega) (by omega)))))
  · exact .inr (.inr (.inr (.inr (.inl (h 747 3 (by omega) (by omega))))))
  · exact .inr (.inr (.inr (.inr (.inr (h 762 6 (by omega) (by omega))))))

theorem segment {n j : Nat} {L : List Nat} (room : 20000≤10^s.h)
    (lim : i+n≤10000) (g : run (arrives j L) n i x= true)
    (hit : D.Reaches (Clock.drift D s.h 2) u (point s.h i x)) :
    ∃ y∈L, D.Reaches (Clock.drift D s.h 2) u (point s.h j y) := by
  obtain ⟨k,y,check,reach⟩ := runSound room lim g hit
  simp only [arrives,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at check
  rw [check.1] at reach
  exact ⟨y,check.2,reach⟩


end Classification.Decimal.Window
end

-- Classification.Decimal.WindowCheck
section
namespace Classification.Decimal.Window



/-- Each handoff list contains all states surviving from the previous
    checkpoint. The three short stages leave six trajectories. -/
def at32 : List Nat :=
  [10017,10023,10038,10045,10048,10066,10071,10074,10078,10087,10098,
   10099,10107,10110,10111,10114,10122,10123,10125,10129,10135,10146,
   10156,10161,10164,10168,10206,10210,10213,10218,10219,10221,10225]

def at256 : List Nat :=
  [10304,10332,10400,10416,10424,10590,10631,10802,10977,10997,11001,
   11007,11010,11012,11016,11102,11103,11105,11108]

def at1000 : List Nat :=
  [10961,10965,10967,10971,10982,10986]

def at5000 : List Nat :=
  [14961,14965,14967,14971,14982,14986]

def batch : Bool :=
  ((List.range' 9675 370).all fun x => x%3==0 || run (arrives 32 at32) 32 0 x) &&
  (at32.all fun x => run (arrives 256 at256) 224 32 x) &&
  (at256.all fun x => run (arrives 1000 at1000) 744 256 x) &&
  (at1000.all fun x => run (arrives 5000 at5000) 4000 1000 x) &&
  (at5000.all fun x => run endpoint 5000 5000 x)

/- Separate kernel checks bound the memory used for reduction. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem stage1 :
    ((List.range' 9675 370).all fun x => x%3==0 || run (arrives 32 at32) 32 0 x)= true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem stage2 :
    (at32.all fun x => run (arrives 256 at256) 224 32 x)= true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem stage3 :
    (at256.all fun x => run (arrives 1000 at1000) 744 256 x)= true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem stage4 :
    (at1000.all fun x => run (arrives 5000 at5000) 4000 1000 x)= true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem stage5 :
    (at5000.all fun x => run endpoint 5000 5000 x)= true := by
  decide +kernel

theorem checked : batch= true := by
  rw [batch,stage1,stage2,stage3,stage4,stage5]
  rfl

end Classification.Decimal.Window
end

-- Classification.Decimal.Window
section
namespace Classification.Decimal.Window

variable {x u : Nat} {s : Scale}

theorem checkedMarks (lo : 9675≤ x) (hi : x≤10044) (unit : x%3≠0)
    (hit : D.Reaches (Clock.drift D s.h 2) u (point s.h 0 x)) : Marks s u := by
  have room : 20000≤10^s.h := s.high
  have g := checked
  simp only [batch,Bool.and_eq_true,List.all_eq_true] at g
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := g
  have start := a x (List.mem_range'_1.mpr (by omega))
  rw [Bool.or_eq_true,beq_iff_eq] at start
  obtain ⟨v,l,h⟩ := segment room (by decide) (start.resolve_left unit) hit
  obtain ⟨w,m,j⟩ := segment room (by decide) (b v l) h
  obtain ⟨y,n,k⟩ := segment room (by decide) (c w m) j
  obtain ⟨z,o,r⟩ := segment room (by decide) (d y n) k
  obtain ⟨i,x,t,p⟩ := runSound room (by decide) (e z o) r
  exact endpointSound room t p

private theorem physical (P i w y : Nat) (e : w+1+y= P) :
    ((((i+1)*P:Nat):Int)-1-(w:Int)).toNat= i*P+y := by
  rw [Nat.succ_mul i];omega

private theorem geom (h U V N x : Nat) (cap : x≤ N) (balance : N+1= V) (room : V≤10^h) :
    Clock.pos D h (10^h-U+0) ((10^h-V+x:Nat):Int)=(10^h-U)*10^h+(N-x) :=
  physical (10^h) (10^h-U) (10^h-V+x) (N-x) (by omega)

theorem pointEq (s : Scale) (hi : x≤10044) :
    point s.h 0 x=(10^s.h-10000)*10^s.h+(19999-x) := by
  have := s.high
  exact geom s.h 10000 20000 19999 x (by omega) (by decide) (by omega)

theorem eligibleAt (s : Scale) (hi : x≤10044) (unit : ¬3 ∣ point s.h 0 x+Clock.drift D s.h 2) :
    x%3≠0 := by
  have pow : 10^s.h%3=1 := by
    obtain ⟨k,t⟩ := D.congrS (10^s.h)
    rw [show D.s (10^s.h)=1 from D.powSum _] at t
    change 10^s.h=1+9*k at t
    omega
  have g := Nat.mul_mod (10^s.h-10000) (10^s.h) 3
  rw [pow,Nat.mul_one,Nat.mod_mod] at g
  have := s.high
  have := s.large
  rw [pointEq s hi,Nat.dvd_iff_mod_eq_zero] at unit
  change ¬((10^s.h-10000)*10^s.h+(19999-x)+(10^s.h-9*s.h-2))%3=0 at unit
  omega

theorem fromWindow (lo : 9675≤ x) (hi : x≤10044)
    (unit : decLabel ((u+Clock.drift D s.h 2)%9)=1)
    (hit : D.Reaches (Clock.drift D s.h 2) u (point s.h 0 x)) : Marks s u := by
  refine checkedMarks lo hi (eligibleAt s hi ?_) hit
  obtain ⟨j,eq⟩ := hit
  have h : decLabel ((point s.h 0 x+Clock.drift D s.h 2)%9)=1 := by
    rw [← eq,← Gate.termIter,table10.invariant (by decide : 2≤ D.b) (by decide)
        (by decide : 9 ∣ D.b-1)]
    exact unit
  rw [decimalLabel] at h
  intro e
  have := Nat.dvd_gcd e (by decide : 3 ∣ 9)
  rw [h] at this
  omega

end Classification.Decimal.Window
end

-- Classification.Decimal.Highest
section
namespace Classification.Decimal.Ascend

variable {C i x : Nat}

private theorem divMono {u v : Nat} (g : u≤ v) (m : Nat) : u/10^m≤ v/10^m := by
  apply (Nat.le_div_iff_mul_le (by exact D.pow_pos m : 0<10^m)).mpr
  exact Nat.le_trans (Nat.div_mul_le_self _ _) g

/-- A separation at order k implies a highest differing digit. -/
theorem highest {i x k : Nat} (gap : i/10^k < x/10^k) :
    ∃ m≥ k, i/10^m < x/10^m ∧ i/10^(m+1)= x/10^(m+1) := by
  have pos : 0<10^k := D.pow_pos _
  have small : 10^k≤ x := by
    have := (Nat.le_div_iff_mul_le pos).mp (Nat.lt_of_le_of_lt (Nat.zero_le _) gap)
    rwa [Nat.one_mul] at this
  have less : i< x := by
    by_cases h : x≤ i
    · have := divMono h k;omega
    omega
  by_cases e : i/10^(k+1)= x/10^(k+1)
  · exact ⟨k,Nat.le_refl _,gap,e⟩
  have g := divMono (Nat.le_of_lt less) (k+1)
  obtain ⟨m,h,l,r⟩ := highest (k:= k+1) (i:= i) (x:= x) (by omega)
  exact ⟨m,by omega,l,r⟩
termination_by x-k
decreasing_by
  have : k<10^k := D.grows k
  omega

theorem digitBetween {p q : Nat} (lt : p< q) (same : p/10= q/10) :
    D.s (p+1)= D.s p+1 ∧ D.s (p+1)≤ D.s q := by
  have step : p%10+1<10 := by omega
  have f : D.s (p+1)= D.s (p/10)+(p%10+1) := by
    rw [show p+1=10*(p/10)+(p%10+1) by omega]
    exact D.digit _ _ step
  have g : D.s p= D.s (p/10)+p%10 := D.s_div _
  have l : D.s q= D.s (q/10)+q%10 := D.s_div _
  rw [same] at f g
  omega

theorem chooseBoundary (align : 100 ∣ C) (early : i< C) (top : C≤ x) :
    ∃ m≥2, ∃ B j, 10^m ∣ B ∧ D.s (B-1)+1= D.s B+9*m ∧
      i+1+j= B ∧ j<10^m ∧ B≤ x ∧ D.s B≤ D.s x := by
  have gap : i/10^2< x/10^2 := by
    obtain ⟨q,eq⟩ := align
    change i/100< x/100
    omega
  obtain ⟨m,hm,lt,same⟩ := highest gap
  rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at same
  let Q := 10^m
  let p := i/Q
  have pos : 0< Q := D.pow_pos m
  obtain ⟨add,upper⟩ := digitBetween lt same
  have d : i= p*Q+i%Q := by unfold p;rw [Nat.mul_comm,Nat.div_add_mod]
  have lo := Nat.mod_lt i pos
  have e : (p+1)*Q≤ x := (Nat.le_div_iff_mul_le pos).mp lt
  have f : D.s ((p+1)*Q)= D.s (p+1) := by
    have g : D.s ((p+1)*Q+0)= D.s (p+1)+D.s 0 := D.prefixSum _ m _ pos
    simpa only [Nat.add_zero,D.s_zero] using g
  refine ⟨m,hm,(p+1)*Q,Q-1-i%Q,⟨p+1,Nat.mul_comm _ _⟩,?_,?_,?_,e,?_⟩
  · have g : D.s (p*Q+(Q-1))= D.s p+D.s (Q-1) :=
      D.prefixSum _ m _ (by change Q-1< Q;omega)
    have h : D.s (Q-1-0)+D.s 0=9*m := D.complement m 0 pos
    rw [Nat.sub_zero,D.s_zero] at h
    rw [f,Nat.succ_mul,show p*Q+Q-1= p*Q+(Q-1) by omega,g]
    change D.s (p+1)= D.s p+1 at add
    omega
  · rw [Nat.succ_mul];omega
  · change Q-1-i%Q< Q;omega
  rw [f]
  have h : D.s x= D.s (x/Q)+D.s (x%Q) := D.splitDigit x m
  change D.s (p+1)≤ D.s (x/Q) at upper
  omega

end Classification.Decimal.Ascend
end

-- Classification.Decimal.Boundary
section
namespace Classification.Decimal.Ascend
variable {c C K i x y r : Nat}

/-- K is the digit weight lost on carrying into C. -/
structure Boundary (C K : Nat) : Prop where
  above : ∀ x<100, D.s (C+x)= D.s C+D.s x
  room : 18≤ K → 100≤ C
  below : 18≤ K → ∀ r<100, D.s (C-1-r)+D.s r+1= D.s C+K
  multiple : K%9=0

theorem zero : Boundary 0 0 := by
  refine ⟨?_,by omega,by intro;omega,by decide⟩
  intro x _
  rw [Nat.zero_add,D.s_zero,Nat.zero_add]

theorem boundary (align : 100 ∣ C) (pos : 0< C) (drop : D.s (C-1)+1= D.s C+K) :
    Boundary C K := by
  obtain ⟨q,eq⟩ := align
  have high : 100≤ C := by omega
  refine ⟨?_,fun _ => high,?_,?_⟩
  · intro x hx
    have g : D.s (q*100+x)= D.s q+D.s x := D.prefixSum q 2 _ hx
    have h : D.s (q*100+0)= D.s q+D.s 0 := D.prefixSum q 2 _ (by decide)
    rw [Nat.add_zero,D.s_zero,Nat.add_zero] at h
    rw [show C= q*100 by omega,h,g]
  · intro _ r hr
    have h (z : Nat) (hz : z<100) : D.s (C-1-z)+D.s z= D.s (q-1)+18 := by
      have g : D.s (99-z)+D.s z=18 := D.complement 2 _ hz
      have f : D.s ((q-1)*100+(99-z))= D.s (q-1)+D.s (99-z) :=
        D.prefixSum (q-1) 2 _ (by change _<100;omega)
      rw [show C-1-z=(q-1)*100+(99-z) by omega,f,Nat.add_assoc,g]
    have e := h 0 (by decide)
    rw [Nat.sub_zero,D.s_zero] at e
    have := h r hr
    omega
  have := residue C
  have := residue (C-1)
  omega

theorem repairPhase (ph : allowed c i x= true)
    (eq : x+D.s x+c+1+r= D.s i) (carry : K%9=0)
    (e : y+r+D.s r+D.s (i+1)+2= K+c) : allowed c (i+2) y= true := by
  have := residue x
  have := residue i
  have := residue r
  have := residue (i+1)
  simp only [allowed,decide_eq_true_eq] at *
  omega

end Classification.Decimal.Ascend
end

-- Classification.Decimal.Trial
section
namespace Classification.Decimal.Ascend

def threshold (i : Nat) := if i≤11 then 5 else 18

def canReturn (K c t r : Nat) : Bool :=
  decide (18≤ K) && decide (t+1≤23) && decide (r<100) &&
  decide (r+sum r+sum t+2+threshold (t+1)≤ K+c)

/-- Stop at the first exit or at clock 100. -/
def inspect (c K : Nat) : Nat → Nat → Nat → Bool
  | 0,_,x => decide (100≤ x)
  | n+1,i,x =>
    if 100≤ x then true
    else if sum i≤ x+sum x+c then inspect c K n (i+1) (x+sum x+c-sum i)
    else canReturn K c (i+1) (sum i-(x+sum x+c)-1)

def weight (c i x : Nat) :=
  if threshold i≤ x ∨ i≤1 ∨ (i=2 ∧ 3≤ c) then 0
  else if i≤3 then 18 else if i≤4 then 27 else 36

def table (c : Nat) : Bool :=
  (List.range 24).all fun i => (List.range 27).all fun x =>
    !(allowed c i x && decide (i≤11 ∨ threshold i≤ x)) ||
      inspect c (weight c i x) (100-i) i x

set_option maxHeartbeats 6000000 in
theorem tables : table 2= true ∧ table 3= true ∧ table 4= true ∧ table 5= true := by
  decide +kernel

variable {c K i x y : Nat}

/-- A verified local path ending either above the next boundary or
    with a short downward exit and an explicit budget for recovery. -/
inductive Trial (c K : Nat) : Nat → Nat → Prop
  | top {i x : Nat} (time : i≤100) (high : 100≤ x) : Trial c K i x
  | step {i x y : Nat} (time : i<100) (size : x<100) (eq : y+D.s i= x+D.s x+c)
      (later : Trial c K (i+1) y) : Trial c K i x
  | dip {i x r : Nat} (size : x<100) (eq : x+D.s x+c+1+r= D.s i)
      (positive : 18≤ K) (time : i+2≤23) (low : r<100)
      (budget : r+D.s r+D.s (i+1)+2+threshold (i+2)≤ K+c) : Trial c K i x

theorem sound {n : Nat} (time : i+n=100) (check : inspect c K n i x= true) :
    Trial c K i x := by
  induction n generalizing i x with
  | zero =>
    rw [inspect] at check
    exact .top (by omega) (of_decide_eq_true check)
  | succ n ih =>
    rw [inspect] at check
    split at check
    next big => exact .top (by omega) big
    next small =>
      have t : i<100 := by omega
      have u : x<100 := by omega
      split at check
      next le =>
        refine .step t u ?_ (ih (by omega) check)
        rw [digit t,digit u];omega
      next neg =>
        let r := sum i-(x+sum x+c)-1
        change canReturn K c (i+1) r= true at check
        simp only [canReturn,Bool.and_eq_true,decide_eq_true_eq] at check
        obtain ⟨⟨⟨hk,hi⟩,hr⟩,budget⟩ := check
        refine .dip u ?_ hk hi hr ?_
        · rw [digit t,digit u];unfold r;omega
        rw [digit hr,digit (show i+1<100 by omega)]
        exact budget

theorem checked (hc : 2≤ c ∧ c≤5) (hi : i≤23) (hx : x<27)
    (ph : allowed c i x= true) (ok : i≤11 ∨ threshold i≤ x) :
    Trial c (weight c i x) i x := by
  have g : table c= true := by
    rcases (show c=2 ∨ c=3 ∨ c=4 ∨ c=5 by omega) with rfl|rfl|rfl|rfl
    · exact tables.1
    · exact tables.2.1
    · exact tables.2.2.1
    exact tables.2.2.2
  simp only [table,List.all_eq_true,List.mem_range] at g
  have test := g i (by omega) x hx
  rw [ph,decide_eq_true ok] at test
  apply sound (n:=100-i) (by omega)
  exact test

/-- In a 100-word, a successful path with no downward exit is a lower
    comparison for every higher input in the same residue. -/
theorem raise (path : Trial c 0 i x) (le : x≤ y) (eq : x%9= y%9) :
    Trial c 0 i y := by
  induction path generalizing y with
  | top ht hx => exact .top ht (by omega)
  | @step i x z ht hx e _ ih =>
    by_cases big : 100≤ y
    · exact .top (by omega) big
    have phase : D.EqD x y := by
      refine ⟨((x/9:Nat):Int)-((y/9:Nat):Int),?_⟩
      change (x:Int)= y+9*_
      omega
    have f : x+D.s x≤ y+D.s y := D.monotone phase le (by change y<1000;omega)
    let w := y+D.s y+c-D.s i
    apply Trial.step (y:= w) ht (by omega) (by unfold w;omega)
    have := residue x
    have := residue y
    apply ih (by unfold w;omega)
    unfold w;omega
  | dip _ _ hk _ _ _ => omega

theorem direct (hc : 2≤ c ∧ c≤5) (hi : i≤23)
    (ph : allowed c i x= true) (le : threshold i≤ x) :
    Trial c 0 i x := by
  let y := threshold i+(x-threshold i)%9
  have ty : threshold i≤ y := by unfold y;omega
  have small : y<27 := by unfold y threshold;split <;> omega
  have same : y%9= x%9 := by unfold y;omega
  have phase : allowed c i y= true := by
    simp only [allowed,decide_eq_true_eq] at ph ⊢
    omega
  have path := checked hc hi small phase (.inr ty)
  rw [weight,if_pos (.inl ty)] at path
  exact raise path (by unfold y;omega) same

theorem entry (hc : 2≤ c ∧ c≤5) (hi : i≤11) (ph : allowed c i x= true) :
    Trial c (weight c i x) i x := by
  by_cases big : threshold i≤ x
  · rw [weight,if_pos (.inl big)]
    exact direct hc (by omega) ph big
  apply checked hc (by omega) _ ph (.inl hi)
  unfold threshold at big;split at big <;> omega

end Classification.Decimal.Ascend
end

-- Classification.Decimal.Ascent
section
namespace Classification.Decimal.Ascend
variable {a c C K k i x y : Nat}

theorem prepend (bd : Boundary C K) (ht : i<100) (hx : x<100)
    (eq : y+D.s i= x+D.s x+c) (later : Reaches100 c C (i+1) y) :
    Reaches100 c C i x := by
  obtain ⟨j,v,time,high,path⟩ := later
  refine ⟨j,v,time,high,.step (y:= C+y) ?_ path⟩
  rw [bd.above i ht,bd.above x hx];omega

theorem finish (time : i≤100) (high : 100≤ x) : Reaches100 c C i x :=
  ⟨C+i,C+x,by omega,by omega,.refl _ _⟩

theorem directExit (bd : Boundary C K) (t : Trial c 0 i x) : Reaches100 c C i x := by
  induction t with
  | top time high => exact finish time high
  | step time size eq _ ih => exact prepend bd time size eq ih
  | dip _ _ hk _ _ _ => omega

theorem lift (base : 2≤ c ∧ c≤5) (bd : Boundary C K)
    (budget : k≤ K) (t : Trial c k i x) (ph : allowed c i x= true) :
    Reaches100 c C i x := by
  induction t with
  | top time high => exact finish time high
  | step time size eq _ ih =>
    exact prepend bd time size eq (ih (nextPhase ph eq))
  | @dip i x r size eq pos time low cost =>
    have big : 18≤ K := by omega
    have room := bd.room big
    let y := K+c-(r+D.s r+D.s (i+1)+2)
    have good : threshold (i+2)≤ y := by unfold y;omega
    have e : y+r+D.s r+D.s (i+1)+2= K+c := by unfold y;omega
    have py := repairPhase ph eq bd.multiple e
    have next := direct base time py good
    obtain ⟨j,v,final,high,tail⟩ := directExit bd next
    refine ⟨j,v,final,high,.step (y:= C-1-r) ?_ (.step (y:= C+y) ?_ tail)⟩
    · rw [bd.above i (by omega),bd.above x size];omega
    rw [show C+i+1= C+(i+1) by omega,bd.above (i+1) (by omega)]
    have := bd.below big r low
    omega

/-- At the origin, the hypotheses exclude every downward exit. -/
theorem initial (base : 2≤ c ∧ c≤5) (hi : i≤2) (ph : allowed c i x= true)
    (start : i=2 → 3≤ c ∨ 10≤ x) : Reaches100 c 0 i x := by
  have test := entry base (by omega) ph
  have hk : weight c i x=0 := by
    unfold weight threshold
    rw [if_pos (show i≤11 by omega)]
    split <;> omega
  rw [hk] at test
  exact directExit zero test

/-- At order two one may start through clock 3. Order three admits time four
    and all higher orders allow time eleven. -/
theorem aligned (base : 2≤ c ∧ c≤5) (bd : Boundary C K)
    (hk : 18≤ K) (hi : i≤11) (early : K<27 → i≤3) (middle : K<36 → i≤4)
    (ph : allowed c i x= true) : Reaches100 c C i x := by
  refine lift base bd ?_ (entry base hi ph) ph
  unfold weight
  split <;> first | omega | (split <;> first | omega | (split <;> omega))

end Classification.Decimal.Ascend
end

-- Classification.Decimal.Fall
section
namespace Classification.Decimal.Ascend

/-- A ceiling for x+s(x) on the interval [0,v] for v<100.
    A completed lower decimal row contributes at most 11*(v/10)+7. -/
def roof (v : Nat) := 11*(v/10)+max (if v<10 then 0 else 7) (2*(v%10))

theorem roofBound {x v : Nat} (le : x≤ v) (small : v<100) :
    x+D.s x≤ roof v := by
  rw [digit (by omega : x<100)]
  unfold roof sum
  by_cases h : x/10= v/10 <;> split <;> omega

/-- Charge the clock digit at the falling input, before permitting
    a fresh deficit. The ordinary continuation pays the same cost. -/
def scan (K V : Nat) : Nat → Nat → Bool
  | 0,y => decide (y≤ V)
  | j+1,y =>
    decide (y≤ V) && scan K V j (max (K-2) (roof y) - (2+dig j))

structure Ceiling (K N V : Nat) (f : Nat → Nat) : Prop where
  bound : ∀ i≤ N, f i≤ V
  fall : ∀ i< N, K≤ f i+4+D.s i
  stay : ∀ i< N, ∀ r≤ f (i+1), r+D.s r≤ f i+2+D.s i

theorem scanSound {K N V y : Nat} (small : V<100) (len : N≤1000)
    (g : scan K V N y= true) : ∃ f, Ceiling K N V f ∧ f N= y := by
  induction N generalizing y with
  | zero =>
    rw [scan] at g
    exact ⟨fun _ => y,⟨fun _ _ => of_decide_eq_true g,by intro;omega,by intro;omega⟩,rfl⟩
  | succ j ih =>
    rw [scan,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨f,h,e⟩ := ih (by omega) g.2
    let F := fun i => if i≤ j then f i else y
    refine ⟨F,⟨?_,?_,?_⟩,by unfold F;rw [if_neg (by omega)]⟩
    · intro i hi
      unfold F;split
      next a => exact h.bound i a
      exact g.1
    · intro i hi
      rw [show F i= f i by unfold F;rw [if_pos (by omega)]]
      by_cases eq : i= j
      · subst i
        rw [digEq j (by omega)]
        omega
      exact h.fall i (by omega)
    intro i hi r hr
    rw [show F i= f i by unfold F;rw [if_pos (by omega)]]
    by_cases eq : i= j
    · subst i
      rw [show F (j+1)= y by unfold F;rw [if_neg (by omega)]] at hr
      have := roofBound hr (by omega)
      rw [digEq j (by omega)]
      omega
    rw [show F (i+1)= f (i+1) by unfold F;rw [if_pos (by omega)]] at hr
    exact h.stay i (by omega) r hr

set_option maxRecDepth 4096 in
theorem smallOrders : (∃ f, Ceiling 18 100 21 f) ∧ (∃ f, Ceiling 27 1000 58 f) := by
  obtain ⟨f,h,_⟩ := scanSound (by decide : 21<100) (by decide : 100≤1000)
    (by decide +kernel : scan 18 21 100 0= true)
  obtain ⟨g,t,_⟩ := scanSound (by decide : 58<100) (by decide : 1000≤1000)
    (by decide +kernel : scan 27 58 1000 0= true)
  exact ⟨⟨f,h⟩,⟨g,t⟩⟩

/-- If a deficit stays nonnegative, its upper bound must drop
    according to this list of strict post-boundary tests. -/
inductive PostSteps (K : Nat) : Nat → Nat → Nat → Prop
  | done {i v} (small : v<100) (drop : roof v+D.s i< K+1) : PostSteps K i v 1
  | step {i v w n} (small : v<100) (drop : roof v+D.s i≤ K+1+w)
      (rest : PostSteps K (i+1) w n) : PostSteps K i v (n+1)

private theorem clear18 : PostSteps 18 0 21 3 := by
  refine .step (w:=10) (by decide) ?_ (.step (w:=0) (by decide) ?_ (.done (by decide) ?_))
  all_goals rw [digit (by decide)] <;> decide

private theorem clear27 : PostSteps 27 0 58 4 := by
  refine .step (w:=43) (by decide) ?_ (.step (w:=24) (by decide) ?_
    (.step (w:=4) (by decide) ?_ (.done (by decide) ?_)))
  all_goals rw [digit (by decide)] <;> decide

variable {C K c i x y j n m V N : Nat} {f : Nat → Nat}

/-- Complementation on the full word behind an aligned boundary. -/
theorem leftDigits (align : 10^m ∣ C) (pos : 0< C) (small : x<10^m) :
    D.s (C-1-x)+D.s x= D.s (C-1) := by
  obtain ⟨q,eq⟩ := align
  have qp : 0< q := by
    by_cases z : q=0
    · rw [z,Nat.mul_zero] at eq;omega
    omega
  have b : C=(q-1)*10^m+10^m := by
    rw [← Nat.succ_mul,show (q-1).succ= q by omega,Nat.mul_comm];exact eq
  have g (r : Nat) (hr : r<10^m) : D.s (C-1-r)+D.s r= D.s (q-1)+9*m := by
    have t : D.s (10^m-1-r)+D.s r=9*m := D.complement m r hr
    have f : D.s ((q-1)*10^m+(10^m-1-r))= D.s (q-1)+D.s (10^m-1-r) :=
      D.prefixSum (q-1) m _ (by change _<10^m;omega)
    rw [show C-1-r=(q-1)*10^m+(10^m-1-r) by omega,f,Nat.add_assoc,t]
  have e := g 0 (Nat.pow_pos (by decide))
  rw [Nat.sub_zero,D.s_zero,Nat.add_zero] at e
  exact (g x small).trans e.symm

private theorem smallPost {t : Nat} (align : 10^m ∣ C) (pos : 0< C)
    (bd : D.s (C-1)+1= D.s C+K) (size : 100≤10^m) (hc : 2≤ c)
    (g : PostSteps K t V n) (time : t+n≤100) (le : x≤ V) :
    Return C c (t+n) (C+t) (C-1-x) := by
  have room := Nat.le_of_dvd pos align
  have above (r : Nat) (hr : r<100) : D.s (C+r)= D.s C+D.s r := by
    obtain ⟨q,eq⟩ := align
    rw [eq,Nat.mul_comm]
    have u : D.s (q*10^m+r)= D.s q+D.s r := D.prefixSum q m _ (by change r<10^m;omega)
    have v : D.s (q*10^m+0)= D.s q+D.s 0 := D.prefixSum q m _ (by change 0<10^m;omega)
    rw [Nat.add_zero,D.s_zero,Nat.add_zero] at v
    rw [u,v]
  induction g generalizing x with
  | @done t v small drop =>
    have := roofBound le small
    have := leftDigits align pos (x:= x) (by omega)
    let z := C-1-x+D.s (C-1-x)+c-D.s (C+t)
    have up := above t (by omega)
    refine ⟨C+t+1,z,by omega,by omega,by unfold z;omega,.step ?_ (.refl _ _)⟩
    unfold z;omega
  | @step t v w n small drop rest ih =>
    have low : w<100 := by cases rest <;> assumption
    have := roofBound le small
    have := leftDigits align pos (x:= x) (by omega)
    let z := C-1-x+D.s (C-1-x)+c-D.s (C+t)
    have up := above t (by omega)
    have eq : z+D.s (C+t)= C-1-x+D.s (C-1-x)+c := by unfold z;omega
    by_cases high : C≤ z
    · exact ⟨C+t+1,z,by omega,by omega,high,.step eq (.refl _ _)⟩
    obtain ⟨j,y,prog,lim,ok,path⟩ := ih (x:= C-1-z) (by omega) (by omega)
    rw [show C-1-(C-1-z)= z by omega] at path
    exact ⟨j,y,by omega,by omega,ok,.step eq path⟩

/-- Once the distance is below a boundary, use its decreasing
    clock until the next hit or invoke the post-boundary estimate. -/
theorem waitBelow (hc : 2≤ c) (room : V< C) (fit : V< N)
    (left : ∀ r< N, D.s (C-1-r)+D.s r= D.s (C-1))
    (cap : Ceiling K N V f) (post : ∀ r≤ V, Return C c n C (C-1-r))
    (time : i+j= C) (small : j≤ N) (le : x≤ f j) :
    Return C c n i (C-1-x) := by
  induction j generalizing x i with
  | zero =>
    rw [Nat.add_zero] at time
    rw [time]
    exact post _ (Nat.le_trans le (cap.bound _ small))
  | succ j ih =>
    have h := cap.stay j small x le
    have bx := cap.bound _ small
    have bj := cap.bound j (by omega)
    have g := left x (by omega)
    have e := left j small
    rw [show C-1-j= i by omega] at e
    let z := C-1-x+D.s (C-1-x)+c-D.s i
    have eq : z+D.s i= C-1-x+D.s (C-1-x)+c := by unfold z;omega
    by_cases high : C≤ z
    · exact ⟨i+1,z,by omega,by omega,high,.step eq (.refl _ _)⟩
    obtain ⟨k,y,prog,lim,ok,path⟩ := ih (i:= i+1) (x:= C-1-z) (by omega) (by omega) (by omega)
    rw [show C-1-(C-1-z)= z by omega] at path
    exact ⟨k,y,by omega,lim,ok,.step eq path⟩

theorem fall (hc : 2≤ c) (room : V< C) (fit : V< N)
    (left : ∀ r< N, D.s (C-1-r)+D.s r= D.s (C-1))
    (cap : Ceiling K N V f) (post : ∀ r≤ V, Return C c n C (C-1-r))
    (drop : D.s (C-1)+1= D.s C+K)
    (time : i+1+j= C) (small : j< N) (high : C≤ x) (digitBound : D.s C≤ D.s x) :
    Return C c n i x := by
  have e := left j small
  rw [show C-1-j= i by omega] at e
  have := cap.fall j small
  have := cap.bound j (by omega)
  let z := x+D.s x+c-D.s i
  have eq : z+D.s i= x+D.s x+c := by unfold z;omega
  by_cases ok : C≤ z
  · exact ⟨i+1,z,by omega,by omega,ok,.step eq (.refl _ _)⟩
  obtain ⟨k,y,prog,lim,top,path⟩ := waitBelow hc room fit left cap post time
    (Nat.le_of_lt small) (x:= C-1-z) (by omega)
  rw [show C-1-(C-1-z)= z by omega] at path
  exact ⟨k,y,by omega,lim,top,.step eq path⟩

theorem smallFall (hc : 2≤ c) (order : m=2 ∨ m=3)
    (align : 10^m ∣ C) (drop : D.s (C-1)+1= D.s C+9*m)
    (time : i+1+j= C) (small : j<10^m) (high : C≤ x) (digitBound : D.s C≤ D.s x) :
    Return C c (if m=2 then 3 else 4) i x := by
  have pos : 0< C := by omega
  have sz := Nat.le_of_dvd pos align
  rcases order with rfl|rfl
  · obtain ⟨f,g⟩ := smallOrders.1
    change 100≤ C at sz
    exact fall hc (by omega : 21< C) (by decide) (fun _ h => leftDigits align pos h)
      g (fun _ h => smallPost align pos drop (by decide) hc clear18 (by decide) h)
      drop time small high digitBound
  obtain ⟨f,g⟩ := smallOrders.2
  change 1000≤ C at sz
  exact fall hc (by omega : 58< C) (by decide) (fun _ h => leftDigits align pos h)
    g (fun _ h => smallPost align pos drop (by decide) hc clear27 (by decide) h)
    drop time small high digitBound

end Classification.Decimal.Ascend
end

-- Classification.Decimal.Advance
section
namespace Classification.Decimal.Ascend
variable {c C i x y E : Nat}

theorem shift {t v : Nat} (ph : allowed c (C+t) (C+v)= true) : allowed c t v= true := by
  have g : (C+t+1+8*(C+v+c))%3=(t+1+8*(v+c))%3 := by omega
  unfold allowed at *
  rw [g] at ph
  exact ph

/-- Waiting at boundaries of order at least four. -/
def LargeFall (c : Nat) :=
  ∀ {m C i x j : Nat}, 4≤ m → 10^m ∣ C → D.s (C-1)+1= D.s C+9*m →
    i+1+j= C → j<10^m → C≤ x → D.s C≤ D.s x → Return C c 11 i x

/-- A reached aligned boundary. If the clock is already past it,
    the available carry weight controls the allowed delay. -/
def Ready (C i x : Nat) := 100 ∣ C ∧ C≤ x ∧
  (i≤ C ∨ ∃ K, Boundary C K ∧ 18≤ K ∧ i≤ C+11 ∧ (K<27 → i≤ C+3) ∧ (K<36 → i≤ C+4))

theorem waitStep (large : LargeFall c) (hc : 2≤ c)
    (align : 100 ∣ C) (early : i< C) (high : C≤ x) :
    ∃ B j y, B≤ x ∧ i< j ∧ Path c i x j y ∧ Ready B j y := by
  obtain ⟨m,hm,B,t,dvd,loss,eq,lt,top,dig⟩ := chooseBoundary align early high
  have a : 100 ∣ B := Nat.dvd_trans (Nat.pow_dvd_pow 10 hm) dvd
  have bd := boundary a (by omega) loss
  have wait : Return B c (if m=2 then 3 else if m=3 then 4 else 11) i x := by
    by_cases big : 4≤ m
    · rw [if_neg (by omega),if_neg (by omega)]
      exact large big dvd loss eq lt top dig
    rw [show (if m=2 then 3 else if m=3 then 4 else 11)=(if m=2 then 3 else 4) by split <;> simp_all <;> omega]
    exact smallFall hc (by omega) dvd loss eq lt top dig
  obtain ⟨j,y,p,lim,high,path⟩ := wait
  refine ⟨B,j,y,top,p,path,a,high,.inr ⟨9*m,bd,by omega,?_,?_,?_⟩⟩ <;>
    (split at lim <;> first | omega | (split at lim <;> omega))

theorem atBoundary (base : 2≤ c ∧ c≤5) (r : Ready C i x) (now : C≤ i)
    (ph : allowed c i x= true) :
    ∃ j y, j≤ C+100 ∧ C+100≤ y ∧ Path c i x j y := by
  obtain ⟨align,high,time⟩ := r
  let t := i-C
  let v := x-C
  have ti : C+t= i := Nat.add_sub_of_le now
  have vx : C+v= x := Nat.add_sub_of_le high
  have loc : allowed c t v= true := shift (C:= C) (by rw [ti,vx];exact ph)
  have hit : Reaches100 c C t v := by
    rcases time with ontime|⟨K,bd,hk,lim,prompt,mid⟩
    · have bd : ∃ K, Boundary C K := by
        by_cases z : C=0
        · exact ⟨0,by rw [z];exact zero⟩
        have g := D.nextDigit (C-1)
        rw [Nat.sub_add_cancel (by omega : 1≤ C)] at g
        exact ⟨D.s (C-1)+1-D.s C,boundary align (by omega) (by omega)⟩
      obtain ⟨K,b⟩ := bd
      apply lift base b _ (entry base (by omega) loc) loc
      rw [weight,if_pos (by omega)]
      omega
    exact aligned base bd hk (by omega) (by omega) (by omega) loc
  unfold Reaches100 at hit
  rw [ti,vx] at hit
  exact hit

theorem advance (base : 2≤ c ∧ c≤5) (large : LargeFall c)
    (align : 100 ∣ E) (small : x< E) (r : Ready C i x) (ph : allowed c i x= true) :
    ∃ B j y, i< j ∧ j≤ E ∧ Path c i x j y ∧ Ready B j y := by
  have hc := base.1
  have jump {B : Nat} (d : 100 ∣ B) (l : B< E) : B+100≤ E := by
    obtain ⟨u,h⟩ := d
    obtain ⟨v,g⟩ := align
    omega
  have wait {B : Nat} (d : 100 ∣ B) (before : i< B) (hit : B≤ x) :
      ∃ B j y, i< j ∧ j≤ E ∧ Path c i x j y ∧ Ready B j y := by
    obtain ⟨Y,j,y,lim,p,g,h⟩ := waitStep large hc d before hit
    have := jump h.1 (by omega)
    refine ⟨Y,j,y,p,?_,g,h⟩
    rcases h.2.2 with lt|⟨_,_,_,lt,_⟩ <;> omega
  by_cases early : i< C
  · exact wait r.1 early r.2.1
  have d := Nat.dvd_add r.1 (Nat.dvd_refl 100)
  by_cases ahead : C+100≤ x
  · apply wait d _ ahead
    rcases r.2.2 with lt|⟨_,_,_,lt,_⟩ <;> omega
  obtain ⟨j,y,t,high,path⟩ := atBoundary base r (by omega) ph
  have := r.2.1
  exact ⟨C+100,j,y,path.strict (by omega),Nat.le_trans t (jump r.1 (by omega)),path,
    d,high,.inl t⟩

theorem attain {C i x : Nat} (base : 2≤ c ∧ c≤5) (large : LargeFall c)
    (align : 100 ∣ E) (time : i≤ E) (r : Ready C i x) (ph : allowed c i x= true) :
    ∃ j y, j≤ E ∧ E≤ y ∧ Path c i x j y := by
  by_cases high : E≤ x
  · exact ⟨i,x,time,high,.refl _ _⟩
  obtain ⟨B,j,y,prog,lim,p,next⟩ := advance base large align (by omega) r ph
  obtain ⟨k,z,b,g,t⟩ := attain base large align lim next (p.phase ph)
  exact ⟨k,z,b,g,p.trans t⟩
termination_by E-i
decreasing_by omega

theorem lower (base : 2≤ c ∧ c≤5) (large : LargeFall c) (align : 100 ∣ E)
    (positive : 0< E) (hi : i≤2) (ph : allowed c i x= true)
    (start : i=2 → 3≤ c ∨ 10≤ x) :
    ∃ j y, j≤ E ∧ E≤ y ∧ Path c i x j y := by
  obtain ⟨j,y,t,top,path⟩ := initial base hi ph start
  rw [Nat.zero_add,Nat.zero_add] at path
  have first : Ready 100 j y := ⟨Nat.dvd_refl _,by omega,.inl (by omega)⟩
  have e := Nat.le_of_dvd positive align
  obtain ⟨k,z,b,g,p⟩ := attain base large align (by omega : j≤ E) first (path.phase ph)
  exact ⟨k,z,b,g,path.trans p⟩

end Classification.Decimal.Ascend
end

-- Classification.Decimal.Reverse
section
namespace Classification.Decimal.Ascend

def fullRow (q : Nat) := 10*q+dig q+18

/-- The current position and the three preceding complete rows of ten
    dominate all earlier positions below 2000. -/
def cap (x : Nat) :=
  max (x+dig x) (max (fullRow (x/10-1)) (max (fullRow (x/10-2)) (fullRow (x/10-3))))

def revCheck (H V loss : Nat) : Nat → Nat → Bool
  | 0,y => decide (y≤ V)
  | i+1,y => decide (y≤ V) && revCheck H V loss i (max H (cap y-(dig i+loss)))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem words :
    revCheck 100 148 2 1000 148= true ∧
    revCheck 100 224 1 1000 224= true ∧
    revCheck 1000 1287 1 1000 1287= true := by decide +kernel

variable {x v H V L N y : Nat}

theorem capBound (le : x≤ v) (lim : v<2000) : x+D.s x≤ cap v := by
  have h : D.s x= D.s (x/10)+x%10 := D.s_div _
  have k : D.s v= D.s (v/10)+v%10 := D.s_div _
  have full : x+D.s x≤ fullRow (x/10) := by
    unfold fullRow
    rw [← digEq (x/10) (by omega)]
    omega
  have g : D.s x≤28 := by
    have e : D.s x= D.s (x/1000)+D.s (x%1000) := D.splitDigit x 3
    rw [D.small (x/1000) (by change _<10;omega)] at e
    have : D.s (x%1000)≤27 := D.lowDigits 3 _ (by change _<1000;omega)
    omega
  unfold cap
  rw [← digEq v (by omega)]
  by_cases small : x+D.s x≤ v+D.s v
  · exact Nat.le_trans small (Nat.le_max_left _ _)
  have sep : x/10= v/10-1 ∨ x/10= v/10-2 ∨ x/10= v/10-3 := by
    by_cases eq : x/10= v/10
    · rw [eq] at h;omega
    omega
  rcases sep with e|e|e <;> rw [e] at full <;> omega

/-- A word starting at y in reverse time. Its last value may be
    smaller than its first, so it can be repeated at aligned clocks. -/
theorem revSound (small : V<2000) (floor : H≤ y) (len : N≤1000)
    (check : revCheck H V L N y= true) :
    ∃ f : Nat → Nat, f N= y ∧ (∀ i≤ N, H≤ f i ∧ f i≤ V) ∧
      ∀ i< N, ∀ x≤ f (i+1), x+D.s x≤ f i+D.s i+L := by
  induction N generalizing y with
  | zero =>
    rw [revCheck] at check
    exact ⟨fun _ => y,rfl,fun _ _ => ⟨floor,of_decide_eq_true check⟩,by intro;omega⟩
  | succ j ih =>
    rw [revCheck,Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨f,e,h,g⟩ := ih (Nat.le_max_left _ _) (by omega) check.2
    let F := fun i => if i≤ j then f i else y
    refine ⟨F,by unfold F;rw [if_neg (by omega)],?_,?_⟩
    · intro i _
      unfold F;split
      next l => exact h i l
      exact ⟨floor,check.1⟩
    intro i hi x hx
    rw [show F i= f i by unfold F;rw [if_pos (by omega)]]
    by_cases eq : i= j
    · subst i
      rw [show F (j+1)= y by unfold F;rw [if_neg (by omega)]] at hx
      have := capBound hx (by omega)
      rw [digEq j (by omega)]
      omega
    rw [show F (i+1)= f (i+1) by unfold F;rw [if_pos (by omega)]] at hx
    exact g i (by omega) x hx

theorem cyclic (small : V<2000) (floor : H≤ V)
    (check : revCheck H V L 1000 V= true) : D.Rev (-(L:Int)) H V false := by
  obtain ⟨f,e,h,g⟩ := revSound small floor (Nat.le_refl _) check
  intro c hc
  refine ⟨fun i => f (i%1000),?_⟩
  intro i
  have li : i%1000<1000 := by omega
  refine ⟨(h _ (Nat.le_of_lt li)).1,(h _ (Nat.le_of_lt li)).2,?_⟩
  intro x hx _
  have upper : x≤ f (i%1000+1) := by
    by_cases last : i%1000+1=1000
    · rw [last,e];exact Nat.le_trans hx (h ((i+1)%1000) (by omega)).2
    rw [show i%1000+1=(i+1)%1000 by omega];exact hx
  have t := g _ li x upper
  have digitEq : D.s i= D.s (i/1000)+D.s (i%1000) := D.splitDigit i 3
  change ((x+D.s x:Nat):Int)+c≤(f (i%1000):Int)+D.s i
  omega

theorem low : D.Rev (-2) 100 148 false :=
  cyclic (by decide) (by decide) words.1

theorem medium : D.Rev (-1) 100 224 false :=
  cyclic (by decide) (by decide) words.2.1

theorem upper : D.Rev (-1) 1000 1287 false :=
  cyclic (by decide) (by decide) words.2.2

end Classification.Decimal.Ascend
end

-- Classification.Decimal.Long
section
namespace Classification.Decimal.Ascend

/-- A bound for the carry weight at digit length p. The small lengths
    use the checked upper word. For larger p a single coefficient raise
    at the shorter length p/8 suffices for the pivot. -/
private theorem carryWeight (p : Nat) (hp : 12≤ p) :
    D.Rev (-1) (9*p) (10^(p-2)) false := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases small : p≤111
    · have : 10000≤10^(p-2) := Nat.pow_le_pow_right (by decide : 0<10) (by omega : 4≤ p-2)
      exact D.revMono upper (by omega) (by omega) (by omega)
    let t := p/8
    have ht : 12≤ t := by unfold t;omega
    have sizes : t< p ∧ 4*t< p-2 ∧ p<8*(t+1) := by unfold t;omega
    have start : 9*p≤10^t := by
      have g : 300*t+600<10^t := Reverse.growth D t (by omega)
      omega
    have base : D.Rev (-1) (9*t) (10^t) false :=
      D.revMono (ih t sizes.1 ht) (by omega) (by omega) (D.pow_mono (by omega : t-2≤ t))
    have raised : D.Rev 0 (9*t) (10^(4*t)) false :=
      D.boostFour (u:= t) (c:=0) (by omega) (by decide) base
    have pivot : D.Rev (-1) (9*p) (10^t+10^(4*t)) false :=
      D.powPivot (C:=-1) (L:=9*t) t (by change 9*p≤10^t+9*t;omega)
        (by change ((9*t:Nat):Int)+(-1)≤(9*t:Nat);omega) raised
    have d : 2*10^(4*t)<10^(p-2) := D.double sizes.2.1
    have u : 10^t≤10^(4*t) := D.pow_mono (by omega : t≤4*t)
    exact D.revMono pivot (by omega) (by omega) (by omega)

/-- The pivot just above K leaves room for eleven further steps. -/
theorem longCeiling (K : Nat) (big : 1000≤ K) :
    ∃ p V, D.Rev (-2) K V false ∧ V<2*10^p ∧ V+11*(9*p+10)<11*K := by
  obtain ⟨q,lo,hi⟩ := D.ilog K (by omega)
  change 10^q≤ K at lo
  change K<10^(q+1) at hi
  let p := q+1
  have hp : 4≤ p := by
    by_cases small : q≤2
    · have : 10^(q+1)≤1000 := Nat.pow_le_pow_right (by decide : 0<10) (by omega : q+1≤3)
      omega
    unfold p;omega
  have lower : 10^(p-1)≤ K := lo
  have top : 10^p≤10*K := by
    unfold p
    rw [Nat.pow_succ]
    omega
  have extra : ∃ W, D.Rev (-1) (9*p) W false ∧ W+11*(9*p+10)< K := by
    by_cases small : p≤11
    · refine ⟨224,D.revMono medium (by omega) (by omega) (by omega),?_⟩
      by_cases b : p=4
      · omega
      have : 10000≤10^(p-1) := Nat.pow_le_pow_right (by decide : 0<10) (by omega : 4≤ p-1)
      omega
    refine ⟨_,carryWeight p (by omega),?_⟩
    have g : 300*(p-2)+600<10^(p-2) := Reverse.growth D _ (by omega)
    rw [show p-1= p-2+1 by omega,Nat.pow_succ] at lower
    omega
  obtain ⟨W,rev,lim⟩ := extra
  change K<10^p at hi
  refine ⟨p,10^p+W,?_,by omega,by omega⟩
  apply D.powPivot (C:=-2) (L:=9*p) p
  · change K≤10^p+9*p;omega
  · change ((9*p:Nat):Int)+(-2)≤(9*p:Nat);omega
  exact rev

end Classification.Decimal.Ascend
end

-- Classification.Decimal.Lower
section
namespace Classification.Decimal.Ascend

variable {C K c i x j n m V r lo hi : Nat}

theorem ceilingOfRev (N : Nat) (g : D.Rev (-2) K V false) :
    ∃ f, Ceiling K N V f := by
  obtain ⟨f,b⟩ := g (-2) (by decide)
  refine ⟨f,⟨fun t _ => (b t).2.1,fun t _ => ?_,?_⟩⟩
  · have := (b t).1;omega
  intro t _ y hy
  have := (b t).2.2 y hy (by intro;contradiction)
  unfold ZeroCycle.Short.Radix.F at this
  omega

theorem fallFromRev (hc : 2≤ c)
    (align : 10^m ∣ C) (drop : D.s (C-1)+1= D.s C+9*m)
    (time : i+1+j= C) (small : j<10^m) (high : C≤ x) (digitBound : D.s C≤ D.s x)
    (lim : V<10^m) (rev : D.Rev (-2) (9*m) V false)
    (post : ∀ r≤ V, Return C c 11 C (C-1-r)) : Return C c 11 i x := by
  have pos : 0< C := by omega
  have sz := Nat.le_of_dvd pos align
  obtain ⟨f,g⟩ := ceilingOfRev (10^m) rev
  exact fall hc (by omega) lim (fun _ h => leftDigits align pos h) g post drop time small high digitBound


variable {p E : Nat}

theorem shortSum (le : x<2*10^p) : D.s x≤9*p+1 := by
  have t : x/10^p<2 := (Nat.div_lt_iff_lt_mul (by exact D.pow_pos p : 0<10^p)).mpr le
  have g : D.s x= D.s (x/10^p)+D.s (x%10^p) := D.splitDigit x p
  have u : D.s (x%10^p)≤9*p := D.lowDigits _ _ (Nat.mod_lt _ (D.pow_pos p))
  rw [D.small (x/10^p) (by change x/10^p<10;omega)] at g
  omega

private def cost : Nat → Nat
  | 0 => 0
  | n+1 => cost n+dig n

theorem elevenSteps (hc : 2≤ c) (order : 4≤ m)
    (align : 10^m ∣ C) (pos : 0< C) (drop : D.s (C-1)+1= D.s C+9*m)
    (lim : V<10^m) (length : V<2*10^p) (enough : 9*p+10≤9*m)
    (budget : V+46<11*(9*m-9*p)) (le : x≤ V) : Return C c 11 C (C-1-x) := by
  have sz := Nat.le_of_dvd pos align
  have bd := boundary (Nat.dvd_trans (Nat.pow_dvd_pow 10 (by omega : 2≤ m)) align) pos drop
  let gain := 9*m-9*p
  have delta : 9*p+gain=9*m ∧ 10≤ gain := by unfold gain;omega
  suffices g : ∀ n t r : Nat, t+n=11 → r≤ V → r+46< cost t+n*gain →
      Return C c 11 (C+t) (C-1-r) from g 11 0 x rfl le (by rw [cost];unfold gain;omega)
  intro n
  induction n with
  | zero =>
    intro t r eq _ lt
    rw [show t=11 by omega,Nat.zero_mul,show cost 11=46 by decide] at lt;omega
  | succ n ih =>
    intro t r eq small left
    rw [Nat.succ_mul] at left
    have h := shortSum (p:= p) (x:= r) (by omega)
    have d := leftDigits align pos (by omega : r<10^m)
    have b := bd.above t (by omega)
    have low : D.s t≤9 := D.lowInclusive (u:=1) (by decide) (by change t≤10;omega)
    let y := C-1-r+D.s (C-1-r)+c-D.s (C+t)
    have step : y+D.s (C+t)= C-1-r+D.s (C-1-r)+c := by unfold y;omega
    by_cases top : C≤ y
    · exact ⟨C+t+1,y,by omega,by omega,top,.step step (.refl _ _)⟩
    have dec : C-1-y+gain≤ r+D.s t := by omega
    obtain ⟨j,z,prog,time,up,path⟩ := ih (t+1) (C-1-y) (by omega) (by omega)
      (by rw [cost,← digEq t (by omega)];omega)
    rw [show C-1-(C-1-y)= y by omega] at path
    exact ⟨j,z,by omega,time,up,.step step path⟩

theorem profile (hm : 4≤ m) :
    ∃ p V, D.Rev (-2) (9*m) V false ∧ V<10^m ∧ V<2*10^p ∧
      9*p+10≤9*m ∧ V+46<11*(9*m-9*p) := by
  have big : 10000≤10^m := D.pow_mono hm
  by_cases sm : m≤11
  · exact ⟨2,148,D.revMono low (by omega) (by omega) (by omega),
      by omega,by decide,by omega,by omega⟩
  by_cases mid : m≤22
  · have rev : D.Rev (-2) (9*m) (10^2+224) false := by
      apply D.powPivot (C:=-2) (L:=100) 2
      · change 9*m≤10^2+100;omega
      · decide
      exact medium
    exact ⟨3,324,rev,by omega,by decide,by omega,by omega⟩
  by_cases high : 9*m≤1000
  · exact ⟨3,1287,D.revMono upper (by omega) (by omega) (by omega),
      by omega,by decide,by omega,by omega⟩
  obtain ⟨p,V,rev,lim,budget⟩ := longCeiling (9*m) (by omega)
  have : 300*m+600<10^m := Reverse.growth D _ (by omega)
  exact ⟨p,V,rev,by omega,lim,by omega,by omega⟩

theorem largeFall (hc : 2≤ c) : LargeFall c := by
  intro m C i x j order align drop time small high digitBound
  obtain ⟨p,V,rev,room,lim,enough,budget⟩ := profile order
  exact fallFromRev hc align drop time small high digitBound room rev
    (fun _ le => elevenSteps hc order align (by omega) drop room lim enough budget le)

theorem alignedLower (base : 2≤ c ∧ c≤5) (align : 100 ∣ E) (positive : 0< E)
    (hi : i≤2) (ph : allowed c i x= true) (start : i=2 → 3≤ c ∨ 10≤ x) :
    ∃ j y, j≤ E ∧ E≤ y ∧ Path c i x j y :=
  lower base (largeFall base.1) align positive hi ph start

theorem fromReady (base : 2≤ c ∧ c≤5) (align : 100 ∣ E) (time : i≤ E)
    (r : Ready C i x) (ph : allowed c i x= true) :
    ∃ j y, j≤ E ∧ E≤ y ∧ Path c i x j y :=
  attain base (largeFall base.1) align time r ph

end Classification.Decimal.Ascend
end

-- Classification.Decimal.Retain
section
namespace Classification.Decimal.Ascend

variable {h i x j y C c : Nat}

theorem Path.same (p : Path c i x i y) : y= x := by
  cases p with
  | refl => rfl
  | step _ r => have := r.order;omega

theorem Path.unique {z : Nat} (a : Path c i x j y) (b : Path c i x j z) : y= z := by
  induction a with
  | refl => exact b.same.symm
  | @step i x y j w e r ih =>
    cases b with
    | refl => have := r.order;omega
    | step f t =>
      rw [Nat.add_right_cancel (e.trans f.symm)] at ih
      exact ih t

def Upper (h i x : Nat) := ∀ j y, Path 2 i x j y → j≤10^h-10000 →
  y<10^h ∧ (j=10^h-10000 → y≤10^h-10000+44)

/-- Complement time against the full power, including hits more than
    one short word before the selected clock. -/
theorem retained (room : 20000≤10^h) (target : C=10^h-10000)
    (up : Upper h i x) (p : Path 2 i x j y) (time : j≤ C) (start : C≤ y) :
    ∃ z, Path 2 i x C z ∧ C≤ z+225 ∧ z≤ C+44 := by
  obtain ⟨f,g⟩ := medium (-1) (by decide)
  have size : 10000≤ C := by omega
  have above {k v : Nat} (hk : k<10^h) (fit : v<10^h)
      (low : C≤ v+1+f (10^h-k)) :
      ∃ w, w+D.s k= v+D.s v+2 ∧ C≤ w+1+f (10^h-(k+1)) := by
    let n := 10^h-(k+1)
    have clock : D.s k+D.s n=9*h := by
      have t : D.s (10^h-1-n)+D.s n=9*h :=
        D.complement h n (by change n<10^h;unfold n;omega)
      rw [show 10^h-1-n= k by unfold n;omega] at t
      exact t
    rw [show 10^h-k= n+1 by unfold n;omega] at low
    have := (g n).1
    have := (g n).2.1
    have := (g (n+1)).2.1
    suffices C+D.s k≤ v+D.s v+2+1+f n by
      exact ⟨v+D.s v+2-D.s k,by omega,by change C≤_+1+f n;omega⟩
    by_cases top : C≤ v
    · have d : D.s v+D.s (10^h-1-v)=9*h := by
        have w : D.s (10^h-1-(10^h-1-v))+D.s (10^h-1-v)=9*h :=
          D.complement h _ (by change _<10^h;omega)
        rw [show 10^h-1-(10^h-1-v)= v by omega] at w
        exact w
      have : D.s (10^h-1-v)≤36 := D.lowDigits 4 _ (by change _<10000;omega)
      omega
    let r := C-1-v
    have le : r≤ f (n+1) := by unfold r;omega
    have b := (g n).2.2 r le (by intro;contradiction)
    unfold ZeroCycle.Short.Radix.F at b
    have d : 9*h≤ D.s v+D.s r+1 := by
      let q := 10^h-C
      have lim : q=10000 := by unfold q;omega
      have t : D.s (10^h-1-(q+r))+D.s (q+r)=9*h :=
        D.complement h _ (by change q+r<10^h;unfold r q;omega)
      rw [show 10^h-1-(q+r)= v by unfold r q;omega] at t
      have digit : D.s q≤1 := by
        rw [lim,show D.s 10000=1 from D.powSum 4]
      have := D.subadd q r
      omega
    unfold r at *;omega
  suffices run : ∀ n k v, k+n= C → Path 2 i x k v → C≤ v+1+f (10^h-k) →
      ∃ z, Path 2 i x C z ∧ C≤ z+225 ∧ z≤ C+44 from
    run (C-j) j y (by omega) p (by omega)
  intro n
  induction n with
  | zero =>
    intro k v e path low
    rw [Nat.add_zero] at e
    subst k
    have := (g (10^h-C)).2.1
    have b := (up C v path (by omega)).2 target
    exact ⟨v,path,by omega,by omega⟩
  | succ n ih =>
    intro k v clock path low
    have ok := (up k v path (by omega)).1
    obtain ⟨w,e,t⟩ := above (by omega) ok low
    exact ih (k+1) w (by omega) (path.trans (.step e (.refl _ _))) t

end Classification.Decimal.Ascend
end

-- Classification.Decimal.ScanData
section
namespace Classification.Decimal.Envelope


/-- The greatest argument with the given residue in the previous
    thousand, or zero if there is no previous thousand. -/
def prior (z : Nat) := z-9*((z%1000)/9+1)
def score (z : Nat) := max (z+dig z) (prior z+dig (prior z))

def cut (v c i q : Nat) := v-(v+c+q+8*(i+1))%9
def boundStep (c H i q y : Nat) := score (cut (max H y) c i q)+c-dig i

/-- Check each input and the raw output at the final clock. -/
def run (c H V W : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,y => decide (y≤ W)
  | n+1,i,q,y => decide (y≤ V) && run c H V W n (i+1) (2*q%9) (boundStep c H i q y)

def test (c H V W : Nat) : Bool :=
  [1,2,4,5,7,8].all fun q => run c H V W 10000 0 q H


set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem slow1 : run 1 240 1322 232 10000 0 1 240= true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem slow2 : run 1 240 1322 232 10000 0 2 240= true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem slow4 : run 1 240 1322 232 10000 0 4 240= true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem slow5 : run 1 240 1322 232 10000 0 5 240= true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem slow7 : run 1 240 1322 232 10000 0 7 240= true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem slow8 : run 1 240 1322 232 10000 0 8 240= true := by decide +kernel

theorem slow : test 1 240 1322 232= true := by
  simp only [test,List.all_cons,List.all_nil,slow1,slow2,slow4,slow5,slow7,slow8,Bool.and_true]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem fast1 : run 2 240 19999 10000 10000 0 1 240= true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem fast2 : run 2 240 19999 10000 10000 0 2 240= true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem fast4 : run 2 240 19999 10000 10000 0 4 240= true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem fast5 : run 2 240 19999 10000 10000 0 5 240= true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem fast7 : run 2 240 19999 10000 10000 0 7 240= true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem fast8 : run 2 240 19999 10000 10000 0 8 240= true := by decide +kernel

theorem fast : test 2 240 19999 10000= true := by
  simp only [test,List.all_cons,List.all_nil,fast1,fast2,fast4,fast5,fast7,fast8,Bool.and_true]

end Classification.Decimal.Envelope
end

-- Classification.Decimal.Scan
section
namespace Classification.Decimal.Envelope

variable {x y z i v q c H d j k : Nat}

theorem sameBlock (le : x≤ z) (same : x%9= z%9) (hi : x/1000= z/1000) :
    x+D.s x≤ z+D.s z := by
  have ph : D.EqD (x%1000:Nat) (z%1000:Nat) := by
    refine ⟨((x/9:Nat):Int)-((z/9:Nat):Int),?_⟩
    change ((_ : Nat):Int)=_+9*_
    omega
  have localBound : x%1000+D.s (x%1000)≤ z%1000+D.s (z%1000) :=
    D.monotone ph (by omega) (by change _<1000;omega)
  have eq (w : Nat) : D.s w= D.s (w/1000)+D.s (w%1000) := D.splitDigit w 3
  rw [eq x,eq z,hi]
  omega

/-- Among inputs congruent to z only the two block ends matter.
    The next earlier block is too far away even at maximal digit sum. -/
theorem dominates (le : x≤ z) (same : x%9= z%9) (small : z<20000) :
    x+D.s x≤ score z := by
  have low : prior z≤ z := Nat.sub_le _ _
  rw [score,← digEq z (by omega),← digEq (prior z) (by omega)]
  by_cases h : x/1000= z/1000
  · exact Nat.le_trans (sameBlock le same h) (Nat.le_max_left _ _)
  by_cases t : x/1000+1= z/1000
  · apply Nat.le_trans _ (Nat.le_max_right _ _)
    have prev : prior z=1000*(z/1000)-9+(z%1000)%9 := by unfold prior;omega
    have endBlock : x/1000= prior z/1000 := by rw [prev];omega
    have label : z%9= prior z%9 := by unfold prior;omega
    exact sameBlock (by rw [prev];omega) (same.trans label) endBlock
  have := (show D.s x≤45 from D.lowDigits 5 _ (by change _<100000;omega))
  omega

theorem attained (z : Nat) (small : z<20000) :
    ∃ x≤ z, x%9= z%9 ∧ x+D.s x= score z := by
  have low : prior z≤ z := Nat.sub_le _ _
  rw [score,← digEq z (by omega),← digEq (prior z) (by omega)]
  by_cases e : prior z+D.s (prior z)≤ z+D.s z
  · exact ⟨z,Nat.le_refl _,rfl,(Nat.max_eq_left e).symm⟩
  have large : 1000≤ z := by
    by_cases h : z<1000
    · rw [show prior z=0 by unfold prior;omega,D.s_zero] at e
      omega
    omega
  exact ⟨prior z,low,by unfold prior;omega,(Nat.max_eq_right (by omega)).symm⟩

theorem boundStepSpec (small : max H v<20000) (le : x≤ max H v) (hi : i<10000)
    (ph : phase c 0 i x= q) (step : y+D.s i≤ x+D.s x+c) :
    y≤ boundStep c H i q v := by
  let z := cut (max H v) c i q
  have h : z≤ max H v := Nat.sub_le _ _
  have exactCut : x≤ z ∧ x%9= z%9 := by
    unfold z cut
    unfold phase at ph
    omega
  have up := dominates exactCut.1 exactCut.2 (by omega)
  unfold boundStep
  rw [← digEq i (by omega)]
  unfold z at up
  omega

/-- Reduce the extra clock cost d by translating the position by d mod 9.
    A path ending above the translation has stayed above it throughout. -/
theorem shiftPhase (le : d%9≤ x) :
    phase c (k+d) i x= phase c k i (x-d%9) := by
  unfold phase;omega

theorem shiftPath (hc : c≤1) (p : Track c (k+d) i x j y) (last : d%9≤ y) :
    d%9≤ x ∧ Track c k i (x-d%9) j (y-d%9) := by
  induction p with
  | start => exact ⟨last,.start⟩
  | @step t v w prev le e ih =>
    have below : d%9≤ d := Nat.mod_le _ _
    have input : d%9≤ v := by have := D.s_self v;omega
    have digits := D.addSmall (v-d%9) (d%9)
    rw [Nat.sub_add_cancel input] at digits
    obtain ⟨bound,path⟩ := ih input
    rw [shiftPhase last,shiftPhase input] at e
    exact ⟨bound,.step path (by omega) e⟩



variable {V W : Nat}

/-- Each admissible phase has an admissible predecessor, obtained by
    multiplying by five modulo nine. -/
theorem suffix (checked : test c H V W= true)
    (tag : q%3≠0) (lim : q<9) (time : i≤10000) :
    ∃ b, run c H V W (10000-i) i q b= true := by
  induction i generalizing q with
  | zero =>
    rw [test,List.all_eq_true] at checked
    refine ⟨H,checked q ?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  | succ i ih =>
    let prev := 5*q%9
    have e : 2*prev%9= q := by unfold prev;omega
    obtain ⟨b,g⟩ := ih (q:= prev) (by unfold prev;omega) (by unfold prev;omega) (by omega)
    rw [show 10000-i=10000-(i+1)+1 by omega,run,Bool.and_eq_true,e] at g
    exact ⟨_,g.2⟩

theorem follow (checked : test c H V W= true) (hV : H≤ V) (lim : V<20000)
    (time : j≤10000) (hx : x≤ H) (tag : Tagged c 0 i x)
    (path : Track c 0 i x j y) :
    ∃ b, run c H V W (10000-j) j (phase c 0 j y) b= true ∧
      y≤ max H b ∧ (i< j → y≤ b) := by
  induction path with
  | start =>
    obtain ⟨b,g⟩ := suffix checked tag (Nat.mod_lt _ (by decide)) time
    exact ⟨b,g,by omega,by omega⟩
  | @step k v w _ le upd ih =>
    obtain ⟨b,g,t,_⟩ := ih (by omega)
    rw [show 10000-k=10000-(k+1)+1 by omega,run,Bool.and_eq_true,decide_eq_true_eq] at g
    have top := boundStepSpec (H:= H) (v:= b) (by omega) t
      (by omega : k<10000) (q:= phase c 0 k v) rfl (y:= w) le
    rw [upd]
    exact ⟨_,g.2,Nat.le_trans top (Nat.le_max_right _ _),fun _ => top⟩

theorem sound (checked : test c H V W= true) (hV : H≤ V) (wV : W≤ V) (lim : V<20000)
    (time : j≤10000) (hx : x≤ H) (tag : Tagged c 0 i x)
    (path : Track c 0 i x j y) :
    y≤ V ∧ (j=10000 → i< j → y≤ W) := by
  obtain ⟨b,g,top,last⟩ := follow checked hV lim time hx tag path
  by_cases e : j=10000
  · rw [show 10000-j=0 by omega,run,decide_eq_true_eq] at g
    exact ⟨by omega,fun _ u => Nat.le_trans (last u) g⟩
  rw [show 10000-j=10000-(j+1)+1 by omega,run,Bool.and_eq_true,decide_eq_true_eq] at g
  exact ⟨by omega,by omega⟩

theorem terminal : Bound 2 0 10000 240 19999 10000 := by
  intro i j x y time hx tag path
  have b := sound fast (by decide) (by decide) (by decide) time hx tag path
  refine ⟨b.1,?_⟩
  intro e
  by_cases u : i< j
  · exact b.2 e u
  have := path.time
  rw [path.same (by omega)];omega

theorem weak (d : Nat) : Bound 1 d 10000 240 1330 240 := by
  intro i j x y time hx tag path
  by_cases small : y< d%9
  · omega
  have h := path.time
  by_cases same : i= j
  · rw [path.same same.symm];omega
  rw [← Nat.zero_add d] at path tag
  obtain ⟨le,p⟩ := shiftPath (by omega) path (by omega)
  unfold Tagged at tag
  rw [shiftPhase le] at tag
  have b := sound slow (by decide) (by decide) (by decide) time (by omega) tag p
  exact ⟨by omega,fun e => by have := b.2 e (by omega);omega⟩

end Classification.Decimal.Envelope
end

-- Classification.Decimal.Approach
section
namespace Classification.Decimal
open Ascend
variable {s : Scale} {h i x j y u M : Nat}

theorem along (fit : 9*h+2≤10^h) (up : Upper h i x)
    (path : Path 2 i x j y) (time : j≤10^h-10000)
    (hit : D.Reaches (Clock.drift D h 2) u (Clock.pos D h i x)) :
    D.Reaches (Clock.drift D h 2) u (Clock.pos D h j y) := by
  induction path with
  | refl => exact hit
  | @step k v z t w eq rest ih =>
    have lt := rest.order
    have small := (up k v (.refl _ _) (by omega)).1
    have good : Clock.Valid D h v := by
      change -((10^h:Nat):Int)≤_ ∧ _<((10^h:Nat):Int);omega
    apply ih (fun a b p => up a b (.step eq p)) time
    refine D.reachTrans hit ⟨1,?_⟩
    change D.T _ _=_
    rw [Clock.step D fit good,Clock.trial,if_pos (by omega),Int.toNat_natCast]
    congr 1;omega

theorem marksOfUpper (hh : 40≤ s.h) (entry : Entry s 0 u)
    (hi : i≤2) (start : i=2 → 10≤ x) (tag : allowed 2 i x= true)
    (hit : D.Reaches (Clock.drift D s.h 2) u (Clock.pos D s.h i x))
    (up : Upper s.h i x) : Marks s u := by
  let I := 10^s.h-10000
  have big : 100000≤10^s.h := D.pow_mono (by omega : 5≤ s.h)
  have align : 100 ∣ I := Nat.dvd_sub (Nat.pow_dvd_pow 10 (by omega : 2≤ s.h)) (by decide)
  have pos : 0< I := by unfold I;omega
  obtain ⟨j,y,t,top,path⟩ := alignedLower (by decide : 2≤2 ∧ 2≤5) align pos hi tag
    (fun e => .inr (start e))
  obtain ⟨z,q,lo,lim⟩ := retained (by omega) (show I=10^s.h-10000 from rfl) up path t top
  have last := along s.large up q (Nat.le_refl I) hit
  let v := z+10000-I
  apply Window.fromWindow (s:= s) (u:= u) (x:= v) (by unfold v;omega) (by unfold v;omega) entry.2.1
  have e : 10^s.h-20000+v= z := by unfold v I at *;omega
  rw [Window.point,e,Nat.add_zero]
  exact last

def UpperBound (h M : Nat) := ∀ i x, Early M i x → allowed 2 i x= true → Upper h i x

theorem fromNear (hh : 40≤ s.h) (wide : 2*(9*s.h)≤ M) (fit : M<10^s.h)
    (bound : UpperBound s.h M) (entry : Entry s 0 u) (near : Near s.h M u) : Marks s u := by
  obtain ⟨i,x,g,hit⟩ := prepare hh wide fit entry.1 near
  have tag := preparedLabel entry (Nat.lt_of_le_of_lt g.2.2 fit) hit
  exact marksOfUpper hh entry g.1 g.2.1 tag hit (bound i x g tag)

def Earlier (s : Scale) (M : Nat) :=
  ∀ u v w z, Entry s 3 u → Transfer s 2 u v → Transfer s 1 v w →
    Transfer s 0 w z → Near s.h M z

end Classification.Decimal
end

-- Classification.Decimal.Endgame
section
namespace Classification.Decimal.Envelope

variable {h G i n x : Nat}

theorem rightWeight {h k B : Nat} (low : 10^h≤ B+10^k) (high : B<10^h) :
    9*h≤ D.s B+9*k := by
  have g : D.s (10^h-1-B)+D.s B=9*h := D.complement h B high
  have : D.s (10^h-1-B)≤9*k := D.lowDigits k _ (by change _<10^k;omega)
  omega

/-- The translated excess across a position threshold pays at most
    the digit weight of the remaining distance to P, plus two. -/
theorem crossing {h k Q : Nat}
    (low : 10^h≤ Q*10^k+10^(k+1)) (high : Q*10^k<10^h)
    {z : Nat} (hz : z< Q*10^k) : z+D.s z+2≤ Q*10^k+(9*k+10)+D.s Q := by
  have s := rightWeight low high
  have d : D.s (Q*10^k+0)= D.s Q+D.s 0 := D.prefixSum Q k 0 (D.pow_pos _)
  rw [Nat.add_zero,D.s_zero,Nat.add_zero] at d
  have : D.s z≤9*h := D.lowDigits h z (by change _<10^h;omega)
  omega

/-- The last region is a string of ordinary 10000-words. -/
theorem highWord (word : Bound 2 0 10000 240 19999 10000) (align : 10000 ∣ G)
    (low : 10^h≤ G+10^8) (high : G<10^h) :
    Block 2 0 G 10000 G 240 19999 10000 := by
  obtain ⟨q,e⟩ := align
  have g : D.s (q*10000+0)= D.s q+D.s 0 := D.prefixSum q 4 0 (by decide)
  rw [Nat.add_zero,D.s_zero,Nat.add_zero,Nat.mul_comm q,e.symm] at g
  have b := rightWeight low high
  have eq : G= q*10^4 := by change G= q*10000;omega
  rw [eq]
  apply translate (c':=2) (d':=0) _ _ word
  · rw [← eq,g];omega
  intro z hz
  rw [← eq] at hz ⊢
  have : D.s z≤9*h := D.lowDigits h z (by change _<10^h;omega)
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2800000 in
theorem highStrip (word : Bound 2 0 10000 240 19999 10000) (align : 10000 ∣ G)
    (low : 10^h≤ G+10^8) (high : G+n*10000<10^h) :
    Block 2 0 G ((n+1)*10000) G 240 (n*10000+19999) (n*10000+10000) := by
  apply concat (R:=10000) (by decide)
  intro t ht
  apply highWord (h:= h) word
  · exact Nat.dvd_add align (Nat.dvd_mul_left _ _)
  · exact Nat.le_trans low (Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_refl _))
  exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right 10000 ht)) high

def PrefixBound (h i x : Nat) :=
  ∀ ⦃j y⦄, Track 2 0 i x j y → j≤10^h-10^8 → y<10^h ∧ (j=10^h-10^8 → y≤10^h-10^8+240)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2800000 in
theorem endgame (word : Bound 2 0 10000 240 19999 10000) (hh : 9≤ h) (start : i≤2)
    (initial : Tagged 2 0 i x) (b : PrefixBound h i x) : Ascend.Upper h i x := by
  have big : 10^9≤10^h := Nat.pow_le_pow_right (by decide : 0<10) hh
  let G := 10^h-10^8
  have align : 10000 ∣ G := Nat.dvd_sub
    (Nat.pow_dvd_pow 10 (by omega : 4≤ h)) (by decide : 10000 ∣ 10^8)
  intro j y path time
  have p := fromPath path
  by_cases early : j≤ G
  · refine ⟨(b p early).1, fun e => ?_⟩
    have gap : ∀ N : Nat, 10^9≤ N → N-10^8< N-10000 := by intro N hN;omega
    exact False.elim ((Nat.not_lt_of_ge early) ((gap _ big).trans_eq e.symm))
  have lo : 10^h≤ G+10^8 := by unfold G;omega
  obtain ⟨z,t,v⟩ := p.cutAt (by unfold G;omega : i≤ G) (by omega)
  have sz := (b t (Nat.le_refl _)).2 rfl
  have tag : Tagged 2 0 G z := t.tagged initial
  have last := highStrip (n:=9998) word align lo (by unfold G;omega)
    (Nat.le_refl _) (by unfold G;omega) sz tag v
  have arith : ∀ N : Nat, 10^9≤ N → N-10^8+(9998*10000+19999)< N ∧ N-10^8+(9998*10000+10000)≤ N-10000+44 := by intro N hN;omega
  refine ⟨Nat.lt_of_le_of_lt last.1 (arith _ big).1,fun e => ?_⟩
  have := last.2 (by unfold G;omega)
  exact Nat.le_trans this (arith _ big).2

end Classification.Decimal.Envelope
end

-- Classification.Decimal.WordBound
section
namespace Classification.Decimal.Envelope

variable {k i x : Nat}

def margin (k : Nat) := if k=8 then 240 else 10^(k-4)

theorem prefixCost {t : Nat} (lo : 101≤ t) (hi : t<1000) : 2≤ D.s t := by
  have e : D.s t= D.s (t/100)+D.s (t%100) := D.splitDigit t 2
  rw [D.small (t/100) (by change _<10;omega)] at e
  by_cases h : t/100=1
  · have := D.s_pos (t%100) (by omega);omega
  omega

theorem obtainFloor (hk : 8≤ k) :
    ∃ W V, 9*k≤ W ∧ W≤ margin k ∧ V<10^k ∧
      ∀ d, Bound 1 d (10^(k-3)) W V W := by
  by_cases small : k≤26
  · have : 10000≤10^(k-4) := D.pow_mono (by omega : 4≤ k-4)
    have : 10000≤10^k := D.pow_mono (by omega : 4≤ k)
    refine ⟨240,1330,by omega,by unfold margin;split <;> omega,by omega,?_⟩
    exact fun d => extendPower (by omega : 4≤ k-3) weak
  let u := (k-13)/2
  have h : 3≤ u ∧ 2*u+10≤ k-3 ∧ k≤2*u+14 := by unfold u;omega
  have : 300*u+600<10^u := Reverse.growth D u (by unfold u;omega)
  refine ⟨10^u,2*10^(u+4),by omega,?_,D.double (by omega : u+4< k),
    longFloor weak h.1 h.2.1⟩
  rw [margin,if_neg (by omega)]
  exact D.pow_mono (by omega : u≤ k-4)

theorem upperWord (data : Cell.DataOK) (hk : 8≤ k) :
    Bound 2 0 (10^k) (10^(k-3)) (2*10^k-1) (10^k+margin k) := by
  obtain ⟨W,V,base,ret,lim,b⟩ := obtainFloor hk
  let L := 10^(k-3)
  have wide : 10^k=1000*L := by
    unfold L
    rw [show (1000:Nat)=10^3 by decide,← Nat.pow_add,Nat.add_sub_of_le (by omega : 3≤ k)]
  have pos : 0< L := D.pow_pos _
  have family (t : Nat) (ht : t≤898) :
      Block 2 0 (101*L+t*L) L (10^k+t*0) W V W := by
    rw [Nat.mul_zero,Nat.add_zero,← Nat.add_mul]
    have ch := prefixCost (by omega : 101≤101+t) (by omega)
    apply translate (n:= k-3) (c':=1) (d':= D.s (101+t)-2) _ _ (b _)
    · rw [show D.s (10^k)=1 from D.powSum k];omega
    intro z hz
    have : D.s z≤9*k := D.lowDigits _ _ hz
    omega
  have r := concat (R:=0) (by omega) family
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at r
  have wait : Delay 2 0 L (10^k) (101*L) := Cell.delay data hk (by decide)
  intro i j x y time low tag path
  have last {t z : Nat} (late : 101*L≤ t) (small : z≤10^k+W) (lab : Tagged 2 0 t z)
      (p : Track 2 0 t z j y) : y≤2*10^k-1 ∧ (j=10^k → y≤10^k+margin k) := by
    have v := r late (by omega) small lab p
    exact ⟨by omega,fun e => by have := v.2 (by omega);omega⟩
  change x≤ L at low
  by_cases late : 101*L≤ i
  · exact last late (by omega) tag path
  by_cases early : j≤101*L
  · have := wait early low tag path
    omega
  obtain ⟨v,l,t⟩ := path.cutAt (by omega : i≤101*L) (by omega)
  have := wait (Nat.le_refl _) low tag l
  exact last (Nat.le_refl _) (by omega) (l.tagged tag) t

end Classification.Decimal.Envelope
end

-- Classification.Decimal.Cascade
section
namespace Classification.Decimal.Envelope

variable {h k i x M : Nat}

theorem nine (data : Cell.DataOK) (hk : 8≤ k) (kh : k< h) :
    let J := 10^h-10^(k+1)
    Block 2 0 J (9*10^k) J (10^(k-3)) (8*10^k+(2*10^k-1)) (8*10^k+(10^k+margin k)) := by
  intro J
  have large : 300*(k-3)+600<10^(k-3) := Reverse.growth D _ (by omega)
  have cap : margin k≤10^(k-3) := by
    have : 10^(k-4)≤10^(k-3) := D.pow_mono (by omega : k-4≤ k-3)
    unfold margin;split <;> omega
  have align : 10^k ∣ J := Nat.dvd_sub (Nat.pow_dvd_pow 10 (Nat.le_of_lt kh))
    (Nat.pow_dvd_pow 10 (by omega))
  have size : 10^(k+1)≤10^h := D.pow_mono kh
  apply concat (n:=8) (R:=10^k) (by omega)
  intro t ht
  obtain ⟨Q,r⟩ := Nat.dvd_add align (Nat.dvd_mul_left (10^k) t)
  rw [Nat.mul_comm (10^k) Q] at r
  have high : Q*10^k<10^h := by
    have := Nat.mul_le_mul_right (10^k) ht
    have : 0<10^k := D.pow_pos k
    unfold J at r
    rw [Nat.pow_succ] at r size;omega
  have low : 10^h≤ Q*10^k+10^(k+1) := by unfold J at r;omega
  rw [r]
  apply translate (c':=2) (d':=0) (H:=10^(k-3)) _ _ (upperWord data hk)
  · have e : D.s (Q*10^k+0)= D.s Q+D.s 0 := D.prefixSum Q k 0 (D.pow_pos k)
    rw [Nat.add_zero,D.s_zero,Nat.add_zero] at e
    rw [e];omega
  intro z hz
  have := crossing low high hz
  omega

theorem cascade {k : Nat} (data : Cell.DataOK)
    (hk : 8≤ k) (kh : k< h) (clock : i≤2)
    (small : x≤10^(h-4)) (tag : Tagged 2 0 i x) :
    ∀ ⦃j y⦄, Track 2 0 i x j y → j≤10^h-10^k →
      y<10^h ∧ (j=10^h-10^k → y≤10^h-10^k+margin k) := by
  intro j y path time
  let J := 10^h-10^(k+1)
  have span : J+9*10^k=10^h-10^k := by
    have sz : 10^(k+1)≤10^h := D.pow_mono kh
    unfold J;rw [Nat.pow_succ] at sz ⊢;omega
  have big : 10^5≤10^k := D.pow_mono (by omega : 5≤ k)
  have applyWord (t : Nat) (z : Nat) (lo : J≤ t) (hx : z≤ J+10^(k-3))
      (tr : Tagged 2 0 t z) (u : Track 2 0 t z j y) :
      y<10^h ∧ (j=10^h-10^k → y≤10^h-10^k+margin k) := by
    have g : 10^k≤10^h := D.pow_mono (by omega : k≤ h)
    have peak := nine data hk kh lo (by omega) hx tr u
    refine ⟨by omega,fun e => ?_⟩
    have := peak.2 (by omega)
    omega
  by_cases first : k+1= h
  · have sm : h-4= k-3 := by omega
    rw [sm] at small
    exact applyWord i x (by unfold J;rw [first];omega) (by omega) tag path
  have before : i≤ J := by
    have := (show 2*10^(k+1)<10^h from D.double (by omega : k+1< h))
    unfold J;omega
  by_cases early : j< J
  · have r := cascade data (by omega : 8≤ k+1) (by omega) clock small tag path (Nat.le_of_lt early)
    exact ⟨r.1,by omega⟩
  obtain ⟨v,l,u⟩ := path.cutAt before (by omega)
  have past := cascade data (by omega : 8≤ k+1) (by omega) clock small tag l (Nat.le_refl _)
  have vb : v≤ J+margin (k+1) := past.2 rfl
  rw [margin,if_neg (by omega),show k+1-4= k-3 by omega] at vb
  exact applyWord J v (Nat.le_refl _) (by omega) (l.tagged tag) u
termination_by h-k
decreasing_by all_goals omega

theorem upper (data : Cell.DataOK) (hh : 9≤ h) (cap : M≤10^(h-4)) : UpperBound h M := by
  intro i x start ph
  have tag : Tagged 2 0 i x := by
    rw [Ascend.allowed,decide_eq_true_eq] at ph
    unfold Tagged phase;omega
  have pre := cascade data (by decide : 8≤8) hh start.1
    (Nat.le_trans start.2.2 cap) tag
  apply endgame terminal hh start.1 tag
  intro j y p le
  have t := pre p le
  exact ⟨t.1,fun e => t.2 e⟩

end Classification.Decimal.Envelope
end

-- Classification.Decimal.Bands
section
namespace Classification.Decimal


theorem arrival {s : Scale} {u : Nat} (hh : 40≤ s.h)
    (entry : Entry s 0 u) (near : Near s.h (10^(s.h-4)) u) : Marks s u := by
  have g : 300*(s.h-4)+600<10^(s.h-4) := Reverse.growth D _ (by omega)
  have fit : 10^(s.h-4)<10^s.h := D.powStrict (by omega : s.h-4< s.h)
  exact fromNear hh (by omega) fit (Envelope.upper Cell.certified (by omega) (Nat.le_refl _)) entry near

theorem unitLabelOf {x : Nat} (unit : ¬3 ∣ x) : decLabel (x%9)=1 := by
  have a : ∀ r : Fin 9, r.val%3≠0 → decLabel r.val=1 := by decide
  exact a ⟨x%9,Nat.mod_lt _ (by decide)⟩ (by
    change x%9%3≠0
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)]
    exact fun h => unit (Nat.dvd_of_mod_eq_zero h))

theorem doubled (u : Nat) : Gate.Doubled 10 u :=
  ⟨5*u,by change u%9=2*(5*u)%9;omega⟩

def EntryLaw := ∃ L, ∀ s : Scale, L≤ s.l → Earlier s (10^(s.h-4))

theorem marksOfEntries (law : EntryLaw) : ToMarks := by
  obtain ⟨L,f⟩ := law
  refine ⟨L+40,?_⟩
  intro s level u v w z input a b c
  have hh : 40≤ s.h := by
    have := s.size
    omega
  exact arrival hh c.2 (f s (by omega) u v w z input a b c)
end Classification.Decimal
end

-- Classification.Decimal.Gate.Base
section
namespace Classification.Decimal.Restart
open Ascend Envelope

def target (i : Nat) := 100*((i+99)/100)

/-- The first integer above or equal to the lower bound x with phase q. -/
def round (q i x : Nat) := x+(i+8*(x+2+q))%9

def least (z : Nat) : Nat → Nat
  | 0 => z+dig z
  | n+1 =>
    let v := z+9*(n+1)
    min (least z n) (v+dig v)

/-- Check a lower bound until it reaches the next multiple of 100
    at or beyond the clock. The starting height is unrestricted. -/
def check : Nat → Nat → Nat → Nat → Bool
  | 0,i,_,x => decide (target i≤ x)
  | n+1,i,q,x =>
    let z := round q i x
    let gain := least z 5+3
    decide (target i≤ x) ||
      (decide (dig i≤ gain) && check n (i+1) (2*q%9) (gain-dig i))

def table :=
  [100,101].all fun i => [1,2,4,5,7,8].all fun q => check (339-i) i q 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : table= true := by decide +kernel

variable {i x y n z : Nat}

/-- Further candidates with the same phase exceed z+45, which already
    dominates z plus the sum of its five decimal digits. -/
theorem leastBound (small : z≤400) (le : z≤ y) (same : z%9= y%9) :
    least z 5≤ y+D.s y := by
  have f (n : Nat) (u : Nat) (h : u≤ n) : least z n≤ z+9*u+dig (z+9*u) := by
    induction n with
    | zero => rw [show u=0 by omega,least,Nat.mul_zero,Nat.add_zero]
    | succ n ih =>
      rw [least]
      by_cases e : u= n+1
      · subst u;exact Nat.min_le_right _ _
      exact Nat.le_trans (Nat.min_le_left _ _) (ih (by omega))
  by_cases near : y≤ z+45
  · have g := f 5 ((y-z)/9) (by omega)
    rw [show z+9*((y-z)/9)= y by omega,← digEq y (by omega)] at g
    exact g
  have g := f 5 0 (by decide)
  rw [Nat.mul_zero,Nat.add_zero,← digEq z (by omega)] at g
  have : D.s z≤45 := D.lowDigits 5 z (by change z<100000;omega)
  omega

theorem ready (hi : i≤339) (top : target i≤ x) (ph : Tagged 3 0 i x) :
    ∃ j y, j≤10000 ∧ 10000≤ y ∧ Path 3 i x j y := by
  have g : Ready (target i) i x :=
    ⟨Nat.dvd_mul_right _ _,top,.inl (by unfold target;omega)⟩
  apply fromReady (by decide) (by decide) (by omega) g
  unfold Tagged phase at ph
  rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] at ph
  exact decide_eq_true ph

theorem sound (time : i+n≤339)
    (le : z≤ x) (ph : Tagged 3 0 i x)
    (g : check n i (phase 3 0 i x) z= true) :
    ∃ j y, j≤10000 ∧ 10000≤ y ∧ Path 3 i x j y := by
  induction n generalizing i x z with
  | zero =>
    rw [check,decide_eq_true_eq] at g
    exact ready (by omega) (by omega) ph
  | succ n ih =>
    by_cases hit : target i≤ x
    · exact ready (by omega) hit ph
    simp only [check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨safe,more⟩ := g.resolve_left (by omega)
    let v := round (phase 3 0 i x) i z
    have rounded : v≤ x ∧ v%9= x%9 := by unfold v round phase;omega
    have small : v≤400 := by unfold target at hit;omega
    have bound := leastBound small rounded.1 rounded.2
    have digitValue := digEq i (by omega)
    let y := x+D.s x+3-D.s i
    have step : y+D.s i= x+D.s x+3 := by unfold y;unfold v at bound;omega
    have eq : phase 3 0 (i+1) y=2*phase 3 0 i x%9 := by
      have := residue x
      have := residue i
      unfold phase;omega
    have py : Tagged 3 0 (i+1) y :=
      (Track.step (Track.start (c:=3) (d:=0) (i:= i) (x:= x)) (Nat.le_of_eq step) eq).tagged ph
    rw [← eq] at more
    obtain ⟨j,w,lim,top,p⟩ := ih (by omega) (by unfold v at bound;omega) py more
    exact ⟨j,w,lim,top,.step step p⟩

theorem base (time : i=100 ∨ i=101) (ph : Tagged 3 0 i x) :
    ∃ j y, j≤10000 ∧ 10000≤ y ∧ Path 3 i x j y := by
  have g := checked
  simp only [table,List.all_eq_true] at g
  apply sound (n:=339-i) (by omega) (Nat.zero_le x) ph
  exact g i (by simp only [List.mem_cons,List.not_mem_nil,or_false];exact time)
    _ (phases ph)

end Classification.Decimal.Restart
end

-- Classification.Decimal.Gate.Control
section
namespace Classification.Decimal.Speed
open Ascend

/-- A reverse ceiling together with enough slack for a return
    in eleven steps. At order two we need a one-step return. -/
structure Control (m V S : Nat) (f : Nat → Nat) : Prop where
  cap : Ceiling (9*m) (10^m) V f
  room : V<10^m
  digits : ∀ r≤ V, D.s r≤ S
  eleven : V+11*S<11*(9*m)
  two : m=2 → V+S<36
  three : m=3 → V≤58
  wide : 3≤ m → ∃ g, Ceiling (9*m) (10^(m+1)) V g

/- Repeat a short decreasing word, using the extra digit cost of
    every higher prefix only to strengthen the bound. -/
set_option maxRecDepth 4096 in
theorem repeat58 (N : Nat) : ∃ g, Ceiling 27 N 58 g := by
  obtain ⟨f,g,e⟩ := scanSound (by decide : 58<100) (by decide : 1000≤1000)
    (by decide +kernel : scan 27 58 1000 58= true)
  refine ⟨fun t => f (t%1000),?_,?_,?_⟩
  · intro i _;exact g.bound (i%1000) (by omega)
  · intro i _
    have := g.fall (i%1000) (by omega)
    have : D.s i= D.s (i/1000)+D.s (i%1000) := D.splitDigit i 3
    omega
  intro i _ r hr
  have le : r≤ f (i%1000+1) := by
    by_cases last : i%1000+1=1000
    · rw [last,e];exact Nat.le_trans hr (g.bound ((i+1)%1000) (by omega))
    rw [show i%1000+1=(i+1)%1000 by omega];exact hr
  have := g.stay (i%1000) (by omega) r le
  have : D.s i= D.s (i/1000)+D.s (i%1000) := D.splitDigit i 3
  omega

theorem control (m : Nat) (order : 2≤ m) :
    ∃ V S f, Control m V S f := by
  by_cases short : m≤3
  · rcases (show m=2 ∨ m=3 by omega) with rfl|rfl
    · obtain ⟨f,h⟩ := smallOrders.1
      refine ⟨21,10,f,h,by decide,?_,by decide,by intro;decide,by omega,by intro;omega⟩
      intro r hr
      rw [digit (by omega)]
      unfold sum;omega
    obtain ⟨f,h⟩ := smallOrders.2
    refine ⟨58,14,f,h,by decide,?_,by decide,by omega,by omega,fun _ => repeat58 _⟩
    intro r hr
    rw [digit (by omega)]
    unfold sum;omega
  obtain ⟨p,V,rev,room,lim,fit,budget⟩ := profile (by omega : 4≤ m)
  obtain ⟨f,h⟩ := ceilingOfRev (10^m) rev
  exact ⟨V,9*p+1,f,h,room,fun _ b => shortSum (by omega),by omega,by omega,by omega,
    fun _ => ceilingOfRev _ rev⟩

end Classification.Decimal.Speed
end

-- Classification.Decimal.Gate.Catch
section
namespace Classification.Decimal.Speed
open Ascend

theorem prefixDigits {n J u : Nat} (div : 10^n ∣ J) (lt : u<10^n) :
    D.s (J+u)= D.s J+D.s u := by
  obtain ⟨q,h⟩ := div
  have g : D.s (q*10^n+0)= D.s q+D.s 0 := D.prefixSum q n 0 (D.pow_pos _)
  rw [D.s_zero,Nat.add_zero,Nat.add_zero] at g
  rw [h,Nat.mul_comm _ q,g];exact D.prefixSum q n _ lt

def bottom (x : Nat) : Nat → Nat
  | 0 => x+dig x
  | n+1 => min (bottom x n) (x+(n+1)+dig (x+(n+1)))

theorem bottomAt {x n y : Nat} (lo : x≤ y) (hi : y≤ x+n) :
    bottom x n≤ y+dig y := by
  induction n with
  | zero => rw [show y= x by omega,bottom]
  | succ n ih =>
    rw [bottom]
    by_cases e : y= x+(n+1)
    · rw [e];exact Nat.min_le_right _ _
    exact Nat.le_trans (Nat.min_le_left _ _) (ih (by omega))

theorem lowerBound {x y : Nat} (small : x<1320) (le : x≤ y) :
    bottom x 36≤ y+D.s y := by
  by_cases near : y≤ x+36
  · rw [digEq _ (by omega)];exact bottomAt le near
  have u := bottomAt (Nat.le_refl x) (by omega : x≤ x+36)
  rw [← digEq x (by omega)] at u
  have : D.s x≤36 := D.lowDigits 4 x (by change x<10000;omega)
  omega

/-- Check each lower update, stopping as soon as the line is reached. -/
def check : Nat → Nat → Nat → Bool
  | 0,i,x => decide (10*i≤ x)
  | n+1,i,x =>
    decide (10*i≤ x) || (decide (dig i≤ bottom x 36+10) &&
      check n (i+1) (bottom x 36+10-dig i))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem checks : (List.range 5).all (fun i => check (42-i) i 0)= true ∧
    (List.range 12).all (fun i => check (132-i) i 0)= true := by decide +kernel

variable {i x c n C V : Nat}

theorem sound (hc : 10≤ c) (hi : i+n≤132) (room : i+n≤10^V) (div : 10^V ∣ C)
    {z : Nat} (lower : z≤ x) (g : check n i z= true) :
    ∃ j y, j≤ C+(i+n) ∧ 10*j≤ y ∧ Path c (C+i) (10*C+x) j y := by
  induction n generalizing i x z with
  | zero =>
    rw [check,decide_eq_true_eq] at g
    exact ⟨C+i,10*C+x,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    by_cases high : 10*i≤ x
    · exact ⟨C+i,10*C+x,by omega,by omega,.refl _ _⟩
    rw [check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at g
    obtain ⟨safe,next⟩ := g.resolve_left (by omega)
    have w := lowerBound (by omega : z<1320) lower
    have d := digEq i (by omega)
    let y := x+D.s x+c-D.s i
    have b : bottom z 36+10-dig i≤ y := by unfold y;omega
    obtain ⟨j,v,lim,top,path⟩ := ih (by omega) (by omega) b next
    refine ⟨j,v,by omega,top,.step (y:=10*C+y) ?_ path⟩
    have align : 10^(V+1) ∣ 10*C := by rw [Nat.pow_succ'];exact Nat.mul_dvd_mul_left 10 div
    have lt : x<10^(V+1) := by rw [Nat.pow_succ];omega
    rw [prefixDigits div (show i<10^V by omega),prefixDigits align lt,
      show D.s (10*C)= D.s C by
        have e : D.s (10*C+0)= D.s C+0 := D.digit _ _ D.pos
        simpa only [Nat.add_zero] using e]
    unfold y;omega

theorem catchLine (hc : 10≤ c) (div : 10^V ∣ C) (room : 132≤10^V) (hi : i≤11) (x : Nat) :
    ∃ j y, j≤ C+132 ∧ 10*j≤ y ∧ Path c (C+i) (10*C+x) j y := by
  have g := checks.2
  simp only [List.all_eq_true,List.mem_range] at g
  have h := sound hc (by omega) (by omega) div (Nat.zero_le x) (g i (by omega))
  rw [Nat.add_sub_of_le (by omega : i≤132)] at h
  exact h

theorem catchShort (hc : 10≤ c) (div : 100 ∣ C) (hi : i≤4) (x : Nat) :
    ∃ j y, j≤ C+42 ∧ 10*j≤ y ∧ Path c (C+i) (10*C+x) j y := by
  have g := checks.1
  simp only [List.all_eq_true,List.mem_range] at g
  have h := sound (V:=2) hc (by omega) (by omega) div (Nat.zero_le x) (g i (by omega))
  rw [Nat.add_sub_of_le (by omega : i≤42)] at h
  exact h

end Classification.Decimal.Speed
end

-- Classification.Decimal.Gate.Pair
section
namespace Classification.Decimal.Speed
open Ascend

/-- Clock and position boundaries may differ. Both allow a suffix
    of m digits, with the two displayed digit budgets. -/
structure Pair (m c C B : Nat) : Prop where
  order : 2≤ m
  clock : 10^m ∣ C
  position : 10^m ∣ B
  pos : 0< B
  pre : D.s (C-1)+2≤ D.s (B-1)+c
  post : D.s C+9*m+9≤ D.s (B-1)+c
  tiny : m=2 → D.s C+36≤ D.s (B-1)+c

def Back (m c C B i x : Nat) :=
  ∃ j y, i< j ∧ j≤ C+11 ∧ (m=2 → j≤ C+1) ∧ B≤ y ∧ Path c i x j y

variable {m c C B V S i j x r : Nat} {f : Nat → Nat}

theorem after (p : Pair m c C B) (s : Control m V S f) (le : r≤ V) :
    Back m c C B C (B-1-r) := by
  have room := Nat.le_of_dvd p.pos p.position
  have size := s.room
  have order := p.order
  have big : 100≤10^m := D.pow_mono order
  by_cases tiny : m=2
  · have := s.two tiny
    have := p.tiny tiny
    have := s.digits r le
    have := leftDigits p.position p.pos (by omega : r<10^m)
    let y := B-1-r+D.s (B-1-r)+c-D.s C
    exact ⟨C+1,y,by omega,by omega,by omega,by unfold y;omega,
      .step (by unfold y;omega) (.refl _ _)⟩
  have := s.eleven
  let gain := 9*m-S
  have dec : S+gain=9*m ∧ V<11*gain := by unfold gain;omega
  suffices run : ∀ n t v, t+n=11 → v≤ V → v< n*gain →
      Back m c C B (C+t) (B-1-v) from run 11 0 r rfl le (by omega)
  intro n
  induction n with
  | zero => intro t v _ _ low;rw [Nat.zero_mul] at low;omega
  | succ n ih =>
    intro t v time low budget
    rw [Nat.succ_mul] at budget
    have := p.post
    have := s.digits v low
    have := leftDigits p.position p.pos (by omega : v<10^m)
    have := prefixDigits p.clock (by omega : t<10^m)
    have : D.s t≤9 := D.lowInclusive (u:=1) (by decide) (by change t≤10;omega)
    let y := B-1-v+D.s (B-1-v)+c-D.s (C+t)
    have e : y+D.s (C+t)= B-1-v+D.s (B-1-v)+c := by unfold y;omega
    by_cases done : B≤ y
    · exact ⟨C+t+1,y,by omega,by omega,by omega,done,.step e (.refl _ _)⟩
    have drop : B-1-y+gain≤ v := by omega
    obtain ⟨k,z,prog,lim,short,top,path⟩ :=
      ih (t+1) (B-1-y) (by omega) (by omega) (by omega)
    rw [show B-1-(B-1-y)= y by omega] at path
    exact ⟨k,z,by omega,lim,short,top,.step e path⟩

theorem before (p : Pair m c C B) (s : Control m V S f) (pos : 0< C)
    (time : i+j= C) (small : j≤10^m) (bound : r≤ f j) :
    Back m c C B i (B-1-r) := by
  have room := Nat.le_of_dvd p.pos p.position
  have size := s.room
  induction j generalizing i r with
  | zero =>
    rw [Nat.add_zero] at time
    subst i
    exact after p s (Nat.le_trans bound (s.cap.bound _ small))
  | succ j ih =>
    have := s.cap.bound _ small
    have := s.cap.bound j (by omega)
    have := s.cap.stay j small r bound
    have := p.pre
    have := leftDigits p.position p.pos (by omega : r<10^m)
    have clk := leftDigits p.clock pos small
    rw [show C-1-j= i by omega] at clk
    let y := B-1-r+D.s (B-1-r)+c-D.s i
    have e : y+D.s i= B-1-r+D.s (B-1-r)+c := by unfold y;omega
    by_cases done : B≤ y
    · exact ⟨i+1,y,by omega,by omega,by omega,done,.step e (.refl _ _)⟩
    obtain ⟨k,z,prog,lim,short,top,path⟩ :=
      ih (i:= i+1) (r:= B-1-y) (by omega) (by omega) (by omega)
    rw [show B-1-(B-1-y)= y by omega] at path
    exact ⟨k,z,by omega,lim,short,top,.step e path⟩

theorem returnPair (p : Pair m c C B) (time : i+1+j= C)
    (small : j<10^m) (high : B≤ x) (digits : D.s (C-1)+3≤ D.s x+c+9*m) :
    Back m c C B i x := by
  obtain ⟨V,S,f,s⟩ := control m p.order
  have := Nat.le_of_dvd p.pos p.position
  have := s.room
  have := s.cap.bound j (by omega)
  have := s.cap.fall j small
  have clk := leftDigits p.clock (by omega) small
  rw [show C-1-j= i by omega] at clk
  let y := x+D.s x+c-D.s i
  have e : y+D.s i= x+D.s x+c := by unfold y;omega
  by_cases done : B≤ y
  · exact ⟨i+1,y,by omega,by omega,by omega,done,.step e (.refl _ _)⟩
  obtain ⟨k,z,prog,lim,short,top,path⟩ :=
    before p s (by omega) time (Nat.le_of_lt small) (r:= B-1-y) (by omega)
  rw [show B-1-(B-1-y)= y by omega] at path
  exact ⟨k,z,by omega,lim,short,top,.step e path⟩

end Classification.Decimal.Speed
end

-- Classification.Decimal.Gate.Win
section
namespace Classification.Decimal.Restart
open Ascend Envelope

/-- Store the signed height w as X= P+w. At e=0 this is the ordinary
    comparison. At e=1 it represents the signed rule before a repeat. -/
def extra (P e X : Nat) := if X< P then e else 0

def Move (P a e i X Y : Nat) :=
  Y+D.s (i+extra P e X)= X+D.s X+a+extra P e X

inductive Win (P a e : Nat) : Nat → Nat → Prop
  | done {i X : Nat} (time : i≤ P) (high : 2*P≤ X) : Win P a e i X
  | step {i X Y : Nat} (eq : Move P a e i X Y) (next : Win P a e (i+1) Y) : Win P a e i X

variable {P a e h i j x y X Y : Nat}

theorem Win.time (p : Win P a e i X) : i≤ P := by
  induction p with
  | done t _ => exact t
  | step => omega

theorem Win.plain (p : Win P a 0 i X) :
    ∃ j Y, j≤ P ∧ 2*P≤ Y ∧ Path a i X j Y := by
  induction p with
  | done t g => exact ⟨_,_,t,g,.refl _ _⟩
  | step m _ ih =>
    obtain ⟨j,Z,t,top,q⟩ := ih
    simp only [Move,extra,ite_self,Nat.add_zero] at m
    exact ⟨j,Z,t,top,.step m q⟩

theorem taggedStep (m : Move P a e i X Y) (tag : Tagged a 0 i X) :
    Tagged a 0 (i+1) Y := by
  have := residue (i+extra P e X)
  have := residue X
  unfold Move at m
  have g : phase a 0 (i+1) Y=2*phase a 0 i X%9 := by unfold phase;omega
  unfold Tagged at *
  rw [g]
  have : phase a 0 i X<9 := Nat.mod_lt _ (by decide)
  omega

theorem prefixTag (h a i x : Nat) :
    Tagged a 0 i (10^h+x) ↔ Tagged (a+1) 0 i x := by
  have := power h
  have g : phase a 0 i (10^h+x)= phase (a+1) 0 i x := by unfold phase;omega
  unfold Tagged;rw [g]

theorem aboveStep (small : x<10^h) :
    Move (10^h) a e i (10^h+x) (10^h+y) ↔ y+D.s i= x+D.s x+(a+1) := by
  have g := Speed.prefixDigits (Nat.dvd_refl (10^h)) small
  rw [show D.s (10^h)=1 from D.powSum h] at g
  rw [Move,extra,if_neg (by omega),g,Nat.add_zero i];omega

theorem prepend (p : Path (a+1) i x j y) (next : Win (10^h) a e j (10^h+y)) :
    Win (10^h) a e i (10^h+x) := by
  induction p with
  | refl => exact next
  | @step i x v j z eq tail ih =>
    by_cases top : 10^h≤ x
    · have := next.time
      have := tail.order
      exact .done (by omega) (by omega)
    exact .step ((aboveStep (by omega)).mpr eq) (ih next)

theorem finish (p : Path (a+1) i x j y) (time : j≤10^h) (top : 10^h≤ y) :
    Win (10^h) a e i (10^h+x) :=
  prepend p (.done time (by omega))


end Classification.Decimal.Restart
end

-- Classification.Decimal.Gate.Early
section
namespace Classification.Decimal.Restart
open Ascend Speed Envelope

variable {m V S a e i j X : Nat} {f : Nat → Nat}

/-- The signed comparison is bounded below by the ordinary one
    in shifted coordinates, including at an arbitrary carry. -/
theorem takeStep {P lo : Nat} (h : lo+D.s i≤ X+D.s X+a) :
    ∃ Y, Move P a e i X Y ∧ lo≤ Y := by
  have := D.addSmall i (extra P e X)
  unfold Move
  exact ⟨X+D.s X+a+extra P e X-D.s (i+extra P e X),by omega,by omega⟩

theorem earlyStep (ha : 2≤ a) (ctl : Control m V S f) (time : i+1+j=10^m)
    (le : 10^(m+2)≤ X+1+f (j+1)) :
    ∃ Y, Move (10^(m+2)) a e i X Y ∧ 10^(m+2)≤ Y+1+f j := by
  have big : 10^m≤10^(m+2) := D.pow_mono (by omega : m≤ m+2)
  have room := ctl.room
  have bound := ctl.cap.bound j (by omega)
  have comp : D.s (10^m-1-j)+D.s j=9*m :=
    D.complement m j (by change j<10^m;omega)
  rw [show 10^m-1-j= i by omega] at comp
  suffices h : 10^(m+2)+D.s i≤ X+D.s X+a+1+f j by
    obtain ⟨Y,g,lo⟩ := takeStep (P:=10^(m+2)) (e:= e)
      (lo:=10^(m+2)-1-f j) (by omega : 10^(m+2)-1-f j+D.s i≤ X+D.s X+a)
    exact ⟨Y,g,by omega⟩
  by_cases pos : 10^(m+2)≤ X
  · have := ctl.cap.fall j (by omega)
    have := D.s_pos X (by omega)
    omega
  let r := 10^(m+2)-1-X
  have g := ctl.cap.stay j (by omega) r (by unfold r;omega)
  have w : D.s (10^(m+2)-1-r)+D.s r=9*(m+2) :=
    D.complement (m+2) r (by change r<10^(m+2);unfold r;omega)
  rw [show 10^(m+2)-1-r= X by unfold r;omega] at w
  unfold r at *;omega

def Starts (m a e : Nat) :=
  ∀ t x, t≤11 → (m=2 → t≤1) → Tagged (a+1) 0 (10^m+t) x →
    Win (10^(m+2)) a e (10^m+t) (10^(m+2)+x)

theorem atClock (ha : 2≤ a) (hm : 2≤ m) (ctl : Control m V S f)
    (later : Starts m a e) (le : 10^(m+2)≤ X+1+V)
    (tag : Tagged a 0 (10^m) X) :
    Win (10^(m+2)) a e (10^m) X := by
  let gain := 9*m-S
  have nine := ctl.eleven
  have g : gain+S=9*m ∧ V<11*gain := by unfold gain;omega
  have big : 100≤10^m := D.pow_mono hm
  have pos : 10^m≤10^(m+2) := D.pow_mono (by omega : m≤ m+2)
  have room := ctl.room
  suffices run : ∀ n t z, n+t=11 → Tagged a 0 (10^m+t) z →
      (m=2 → t≤1 ∧ (t=1 → 10^(m+2)≤ z)) →
      10^(m+2)≤ z+1+V → 10^(m+2)≤ z+n*gain →
      Win (10^(m+2)) a e (10^m+t) z from
    run 11 0 X rfl tag (by omega) le (by omega)
  intro n
  induction n with
  | zero =>
    intro t z time phase tiny _ high
    rw [Nat.zero_mul,Nat.add_zero z] at high
    rw [← Nat.add_sub_of_le high] at phase ⊢
    exact later t _ (by omega) (by omega) ((prefixTag _ _ _ _).mp phase)
  | succ n ih =>
    intro t z time phase tiny small high
    by_cases done : 10^(m+2)≤ z
    · rw [← Nat.add_sub_of_le done] at phase ⊢
      exact later t _ (by omega) (by omega) ((prefixTag _ _ _ _).mp phase)
    let r := 10^(m+2)-1-z
    have hr : r≤ V := by unfold r;omega
    have := ctl.digits r hr
    have d : D.s (10^(m+2)-1-r)+D.s r=9*(m+2) :=
      D.complement _ _ (by change r<10^(m+2);omega)
    rw [show 10^(m+2)-1-r= z by unfold r;omega] at d
    have clk := prefixDigits (Nat.dvd_refl (10^m)) (by omega : t<10^m)
    rw [show D.s (10^m)=1 from D.powSum m] at clk
    have : D.s t≤9 := D.lowInclusive (u:=1) (by decide) (by change t≤10;omega)
    obtain ⟨Y,step,lo⟩ := takeStep (P:=10^(m+2)) (e:= e)
      (show z+gain+D.s (10^m+t)≤ z+D.s z+a by omega)
    rw [Nat.succ_mul n] at high
    apply Win.step step
    apply ih (t+1) Y (by omega) (taggedStep step phase) _ (by omega) (by omega)
    intro eq
    have := ctl.two eq
    have := tiny eq
    have cost : D.s t=0 := by rw [show t=0 by omega,D.s_zero]
    have := D.addSmall (10^m+t) (extra (10^(m+2)) e z)
    unfold Move at step
    unfold r at hr;omega

theorem approach (ha : 2≤ a) (hm : 2≤ m) (later : Starts m a e)
    (time : i≤10^m) (pos : 10^(m+2)≤ X) (tag : Tagged a 0 i X) :
    Win (10^(m+2)) a e i X := by
  obtain ⟨V,S,f,ctl⟩ := control m hm
  suffices run : ∀ j t z, t+j=10^m → Tagged a 0 t z → 10^(m+2)≤ z+1+f j →
      Win (10^(m+2)) a e t z from run (10^m-i) i X (by omega) tag (by omega)
  intro j
  induction j with
  | zero =>
    intro t z time g le
    rw [Nat.add_zero] at time;subst t
    have := ctl.cap.bound 0 (Nat.zero_le _)
    exact atClock ha hm ctl later (by omega) g
  | succ j ih =>
    intro t z time g le
    obtain ⟨Y,step,lo⟩ := earlyStep (e:= e) ha ctl (by omega : t+1+j=10^m) le
    exact .step step (ih (t+1) Y (by omega) (taggedStep step g) lo)

end Classification.Decimal.Restart
end

-- Classification.Decimal.Gate.Speed
section
namespace Classification.Decimal.Speed
open Ascend

variable {c T i x m C j : Nat}

theorem tenShift (C : Nat) : D.s (10*C)= D.s C := by
  have e : D.s (10*C+0)= D.s C+0 := D.digit _ _ D.pos
  simpa only [Nat.add_zero] using e

theorem tenPair (hc : 10≤ c) (order : 2≤ m) (align : 10^m ∣ C)
    (pos : 0< C) (drop : D.s (C-1)+1= D.s C+9*m) : Pair m c C (10*C) := by
  have g : D.s (10*C-1)= D.s (C-1)+9 := by
    rw [show 10*C-1=10*(C-1)+9 by omega]
    exact D.digit _ _ (by decide)
  exact ⟨order,align,Nat.dvd_mul_left_of_dvd align 10,by omega,by omega,by omega,
    by intro;omega⟩

/-- No carry past the shared 100-block. The only close case is a
    single increment in the quotient, costing at most eight digit units. -/
theorem close (hc : 10≤ c) (track : 10*i≤ x) (same : i/100= x/10/100) :
    ∃ y, 10*(i+1)≤ y ∧ y+D.s i= x+D.s x+c := by
  have g : D.s x= D.s (x/10)+x%10 := D.s_div x
  have e (v : Nat) : D.s v= D.s (v/100)+((v%100)%10+(v%100)/10) := by
    have t : D.s v= D.s (v/100)+D.s (v%100) := D.splitDigit v 2
    rw [t,digit (x:= v%100) (by omega),sum]
  have a := e i
  rw [same] at a
  have b := e (x/10)
  suffices h : 10*(i+1)+D.s i≤ x+D.s x+c by
    exact ⟨x+D.s x+c-D.s i,by omega,by omega⟩
  by_cases eq : i= x/10
  · rw [eq];omega
  by_cases one : i+1= x/10
  · have rel : x/10%100= i%100+1 := by omega
    rw [rel] at b
    omega
  omega

theorem advance (hc : 10≤ c) (room : T=100 ∨ 1000 ∣ T) (track : 10*i≤ x) (small : x<10*T) :
    ∃ t y, i< t ∧ t≤ T ∧ 10*t≤ y ∧ Path c i x t y := by
  by_cases same : i/100= x/10/100
  · obtain ⟨v,high,eq⟩ := close hc track same
    exact ⟨i+1,v,by omega,by omega,high,.step eq (.refl _ _)⟩
  let N := 100*(i/100+1)
  obtain ⟨m,order,B,j,div,drop,eq,lt,high,dig⟩ :=
    chooseBoundary (i:= i) (C:= N) (x:= x/10) (Nat.dvd_mul_right _ _) (by unfold N;omega) (by unfold N;omega)
  have big : 0< B := by omega
  have stop : B+100≤ T ∧ (3≤ m → B+1000≤ T) := by
    have bt : B< T := by omega
    have mul : 100 ∣ B := Nat.dvd_trans (Nat.pow_dvd_pow 10 order) div
    have mulT : 100 ∣ T := by rcases room with e|d <;> omega
    refine ⟨by omega,?_⟩
    intro m3
    have : 1000 ∣ B := Nat.dvd_trans (Nat.pow_dvd_pow 10 m3) div
    rcases room with e|d <;> omega
  have g : D.s x= D.s (x/10)+x%10 := D.s_div _
  obtain ⟨t,y,prog,lim,tiny,up,p⟩ := returnPair (tenPair hc order div big drop)
    eq lt (by omega : 10*B≤ x) (by omega)
  by_cases front : 10*t≤ y
  · have : 100≤10^m := D.pow_mono order
    exact ⟨t,y,prog,by omega,front,p⟩
  have t0 : B+(t-B)= t := by omega
  have y0 : 10*B+(y-10*B)= y := by omega
  have recov : ∃ j z, j≤ T ∧ 10*j≤ z ∧ Path c t y j z := by
    by_cases short : m=2
    · subst m
      obtain ⟨j,z,h,r,a⟩ := catchShort hc div (by omega : t-B≤4) (y-10*B)
      rw [t0,y0] at a
      exact ⟨j,z,by omega,r,a⟩
    have bound := stop.2 (by omega)
    have wide : 1000≤10^m := D.pow_mono (by omega : 3≤ m)
    obtain ⟨j,z,h,r,a⟩ := catchLine hc div (by omega) (by omega : t-B≤11) (y-10*B)
    rw [t0,y0] at a
    exact ⟨j,z,by omega,r,a⟩
  obtain ⟨j,z,h,r,a⟩ := recov
  have := a.order
  exact ⟨j,z,by omega,by omega,r,p.trans a⟩

theorem onLine {i x : Nat} (hc : 10≤ c) (room : T=100 ∨ 1000 ∣ T) (time : i≤ T) (track : 10*i≤ x) :
    ∃ j y, j≤ T ∧ 10*T≤ y ∧ Path c i x j y := by
  by_cases top : 10*T≤ x
  · exact ⟨i,x,time,top,.refl _ _⟩
  obtain ⟨t,v,prog,lim,ok,p⟩ := advance hc room track (by omega : x<10*T)
  obtain ⟨j,y,b,h,q⟩ := onLine hc room lim ok
  exact ⟨j,y,b,h,p.trans q⟩
termination_by T-i
decreasing_by omega

theorem ten (hc : 10≤ c) (align : 1000 ∣ T) (pos : 0< T) (hi : i≤11) (x : Nat) :
    ∃ j y, j≤ T ∧ 10*T≤ y ∧ Path c i x j y := by
  have big := Nat.le_of_dvd pos align
  obtain ⟨t,v,lim,ok,p⟩ := catchLine (C:=0) hc (Nat.dvd_zero (10^3)) (by decide) hi x
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at p
  obtain ⟨j,y,b,h,q⟩ := onLine hc (.inr align) (by omega : t≤ T) ok
  exact ⟨j,y,b,h,p.trans q⟩

theorem speedTen {k : Nat} (hc : 10≤ c) (hk : 3≤ k) (hi : i≤11) (x : Nat) :
    ∃ j y, j≤10^k ∧ 10*10^k≤ y ∧ Path c i x j y :=
  ten hc (Nat.pow_dvd_pow 10 hk) (D.pow_pos _) hi x

theorem speed100 (hc : 10≤ c) (hi : i≤4) (x : Nat) :
    ∃ j y, j≤100 ∧ 1000≤ y ∧ Path c i x j y := by
  obtain ⟨t,v,lim,ok,p⟩ := catchShort (C:=0) hc (Nat.dvd_zero _) hi x
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at p
  obtain ⟨j,y,b,h,q⟩ := onLine hc (.inl rfl) (by omega : t≤100) ok
  exact ⟨j,y,b,h,p.trans q⟩

end Classification.Decimal.Speed
end

-- Classification.Decimal.Gate.Burst
section
namespace Classification.Decimal.Speed
open Ascend

variable {C B c b i x j y k h T E : Nat}

/-- Translate clock and position simultaneously. The last output
    may escape the suffix. Only earlier inputs use digit separation. -/
theorem translate (price : b+D.s C= c+D.s B)
    (clock : ∀ t< T, D.s (C+t)= D.s C+D.s t)
    (position : ∀ z< E, D.s (B+z)= D.s B+D.s z)
    (p : Path b i x j y) (limit : j≤ T) (high : E≤ y) :
    ∃ l z, l≤ C+T ∧ B+E≤ z ∧ Path c (C+i) (B+x) l z := by
  induction p with
  | refl => exact ⟨_,_,Nat.add_le_add_left limit _,Nat.add_le_add_left high _,.refl _ _⟩
  | @step i x y j z eq tail ih =>
    have := tail.order
    by_cases done : E≤ x
    · exact ⟨C+i,B+x,by omega,by omega,.refl _ _⟩
    obtain ⟨l,w,lim,top,r⟩ := ih limit high
    refine ⟨l,w,lim,top,.step (y:= B+y) ?_ r⟩
    rw [clock _ (by omega),position _ (by omega)]
    omega

theorem nineSum (p : Nat) : D.s (9*10^p)=9 := by
  have g : D.s (9*10^p+0)= D.s 9+D.s 0 := D.prefixSum 9 p 0 (D.pow_pos p)
  simpa only [Nat.add_zero,D.s_zero,show D.s 9=9 from D.small 9 (by decide)] using g

theorem beforeNine (p : Nat) : D.s (9*10^p-1)=9*p+8 := by
  have s : 0<10^p := D.pow_pos _
  have f : D.s (8*10^p+(10^p-1))= D.s 8+D.s (10^p-1) :=
    D.prefixSum 8 p _ (by change _<10^p;omega)
  have g : D.s (10^p-1-0)+D.s 0=9*p := D.complement p 0 s
  rw [Nat.sub_zero,D.s_zero,Nat.add_zero] at g
  rw [show 9*10^p-1=8*10^p+(10^p-1) by omega,f,g,show D.s 8=8 from D.small 8 (by decide)]
  omega

theorem overNine (price : 10≤ c+9-D.s C) (big : 3≤ k)
    (div : 10^k ∣ C) (time : i≤11) (top : 9*10^(k+1)≤ x) :
    ∃ j y, j≤ C+10^k ∧ 10^(k+2)≤ y ∧ Path c (C+i) x j y := by
  obtain ⟨j,y,lim,large,p⟩ := speedTen price big time (x-9*10^(k+1))
  have h : 10*10^k=10^(k+1) := Nat.pow_succ'.symm
  rw [h] at large
  have e : (c+9-D.s C)+D.s C= c+D.s (9*10^(k+1)) := by rw [nineSum];omega
  obtain ⟨l,z,hz,up,r⟩ := translate e (fun _ => prefixDigits div)
    (fun _ => prefixDigits (Nat.dvd_mul_left _ 9)) p lim large
  rw [Nat.add_sub_of_le top] at r
  rw [show 10^(k+2)=10*10^(k+1) from Nat.pow_succ']
  exact ⟨l,z,hz,by omega,r⟩

theorem shortDigits (hh : 64≤ h) (small : x≤81*h) : D.s x≤ h := by
  let p := h/9-1
  have g : 300*p+600<10^p := Reverse.growth D p (by unfold p;omega)
  have bound : x<10^(p+1) := by rw [Nat.pow_succ];unfold p at *;omega
  have low : D.s x≤9*(p+1) := D.lowDigits (p+1) x bound
  unfold p at *;omega

theorem approachNine (hh : 64≤ h) (c : Nat) (near : 9*10^(h-1)≤ x+81*h+1) :
    ∃ i z, i≤11 ∧ 9*10^(h-1)≤ z ∧ Path c 0 x i z := by
  let Q := 10^(h-1)
  have big : 300*(h-1)+600< Q := Reverse.growth D _ (by omega)
  suffices go : ∀ n i z, i+n=11 → 9*Q≤ z+81*h+1 → 9*Q≤ z+n*(8*h-10) →
      ∃ j y, j≤11 ∧ 9*Q≤ y ∧ Path c i z j y from go 11 0 x rfl near (by change 9*Q≤_ at near;omega)
  intro n
  induction n with
  | zero =>
    intro i z time _ enough
    rw [Nat.zero_mul] at enough
    exact ⟨i,z,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    intro i z time close enough
    rw [Nat.succ_mul n] at enough
    by_cases hit : 9*Q≤ z
    · exact ⟨i,z,by omega,hit,.refl _ _⟩
    let r := 9*Q-1-z
    have hr : r≤81*h := by unfold r;omega
    have d := shortDigits hh hr
    have e := leftDigits (m:= h-1) (Nat.dvd_mul_left Q 9)
      (by omega : 0<9*Q) (show r< Q by omega)
    rw [show 9*Q-1-r= z by unfold r;omega] at e
    have : D.s (9*Q-1)=9*(h-1)+8 := beforeNine _
    have : D.s i≤9 := D.lowInclusive (u:=1) (by decide) (by change i≤10;omega)
    let w := z+D.s z+c-D.s i
    have eq : w+D.s i= z+D.s z+c := by unfold w;omega
    have : z+(8*h-10)≤ w := by omega
    obtain ⟨j,y,lim,high,p⟩ := ih (i+1) w (by omega) (by omega) (by omega)
    exact ⟨j,y,lim,high,.step eq p⟩

theorem burst (hh : 64≤ h) (near : 9*10^(h-1)≤ x+81*h+1) :
    ∃ j y, j≤10^(h-2) ∧ 10^h≤ y ∧ Path 3 0 x j y := by
  obtain ⟨i,z,time,high,p⟩ := approachNine hh 3 near
  rw [show h-1= h-2+1 by omega] at high
  obtain ⟨j,y,hj,top,path⟩ := overNine (C:=0) (k:= h-2) (c:=3)
    (by rw [D.s_zero];omega) (by omega) (Nat.dvd_zero _) time high
  rw [Nat.zero_add] at path
  rw [Nat.zero_add] at hj
  rw [Nat.sub_add_cancel (by omega : 2≤ h)] at top
  exact ⟨j,y,hj,top,p.trans path⟩

end Classification.Decimal.Speed
end

-- Classification.Decimal.Gate.Local
section
namespace Classification.Decimal.Restart
open Ascend Envelope Speed

variable {m a e i x K : Nat}

theorem tagIff {c j y : Nat} : allowed c j y= true ↔ Tagged c 0 j y := by
  simp only [allowed,decide_eq_true_eq,Tagged,phase]
  omega

theorem shiftedTag (m a i x : Nat) :
    Tagged (a+1) 0 (10^m+i) x ↔ Tagged a 0 i x := by
  have := power m
  have g : phase (a+1) 0 (10^m+i) x= phase a 0 i x := by unfold phase;omega
  unfold Tagged;rw [g]

/-- Once the translated height reaches 100 the aligned lower bound
    applies through 9R. -/
def Middle (m a : Nat) := ∀ i x, i≤10^(m+1) → 9*10^m≤ x → Tagged (a+1) 0 i x →
  ∃ j y, j≤10^(m+2) ∧ 10^(m+2)≤ y ∧ Path (a+1) i x j y

theorem middleEntry (ha : 2≤ a ∧ a≤5) (hm : 3≤ m) (mid : Middle m a)
    (hi : i≤100) (top : 100≤ x) (ph : Tagged a 0 i x) :
    Win (10^(m+2)) a e (10^m+i) (10^(m+2)+x) := by
  have b := ha
  have big : 1000≤10^m := D.pow_mono hm
  have first : Ready 100 i x := ⟨Nat.dvd_refl _,top,.inl hi⟩
  have div : 100 ∣ 9*10^m := Nat.dvd_mul_left_of_dvd
    (Nat.pow_dvd_pow 10 (by omega : 2≤ m)) 9
  obtain ⟨j,y,lim,high,path⟩ := fromReady b div (by omega) first (tagIff.mpr ph)
  have eq : a+D.s (10^m)=(a+1)+D.s 0 := by
    rw [show D.s (10^m)=1 from D.powSum m,D.s_zero]
  have clk (t : Nat) (lt : t<9*10^m) : D.s (10^m+t)= D.s (10^m)+D.s t := by
    have split : D.s t= D.s (t/10^m)+D.s (t%10^m) := D.splitDigit t m
    have q : t/10^m<9 := (Nat.div_lt_iff_lt_mul (D.pow_pos m)).mpr lt
    have low := Nat.mod_lt t (D.pow_pos m)
    have f : D.s ((t/10^m+1)*10^m+t%10^m)= D.s (t/10^m+1)+D.s (t%10^m) :=
      D.prefixSum _ m _ low
    have id : (t/10^m+1)*10^m+t%10^m=10^m+t := by
      rw [Nat.succ_mul,Nat.mul_comm (t/10^m),Nat.add_right_comm,Nat.div_add_mod,Nat.add_comm t]
    rw [id,D.small (t/10^m+1) (by change _<10;omega)] at f
    rw [split,f,D.small (t/10^m) (by change _<10;omega),show D.s (10^m)=1 from D.powSum m]
    omega
  obtain ⟨k,z,hk,hz,t⟩ := translate eq clk (by intro v _;simp only [Nat.zero_add,D.s_zero]) path lim high
  rw [Nat.zero_add] at hz t
  have phase := t.phase (tagIff.mpr ((shiftedTag m a i x).mpr ph))
  obtain ⟨l,w,stop,g,f⟩ := mid k z (by rw [Nat.pow_succ];omega) hz (tagIff.mp phase)
  exact finish (t.trans f) stop g

theorem movePath {k z : Nat} (hm : 3≤ m) (path : Path a i x k z) (lim : k≤100) :
    Path (a+1) (10^m+i) x (10^m+k) z := by
  have big : 1000≤10^m := D.pow_mono hm
  induction path with
  | refl => exact .refl _ _
  | @step l u v k z eq rest ih =>
    have := rest.order
    apply Path.step _ (ih lim)
    change v+D.s (10^m+l)=_
    rw [prefixDigits (Nat.dvd_refl (10^m)) (by omega),show D.s (10^m)=1 from D.powSum m]
    omega

theorem localTrial (ha : 2≤ a ∧ a≤5) (hm : 3≤ m) (mid : Middle m a)
    (test : Trial a K i x) (budget : K≤36) (ph : Tagged a 0 i x) :
    Win (10^(m+2)) a e (10^m+i) (10^(m+2)+x) := by
  have big : 1000≤10^m := D.pow_mono hm
  have wide : 10^m≤10^(m+2) := D.pow_mono (by omega : m≤ m+2)
  have b := ha
  have clock (t : Nat) (ht : t<100) : D.s (10^m+t)=1+D.s t := by
    rw [prefixDigits (Nat.dvd_refl (10^m)) (by omega),show D.s (10^m)=1 from D.powSum m]
  induction test with
  | top hi high => exact middleEntry ha hm mid hi high ph
  | @step i x y hi hx eq _ ih =>
    have g := nextPhase (tagIff.mpr ph) eq
    apply Win.step _ (ih (tagIff.mp g))
    rw [aboveStep (by omega)]
    change y+D.s (10^m+i)=_
    rw [clock i hi]
    omega
  | @dip i x r hx eq _ time small cost =>
    let P := 10^(m+2)
    let X := P-1-r
    have neg : X< P := by unfold X P;omega
    have comp : D.s X+D.s r=9*(m+2) :=
      D.complement _ _ (by change r<10^(m+2);omega)
    have up := clock i (by omega)
    have digit := prefixDigits (Nat.dvd_refl P) (show x< P by unfold P;omega)
    rw [show D.s P=1 from D.powSum _] at digit
    have first : Move P a e (10^m+i) (P+x) X := by
      rw [Move,extra,if_neg (by omega),Nat.add_zero (10^m+i),digit,up]
      unfold X P at *;omega
    have clk := clock (i+1) (by omega)
    have low : P+threshold (i+2)+D.s (10^m+i+1)≤ X+D.s X+a := by
      rw [Nat.add_assoc (10^m) i 1]
      unfold X P at *;omega
    obtain ⟨Y,next,le⟩ := takeStep (P:= P) (e:= e) low
    let y := Y-P
    have id : Y= P+y := by unfold y;omega
    rw [id] at next
    have tag := (prefixTag (m+2) a (10^m+i) x).mpr ((shiftedTag m a i x).mpr ph)
    have pt := taggedStep next (taggedStep first tag)
    have py := (shiftedTag m a (i+2) y).mp ((prefixTag (m+2) a (10^m+(i+2)) y).mp pt)
    have t := direct b time (tagIff.mpr py) (by unfold y;omega)
    obtain ⟨k,z,hk,hz,path⟩ := directExit zero t
    rw [Nat.zero_add,Nat.zero_add] at path
    have pz := tagIff.mp (path.phase (tagIff.mpr py))
    apply Win.step first
    apply Win.step next
    apply prepend (movePath hm path (by omega))
    exact middleEntry ha hm mid (by omega) (by omega) pz

end Classification.Decimal.Restart
end

-- Classification.Decimal.Gate.Hold
section
namespace Classification.Decimal.Restart
open Ascend Speed

variable {m V S i x : Nat} {f : Nat → Nat}

private theorem nineSum (p : Nat) : D.s (9*10^p)=9 := by
  have g : D.s (9*10^p+0)= D.s 9+D.s 0 := D.prefixSum 9 p 0 (D.pow_pos p)
  simpa only [Nat.add_zero,D.s_zero,show D.s 9=9 from D.small 9 (by decide)] using g

private theorem beforeNine (p : Nat) : D.s (9*10^p-1)=9*p+8 := by
  have s : 0<10^p := D.pow_pos _
  have f : D.s (8*10^p+(10^p-1))= D.s 8+D.s (10^p-1) :=
    D.prefixSum 8 p _ (by change _<10^p;omega)
  have g : D.s (10^p-1-0)+D.s 0=9*p := D.complement p 0 s
  rw [Nat.sub_zero,D.s_zero,Nat.add_zero] at g
  rw [show 9*10^p-1=8*10^p+(10^p-1) by omega,f,g,show D.s 8=8 from D.small 8 (by decide)]
  omega

theorem pairNine (hm : 3≤ m) : Pair m 3 (10^(m+1)) (9*10^m) := by
  have d := beforeNine m
  have c : D.s (10^(m+1)-1)+D.s 0=9*(m+1) := D.complement (m+1) 0 (D.pow_pos _)
  have h : D.s (10^(m+1))=1 := D.powSum _
  have : 0<10^m := D.pow_pos _
  refine ⟨by omega,Nat.pow_dvd_pow 10 (by omega),Nat.dvd_mul_left _ _,by omega,?_,by omega,by omega⟩
  omega

/-- Keep the attained level 9R within a reverse ceiling until U=10R.
    The clock uses m+1 digits while the position uses only m. -/
theorem hold (hm : 3≤ m) (ctl : Control m V S f)
    (time : i≤10^(m+1)) (height : 9*10^m≤ x) :
    ∃ y, 9*10^m≤ y+1+V ∧ Path 3 i x (10^(m+1)) y := by
  obtain ⟨g,b⟩ := ctl.wide hm
  have pre := (pairNine hm).pre
  have room := ctl.room
  have linear : 9*(m+1)≤10^m := by have := Envelope.growth m hm;omega
  suffices go : ∀ n t z, t+n=10^(m+1) → 9*10^m≤ z+1+g n →
      ∃ y, 9*10^m≤ y+1+V ∧ Path 3 t z (10^(m+1)) y from
    go (10^(m+1)-i) i x (by omega) (by omega)
  intro n
  induction n with
  | zero =>
    intro t z e low
    rw [Nat.add_zero] at e;subst t
    have := b.bound 0 (Nat.zero_le _)
    exact ⟨z,by omega,.refl _ _⟩
  | succ n ih =>
    intro t z e low
    have small : n<10^(m+1) := by omega
    have cap := b.bound n (by omega)
    have cost : D.s (10^(m+1)-1-n)+D.s n=9*(m+1) := D.complement _ _ small
    rw [show 10^(m+1)-1-n= t by omega] at cost
    have goal : 9*10^m+D.s t≤ z+D.s z+3+1+g n := by
      by_cases top : 9*10^m≤ z
      · by_cases far : 10*10^m≤ z
        · omega
        have d := prefixDigits (Nat.dvd_mul_left (10^m) 9) (show z-9*10^m<10^m by omega)
        rw [Nat.add_sub_of_le top,nineSum] at d
        have := b.fall n small
        omega
      let r := 9*10^m-1-z
      have := b.bound (n+1) small
      have q := leftDigits (Nat.dvd_mul_left (10^m) 9) (by omega) (show r<10^m by unfold r;omega)
      rw [show 9*10^m-1-r= z by unfold r;omega,beforeNine] at q
      have := b.stay n small r (by unfold r;omega)
      unfold r at *;omega
    let y := z+D.s z+3-D.s t
    have step : y+D.s t= z+D.s z+3 := by unfold y;omega
    obtain ⟨v,h,p⟩ := ih (t+1) y (by omega) (by omega)
    exact ⟨v,h,.step step p⟩

/-- For m=3 even a uniform decrease of 15 suffices in four steps. -/
private theorem tinyReturn (le : 9*10^3≤ x+1+58) :
    ∃ i y, i≤4 ∧ 9*10^3≤ y ∧ Path 3 (10^4) x (10^4+i) y := by
  let B := 9*10^3
  suffices go : ∀ n t z, t+n=4 → B≤ z+15*n →
      ∃ i y, i≤4 ∧ B≤ y ∧ Path 3 (10^4+t) z (10^4+i) y from
    go 4 0 x rfl (by unfold B;omega)
  intro n
  induction n with
  | zero =>
    intro t z time bound
    exact ⟨t,z,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    intro t z time bound
    by_cases high : B≤ z
    · exact ⟨t,z,by omega,high,.refl _ _⟩
    let r := B-1-z
    have small : r<60 := by unfold r;omega
    have d := leftDigits (Nat.dvd_mul_left (10^3) 9) (by decide) (show r<10^3 by omega)
    rw [show 9*10^3-1-r= z by unfold r B at *;omega,beforeNine] at d
    have : D.s r≤14 := by rw [digit (by omega)];unfold sum;omega
    have s := prefixDigits (Nat.dvd_refl (10^4)) (show t<10^4 by omega)
    rw [show D.s (10^4)=1 from D.powSum _,D.small t (by change t<10;omega)] at s
    let y := z+D.s z+3-D.s (10^4+t)
    have eq : y+D.s (10^4+t)= z+D.s z+3 := by unfold y;omega
    obtain ⟨i,v,lim,hit,path⟩ := ih (t+1) y (by omega) (by omega)
    exact ⟨i,v,lim,hit,.step eq path⟩

theorem available (hm : 3≤ m) (time : i≤10^(m+1)) (top : 9*10^m≤ x) :
    ∃ t z, t≤11 ∧ (m=3 → t≤4) ∧ 9*10^m≤ z ∧ Path 3 i x (10^(m+1)+t) z := by
  obtain ⟨V,S,f,ctl⟩ := control m (by omega)
  obtain ⟨y,le,path⟩ := hold hm ctl time top
  by_cases tiny : m=3
  · subst m
    have := ctl.three rfl
    obtain ⟨t,z,h,up,q⟩ := tinyReturn (by omega : 9*10^3≤ y+1+58)
    exact ⟨t,z,by omega,by omega,up,path.trans q⟩
  by_cases hit : 9*10^m≤ y
  · exact ⟨0,y,by decide,by omega,hit,path⟩
  let r := 9*10^m-1-y
  have gr : 9*10^m-1-r= y := by unfold r;omega
  obtain ⟨j,z,prog,lim,_,up,q⟩ := Speed.after (pairNine hm) ctl (show r≤ V by unfold r;omega)
  rw [gr] at q
  refine ⟨j-10^(m+1),z,by omega,by omega,up,?_⟩
  rw [Nat.add_sub_of_le (Nat.le_of_lt prog)]
  exact path.trans q

end Classification.Decimal.Restart
end

-- Classification.Decimal.Gate.Run
section
namespace Classification.Decimal.Restart
open Ascend Speed

variable {m i x : Nat}

theorem runUp (hm : 3≤ m) (time : i≤10^(m+1)) (top : 9*10^m≤ x) :
    ∃ t y, t≤10^(m-1) ∧ 10^(m+1)≤ y ∧ Path 3 i x (10^(m+1)+t) y := by
  obtain ⟨t,z,lim,tiny,high,p⟩ := available hm time top
  let U := 10^(m+1)
  let B := 9*10^m
  have s : D.s U=1 := D.powSum _
  have q : D.s B=9 := nineSum m
  have bound : ∃ j y, j≤10^(m-1) ∧ 10^m≤ y ∧ Path 11 t (z-B) j y := by
    by_cases eq : m=3
    · have := speed100 (by omega : 10≤11) (tiny eq) (z-B)
      rw [eq]
      exact this
    obtain ⟨j,y,l,b,r⟩ := speedTen (by omega : 10≤11)
      (show 3≤ m-1 by omega) lim (z-B)
    rw [← Nat.pow_succ',show (m-1).succ= m by omega] at b
    exact ⟨j,y,l,b,r⟩
  obtain ⟨j,y,hj,hy,r⟩ := bound
  have price : 11+D.s U=3+D.s B := by omega
  have cd : 10^(m-1) ∣ U := Nat.pow_dvd_pow 10 (by omega)
  have pd : 10^m ∣ B := Nat.dvd_mul_left _ _
  obtain ⟨k,w,hk,up,g⟩ := translate price (fun _ => prefixDigits cd)
    (fun _ => prefixDigits pd) r hj hy
  rw [Nat.add_sub_of_le (show B≤ z from high)] at g
  have lo := g.order
  have goal : U≤ w := by unfold B at up;unfold U;rw [Nat.pow_succ];omega
  refine ⟨k-U,w,by omega,goal,?_⟩
  change Path _ _ _ (U+(k-U)) _
  rw [Nat.add_sub_of_le (by omega : U≤ k)]
  exact p.trans g

end Classification.Decimal.Restart
end

-- Classification.Decimal.Gate.Late
section
namespace Classification.Decimal.GateBound

open Envelope

/-- A common late threshold for the three preceding coefficients. -/
def late (h d : Nat) := (d*10^7+1)*10^(h-8)

theorem heavy {q d : Nat} (lo : d*10^7+1≤ q) (hi : q<10^8) : d+1≤ D.s q := by
  have split : D.s q= D.s (q/10^7)+D.s (q%10^7) := D.splitDigit q 7
  rw [D.small (q/10^7) (by change _<10;omega)] at split
  by_cases high : d+1≤ q/10^7
  · omega
  have := D.s_pos (q%10^7) (by omega)
  omega

theorem size (h : Nat) (hh : 64≤ h) :
    let p := (h-18)/2
    3≤ p ∧ 2*p+10≤ h-8 ∧ 9*h+5≤10^p ∧
      2*10^(p+4)+9*h+6≤10^(h/2) ∧ 10^(h/2)<10^h := by
  intro p
  have hp : 3≤ p ∧ h≤2*p+19 ∧ 2*p+10≤ h-8 ∧ p+5≤ h/2 := by unfold p;omega
  have g : 300*p+600<10^p := Reverse.growth D p (by omega)
  have e : 10^p≤10^(p+4) := D.pow_mono (by omega : p≤ p+4)
  have t : 10^(p+5)≤10^(h/2) := D.pow_mono hp.2.2.2
  rw [show 10^(p+5)=10^(p+4)*10 from Nat.pow_succ _ _] at t
  have : 10^(h/2)<10^h := D.powStrict (by omega : h/2< h)
  omega

private theorem lateLess {a b c : Nat} (ha : a< c) (hb : b≤ c-a-1) : a+b< c := by omega

theorem lateCap {d h i j x y : Nat} (hd : 1≤ d ∧ d≤3) (hh : 64≤ h)
    (init : x≤9*h+5) (lo : late h d≤ i) (hi : j≤10^h)
    (tag : Tagged (2+d) 0 i x) (path : Track (2+d) 0 i x j y) :
    y+9*h+6≤10^(h/2) := by
  let p := (h-18)/2
  let L := 10^(h-8)
  let u := d*10^7+1
  let t := 10^8-u-1
  have range : u<10^8 := by unfold u;omega
  have span : late h d+(t+1)*L=10^h := by
    change u*L+(t+1)*L=10^h
    rw [← Nat.add_mul,show u+(t+1)=10^8 by unfold t;omega]
    unfold L
    rw [← Nat.pow_add,Nat.add_sub_of_le (by omega : 8≤ h)]
  obtain ⟨hp,len,base,big,_⟩ := size h hh
  have blocks (s : Nat) (hs : s≤ t) :
      Block (2+d) 0 (late h d+s*L) L (0+s*0) (10^p) (2*10^(p+4)) (10^p) := by
    change Block _ _ (u*L+s*L) _ _ _ _ _
    rw [← Nat.add_mul,Nat.mul_zero,Nat.add_zero]
    have q := heavy (show d*10^7+1≤ u+s by unfold u;omega)
      (lateLess (a:= u) (b:= s) (c:=10^8) range hs)
    apply translate (n:= h-8) (c':=1) (d':= D.s (u+s)-(d+1))
      _ _ (longFloor weak hp len _)
    · rw [D.s_zero];omega
    intro;omega
  have g := concat (R:=0) (by omega) blocks
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at g
  have b := g lo (by omega) (by unfold p;omega) tag path
  unfold p at b;omega

end Classification.Decimal.GateBound
end

-- Classification.Decimal.Gate.Fresh
section
namespace Classification.Decimal.GateBound

open Envelope Clock

/-- The sign estimate is uniform over all inputs and all repeat counts. -/
def Negative (h : Nat) := ∀ c u i r w, Setup D h c u → i<10^h →
    Run D h c u i r w → 8*(-1-w)≤9*(9*(h:Int))

theorem eventually : ∃ T, ∀ h≥ T, Negative h := by
  obtain ⟨T,g⟩ := Reverse.signed D 1
  refine ⟨T,?_⟩
  intro h ht c u i r w s hi p
  obtain ⟨E,lim,b⟩ := g h ht
  change 10*E≤9*h at lim
  have z : -1-w≤((9*h+E:Nat):Int) := b c u i r w (fits D s) s.init hi p
  omega

structure Scene (h d u : Nat) : Prop where
  stage : 1≤ d ∧ d≤3
  height : 64≤ h
  setup : Setup D h (2+d) u
  input : Admits D 9 decLabel 1 h (2+d) u
  negative : Negative h

variable {h d u i j r n v : Nat} {w : Int}

theorem runTag (s : Scene h d u) (path : Run D h (2+d) u i r w)
    (nonneg : 0≤ w) : Tagged (2+d) 0 i w.toNat := by
  obtain ⟨m,e⟩ := Clock.phase D (fits D s.setup) path
  change w-i+(2+d:Nat)-1= -((2^(i+r)*(u+drift D h (2+d)):Nat):Int)+9*m at e
  have eq : Envelope.phase (2+d) 0 i w.toNat=(2^(i+r)*(u+drift D h (2+d)))%9 := by
    unfold Envelope.phase;omega
  have label : decLabel (Envelope.phase (2+d) 0 i w.toNat)=1 := by
    rw [eq,table10.power (by decide)]
    exact s.input.2.1
  have units : ∀ r : Fin 9, decLabel r.val=1 → r.val%3≠0 := by decide
  exact units ⟨Envelope.phase (2+d) 0 i w.toNat,Nat.mod_lt _ (by decide)⟩ label

/-- The current nonnegative portion began small and after the cutoff. -/
def Fresh (h d i : Nat) (w : Int) :=
  0≤ w → ∃ k x, late h d≤ k ∧ x≤9*h+5 ∧ Tagged (2+d) 0 k x ∧
    Track (2+d) 0 k x i w.toNat

theorem freshStart (s : Scene h d u) (path : Run D h (2+d) u i r w)
    (lo : late h d≤ i) (low : w≤((9*h+5:Nat):Int)) : Fresh h d i w := by
  intro nonneg
  exact ⟨i,w.toNat,lo,by omega,runTag s path nonneg,.start⟩

theorem freshCap (s : Scene h d u) (hi : i<10^h)
    (small : Fresh h d i w) (nonneg : 0≤ w) : w.toNat+9*h+6≤10^(h/2) := by
  obtain ⟨_,_,lo,x,ph,p⟩ := small nonneg
  exact lateCap s.stage s.height x lo (Nat.le_of_lt hi) ph p

theorem freshStep (s : Scene h d u) (p : Run D h (2+d) u i r w)
    (lo : late h d≤ i) (hi : i<10^h) (small : Fresh h d i w) :
    trial D h (2+d) i w<((10^h:Nat):Int) ∧
    Run D h (2+d) u (i+1) r (trial D h (2+d) i w) ∧
    Fresh h d (i+1) (trial D h (2+d) i w) := by
  have ok := (safe D s.setup.large (fits D s.setup) s.setup.init p hi).1
  have fit : 9*h+(2+d)≤10^h := fits D s.setup
  have coeff : 2+d≤5 := by have := s.stage;omega
  by_cases nonneg : 0≤ w
  · have cap := freshCap s hi small nonneg
    have g := (size h s.height).2.2.2.2
    have digits : D.s w.toNat≤9*h := D.lowDigits h _ (by change _<10^h;omega)
    let y := trial D h (2+d) i w
    have eq : y= w+D.s w.toNat+(2+d:Nat)-D.s i := by unfold y;rw [trial,if_pos nonneg]
    have top : y<((10^h:Nat):Int) := by omega
    refine ⟨top,.advance p ok top,?_⟩
    intro good
    change 0≤ y at good
    obtain ⟨k,x,hk,l,t,path⟩ := small nonneg
    refine ⟨k,x,hk,l,t,.step path ?_ ?_⟩
    · change y.toNat+D.s i+0≤_;omega
    change Envelope.phase (2+d) 0 (i+1) y.toNat=_
    have := residue w.toNat
    have := residue i
    unfold Envelope.phase;omega
  have eq : trial D h (2+d) i w= w+(9*h:Nat)+(2+d:Nat)-D.s (-1-w).toNat-D.s (i+1) := by
    rw [trial,if_neg nonneg];rfl
  have top : trial D h (2+d) i w<((10^h:Nat):Int) := by omega
  have next : Run D h (2+d) u (i+1) r (trial D h (2+d) i w) := .advance p ok top
  exact ⟨top,next,freshStart s next (by omega) (by omega)⟩

end Classification.Decimal.GateBound
end

-- Classification.Decimal.Gate.Reset
section
namespace Classification.Decimal.GateBound
open Clock

variable {h d u i j r n v : Nat} {w : Int}

/-- Keep the repeat count fixed while traversing the rest of the block. -/
theorem finishRows (s : Scene h d u) (p : Run D h (2+d) u i r w)
    (lo : late h d≤ i) (small : Fresh h d i w) (start : i≤ j) (time : j<10^h) :
    ∃ z, Run D h (2+d) u j r z ∧ Fresh h d j z ∧
      trial D h (2+d) j z<((10^h:Nat):Int) := by
  induction j with
  | zero =>
    have g := freshStep s p lo (by omega) small
    rw [show i=0 by omega] at g p small
    exact ⟨w,p,small,g.1⟩
  | succ j ih =>
    by_cases eq : i= j+1
    · have g := freshStep s p lo (by omega) small
      rw [eq] at g p small
      exact ⟨w,p,small,g.1⟩
    obtain ⟨z,t,v,_⟩ := ih (by omega) (by omega)
    obtain ⟨_,m,b⟩ := freshStep s t (by omega) (by omega) v
    exact ⟨_,m,b,(freshStep s m (by omega) time b).1⟩

theorem lateResult (s : Scene h d u) (p : Run D h (2+d) u i r w)
    (lo : late h d≤ i) (hi : i<10^h) (small : Fresh h d i w)
    (hit : Passes D h (2+d) u n v) : Near h (10^(h/2)) v := by
  have pos : 0<10^h := D.pow_pos _
  have t : 10^h-1<10^h := by omega
  obtain ⟨z,path,b,no⟩ := finishRows s p lo small (by omega : i≤10^h-1) t
  rw [identify D s.setup (by omega : 10^h-1+1=10^h) path no hit]
  unfold Near output
  split
  next neg =>
    have := s.negative _ _ _ _ _ s.setup t path
    left;omega
  next ge =>
    have e := freshCap s t b (by omega)
    have cap := (size h s.height).2.2.2.2
    have co : 2+d≤5 := by have := s.stage;omega
    have : D.s z.toNat≤9*h := D.lowDigits h _ (by change _<10^h;omega)
    right
    change 10^h≤(((10^h:Nat):Int)-1-z-D.s z.toNat-(2+d:Nat)+(9*h:Nat)).toNat+10^(h/2)
    omega

/-- A repeat on row i. No condition on earlier repeats is imposed. -/
def RepeatAt (h c u i : Nat) := ∃ r w, Run D h c u i r w ∧
  (10^h:Nat)≤ trial D h c i w

theorem reset (s : Scene h d u) (p : RepeatAt h (2+d) u i)
    (hi : i<10^h) :
    ∃ r x, x≤9*h+5 ∧ Run D h (2+d) u i (r+1) (x:Nat) := by
  obtain ⟨r,w,t,big⟩ := p
  have ok := (safe D s.setup.large (fits D s.setup) s.setup.init t hi).1
  have g := repeatSmall D (fits D s.setup) ok big
  let z : Int := trial D h (2+d) i w-(10^h:Nat)
  have hz : 0≤ z := g.2.1
  have ub : z<((9*h+(2+d):Nat):Int) := g.2.2.1
  have := s.stage
  refine ⟨r,z.toNat,by omega,?_⟩
  rw [Int.toNat_of_nonneg hz]
  exact .repeatRow t ok big

theorem lateRepeat (s : Scene h d u) (p : RepeatAt h (2+d) u i)
    (lo : late h d≤ i) (hi : i<10^h) (hit : Passes D h (2+d) u n v) :
    Near h (10^(h/2)) v := by
  obtain ⟨r,x,ub,t⟩ := reset s p hi
  exact lateResult s t lo hi (freshStart s t lo (by omega)) hit

end Classification.Decimal.GateBound
end

-- Classification.Decimal.Gate.Physical
section
namespace Classification.Decimal.GateBound
open Clock Envelope

variable {h d u i j r x y n v : Nat}

/-- Stop the ordinary comparison at its first high output. This
    supplies both a repeat and the prefix to which delay applies. -/
theorem truncate (s : Scene h d u) (run : Run D h (2+d) u i r x)
    (path : Ascend.Path (2+d) i x j y) (hi : j≤10^h) (top : 10^h≤ y) :
    ∃ k z, k< j ∧ 10^h≤ z ∧ Ascend.Path (2+d) i x (k+1) z ∧
      RepeatAt h (2+d) u k := by
  induction path with
  | refl i x =>
    have g : (x:Int)<((10^h:Nat):Int) := runHigh D (fits D s.setup) run
    omega
  | @step t b w k z eq rest ih =>
    have lt := rest.order
    have small : t<10^h := by omega
    have rule : trial D h (2+d) t b=(w:Int) := by
      rw [trial,if_pos (by omega),Int.toNat_natCast];omega
    by_cases hit : 10^h≤ w
    · exact ⟨t,w,by omega,hit,.step eq (.refl _ _),r,b,run,by rw [rule];omega⟩
    have ok := (safe D s.setup.large (fits D s.setup) s.setup.init run small).1
    have next : Run D h (2+d) u (t+1) r w := by
      rw [← rule]
      exact .advance run ok (by change _<((10^h:Nat):Int);rw [rule];omega)
    obtain ⟨m,v,lim,big,p,rep⟩ := ih next hi top
    exact ⟨m,v,lim,big,.step eq p,rep⟩

theorem fromEarly (s : Scene h 1 u) (run : Run D h 3 u i r x) (clock : i≤2) :
    ∃ k z, k<10^h ∧ 10^h≤ z ∧ Track 3 0 i x (k+1) z ∧ RepeatAt h 3 u k := by
  have base : 2≤3 ∧ 3≤5 := by decide
  have ph : Ascend.allowed 3 i x= true := by
    have g := runTag s run (by omega)
    rw [Int.toNat_natCast] at g
    unfold Tagged Envelope.phase at g
    unfold Ascend.allowed
    rw [decide_eq_true_eq];omega
  have hh := s.height
  have div : 100 ∣ 10^h := Nat.pow_dvd_pow 10 (by omega : 2≤ h)
  obtain ⟨j,y,hi,big,p⟩ := Ascend.alignedLower base div (D.pow_pos _) clock ph
    (fun _ => .inl (by decide))
  obtain ⟨k,z,t,top,q,r⟩ := truncate s run p hi big
  exact ⟨k,z,by omega,top,fromPath q,r⟩

/-- The signed initial value has a nonnegative successor by row two.
    If a right-hand tolerance M is available it also controls the height. -/
theorem start (s : Scene h d u) :
    ∃ i x, i≤2 ∧ (x≤9*h+5 ∨ x+1+u=10^h) ∧ Run D h (2+d) u i 0 x := by
  let w : Int := (10^h:Nat)-1-(u:Int)
  have p : Run D h (2+d) u 0 0 w := .init
  by_cases good : 0≤ w
  · refine ⟨0,w.toNat,by decide,.inr (by unfold w at *;omega),?_⟩
    rw [Int.toNat_of_nonneg good];exact p
  have hh := s.height
  have large : 10^2≤10^h := D.pow_mono (by omega : 2≤ h)
  have coeff : 2+d≤5 := by have := s.stage;omega
  have cap : u≤10^h+9*h := s.input.1
  have sm : 8*D.s (-1-w).toNat≤9*h :=
    smallDigits D h _ (by omega) (by change _≤2*(9*h);unfold w;omega)
  let z := trial D h (2+d) 0 w
  have eq : z= w+(9*h:Nat)+(2+d:Nat)-D.s (-1-w).toNat-1 := by
    unfold z
    rw [trial,if_neg good,show D.s (0+1)=1 from D.small 1 D.nontriv]
    rfl
  have rz : Run D h (2+d) u 1 0 z :=
    negAdvance D s.setup (by change 0<10^h;omega) p (by omega)
  by_cases pos : 0≤ z
  · refine ⟨1,z.toNat,by decide,.inl (by omega),?_⟩
    rw [Int.toNat_of_nonneg pos];exact rz
  have low : -(9*h:Nat)-1≤ w := by unfold w;omega
  have b : 8*D.s (-1-z).toNat≤9*h :=
    smallDigits D h _ (by omega) (by change _≤2*(9*h);omega)
  let y := trial D h (2+d) 1 z
  have e : y= z+(9*h:Nat)+(2+d:Nat)-D.s (-1-z).toNat-2 := by
    unfold y
    rw [trial,if_neg pos,show D.s (1+1)=2 from D.small 2 (by decide)]
    rfl
  refine ⟨2,y.toNat,by decide,.inl (by omega),?_⟩
  rw [Int.toNat_of_nonneg (by omega : 0≤ y)]
  exact negAdvance D s.setup (by change 1<10^h;omega) rz (by omega)

theorem hasRepeat (s : Scene h 1 u) : ∃ i<10^h, RepeatAt h 3 u i := by
  obtain ⟨i,x,t,_,run⟩ := start s
  obtain ⟨k,_,hi,_,_,rep⟩ := fromEarly s run t
  exact ⟨k,hi,rep⟩

def GateDelay (h : Nat) := Delay 3 0 (10^(h/2)) (10^h) (late h 1)

theorem fromRight (s : Scene h 1 u) (wait : GateDelay h)
    (right : 10^h≤ u+10^(h/2)) (hit : Passes D h 3 u n v) :
    Near h (10^(h/2)) v := by
  obtain ⟨i,x,t,hx,run⟩ := start s
  have small : x≤10^(h/2) := by have := (size h s.height).2.2.2.1;omega
  obtain ⟨k,z,hi,top,path,rep⟩ := fromEarly s run t
  have tag := runTag s run (by omega)
  rw [Int.toNat_natCast] at tag
  apply lateRepeat s rep _ hi hit
  by_cases early : k< late h 1
  · have := wait early small tag path;omega
  omega

variable {w : Int}

/-- The auxiliary clock continues only through the first tentative
    output at least P. No repeat is included in this relation. -/
inductive UntilRepeat (h c : Nat) : Nat → Int → Prop
  | hit {i : Nat} {w : Int} (time : i<10^h) (high : (10^h:Nat)≤ trial D h c i w) : UntilRepeat h c i w
  | more {i : Nat} {w : Int} (time : i<10^h) (small : trial D h c i w<((10^h:Nat):Int))
      (later : UntilRepeat h c (i+1) (trial D h c i w)) : UntilRepeat h c i w

/-- The uninterrupted positive part began below the delay allowance. -/
def Modest (h i : Nat) (w : Int) :=
  0≤ w → ∃ k x, x≤10^(h/2) ∧ Tagged 3 0 k x ∧ Track 3 0 k x i w.toNat

theorem extendModest (s : Scene h 1 u)
    (path : Run D h 3 u i r w) (time : i<10^h)
    (small : trial D h 3 i w<((10^h:Nat):Int))
    (old : Modest h i w) :
    Modest h (i+1) (trial D h 3 i w) := by
  let z := trial D h 3 i w
  intro good
  change 0≤ z at good
  by_cases pos : 0≤ w
  · obtain ⟨k,x,hx,t,p⟩ := old pos
    have eq : z= w+D.s w.toNat+(3:Nat)-D.s i := by unfold z;rw [trial,if_pos pos]
    refine ⟨k,x,hx,t,.step p ?_ ?_⟩
    · change z.toNat+D.s i+0≤_;omega
    change Envelope.phase 3 0 (i+1) z.toNat=_
    have := residue w.toNat
    have := residue i
    unfold Envelope.phase;omega
  have ok := (safe D s.setup.large (fits D s.setup) s.setup.init path time).1
  have next : Run D h 3 u (i+1) r z := .advance path ok small
  have eq : z= w+(9*h:Nat)+(3:Nat)-D.s (-1-w).toNat-D.s (i+1) := by
    unfold z;rw [trial,if_neg pos];rfl
  have := (size h s.height).2.2.2.1
  exact ⟨i+1,z.toNat,by omega,runTag s next good,.start⟩

theorem exitLate (s : Scene h 1 u) (wait : GateDelay h)
    (path : Run D h 3 u i r w) (old : Modest h i w) (exit : UntilRepeat h 3 i w) :
    ∃ t, late h 1≤ t ∧ t<10^h ∧ RepeatAt h 3 u t := by
  induction exit with
  | @hit t z lt high =>
    have ok := (safe D s.setup.large (fits D s.setup) s.setup.init path lt).1
    have pos := (repeatSmall D (fits D s.setup) ok high).1
    refine ⟨t,?_,lt,r,z,path,high⟩
    obtain ⟨k,x,hx,tag,p⟩ := old pos
    let b := trial D h 3 t z
    have eq : b= z+D.s z.toNat+(3:Nat)-D.s t := by unfold b;rw [trial,if_pos pos]
    change ((10^h:Nat):Int)≤ b at high
    have q : Track 3 0 k x (t+1) b.toNat := by
      apply Track.step p (by omega)
      have := residue z.toNat
      have := residue t
      unfold Envelope.phase;omega
    by_cases early : t< late h 1
    · have := wait early hx tag q;omega
    omega
  | more lt small _ ih =>
    have ok := (safe D s.setup.large (fits D s.setup) s.setup.init path lt).1
    exact ih (.advance path ok small) (extendModest s path lt small old)

def Relaunch (h : Nat) :=
  ∀ i x, i≤10^(h-2) → x≤9*h+5 → Tagged 3 0 i x → UntilRepeat h 3 i x

theorem earlyRepeat (s : Scene h 1 u)
    (burst : ∀ x, 9*10^(h-1)≤ x+81*h+1 →
      ∃ j y, j≤10^(h-2) ∧ 10^h≤ y ∧ Ascend.Path 3 0 x j y)
    (left : u≤10^(h-1)+81*h) :
    ∃ k, k≤10^(h-2) ∧ k<10^h ∧ RepeatAt h 3 u k := by
  have hh := s.height
  have g : 300*(h-1)+600<10^(h-1) := Reverse.growth D _ (by omega)
  have pow : 10^h=10^(h-1)*10 := by rw [← Nat.pow_succ,show (h-1).succ= h by omega]
  have lim : 10^(h-2)<10^h := D.powStrict (by omega : h-2< h)
  let x := 10^h-1-u
  have p : Run D h 3 u 0 0 x := by
    rw [show (x:Int)=((10^h:Nat):Int)-1-u by unfold x;omega]
    exact .init
  obtain ⟨j,y,time,top,path⟩ := burst x (by unfold x;omega)
  obtain ⟨k,z,t,_,_,rep⟩ := truncate s p path (by omega) top
  exact ⟨k,by omega,by omega,rep⟩

def InGate (h u : Nat) := u≤10^(h-1)+81*h ∨ 10^h≤ u+10^(h/2)


theorem transfer (s : Scene h 1 u)
    (burst : ∀ x, 9*10^(h-1)≤ x+81*h+1 →
      ∃ j y, j≤10^(h-2) ∧ 10^h≤ y ∧ Ascend.Path 3 0 x j y)
    (again : Relaunch h) (arrive : InGate h u) (hit : Passes D h 3 u n v) :
    Near h (10^(h/2)) v := by
  have hh := s.height
  have wait : GateDelay h := by
    intro i j x y time low tag path
    have cutoff : late h 1≤101*10^(h-3) := by
      unfold late
      rw [show h-3=5+(h-8) by omega,Nat.pow_add,← Nat.mul_assoc 101]
      exact Nat.mul_le_mul_right _ (by decide)
    have le : 10^(h/2)≤10^(h-3) := D.pow_mono (by omega : h/2≤ h-3)
    exact Cell.delay Cell.certified (by omega : 8≤ h) (by decide : 2≤3 ∧ 3≤4)
      (Nat.le_trans time cutoff) (Nat.le_trans low le) tag path
  rcases arrive with left|right
  · obtain ⟨i,hi,lt,g⟩ := earlyRepeat s burst left
    obtain ⟨r,x,hx,p⟩ := reset s g lt
    have tag := runTag s p (by omega)
    rw [Int.toNat_natCast] at tag
    have modest : Modest h i x := by
      intro _
      rw [Int.toNat_natCast]
      exact ⟨i,x,by have := (size h s.height).2.2.2.1;omega,tag,.start⟩
    obtain ⟨t,lo,big,rep⟩ := exitLate s wait p modest (again i x hi hx tag)
    exact lateRepeat s rep lo big hit
  exact fromRight s wait right hit

end Classification.Decimal.GateBound
end

-- Classification.Decimal.Gate.Restart
section
namespace Classification.Decimal.Restart
open Ascend Envelope Speed GateBound
variable {m a h i X Y : Nat}

theorem moveTrial (m : Move (10^h) a 1 i X Y) (low : X<2*10^h) :
    Clock.trial D h (a+1) i ((X:Int)-(10^h:Nat))=(Y:Int)-(10^h:Nat) := by
  unfold Move extra at m
  rw [Clock.trial]
  by_cases pos : 10^h≤ X
  · have g := Speed.prefixDigits (Nat.dvd_refl (10^h)) (show X-10^h<10^h by omega)
    rw [Nat.add_sub_of_le pos,show D.s (10^h)=1 from D.powSum h] at g
    rw [if_neg (by omega),Nat.add_zero i] at m
    rw [if_pos (by omega),show ((X:Int)-(10^h:Nat)).toNat= X-10^h by omega]
    omega
  have g : D.s (10^h-1-X)+D.s X=9*h := D.complement h X (by change X<10^h;omega)
  rw [if_pos (by omega)] at m
  rw [if_neg (by omega),show (-1-((X:Int)-(10^h:Nat))).toNat=10^h-1-X by omega,
    show D.D=9 from rfl]
  omega

theorem toRepeat (p : Win (10^h) a 1 i X) (small : X<2*10^h) :
    UntilRepeat h (a+1) i ((X:Int)-(10^h:Nat)) := by
  induction p with
  | done _ top => omega
  | @step i X Y m next ih =>
    have time : i<10^h := next.time
    have g := moveTrial m small
    by_cases hit : 2*10^h≤ Y
    · exact .hit time (by rw [g];omega)
    apply UntilRepeat.more time (by rw [g];omega)
    rw [g];exact ih (by omega)



/-- The hypothesis with e=0 is enough for the smaller copy.
    The new phase is read directly in the shifted coordinate X. -/
def Every (m a : Nat) := ∀ e i X, i≤10^m → 10^(m+2)≤ X →
  Tagged a 0 i X → Win (10^(m+2)) a e i X

theorem recurse (hm : 3≤ m) (old : Every (m-1) 2) :
    Middle m 2 := by
  intro i x time high ph
  have b : 2≤3 ∧ 3≤5 := by decide
  obtain ⟨t,z,lim,up,r⟩ := runUp hm time high
  have g := r.phase (tagIff.mpr ph)
  have tag := (shiftedTag (m+1) 2 t z).mp (tagIff.mp g)
  have smaller := old 0 t z lim (by rw [show m-1+2= m+1 by omega];exact up) tag
  rw [show m-1+2= m+1 by omega] at smaller
  obtain ⟨j,y,stop,hit,p⟩ := smaller.plain
  let U := 10^(m+1)
  have price : 2+D.s U=3+D.s 0 := by rw [show D.s U=1 from D.powSum _,D.s_zero]
  obtain ⟨k,w,endTime,top,q⟩ := translate price (fun _ => prefixDigits (Nat.dvd_refl U))
    (by intro v _;simp only [Nat.zero_add,D.s_zero]) p stop hit
  rw [Nat.zero_add] at q top
  have div : 100 ∣ U := Nat.pow_dvd_pow 10 (by omega : 2≤ m+1)
  have big : 10^(m+2)=10*U := Nat.pow_succ'
  change k≤ U+U at endTime
  change 2*U≤ w at top
  have ready : Ready (2*U) k w := ⟨Nat.dvd_mul_left_of_dvd div 2,top,.inl (by omega)⟩
  have pos : 100 ∣ 10^(m+2) := Nat.pow_dvd_pow 10 (by omega : 2≤ m+2)
  obtain ⟨f,v,l,reach,last⟩ := fromReady b pos (by omega) ready (q.phase g)
  exact ⟨f,v,l,reach,r.trans (q.trans last)⟩

theorem every (hm : 2≤ m) : Every m 2 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro e i X time high tag
    apply approach (by omega) hm _ time high tag
    intro t x ht short ph
    by_cases eq : m=2
    · subst m
      have := short rfl
      obtain ⟨j,y,hj,top,p⟩ := base (by omega : 10^2+t=100 ∨ 10^2+t=101) ph
      exact finish p hj top
    have large : 3≤ m := by omega
    have mid := recurse large (ih (m-1) (by omega) (by omega))
    have start := (shiftedTag m 2 t x).mp ph
    have cap : 2≤2 ∧ 2≤5 := by decide
    have check := Ascend.entry cap ht (tagIff.mpr start)
    apply localTrial cap large mid check _ start
    unfold Ascend.weight; split <;> first | omega | (split <;> first | omega | (split <;> omega))

theorem relaunch (hh : 64≤ h) : GateBound.Relaunch h := by
  intro i x time small tag
  have big : 300*h+600<10^h := Reverse.growth D h (by omega)
  have eq : h-2+2= h := by omega
  have g := every (by omega : 2≤ h-2) 1 i (10^h+x) time
    (by rw [eq];omega) ((prefixTag _ _ _ _).mpr tag)
  rw [eq] at g
  have p := toRepeat g (by omega)
  rw [show ((10^h+x:Nat):Int)-(10^h:Nat)=(x:Int) by omega] at p
  exact p

end Classification.Decimal.Restart
end

-- Classification.Decimal.Gate.Result
section
namespace Classification.Decimal
open GateBound

theorem scaleSize (s : Scale) : s.l< s.h := s.size

theorem context {s : Scale} {d u : Nat} (big : D.b^D.B≤ s.h) (hh : 64≤ s.h)
    (neg : Negative s.h) (hd : 1≤ d ∧ d≤3) (entry : Entry s d u) :
    Scene s.h d u :=
  ⟨hd,hh,⟨big,by change 2+d≤2*9;omega,entry.1⟩,entry,neg⟩


theorem gatePass {h u n v : Nat} (s : Scene h 1 u)
    (arrive : InGate h u) (hit : Clock.Passes D h 3 u n v) :
    Near h (10^(h-4)) v := by
  have hh := s.height
  have g := transfer s (fun _ => Speed.burst hh) (Restart.relaunch hh) arrive hit
  have : 10^(h/2)≤10^(h-4) := D.pow_mono (by omega : h/2≤ h-4)
  unfold Near at *;omega

def FirstTwo := ∃ L, ∀ s : Scale, L≤ s.l → ∀ u v w,
    Entry s 3 u → Transfer s 2 u v → Transfer s 1 v w → InGate s.h w

theorem entryLaw (law : FirstTwo) : EntryLaw := by
  obtain ⟨L,g⟩ := law
  obtain ⟨T,neg⟩ := eventually
  refine ⟨L+T+D.b^D.B+64,?_⟩
  intro s level u v w z input a b c
  have := scaleSize s
  have ctx := context (by omega) (by omega) (neg _ (by omega)) (by decide : 1≤1 ∧ 1≤3) b.2
  obtain ⟨n,p⟩ := c.1
  exact gatePass ctx (g s (by omega) u v w input a b) p

end Classification.Decimal
end

-- Classification.Decimal.Grid.Defs
section
namespace Classification.Decimal.Grid
open Cell

def space (k X : Nat) := X*10^(k+4)
def time (k T : Nat) := T*10^(k+3)
def slack (k : Nat) := 10^(k-9)

def pad (k c : Nat) := 10^(k-(4*c+1))

def budget (c X T Y Z : Nat) :=
  10004*7^(5-c)*((quick 5 Z-quick 5 T)*radixSum^12+den^17) <
    (2108*998*8^(5-c))*radixSum^9*(den^3*(quick 5 Y-quick 5 X))

theorem timeLimit {k Z : Nat} (_hk : 64≤ k) (u : Z<10^5) :
    time k Z+slack k≤10^(8+k) := by
  have h := Nat.mul_le_mul_right (10^(k+3)) u
  rw [Nat.succ_mul,← Nat.pow_add,show 5+(k+3)=8+k by omega] at h
  have : 10^(k-9)≤10^(k+3) := D.pow_mono (by omega : k-9≤ k+3)
  unfold time slack;omega

end Classification.Decimal.Grid
end

-- Classification.Decimal.Grid.Clock
section
namespace Classification.Decimal.Grid

open Cell Envelope
open Octal.Grid (span join contained)
open Octal.Cell (total constantScale)

variable {p : Nat}

theorem extraWeight {k : Nat} (hk : 12≤ k) (hp : p<10^5) :
    span (wt (5+k)) (p*10^k) (p*10^k+10^(k-12))≤ den^17*radixSum^(k-12) := by
  rw [weightWord hp (show 10^(k-12)≤10^k from D.pow_mono (Nat.sub_le k 12))]
  have eq := shortTotal 12 (k-12)
  rw [Nat.add_sub_of_le hk] at eq
  rw [eq,show 17=5+12 from rfl,Nat.pow_add den, Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (most hp)

theorem priced {x y k : Nat} (hk : 40≤ k) (lt : x< y) (lim : y≤10^5) :
    998*radixSum^k*(den^3*span (wt 5) x y)≤
      1000*span (mass (8+k)) (x*10^k+10^(k-12)) (y*10^k) := by
  have eq (p : Nat) (hp : p≤10^5) : total (wt 8) p= den^3*total (wt 5) p :=
    constantScale (fun _ e => weightLong 3 (Nat.lt_of_lt_of_le e hp))
  have id : span (wt 8) x y= den^3*span (wt 5) x y := by
    rw [span,eq x (by omega),eq y lim,span,Nat.mul_sub]
  rw [← id]
  exact range hk (by decide) lt (by omega)

variable {X T Y Z k c i j x y : Nat}

theorem clockCap (hk : 64≤ k) (lt : T≤ Z) (lim : Z<10^5) :
    span (wt (8+k)) (time k T) (time k Z+slack k)≤
    (span (wt 5) T Z*radixSum^12+den^17)*radixSum^(k-9) := by
  have u : time k T≤ time k Z := Nat.mul_le_mul_right _ lt
  rw [join _ u (Nat.le_add_right _ _)]
  have g := extraWeight (k:= k+3) (by omega) lim
  have e := spanScale (k+3) lt (Nat.le_of_lt lim)
  rw [show 5+(k+3)=8+k by omega,show k+3-12= k-9 by omega] at g
  rw [show 5+(k+3)=8+k by omega] at e
  unfold time slack
  rw [e,Nat.add_mul, Nat.mul_assoc (span _ _ _),← Nat.pow_add,show 12+(k-9)= k+3 by omega]
  exact Nat.add_le_add_left g _

theorem strict (hk : 64≤ k) (lt : X< Y) (lim : Y≤10^5)
    (l : T≤ Z) (u : Z<10^5) (b : budget c X T Y Z) :
    10004*7^(5-c)*span (wt (8+k)) (time k T) (time k Z+slack k) <
    goal*8^(5-c)*span (mass (8+k)) (X*10^k+10^(k-12)) (Y*10^k) := by
  unfold budget at b
  rw [quickCorrect (Nat.le_of_lt u),quickCorrect (Nat.le_trans l (Nat.le_of_lt u)),
    quickCorrect lim,quickCorrect (Nat.le_trans (Nat.le_of_lt lt) lim)] at b
  have w := Nat.mul_lt_mul_of_pos_right b
    (Nat.pow_pos (by decide +kernel : 0< radixSum) (n:= k-9))
  have h := Nat.mul_le_mul_left (2108*8^(5-c)) (priced (by omega : 40≤ k) lt lim)
  rw [← Nat.mul_assoc _ 1000,Nat.mul_right_comm 2108 _ 1000,show 2108*1000= goal by decide] at h
  apply Nat.lt_of_lt_of_le _ h
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (10004*7^(5-c)) (clockCap hk l u))
  rw [Nat.mul_assoc (10004*7^(5-c)),Nat.mul_right_comm (2108*998*8^(5-c)*radixSum^9),
    Nat.mul_assoc (2108*998*8^(5-c)),← Nat.pow_add,show 9+(k-9)= k by omega] at w
  rw [← Nat.mul_assoc (2108*8^(5-c)),← Nat.mul_assoc (2108*8^(5-c)),Nat.mul_right_comm 2108 _ 998]
  exact w


theorem exclude (hk : 64≤ k) (hc : c≤5) (lt : X< Y) (lim : Y≤10^5)
    (l : T≤ Z) (u : Z<10^5) (b : budget c X T Y Z)
    (start : time k T≤ i) (stop : j≤ time k Z+slack k)
    (low : x≤ space k X+slack k) (tag : Tagged c 0 i x)
    (p : Track c 0 i x j y) : y< space k Y := by
  have edge (d : Nat) : space k d=10000*(d*10^k) := by
    rw [space,show k+4=4+k by omega,Nat.pow_add 10 4,Nat.mul_left_comm d]
  have gap : slack k<10000*10^(k-12) := by
    change 10^(k-9)<10^4*10^(k-12)
    rw [← Nat.pow_add];exact D.powStrict (by omega)
  rw [edge] at low ⊢
  have room : Y*10^k≤10^(8+k) := by
    rw [Nat.pow_add];exact Nat.mul_le_mul_right _ (by omega)
  by_cases top : 10000*(Y*10^k)≤ y
  · have cross := Cell.passage Cell.certified hc room
      (show x<10000*(X*10^k+10^(k-12)) by rw [Nat.mul_add];omega)
      (Nat.le_trans stop (Grid.timeLimit hk u)) top tag p
    have larger := Nat.mul_le_mul_left (10004*7^(5-c)) (contained (wt (8+k)) start stop)
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans cross larger) (strict hk lt lim l u b))
  omega

end Classification.Decimal.Grid
end

-- Classification.Decimal.Grid.Wait
section
namespace Classification.Decimal.Grid
open Envelope

theorem spaceDigits (k X : Nat) : D.s (space k X)= D.s X := by
  have eq : D.s (X*10^(k+4)+0)= D.s X+D.s 0 := D.prefixSum _ _ _ (D.pow_pos _)
  rw [Nat.add_zero,D.s_zero,Nat.add_zero] at eq
  exact eq

theorem below {k X z : Nat} (lim : X≤10^5) (hz : z< space k X) :
    D.s z≤9*(k+9) := by
  have top : space k X≤10^(k+9) := by
    have t := Nat.mul_le_mul_right (10^(k+4)) lim
    rw [← Nat.pow_add,show 5+(k+4)= k+9 by omega] at t
    exact t
  exact D.lowDigits (k+9) _ (Nat.lt_of_lt_of_le hz top)

theorem heavy {Y Z U q c : Nat}
    (cost : D.s Y+c≤ D.s Z+2 ∧ ∀ t, Z< t → t< U → D.s Y+c≤ D.s t+1)
    (lo : Z*10^12+1≤ q) (hi : q< U*10^12) : D.s Y+c≤ D.s q+1 := by
  have e : D.s q= D.s (q/10^12)+D.s (q%10^12) := D.splitDigit q 12
  by_cases h : q/10^12= Z
  · have := D.s_pos (q%10^12) (by omega)
    rw [h] at e;have := cost.1;omega
  have := cost.2 (q/10^12) (by omega) (by omega)
  omega

private theorem clockLess {a b t : Nat} (h : a< b) (ht : t≤ b-a-1) : a+t< b := by omega

/-- After the first clock prefix, each remaining prefix reduces
    the effective coefficient to at most one. -/
theorem wait {k Y Z U i j x y c : Nat} (hk : 80≤ k) (hc : 2≤ c ∧ c≤5)
    (lim : Y≤10^5) (gap : Z< U)
    (cost : D.s Y+c≤ D.s Z+2 ∧ ∀ t, Z< t → t< U → D.s Y+c≤ D.s t+1)
    (lo : time k Z+slack k≤ i) (hi : j≤ time k U)
    (small : x≤ space k Y) (tag : Tagged c 0 i x) (p : Track c 0 i x j y) :
    y≤ space k Y+pad k c := by
  let L := 10^(k-9)
  let B := Z*10^12+1
  let n := U*10^12-B-1
  let u := (k-20)/2
  have size : 3≤ u ∧ 2*u+10≤ k-9 ∧ k≤2*u+21 := by unfold u;omega
  have big : 300*u+600<10^u := Reverse.growth D _ (by omega)
  have cap : 9*(k+9)+c≤10^u := by omega
  have room : B< U*10^12 := by unfold B;omega
  have eq (t : Nat) : time k t= t*10^12*L := by
    unfold time L;rw [Nat.mul_assoc,← Nat.pow_add,show 12+(k-9)= k+3 by omega]
  have start : time k Z+slack k= B*L := by unfold B;rw [eq,Nat.succ_mul];rfl
  have stop : time k U= B*L+(n+1)*L := by
    rw [← Nat.add_mul,show B+(n+1)= U*10^12 by unfold n;omega,eq]
  have blocks (t : Nat) (ht : t≤ n) :
      Block c 0 (B*L+t*L) L (space k Y+t*0) (10^u) (2*10^(u+4)) (10^u) := by
    rw [Nat.mul_zero,Nat.add_zero,← Nat.add_mul]
    have digits := heavy cost (by unfold B;omega : Z*10^12+1≤ B+t) (clockLess (a:= B) (b:= U*10^12) (t:= t) room ht)
    apply translate (n:= k-9) (c':=1) (d':= D.s (B+t)+1-(D.s Y+c)) _ _
      (longFloor weak size.1 size.2.1 _)
    · rw [spaceDigits];omega
    intro v hv
    rw [Nat.add_assoc v]
    have bound := Nat.le_trans (Nat.add_le_add_right (below lim hv) c) cap
    exact Nat.le_trans (Nat.add_le_add (Nat.le_of_lt hv) bound) (Nat.le_add_right _ _)
  have b := concat (R:=0) (by omega) blocks
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at b
  rw [start] at lo
  rw [stop] at hi
  have v := (b lo hi (Nat.le_trans small (Nat.le_add_right _ _)) tag p).1
  have : 2*10^(u+4)< pad k c := D.double (by unfold u;omega : u+4< k-(4*c+1))
  omega

end Classification.Decimal.Grid
end

-- Classification.Decimal.Grid.Test
section
namespace Classification.Decimal.Grid
open Cell

structure Arrow (c X T Y U Z : Nat) : Prop where
  grow : X< Y
  range : Y<10^5
  begins : T≤ Z
  cut : Z<10^5
  price : budget c X T Y Z
  waits : U≤ Z ∨ (D.s Y+c≤ D.s Z+2 ∧ ∀ t, Z< t → t< U → D.s Y+c≤ D.s t+1)

/-- Minimum digit sum on a closed interval. At the first quotient
    only the left endpoint matters. All other quotients can drop
    the final digit. -/
def inspect : Nat → Nat → Nat → Nat → Bool
  | 0,l,u,_ => decide (u< l)
  | n+1,l,u,w =>
    decide (u< l) || (decide (w≤ dig l) && inspect n (l/10+1) (u/10) w)

theorem inspectSound {l u w t n : Nat} (hu : u<100000)
    (g : inspect n l u w= true) (lo : l≤ t) (hi : t≤ u) : w≤ D.s t := by
  induction n generalizing l u t with
  | zero => rw [inspect,decide_eq_true_eq] at g;omega
  | succ n ih =>
    rw [inspect,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at g
    obtain ⟨e,r⟩ := g.resolve_left (by omega)
    rw [← digEq l (by omega),show D.s l= D.s (l/10)+l%10 from D.s_div _] at e
    rw [show D.s t= D.s (t/10)+t%10 from D.s_div _]
    by_cases first : t/10= l/10
    · rw [first];omega
    have := ih (by omega) r (by omega : l/10+1≤ t/10) (by omega)
    omega

instance {c X T Y Z : Nat} : Decidable (budget c X T Y Z) := by
  unfold budget
  infer_instance

def massTest (c X T Y U Z : Nat) : Bool :=
  decide (X< Y) && decide (Y<10^5) && decide (T≤ Z) && decide (Z<10^5) &&
  decide (U≤10^5) && decide (budget c X T Y Z) &&
  (decide (U≤ Z) || (decide (dig Y+c≤ dig Z+2) && inspect 6 (Z+1) (U-1) (dig Y+c-1)))

theorem checked {c X T Y U Z : Nat} (g : massTest c X T Y U Z= true) :
    Arrow c X T Y U Z := by
  simp only [massTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at g
  obtain ⟨⟨⟨⟨⟨⟨lt,lim⟩,beg⟩,cut⟩,upper⟩,price⟩,tail⟩ := g
  refine ⟨lt,lim,beg,cut,price,?_⟩
  rcases tail with le|⟨digit,range⟩
  · exact .inl le
  right
  rw [digEq Y lim,digEq Z cut]
  refine ⟨digit,?_⟩
  intro t lo hi
  have := inspectSound (by omega) range lo (by omega)
  omega

theorem startFour : massTest 4 0 0 200 300 226= true := by decide +kernel

end Classification.Decimal.Grid
end

-- Classification.Decimal.Grid.Move
section
namespace Classification.Decimal.Grid
open Envelope

variable {c X T Y U Z k i x j y : Nat}

/-- Every prefix of the given comparison up to clock T stays below X
    with an explicit allowance for the next change of coordinates. -/
def At (c k i x X T : Nat) :=
  x≤ space k X+pad k c ∧ ∀ ⦃j y⦄, Track c 0 i x j y →
    j≤ time k T → y≤ space k X+pad k c


theorem move (hk : 80≤ k) (hc : 2≤ c ∧ c≤5) (tag : Tagged c 0 i x)
    (start : At c k i x X T) (g : Arrow c X T Y U Z) : At c k i x Y U := by
  have lim := Nat.le_of_lt g.range
  have size : pad k c≤ slack k := D.pow_mono (by omega : k-(4*c+1)≤ k-9)
  have sx := start.1
  have gap : space k X+slack k< space k Y := by
    have t := Nat.mul_le_mul_right (10^(k+4)) g.grow
    rw [Nat.succ_mul X] at t
    have : 10^(k-9)<10^(k+4) := D.powStrict (by omega : k-9< k+4)
    unfold space slack;omega
  have first : ∀ ⦃j y⦄, Track c 0 i x j y → j≤ time k Z+slack k → y< space k Y := by
    intro j y p hi
    by_cases early : j≤ time k T
    · have := start.2 p early;omega
    by_cases late : time k T≤ i
    · exact exclude (by omega : 64≤ k) hc.2 g.grow lim g.begins g.cut g.price late hi (by omega) tag p
    obtain ⟨v,b,a⟩ := p.cutAt (by omega : i≤ time k T) (by omega)
    exact exclude (by omega : 64≤ k) hc.2 g.grow lim g.begins g.cut g.price (Nat.le_refl _) hi
      (Nat.le_trans (start.2 b (Nat.le_refl _)) (Nat.add_le_add_left size _)) (b.tagged tag) a
  refine ⟨by omega,?_⟩
  intro j y p hi
  by_cases early : j≤ time k Z+slack k
  · exact Nat.le_trans (Nat.le_of_lt (first p early)) (Nat.le_add_right _ _)
  have lt : Z< U := by
    by_cases b : U≤ Z
    · have : time k U≤ time k Z := Nat.mul_le_mul_right _ b;omega
    omega
  have cost := g.waits.resolve_left (by omega)
  by_cases later : time k Z+slack k≤ i
  · exact wait hk hc lim lt cost later hi (by omega) tag p
  obtain ⟨v,b,a⟩ := p.cutAt (by omega : i≤ time k Z+slack k) (by omega)
  exact wait hk hc lim lt cost (Nat.le_refl _) hi
    (Nat.le_of_lt (first b (Nat.le_refl _))) (b.tagged tag) a

abbrev Rows := List (Nat × Nat × Nat)

def verify (c : Nat) : Nat → Nat → Nat → Nat → Rows → Bool
  | X,T,F,G,[] => X== F && T== G
  | X,T,F,G,(Y,U,Z)::rows => massTest c X T Y U Z && verify c Y U F G rows

theorem follow {F G : Nat} {rows : Rows} (hk : 80≤ k) (hc : 2≤ c ∧ c≤5)
    (tag : Tagged c 0 i x) (start : At c k i x X T)
    (test : verify c X T F G rows= true) : At c k i x F G := by
  induction rows generalizing X T with
  | nil =>
    simp only [verify,Bool.and_eq_true,beq_iff_eq] at test
    rw [← test.1,← test.2];exact start
  | cons row rest ih =>
    obtain ⟨Y,U,Z⟩ := row
    rw [verify,Bool.and_eq_true] at test
    exact ih (move hk hc tag start (checked test.1)) test.2

theorem initial (small : x≤ space k X+pad k c) : At c k i x X 0 := by
  refine ⟨small,?_⟩
  intro j y p hi
  rw [time,Nat.zero_mul] at hi
  have := p.time
  rw [p.same (by omega)]
  exact small

end Classification.Decimal.Grid
end

-- Classification.Decimal.Grid.Slide
section
namespace Classification.Decimal.Grid
open Envelope

/-- Moving the clock and position prefixes together lowers the effective
    coefficient by one. The endpoint allowance gives the next input bound. -/
theorem slideBlock {k c X V n : Nat} (hk : 84≤ k) (hc : 4≤ c ∧ c≤5)
    (lim : X+(n+1)≤10000) (cost : ∀ t≤ n, D.s (V+t)= D.s (X+t)+1)
    (lower : Bound (c-1) 0 (10^(k+4)) (pad k c)
      (10^(k+4)+pad k c) (10^(k+4)+pad k c)) :
    Block c 0 (space k V) ((n+1)*10^(k+4)) (space k X) (pad k c)
      (space k (n+1)+pad k c) (space k (n+1)+pad k c) := by
  have room : 9*(k+9)+c≤ pad k c := by
    have g : 300*(k-(4*c+1))+600<10^(k-(4*c+1)) := Reverse.growth D _ (by omega)
    unfold pad;omega
  have blocks (t : Nat) (ht : t≤ n) :
      Block c 0 (space k V+t*10^(k+4)) (10^(k+4)) (space k X+t*10^(k+4))
        (pad k c) (10^(k+4)+pad k c) (10^(k+4)+pad k c) := by
    have shift (A : Nat) : space k A+t*10^(k+4)= space k (A+t) := (Nat.add_mul _ _ _).symm
    rw [shift,shift]
    apply translate (Q:= V+t) (n:= k+4) _ _ lower
    · rw [spaceDigits,cost t ht];omega
    intro z hz
    have := below (by omega : X+t≤10^5) hz
    omega
  have g := concat (R:=10^(k+4)) (Nat.le_refl _) blocks
  rw [show space k (n+1)= n*10^(k+4)+10^(k+4) from Nat.succ_mul _ _,Nat.add_assoc]
  exact g

end Classification.Decimal.Grid
end

-- Classification.Decimal.Grid.SlideTest
section
namespace Classification.Decimal.Grid

/-- Compare two equal-length intervals from the right endpoint down. -/
private def compareDigits (X V : Nat) : Nat → Bool
  | 0 => true
  | n+1 => (dig (V+n)== dig (X+n)+1) && compareDigits X V n

private theorem compareDigitsSound {X V n : Nat} (g : compareDigits X V n= true) :
    ∀ t< n, dig (V+t)= dig (X+t)+1 := by
  induction n with
  | zero => intro t h;omega
  | succ n ih =>
    rw [compareDigits,Bool.and_eq_true,beq_iff_eq] at g
    intro t h
    by_cases last : t= n
    · rw [last];exact g.1
    exact ih g.2 t (by omega)

def valid (X T Y U : Nat) : Bool :=
  decide (X< Y) && decide (Y≤10000) && decide (U≤100000) &&
    (U==10*(T/10+(Y-X))) && compareDigits X (T/10) (Y-X)

theorem validSound {X T Y U : Nat} (g : valid X T Y U= true) :
    X< Y ∧ Y≤10000 ∧ U=10*(T/10+(Y-X)) ∧
      ∀ t< Y-X, D.s (T/10+t)= D.s (X+t)+1 := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at g
  obtain ⟨⟨⟨⟨lt,lim⟩,top⟩,eq⟩,digits⟩ := g
  refine ⟨lt,lim,eq,?_⟩
  intro t ht
  rw [digEq (T/10+t) (by omega),digEq (X+t) (by omega)]
  exact compareDigitsSound digits t ht

set_option maxRecDepth 4096 in
theorem slide800 : valid 1000 2000 1800 10000= true := by
  decide +kernel

end Classification.Decimal.Grid
end

-- Classification.Decimal.Grid.Mixed
section
namespace Classification.Decimal.Grid
open Envelope

variable {c k X T Y U i x : Nat}

/-- A complete word of the comparison with coefficient c. -/
def UnitWord (c k : Nat) := Bound c 0 (10^(8+k)) (pad k c)
  (10^(8+k)+pad k c) (10^(8+k)+pad k c)


theorem slide (hk : 84≤ k) (hc : 4≤ c ∧ c≤5) (tag : Tagged c 0 i x)
    (start : At c k i x X T) (g : valid X T Y U= true) (low : UnitWord (c-1) (k-4)) :
    At c k i x Y U := by
  obtain ⟨lt,lim,stop,cost⟩ := validSound g
  let n := Y-X-1
  have dif : Y-X= n+1 := by unfold n;omega
  have add : Y= X+(n+1) := by omega
  have eq : space k Y= space k X+space k (n+1) := by rw [add,space,Nat.add_mul];rfl
  have clock (v : Nat) : time k (10*v)= space k v := by
    rw [time,space,Nat.mul_comm 10 v,Nat.mul_assoc,← Nat.pow_succ']
  have beginAt : space k (T/10)≤ time k T := by
    rw [← clock];exact Nat.mul_le_mul_right _ (by omega : 10*(T/10)≤ T)
  have endAt : time k U= space k (T/10)+(n+1)*10^(k+4) := by
    rw [stop,dif,clock,space,Nat.add_mul];rfl
  unfold UnitWord at low
  have size : pad (k-4) (c-1)= pad k c := by unfold pad;congr 1;omega
  rw [size,show 8+(k-4)= k+4 by omega] at low
  have p := slideBlock hk hc (by omega : X+(n+1)≤10000)
    (V:= T/10) (fun t b => cost t (by omega)) low
  have sx := start.1
  refine ⟨by rw [eq];omega,?_⟩
  intro j y r hi
  rw [endAt] at hi
  rw [eq,Nat.add_assoc]
  by_cases early : j≤ time k T
  · have := start.2 r early;omega
  by_cases late : space k (T/10)≤ i
  · exact (p late hi sx tag r).1
  obtain ⟨z,b,a⟩ := r.cutAt (by omega : i≤ space k (T/10)) (by omega)
  exact (p (Nat.le_refl _) hi (start.2 b beginAt) (b.tagged tag) a).1

def test (c : Nat) : Nat → Nat → Nat → Nat → Rows → Bool
  | X,T,F,G,[] => X== F && T== G
  | X,T,F,G,(Y,U,Z)::rows =>
    (if Z=0 then valid X T Y U else massTest c X T Y U Z) && test c Y U F G rows

theorem walk {F G : Nat} {rows : Rows} (hk : 84≤ k) (hc : 4≤ c ∧ c≤5)
    (tag : Tagged c 0 i x) (start : At c k i x X T) (low : UnitWord (c-1) (k-4))
    (ok : test c X T F G rows= true) : At c k i x F G := by
  induction rows generalizing X T with
  | nil =>
    simp only [test,Bool.and_eq_true,beq_iff_eq] at ok
    rw [← ok.1,← ok.2];exact start
  | cons row rest ih =>
    obtain ⟨Y,U,Z⟩ := row
    rw [test,Bool.and_eq_true] at ok
    obtain ⟨edge,tail⟩ := ok
    apply ih _ tail
    split at edge
    · exact slide hk hc tag start edge low
    exact move (by omega) (by omega) tag start (checked edge)

theorem unitOfRoute (g : ∀ i x, x≤ pad k c → Tagged c 0 i x → At c k i x 10000 100000) :
    UnitWord c k := by
  intro i j x y time' small tag path
  have endAt : time k 100000=10^(8+k) := by
    change 10^5*10^(k+3)=_
    rw [← Nat.pow_add,show 5+(k+3)=8+k by omega]
  have level : space k 10000=10^(8+k) := by
    change 10^4*10^(k+4)=_
    rw [← Nat.pow_add,show 4+(k+4)=8+k by omega]
  have b := (g i x small tag).2 path (by rwa [endAt])
  rw [level] at b
  exact ⟨b,fun _ => b⟩

end Classification.Decimal.Grid
end

-- Classification.Decimal.Grid.Words
section
namespace Classification.Decimal.Grid
open Envelope

def three : Rows := [(1000,2000,1237),(2000,10000,3431),(10000,100000,20179)]
def four : Rows := [
  (20,30,22),(27,100,0),(100,200,161),(180,1000,0),
  (400,1220,1212),(408,1300,0),(700,1700,1626),(730,2000,0),
  (1000,3000,2122),(1100,4000,3143),(1200,5000,4143),(1300,6000,5143),
  (1400,7000,6143),(1500,8000,7143),(1600,9000,8143),(1700,10000,9143),
  (2001,10120,10116),(2009,10200,0),(2015,10210,10207),(2020,10220,10213),
  (2028,10300,0),(2063,10340,10336),(2070,10350,10344),(2090,10380,10372),
  (2092,10400,0),(2100,11000,10402),(2190,11100,11093),(2220,11130,11123),
  (2240,11160,11152),(2244,11200,0),(2300,11300,11230),(2500,11600,11526),
  (2540,12000,0),(3000,13000,12237),(3700,20000,0),(4010,20120,20113),
  (4030,20150,20142),(4035,20200,0),(4100,20300,20239),(4120,20330,20322),
  (4127,20400,0),(4200,20500,20461),(4250,21000,0),(5000,22000,21433),
  (5900,23000,22932),(6200,23300,23235),(6400,23600,23526),(6440,24000,0),
  (7000,25000,24300),(9000,28000,27267),(9200,30000,0),(10000,100000,30219)]
def five : Rows := [
  (100,20,13),(108,100,0),(200,200,175),(290,300,293),
  (320,330,323),(327,400,0),(400,500,450),(450,1000,0),
  (602,1080,1074),(604,1100,0),(1000,2000,1303),(1800,10000,0),
  (2000,10100,10050),(2090,10200,10193),(2120,10230,10223),(2127,10300,0),
  (2200,10400,10350),(2260,11000,0),(3000,12000,11423),(5100,14200,14130),
  (5180,15000,0),(6000,16000,15685),(6400,20000,0),(6404,20001,20001)]

theorem threeOK : verify 3 0 0 10000 100000 three= true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem fourOK : test 4 0 0 10000 100000 four= true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem fiveOK : test 5 61 0 6404 20001 five= true := by decide +kernel


theorem unitThree {k : Nat} (hk : 80≤ k) : UnitWord 3 k := by
  apply unitOfRoute
  intro i x small tag
  have a : At 3 k i x 0 0 := initial (by rw [space,Nat.zero_mul,Nat.zero_add];exact small)
  exact follow hk (by decide) tag a threeOK

theorem unitFour {k : Nat} (hk : 84≤ k) : UnitWord 4 k := by
  apply unitOfRoute
  intro i x small tag
  have a : At 4 k i x 0 0 := initial (by rw [space,Nat.zero_mul,Nat.zero_add];exact small)
  exact walk hk (by decide) tag a (unitThree (by omega)) fourOK

theorem limitFive {k i x : Nat} (hk : 88≤ k) (small : x≤ space k 61+pad k 5) (tag : Tagged 5 0 i x) :
    At 5 k i x 6404 20001 :=
  walk (by omega) (by decide) tag (initial small) (unitFour (by omega)) fiveOK

end Classification.Decimal.Grid
end

-- Classification.Decimal.Front.Reach
section
namespace Classification.Decimal.GateBound

open Clock Ascend

/-- Before the next power of ten the leading digit increases by k
    and no other digit changes. -/
private theorem addPrefix {k m t : Nat} (hk : k<10) (lt : t<(10-k)*10^m) :
    D.s (k*10^m+t)= k+D.s t := by
  have q : t/10^m<10-k := (Nat.div_lt_iff_lt_mul (D.pow_pos m)).mpr lt
  have split : D.s t= D.s (t/10^m)+D.s (t%10^m) := D.splitDigit t m
  have f : D.s ((k+t/10^m)*10^m+t%10^m)= D.s (k+t/10^m)+D.s (t%10^m) :=
    D.prefixSum _ m _ (Nat.mod_lt _ (D.pow_pos m))
  rw [Nat.add_mul,Nat.add_assoc,Nat.mul_comm (t/10^m),Nat.div_add_mod,
    D.small (k+t/10^m) (by change _<10;omega)] at f
  rw [f,split,D.small (t/10^m) (by change _<10;omega),Nat.add_assoc]

/-- Without repeats a nonnegative comparison path can be read
    directly as a run, including its final output at clock P. -/
private theorem noRepeatPath {h d u J i r x j y : Nat} (s : Scene h d u)
    (none : ∀ t, J≤ t → t<10^h → ¬RepeatAt h (2+d) u t)
    (hi : J≤ i) (p : Run D h (2+d) u i r x)
    (path : Path (2+d) i x j y) (time : j≤10^h) :
    Run D h (2+d) u j r y := by
  induction path with
  | refl => exact p
  | @step t v w k z eq rest ih =>
    have := rest.order
    have lt : t<10^h := by omega
    have ok := (safe D s.setup.large (fits D s.setup) s.setup.init p lt).1
    have small : trial D h (2+d) t v<((10^h:Nat):Int) := by
      apply Classical.byContradiction
      intro bad
      exact none t hi lt ⟨r,v,p,by omega⟩
    have next : Run D h (2+d) u (t+1) r w := by
      have rule : trial D h (2+d) t v=(w:Int) := by
        rw [trial,if_pos (by omega),Int.toNat_natCast];omega
      rw [← rule]
      exact .advance p ok small
    exact ih (by omega) next time

/-- Visit the prescribed clock, recover from a negative state if
    necessary, and follow the translated lower path to the last row. -/
theorem reachHigh {h d u k : Nat} (s : Scene h d u)
    (casesK : (d=2 ∧ k=1) ∨ (d=3 ∧ k=3))
    (sparse : ∀ c u i r w, Clock.Setup D h c u → i+1<10^h →
      Clock.Run D h c u i r w → w<0 → 8*(D.s (i+1)+D.s (i+2)+2)≤9*h →
      (∃ z, Clock.Run D h c u (i+1) r z ∧ 0≤ z) ∨
      (∃ z, Clock.Run D h c u (i+2) r z ∧ (9*h:Nat)≤4*z))
    (none : ∀ i, k*10^(h-1)≤ i → i<10^h → ¬RepeatAt h (2+d) u i) :
    ∃ i r x, k*10^(h-1)≤ i ∧ i≤10^h ∧ (10-k)*10^(h-1)≤ x ∧ Clock.Run D h (2+d) u i r (x:Nat) := by
  let J := k*10^(h-1)
  let T := (10-k)*10^(h-1)
  let b := 2+d-k
  have hh := s.height
  have hk : k<10 := by omega
  have hb : 2≤ b ∧ b≤5 := by unfold b;omega
  have size : 100≤10^(h-1) := D.pow_mono (by omega : 2≤ h-1)
  have big : 100≤ T := Nat.le_trans size (Nat.le_mul_of_pos_left _ (by omega))
  have total : J+T=10^h := by
    unfold J T
    rw [← Nat.add_mul,Nat.add_sub_of_le (by omega : k≤10),← Nat.pow_succ',
      show (h-1).succ= h by omega]
  have digitJ : D.s J= k := by
    have g := addPrefix (m:= h-1) hk (t:=0) (by change 0< T;omega)
    rw [Nat.add_zero,D.s_zero,Nat.add_zero] at g
    exact g
  have clk (t : Nat) (lt : t< T) : D.s (J+t)= D.s J+D.s t := by
    rw [digitJ];exact addPrefix hk lt
  obtain ⟨r,_,w,p⟩ := visit D s.setup (by omega : J<10^h)
  have ready : ∃ i x : Nat, i≤2 ∧ (i=2 → 10≤ x) ∧ Run D h (2+d) u (J+i) r x := by
    by_cases neg : w<0
    · have cheap : 8*(D.s (J+1)+D.s (J+2)+2)≤9*h := by
        rw [clk 1 (by omega),clk 2 (by omega),digitJ,D.small 1 (by decide),D.small 2 (by decide)]
        omega
      rcases sparse _ _ _ _ _ s.setup (by omega) p neg cheap with ⟨z,q,sz⟩|⟨z,q,sz⟩
      · exact ⟨1,z.toNat,by decide,by omega,by rw [Int.toNat_of_nonneg sz];exact q⟩
      exact ⟨2,z.toNat,by decide,by omega,by rw [Int.toNat_of_nonneg (by omega : 0≤ z)];exact q⟩
    exact ⟨0,w.toNat,by decide,by omega,by rw [Int.toNat_of_nonneg (by omega : 0≤ w)];exact p⟩
  obtain ⟨i,x,hi,good,q⟩ := ready
  have ph : allowed b i x= true := by
    have tag := runTag s q (by omega)
    rw [Int.toNat_natCast] at tag
    have := residue J
    unfold Envelope.Tagged Envelope.phase at tag
    unfold allowed b
    rw [decide_eq_true_eq];omega
  have div : 100 ∣ T :=
    Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 10 (by omega : 2≤ h-1)) _
  obtain ⟨j,y,time,high,path⟩ := alignedLower hb div (by omega) hi ph (fun e => .inr (good e))
  have price : b+D.s J=2+d+D.s 0 := by rw [D.s_zero];unfold b;omega
  obtain ⟨l,z,hz,up,t⟩ := Speed.translate price clk
    (by intro v _;simp only [Nat.zero_add,D.s_zero]) path time high
  rw [Nat.zero_add] at up t
  rw [total] at hz
  have := t.order
  exact ⟨l,r,z,by change J≤ l;omega,hz,up,noRepeatPath s none (by change J≤ J+i;omega) q t hz⟩

end Classification.Decimal.GateBound
end

-- Classification.Decimal.Front.Four
section
namespace Classification.Decimal.GateBound
open Clock Envelope Ascend

variable {h c u i j k r x y : Nat} {w z : Int}

/-- At fixed physical time the assigned row and the repeat count
    are determined, along with the signed distance. -/
theorem runUnique (p : Run D h c u i r w) (q : Run D h c u j k z)
    (time : i+r= j+k) : i= j ∧ r= k ∧ w= z := by
  induction p generalizing j k z with
  | init =>
    cases q with
    | init => exact ⟨rfl,rfl,rfl⟩
    | advance => omega
    | repeatRow => omega
  | advance _ _ lt ih =>
    cases q with
    | init => omega
    | advance past _ _ =>
      obtain ⟨rfl,rfl,rfl⟩ := ih past (by omega)
      exact ⟨rfl,rfl,rfl⟩
    | repeatRow past _ high =>
      obtain ⟨rfl,rfl,rfl⟩ := ih past (by omega)
      omega
  | repeatRow _ _ high ih =>
    cases q with
    | init => omega
    | advance past _ lt =>
      obtain ⟨rfl,rfl,rfl⟩ := ih past (by omega)
      omega
    | repeatRow past _ _ =>
      obtain ⟨rfl,rfl,rfl⟩ := ih past (by omega)
      exact ⟨rfl,rfl,rfl⟩

theorem runOrder (p : Run D h c u i r w) (q : Run D h c u j k z)
    (time : i+r≤ j+k) : i≤ j ∧ r≤ k := by
  induction q with
  | init => omega
  | advance past ok small ih =>
    rcases Nat.eq_or_lt_of_le time with eq|lt
    · obtain ⟨e,f,_⟩ := runUnique p (.advance past ok small) eq
      omega
    have := ih (by omega)
    omega
  | repeatRow past ok big ih =>
    rcases Nat.eq_or_lt_of_le time with eq|lt
    · obtain ⟨e,f,_⟩ := runUnique p (.repeatRow past ok big) eq
      omega
    have := ih (by omega)
    omega

private theorem splitSix (m : Nat) (z : Nat) (lt : z<4*10^m) :
    D.s (6*10^m+z)=6+D.s z := by
  let q := z/10^m
  let r := z%10^m
  have pos : 0<10^m := D.pow_pos _
  have high : q<4 := (Nat.div_lt_iff_lt_mul pos).mpr lt
  have lo : r<10^m := Nat.mod_lt _ pos
  have eq : q*10^m+r= z := by unfold q r;rw [Nat.mul_comm,Nat.div_add_mod]
  have a : D.s ((6+q)*10^m+r)= D.s (6+q)+D.s r := D.prefixSum _ _ _ lo
  have b : D.s (q*10^m+r)= D.s q+D.s r := D.prefixSum _ _ _ lo
  rw [← eq,← Nat.add_assoc,← Nat.add_mul,a,b,D.small q (by change q<10;omega),
    D.small (6+q) (by change 6+q<10;omega),Nat.add_assoc]

theorem approachSix (hh : 64≤ h) (c : Nat) (near : 6*10^(h-1)≤ x+81*h+1) :
    ∃ i z, i≤11 ∧ 6*10^(h-1)≤ z ∧ Path c 0 x i z := by
  let Q := 10^(h-1)
  have big : 300*(h-1)+600< Q := Reverse.growth D _ (by omega)
  suffices go : ∀ n i z, i+n=11 → 6*Q≤ z+81*h+1 → 6*Q≤ z+n*(8*h-13) →
      ∃ j y, j≤11 ∧ 6*Q≤ y ∧ Path c i z j y from go 11 0 x rfl near (by change 6*Q≤_ at near;omega)
  intro n
  induction n with
  | zero =>
    intro i z time _ enough
    rw [Nat.zero_mul] at enough
    exact ⟨i,z,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    intro i z time close enough
    rw [Nat.succ_mul n] at enough
    by_cases hit : 6*Q≤ z
    · exact ⟨i,z,by omega,hit,.refl _ _⟩
    let r := 6*Q-1-z
    have hr : r≤81*h := by unfold r;omega
    have d := Speed.shortDigits hh hr
    have e := Ascend.leftDigits (m:= h-1) (Nat.dvd_mul_left Q 6)
      (by omega : 0<6*Q) (show r< Q by omega)
    rw [show 6*Q-1-r= z by unfold r;omega] at e
    have : D.s (6*Q-1)=9*(h-1)+5 := by
      have g : D.s (5*Q+(Q-1))= D.s 5+D.s (Q-1) :=
        D.prefixSum 5 (h-1) _ (by change Q-1< Q;omega)
      have f : D.s (Q-1-0)+D.s 0=9*(h-1) := D.complement _ _ (D.pow_pos _)
      rw [Nat.sub_zero,D.s_zero,Nat.add_zero] at f
      rw [show 6*Q-1=5*Q+(Q-1) by omega,g,f,D.small 5 (by decide),Nat.add_comm]
    have : D.s i≤9 := D.lowInclusive (u:=1) (by decide) (by change i≤10;omega)
    let w := z+D.s z+c-D.s i
    have eq : w+D.s i= z+D.s z+c := by unfold w;omega
    have : z+(8*h-13)≤ w := by omega
    obtain ⟨j,y,lim,high,p⟩ := ih (i+1) w (by omega) (by omega) (by omega)
    exact ⟨j,y,lim,high,.step eq p⟩

/-- Above 6Q, translating the position by 6Q gives coefficient ten
    until the first crossing of the end of the block. -/
theorem firstFour (s : Scene h 2 u) (input : u≤4*10^(h-1)+81*h) :
    ∃ j, j<10^(h-1) ∧ RepeatAt h 4 u j := by
  have hh := s.height
  let Q := 10^(h-1)
  have grow : 300*(h-1)+600< Q := Reverse.growth D _ (by omega)
  let T := 4*10^(h-2)
  have pow : 10^h=10*Q := by unfold Q;rw [← Nat.pow_succ',show (h-1).succ= h by omega]
  have q : Q=10*10^(h-2) := by unfold Q;rw [← Nat.pow_succ',show (h-2).succ= h-1 by omega]
  have big : 0<10^(h-2) := D.pow_pos _
  have align : 1000 ∣ T := Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 10 (by omega : 3≤ h-2)) 4
  let x := 10^h-1-u
  have near : 6*Q≤ x+81*h+1 := by change u≤4*Q+81*h at input;unfold x;omega
  have run : Run D h 4 u 0 0 x := by
    change u≤4*Q+81*h at input
    rw [show (x:Int)=((10^h:Nat):Int)-1-u by unfold x;omega]
    exact .init
  obtain ⟨i,b,time,high,pre⟩ := approachSix hh 4 near
  obtain ⟨j,y,lim,top,p⟩ := Speed.ten (by decide : 10≤10) align
    (by unfold T;omega) time (b-6*Q)
  have charge : 10+D.s 0=4+D.s (6*Q) := by
    have e := splitSix (h-1) 0 (by have : 0< Q := D.pow_pos _;change 0<4*Q;omega)
    rw [Nat.add_zero] at e
    unfold Q;omega
  have sep (z : Nat) (lt : z<4*Q) : D.s (6*Q+z)= D.s (6*Q)+D.s z := by
    rw [splitSix (h-1) z lt]
    rw [D.s_zero] at charge
    omega
  obtain ⟨l,v,hlim,up,path⟩ := Speed.translate charge (by intro;intro;rw [Nat.zero_add,D.s_zero,Nat.zero_add])
    sep p lim (by unfold T at top;omega)
  rw [Nat.add_sub_of_le high,Nat.zero_add] at path
  have small : T< Q := by unfold T;omega
  obtain ⟨k,_,lt,_,_,rep⟩ := truncate s run (pre.trans path) (by omega) (by omega)
  exact ⟨k,by omega,rep⟩

/-- After a repeat, or at any time for a right-hand input, the
    current nonnegative portion starts within the delay allowance. -/
private theorem modestFour (s : Scene h 2 u) (run : Run D h 4 u i r w)
    (small : 0< r ∨ 10^h≤ u+10^(h/2)) (pos : 0≤ w) :
    ∃ k x, x≤10^(h/2) ∧ Tagged 4 0 k x ∧ Track 4 0 k x i w.toNat := by
  have room := (size h s.height).2.2.2.1
  induction run with
  | init =>
    have p : Run D h 4 u 0 0 ((10^h:Nat)-1-(u:Int)) := .init
    change 0≤((10^h:Nat)-1-(u:Int)) at pos
    refine ⟨_,_,?_,runTag s p pos,.start⟩
    omega
  | @repeatRow t r z past ok big _ =>
    have b : trial D h 4 t z-(10^h:Nat)<((9*h+4:Nat):Int) :=
      (repeatSmall D (fits D s.setup) ok big).2.2.1
    refine ⟨_,_,?_,runTag s (.repeatRow past ok big) pos,.start⟩
    change (trial D h 4 t z-(10^h:Nat)).toNat≤_
    omega
  | @advance t r z past ok lt ih =>
    let y := trial D h 4 t z
    change 0≤ y at pos
    by_cases nonneg : 0≤ z
    · obtain ⟨k,x,hx,tag,p⟩ := ih small nonneg
      have eq : y= z+D.s z.toNat+(4:Nat)-D.s t := by unfold y;rw [trial,if_pos nonneg]
      refine ⟨k,x,hx,tag,.step p ?_ ?_⟩
      · change y.toNat+D.s t+0≤_;omega
      change Envelope.phase 4 0 (t+1) y.toNat=_
      have := residue z.toNat
      have := residue t
      unfold Envelope.phase;omega
    have eq : y= z+(9*h:Nat)+(4:Nat)-D.s (-1-z).toNat-D.s (t+1) := by
      unfold y;rw [trial,if_neg nonneg];rfl
    exact ⟨t+1,y.toNat,by omega,runTag s (.advance past ok lt) pos,.start⟩

theorem quietFour {h u : Nat} (s : Scene h 2 u)
    (wait : Envelope.Delay 4 0 (10^(h/2)) (10^h) (late h 2))
    (input : u≤4*10^(h-1)+81*h ∨ 10^h≤ u+10^(h/2)) :
    ∀ i, 10^(h-1)≤ i → i< late h 2 → ¬ RepeatAt h 4 u i := by
  intro i lo hi rep
  obtain ⟨r,z,run,high⟩ := rep
  have hh := s.height
  have lim : late h 2≤10^h := by
    have e : 10^8*10^(h-8)=10^h := by rw [← Nat.pow_add,Nat.add_sub_of_le (by omega : 8≤ h)]
    unfold late
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 2*10^7+1≤10^8)) (Nat.le_of_eq e)
  have small : 0< r ∨ 10^h≤ u+10^(h/2) := by
    rcases input with early|right
    · obtain ⟨j,hj,hit⟩ := firstFour s early
      obtain ⟨n,x,_,p⟩ := reset s hit (by omega)
      rcases Nat.le_total (j+(n+1)) (i+r) with before|after
      · have := runOrder p run before
        omega
      have := runOrder run p after
      omega
    exact .inr right
  have ok := (safe D s.setup.large (fits D s.setup) s.setup.init run (by change i<10^h;omega)).1
  have pos := (repeatSmall D (fits D s.setup) ok high).1
  obtain ⟨k,x,hx,tag,p⟩ := modestFour s run small pos
  let b := trial D h 4 i z
  have eq : b= z+D.s z.toNat+(4:Nat)-D.s i := by unfold b;rw [trial,if_pos pos]
  change ((10^h:Nat):Int)≤ b at high
  have q : Track 4 0 k x (i+1) b.toNat := by
    apply Track.step p (by omega)
    have := residue z.toNat
    have := residue i
    unfold Envelope.phase;omega
  have := wait hi hx tag q
  omega

end Classification.Decimal.GateBound
end

-- Classification.Decimal.Front.Retain
section
namespace Classification.Decimal.GateBound
open Clock

/-- As long as the clock does not repeat, a high position stays within
    11h of any attained threshold J for which the complementary prefix
    has digit sum at most 17. -/
theorem retainFixed : ∃ L, ∀ h≥ L, ∀ {d u J i r x j : Nat},
    Scene h d u → 81*h≤ J → J≤10^h → D.s (10^h-J)≤17 →
    i≤ j → j≤10^h → J≤ x → Run D h (2+d) u i r (x:Nat) →
    (∀ t z, i≤ t → t< j → Run D h (2+d) u t r z →
      trial D h (2+d) t z<((10^h:Nat):Int)) →
    ∃ y : Nat, Run D h (2+d) u j r (y:Nat) ∧ J≤ y+11*h := by
  obtain ⟨T,sharp⟩ := Reverse.sharp D 17 1
  refine ⟨T+64,?_⟩
  intro h hh d u J i r x j s large size digits order time high p quiet
  obtain ⟨E,lim,rev⟩ := sharp (9*h) (by omega)
  change 10*E≤9*h at lim
  obtain ⟨f,b⟩ := rev 17 (by decide)
  suffices g : ∀ t, i≤ t → t≤ j → ∃ z : Nat, Run D h (2+d) u t r (z:Nat) ∧
      J≤ z+1+f (10^h-t) by
    obtain ⟨y,path,bound⟩ := g j order (Nat.le_refl _)
    have := (b (10^h-j)).2.1
    exact ⟨y,path,by omega⟩
  intro t
  induction t with
  | zero =>
    intro lo _
    have e : i=0 := by omega
    rw [e] at p
    exact ⟨x,p,by omega⟩
  | succ t ih =>
    intro lo hi
    by_cases e : i= t+1
    · rw [e] at p
      exact ⟨x,p,by omega⟩
    obtain ⟨z,path,low⟩ := ih (by omega) (by omega)
    let n := 10^h-(t+1)
    have clock : D.s t+D.s n=9*h := by
      have w : D.s (10^h-1-n)+D.s n=9*h :=
        D.complement h n (by change n<10^h;unfold n;omega)
      rw [show 10^h-1-n= t by unfold n;omega] at w
      exact w
    rw [show 10^h-t= n+1 by unfold n;omega] at low
    have fit : z<10^h := by
      have w : (z:Int)<((10^h:Nat):Int) := runHigh D (fits D s.setup) path
      omega
    have keep : J+D.s t≤ z+D.s z+(2+d)+1+f n := by
      by_cases reached : J≤ z
      · have := (b n).1;omega
      let a := J-1-z
      have le : a≤ f (n+1) := by unfold a;omega
      have next := (b n).2.2 a le (by intro bad;cases bad)
      unfold ZeroCycle.Short.Radix.F at next
      have comp : D.s (10^h-1-z)+D.s z=9*h := D.complement h z fit
      rw [show 10^h-1-z=10^h-J+a by unfold a;omega] at comp
      have := D.subadd (10^h-J) a
      unfold a at *;omega
    have fn := (b n).2.1
    let y := z+D.s z+(2+d)-D.s t
    have out : trial D h (2+d) t z=(y:Int) := by
      rw [trial,if_pos (by omega),Int.toNat_natCast]
      unfold y;omega
    have small : trial D h (2+d) t z<((10^h:Nat):Int) := quiet t z (by omega) hi path
    refine ⟨y,?_,by change J≤ y+1+f n;unfold y;omega⟩
    rw [← out]
    exact .advance path (by change -((10^h:Nat):Int)≤(z:Int) ∧ (z:Int)<((10^h:Nat):Int);omega) small

/-- A large value on the extra clock P must have come from an
    ordinary advance at P−1. Its distance reads the actual output. -/
private theorem endValue {h d u i r n v : Nat} {w : Int} (s : Scene h d u)
    (last : i=10^h) (high : ((9*h+5:Nat):Int)≤ w)
    (p : Run D h (2+d) u i r w) (pass : Passes D h (2+d) u n v) :
    (v:Int)+1+w=((10^h:Nat):Int) := by
  have coeff : 2+d≤5 := by have := s.stage;omega
  cases p with
  | init => have : 0<10^h := D.pow_pos _;omega
  | repeatRow _ ok big =>
    have small := (repeatSmall D (fits D s.setup) ok big).2.2.1
    change _<((9*h+(2+d):Nat):Int) at small
    omega
  | @advance t r z past _ small =>
    rw [identify D s.setup last past small pass]
    have good : 0≤ z := by
      by_cases neg : z<0
      · rw [trial,if_neg (by omega : ¬0≤ z)] at high
        change _≤ z+(9*h:Nat)+(2+d:Nat)-D.s (-1-z).toNat-D.s (t+1) at high
        omega
      omega
    have cost : D.s t=9*h := by
      have g : D.s (10^h-1-0)+D.s 0=9*h := D.complement h 0 (D.pow_pos _)
      rw [show 10^h-1-0= t by omega,D.s_zero,Nat.add_zero] at g
      exact g
    change trial D h (2+d) t z<((10^h:Nat):Int) at small
    rw [output,if_neg (by omega : ¬z<0)]
    rw [trial,if_pos good,cost] at small ⊢
    change ((((10^h:Nat):Int)-1-z-D.s z.toNat-(2+d:Nat)+(9*h:Nat)).toNat:Int)+1+_ = _
    omega

theorem retainTo : ∃ L, ∀ h≥ L, ∀ {d u J i r x j : Nat},
    Scene h d u → 81*h≤ J → J≤10^h → D.s (10^h-J)≤17 →
    i≤ j → j≤10^h → J≤ x → Run D h (2+d) u i r (x:Nat) →
    (∀ t, i≤ t → t< j → ¬ RepeatAt h (2+d) u t) →
    ∃ y : Nat, Run D h (2+d) u j r (y:Nat) ∧ J≤ y+81*h := by
  obtain ⟨L,keep⟩ := retainFixed
  refine ⟨L,?_⟩
  intro h hh d u J i r x j s large size digits order time high p quiet
  obtain ⟨y,q,lim⟩ := keep h hh s large size digits order time high p (fun t z lo hi run => by
    by_cases a : (10^h:Nat)≤ trial D h (2+d) t z
    · exact False.elim (quiet t lo hi ⟨r,z,run,a⟩)
    omega)
  exact ⟨y,q,by omega⟩

theorem retainHigh : ∃ L, ∀ h≥ L, ∀ {d u k i r x n v : Nat},
    Scene h d u → ((d=2 ∧ k=1) ∨ (d=3 ∧ k=3)) → i≤10^h →
    (10-k)*10^(h-1)≤ x → Run D h (2+d) u i r (x:Nat) →
    (∀ j, i≤ j → j<10^h → ¬ RepeatAt h (2+d) u j) →
    Passes D h (2+d) u n v → v≤ k*10^(h-1)+81*h := by
  obtain ⟨L,keep⟩ := retainTo
  refine ⟨L,?_⟩
  intro h hl d u k i r x n v s choice time high p quiet pass
  have hh := s.height
  let Q := 10^(h-1)
  let J := (10-k)*Q
  have pow : 10^h=10*Q := by unfold Q;rw [← Nat.pow_succ',show (h-1).succ= h by omega]
  have grow : 300*(h-1)+600< Q := Reverse.growth D _ (by omega)
  have a : 7*Q≤ J := Nat.mul_le_mul_right Q (by omega)
  have b : J+k*Q=10^h := by
    unfold J
    rw [← Nat.add_mul,Nat.sub_add_cancel (by omega : k≤10),pow]
  have digits : D.s (10^h-J)≤17 := by
    have g : D.s (k*Q+0)= D.s k+D.s 0 := D.prefixSum k (h-1) 0 (D.pow_pos _)
    rw [Nat.add_zero,D.s_zero,Nat.add_zero,D.small k (by change k<10;omega)] at g
    rw [show 10^h-J= k*Q by omega,g]
    omega
  obtain ⟨y,path,low⟩ := keep h hl s (by omega) (by omega) digits time (Nat.le_refl _)
    high p quiet
  have last := endValue s rfl (by omega) path pass
  change v≤ k*Q+81*h
  omega

theorem retainMiddle : ∃ L, ∀ h≥ L, ∀ {d u i r x j : Nat},
    Scene h d u → i≤ j → j≤10^h → 10^(h-1)+10^(h-2)≤ x →
    Run D h (2+d) u i r (x:Nat) →
    (∀ t, i≤ t → t< j → ¬ RepeatAt h (2+d) u t) →
    ∃ y : Nat, Run D h (2+d) u j r (y:Nat) ∧ 10^(h-1)+10^(h-2)≤ y+81*h := by
  obtain ⟨L,keep⟩ := retainTo
  refine ⟨L,?_⟩
  intro h hl d u i r x j s order time high p quiet
  have hh := s.height
  have a : 10^(h-1)=10*10^(h-2) := by rw [← Nat.pow_succ',show (h-2).succ= h-1 by omega]
  have b : 10^h=10*10^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ= h by omega]
  have grow : 300*(h-2)+600<10^(h-2) := Reverse.growth D _ (by omega)
  apply keep h hl s (by omega) (by omega) _ order time high p quiet
  have g : D.s (89*10^(h-2)+0)= D.s 89+D.s 0 := D.prefixSum 89 (h-2) 0 (D.pow_pos _)
  rw [Nat.add_zero,D.s_zero,Nat.add_zero,digEq 89 (by decide)] at g
  rw [show 10^h-(10^(h-1)+10^(h-2))=89*10^(h-2) by omega,g]
  decide

end Classification.Decimal.GateBound
end

-- Classification.Decimal.Front.Quiet
section
namespace Classification.Decimal.GateBound
open Clock

def Quiet (h d k u : Nat) :=
  ∀ i, k*10^(h-1)≤ i → i< late h d → ¬RepeatAt h (2+d) u i

def Band (h k v : Nat) := v≤ k*10^(h-1)+81*h ∨ 10^h≤ v+10^(h/2)

theorem quietResult : ∃ L, ∀ h≥ L, ∀ {d k u n v : Nat}, Scene h d u →
    ((d=2 ∧ k=1) ∨ (d=3 ∧ k=3)) → Quiet h d k u →
    Passes D h (2+d) u n v → Band h k v := by
  obtain ⟨A,keep⟩ := retainHigh
  obtain ⟨B,recov⟩ := recoverTwo D
  refine ⟨A+B,?_⟩
  intro h hh d k u n v s casesK quiet hit
  by_cases some : ∃ i, late h d≤ i ∧ i<10^h ∧ RepeatAt h (2+d) u i
  · obtain ⟨i,t,lt,r⟩ := some
    have g := lateRepeat s r t lt hit
    unfold Near at g
    unfold Band;omega
  have none (i : Nat) (lo : k*10^(h-1)≤ i) (lt : i<10^h) : ¬RepeatAt h (2+d) u i := by
    by_cases early : i< late h d
    · exact quiet i lo early
    exact fun r => some ⟨i,by omega,lt,r⟩
  obtain ⟨i,r,x,lo,hi,top,p⟩ := reachHigh s casesK (recov h (by omega)) none
  exact .inl (keep h (by omega) s casesK hi top p (fun j t => none j (by omega)) hit)

def FourDelay (h : Nat) :=
  Envelope.Delay 4 0 (10^(h/2)) (10^h) (late h 2)

def FourInput (h u : Nat) := u≤4*10^(h-1)+81*h ∨ 10^h≤ u+10^(h/2)

theorem fromFiveBand {h v : Nat} (hh : 64≤ h) (g : Band h 3 v) : FourInput h v := by
  have : 300*(h-1)+600<10^(h-1) := Reverse.growth D _ (by omega)
  unfold Band at g
  unfold FourInput;omega

theorem fourResult : ∃ L, ∀ h≥ L, FourDelay h → ∀ {u n v : Nat}, Scene h 2 u →
    FourInput h u → Passes D h 4 u n v → InGate h v := by
  obtain ⟨L,go⟩ := quietResult
  refine ⟨L,?_⟩
  intro h hh wait u n v s input pass
  have q : Quiet h 2 1 u := by
    unfold Quiet
    rw [Nat.one_mul]
    exact quietFour s wait input
  have := go h hh s (.inl ⟨rfl,rfl⟩) q pass
  unfold Band at this
  rw [Nat.one_mul] at this
  exact this

end Classification.Decimal.GateBound
end

-- Classification.Decimal.Front.Five
section
namespace Classification.Decimal.GateBound
open Clock Envelope

def SmallFive (h : Nat) :=
  Delay 5 0 (61*10^(h-4)) (9*10^(h-1)) (2*10^(h-1)+10^(h-8))

variable {h u i j k r : Nat} {w z : Int}

/-- Before the end of the block, subtracting Q from the row index
    removes exactly one digit unit. -/
private theorem rowFive {m t : Nat} (lo : 10^m≤ t) (hi : t<10*10^m) :
    D.s t= D.s (t-10^m)+1 := by
  let q := t/10^m
  let v := t%10^m
  have pos : 0<10^m := D.pow_pos _
  have a : q<10 := (Nat.div_lt_iff_lt_mul pos).mpr hi
  have b : v<10^m := Nat.mod_lt _ pos
  have eq : q*10^m+v= t := by unfold q v;rw [Nat.mul_comm,Nat.div_add_mod]
  have nz : 0< q := by
    apply Nat.pos_of_ne_zero
    intro e
    rw [e,Nat.zero_mul] at eq;omega
  have eq' : (q-1)*10^m+v= t-10^m := by
    rw [Nat.sub_mul,Nat.one_mul]
    have := Nat.le_mul_of_pos_left (10^m) nz
    omega
  have f : D.s (q*10^m+v)= D.s q+D.s v := D.prefixSum q m v b
  have g : D.s ((q-1)*10^m+v)= D.s (q-1)+D.s v := D.prefixSum _ m v b
  rw [eq,D.small q a] at f
  rw [eq',D.small (q-1) (by change _<10;omega)] at g
  omega

private def Segment (h j : Nat) (z : Int) :=
  ∃ t x, x≤61*10^(h-4) ∧ Tagged 5 0 t x ∧
    Track 5 0 t x (j-10^(h-1)) (z.toNat-10^(h-1))

private theorem startSegment (s : Scene h 3 u) (p : Run D h 5 u j k z)
    (lo : 10^(h-1)≤ j) (top : 10^(h-1)≤ z.toNat)
    (small : z.toNat≤10^(h-1)+61*10^(h-4)) : Segment h j z := by
  have : 0<10^(h-1) := D.pow_pos _
  have tag := runTag s p (by omega)
  refine ⟨j-10^(h-1),z.toNat-10^(h-1),by omega,?_,.start⟩
  unfold Tagged Envelope.phase at tag ⊢
  omega

private theorem nextSegment (lo : 10^(h-1)≤ j) (hi : j<10*10^(h-1))
    (top : 10^(h-1)≤ z.toNat) (next : 10^(h-1)≤(trial D h 5 j z).toNat)
    (old : Segment h j z) : Segment h (j+1) (trial D h 5 j z) := by
  let Q := 10^(h-1)
  let y := trial D h 5 j z
  have pos : 0< Q := D.pow_pos _
  change Q≤ z.toNat at top
  change Q≤ y.toNat at next
  have eq : y= z+D.s z.toNat+(5:Nat)-D.s j := by
    unfold y;rw [trial,if_pos (by omega)]
  have split := rowFive lo hi
  have b := D.subadd Q (z.toNat-Q)
  rw [Nat.add_sub_of_le top,show D.s Q=1 from D.powSum _] at b
  obtain ⟨t,x,small,tag,p⟩ := old
  refine ⟨t,x,small,tag,?_⟩
  change Track 5 0 t x (j+1-Q) (y.toNat-Q)
  change Q≤ j at lo
  rw [show j+1-Q= j-Q+1 by omega]
  change D.s j= D.s (j-Q)+1 at split
  apply Track.step p
  · change y.toNat-Q+D.s (j-Q)+0≤ z.toNat-Q+D.s (z.toNat-Q)+5
    omega
  have := residue z.toNat
  have := residue j
  change Envelope.phase 5 0 (j-Q+1) (y.toNat-Q)=2*Envelope.phase 5 0 (j-Q) (z.toNat-Q)%9
  unfold Envelope.phase;omega

private theorem trialCap (s : Scene h 3 u) (p : Run D h 5 u j k z) :
    (trial D h 5 j z).toNat≤ z.toNat+9*h+5 := by
  have big : 0<10^h := D.pow_pos _
  have b : z<((10^h:Nat):Int) := runHigh D (fits D s.setup) p
  have : D.s z.toNat≤9*h := D.lowDigits h _ (by change _<10^h;omega)
  unfold trial
  split
  · omega
  change (z+(9*h:Nat)+(5:Nat)-D.s (-1-z).toNat-D.s (j+1)).toNat≤_
  omega

/-- For a later run start a new segment whenever the position rises
    across Q. A repeat itself resets strictly below Q. -/
private theorem segmentOf (s : Scene h 3 u) (path : Run D h 5 u i r w)
    (lo : 10^(h-1)≤ i) (cap : w≤((10^(h-1)+61*10^(h-4):Nat):Int))
    (p : Run D h 5 u j k z) (order : i+r≤ j+k) (hi : j<10*10^(h-1))
    (top : 10^(h-1)≤ z.toNat) : Segment h j z := by
  have hh := s.height
  have fit : 300*(h-4)+600<10^(h-4) := Reverse.growth D _ (by omega)
  have big : 300*(h-1)+600<10^(h-1) := Reverse.growth D _ (by omega)
  induction p with
  | init => omega
  | @repeatRow t n y past ok high _ =>
    have b : trial D h 5 t y-(10^h:Nat)<((9*h+5:Nat):Int) :=
      (repeatSmall D (fits D s.setup) ok high).2.2.1
    change 10^(h-1)≤(trial D h 5 t y-(10^h:Nat)).toNat at top
    omega
  | @advance t n y past ok small ih =>
    rcases Nat.eq_or_lt_of_le order with eq|lt
    · obtain ⟨e,_,f⟩ := runUnique path (.advance past ok small) eq
      exact startSegment s (.advance past ok small) (by omega) top (by omega)
    have le : i+r≤ t+n := by omega
    have := runOrder path past le
    by_cases high : 10^(h-1)≤ y.toNat
    · exact nextSegment (by omega) (by omega) high top (ih le (by omega) high)
    have := trialCap s past
    exact startSegment s (.advance past ok small) (by omega) top (by omega)

theorem afterSmall {h u i r : Nat} {w : Int} (s : Scene h 3 u) (wait : SmallFive h)
    (path : Run D h 5 u i r w) (lo : 10^(h-1)≤ i) (hi : i<3*10^(h-1))
    (cap : w≤((10^(h-1)+61*10^(h-4):Nat):Int)) : Quiet h 3 3 u := by
  intro j start cut rep
  obtain ⟨k,z,p,high⟩ := rep
  have hh := s.height
  have pow : 10^h=10*10^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ= h by omega]
  have big : 300*(h-1)+600<10^(h-1) := Reverse.growth D _ (by omega)
  have small : 10^(h-8)≤10^(h-1) := D.pow_mono (by omega : h-8≤ h-1)
  have last : late h 3=3*10^(h-1)+10^(h-8) := by
    rw [late,Nat.succ_mul,Nat.mul_assoc,← Nat.pow_add,show 7+(h-8)= h-1 by omega]
  have order : i+r≤ j+k := by
    by_cases b : j+k≤ i+r
    · have := runOrder p path b
      omega
    omega
  have lim : j<10*10^(h-1) := by omega
  change ((10^h:Nat):Int)≤ trial D h 5 j z at high
  have := trialCap s p
  have top : 10^(h-1)≤ z.toNat := by omega
  have next : 10^(h-1)≤(trial D h 5 j z).toNat := by omega
  have old := segmentOf s path lo cap p order lim top
  obtain ⟨t,x,sz,tag,q⟩ := nextSegment (by omega) lim top next old
  have := wait (by omega) sz tag q
  omega

end Classification.Decimal.GateBound
end

-- Classification.Decimal.Grid.Route
section
namespace Classification.Decimal.Grid
open Envelope

def first : Rows := [(500,1000,724),(1000,2000,1302),(1100,2200,2123),
  (1200,3000,2343),(2000,10000,4017)]

def last : Rows := [(4100,12200,12130),(6400,15000,14702),
  (7000,16000,15341),(9000,19000,18267),(9606,20001,20001)]

theorem firstOK : verify 4 200 300 2000 10000 first= true := by decide +kernel
theorem lastOK : verify 4 2000 10000 9606 20001 last= true := by decide +kernel


theorem limitFour {k i x : Nat} (hk : 80≤ k) (small : x≤ pad k 4) (tag : Tagged 4 0 i x) :
    At 4 k i x 9606 20001 := by
  have s : At 4 k i x 0 0 := initial (by rw [space,Nat.zero_mul,Nat.zero_add];exact small)
  have coeff : 2≤4 ∧ 4≤5 := by decide
  have b := move hk coeff tag s (checked startFour)
  exact follow hk coeff tag (follow hk coeff tag b firstOK) lastOK

theorem delayFourCore {k : Nat} (hk : 80≤ k) : GateBound.FourDelay (8+k) := by
  intro i j x y timeBound low tag path
  have cap : 10^((8+k)/2)≤ pad k 4 := D.pow_mono (by omega : (8+k)/2≤ k-(4*4+1))
  have cut : GateBound.late (8+k) 2≤ time k 20001 := by
    unfold GateBound.late time
    rw [Nat.add_sub_cancel_left,show k+3=3+k by omega,Nat.pow_add,← Nat.mul_assoc 20001]
    exact Nat.mul_le_mul_right _ (by decide)
  have g := (limitFour hk (Nat.le_trans low cap) tag).2 path (Nat.le_trans timeBound cut)
  have top : 10^(8+k)=10000*10^(k+4) := by
    change _=10^4*10^(k+4)
    rw [← Nat.pow_add,show 4+(k+4)=8+k by omega]
  have : pad k 4<10^(k+4) := D.powStrict (by omega : k-(4*4+1)< k+4)
  unfold space at g;omega

theorem delayFour {h : Nat} (hh : 88≤ h) : GateBound.FourDelay h := by
  have g := delayFourCore (by omega : 80≤ h-8)
  rw [Nat.add_sub_of_le (by omega : 8≤ h)] at g
  exact g

end Classification.Decimal.Grid
end

-- Classification.Decimal.Front.Result
section
namespace Classification.Decimal
open GateBound
def FifthWindow := ∃ L, ∀ h≥ L, ∀ u, Scene h 3 u → Quiet h 3 3 u


theorem firstTwoOfWindow (law : FifthWindow) : FirstTwo := by
  obtain ⟨A,g⟩ := law
  obtain ⟨B,neg⟩ := eventually
  obtain ⟨C,pass⟩ := fourResult
  obtain ⟨D',first⟩ := quietResult
  refine ⟨A+B+C+D'+D.b^D.B+88,?_⟩
  intro s level u v w input a b
  have := scaleSize s
  have big : D.b^D.B≤ s.h := by omega
  have h := context big (by omega) (neg _ (by omega)) (by decide : 1≤3 ∧ 3≤3) input
  have h' := context big (by omega) (neg _ (by omega)) (by decide : 1≤2 ∧ 2≤3) a.2
  obtain ⟨n,p⟩ := a.1
  obtain ⟨m,q⟩ := b.1
  have band := first s.h (by omega) h (.inr ⟨rfl,rfl⟩) (g s.h (by omega) u h) p
  exact pass s.h (by omega) (Grid.delayFour (by omega)) h' (fromFiveBand (by omega) band) q

end Classification.Decimal
end

-- Classification.Decimal.Front.Dip
section
namespace Classification.Decimal.GateBound
open Clock Envelope


theorem smallCore {k : Nat} (hk : 88≤ k) : SmallFive (8+k) := by
  intro i j x y time low tag path
  have entry : x≤ Grid.space k 61+Grid.pad k 5 := by
    rw [show 8+k-4= k+4 by omega] at low
    exact Nat.le_trans low (Nat.le_add_right _ _)
  have cut : j≤ Grid.time k 20001 := by
    have a : 10^(8+k-1)=10^7*10^k := by rw [← Nat.pow_add,show 8+k-1=7+k by omega]
    have b : Grid.time k 20001=20001000*10^k := by
      rw [Grid.time,show k+3=3+k by omega,Nat.pow_add,← Nat.mul_assoc 20001]
    rw [a,Nat.add_sub_cancel_left] at time
    rw [b];omega
  have g := (Grid.limitFive hk entry tag).2 path cut
  have : Grid.pad k 5<10^(k+4) := D.powStrict (by omega : k-(4*5+1)< k+4)
  have a : 10^(8+k-1)=1000*10^(k+4) := by
    change _=10^3*10^(k+4)
    rw [← Nat.pow_add,show 8+k-1=3+(k+4) by omega]
  unfold Grid.space at g
  rw [a];omega

theorem smallFive {h : Nat} (hh : 96≤ h) : SmallFive h := by
  have g := smallCore (by omega : 88≤ h-8)
  rw [Nat.add_sub_of_le (by omega : 8≤ h)] at g
  exact g

/-- One small state anywhere from Q up to, but excluding, 3Q suffices. -/
def Dip (h u : Nat) := ∃ i r w, Run D h 5 u i r w ∧ 10^(h-1)≤ i ∧
  i<3*10^(h-1) ∧ w≤((10^(h-1)+61*10^(h-4):Nat):Int)

theorem dipOfRepeat {h u i : Nat} (s : Scene h 3 u)
    (lo : 10^(h-1)≤ i) (hi : i<3*10^(h-1)) (r : RepeatAt h 5 u i) : Dip h u := by
  have hh := s.height
  have big : 300*(h-1)+600<10^(h-1) := Reverse.growth D _ (by omega)
  have pow : 10^h=10*10^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ= h by omega]
  obtain ⟨m,x,hx,p⟩ := reset s r (by omega)
  exact ⟨i,m+1,x,p,lo,hi,by omega⟩

theorem quietOfDip {h u : Nat} (hh : 96≤ h) (s : Scene h 3 u) (dip : Dip h u) :
    Quiet h 3 3 u := by
  obtain ⟨i,r,w,path,lo,hi,cap⟩ := dip
  exact afterSmall s (smallFive hh) path lo hi cap

end Classification.Decimal.GateBound

namespace Classification.Decimal
open GateBound

def FifthDip := ∃ L, ∀ h≥ L, ∀ u, Scene h 3 u → Dip h u


theorem windowOfDip (law : FifthDip) : FifthWindow := by
  obtain ⟨L,f⟩ := law
  exact ⟨L+96,fun h hh u s => quietOfDip (by omega) s (f h (by omega) u s)⟩

end Classification.Decimal
end

-- Classification.Decimal.Lag.Defs
section
namespace Classification.Decimal.Lag
open Envelope

/-- Only the inputs must stay two units behind the clock. -/
inductive Trail : Nat → Nat → Nat → Nat → Prop
  | start {i x : Nat} (tag : Tagged 2 0 i x) : Trail i x i x
  | step {i x j y z : Nat} (past : Trail i x j y) (lag : y+2≤ j)
      (le : z+D.s j≤ y+D.s y+2)
      (update : phase 2 0 (j+1) z=2*phase 2 0 j y%9) : Trail i x (j+1) z

variable {i x j y : Nat}

theorem Trail.track (p : Trail i x j y) : Track 2 0 i x j y := by
  induction p with
  | start => exact .start
  | step _ _ le e ih => exact .step ih le e

theorem Trail.tag (p : Trail i x j y) : Tagged 2 0 i x := by
  induction p with
  | start t => exact t
  | step _ _ _ _ ih => exact ih

theorem Trail.last (p : Trail i x j y) : Tagged 2 0 j y := p.track.tagged p.tag

theorem Trail.cut {b : Nat} (p : Trail i x j y) (lo : i≤ b) (hi : b< j) :
    ∃ z, Trail i x b z ∧ Trail b z j y ∧ z+2≤ b := by
  induction p with
  | start => omega
  | @step t v w past lag le e ih =>
    by_cases eq : b= t
    · subst b;exact ⟨v,past,.step (.start past.last) lag le e,lag⟩
    obtain ⟨z,l,r,a⟩ := ih (by omega)
    exact ⟨z,l,.step r lag le e,a⟩

end Classification.Decimal.Lag
end

-- Classification.Decimal.Lag.Scan
section
namespace Classification.Decimal.Lag
open Envelope


/-- At each input clock allow a new start at height at most 240,
    then impose the strict lag before applying the scalar bound. -/
private def scan : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,v => decide (v≤240)
  | n+1,i,q,v =>
    decide (v<20000) &&
      scan n (i+1) (2*q%9) (boundStep 2 0 i q (min (i-2) (max 240 v)))

section

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem scan1 : scan 10000 0 1 240= true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem scan2 : scan 10000 0 2 240= true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem scan4 : scan 10000 0 4 240= true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem scan5 : scan 10000 0 5 240= true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem scan7 : scan 10000 0 7 240= true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem scan8 : scan 10000 0 8 240= true := by decide +kernel
end



private theorem suffix {q i : Nat} (tag : q%3≠0) (lim : q<9) (time : i≤10000) :
    ∃ b, scan (10000-i) i q b= true := by
  induction i generalizing q with
  | zero =>
    refine ⟨240,?_⟩
    rcases (show q=1 ∨ q=2 ∨ q=4 ∨ q=5 ∨ q=7 ∨ q=8 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl
    · exact scan1
    · exact scan2
    · exact scan4
    · exact scan5
    · exact scan7
    exact scan8
  | succ i ih =>
    let prev := 5*q%9
    have e : 2*prev%9= q := by unfold prev;omega
    obtain ⟨b,g⟩ := ih (q:= prev) (by unfold prev;omega) (by unfold prev;omega) (by omega)
    rw [show 10000-i=10000-(i+1)+1 by omega,scan,Bool.and_eq_true,e] at g
    exact ⟨_,g.2⟩

private theorem follow {i x j y : Nat} (time : j≤10000) (low : x≤240)
    (p : Trail i x j y) :
    ∃ b, scan (10000-j) j (phase 2 0 j y) b= true ∧ y≤ max 240 b := by
  induction p with
  | start tag =>
    obtain ⟨b,g⟩ := suffix tag (Nat.mod_lt _ (by decide)) time
    exact ⟨b,g,by omega⟩
  | @step k v w _ lag le update ih =>
    obtain ⟨b,g,h⟩ := ih (by omega)
    rw [show 10000-k=10000-(k+1)+1 by omega,scan,Bool.and_eq_true] at g
    have top := boundStepSpec (H:=0) (v:= min (k-2) (max 240 b))
      (by omega) (by omega : v≤ max 0 (min (k-2) (max 240 b)))
      (by omega : k<10000) (q:= phase 2 0 k v) rfl (y:= w) le
    rw [update]
    exact ⟨_,g.2,Nat.le_trans top (Nat.le_max_right _ _)⟩

theorem short {i x y : Nat} (low : x≤240) (p : Trail i x 10000 y) : y≤240 := by
  obtain ⟨b,g,top⟩ := follow (Nat.le_refl _) low p
  rw [Nat.sub_self,scan,decide_eq_true_eq] at g
  omega

end Classification.Decimal.Lag
end

-- Classification.Decimal.Lag.Tail
section
namespace Classification.Decimal.Lag
open Envelope

variable {n i j x y : Nat}

theorem waitBelow (room : x+(9*n+2)*(j-i)<10^n)
    (path : Track 2 0 i x j y) : y<10^n := by
  suffices y≤ x+(9*n+2)*(j-i) by omega
  induction path with
  | start => simp
  | @step t v w past le _ ih =>
    have := past.time
    rw [show t+1-i= t-i+1 by omega,Nat.mul_succ] at room ⊢
    have a := ih (by omega)
    have : D.s v≤9*n := D.lowDigits n _ (by change v<10^n;omega)
    omega

theorem charge {q m : Nat} (lo : 10^m< q) (hi : q<10*10^m) : 2≤ D.s q := by
  have div : q/10^m<10 := (Nat.div_lt_iff_lt_mul (D.pow_pos m)).mpr hi
  have split : D.s q= D.s (q/10^m)+D.s (q%10^m) := D.splitDigit q m
  rw [D.small _ div] at split
  have low : 1≤ q/10^m := (Nat.le_div_iff_mul_le (show 0<10^m from D.pow_pos m)).mpr (by rw [Nat.one_mul];omega)
  by_cases high : 2≤ q/10^m
  · omega
  have eq := Nat.div_add_mod q (10^m)
  rw [show q/10^m=1 by omega,Nat.mul_one] at eq
  have := D.s_pos (q%10^m) (by omega);omega

/-- A delayed comparison above 10^n has effective coefficient at most
    one in every remaining word. -/
theorem afterGap (hn : 22≤ n) (lo : 10^n≤ i) (hi : j≤10^(n+1))
    (gap : 40*x≤37*10^n) (tag : Tagged 2 0 i x) (path : Track 2 0 i x j y) :
    y≤10^n+10^(n-1) := by
  let p := (n-12)/3
  let b := 2*p+10
  let q := 10^(n-b)
  let L := 10^b
  let T := 10^n+L
  have sizes : 3≤ p ∧ p+5≤ n-1 ∧ p+b≤ n-2 ∧ n≤3*p+14 := by unfold b p;omega
  have room : 9*n+2≤10^p := by
    have := growth p sizes.1
    omega
  have early (t z : Nat) (p' : Track 2 0 i x t z) (ht : t≤ T) : z<10^n := by
    have pos : 0<10^b := D.pow_pos _
    have dt : t-i≤10^b := by change t≤10^n+10^b at ht;omega
    have bound := Nat.mul_le_mul room dt
    rw [← Nat.pow_add] at bound
    have : 10^(p+b)≤10^(n-2) := D.pow_mono (by omega : p+b≤ n-2)
    have positive : 0<10^(n-2) := D.pow_pos _
    have : 10^n=100*10^(n-2) := by
      change _=10^2*10^(n-2)
      rw [← Nat.pow_add,Nat.add_sub_of_le (by omega : 2≤ n)]
    exact waitBelow (by omega) p'
  by_cases short : j≤ T
  · exact Nat.le_trans (Nat.le_of_lt (early j y path short)) (Nat.le_add_right _ _)
  have power : q*L=10^n := by unfold q L;rw [← Nat.pow_add,Nat.sub_add_cancel (by omega)]
  have pos : 0< q := D.pow_pos _
  let a := 9*q-2
  have start : T=(q+1)*L := by rw [Nat.succ_mul,power]
  have span : T+(a+1)*L=10^(n+1) := by
    rw [start,← Nat.add_mul,show q+1+(a+1)=10*q by unfold a;omega,
      Nat.mul_assoc,power,Nat.pow_succ']
  have blocks (s : Nat) (hs : s≤ a) :
      Block 2 0 (T+s*L) L (10^n+s*0) (10^p) (2*10^(p+4)) (10^p) := by
    simp only [start,← Nat.add_mul,Nat.mul_zero,Nat.add_zero]
    have e := charge (by change q< q+1+s;omega : 10^(n-b)< q+1+s)
      (by change _<10*q;unfold a at hs;omega)
    apply translate (n:= b) (c':=1) (d':= D.s (q+1+s)-2) _ _
      (longFloor weak sizes.1 (Nat.le_refl b) _)
    · rw [show D.s (10^n)=1 from D.powSum n];omega
    intro v hv
    have : D.s v≤9*n := D.lowDigits n v hv
    omega
  have g := concat (R:=0) (by omega) blocks
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at g
  have small : 2*10^(p+4)<10^(n-1) := D.double (by omega : p+4< n-1)
  by_cases late : T≤ i
  · have := (g late (by omega) (by omega) tag path).1;omega
  obtain ⟨z,l,r⟩ := path.cutAt (by omega : i≤ T) (by omega)
  have := early T z l (Nat.le_refl _)
  have := (g (Nat.le_refl _) (by omega) (by omega) (l.tagged tag) r).1
  omega

end Classification.Decimal.Lag
end

-- Classification.Decimal.Lag.Shift
section
namespace Classification.Decimal.Lag
open Envelope

private theorem shiftPhase {B j y : Nat} (time : B≤ j) (top : B≤ y) :
    phase 2 0 j y= phase 2 0 (j-B) (y-B) := by
  unfold phase;omega

/-- Keep the last portion above the position threshold B. Removing
    the same prefix from the clock preserves the strict lag. -/
private theorem strip {m B i x j y : Nat} (align : 10^m ∣ B) (room : B≤9*10^m)
    (start : B≤ i) (small : x≤ B+9*m+40)
    (path : Trail i x j y) (stop : j≤ B+10^m) (top : B≤ y) :
    ∃ a b, b≤9*m+40 ∧ Trail a b (j-B) (y-B) := by
  induction path with
  | start tag =>
    unfold Tagged at tag
    rw [shiftPhase start top] at tag
    exact ⟨_,_,by omega,.start tag⟩
  | @step t v w past lag le update ih =>
    have time : B≤ t := Nat.le_trans start past.track.time
    by_cases low : v< B
    · have bound : D.s v≤9*(m+1) := by
        exact D.lowDigits (m+1) v (by change v<10^(m+1);rw [Nat.pow_succ];omega)
      have tag := (Trail.step past lag le update).last
      unfold Tagged at tag
      rw [shiftPhase (by omega : B≤ t+1) top] at tag
      exact ⟨_,_,by omega,.start tag⟩
    have above : B≤ v := by omega
    obtain ⟨a,b,h,r⟩ := ih (by omega) above
    have digits := Speed.prefixDigits align (by omega : t-B<10^m)
    rw [Nat.add_sub_of_le time] at digits
    have bound := D.subadd B (v-B)
    rw [Nat.add_sub_of_le above] at bound
    rw [shiftPhase (by omega : B≤ t+1) top,shiftPhase time above,
      show t+1-B= t-B+1 by omega] at update
    rw [show t+1-B= t-B+1 by omega]
    exact ⟨a,b,h,.step r (by omega) (by omega) update⟩

theorem lastTenth {m i x y : Nat} (big : 4≤ m) (low : x≤9*(m+2)+40)
    (path : Trail i x (10^(m+1)) y)
    (ih : ∀ {a b z}, b≤9*m+40 → Trail a b (10^m) z → 4*z≤10^m) :
    4*y≤37*10^m := by
  let B := 9*10^m
  have size : 10000≤10^m := D.pow_mono big
  have eq : 10^(m+1)= B+10^m := by unfold B;rw [Nat.pow_succ];omega
  rw [eq] at path
  by_cases early : y< B
  · unfold B at early;omega
  have segment : ∃ t v, B≤ t ∧ v≤ B+9*m+40 ∧ Trail t v (B+10^m) y := by
    by_cases late : B≤ i
    · exact ⟨i,x,late,by unfold B;omega,path⟩
    obtain ⟨z,_,r,h⟩ := path.cut (by omega : i≤ B) (by omega)
    exact ⟨B,z,Nat.le_refl _,by omega,r⟩
  obtain ⟨t,v,time,small,q⟩ := segment
  obtain ⟨a,b,h,r⟩ := strip (m:= m) (B:= B) (Nat.dvd_mul_left _ _) (Nat.le_refl _) time small q
    (Nat.le_refl _) (by omega)
  rw [Nat.add_sub_cancel_left] at r
  have := ih h r
  unfold B at *;omega

end Classification.Decimal.Lag
end

-- Classification.Decimal.Lag.Bound
section
namespace Classification.Decimal.Lag
open Envelope

variable {n i x y : Nat}

theorem smallEnd (hn : 4≤ n) (low : x≤240) (p : Trail i x (10^n) y) : y≤240 := by
  by_cases eq : n=4
  · subst n;exact short low p
  let a := 10^(n-4)-2
  have g : 10≤10^(n-4) := D.pow_mono (by omega : 1≤ n-4)
  have span : 10000+(a+1)*10000=10^n := by
    rw [Nat.add_comm 10000,← Nat.succ_mul,show (a+1).succ=10^(n-4) by unfold a;omega,
        show 10000=10^4 by decide,← Nat.pow_add,Nat.sub_add_cancel hn]
  have blocks (t : Nat) (ht : t≤ a) :
      Block 2 0 (10000+t*10000) 10000 (0+t*0) 240 1330 240 := by
    rw [Nat.add_comm 10000,← Nat.succ_mul,Nat.mul_zero,Nat.zero_add]
    have dig : 0< D.s (t+1) := D.s_pos (t+1) (by omega)
    apply translate (n:=4) (c':=1) (d':= D.s (t+1)-1) _ _ (weak _)
    · rw [D.s_zero,Nat.succ_eq_add_one];omega
    intro;omega
  have b := concat (R:=0) (by omega) blocks
  simp only [Nat.mul_zero,Nat.zero_add] at b
  by_cases late : 10000≤ i
  · exact (b late (by omega) low p.tag p.track).2 span.symm
  obtain ⟨z,l,r,_⟩ := p.cut (by omega : i≤10000) (by omega)
  exact (b (Nat.le_refl _) (by omega) (short low l) r.tag r.track).2 span.symm

theorem quarter (hn : 4≤ n) (low : x≤9*n+40) (p : Trail i x (10^n) y) :
    4*y≤10^n := by
  induction n using Nat.strongRecOn generalizing i x y with
  | ind n ih =>
    by_cases small : n≤22
    · have t := smallEnd hn (by omega) p
      have : 10000≤10^n := D.pow_mono hn
      omega
    let m := n-2
    have eq : n= m+2 := by unfold m;omega
    have big : 300*(m+1)+600<10^(m+1) := Reverse.growth D _ (by omega)
    have a : ∃ t v, 10^(m+1)≤ t ∧ 40*v≤37*10^(m+1) ∧ Trail t v (10^n) y := by
      by_cases late : 10^(m+1)≤ i
      · exact ⟨i,x,late,by omega,p⟩
      have lt : 10^(m+1)<10^n := D.powStrict (by omega : m+1< n)
      obtain ⟨z,b,r,_⟩ := p.cut (by omega : i≤10^(m+1)) lt
      have t := lastTenth (by omega : 4≤ m) (by omega) b
        (fun l q => ih m (by omega) (by omega) l q)
      refine ⟨_,z,Nat.le_refl _,?_,r⟩
      rw [Nat.pow_succ];omega
    obtain ⟨t,v,lo,gap,q⟩ := a
    have v := afterGap (by omega : 22≤ m+1) lo (by rw [eq]) gap q.tag q.track
    rw [eq,Nat.pow_succ',Nat.pow_succ']
    rw [Nat.add_sub_cancel,Nat.pow_succ'] at v
    omega

end Classification.Decimal.Lag
end

-- Classification.Decimal.Lag.Checkpoint
section
namespace Classification.Decimal.Ascend

/-- After a loss across the tens boundary, the following lower
    bounds (relative to the old tens digit) force a return by clock 12.
    At clock 11 the preceding output is odd, so it cannot be 10. -/
private theorem regain {q i x : Nat} (hq : q<9)
    (time : 10*q+8≤ i ∧ i≤10*q+11) (small : x<10*q+10)
    (floor : (i=10*q+8 → 10*q+6≤ x) ∧ (i=10*q+9 → 10*q+5≤ x) ∧
      (i=10*q+10 → 10*q+3≤ x) ∧ (i=10*q+11 → 10*q+7≤ x)) :
    ∃ j y, i< j ∧ j≤100 ∧ j≤ y ∧ Path 2 i x j y := by
  have si := digit (by omega : i<100)
  have sx := digit (by omega : x<100)
  unfold sum at si sx
  have dx : x/10= q := by omega
  let v := x+D.s x+2-D.s i
  have e : v+D.s i= x+D.s x+2 := by unfold v;omega
  by_cases hit : i+1≤ v
  · exact ⟨i+1,v,by omega,by omega,hit,.step e (.refl _ _)⟩
  have next : i<10*q+11 := by omega
  have top : v<10*q+10 := by omega
  obtain ⟨j,y,prog,lim,high,p⟩ := regain hq (i:= i+1) (by omega) top (by omega)
  exact ⟨j,y,by omega,lim,high,.step e p⟩
termination_by 10*q+11-i
decreasing_by omega

/-- A loss of the inequality x≥ i requires exactly one tens carry
    with an initial gap of at most three. -/
private theorem forward {i x : Nat} (low : i≤ x) (small : x<100) :
    ∃ j y, i< j ∧ j≤100 ∧ j≤ y ∧ Path 2 i x j y := by
  have si := digit (by omega : i<100)
  have sx := digit small
  unfold sum at si sx
  let v := x+D.s x+2-D.s i
  have e : v+D.s i= x+D.s x+2 := by unfold v;omega
  by_cases hit : i+1≤ v
  · exact ⟨i+1,v,by omega,by omega,hit,.step e (.refl _ _)⟩
  have carry : x/10= i/10+1 ∧ x≤ i+3 := by omega
  obtain ⟨j,y,prog,lim,high,p⟩ := regain (q:= i/10) (i:= i+1) (x:= v)
    (by omega) (by omega) (by omega) (by omega)
  exact ⟨j,y,by omega,lim,high,.step e p⟩

private theorem hundred {i x : Nat} (time : i≤100) (low : i≤ x) :
    ∃ j y, j≤100 ∧ 100≤ y ∧ Path 2 i x j y := by
  by_cases top : 100≤ x
  · exact ⟨i,x,time,top,.refl _ _⟩
  obtain ⟨t,v,prog,lim,high,p⟩ := forward low (by omega)
  obtain ⟨j,y,big,up,r⟩ := hundred lim high
  exact ⟨j,y,big,up,p.trans r⟩
termination_by 100-i
decreasing_by omega

/-- First reach the end of the current hundred. The remaining
    aligned interval is covered by the general lower comparison. -/
theorem checkpoint {i x E : Nat} (align : 100 ∣ E) (time : i≤ E) (low : i≤ x)
    (ph : allowed 2 i x= true) : ∃ j y, j≤ E ∧ E≤ y ∧ Path 2 i x j y := by
  by_cases done : E≤ x
  · exact ⟨i,x,time,done,.refl _ _⟩
  let C := 100*(i/100)
  have div : 100 ∣ C := Nat.dvd_mul_right _ _
  have ci : C≤ i := by unfold C;omega
  have room : C+100≤ E := by omega
  obtain ⟨t,v,lim,up,p⟩ := hundred (by unfold C;omega : i-C≤100) (by omega : i-C≤ x-C)
  have digits (a : Nat) (ha : a<100) : D.s (C+a)= D.s C+D.s a :=
    Speed.prefixDigits (n:=2) div ha
  obtain ⟨l,z,clock,hit,q⟩ := Speed.translate (by rfl : 2+D.s C=2+D.s C)
    digits digits p lim up
  rw [Nat.add_sub_of_le ci,Nat.add_sub_of_le (Nat.le_trans ci low)] at q
  have ready : Ready (C+100) l z := ⟨Nat.dvd_add div (Nat.dvd_refl _),hit,.inl clock⟩
  obtain ⟨j,y,final,top,r⟩ := fromReady (by decide) align (by omega) ready (q.phase ph)
  exact ⟨j,y,final,top,q.trans r⟩

end Classification.Decimal.Ascend
end

-- Classification.Decimal.Lag.Pivot
section
namespace Classification.Decimal.Lag
open Clock GateBound Ascend

def I (n : Nat) := 90*10^n
def B (n : Nat) := 105*10^n
def Q (n : Nat) := 100*10^n
def J (n : Nat) := 110*10^n

variable {n u i r j x y : Nat} {v w : Int}

theorem eqQ (n : Nat) : Q n=10^(n+2) := by rw [Q,Nat.pow_add,Nat.mul_comm]
theorem eqP (n : Nat) : 10^(n+3)=1000*10^n := by rw [Nat.pow_add,Nat.mul_comm]

theorem clockDigits {t : Nat} (ht : t<10*10^n) : D.s (I n+t)=9+D.s t := by
  have eq : I n=9*10^(n+1) := by rw [I,Nat.pow_succ'];omega
  rw [eq,show D.s (9*10^(n+1)+t)= D.s 9+D.s t from
    D.prefixSum 9 _ _ (by change t<10^(n+1);rw [Nat.pow_succ'];omega),D.small 9 (by decide)]

theorem pivotDigits {z : Nat} (hz : z<5*10^n) : D.s (B n+z)=6+D.s z := by
  have lt : z/10^n<5 := (Nat.div_lt_iff_lt_mul (show 0<10^n from D.pow_pos _)).mpr hz
  have g : D.s ((105+z/10^n)*10^n+z%10^n)= D.s (105+z/10^n)+D.s (z%10^n) :=
    D.prefixSum _ _ _ (Nat.mod_lt _ (D.pow_pos _))
  rw [Nat.add_mul,Nat.add_assoc,Nat.mul_comm (z/10^n),Nat.div_add_mod] at g
  have h : D.s (105+z/10^n)=6+D.s (z/10^n) := by
    rw [digEq _ (by omega),D.small _ (by change _<10;omega)]
    have := Nat.zero_le (z/10^n)
    unfold dig;omega
  rw [B,g,h,Nat.add_assoc]
  have : D.s z= D.s (z/10^n)+D.s (z%10^n) := D.splitDigit z n
  omega

theorem localTag (s : Scene (n+3) 3 u) (p : Run D (n+3) 5 u (I n+i) r ((B n+x:Nat):Int)) :
    allowed 2 i x= true := by
  have g := runTag s p (by omega)
  rw [Int.toNat_natCast] at g
  unfold Envelope.Tagged Envelope.phase I B at g
  unfold allowed
  rw [decide_eq_true_eq];omega

/-- A fixed repeat count excludes any further repeat before the end row. -/
theorem noExtra (s : Scene (n+3) 3 u) (endAt : Run D (n+3) 5 u (Q n) r w)
    (lt : i< Q n) (p : Run D (n+3) 5 u i r v) :
    trial D (n+3) 5 i v<((10^(n+3):Nat):Int) := by
  by_cases hit : (10^(n+3):Nat)≤ trial D (n+3) 5 i v
  · have time : i<10^(n+3) := by rw [eqP];unfold Q at lt;omega
    have ok := (safe D s.setup.large (fits D s.setup) s.setup.init p time).1
    have := runOrder (.repeatRow p ok hit) endAt (by omega)
    omega
  omega

theorem liftPath (s : Scene (n+3) 3 u) (endAt : Run D (n+3) 5 u (Q n) r w)
    (p : Run D (n+3) 5 u i r (x:Nat)) (path : Path 5 i x j y) (hi : j≤ Q n) :
    Run D (n+3) 5 u j r (y:Nat) := by
  induction path with
  | refl => exact p
  | @step a b d t z eq tail ih =>
    have := tail.order
    have time : a<10^(n+3) := by rw [eqP];unfold Q at hi;omega
    have ok := (safe D s.setup.large (fits D s.setup) s.setup.init p time).1
    have rule : trial D (n+3) 5 a b=(d:Int) := by
      rw [trial,if_pos (by omega),Int.toNat_natCast];omega
    apply ih _ hi
    rw [← rule]
    exact .advance p ok (noExtra s endAt (by omega) p)

def Behind (n u r : Nat) := ∀ i x, i<10^n →
  Run D (n+3) 5 u (I n+i) r ((B n+x:Nat):Int) → x+2≤ i

theorem behind (s : Scene (n+3) 3 u) (endAt : Run D (n+3) 5 u (Q n) r w)
    (avoid : ∀ j y : Nat, j≤ Q n → Run D (n+3) 5 u j r (y:Nat) → y< J n) :
    Behind n u r := by
  intro i x ti p
  have ph := localTag s p
  by_cases below : x< i
  · unfold allowed at ph;rw [decide_eq_true_eq] at ph;omega
  have := s.height
  have div : 100 ∣ 5*10^n := Nat.dvd_mul_left_of_dvd
    (Nat.pow_dvd_pow 10 (by omega : 2≤ n)) 5
  obtain ⟨t,z,lim,high,q⟩ := checkpoint div (by omega) (by omega : i≤ x) ph
  have clock (v : Nat) (hv : v<5*10^n) : D.s (I n+v)= D.s (I n)+D.s v := by
    have g := clockDigits (by omega : 0<10*10^n)
    rw [Nat.add_zero,D.s_zero,Nat.add_zero] at g
    rw [g,clockDigits (by omega)]
  have pos (v : Nat) (hv : v<5*10^n) : D.s (B n+v)= D.s (B n)+D.s v := by
    have g := pivotDigits (by omega : 0<5*10^n)
    rw [Nat.add_zero,D.s_zero,Nat.add_zero] at g
    rw [g,pivotDigits hv]
  have price : 2+D.s (I n)=5+D.s (B n) := by
    have g := clockDigits (by omega : 0<10*10^n)
    have f := pivotDigits (by omega : 0<5*10^n)
    rw [Nat.add_zero] at g f;omega
  obtain ⟨j,y,hj,top,path⟩ := Speed.translate price clock pos q lim high
  have le : j≤ Q n := by unfold Q;unfold I at hj;omega
  have := avoid j y le (liftPath s endAt p path le)
  unfold J at this;unfold B at top;omega

end Classification.Decimal.Lag
end

-- Classification.Decimal.Lag.History
section
namespace Classification.Decimal.Lag
open Clock GateBound Envelope

variable {n u r t x y i j : Nat} {w : Int}

/-- The first alternative records strict lag, the second a gap
    sufficient for the rest of the comparison. -/
def State (n t y : Nat) :=
  (t≤10^n ∧ ∃ i x, x≤9*n+40 ∧ Trail i x t y) ∨
  (∃ i x, 10^n≤ i ∧ 40*x≤37*10^n ∧ Tagged 2 0 i x ∧ Track 2 0 i x t y)

theorem State.start (big : 22≤ n) (hx : x≤9*n+40) (tag : Tagged 2 0 i x) :
    State n i x := by
  by_cases early : i≤10^n
  · exact .inl ⟨early,i,x,hx,.start tag⟩
  have : 300*n+600<10^n := Reverse.growth D _ (by omega)
  exact .inr ⟨i,x,by omega,by omega,tag,.start⟩

theorem State.step (big : 22≤ n) (v : State n i x) (lag : i<10^n → x+2≤ i)
    (le : y+D.s i≤ x+D.s x+2)
    (update : Envelope.phase 2 0 (i+1) y=2*Envelope.phase 2 0 i x%9) :
    State n (i+1) y := by
  rcases v with ⟨hi,a,b,low,p⟩|⟨a,b,start,gap,tag,p⟩
  · by_cases eq : i=10^n
    · subst i
      have := quarter (by omega) low p
      exact .inr ⟨10^n,x,Nat.le_refl _,by omega,p.last,.step .start le update⟩
    exact .inl ⟨by omega,a,b,low,.step p (lag (by omega)) le update⟩
  exact .inr ⟨a,b,start,gap,tag,.step p le update⟩

theorem State.bound (big : 22≤ n) (v : State n (10^(n+1)) y) : y≤10^n+10^(n-1) := by
  rcases v with ⟨hi,_⟩|⟨a,b,start,gap,tag,p⟩
  · have : 10^n<10^(n+1) := D.powStrict (by omega : n< n+1)
    omega
  exact afterGap big start (Nat.le_refl _) gap tag p

theorem update (s : Scene (n+3) 3 u) (lag : Behind n u r)
    (p : Run D (n+3) 5 u (I n+i) r ((B n+x:Nat):Int))
    (time : i<10*10^n) (old : State n i x)
    (eq : trial D (n+3) 5 (I n+i) ((B n+x:Nat):Int)=((B n+y:Nat):Int)) :
    State n (i+1) y := by
  have := s.height
  rw [trial,if_pos (by omega),Int.toNat_natCast,clockDigits time] at eq
  have sub := D.subadd (B n) x
  have dig := pivotDigits (by omega : 0<5*10^n)
  rw [Nat.add_zero,D.s_zero,Nat.add_zero] at dig
  apply old.step (by omega) (fun a => lag i x a p) (by omega)
  have := residue (B n+x)
  have := residue (B n)
  have := residue i
  unfold Envelope.phase;omega

theorem history (s : Scene (n+3) 3 u) (p : Run D (n+3) 5 u i r w)
    (lag : Behind n u r) (lo : I n≤ i) (hi : i≤ Q n) (top : B n≤ w.toNat) :
    State n (i-I n) (w.toNat-B n) := by
  have hh := s.height
  have grow : 300*n+600<10^n := Reverse.growth D _ (by omega)
  have b : 9*(n+3)+5< B n := by unfold B;omega
  have a : 0< I n := by unfold I;omega
  induction p with
  | init => omega
  | @repeatRow t k v past ok high _ =>
    have cap : trial D (n+3) 5 t v-(10^(n+3):Nat)<((9*(n+3)+5:Nat):Int) :=
      (repeatSmall D (fits D s.setup) ok high).2.2.1
    change B n≤(trial D (n+3) 5 t v-(10^(n+3):Nat)).toNat at top
    omega
  | @advance t k v past ok small ih =>
    let z := trial D (n+3) 5 t v
    change B n≤ z.toNat at top
    let y := z.toNat-B n
    have eq : z=((B n+y:Nat):Int) := by unfold y;omega
    have q : Run D (n+3) 5 u (I n+(t+1-I n)) k ((B n+y:Nat):Int) := by
      rw [Nat.add_sub_of_le lo,← eq]
      exact .advance past ok small
    have time : I n≤ t := by
      by_cases e : t+1= I n
      · rw [show t+1-I n=0 by omega] at q
        have := lag 0 y (by omega) q;omega
      omega
    change State n (t+1-I n) y
    by_cases prior : B n≤ v.toNat
    · have h := ih lag time (by omega) prior
      let x := v.toNat-B n
      have e : v=((B n+x:Nat):Int) := by unfold x;omega
      have g : Run D (n+3) 5 u (I n+(t-I n)) k ((B n+x:Nat):Int) := by
        rw [Nat.add_sub_of_le time,← e];exact past
      rw [show t+1-I n= t-I n+1 by omega]
      exact update s lag g (by unfold Q at hi;unfold I;omega) h
        (by rw [Nat.add_sub_of_le time,← e];exact eq)
    have fit : v<((10^(n+3):Nat):Int) := runHigh D (fits D s.setup) past
    have : D.s v.toNat≤9*(n+3) := D.lowDigits _ _ (by change _<10^(n+3);rw [eqP] at *;omega)
    have cap : z≤(v.toNat:Int)+(9*(n+3):Nat)+5 := by
      unfold z;rw [trial];split
      · omega
      change v+(9*(n+3):Nat)+(5:Nat)-D.s (-1-v).toNat-D.s (t+1)≤_
      omega
    apply State.start (by omega) (by unfold y;omega)
    exact Restart.tagIff.mp (localTag s q)

end Classification.Decimal.Lag
end

-- Classification.Decimal.Lag.Split
section
namespace Classification.Decimal.Lag
open Clock GateBound

/-- The single interval [9R,Q) suffices. The choice of repeat
    count is unrestricted even if row Q itself repeats. -/
theorem splitAtQ : ∃ L, ∀ n≥ L, ∀ {u r : Nat} {w : Int}, Scene (n+3) 3 u →
    Run D (n+3) 5 u (Q n) r w →
    w≤((Q n+61*10^(n-1):Nat):Int) ∨ (J n:Int)≤ w+((11*(n+3):Nat):Int) := by
  obtain ⟨L,keep⟩ := retainFixed
  refine ⟨L+64,?_⟩
  intro n hn u r w s endAt
  have big : 300*n+600<10^n := Reverse.growth D n (by omega)
  have pow : 10^n=10*10^(n-1) := by rw [← Nat.pow_succ',show (n-1).succ= n by omega]
  by_cases high : ∃ j y : Nat, j≤ Q n ∧ Run D (n+3) 5 u j r (y:Nat) ∧ J n≤ y
  · obtain ⟨j,y,le,p,top⟩ := high
    have size : J n≤10^(n+3) := by rw [eqP];unfold J;omega
    have digits : D.s (10^(n+3)-J n)≤17 := by
      have e : D.s (890*10^n+0)= D.s 890+D.s 0 := D.prefixSum 890 n 0 (D.pow_pos n)
      rw [Nat.add_zero,D.s_zero,Nat.add_zero,digEq 890 (by decide)] at e
      rw [eqP,J,show 1000*10^n-110*10^n=890*10^n by omega,e]
      decide
    obtain ⟨z,q,b⟩ := keep (n+3) (by omega) s (by unfold J;omega) size digits le
      (by rw [eqP];unfold Q;omega) top p (fun t v _ a f => noExtra s endAt a f)
    have := (runUnique endAt q rfl).2.2
    right;omega
  have low := behind s endAt (fun j y le p => by
    by_cases a : y< J n
    · exact a
    exact False.elim (high ⟨j,y,le,p,by omega⟩))
  left
  by_cases top : B n≤ w.toNat
  · have g := history s endAt low (by unfold I Q;omega) (Nat.le_refl _) top
    rw [show Q n-I n=10^(n+1) by rw [Nat.pow_succ'];unfold I Q;omega] at g
    have b := g.bound (by omega)
    unfold B at b top;unfold Q;omega
  unfold B at top;unfold Q;omega

end Classification.Decimal.Lag
end

-- Classification.Decimal.Early.Base
section
namespace Classification.Decimal.Early
open Ascend
open Restart (least)

/-- The four smallest inputs in the residue class suffice, since
    the sum of four decimal digits is at most 36. -/
private theorem leastBound {z y : Nat} (small : z<10000) (le : z≤ y) (same : z%9= y%9) :
    least z 3≤ y+D.s y := by
  have f (n : Nat) (u : Nat) (h : u≤ n) : least z n≤ z+9*u+dig (z+9*u) := by
    induction n with
    | zero => rw [show u=0 by omega,least,Nat.mul_zero,Nat.add_zero]
    | succ n ih =>
      rw [least]
      by_cases e : u= n+1
      · subst u;exact Nat.min_le_right _ _
      exact Nat.le_trans (Nat.min_le_left _ _) (ih (by omega))
  by_cases near : y≤ z+27
  · have g := f 3 ((y-z)/9) (by omega)
    rw [show z+9*((y-z)/9)= y by omega,← digEq y (by omega)] at g
    exact g
  have g := f 3 0 (by decide)
  rw [Nat.mul_zero,Nat.add_zero,← digEq z (by omega)] at g
  have : D.s z≤36 := D.lowDigits 4 z small
  omega

private def check : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,x => decide (10000≤ x)
  | n+1,i,q,x =>
    let z := x+(i+8*(x+4+q))%9
    let gain := least z 3+5
    decide (10000≤ x) ||
      (decide (dig i≤ gain) && check n (i+1) (2*q%9) (gain-dig i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem baseChecked : [1,2,4,5,7,8].all (fun q => check 1350 2 q 0)= true := by
  decide +kernel

private theorem baseSound {n i x z : Nat} (time : i+n≤3000) (le : z≤ x)
    (g : check n i (Envelope.phase 5 0 i x) z= true) :
    ∃ j y, j≤3000 ∧ 10000≤ y ∧ Path 5 i x j y := by
  induction n generalizing i x z with
  | zero =>
    rw [check,decide_eq_true_eq] at g
    exact ⟨i,x,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    by_cases hit : 10000≤ x
    · exact ⟨i,x,by omega,hit,.refl _ _⟩
    simp only [check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨safe,more⟩ := g.resolve_left (by omega)
    let v := z+(i+8*(z+4+Envelope.phase 5 0 i x))%9
    have rounded : v≤ x ∧ v%9= x%9 := by unfold v Envelope.phase;omega
    have bound := leastBound (by omega : v<10000) rounded.1 rounded.2
    have digitValue := digEq i (by omega)
    let y := x+D.s x+5-D.s i
    have step : y+D.s i= x+D.s x+5 := by unfold y;unfold v at bound;omega
    have eq : Envelope.phase 5 0 (i+1) y=2*Envelope.phase 5 0 i x%9 := by
      have := residue x
      have := residue i
      unfold Envelope.phase;omega
    rw [← eq] at more
    obtain ⟨j,w,lim,top,p⟩ := ih (by omega) (by unfold v at bound;omega) more
    exact ⟨j,w,lim,top,.step step p⟩

theorem base {i x : Nat} (time : i≤2) (ph : allowed 5 i x= true) :
    ∃ j y, j≤3000 ∧ 10000≤ y ∧ Path 5 i x j y := by
  have advance : ∃ z, Path 5 i x 2 z := by
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · let y := x+D.s x+5
      exact ⟨y+D.s y+4,.step (y:= y) (by rw [D.s_zero,Nat.add_zero])
        (.step (by rw [show D.s (0+1)=1 from D.small 1 (by decide)]) (.refl _ _))⟩
    · exact ⟨x+D.s x+4,.step (by rw [show D.s 1=1 from D.small 1 (by decide)]) (.refl _ _)⟩
    exact ⟨x,.refl _ _⟩
  obtain ⟨z,p⟩ := advance
  have tag : Envelope.Tagged 5 0 2 z := by
    have h := p.phase ph
    unfold allowed at h
    rw [decide_eq_true_eq] at h
    unfold Envelope.Tagged Envelope.phase
    omega
  have pass := List.all_eq_true.mp baseChecked _ (Envelope.phases tag)
  obtain ⟨j,y,t,top,q⟩ := baseSound (by decide) (Nat.zero_le z) pass
  exact ⟨j,y,t,top,p.trans q⟩

end Classification.Decimal.Early
end

-- Classification.Decimal.Early.Recover
section
namespace Classification.Decimal.Early
open Ascend

/-- The reverse bound must fit the available suffix and leave enough
    gain for two steps after the clock boundary. -/
def Controlled := ∀ m : Nat, 2≤ m → ∃ V S, D.Rev (-12) (9*m) V false ∧
  V<10^m ∧ (∀ x≤ V, D.s x≤ S) ∧ V+2*S+1<2*(9*m+10)

theorem twoSteps {m c C B V S r : Nat}
    (db : 10^m ∣ B) (pos : 0< B) (post : D.s C+9*m+10≤ D.s (B-1)+c)
    (size : V<10^m) (dig : ∀ x≤ V, D.s x≤ S) (gain : V+2*S+1<2*(9*m+10))
    (le : r≤ V) : ∃ j y, C< j ∧ j≤ C+2 ∧ B≤ y ∧ Path c C (B-1-r) j y := by
  have room := Nat.le_of_dvd pos db
  have := dig r le
  have := leftDigits db pos (by omega : r<10^m)
  let z := B-1-r+D.s (B-1-r)+c-D.s C
  have e : z+D.s C= B-1-r+D.s (B-1-r)+c := by unfold z;omega
  by_cases done : B≤ z
  · exact ⟨C+1,z,by omega,by omega,done,.step e (.refl _ _)⟩
  have := dig (B-1-z) (by omega)
  have split := leftDigits db pos (by omega : B-1-z<10^m)
  rw [show B-1-(B-1-z)= z by omega] at split
  have clock := D.subadd C 1
  rw [D.small 1 D.nontriv] at clock
  let y := z+D.s z+c-D.s (C+1)
  exact ⟨C+2,y,by omega,by omega,by unfold y;omega,
    .step e (.step (by unfold y;omega) (.refl _ _))⟩

/-- Until the clock reaches C the deficit from B is bounded by the
    reverse comparison. At C the two-step estimate takes over. -/
theorem recover {m c C B i x : Nat} (ctl : Controlled) (hm : 2≤ m)
    (dc : 10^m ∣ C) (db : 10^m ∣ B) (pos : 0< B)
    (pre : D.s (C-1)+12≤ D.s (B-1)+c) (post : D.s C+9*m+10≤ D.s (B-1)+c)
    (lt : i< C) (near : C≤ i+10^m) (high : B≤ x) (digits : D.s (C-1)≤ D.s x+c+9*m) :
    ∃ j y, i< j ∧ j≤ C+2 ∧ B≤ y ∧ Path c i x j y := by
  obtain ⟨V,S,rev,size,dig,gain⟩ := ctl m hm
  obtain ⟨f,cap⟩ := rev (-12) (by decide)
  have room := Nat.le_of_dvd pos db
  have cp : 0< C := by omega
  have run : ∀ j t r, t+j= C → j≤10^m → r≤ f j →
      ∃ k y, t< k ∧ k≤ C+2 ∧ B≤ y ∧ Path c t (B-1-r) k y := by
    intro j
    induction j with
    | zero =>
      intro t r time _ bound
      rw [Nat.add_zero] at time
      subst t
      exact twoSteps db pos post size dig gain (Nat.le_trans bound (cap 0).2.1)
    | succ j ih =>
      intro t r time small bound
      have := (cap (j+1)).2.1
      have := (cap j).2.1
      have step := (cap j).2.2 r bound (by intro h;cases h)
      unfold ZeroCycle.Short.Radix.F at step
      have := leftDigits db pos (by omega : r<10^m)
      have clk := leftDigits dc cp small
      rw [show C-1-j= t by omega] at clk
      let y := B-1-r+D.s (B-1-r)+c-D.s t
      have e : y+D.s t= B-1-r+D.s (B-1-r)+c := by unfold y;omega
      by_cases done : B≤ y
      · exact ⟨t+1,y,by omega,by omega,done,.step e (.refl _ _)⟩
      obtain ⟨k,z,prog,lim,top,path⟩ := ih (t+1) (B-1-y) (by omega) (by omega) (by omega)
      rw [show B-1-(B-1-y)= y by omega] at path
      exact ⟨k,z,by omega,lim,top,.step e path⟩
  let j := C-(i+1)
  have time : i+1+j= C := by unfold j;omega
  have small : j<10^m := by omega
  have := (cap j).1
  have := (cap j).2.1
  have clk := leftDigits dc cp small
  rw [show C-1-j= i by omega] at clk
  let y := x+D.s x+c-D.s i
  have e : y+D.s i= x+D.s x+c := by unfold y;omega
  by_cases done : B≤ y
  · exact ⟨i+1,y,by omega,by omega,done,.step e (.refl _ _)⟩
  obtain ⟨k,z,prog,lim,top,path⟩ := run j (i+1) (B-1-y) time (by omega) (by omega)
  rw [show B-1-(B-1-y)= y by omega] at path
  exact ⟨k,z,by omega,lim,top,.step e path⟩

end Classification.Decimal.Early
end

-- Classification.Decimal.Early.Control
section
namespace Classification.Decimal.Early
open Ascend

private def stationary (V S : Nat) :=
  (List.range (V+1)).all fun x => decide (x+dig x≤ V+12 ∧ dig x≤ S)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem shortChecks :
    stationary 32 11= true ∧ stationary 62 14= true ∧ stationary 108 18= true ∧
    stationary 214 19= true ∧ stationary 408 21= true ∧ stationary 714 24= true ∧
    stationary 1344 27= true := by decide +kernel

private theorem constantCeiling {m V S : Nat} (test : stationary V S= true)
    (small : V<100000) (lo : 9*m≤ V) (room : V<10^m)
    (budget : V+2*S+1<2*(9*m+10)) :
    ∃ V S, D.Rev (-12) (9*m) V false ∧ V<10^m ∧ (∀ x≤ V, D.s x≤ S) ∧
      V+2*S+1<2*(9*m+10) := by
  have atMost (x : Nat) (hx : x≤ V) : x+D.s x≤ V+12 ∧ D.s x≤ S := by
    rw [digEq x (by omega)]
    exact of_decide_eq_true (List.all_eq_true.mp test x (List.mem_range.mpr (Nat.lt_succ_of_le hx)))
  refine ⟨V,S,?_,room,fun x hx => (atMost x hx).2,budget⟩
  intro c hc
  refine ⟨fun _ => V,fun i => ⟨lo,Nat.le_refl V,?_⟩⟩
  intro x hx _
  have := (atMost x hx).1
  change ((x+D.s x:Nat):Int)+c≤(V:Int)+D.s i
  omega

/-- Round upwards to 1.5, 2, 3, 4, 6, 9 or 10 times the leading power.
    Adjacent ratios are at most 3/2, and the digit sums are at most 9. -/
private theorem pivot {K p : Nat} (hp : 3≤ p)
    (lo : 10^p≤ K) (hi : K<10^(p+1)) :
    ∃ U, K≤ U ∧ 2*U≤3*K ∧ U≤10^(p+1) ∧ D.s U≤9 := by
  have shift (q n : Nat) : D.s (q*10^n)= D.s q := by
    have h : D.s (q*10^n+0)= D.s q+D.s 0 := D.prefixSum q n 0 (D.pow_pos n)
    simpa only [Nat.add_zero,D.s_zero] using h
  have sub : 10^p=10*10^(p-1) := by
    rw [← Nat.pow_succ',show (p-1).succ= p by omega]
  rw [Nat.pow_succ] at hi ⊢
  by_cases a : K≤15*10^(p-1)
  · exact ⟨15*10^(p-1),a,by omega,by omega,by rw [shift,digEq _ (by decide)];decide⟩
  have one (q : Nat) (b : K≤ q*10^p) (c : 2*(q*10^p)≤3*K) (d : q<10) :
      ∃ U, K≤ U ∧ 2*U≤3*K ∧ U≤10^p*10 ∧ D.s U≤9 := by
    have e := Nat.mul_le_mul_right (10^p) (Nat.le_of_lt d)
    exact ⟨q*10^p,b,c,by omega,by rw [shift,D.small q d];omega⟩
  by_cases b : K≤2*10^p
  · exact one 2 b (by omega) (by decide)
  by_cases c : K≤3*10^p
  · exact one 3 c (by omega) (by decide)
  by_cases d : K≤4*10^p
  · exact one 4 d (by omega) (by decide)
  by_cases e : K≤6*10^p
  · exact one 6 e (by omega) (by decide)
  by_cases f : K≤9*10^p
  · exact one 9 f (by omega) (by decide)
  exact ⟨10^p*10,by omega,by omega,Nat.le_refl _,
    by rw [← Nat.pow_succ,show D.s (10^(p+1))=1 from D.powSum _];decide⟩

/-- The remaining coefficient is at most -3, so the existing
    coefficient -2 estimate suffices even at unbounded lengths. -/
private theorem excess {m p : Nat} (hp : 3≤ p) (lo : 10^p≤9*m) :
    ∃ W, D.Rev (-2) (9*(p+1)) W false ∧ 2*W+4*(9*(p+1)+1)+2<9*m := by
  by_cases small : p≤10
  · have : 1000≤10^p := D.pow_mono hp
    exact ⟨224,D.revMono medium (by omega) (by omega) (Nat.le_refl _),by omega⟩
  have grow : 300*p+600<10^p := Reverse.growth D p (by omega)
  by_cases mid : p≤110
  · exact ⟨1287,D.revMono upper (by omega) (by omega) (Nat.le_refl _),by omega⟩
  obtain ⟨_,W,rev,_,budget⟩ := longCeiling (9*(p+1)) (by omega)
  exact ⟨W,rev,by omega⟩

theorem control (m : Nat) (hm : 2≤ m) :
    ∃ V S, D.Rev (-12) (9*m) V false ∧ V<10^m ∧ (∀ x≤ V, D.s x≤ S) ∧
      V+2*S+1<2*(9*m+10) := by
  obtain ⟨a,b,c,d,e,f,g⟩ := shortChecks
  have two : 100≤10^m := D.pow_mono hm
  by_cases m3 : m≤3
  · exact constantCeiling a (by decide) (by omega) (by omega) (by omega)
  have four : 10000≤10^m := D.pow_mono (by omega : 4≤ m)
  by_cases m6 : m≤6
  · exact constantCeiling b (by decide) (by omega) (by omega) (by omega)
  by_cases m12 : m≤12
  · exact constantCeiling c (by decide) (by omega) (by omega) (by omega)
  by_cases m23 : m≤23
  · exact constantCeiling d (by decide) (by omega) (by omega) (by omega)
  by_cases m45 : m≤45
  · exact constantCeiling e (by decide) (by omega) (by omega) (by omega)
  by_cases m79 : m≤79
  · exact constantCeiling f (by decide) (by omega) (by omega) (by omega)
  by_cases m149 : m≤149
  · exact constantCeiling g (by decide) (by omega) (by omega) (by omega)
  obtain ⟨p,lo,hi⟩ := D.ilog (9*m) (by omega)
  change 10^p≤9*m at lo
  change 9*m<10^(p+1) at hi
  have hp : 3≤ p := by
    by_cases h : 3≤ p
    · exact h
    have : 10^(p+1)≤1000 := D.pow_mono (by omega : p+1≤3)
    omega
  obtain ⟨U,left,round,top,digit⟩ := pivot hp lo hi
  obtain ⟨W,rev,budget⟩ := excess hp lo
  have grow : 300*m+600<10^m := Reverse.growth D m (by omega)
  refine ⟨U+W,9*(p+1)+1,?_,by omega,fun x hx => shortSum (by omega),by omega⟩
  apply D.pivotRev (P:= U) (L:=9*(p+1)) (by omega)
  · intro x hx
    have : D.s x≤9*(p+1) := D.lowDigits (p+1) _ (Nat.lt_of_lt_of_le hx top)
    unfold ZeroCycle.Short.Radix.F
    omega
  exact D.revMono rev (by omega) (Nat.le_refl _) (Nat.le_refl _)

end Classification.Decimal.Early
end

-- Classification.Decimal.Early.Pair
section
namespace Classification.Decimal.Early
open Ascend

private theorem predSum {a : Nat} (ha : 0< a) (m : Nat) :
    D.s (a*10^m-1)= D.s (a-1)+9*m := by
  have pos : 0<10^m := D.pow_pos _
  have endp : D.s (10^m-1)=9*m := by
    have g : D.s (10^m-1-0)+D.s 0=9*m := D.complement m 0 pos
    simpa only [Nat.sub_zero,D.s_zero,Nat.add_zero] using g
  have e : (a-1)*10^m+10^m= a*10^m := by rw [← Nat.succ_mul,show (a-1).succ= a by omega]
  have digits : D.s ((a-1)*10^m+(10^m-1))= D.s (a-1)+D.s (10^m-1) :=
    D.prefixSum _ m _ (by change _<10^m;omega)
  rw [show a*10^m-1=(a-1)*10^m+(10^m-1) by omega,digits,endp]

/-- The leading quotient of t stays in the same decimal decade as a−1.
    Subtracting it from a−1 therefore requires no borrow. -/
private theorem clockDigits {a m t j : Nat} (ha : 0< a) (lt : a<20)
    (lo : a/10*10*10^m≤ t) (time : t+j+1= a*10^m) :
    D.s t+D.s j= D.s (a*10^m-1) := by
  let q := t/10^m
  let u := t%10^m
  have pos : 0<10^m := D.pow_pos _
  have left : a/10*10≤ q := (Nat.le_div_iff_mul_le pos).mpr lo
  have right : q< a := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  have low : u<10^m := Nat.mod_lt _ pos
  have mul : q*10^m+u= t := by unfold q u;rw [Nat.mul_comm,Nat.div_add_mod]
  have ext : (a-1-q)*10^m+q*10^m+10^m= a*10^m := by
    rw [← Nat.add_mul,← Nat.succ_mul,show (a-1-q+q).succ= a by omega]
  have split : j=(a-1-q)*10^m+(10^m-1-u) := by omega
  have d : D.s t= D.s q+D.s u := by
    rw [← mul];exact D.prefixSum q m u low
  have e : D.s j= D.s (a-1-q)+D.s (10^m-1-u) := by
    rw [split];exact D.prefixSum _ m _ (by change _<10^m;omega)
  have suffix : D.s (10^m-1-u)+D.s u=9*m := D.complement m u low
  have leading : D.s q+D.s (a-1-q)= D.s (a-1) := by
    rw [digit (by omega : q<100),digit (by omega : a-1-q<100),
      digit (by omega : a-1<100)]
    unfold sum;omega
  rw [d,e,predSum ha];omega

theorem pair {m a b i x : Nat} (hm : 3≤ m)
    (row : (a=3 ∧ b=10) ∨ (a=11 ∧ b=20) ∨ (a=14 ∧ b=30) ∨
      (a=1 ∧ b=10) ∨ (a=4 ∧ b=20))
    (lo : a/10*10*10^m≤ i) (hi : i≤ a*10^m) (top : b*10^m≤ x) :
    ∃ t y, t≤2 ∧ b*10^m≤ y ∧ Path 5 i x (a*10^m+t) y := by
  let C := a*10^m
  let B := b*10^m
  have ha : 0< a := by omega
  have hb : 0< b := by omega
  have pos : 0< B := Nat.mul_pos hb (D.pow_pos _)
  have db : 10^m ∣ B := Nat.dvd_mul_left _ b
  have room := Nat.le_of_dvd pos db
  have cSum : D.s C= D.s a := by
    have e : D.s (C+0)= D.s a+D.s 0 := D.prefixSum a m 0 (D.pow_pos _)
    simpa only [Nat.add_zero,D.s_zero] using e
  have budgets : D.s (C-1)≤9*m+4 ∧ D.s (C-1)+12≤ D.s (B-1)+5 ∧
      D.s C+9*m+10≤ D.s (B-1)+5 := by
    rw [cSum]
    unfold C B
    rw [predSum ha,predSum hb,digit (by omega : a-1<100),
      digit (by omega : b-1<100),digit (by omega : a<100)]
    unfold sum;omega
  obtain ⟨V,S,rev,size,dig,gain⟩ := control m (by omega)
  obtain ⟨f,cap⟩ := rev (-12) (by decide)
  suffices run : ∀ j t z, t+j= C → i≤ t → B≤ z+1+f j →
      ∃ l y, l≤2 ∧ B≤ y ∧ Path 5 t z (C+l) y from
    run (C-i) i x (by unfold C;omega) (Nat.le_refl _) (by unfold B;omega)
  intro j
  induction j with
  | zero =>
    intro t z eq _ low
    rw [Nat.add_zero] at eq
    subst t
    by_cases hit : B≤ z
    · exact ⟨0,z,by decide,hit,.refl _ _⟩
    have := (cap 0).2.1
    obtain ⟨k,y,hk,lim,high,path⟩ := twoSteps db pos budgets.2.2 size dig gain
      (by omega : B-1-z≤ V)
    rw [show B-1-(B-1-z)= z by omega] at path
    exact ⟨k-C,y,by omega,high,by rw [Nat.add_sub_of_le (by omega : C≤ k)];exact path⟩
  | succ j ih =>
    intro t z eq time low
    have clock : D.s t+D.s j= D.s (C-1) :=
      clockDigits ha (by omega) (Nat.le_trans lo time) (by unfold C at eq;omega)
    have next : B+D.s t≤ z+D.s z+5+1+f j := by
      by_cases reached : B≤ z
      · have := (cap j).1;omega
      let r := B-1-z
      have le : r≤ f (j+1) := by unfold r;omega
      have := (cap (j+1)).2.1
      have step := (cap j).2.2 r le (by intro h;cases h)
      unfold ZeroCycle.Short.Radix.F at step
      have e := leftDigits db pos (by omega : r<10^m)
      rw [show B-1-r= z by unfold r;omega] at e
      unfold r at *;omega
    have := (cap j).2.1
    let w := z+D.s z+5-D.s t
    have e : w+D.s t= z+D.s z+5 := by unfold w;omega
    obtain ⟨l,y,lim,high,path⟩ := ih (t+1) w (by omega) (by omega) (by omega)
    exact ⟨l,y,lim,high,.step e path⟩

end Classification.Decimal.Early
end

-- Classification.Decimal.Early.Hold
section
namespace Classification.Decimal.Early
open Ascend

private theorem boundaryDigits (t m : Nat) (ht : 0< t) :
    D.s (t*10^m-1)= D.s (t-1)+9*m := by
  have pos : 0<10^m := D.pow_pos _
  have split : D.s ((t-1)*10^m+(10^m-1))= D.s (t-1)+D.s (10^m-1) :=
    D.prefixSum (t-1) m _ (by change _<10^m;omega)
  have high : t*10^m=(t-1)*10^m+10^m := by
    rw [← Nat.succ_mul,show (t-1).succ= t by omega]
  have low : D.s (10^m-1-0)+D.s 0=9*m := D.complement m 0 pos
  rw [Nat.sub_zero,D.s_zero,Nat.add_zero] at low
  rw [show t*10^m-1=(t-1)*10^m+(10^m-1) by omega,split,low]

/-- In each row the left digit sum at the clock boundary exceeds
    that at the target by two. A deficit below the target therefore
    has reverse coefficient -3, covered by the bound for -2. -/
theorem hold {m a b i x : Nat} (hm : 3≤ m)
    (row : (a=10 ∧ b=17) ∨ (a=20 ∧ b=36) ∨ (a=10 ∧ b=26))
    (lo : a*10^m≤ i+7*10^m) (hi : i≤ a*10^m) (top : b*10^m≤ x) :
    ∃ y, (b-1)*10^m≤ y ∧ Path 5 i x (a*10^m) y := by
  obtain ⟨p,V,rev,_,_,_,budget⟩ := profile (by omega : 4≤ m+2)
  have size : V<10^m := by
    by_cases d : m=3
    · subst m;omega
    by_cases e : m=4
    · subst m;omega
    have g : 300*m+600<10^m := Reverse.growth D m (by omega)
    omega
  obtain ⟨f,ctl⟩ := ceilingOfRev (10^(m+1)) rev
  have pos : 0<10^m := D.pow_pos _
  have I : 0< a*10^m := Nat.mul_pos (by omega) pos
  have J : 10^m≤ b*10^m := Nat.le_mul_of_pos_left _ (by omega)
  have clockDiv : 10^(m+1) ∣ a*10^m := by
    rw [Nat.pow_succ',Nat.mul_comm 10,Nat.mul_comm a]
    exact Nat.mul_dvd_mul_left _ (by omega : 10 ∣ a)
  have weights : D.s (a-1)≤10 ∧ D.s (a-1)= D.s (b-1)+2 := by
    rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rw [digEq _ (by decide),digEq _ (by decide)] <;> decide
  suffices go : ∀ n t z, t+n= a*10^m → n≤10^(m+1) → b*10^m≤ z+1+f n →
      ∃ y, (b-1)*10^m≤ y ∧ Path 5 t z (a*10^m) y from
    go (a*10^m-i) i x (by omega) (by rw [Nat.pow_succ];omega) (by omega)
  intro n
  induction n with
  | zero =>
    intro t z e _ low
    rw [Nat.add_zero] at e;subst t
    have := ctl.bound 0 (Nat.zero_le _)
    exact ⟨z,by rw [Nat.sub_mul,Nat.one_mul];omega,.refl _ _⟩
  | succ n ih =>
    intro t z e small low
    have cap := ctl.bound n (by omega)
    have cost := leftDigits clockDiv I (show n<10^(m+1) from small)
    rw [show a*10^m-1-n= t by omega,boundaryDigits a m (by omega)] at cost
    have goal : b*10^m+D.s t≤ z+D.s z+5+1+f n := by
      by_cases reached : b*10^m≤ z
      · have := ctl.fall n small
        omega
      let r := b*10^m-1-z
      have := ctl.bound (n+1) small
      have d := leftDigits (Nat.dvd_mul_left (10^m) b) (by omega)
        (show r<10^m by unfold r;omega)
      rw [show b*10^m-1-r= z by unfold r;omega,boundaryDigits b m (by omega)] at d
      have := ctl.stay n small r (by unfold r;omega)
      unfold r at *;omega
    let y := z+D.s z+5-D.s t
    have step : y+D.s t= z+D.s z+5 := by unfold y;omega
    obtain ⟨v,h,g⟩ := ih (t+1) y (by omega) (by omega) (by omega)
    exact ⟨v,h,.step step g⟩

end Classification.Decimal.Early
end

-- Classification.Decimal.Early.SixLocal
section
namespace Classification.Decimal.Early
open Ascend

/-- Round a lower bound up to the given comparison phase. The prefixes
    C and 10C cancel modulo nine. -/
private def rounded (q i z : Nat) := z+(i+8*(z+5+q))%9

private def test : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,z => decide (1000≤ z)
  | n+1,i,q,z =>
    let v := rounded q i z
    decide (1000≤ z) || (decide (dig i≤ v+dig v+6) &&
      test n (i+1) (2*q%9) (v+dig v+6-dig i))

set_option maxHeartbeats 1500000 in
private theorem checked : ((List.range 3).all fun i =>
    [1,2,4,5,7,8].all fun q => test (102-i) i q 0)= true := by
  decide +kernel

/-- Below 1000 the map is monotone within each residue modulo nine,
    so the first candidate realizes the required lower bound. -/
private theorem sound {C n i x z : Nat} (align : 100 ∣ C) (time : i+n≤102) (low : z≤ x)
    (g : test n i (Envelope.phase 6 0 (C+i) (10*C+x)) z= true) :
    ∃ j y, j≤ C+102 ∧ 10*C+1000≤ y ∧ Path 6 (C+i) (10*C+x) j y := by
  induction n generalizing i x z with
  | zero =>
    rw [test,decide_eq_true_eq] at g
    exact ⟨_,_,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    by_cases top : 1000≤ x
    · exact ⟨_,_,by omega,by omega,.refl _ _⟩
    simp only [test,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨safe,more⟩ := g.resolve_left (by omega)
    let v := rounded (Envelope.phase 6 0 (C+i) (10*C+x)) i z
    have candidate : v≤ x ∧ v%9= x%9 := by unfold v rounded Envelope.phase;omega
    have same : D.EqD v x := by
      refine ⟨((v/9:Nat):Int)-((x/9:Nat):Int),?_⟩
      change (v:Int)= x+9*_
      omega
    have lower : v+D.s v≤ x+D.s x := D.monotone same candidate.1 (by change x<1000;omega)
    rw [digEq v (by omega)] at lower
    have div : 10^3 ∣ 10*C := Nat.mul_dvd_mul_left 10 align
    have position := Speed.prefixDigits div (show x<10^3 by omega)
    rw [Speed.tenShift] at position
    -- Subadditivity also covers a carry into the prefix at 100 or 101.
    have clock := D.subadd C i
    rw [digEq i (by omega)] at clock
    let y := x+D.s (10*C+x)+6-D.s (C+i)
    change dig i≤ v+dig v+6 at safe
    have eq : 10*C+y+D.s (C+i)=10*C+x+D.s (10*C+x)+6 := by unfold y;omega
    have bound : v+dig v+6-dig i≤ y := by unfold y;omega
    have next : Envelope.phase 6 0 (C+(i+1)) (10*C+y)=
        2*Envelope.phase 6 0 (C+i) (10*C+x)%9 := by
      have := residue (10*C+x)
      have := residue (C+i)
      unfold Envelope.phase;omega
    rw [← next] at more
    obtain ⟨j,w,lim,high,p⟩ := ih (by omega) bound more
    exact ⟨j,w,lim,high,.step eq p⟩

theorem localSix {C i x : Nat} (align : 100 ∣ C) (time : i≤2)
    (ph : allowed 6 (C+i) (10*C+x)= true) :
    ∃ j y, j≤ C+102 ∧ 10*C+1000≤ y ∧ Path 6 (C+i) (10*C+x) j y := by
  have g := checked
  simp only [List.all_eq_true,List.mem_range] at g
  have tag : Envelope.Tagged 6 0 (C+i) (10*C+x) := by
    unfold Envelope.Tagged Envelope.phase
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)]
    exact of_decide_eq_true ph
  exact sound align (by omega : i+(102-i)≤102) (Nat.zero_le x)
    (g i (by omega) _ (Envelope.phases tag))

end Classification.Decimal.Early
end

-- Classification.Decimal.Early.Six
section
namespace Classification.Decimal.Early
open Ascend

def Recover := ∀ {m c C B i x : Nat},
  2≤ m → 10^m ∣ C → 10^m ∣ B → 0< B →
  D.s (C-1)+12≤ D.s (B-1)+c → D.s C+9*m+10≤ D.s (B-1)+c →
  i< C → C≤ i+10^m → B≤ x → D.s (C-1)≤ D.s x+c+9*m →
  ∃ j y, i< j ∧ j≤ C+2 ∧ B≤ y ∧ Path c i x j y

variable {i x C T : Nat}

/-- Replace an attained target by the boundary selected by the highest
    differing digit of the clock and the position divided by ten. -/
private theorem waitSix (recov : Recover) (align : 100 ∣ C)
    (early : i< C) (top : 10*C≤ x) :
    ∃ B j y, 100 ∣ B ∧ 10*B≤ x ∧ i< j ∧ j≤ B+2 ∧ 10*B≤ y ∧ Path 6 i x j y := by
  obtain ⟨m,hm,B,t,div,drop,eq,lt,high,digit⟩ :=
    chooseBoundary align early (by omega : C≤ x/10)
  have bd : 100 ∣ B := Nat.dvd_trans (Nat.pow_dvd_pow 10 hm) div
  have b : D.s (10*B-1)= D.s (B-1)+9 := by
    rw [show 10*B-1=10*(B-1)+9 by omega]
    exact D.digit _ _ (by decide)
  have d : D.s x= D.s (x/10)+x%10 := D.s_div _
  obtain ⟨j,y,prog,lim,hit,p⟩ :=
    recov (c:=6) (i:= i) (x:= x) hm div (Nat.dvd_mul_left_of_dvd div 10)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨B,j,y,bd,by omega,prog,lim,hit,p⟩

/-- When a target is reached at its clock or within the next two
    steps, use the local 100-row comparison unless the next target
    has already been reached. Every branch advances the clock. -/
private theorem stepSix (recov : Recover) (align : 100 ∣ C) (time : i≤ C+2)
    (top : 10*C≤ x) (ph : allowed 6 i x= true) :
    ∃ B j y, 100 ∣ B ∧ (10*B≤ x ∨ B= C+100) ∧
      i< j ∧ j≤ B+2 ∧ 10*B≤ y ∧ Path 6 i x j y := by
  have wait {A : Nat} (div : 100 ∣ A) (early : i< A) (high : 10*A≤ x) :
      ∃ B j y, 100 ∣ B ∧ (10*B≤ x ∨ B= C+100) ∧
        i< j ∧ j≤ B+2 ∧ 10*B≤ y ∧ Path 6 i x j y := by
    obtain ⟨B,j,y,bd,low,g⟩ := waitSix recov div early high
    exact ⟨B,j,y,bd,.inl low,g⟩
  by_cases early : i< C
  · exact wait align early top
  have bd := Nat.dvd_add align (Nat.dvd_refl 100)
  by_cases high : 10*(C+100)≤ x
  · exact wait bd (by omega) high
  have start : C+(i-C)= i := by omega
  have height : 10*C+(x-10*C)= x := Nat.add_sub_of_le top
  obtain ⟨j,y,lim,hit,p⟩ := localSix (x:= x-10*C) align (by omega : i-C≤2)
    (by rw [start,height];exact ph)
  rw [start,height] at p
  exact ⟨C+100,j,y,bd,.inr rfl,p.strict (by omega),by omega,by omega,p⟩

private theorem reachSix {C i x : Nat} (recov : Recover) (tot : 100 ∣ T)
    (align : 100 ∣ C) (le : C≤ T) (time : i≤ C+2)
    (top : 10*C≤ x) (ph : allowed 6 i x= true) :
    ∃ j y, j≤ T+2 ∧ 10*T≤ y ∧ Path 6 i x j y := by
  by_cases hit : 10*T≤ x
  · exact ⟨i,x,by omega,hit,.refl _ _⟩
  obtain ⟨B,j,y,div,low,prog,lim,high,p⟩ := stepSix recov align time top ph
  have bound : B≤ T := by
    obtain ⟨a,e⟩ := align
    obtain ⟨b,f⟩ := tot
    omega
  obtain ⟨k,z,t,h,q⟩ := reachSix recov tot div bound lim high (p.phase ph)
  exact ⟨k,z,t,h,p.trans q⟩
termination_by T+2-i
decreasing_by omega

theorem six {i x T : Nat} (recov : Recover) (align : 100 ∣ T) (pos : 0< T)
    (time : i≤2) (ph : allowed 6 i x= true) :
    ∃ j y, j≤ T+2 ∧ 10*T≤ y ∧ Path 6 i x j y :=
  reachSix recov align (Nat.dvd_zero _) (Nat.le_of_lt pos) time (Nat.zero_le _) ph

end Classification.Decimal.Early
end

-- Classification.Decimal.Early.Sprint
section
namespace Classification.Decimal.Early
open Ascend

private theorem separate {m b N z : Nat}
    (prefixOK : ∀ q< N, D.s (b+q)= D.s b+D.s q) (lt : z< N*10^m) :
    D.s (b*10^m+z)= D.s (b*10^m)+D.s z := by
  let q := z/10^m
  let r := z%10^m
  have pos : 0<10^m := D.pow_pos _
  have hi : q< N := (Nat.div_lt_iff_lt_mul pos).mpr lt
  have low : r<10^m := Nat.mod_lt _ pos
  have eq : q*10^m+r= z := by unfold q r;rw [Nat.mul_comm,Nat.div_add_mod]
  have a : D.s ((b+q)*10^m+r)= D.s (b+q)+D.s r := D.prefixSum _ m r low
  have d : D.s (q*10^m+r)= D.s q+D.s r := D.prefixSum _ m r low
  have f : D.s (b*10^m+0)= D.s b+D.s 0 := D.prefixSum _ m _ pos
  rw [Nat.add_zero,D.s_zero,Nat.add_zero] at f
  rw [Nat.add_mul,Nat.add_assoc,eq,prefixOK q hi] at a
  rw [eq] at d
  rw [a,f,d,Nat.add_assoc]

/-- Translate the clock and position through prefixes whose digit
    sums differ by one. Each row stops before a prefix carry. -/
theorem sprint {m a b N t x : Nat} (hm : 3≤ m)
    (row : (a=10 ∧ b=11 ∧ N=9) ∨ (a=20 ∧ b=30 ∧ N=70) ∨
      (a=10 ∧ b=20 ∧ N=80) ∨ (a=0 ∧ b=1 ∧ N=9))
    (time : t≤2) (top : b*10^m≤ x) (ph : allowed 5 (a*10^m+t) x= true) :
    ∃ j y, j≤ a*10^m+N*10^(m-1)+2 ∧ (b+N)*10^m≤ y ∧ Path 5 (a*10^m+t) x j y := by
  have side : 0< N ∧ N≤80 ∧ a<100 ∧ b<100 ∧ b+N≤100 := by omega
  have clock (q : Nat) (l : q<10) : D.s (a+q)= D.s a+D.s q := by
    rw [digit (by omega),digit (by omega),digit (by omega)]
    unfold sum;omega
  have space (q : Nat) (l : q< N) : D.s (b+q)= D.s b+D.s q := by
    rw [digit (by omega),digit (by omega),digit (by omega)]
    unfold sum;omega
  have gap : D.s b= D.s a+1 := by
    rw [digit (by omega),digit (by omega)]
    unfold sum;omega
  have digitBlock (q : Nat) : D.s (q*10^m)= D.s q := by
    have eq : D.s (q*10^m+0)= D.s q+D.s 0 := D.prefixSum _ _ _ (D.pow_pos _)
    simpa only [Nat.add_zero,D.s_zero] using eq
  have price : 6+D.s (a*10^m)=5+D.s (b*10^m) := by
    rw [digitBlock,digitBlock,gap];omega
  have tag : allowed 6 t (x-b*10^m)= true := by
    have := residue (a*10^m)
    have := residue (b*10^m)
    unfold allowed at ph ⊢
    rw [decide_eq_true_eq] at ph ⊢
    omega
  have div : 100 ∣ N*10^(m-1) :=
    Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 10 (by omega : 2≤ m-1)) N
  have big : 100≤10^(m-1) := D.pow_mono (by omega : 2≤ m-1)
  have pos : 0< N*10^(m-1) := Nat.mul_pos side.1 (by omega)
  have recov : Recover := by intro m c C B i x;exact recover control
  obtain ⟨j,y,lim,topY,p⟩ := six recov div pos time tag
  have scale : 10^m=10*10^(m-1) := by
    rw [← Nat.pow_succ',show (m-1).succ= m by omega]
  have upper := Nat.mul_le_mul_right (10^(m-1)) side.2.1
  have room : N*10^(m-1)+2≤10*10^m := by omega
  have high : N*10^m≤ y := by rw [scale,Nat.mul_left_comm];exact topY
  obtain ⟨k,z,l,h,q⟩ := Speed.translate price
    (fun _ lt => separate clock (Nat.lt_of_lt_of_le lt room)) (fun _ => separate space)
    p lim high
  rw [Nat.add_sub_of_le top] at q
  rw [Nat.add_mul]
  exact ⟨k,z,by omega,h,q⟩

private theorem nearPower {m x : Nat} (hm : 64≤ m) (low : 10^m≤ x+11*(m+2)) :
    ∃ t z, t≤2 ∧ 10^m≤ z ∧ Path 5 0 x t z := by
  have gain (v : Nat) (lo : 10^m≤ v+11*(m+2)) (hi : v<10^m) : 8*m≤ D.s v := by
    let r := 10^m-1-v
    have small : r≤81*m := by unfold r;omega
    have a : D.s (10^m-1-r)+D.s r=9*m := D.complement m r (by change r<10^m;unfold r;omega)
    rw [show 10^m-1-r= v by unfold r;omega] at a
    have := Speed.shortDigits hm small
    omega
  by_cases top : 10^m≤ x
  · exact ⟨0,x,by decide,top,.refl _ _⟩
  have := gain x low (by omega)
  let v := x+D.s x+5
  have one : v+D.s 0= x+D.s x+5 := by rw [D.s_zero,Nat.add_zero]
  by_cases hit : 10^m≤ v
  · exact ⟨1,v,by decide,hit,.step one (.refl _ _)⟩
  have := gain v (by omega) (by omega)
  exact ⟨2,v+D.s v+4,by decide,by omega,.step one
    (.step (by rw [show D.s (0+1)=1 from D.small 1 (by decide)]) (.refl _ _))⟩

theorem climb {m x : Nat} (hm : 64≤ m) (low : 10^m≤ x+11*(m+2)) (ph : allowed 5 0 x= true) :
    ∃ j y, j≤10^m ∧ 10*10^m≤ y ∧ Path 5 0 x j y := by
  obtain ⟨t,z,time,top,p⟩ := nearPower hm low
  obtain ⟨j,y,lim,high,q⟩ := sprint (a:=0) (b:=1) (N:=9) (x:= z)
    (by omega : 3≤ m) (by decide) time (by rw [Nat.one_mul];exact top)
    (by rw [Nat.zero_mul,Nat.zero_add];exact p.phase ph)
  rw [Nat.zero_mul,Nat.zero_add] at lim q
  have big : 100≤10^(m-1) := D.pow_mono (by omega : 2≤ m-1)
  have scale : 10^m=10*10^(m-1) := by
    rw [← Nat.pow_succ',show (m-1).succ= m by omega]
  exact ⟨j,y,by omega,high,p.trans q⟩

end Classification.Decimal.Early
end

-- Classification.Decimal.Early.Translate
section
namespace Classification.Decimal.Early
open Ascend

def Fast (m : Nat) := ∀ {i x : Nat}, i≤2 → allowed 5 i x= true →
  ∃ j y, j≤3*10^(m-1) ∧ 10^m≤ y ∧ Path 5 i x j y

private theorem blockSum (a m : Nat) : D.s (a*10^m)= D.s a := by
  have h : D.s (a*10^m+0)= D.s a+D.s 0 := D.prefixSum a m _ (D.pow_pos _)
  simpa only [Nat.add_zero,D.s_zero] using h

/-- The prefix may increase up to the end of its decade without a carry. -/
private theorem appendDigits {a m n : Nat} (small : a<90) (lim : a%10+n≤10)
    (z : Nat) (lt : z< n*10^m) : D.s (a*10^m+z)= D.s (a*10^m)+D.s z := by
  let q := z/10^m
  have hi : q< n := (Nat.div_lt_iff_lt_mul (D.pow_pos m)).mpr lt
  have add (r : Nat) (hr : r< n) : D.s (a+r)= D.s a+D.s r := by
    rw [digit (by omega),digit (by omega),digit (by omega)]
    unfold sum;omega
  have g : D.s ((a+q)*10^m+z%10^m)= D.s (a+q)+D.s (z%10^m) :=
    D.prefixSum _ m _ (Nat.mod_lt _ (D.pow_pos m))
  rw [Nat.add_mul,Nat.add_assoc,Nat.mul_comm q,Nat.div_add_mod,add q hi] at g
  have h : D.s z= D.s q+D.s (z%10^m) := D.splitDigit z m
  rw [g,blockSum,h,Nat.add_assoc]

private theorem transfer {m a b i x c T E : Nat} (hm : 3≤ m)
    (row : (a=3 ∧ b=10) ∨ (a=11 ∧ b=20) ∨ (a=14 ∧ b=30) ∨
      (a=1 ∧ b=10) ∨ (a=4 ∧ b=20))
    (lo : a/10*10*10^m≤ i) (hi : i≤ a*10^m) (top : b*10^m≤ x) (ph : allowed 5 i x= true)
    (clock : a%10+T≤10) (space : b%10+E≤10) (price : c+D.s a=5+D.s b)
    (localPath : ∀ t v, t≤2 → allowed c t v= true →
      ∃ j y, j≤ T*10^m ∧ E*10^m≤ y ∧ Path c t v j y) :
    ∃ j y, a*10^m≤ j ∧ j≤(a+T)*10^m ∧ (b+E)*10^m≤ y ∧ Path 5 i x j y := by
  obtain ⟨t,v,time,high,p⟩ := pair hm row lo hi top
  have eq : c+D.s (a*10^m)=5+D.s (b*10^m) := by rw [blockSum,blockSum,price]
  have tag : allowed c t (v-b*10^m)= true := by
    have g := p.phase ph
    have := residue (a*10^m)
    have := residue (b*10^m)
    unfold allowed at g ⊢
    rw [decide_eq_true_eq] at g ⊢
    omega
  obtain ⟨j,y,lim,up,q⟩ := localPath t _ time tag
  obtain ⟨l,z,bound,hit,r⟩ := Speed.translate eq
    (appendDigits (by omega) clock) (appendDigits (by omega) space) q lim up
  rw [Nat.add_sub_of_le high] at r
  have := r.order
  rw [Nat.add_mul,Nat.add_mul]
  exact ⟨l,z,by omega,bound,hit,p.trans r⟩

theorem goThree {m a b i x : Nat} (hm : 3≤ m)
    (row : (a=3 ∧ b=10) ∨ (a=14 ∧ b=30) ∨ (a=4 ∧ b=20))
    (lo : a/10*10*10^m≤ i) (hi : i≤ a*10^m) (top : b*10^m≤ x) (ph : allowed 5 i x= true) :
    ∃ j y, a*10^m≤ j ∧ j≤(a+(10-a%10))*10^m ∧ (b+(10-a%10))*10^m≤ y ∧
      Path 5 i x j y := by
  apply transfer (c:=3) hm (by omega) lo hi top ph (by omega) (by omega)
  · rw [digit (by omega),digit (by omega)]
    unfold sum;omega
  intro t v time tag
  have div : 100 ∣ (10-a%10)*10^m :=
    Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 10 (by omega : 2≤ m)) _
  exact alignedLower (by decide) div (Nat.mul_pos (by omega) (D.pow_pos _)) time tag
    (fun _ => .inl (by decide))

theorem goFive {m a b i x : Nat} (hm : 3≤ m) (fast : Fast (m+1))
    (row : (a=11 ∧ b=20) ∨ (a=1 ∧ b=10))
    (lo : a/10*10*10^m≤ i) (hi : i≤ a*10^m) (top : b*10^m≤ x) (ph : allowed 5 i x= true) :
    ∃ j y, a*10^m≤ j ∧ j≤(a+3)*10^m ∧ (b+10)*10^m≤ y ∧ Path 5 i x j y := by
  apply transfer (c:=5) hm (by omega) lo hi top ph (by omega) (by omega)
  · rw [digit (by omega),digit (by omega)]
    unfold sum;omega
  intro t v time tag
  rw [← Nat.pow_succ']
  exact fast time tag

end Classification.Decimal.Early
end

-- Classification.Decimal.Early.Physical
section
namespace Classification.Decimal.Early
open Ascend GateBound Clock

def Jump (m : Nat) := ∀ {x : Nat}, 10^m≤ x+11*(m+2) → allowed 5 0 x= true →
  ∃ j y, j≤20*10^m ∧ 90*10^m≤ y ∧ Path 5 0 x j y

/-- Adding a power below the next carry increases the digit sum by one. -/
private theorem addPower {n v : Nat} (lt : v<9*10^n) :
    D.s (10^n+v)= D.s (10^n)+D.s v := by
  have q : v/10^n<9 := (Nat.div_lt_iff_lt_mul (D.pow_pos n)).mpr lt
  have split : D.s v= D.s (v/10^n)+D.s (v%10^n) := D.splitDigit v n
  have f : D.s ((1+v/10^n)*10^n+v%10^n)= D.s (1+v/10^n)+D.s (v%10^n) :=
    D.prefixSum _ n _ (Nat.mod_lt _ (D.pow_pos n))
  rw [Nat.add_mul,Nat.one_mul,Nat.add_assoc,Nat.mul_comm (v/10^n),Nat.div_add_mod,
    D.small (1+v/10^n) (by change _<10;omega)] at f
  rw [f,split,D.small (v/10^n) (by change _<10;omega),show D.s (10^n)=1 from D.powSum n,
    Nat.add_assoc]

/-- Translate both coordinates by Q, stopping at the first output
    at least P. The corresponding repeat occurs on a row in [Q,3Q). -/
theorem highDip {m u r : Nat} {w : Int} (hm : 64≤ m) (s : Scene (m+2) 3 u)
    (jump : Jump m) (p : Run D (m+2) 5 u (10^(m+1)) r w)
    (high : ((10^(m+1)+10^m:Nat):Int)≤ w+((11*(m+2):Nat):Int)) : Dip (m+2) u := by
  let Q := 10^(m+1)
  have scale : Q=10*10^m := Nat.pow_succ'
  have endScale : 10^(m+2)=10*Q := Nat.pow_succ'
  have grow : 300*m+600<10^m := Reverse.growth D _ (by omega)
  change ((Q+10^m:Nat):Int)≤ w+((11*(m+2):Nat):Int) at high
  let x := w.toNat-Q
  have eq : Q+x= w.toNat := by unfold x;omega
  have tag := runTag s p (by omega)
  have ph : allowed 5 0 x= true := by
    change Envelope.Tagged 5 0 Q w.toNat at tag
    unfold Envelope.Tagged Envelope.phase at tag
    unfold allowed
    rw [decide_eq_true_eq];omega
  obtain ⟨j,y,lim,top,path⟩ := jump (by omega : 10^m≤ x+11*(m+2)) ph
  have clock (t : Nat) (lt : t<20*10^m) : D.s (Q+t)= D.s Q+D.s t :=
    addPower (by change t<9*Q;omega)
  have pos (v : Nat) (lt : v<90*10^m) : D.s (Q+v)= D.s Q+D.s v :=
    addPower (by change v<9*Q;omega)
  obtain ⟨l,z,time,hit,q⟩ := Speed.translate (show 5+D.s Q=5+D.s Q from rfl)
    clock pos path lim top
  rw [Nat.add_zero,eq] at q
  have run : Run D (m+2) 5 u Q r w.toNat := by
    rw [Int.toNat_of_nonneg (by omega : 0≤ w)];exact p
  obtain ⟨k,v,lt,highV,prefixPath,repeatAt⟩ := GateBound.truncate s run q (by omega) (by omega)
  have b : w<((10^(m+2):Nat):Int) := runHigh D (fits D s.setup) p
  have order := prefixPath.strict (by omega)
  exact dipOfRepeat s (by change Q≤ k;omega) (by change k<3*Q;omega) repeatAt

end Classification.Decimal.Early
end

-- Classification.Decimal.Early.Induction
section
namespace Classification.Decimal.Early
open Ascend

theorem promote {m : Nat} (hm : 3≤ m) (fast : Fast (m+1)) : Fast (m+2) := by
  intro i x hi ph
  have big : 100≤10^(m-1) := D.pow_mono (by omega : 2≤ m-1)
  have pow : 10^m=10*10^(m-1) := by rw [← Nat.pow_succ',show (m-1).succ= m by omega]
  obtain ⟨t,z,hz,top,p⟩ := fast hi ph
  rw [Nat.add_sub_cancel] at hz
  rw [Nat.pow_succ'] at top
  obtain ⟨u,v,lo,lim,high,q⟩ := goThree (a:=3) (b:=10) hm (by decide)
    (by omega) hz top (p.phase ph)
  obtain ⟨w,hw,r⟩ := hold (a:=10) (b:=17) hm (by decide) (by omega) lim high
  have first := p.trans (q.trans r)
  obtain ⟨j,y,time,up,f⟩ := sprint (a:=10) (b:=11) (N:=9) (t:=0) (x:= w) hm
    (by decide) (by decide) (by omega) (first.phase ph)
  have next := first.trans f
  have := f.order
  obtain ⟨k,l,start,stop,bound,g⟩ := goFive (a:=11) (b:=20) hm fast (by decide)
    (by omega) (by omega) up (next.phase ph)
  have middle := next.trans g
  obtain ⟨a,b,beginAt,endAt,head,h⟩ := goThree (a:=14) (b:=30) hm (by decide)
    (by omega) stop bound (middle.phase ph)
  obtain ⟨d,hd,s⟩ := hold (a:=20) (b:=36) hm (by decide) (by omega) endAt head
  have finish := middle.trans (h.trans s)
  obtain ⟨t',z',ht',hz',last⟩ := sprint (a:=20) (b:=30) (N:=70) (t:=0) (x:= d) hm
    (by decide) (by decide) (by omega) (finish.phase ph)
  rw [show m+2-1= m+1 by omega,show 10^(m+2)=100*10^m by rw [Nat.pow_add,Nat.mul_comm],Nat.pow_succ']
  exact ⟨t',z',by omega,by omega,finish.trans last⟩

theorem fast {h : Nat} (hh : 4≤ h) : Fast h := by
  induction h with
  | zero => omega
  | succ n ih =>
    by_cases eq : n=3
    · subst n;exact fun t p => base t p
    have b := promote (by omega : 3≤ n-1)
    rw [Nat.sub_add_cancel (by omega : 1≤ n),show n-1+2= n+1 by omega] at b
    exact b (ih (by omega))

theorem jump {m : Nat} (hm : 64≤ m) : Jump m := by
  intro x low ph
  have big : 100≤10^(m-1) := D.pow_mono (by omega : 2≤ m-1)
  have pow : 10^m=10*10^(m-1) := by rw [← Nat.pow_succ',show (m-1).succ= m by omega]
  have large : 3≤ m := by omega
  obtain ⟨i,z,time,top,p⟩ := climb hm low ph
  obtain ⟨j,v,lo,hi,up,q⟩ := goFive (a:=1) (b:=10) large (fast (by omega))
    (by decide) (by omega) (by omega) top (p.phase ph)
  have path := p.trans q
  obtain ⟨k,w,start,stop,high,r⟩ := goThree (a:=4) (b:=20) large (by decide)
    (by omega) hi up (path.phase ph)
  obtain ⟨b,hb,g⟩ := hold (a:=10) (b:=26) large (by decide) (by omega) stop high
  have first := path.trans (r.trans g)
  obtain ⟨u,y,lim,hit,last⟩ := sprint (a:=10) (b:=20) (N:=80) (t:=0) (x:= b) large
    (by decide) (by decide) (by omega) (first.phase ph)
  exact ⟨u,y,by omega,by omega,first.trans last⟩

end Classification.Decimal.Early
end

-- Classification.Decimal.Units
section
namespace Classification.Decimal
open GateBound

theorem dip : FifthDip := by
  obtain ⟨L,b⟩ := Lag.splitAtQ
  refine ⟨L+100,?_⟩
  intro h hh u s
  obtain ⟨n,rfl⟩ : ∃ n, h= n+3 := ⟨h-3,by omega⟩
  have lt : Lag.Q n<10^(n+3) := by
    rw [Lag.eqQ];exact D.powStrict (by omega : n+2< n+3)
  obtain ⟨r,_,w,p⟩ := Clock.visit D s.setup lt
  have split := b n (by omega) s p
  rw [Lag.eqQ] at p
  rcases split with low|high
  · rw [Lag.eqQ] at low
    have pos : 0<10^(n+2) := D.pow_pos _
    refine ⟨10^(n+2),r,w,p,?_,?_,?_⟩
    all_goals rw [show n+3-1= n+2 by omega]
    · omega
    rw [show n+3-4= n-1 by omega];exact low
  apply Early.highDip (m:= n+1) (by omega) s (Early.jump (by omega)) p
  rw [show 10^(n+1+1)+10^(n+1)= Lag.J n by
    rw [Lag.J,Nat.pow_succ',Nat.pow_succ'];omega]
  exact high


theorem allMarks : ToMarks :=
  marksOfEntries (entryLaw (firstTwoOfWindow (windowOfDip dip)))

end Classification.Decimal
end

/-!
Seven scales for the digit-sum conjecture in OEIS A065075. The normalization
refines W. Cho's terminal calculation in Exactly three digital rivers in base
ten, §8, by using a variable third switch and a movable carry.
-/
namespace RiverBand

structure Row where
  w : Nat
  p : Nat
  q : Nat
  j : Nat
  i : Nat
  z : Nat
  t : Nat

def row (k : Fin 7) : Row :=
  match k.val with
  | 0 => ⟨45,11,38,22,926,3984,5⟩
  | 1 => ⟨64,12,41,22,977,5003,5⟩
  | 2 => ⟨92,31,44,834,695,4992,5⟩
  | 3 => ⟨131,16,35,32,1259,5106,6⟩
  | 4 => ⟨187,18,41,39,818,2983,6⟩
  | 5 => ⟨265,15,41,29,2654,4006,6⟩
  | _ => ⟨372,14,47,16,1379,5998,6⟩

def Row.W (r : Row) (l : Nat) := r.w * 10^l
def Row.L (r : Row) (l : Nat) := 10^(r.t+l)
def Row.d (r : Row) (l : Nat) := 2*r.W l+r.p-r.q
def Row.S (r : Row) (l : Nat) := r.W l-r.p-7
def Row.U (r : Row) (l : Nat) := (r.i*r.w)*10^l+r.z
def Row.K (r : Row) := 378+9*r.j

theorem bounds : ∀ k : Fin 7,
    45 ≤ (row k).w ∧ (row k).w ≤ 372 ∧ (row k).p ≤ 31 ∧
    (row k).q ≤ 47 ∧ 5 ≤ (row k).t ∧ (row k).t ≤ 6 ∧
    (row k).i*(row k).w < 10^(row k).t ∧ (row k).z < 10000 ∧
    (row k).w % 9 = ((row k).p+7)%9 ∧
    (2*(row k).w+(row k).p)%9 = (row k).q%9 := by decide +kernel

private theorem pow_grows (n : Nat) : n < 10^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

private theorem dec_level (l a m : Nat)
    (hi : 205*45*10^(l+a) > 100*m) (lo : 205*45*10^l ≤ 100*m) :
    ∃ b, l ≤ b ∧ 205*45*10^b ≤ 100*m ∧ 100*m ≤ 205*450*10^b := by
  induction a generalizing l with
  | zero => rw [Nat.add_zero] at hi; omega
  | succ a ih =>
    by_cases h : 205*45*10^(l+1) ≤ 100*m
    · rw [show l+a.succ = (l+1)+a by omega] at hi
      obtain ⟨b,hb,hs⟩ := ih (l+1) hi h
      exact ⟨b,by omega,hs⟩
    · rw [Nat.pow_succ] at h
      exact ⟨l,by omega⟩

def InBand (r : Row) (l m : Nat) :=
  205*r.W l ≤ 100*m ∧ 100*m ≤ 298*r.W l

theorem cover (m : Nat) (hm : 922500 ≤ m) :
    ∃ l, 4 ≤ l ∧ ∃ k : Fin 7, InBand (row k) l m := by
  obtain ⟨l,hl,lo,hi⟩ := dec_level 4 (100*m) m
    (by have := pow_grows (4+100*m); omega) (by norm_num; omega)
  refine ⟨l,hl,?_⟩
  by_cases h : 100*m ≤ 298*45*10^l
  · refine ⟨0,?_⟩
    change 205*(45*10^l) ≤ 100*m ∧ 100*m ≤ 298*(45*10^l)
    omega
  by_cases h : 100*m ≤ 298*64*10^l
  · refine ⟨1,?_⟩
    change 205*(64*10^l) ≤ 100*m ∧ 100*m ≤ 298*(64*10^l)
    omega
  by_cases h : 100*m ≤ 298*92*10^l
  · refine ⟨2,?_⟩
    change 205*(92*10^l) ≤ 100*m ∧ 100*m ≤ 298*(92*10^l)
    omega
  by_cases h : 100*m ≤ 298*131*10^l
  · refine ⟨3,?_⟩
    change 205*(131*10^l) ≤ 100*m ∧ 100*m ≤ 298*(131*10^l)
    omega
  by_cases h : 100*m ≤ 298*187*10^l
  · refine ⟨4,?_⟩
    change 205*(187*10^l) ≤ 100*m ∧ 100*m ≤ 298*(187*10^l)
    omega
  by_cases h : 100*m ≤ 298*265*10^l
  · refine ⟨5,?_⟩
    change 205*(265*10^l) ≤ 100*m ∧ 100*m ≤ 298*(265*10^l)
    omega
  refine ⟨6,?_⟩
  change 205*(372*10^l) ≤ 100*m ∧ 100*m ≤ 298*(372*10^l)
  omega

theorem power_min (l : Nat) (hl : 4 ≤ l) : 10000 ≤ 10^l :=
  Nat.pow_le_pow_right (by decide : 0 < 10) hl

theorem power_linear (l t : Nat) (hl : 4 ≤ l) :
    10000*(t+l) ≤ (t+4)*10^l := by
  induction l,hl using Nat.le_induction with
  | base => rw [Nat.mul_comm 10000]; exact Nat.le_refl _
  | succ l hl ih =>
    have h := Nat.mul_le_mul_right (10^l) (show 1 ≤ t+4 by omega)
    have := power_min l hl
    rw [Nat.pow_succ,← Nat.mul_assoc]
    omega

theorem pow9 (n : Nat) : 10^n % 9 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

theorem dims (k : Fin 7) (l : Nat) (hl : 4 ≤ l) :
    let r := row k
    450000 ≤ r.W l ∧ 9*(r.t+l)+100 ≤ r.W l/100 ∧ 4*r.W l < r.L l ∧
    r.U l < r.L l ∧ 9 ∣ r.S l ∧ 9 ∣ r.d l ∧ r.S l+7+r.p=r.W l ∧
    r.d l+r.q = 2*r.W l+r.p ∧ 18 ≤ r.d l := by
  dsimp only
  obtain ⟨w0,w1,hp,hq,t0,t1,hi,hz,hm,hd⟩ := bounds k
  have p0 := power_min l hl
  have h0 : 45 * 10^l ≤ (row k).W l := Nat.mul_le_mul_right _ w0
  have h1 := power_linear l (row k).t hl
  have h2 := Nat.mul_le_mul_right (10^l) (show (row k).t+4 ≤ 10 by omega)
  have h3 : 4*(row k).w < 10^(row k).t := by
    have q := Nat.pow_le_pow_right (by decide : 0<10) t0
    norm_num at q
    omega
  have h4 : 4*(row k).W l < (row k).L l := by
    rw [Row.W,Row.L,Nat.pow_add,← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right h3 (by omega)
  have h5 : (row k).U l < (row k).L l := by
    rw [Row.U,Row.L,Nat.pow_add]
    have q := Nat.mul_le_mul_right (10^l) hi
    rw [Nat.succ_mul] at q
    omega
  have hw : (row k).W l % 9 = (row k).w % 9 := by
    rw [Row.W,Nat.mul_mod,pow9,Nat.mul_one,Nat.mod_mod]
  simp only [Row.S,Row.d,Nat.dvd_iff_mod_eq_zero]
  omega

end RiverBand

namespace RiverBand

private def hints (k : Fin 7) : List (Nat × Nat) :=
  match k.val with
  | 0 => [(3,1913),(1,432),(6,4135),(2,1172),(11,7839),(7,4876)]
  | 1 => [(4,1757),(3,1236),(18,9049),(7,3320),(1,195),(5,2278)]
  | 2 => [(4,1217),(2,492),(5,1579),(8,2666),(3,855),(1,130)]
  | 3 => [(10,25025),(1,2124),(2,4669),(4,9758),(6,14847),(8,19936)]
  | 4 => [(4,6857),(6,10422),(8,13987),(10,17552),(1,1509),(2,3292)]
  | 5 => [(2,1631),(4,4146),(1,373),(3,2888),(11,12951),(5,5404)]
  | _ => [(13,11189),(2,1332),(14,12085),(3,2228),(15,12981),(1,436)]

/-- The last index before the carry is N. The two inequalities trap its location
at every decimal scale. The last test selects the target unit modulo nine. -/
private def Hint (r : Row) (a : Nat) (x : Nat × Nat) : Prop :=
  let b := x.1
  let N := x.2
  1 ≤ b ∧ b ≤ 99 ∧
  (r.i*r.w+N*(3*r.w))*10000 + N*(9*(r.t+4)+18-r.q)+r.z < b*10^r.t*10000 ∧
  b*10^r.t*10000 + (N+1)*(r.q+18) < (r.i*r.w+(N+1)*(3*r.w))*10000 ∧
  (3*r.w-r.q+r.i*r.w+r.z)*2^((N+1)%6)%9 = a

private instance (r : Row) (a : Nat) (x : Nat × Nat) : Decidable (Hint r a x) := by
  unfold Hint
  dsimp only
  infer_instance

set_option maxHeartbeats 1000000 in
private theorem all_hints : ∀ k : Fin 7, ∀ a : Fin 9, a.val%3 ≠ 0 →
    (hints k).any (fun x => decide (Hint (row k) a.val x)) = true := by decide +kernel

private lemma scale_lt (A B N t q z : Nat) (ht : 5 ≤ t) (hq : q ≤ 47)
    (h : A*10000+N*(9*(t+4)+18-q)+z < B*10000)
    (l : Nat) (hl : 4 ≤ l) :
    A*10^l+N*(9*(t+l)+18-q)+z < B*10^l := by
  induction l,hl using Nat.le_induction with
  | base => exact h
  | succ l hl ih =>
    have q0 : 9 ≤ 9*(t+l)+18-q := by omega
    have q1 : 9*(t+(l+1))+18-q = (9*(t+l)+18-q)+9 := by omega
    have q2 := Nat.mul_le_mul_left N q0
    rw [Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc B,q1,Nat.mul_add N]
    omega

private lemma scale_le (A B C : Nat) (h : A*10000+C < B*10000)
    (l : Nat) (hl : 4 ≤ l) : A*10^l+C ≤ B*10^l := by
  induction l,hl using Nat.le_induction with
  | base => exact Nat.le_of_lt h
  | succ l hl ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc B]
    omega

def Row.top (r : Row) (l : Nat) := 3*r.W l + 9*(r.t+l) + 18 - r.q
def Row.bot (r : Row) (l : Nat) := 3*r.W l - (r.q+18)
def Row.rate (r : Row) (l : Nat) := 3*r.W l - r.q

theorem select_hint (k : Fin 7) (l m : Nat) (hl : 4 ≤ l) (hm : m%3 ≠ 0) :
    let r := row k
    ∃ b N : Nat, 1 ≤ b ∧ b ≤ 99 ∧
      r.U l + N*r.top l < b*r.L l ∧ b*r.L l ≤ r.U l + (N+1)*r.bot l ∧
      (r.rate l+r.U l)*2^((N+1)%6)%9=m%9 := by
  dsimp only
  obtain ⟨⟨b,N⟩,_,h⟩ := List.any_eq_true.mp
    (all_hints k ⟨m%9,by omega⟩ (by dsimp only; omega))
  obtain ⟨hb,hb',hs,hu,hv⟩ := of_decide_eq_true h
  dsimp only at hb hb' hs hu hv
  obtain ⟨w0,_,_,hq,ht,_⟩ := bounds k
  obtain ⟨hW,_⟩ := dims k l hl
  refine ⟨b,N,hb,hb',?_,?_,?_⟩
  · have hz := scale_lt _ _ _ _ _ _ ht hq hs l hl
    rw [Row.L,Nat.pow_add,← Nat.mul_assoc,Row.U,Row.top,
      show 3*(row k).W l+9*((row k).t+l)+18-(row k).q =
        3*(row k).W l+(9*((row k).t+l)+18-(row k).q) by omega,
      Nat.mul_add N,Row.W]
    convert hz using 1
    ring
  · have hz := scale_le _ _ _ hu l hl
    rw [Row.L,Nat.pow_add,← Nat.mul_assoc,Row.U,Row.bot,Nat.mul_sub]
    have he : ((row k).i*(row k).w+(N+1)*(3*(row k).w))*10^l =
        (row k).i*(row k).w*10^l+(N+1)*(3*(row k).W l) := by unfold Row.W; ring
    rw [he] at hz
    omega
  · have ha : (row k).W l % 9 = (row k).w % 9 := by
      rw [Row.W,Nat.mul_mod,pow9,Nat.mul_one,Nat.mod_mod]
    have hz : (row k).i*(row k).w*10^l%9=(row k).i*(row k).w%9 := by
      rw [Nat.mul_mod,pow9,Nat.mul_one,Nat.mod_mod]
    have he : ((row k).rate l+(row k).U l)%9 =
        (3*(row k).w-(row k).q+(row k).i*(row k).w+(row k).z)%9 := by
      unfold Row.rate Row.U
      omega
    rw [Nat.mul_mod,he,← Nat.mul_mod]
    exact hv

end RiverBand

namespace RiverBand
open Classification Classification.Decimal

def time (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 672
  | 1 => 742
  | 2 => 744
  | 3 => 746
  | 4 => 747
  | _ => 762

def ht (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 0
  | 1 => 3
  | 2 => 10
  | 3 => 16
  | 4 => 3
  | _ => 6

def count (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 581
  | 1 => 662
  | 2 => 668
  | 3 => 677
  | 4 => 674
  | _ => 683

def seed (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 353
  | 1 => 353
  | 2 => 353
  | 3 => 344
  | 4 => 362
  | _ => 362

def Done (h d m : Nat) : Prop :=
  ∀ i : Fin 6, ∃ J, J < 10^(h+h) ∧ d+D.s J=m ∧
    Terminal.Tail D h 2 d J (time i-1) (9*h-3-ht i-D.s (ht i)-D.s (time i))

def FromSeeds (H E v d m : Nat) : Prop :=
  ∀ A h : Nat, H ≤ h → D.s A=E →
    (∀ u < 10^v, D.s (A+u)=E+D.s u ∧ A+u<10^h) →
    ∀ i : Fin 6, ∃ z, z<10^v ∧ d+E+D.s z=m ∧
      Terminal.Tail D h 2 d (A+z) (count i) (A+seed i)

end RiverBand

namespace RiverBand
open Classification.Decimal

theorem sum_low (a m : Nat) (h : a < 10^m) : D.s a ≤ 9*m := D.lowDigits m a h

theorem sum_mod (a : Nat) : D.s a%9 = a%9 := by
  obtain ⟨k,h⟩ := D.congrS a
  change a = D.s a + 9*k at h
  omega

theorem sum_add (q m x : Nat) (h : x<10^m) :
    D.s (q*10^m+x) = D.s q + D.s x := D.prefixSum q m x h

theorem sum_comp (m x : Nat) (h : x<10^m) :
    D.s (10^m-1-x)+D.s x = 9*m := D.complement m x h

theorem sum_pow (n : Nat) : D.s (10^n) = 1 := D.powSum n

theorem sum_mul (q m : Nat) : D.s (q*10^m) = D.s q := by
  have h := sum_add q m 0 (Nat.pow_pos (by decide))
  rw [Nat.add_zero,D.s_zero,Nat.add_zero] at h
  exact h

def shift (v b a u : Nat) :=
  u + a + D.s (b-1) + D.s (u%10^v) - D.s (b-1-u/10^v)

def walk (v b a x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => shift v b a (walk v b a x n)

lemma grow_step (v b a u : Nat) (ha : 18 ≤ a) (hb : b ≤ 99) :
    u+(a-18) ≤ shift v b a u ∧ shift v b a u ≤ u+(a + 9*v + 18) := by
  have h := sum_low (u%10^v) v (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  have hq := sum_low (b-1-u/10^v) 2 (by change _ < 100; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega))
  have hp := sum_low (b-1) 2 (by change _ < 100; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega))
  unfold shift
  omega

lemma walk_bounds (v b a x n : Nat) (ha : 18 ≤ a) (hb : b ≤ 99) :
    x+n*(a-18) ≤ walk v b a x n ∧ walk v b a x n ≤ x+n*(a+9*v+18) := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    obtain ⟨h0,h1⟩ := grow_step v b a (walk v b a x n) ha hb
    rw [walk, Nat.succ_mul,Nat.succ_mul]
    omega

lemma exp9 (j : Nat) : 2^((j+1)%6)%9 = (2*2^(j%6))%9 := by
  rw [Nat.add_mod j 1 6]
  generalize he : j%6 = r
  have hr : r < 6 := by omega
  interval_cases r <;> decide

private lemma walk_phase_step (v b a u : Nat)
    (ha : 18 ≤ a) (hb : b ≤ 99) (h : u < b*10^v) :
    (a+shift v b a u)%9=(2*(a+u))%9 := by
  have hδ : u/10^v < b := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
    exact h
  have hm := Nat.mod_add_div u (10^v)
  have hm' : (10^v*(u/10^v))%9 = (u/10^v)%9 := by
    rw [Nat.mul_mod,pow9,Nat.one_mul,Nat.mod_mod]
  have hβ := sum_low (b-1-u/10^v) 2 (by change _ < 100; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega))
  have hδ' := Nat.sub_add_cancel (show u/10^v ≤ b-1 by omega)
  have h0 := sum_mod (b-1)
  have h1 := sum_mod (b-1-u/10^v)
  have h2 := sum_mod (u%10^v)
  unfold shift
  omega

lemma walk_phase (v b a x n : Nat)
    (ha : 18 ≤ a) (hb : b ≤ 99) (h : ∀ i < n, walk v b a x i < b*10^v) :
    (a+walk v b a x n)%9=((a+x)*2^(n%6))%9 := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    specialize ih (fun i hi => h i (by omega))
    rw [walk,walk_phase_step v b a _ ha hb (h n (by omega))]
    rw [Nat.mul_mod 2,ih,← Nat.mul_mod,show 2*((a+x)*2^(n%6))=(a+x)*(2*2^(n%6)) by ring,
      Nat.mul_mod (a+x),← exp9,← Nat.mul_mod]

end RiverBand

/-!
Let u be a position relative to a block with prefix C. The first time the
position reaches b full blocks depends only on the digit sum of C and on
the last two digits of its gap from a raised power. We set the number of
nines in C after calculating the crossing time.
-/
namespace RiverBand
open Classification.Decimal

lemma make_prefix (H S R b : Nat) (hS : 0 < S) (hR : 2 ≤ R) (hb : 1 ≤ b) (hu : b ≤ 99) :
    ∃ C, H+10000 ≤ C ∧ D.s (C+b) = S+1 ∧
      ∀ j < b, D.s (C+j) + D.s (b-1-j) = S+9*R := by
  let K := D.ones S * 10^(H+10000)
  obtain ⟨he,_,hs⟩ := D.onesSpec S
  have hK : H+10000 ≤ K := by
    have ht : H+10000 < 10^(H+10000) := D.grows _
    have h := Nat.mul_le_mul_right (10^(H+10000)) (show 1 ≤ D.ones S by omega)
    rw [Nat.one_mul] at h
    exact Nat.le_trans (Nat.le_of_lt ht) h
  have hks : D.s K = S := by unfold K; rw [sum_mul,he]
  have hk1 : D.s (K+1)=S+1 := by
    unfold K
    rw [sum_add _ _ 1 (by have h : H+10000 < 10^(H+10000) := D.grows _; omega),
      he,D.small 1 (by decide)]
  have hP : 100 ≤ 10^R := Nat.pow_le_pow_right (by decide : 0<10) hR
  let C := K*10^R + (10^R-b)
  refine ⟨C,?_,?_,?_⟩
  · have h := Nat.mul_le_mul_left K (show 1 ≤ 10^R by omega)
    rw [Nat.mul_one] at h
    unfold C
    omega
  · rw [show C+b=(K+1)*10^R by unfold C; rw [Nat.succ_mul]; omega,sum_mul,hk1]
  · intro j hj
    have hs' := sum_comp R (b-1-j) (by omega)
    rw [show C+j=K*10^R+(10^R-1-(b-1-j)) by unfold C; omega,
      sum_add _ _ _ (by omega), hks]
    omega

private theorem move_eq (C b v a d u : Nat)
    (hc : ∀ j < b, D.s (C+j) + D.s (b-1-j) = D.s C+D.s (b-1))
    (ha : a=d+D.s C) (hu : u < b*10^v) :
    D.T d (C*10^v+u) = C*10^v + shift v b a u := by
  have hj : u/10^v < b := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr hu
  have hq := hc _ hj
  have h : D.s (C*10^v+u)=D.s (C+u/10^v)+D.s (u%10^v) := by
    have he : C*10^v+u=(C+u/10^v)*10^v+u%10^v := by
      rw [Nat.add_mul, Nat.mul_comm (u/10^v)]
      have := Nat.mod_add_div u (10^v)
      omega
    rw [he,sum_add _ _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))]
  change C*10^v+u+D.s (C*10^v+u)+d=_
  unfold shift
  omega

private theorem walk_reach (C b v a d U N : Nat)
    (hc : ∀ j < b, D.s (C+j) + D.s (b-1-j) = D.s C+D.s (b-1))
    (ha : a=d+D.s C) (h : ∀ i < N, walk v b a U i < b*10^v) :
    D.Reaches d (C*10^v+U) (C*10^v+walk v b a U N) := by
  induction N with
  | zero => exact D.reachRefl _ _
  | succ N ih =>
    specialize ih (fun i hi => h i (by omega))
    apply D.reachTrans ih
    rw [walk, ← move_eq C b v a d _ hc ha (h N (by omega))]
    exact D.reachStep _ _


theorem carry_bridge_full (H E d v U b N m : Nat)
    (he : 18 ≤ E) (hL : E+d+9*v+18 < 10^v)
    (hm : d+9*v+8 < m) (hu : m+18 ≤ E+d+1)
    (hb : 1 ≤ b) (hb' : b ≤ 99)
    (below : ∀ i < N+1, walk v b (E+d) U i < b*10^v)
    (beyond : b*10^v ≤ walk v b (E+d) U (N+1))
    (phase : ((E+d+U)*2^((N+1)%6))%9=m%9) :
    ∃ C z, H+10000 ≤ C ∧ D.s C=E-7 ∧ z<(C+100)*10^v ∧
      d+7+D.s z=m ∧ D.Reaches (d+7) (C*10^v+U) z ∧
      (∀ t < b, D.s (C+t)+D.s (b-1-t)=D.s C+D.s (b-1)) := by
  let δ := walk v b (E+d) U (N+1) - b*10^v
  have eq : walk v b (E+d) U (N+1) = b*10^v+δ := by unfold δ; omega
  have hd : δ < 10^v := by
    have hp := below N (by omega)
    have hq := (grow_step v b (E+d) (walk v b (E+d) U N) (by omega) hb').2
    rw [walk] at eq
    omega
  have hz : (E+d+1+D.s (b-1)+D.s δ)%9=m%9 := by
    have hph := walk_phase v b (E+d) U (N+1) (by omega) hb' below
    rw [eq,phase] at hph
    have hq : (b*10^v)%9 = b%9 := by rw [Nat.mul_mod,pow9,Nat.mul_one,Nat.mod_mod]
    have hs := sum_mod (b-1)
    have hx := sum_mod δ
    omega
  let R := (E+d+1+D.s (b-1)+D.s δ-m)/9
  let S := m-d-8-D.s δ
  have hs := sum_low δ v hd
  have hr : 2 ≤ R := by unfold R; omega
  have hs' : 0 < S := by unfold S; omega
  have rs : S+9*R=E-7+D.s (b-1) := by unfold R S; omega
  obtain ⟨C,hC,hd',hca⟩ := make_prefix H S R b hs' hr hb hb'
  have hp : D.s C=E-7 := by
    have h := hca 0 hb
    simp only [Nat.add_zero,Nat.sub_zero] at h
    omega
  have hh : ∀ j < b, D.s (C+j)+D.s (b-1-j) = D.s C+D.s (b-1) := by
    intro j hj
    rw [hca j hj,hp,rs]
  refine ⟨C,C*10^v+walk v b (E+d) U (N+1),hC,hp,?_,?_,
    walk_reach C b v (E+d) (d+7) U (N+1) hh (by omega) below,hh⟩
  · have ht := Nat.mul_le_mul_right (10^v) (show b ≤ 99 by omega)
    rw [Nat.add_mul C 100]
    omega
  · rw [eq, ← Nat.add_assoc, ← Nat.add_mul, sum_add _ _ _ hd, hd']
    unfold S
    omega

theorem carry_bridge (H E d v U b N m : Nat)
    (he : 18 ≤ E) (hL : E+d+9*v+18 < 10^v)
    (hm : d+9*v+8 < m) (hu : m+18 ≤ E+d+1)
    (hb : 1 ≤ b) (hb' : b ≤ 99)
    (below : ∀ i < N+1, walk v b (E+d) U i < b*10^v)
    (beyond : b*10^v ≤ walk v b (E+d) U (N+1))
    (phase : ((E+d+U)*2^((N+1)%6))%9=m%9) :
    ∃ C z, H+10000 ≤ C ∧ D.s C=E-7 ∧ z<(C+100)*10^v ∧
      d+7+D.s z=m ∧ D.Reaches (d+7) (C*10^v+U) z := by
  obtain ⟨C,z,hc,hp,hz,ht,hs,_⟩ :=
    carry_bridge_full H E d v U b N m he hL hm hu hb hb' below beyond phase
  exact ⟨C,z,hc,hp,hz,ht,hs⟩

end RiverBand

/-! The three switches adapt W. Cho, Exactly three digital rivers in base
ten, Section 8, Proposition 8.2. The final shift is free. -/
namespace RiverBand
open Classification Classification.Decimal

def Block (X g a : Nat) : Prop :=
  ∃ q, X = (q+1)*10^g ∧ D.s q+1 = a ∧ D.s (q+1) = a

theorem first_block (g : Nat) : Block (10^g) g 1 :=
  ⟨0,by simp,by rw [D.s_zero],D.small 1 (by decide)⟩

theorem Block.next {X g a : Nat} (h : Block X g a) (c n : Nat) (hn : n < g)
    (hc : 0 < c) (hc' : c < 10) : Block (X+c*10^n) n (a+c) := by
  obtain ⟨q,hq,_,hp⟩ := h
  let b := (q+1)*10^(g-n)
  have he : X=b*10^n := by
    unfold b
    rw [Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel hn.le,hq]
  have hy : 10 ≤ 10^(g-n) :=
    Nat.pow_le_pow_right (by decide : 0<10) (show 1 ≤ g-n by omega)
  have hv : b+(c-1)+1=b+c := by omega
  refine ⟨b+(c-1),by rw [he,hv,Nat.add_mul],?_,?_⟩
  · unfold b
    rw [sum_add _ _ _ (by omega), hp, D.small (c-1) (by change c-1<10; omega)]
    omega
  · rw [hv]
    unfold b
    rw [sum_add _ _ _ (by omega), hp, D.small c hc']

theorem Block.plus {X g a : Nat} (h : Block X g a) {z : Nat} (hz : z<10^g) :
    D.s (X+z) = a+D.s z := by
  obtain ⟨q,rfl,_,hp⟩ := h
  rw [sum_add _ _ _ hz,hp]

theorem Block.minus {X g a : Nat} (h : Block X g a) {z : Nat} (hz : z<10^g) :
    D.s (X-1-z)+D.s z+1 = a+9*g := by
  obtain ⟨q,rfl,hq,_⟩ := h
  rw [show (q+1)*10^g-1-z=q*10^g+(10^g-1-z) by rw [Nat.succ_mul]; omega,
    sum_add _ _ _ (by omega)]
  have := sum_comp g z hz
  omega

private def cross (a K : Nat) : Nat → Nat → Option (Nat × Nat)
  | 0,_ => none
  | m+1,c => if c < 10000 ∧ c+4+dig c+dig m ≤ K+a then
      some (m,K+a-(c+4+dig c+dig m)) else none

private def glide (a K : Nat) : Nat → Nat → Option (Nat × Nat)
  | 0,_ => none
  | m+1,z =>
    if m < 10000 ∧ z < 10000 then
      if 2+dig m ≤ z+dig z+a then glide a K m (z+dig z+a-(2+dig m))
      else cross a K m (2+dig m-(z+dig z+a)-1)
    else none

private lemma Block.lower {X g a : Nat} (h : Block X g a) (hg : 10000 ≤ 10^g) : 10000 ≤ X := by
  obtain ⟨q,rfl,_⟩ := h
  rw [Nat.succ_mul]
  omega

private theorem cross_apply {X g a h d J K Y e t z m c : Nat}
    (hx : Block X g a) (hg : 10000 ≤ 10^g) (hh : X+10000 ≤ 10^h)
    (hy : 9*g=Y+K+e) (hm : m < 10000) (ht : cross a K m c=some (t,z))
    (tail : Terminal.Tail D h 2 d J t (X+Y+(z+e))) :
    Terminal.Tail D h 2 d J m (X-1-c) := by
  cases m with
  | zero => simp [cross] at ht
  | succ m =>
    rw [cross] at ht
    split at ht
    · rename_i h0
      obtain ⟨hc,hk⟩ := h0
      simp only [Option.some.injEq, Prod.mk.injEq] at ht
      obtain ⟨rfl,rfl⟩ := ht
      have h1 := hx.minus (z:=c) (by omega)
      have h2 := hx.lower hg
      rw [Terminal.Tail]
      refine ⟨show X-1-c<10^h by omega, _, ?_, tail⟩
      rw [digEq c (by omega)] at h1
      rw [digEq m (by omega)]
      omega
    · contradiction

private theorem glide_apply {X g a h d J K Y e t z m x : Nat}
    (hx : Block X g a) (hg : 10000 ≤ 10^g) (hh : X+10000 ≤ 10^h)
    (hy : 9*g=Y+K+e) (ht : glide a K m x=some (t,z))
    (tail : Terminal.Tail D h 2 d J t (X+Y+(z+e))) :
    Terminal.Tail D h 2 d J m (X+x) := by
  induction m generalizing x with
  | zero => simp [glide] at ht
  | succ m ih =>
    rw [glide] at ht
    split at ht
    · rename_i h0
      obtain ⟨hm,hz⟩ := h0
      have h1 := hx.plus (z:=x) (by omega)
      rw [digEq x (by omega)] at h1
      rw [Terminal.Tail]
      refine ⟨show X+x<10^h by omega,?_⟩
      rw [h1,digEq m (by omega)]
      split at ht
      · refine ⟨_, ?_, ih ht⟩
        omega
      · have h2 := hx.lower hg
        have h3 : dig m ≤ 45 := by unfold dig; omega
        refine ⟨_,?_,cross_apply hx hg hh hy hm ht tail⟩
        omega
    · contradiction

private def atStart (i : Fin 6) := 203-ht i-dig (ht i)-dig (time i)

private def links (i : Fin 6) : Option (Nat × Nat) := do
  let (m,x) ← glide 1 160 (time i-1) (atStart i)
  let (n,y) ← glide 3 68 m x
  glide 7 378 n y

set_option maxRecDepth 5000 in
private theorem small_links : ∀ i : Fin 6,
    ht i < 100000 ∧ time i < 100000 ∧ ht i+dig (ht i)+dig (time i) ≤ 203 ∧
      links i=some (count i,seed i) := by decide +kernel

theorem switches {h a b n X Y Z c e d J : Nat}
    (px : Block X a 1) (py : Block (X+Y) b 3) (pz : Block (X+Y+Z) n 7)
    (hx : 10000 ≤ 10^a) (hy : 10000 ≤ 10^b) (hz : 10000 ≤ 10^n)
    (hh : X+Y+Z+10000 ≤ 10^h)
    (ha : 9*h=X+206) (hb : 9*a=Y+160) (hn : 9*b=Z+68)
    (hc : 9*n=c+378+e) (i : Fin 6)
    (tail : Terminal.Tail D h 2 d J (count i) (X+Y+Z+c+(seed i+e))) :
    Terminal.Tail D h 2 d J (time i-1) (9*h-3-ht i-D.s (ht i)-D.s (time i)) := by
  obtain ⟨hw,ht',hs,ht⟩ := small_links i
  rw [digEq _ hw,digEq _ ht',
    show 9*h-3-RiverBand.ht i-dig (RiverBand.ht i)-dig (time i)=X+atStart i by unfold atStart; omega]

  unfold links at ht
  cases h1 : glide 1 160 (time i-1) (atStart i) with
  | none => simp [h1] at ht
  | some x =>
    obtain ⟨m,r⟩ := x
    cases h2 : glide 3 68 m r with
    | none => simp [h1,h2] at ht
    | some y =>
      obtain ⟨l,s⟩ := y
      simp [h1,h2] at ht
      apply glide_apply (e:=0) (Y:=Y) px hx (by omega) (by omega) h1
      apply glide_apply (e:=0) (Y:=Z) py hy (by omega) (by omega) h2
      exact glide_apply pz hz hh hc ht tail

end RiverBand

namespace RiverBand
open Classification Classification.Decimal

private lemma space {n : Nat} (h : 4 ≤ n) : 100*n ≤ 10^n := by
  induction n,h using Nat.le_induction with
  | base => decide
  | succ n h ih => rw [Nat.pow_succ]; omega

private lemma div9power (c a v : Nat) (h : (c+a)%9=0) : 9 ∣ c*10^v+a := by
  have he : (c*10^v)%9=c%9 := by rw [Nat.mul_mod,pow9,Nat.mul_one,Nat.mod_mod]
  rw [Nat.dvd_iff_mod_eq_zero]
  omega

theorem terminal_bridge (H C v j d m : Nat) (hc : H+10000 ≤ C) (h9 : 9 ∣ D.s C)
    (hj : j ≤ 1000)
    (tail : ∀ A h : Nat, H ≤ h → D.s A=7 →
      (∀ u < (C+100)*10^v, D.s (A+u)=7+D.s u ∧ A+u<10^h) →
      ∀ i : Fin 6, ∃ z, z < (C+100)*10^v ∧ d+7+D.s z=m ∧
        Terminal.Tail D h 2 d (A+z) (count i) (A+C*10^v+(seed i+9*j))) :
    ∃ h, H ≤ h ∧ Done h d m := by
  have hp : 10000 ≤ C := by omega
  have hmod := sum_mod C
  obtain ⟨n,hn⟩ := div9power C (378+9*j) v (by omega)
  obtain ⟨b,hb⟩ := div9power 4 68 n (by decide)
  obtain ⟨a,ha⟩ := div9power 2 160 b (by decide)
  obtain ⟨h,hh⟩ := div9power 1 206 a (by decide)
  rw [Nat.one_mul] at hh
  have hC : C ≤ C*10^v := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left C (show 1 ≤ 10^v from Nat.pow_pos (by decide))
  have hp' := space (n:=n) (by omega)
  have hb' := space (n:=b) (by omega)
  have ha' := space (n:=a) (by omega)
  have hh' := space (n:=h) (by omega)
  have hz : (C+100)*10^v < 10^n := by
    have hl := Nat.mul_le_mul_right (10^v) hp
    rw [Nat.add_mul C 100]
    omega
  have h1 := first_block a
  have h2 := h1.next 2 b (by omega) (by decide) (by decide)
  have h3 := h2.next 4 n (by omega) (by decide) (by decide)
  let A := 10^a + 2*10^b + 4*10^n
  have hA : D.s A=7 := by
    have hq := h3.plus (z:=0) (by omega)
    rw [Nat.add_zero,D.s_zero,Nat.add_zero] at hq
    exact hq
  have hroom : ∀ u < (C+100)*10^v, D.s (A+u)=7+D.s u ∧ A+u<10^h := by
    intro u hu
    exact ⟨h3.plus (by omega),by unfold A; omega⟩
  refine ⟨h,by omega,?_⟩
  intro i
  obtain ⟨z,hz',hm,ht⟩ := tail A h (by omega) hA hroom i
  obtain ⟨hs,hj'⟩ := hroom z hz'
  refine ⟨A+z,Nat.lt_of_lt_of_le hj' (Nat.pow_le_pow_right (by decide : 0<10) (by omega)),
    by omega,?_⟩
  exact switches (c:=C*10^v) (e:=9*j) h1 h2 h3
    (by omega) (by omega) (by omega) (by omega)
    hh.symm ha.symm hb.symm (by omega) i ht

theorem from_seeds (H E v d m : Nat) (he : 7 < E) (hd : 9 ∣ E-7)
    (tail : FromSeeds H E v d m) : ∃ h, H ≤ h ∧ Done h d m := by
  let C := D.ones (E-7)*10^(H+10000)
  obtain ⟨hs,_,ht⟩ := D.onesSpec (E-7)
  have hc : H+10000 ≤ C := by
    have h1 : H+10000 < 10^(H+10000) := D.grows _
    have h2 := Nat.mul_le_mul_right (10^(H+10000)) (show 1 ≤ D.ones (E-7) by omega)
    rw [Nat.one_mul] at h2
    unfold C
    omega
  have heq : D.s C=E-7 := by unfold C; rw [sum_mul,hs]
  apply terminal_bridge H C v 0 d m hc (by rw [heq]; exact hd) (by decide)
  intro A h hH hA hB i
  have hp : 0<10^v := Nat.pow_pos (by decide)
  have hl : ∀ u < 10^v, C*10^v+u < (C+100)*10^v := by
    intro u hu
    rw [Nat.add_mul C 100]
    omega
  have hey : D.s (A+C*10^v)=E := by
    have hh := (hB _ (hl 0 hp)).1
    rw [Nat.add_zero,sum_mul,heq] at hh
    omega
  have hy : ∀ u < 10^v, D.s (A+C*10^v+u)=E+D.s u ∧ A+C*10^v+u<10^h := by
    intro u hu
    obtain ⟨hx,hz⟩ := hB _ (hl u hu)
    rw [sum_add _ _ _ hu,heq] at hx
    rw [Nat.add_assoc]
    omega
  obtain ⟨z,hz,hv,hg⟩ := tail _ h hH hey hy i
  refine ⟨C*10^v+z,hl z hz,?_,?_⟩
  · rw [sum_add _ _ _ hz,heq]
    omega
  · rw [← Nat.add_assoc]
    exact hg

end RiverBand

namespace RiverBand
open Classification Classification.Decimal

def six (x : Nat) := x%10+x/10%10+x/100%10+x/1000%10+x/10000%10+x/100000

lemma six_eq (x : Nat) (h : x < 1000000) : D.s x = six x := by
  have he : D.s x=D.s (x/10)+x%10 := D.s_div x
  rw [he,digEq _ (by omega)]
  unfold dig six
  simp only [Nat.div_div_eq_div_mul]
  norm_num
  omega

/-- Test an index i and a four-digit residue x, with m decrements still to go.
A tick after the last decrement advances by three spacings. -/
def joinTest (r : Row) : Nat → Nat → Nat → Nat → Bool
  | 0,m,i,x => decide (m=0 ∧ i=r.i ∧ x=r.z)
  | f+1,m,i,x =>
    if i*r.w < 10^r.t ∧ x < 10000 ∧ m < 10000 then
      let b := if m=0 then r.q else r.p+2+dig (m-1)
      let y := x+dig x+six (i*r.w)
      if b ≤ y then joinTest r f (m-1) (i+(if m=0 then 3 else 1)) (y-b)
      else false
    else false

def joinRow (r : Row) (i : Fin 6) : Bool :=
  joinTest r (count i+(r.i-count i)/3) (count i) 0 (seed i+9*r.j)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem joins0 : ∀ i : Fin 6, joinRow (row 0) i = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem joins1 : ∀ i : Fin 6, joinRow (row 1) i = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem joins2 : ∀ i : Fin 6, joinRow (row 2) i = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem joins3 : ∀ i : Fin 6, joinRow (row 3) i = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem joins4 : ∀ i : Fin 6, joinRow (row 4) i = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem joins5 : ∀ i : Fin 6, joinRow (row 5) i = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem joins6 : ∀ i : Fin 6, joinRow (row 6) i = true := by decide +kernel

theorem all_join : ∀ k : Fin 7, ∀ i : Fin 6, joinRow (row k) i = true := by
  intro k
  fin_cases k
  · exact joins0
  · exact joins1
  · exact joins2
  · exact joins3
  · exact joins4
  · exact joins5
  · exact joins6

end RiverBand

namespace RiverBand
open Classification Classification.Decimal

private def pos (r : Row) (l A i x : Nat) := A + (i*r.w*10^l+x)

private lemma pos_sum {r : Row} {l A h E i x : Nat} (hr : r.t ≤ 6)
    (hl : 4 ≤ l)
    (hA : ∀ u < r.L l, D.s (A+u)=E+D.s u ∧ A+u<10^h)
    (hi : i*r.w < 10^r.t) (hx : x < 10000) :
    D.s (pos r l A i x)=E+six (i*r.w)+dig x ∧ pos r l A i x<10^h := by
  have hL : x < 10^l := Nat.lt_of_lt_of_le hx (power_min _ hl)
  have hp := Nat.mul_le_mul_right (10^l) hi
  rw [Nat.succ_mul] at hp
  have ht : 10^r.t ≤ 1000000 := Nat.pow_le_pow_right (by decide : 0<10) hr
  obtain ⟨he,hd⟩ := hA (i*r.w*10^l+x) (by rw [Row.L,Nat.pow_add]; omega)
  rw [sum_add _ _ _ hL,digEq x (by omega),six_eq (i*r.w) (by omega)] at he
  exact ⟨by unfold pos; omega,hd⟩

private lemma next_pos (r : Row) (l A i j x : Nat) :
    pos r l A (i+j) x = pos r l A i 0 + j*r.W l+x := by
  unfold pos Row.W
  ring

theorem join_spec {r : Row} {l A h E d J i x f m : Nat}
    (hr : r.t ≤ 6) (hl : 4 ≤ l) (hE : E+r.p = r.W l)
    (hd : E+d+r.q = 3*r.W l)
    (hA : ∀ u < r.L l, D.s (A+u)=E+D.s u ∧ A+u<10^h)
    (hb : J<10^(h+h)) (hz : r.U l < r.L l)
    (hend : D.Reaches d (A+r.U l) J)
    (hc : joinTest r f m i x=true) :
    Terminal.Tail D h 2 d J m (pos r l A i x) := by
  induction f generalizing m i x with
  | zero =>
    rw [joinTest] at hc
    obtain ⟨rfl,rfl,rfl⟩ := of_decide_eq_true hc
    rw [Terminal.Tail]
    exact ⟨(hA _ hz).2,hend,hb⟩
  | succ f ih =>
    rw [joinTest] at hc
    split at hc
    · rename_i hfit
      obtain ⟨hi,hx,hm⟩ := hfit
      obtain ⟨hs,hp⟩ := pos_sum hr hl hA hi hx
      dsimp only at hc
      cases m with
      | zero =>
        simp only [if_true,Nat.zero_sub] at hc
        split at hc
        · let z := x+dig x+six (i*r.w)-r.q
          have hit := ih hc
          rw [Terminal.Tail] at hit ⊢
          refine ⟨hp,D.reachTrans ?_ hit.2.1,hb⟩
          have hstep : D.T d (pos r l A i x) = pos r l A (i+3) z := by
            rw [ZeroCycle.Short.Radix.T,ZeroCycle.Short.Radix.F,hs,next_pos]
            unfold pos z
            omega
          rw [← hstep]
          exact D.reachStep _ _
        · contradiction
      | succ m =>
        simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one] at hc
        split at hc
        · rw [Terminal.Tail]
          refine ⟨hp,_,?_,ih hc⟩
          rw [hs,digEq m (by omega),next_pos]
          unfold pos
          omega
        · contradiction
    · contradiction

end RiverBand

/-! The large-value construction. The pre-carry trajectories for every mark
all meet at one position. The post-carry step is prescribed by the target. -/
namespace RiverBand
open Classification Classification.Decimal

private lemma cell (k : Fin 7) (l m H : Nat) (hl : 4 ≤ l)
    (hm : InBand (row k) l m) (hu : m%3≠0) :
    let r := row k
    ∃ C z, H+10000 ≤ C ∧ D.s C=r.S l ∧ z < (C+100)*r.L l ∧
      r.d l + 7 + D.s z=m ∧ D.Reaches (r.d l+7) (C*r.L l+r.U l) z := by
  dsimp only
  obtain ⟨hW,hx,hL,_,_,_,hS,hd,_⟩ := dims k l hl
  obtain ⟨_,_,hp,hq,_⟩ := bounds k
  obtain ⟨b,N,hb,hb',hp',hq',hf⟩ := select_hint k l m hl hu
  let r := row k
  let E := r.S l+7
  let d := r.d l
  let v := r.t+l
  have ha : E+d + r.q = 3*r.W l := by unfold E d r; omega
  have hA : E+d = r.rate l := by unfold Row.rate; omega
  have hB : 18 ≤ E := by unfold E r; omega
  have hC : E+d+9*v+18 < 10^v := by
    change E+d+9*v+18 < r.L l
    unfold E d v r
    omega
  have hD : d+9*v+8 < m ∧ m+18 ≤ E+d+1 := by
    unfold E d v r
    unfold InBand at hm
    omega
  have ht : E+d+9*v+18=r.top l := by unfold Row.top v; omega
  have hg : E+d-18=r.bot l := by unfold Row.bot; omega
  have low : ∀ i < N+1, walk v b (E+d) (r.U l) i < b*10^v := by
    intro i hi
    have h := (walk_bounds v b (E+d) (r.U l) i (by omega) hb').2
    rw [ht] at h
    exact Nat.lt_of_le_of_lt (h.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right (r.top l) (show i ≤ N by omega)) (r.U l))) hp'
  have high : b*10^v ≤ walk v b (E+d) (r.U l) (N+1) := by
    have h := (walk_bounds v b (E+d) (r.U l) (N+1) (by omega) hb').1
    rw [hg] at h
    exact hq'.trans h
  obtain ⟨C,z,hc,hs,hz,ht',hz'⟩ :=
    carry_bridge H E d v (r.U l) b N m hB hC hD.1 hD.2 hb hb' low high (by rw [hA]; exact hf)
  rw [show E-7=r.S l by unfold E; omega] at hs
  exact ⟨C,z,hc,hs,hz,ht',hz'⟩

private lemma j_bound : ∀ k : Fin 7, (row k).j ≤ 1000 := by decide +kernel

theorem reach_add {A L d z x : Nat}
    (hA : ∀ u < L, D.s (A+u)=7+D.s u)
    (hz : z < L) (h : D.Reaches (d+7) x z) : D.Reaches d (A+x) (A+z) := by
  obtain ⟨N,he⟩ := h
  induction N generalizing x with
  | zero =>
    change x=z at he
    rw [he]
    exact D.reachRefl _ _
  | succ N ih =>
    have hle := D.iterLower (d+7) x (N+1)
    rw [he] at hle
    have ht : D.T d (A+x) = A+D.T (d+7) x := by
      change A+x+D.s (A+x)+d=A+(x+D.s x+(d+7))
      rw [hA x (by omega)]
      omega
    apply D.reachTrans (D.reachStep _ _)
    rw [ht]
    exact ih he

private theorem lift_cell (k : Fin 7) (l m H : Nat) (hl : 4 ≤ l)
    (hm : InBand (row k) l m) (hu : m%3≠0) :
    let r := row k
    ∃ h, H ≤ h ∧ Done h (r.d l) m := by
  dsimp only
  obtain ⟨C,z,hc,hs,hz,ht,hz'⟩ := cell k l m H hl hm hu
  obtain ⟨_,_,_,hu',h9,_,hw,hd,_⟩ := dims k l hl
  obtain ⟨_,_,_,_,_,ht',_⟩ := bounds k
  let r := row k
  apply terminal_bridge H C (r.t+l) r.j (r.d l) m hc (by rw [hs]; exact h9) (j_bound k)
  intro A h hH hA hB i
  obtain ⟨hs',hzB⟩ := hB z hz
  refine ⟨z,hz,ht,?_⟩
  have hJ : A+z < 10^(h+h) :=
    Nat.lt_of_lt_of_le hzB (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega))
  have hzC := reach_add (fun u hu => (hB u hu).1) hz hz'
  have hIn : ∀ u < r.L l, D.s (A+C*r.L l+u)=(r.S l+7)+D.s u ∧ A+C*r.L l+u < 10^h := by
    intro u huL
    have hfit : C*r.L l+u < (C+100)*r.L l := by rw [Nat.add_mul C 100]; omega
    obtain ⟨h1,h2⟩ := hB _ hfit
    rw [Nat.add_assoc, h1, Row.L, sum_add C (r.t+l) u huL,hs]
    exact ⟨by ring,h2⟩
  have hEnd : D.Reaches (r.d l) (A+C*r.L l+r.U l) (A+z) := by
    rw [Nat.add_assoc]; exact hzC
  have huJ := join_spec (r:=r) (d:=r.d l) ht' hl hw (by unfold r; omega) hIn
    hJ hu' hEnd (all_join k i)
  rw [show seed i+9*r.j=0*r.w*10^l+(seed i+9*r.j) by simp]
  exact huJ

theorem large_hit (m H : Nat) (hm : 922500 ≤ m) (hu : m%3≠0) :
    ∃ d, 9 ∣ d ∧ 18 ≤ d ∧ ∃ h, H+d ≤ h ∧ Done h d m := by
  obtain ⟨l,hl,k,hk⟩ := cover m hm
  obtain ⟨_,_,_,_,_,h9,_,_,hd⟩ := dims k l hl
  exact ⟨(row k).d l,h9,hd,lift_cell k l m (H+(row k).d l) hl hk hu⟩

end RiverBand

/-! The interpretation of the pair in the fold agrees with @vick33's
oeis-a065075.R1, fold_total and term_eq_digit. The initial 30 are also
covered by that work. Here they are checked directly in the shifted
orbit language and the readout is proved for this same iterator. -/
namespace RiverBand
open Classification.Decimal OMA.S_oeis_a065075 ZeroCycle.Short.Radix

private def checkEarly (m : Nat) : Nat → Nat → Bool
  | 0,_ => false
  | t+1,x => decide (x<100000) && (decide (dig x=m) || checkEarly m t (x+dig x))

set_option maxRecDepth 3000 in
private theorem early_values : ∀ m : Fin 31, m.val%3 ≠ 0 → checkEarly m.val 446 1 = true := by
  decide +kernel

private lemma early_sound (m t x : Nat) (h : checkEarly m t x=true) :
    ∃ y, D.Reaches 0 x y ∧ D.s y=m := by
  induction t generalizing x with
  | zero => simp [checkEarly] at h
  | succ t ih =>
    simp only [checkEarly,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    obtain ⟨hs,h|h⟩ := h
    · exact ⟨x,D.reachRefl _ _,(digEq _ hs).trans h⟩
    · obtain ⟨y,hy,ht⟩ := ih _ h
      have hstep : D.T 0 x=x+dig x := by
        change x+D.s x+0=_
        rw [Nat.add_zero,digEq _ hs]
      rw [← hstep] at hy
      exact ⟨y,D.reachTrans (D.reachStep _ _) hy,ht⟩

theorem early_hit (m : Nat) (hm : m<31) (hu : m%3 ≠ 0) :
    ∃ y, D.Reaches 0 1 y ∧ D.s y=m :=
  early_sound m 446 1 (early_values ⟨m,hm⟩ hu)

theorem sum_digit (x : Nat) : D.s x=digitSum x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hx : x=0
    · simp [hx,D.s_zero,digitSum]
    have hu : D.s x=D.s (x/10)+x%10 := D.s_div x
    have he : digitSum x=x%10+digitSum (x/10) := by
      unfold digitSum
      rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hx),List.sum_cons]
    rw [hu,ih (x/10) (by omega),he,Nat.add_comm]

private theorem fold_read (i : Nat) :
    let x := iter (D.T 0) i 1
    (List.range i).foldl (fun acc _ => a065075Step acc) (1,2) = (D.s x,D.T 0 x) := by
  induction i with
  | zero =>
    have h : D.s 1 = 1 := D.small _ (by decide)
    simp [iter,ZeroCycle.Short.Radix.T,ZeroCycle.Short.Radix.F,h]
  | succ i ih =>
    dsimp only at ih ⊢
    rw [List.range_succ,List.foldl_append,ih,iter_add]
    change a065075Step _ = (D.s (D.T 0 _),D.T 0 (D.T 0 _))
    unfold a065075Step
    dsimp only
    rw [← sum_digit]
    rfl

theorem occurrence {m y : Nat} (h : D.Reaches 0 1 y) (he : D.s y=m) :
    ∃ n : Nat, 1 ≤ n ∧ a065075 n=m := by
  obtain ⟨i,rfl⟩ := h
  refine ⟨i+2,by omega,?_⟩
  unfold a065075
  simp only [Nat.add_sub_cancel,fold_read,he]

end RiverBand

namespace RiverBand
open Classification Classification.Decimal

def EntryPath (h : Nat) : Prop :=
  ∀ u ≤ 10^h+9*h, (u + Clock.drift D h 5)%3 ≠ 0 →
    ∃ v w r, Gate.Cross D (h+h) (Clock.drift D h 5) u v ∧
      Gate.Cross D (h+h) (Clock.drift D h 4) v w ∧
      Gate.Cross D (h+h) (Clock.drift D h 3) w r ∧
      ∃ i : Fin 6, D.Reaches (Clock.drift D h 2) r (Terminal.mark D h (time i) (ht i))

end RiverBand

/-!
The four prescribed coefficients are the decimal unit-class mechanism of
W. Cho, Exactly three digital rivers in base ten, Section 8. Here the
new coefficient d after the carry can be any positive multiple of nine
larger than the outside drift. Mark passage and tail synchronization
are separate hypotheses so the only place where the tower enters is Done.
-/
namespace RiverBand
open Classification Classification.Decimal

private lemma sizes (h : Nat) (hh : 100 ≤ h) :
    100*h ≤ 10^h ∧ 3*10^h ≤ 10^(h+h) := by
  have ha : 100*h ≤ 10^h := by
    have h4 : 4 ≤ h := by omega
    clear hh
    induction h,h4 using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [Nat.pow_succ]
      omega
  refine ⟨ha,?_⟩
  rw [Nat.pow_add]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem info : ∀ i : Fin 6, 2 ≤ time i ∧ time i ≤ 762 ∧ ht i ≤ 16 := by
  decide +kernel

theorem close_path {h d m u : Nat} (hh : 100 ≤ h) (hDone : Done h d m)
    (marks : EntryPath h) (hu : u ≤ 10^h+9*h) (hU : (u+Clock.drift D h 5)%3 ≠ 0) :
    ∃ J, J<10^(h+h) ∧ d+D.s J=m ∧ Gate.Chain D h 2 d 4 u J := by
  obtain ⟨v,w,r,f,g,t,i,hi⟩ := marks u hu hU
  obtain ⟨J,hJ,hM,htail⟩ := hDone i
  obtain ⟨hp,he,hs⟩ := info i
  have hP := (sizes h hh).1
  have hx := D.s_self (time i)
  have hy := D.s_self (ht i)
  refine ⟨J,hJ,hM,v,f,w,g,r,t,?_⟩
  refine Terminal.fromMark D ?_ ?_ hp ?_ ?_ hi htail
  · change 9*h+2 ≤ 10^h
    omega
  · change time i < 10^h
    omega
  · change ht i < 10^h
    omega
  · change _ = 9*h
    omega

private theorem orbit_unit {x y e : Nat} (hx : (x+e)%3 ≠ 0) (hit : D.Reaches e x y) :
    (y+e)%3 ≠ 0 := by
  obtain ⟨i,rfl⟩ := hit
  induction i generalizing x with
  | zero => exact hx
  | succ i ih =>
    apply ih
    obtain ⟨j,hj⟩ := D.congrS x
    change x=D.s x+9*j at hj
    change (x+D.s x+e+e)%3 ≠ 0
    omega

private lemma step9 (n : Nat) : 10^n%9=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

private def arranged (h d e M : Nat) : Prop :=
  5 ≤ M ∧ e+D.s (M+1)=d ∧
    ∀ i ≤ 4, e+D.s (M-i)+9*h+(2+i)=10^h

/-- The k-digit window and all five prefix digit sums. -/
private theorem arrange {h d e : Nat} (hd : 9 ∣ d) (he : e < d) (hh : d+100 ≤ h) :
    ∃ M k, arranged h d e M ∧ h ≤ k ∧ 9*(k+1) ≤ 2*10^h ∧
      (M+2)*10^(h+h) ≤ 10^k ∧
      ∀ i < (M-4)*10^(h+h), D.s i+e ≤ 10^(h+h) := by
  obtain ⟨ha,hb⟩ := sizes h (by omega)
  have h9 := step9 h
  let t := (10^h-9*h-1-d)/9
  have ht : 10^h=9*t+9*h+1+d := by unfold t; omega
  have hP : 10 ≤ 10^t := Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ t by omega)
  let p := d-e-1
  have hp : p+1+e=d := by unfold p; omega
  let N := D.ones (p+1)
  obtain ⟨hs,hN,h0⟩ := D.onesSpec (p+1)
  change D.s N=p+1 at hs
  change N<10^(p+1) at hN
  change p+1≤N at h0
  have hS : D.s (N-1)=p := by
    have eq : N-1=D.b*D.ones p+0 := by unfold N; rw [ZeroCycle.Short.Radix.ones]; omega
    rw [eq,D.digit _ _ D.pos,(D.onesSpec p).1,Nat.add_zero]
  let M := N*10^t-1
  have hl : (N-1)*10^t+10^t=N*10^t := by
    rw [← Nat.succ_mul,show (N-1).succ=N by omega]
  have hl' : M+1=N*10^t := by unfold M; omega
  have hcoeff : arranged h d e M := by
    refine ⟨by omega,?_,?_⟩
    · have eq := D.prefixSum N t 0 (D.pow_pos t)
      change D.s (N*10^t+0) = D.s N + D.s 0 at eq
      rw [Nat.add_zero,D.s_zero,Nat.add_zero] at eq
      rw [hl',eq,hs]; omega
    · intro i hi
      have hsub : M-i=(N-1)*10^t+(10^t-1-i) := by omega
      have hd' : D.s (10^t-1-i)+D.s i=9*t := D.complement t i (show i < 10^t by omega)
      rw [D.small i (show i<10 by omega)] at hd'
      rw [hsub]
      have hsplit : D.s ((N-1)*10^t+(10^t-1-i))=D.s (N-1)+D.s (10^t-1-i) :=
        D.prefixSum _ t _ (show _ < 10^t by omega)
      rw [hsplit,hS]
      omega
  let k := p+1+t+(h+h)
  have hM : (M+2)*10^(h+h) ≤ 10^k := by
    unfold k
    rw [Nat.pow_add _ (p+1+t),Nat.pow_add _ (p+1)]
    apply Nat.mul_le_mul_right
    have hu := Nat.mul_lt_mul_of_pos_right hN (show 0 < 10^t by omega)
    omega
  refine ⟨M,k,hcoeff,by unfold k; omega,by unfold k; omega,hM,?_⟩
  intro i hi
  have hs' := Nat.mul_le_mul_right (10^(h+h)) (show M-4 ≤ M+2 by omega)
  have hq : D.s i ≤ 9*k := D.lowDigits k i (show i < 10^k by omega)
  unfold k at hq
  omega

theorem joint_window {h d m e : Nat} (hd : 9 ∣ d) (he : e < d) (hh : d+100 ≤ h)
    (hDone : Done h d m) (marks : EntryPath h) :
    ∃ k, h ≤ k ∧ 9*(k+1) ≤ 10^k ∧ ∀ x ≤ 9*(k+1), (x+e)%3 ≠ 0 →
      ∃ y, 10^h ≤ y ∧ y < 10^k ∧ D.Reaches e x y ∧ e+D.s y=m := by
  obtain ⟨M,k,⟨hM,hpost,coeff⟩,hK,hk,hB,ho⟩ := arrange hd he hh
  obtain ⟨ha,hb⟩ := sizes h (by omega)
  have hcut : 10^(h+h) ≤ (M-4)*10^(h+h) := by
    have h := Nat.mul_le_mul_right (10^(h+h)) (show 1 ≤ M-4 by omega)
    rw [Nat.one_mul] at h
    exact h
  have hM' := Nat.mul_le_mul_right (10^(h+h)) (show M-4 ≤ M+1 by omega)
  have hM'' := Nat.mul_le_mul_right (10^(h+h)) (show M+1 ≤ M+2 by omega)
  refine ⟨k,hK,by omega,?_⟩
  intro x hx hunit
  have hp : Permitted e x := by unfold Permitted; omega
  have hi := coeff 4 (by decide)
  have ht : e+D.s (M-4)+D.D*(h+h) ≤ 10^h+9*h+1 := by
    change e+D.s (M-4)+9*(h+h) ≤ _
    omega
  obtain ⟨u,hu,hreach⟩ := Gate.arrival D (q:=M-4) (k:=h+h) hp
    (show x < (M-4)*10^(h+h) by omega) ho ht
  have h3 := coeff 3 (by decide)
  have hstep : Clock.drift D h 5=e+D.s (M-4+1) := by
    rw [show M-4+1=M-3 by omega]
    change 10^h-9*h-5=_
    omega
  have hx' : (u+Clock.drift D h 5)%3≠0 := by
    rw [hstep,← Gate.labelPrefix D (by decide : 3 ∣ D.b-1) e (M-4+1) (h+h) u]
    exact orbit_unit hunit hreach
  obtain ⟨J,hJ,hval,hchain⟩ := close_path (by omega) hDone marks hu hx'
  have htotal := Gate.chainLift D hM hpost coeff (by decide : 4≤4) hchain
  rw [show M+1-4=M-4+1 by omega] at htotal
  refine ⟨(M+1)*10^(h+h)+J,by omega,?_,D.reachTrans hreach htotal,?_⟩
  · rw [show M+2=M+1+1 by omega, Nat.succ_mul] at hB
    omega
  · have hfix : D.s ((M+1)*10^(h+h)+J)=D.s (M+1)+D.s J := D.prefixSum _ (h+h) _ hJ
    rw [hfix]
    omega

theorem onRiver {h d m : Nat} (hd : 9 ∣ d) (hp : 9 ≤ d) (hh : d+100 ≤ h)
    (hDone : Done h d m) (marks : EntryPath h) :
    ∃ y, D.Reaches 0 1 y ∧ D.s y=m := by
  obtain ⟨k,_,_,hit⟩ := joint_window hd (e:=0) (by omega) hh hDone marks
  obtain ⟨y,_,_,hr,heq⟩ := hit 1 (by omega) (by decide)
  exact ⟨y,hr,by omega⟩

end RiverBand

namespace RiverBand.Span
open Classification Classification.Decimal

def d9 (x : Nat) :=
  x - 9 * (x/10 + x/100 + x/1000 + x/10000 + x/100000 + x/1000000 +
    x/10000000 + x/100000000)
def d3 (x : Nat) := x - 9 * (x/10 + x/100)

private theorem advance {x u y : Nat} (h : D.s x + 9*u + y = x + D.s y) :
    D.s x + 9*(u+y/10) + y/10 = x + D.s (y/10) := by
  have v : D.s y = D.s (y/10)+y%10 := D.s_div y
  omega

theorem val9 (x : Nat) (h : x < 10^9) : D.s x = d9 x := by
  have eq : D.s x + 9*0 + x = x + D.s x := by simp [Nat.add_comm]
  have r := advance (advance (advance (advance (advance
    (advance (advance (advance (advance eq))))))))
  simp only [Nat.div_div_eq_div_mul,Nat.zero_add] at r
  norm_num at r
  have h0 : x/1000000000 = 0 := Nat.div_eq_of_lt h
  rw [h0,D.s_zero,Nat.add_zero,Nat.add_zero,Nat.add_zero] at r
  exact Nat.eq_sub_of_add_eq r

theorem val3 (x : Nat) (h : x < 1000) : D.s x = d3 x := by
  have eq : D.s x + 9*0 + x = x + D.s x := by simp [Nat.add_comm]
  have r := advance (advance (advance eq))
  simp only [Nat.div_div_eq_div_mul,Nat.zero_add] at r
  norm_num at r
  rw [show x/1000 = 0 from Nat.div_eq_of_lt h,D.s_zero,Nat.add_zero,Nat.add_zero,Nat.add_zero] at r
  exact Nat.eq_sub_of_add_eq r
end RiverBand.Span

/-!
Six short trajectories and a decimal crossing. For each interval we keep
one point where all six trajectories originating at Cho's marks meet.
The crossing may use a scale smaller than the number of digits of this
point. The last digit of the crossing gap absorbs the excess.
-/

namespace RiverBand.Span
open Classification Classification.Decimal

def slide (E L u n : Nat) :=
  if 0 < u ∧ u ≤ L then u + d9 u + E - (2 + d3 n) else 0

def track (E L c u : Nat) : Nat → Nat :=
  Nat.rec u (fun i z => slide E L z (c-1-i))

def move (a u : Nat) : Nat → Nat :=
  Nat.rec u (fun _ z => z+d9 z+a)

theorem track_succ (E L c u n : Nat) :
    track E L c u (n+1) = slide E L (track E L c u n) (c-1-n) := rfl

theorem move_succ (a u n : Nat) :
    move a u (n+1) = move a u n + d9 (move a u n) + a := rfl

theorem move_le (a u n : Nat) : u ≤ move a u n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [move_succ]; omega

theorem lift_move (E L d A u n : Nat) (cap : L < 10^9)
    (good : ∀ z ≤ L, D.s (A+z)=E+D.s z) (bound : move (E+d) u n ≤ L) :
    D.Reaches d (A+u) (A+move (E+d) u n) := by
  induction n with
  | zero => exact D.reachRefl _ _
  | succ n ih =>
    rw [move_succ] at bound ⊢
    have low : move (E+d) u n ≤ L := by omega
    apply D.reachTrans (ih low)
    convert D.reachStep d (A+move (E+d) u n) using 1
    change _ = A+move (E+d) u n+D.s (A+move (E+d) u n)+d
    rw [good _ low,val9 _ (low.trans_lt cap)]
    omega

theorem lift_track (E L c u A h d J n : Nat)
    (cap : L < 10^9) (cc : c < 1000)
    (good : ∀ z ≤ L, D.s (A+z)=E+D.s z ∧ A+z<10^h)
    (len : n ≤ c) (hp : 0 < track E L c u n)
    (last : Terminal.Tail D h 2 d J (c-n) (A+track E L c u n)) :
    Terminal.Tail D h 2 d J c (A+u) := by
  induction n with
  | zero => exact last
  | succ n ih =>
    rw [track_succ,slide] at hp last
    split at hp
    · rename_i h₀
      rw [if_pos h₀] at last
      apply ih (by omega) h₀.1
      rw [show c-n = (c-(n+1))+1 by omega,Terminal.Tail]
      refine ⟨(good _ h₀.2).2,_,?_,last⟩
      rw [(good _ h₀.2).1,val9 _ (h₀.2.trans_lt cap),val3 _ (by omega),
        show c-(n+1)=c-1-n by omega]
      omega
    · omega

def init (E L j : Nat) (i : Fin 6) :=
  track E L (count i) (seed i+9*j) (count i)

def Ready (E L j d U n : Nat) (i : Fin 6) : Prop :=
  0 < init E L j i ∧ move (E+d) (init E L j i) n = U

instance (E L j d U n : Nat) (i : Fin 6) : Decidable (Ready E L j d U n i) := by
  unfold Ready
  infer_instance

theorem small_count : ∀ i, count i < 1000 := by decide +kernel

theorem finish (E L j A h d U n J : Nat) (i : Fin 6)
    (cap : L < 10^9) (hu : U ≤ L)
    (good : ∀ z ≤ L, D.s (A+z)=E+D.s z ∧ A+z<10^h)
    (ok : Ready E L j d U n i)
    (reach : D.Reaches d (A+U) J) (hJ : J<10^(h+h)) :
    Terminal.Tail D h 2 d J (count i) (A+(seed i+9*j)) := by
  have low : move (E+d) (init E L j i) n ≤ L := ok.2.le.trans hu
  have x : init E L j i ≤ L := (move_le _ _ _).trans low
  apply lift_track E L _ _ _ _ _ _ (count i) cap (small_count i) good le_rfl ok.1
  rw [Nat.sub_self,Terminal.Tail]
  refine ⟨(good _ x).2,?_,hJ⟩
  have v := lift_move E L d A _ n cap (fun z hz => (good z hz).1) low
  rw [ok.2] at v
  exact D.reachTrans v reach

end RiverBand.Span

namespace RiverBand.Span
open Classification Classification.Decimal

def trial (v b a u : Nat) : Nat → Nat :=
  Nat.rec u (fun _ x => x + a + d3 (b-1) + d9 (x%10^v) - d3 (b-1-x/10^v))

theorem trial_eq (v b a u n : Nat) (hv : v ≤ 9) (hb : b ≤ 99) :
    trial v b a u n = walk v b a u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let x := trial v b a u n
    have h : x%10^v < 10^9 :=
      (Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 10))).trans_le
        (Nat.pow_le_pow_right (by decide) hv)
    have ub : b-1-x/10^v < 1000 := lt_of_le_of_lt (Nat.sub_le _ _) (by omega)
    rw [walk,← ih,shift,val3 _ (by omega),val9 _ h,val3 _ ub]
    rfl

def Between (v b a u n : Nat) : Prop :=
  (u+n*(a+9*v+18)<b*10^v ∧ b*10^v ≤ u+(n+1)*(a-18)) ∨
  (trial v b a u n<b*10^v ∧ b*10^v ≤ trial v b a u (n+1))

instance (v b a u n : Nat) : Decidable (Between v b a u n) := by
  unfold Between
  infer_instance

theorem between (v b a u n : Nat) (hv : v ≤ 9) (hb : b ≤ 99) (ha : 18 ≤ a)
    (g : Between v b a u n) :
    (∀ i < n+1, walk v b a u i < b*10^v) ∧ b*10^v ≤ walk v b a u (n+1) := by
  have edge : walk v b a u n < b*10^v ∧ b*10^v ≤ walk v b a u (n+1) := by
    rcases g with ⟨x,y⟩|g
    · exact ⟨(walk_bounds v b a u n ha hb).2.trans_lt x,
        y.trans (walk_bounds v b a u (n+1) ha hb).1⟩
    · rw [trial_eq _ _ _ _ _ hv hb,trial_eq _ _ _ _ _ hv hb] at g
      exact g
  have up : Monotone (walk v b a u) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [walk]
    exact (Nat.le_add_right _ _).trans (grow_step _ _ _ _ ha hb).1
  exact ⟨fun _ hi => (up (Nat.le_of_lt_succ hi)).trans_lt edge.1,edge.2⟩

/-- If t runs only through the terminal digit of b−1, the old digit sum
stays additive, even though our crossing block can be one digit shorter. -/
theorem wider (C v b U E : Nat)
    (space : U / 10^v ≤ (b-1)%10) (hb : 1 ≤ b) (he : D.s C = E-7)
    (add : ∀ t < b, D.s (C+t)+D.s (b-1-t)=D.s C+D.s (b-1))
    (x : Nat) (hx : x ≤ U) : D.s (C*10^v+x) = E-7+D.s x := by
  let a := x/10^v
  let z := x%10^v
  have hz : z < 10^v := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have ha : a ≤ (b-1)%10 := (Nat.div_le_div_right hx).trans space
  have ht : a < 10 := by omega
  have eq : D.s (C+a) = E-7+D.s a := by
    have h := add a (by omega)
    have f (t : Nat) : D.s t = D.s (t/10)+t%10 := D.s_div t
    have ok (u t : Nat) (e : t ≤ u%10) :
        (u-t)/10 = u/10 ∧ (u-t)%10+t = u%10 := by omega
    obtain ⟨h₁,h₂⟩ := ok (b-1) a ha
    rw [f (b-1-a),f (b-1),h₁] at h
    rw [D.small a ht]
    omega
  have decomp : x=a*10^v+z := by
    unfold a z
    rw [Nat.mul_comm]
    exact (Nat.div_add_mod x (10^v)).symm
  rw [decomp, ← Nat.add_assoc,← Nat.add_mul,sum_add _ _ _ hz,
    sum_add _ _ _ hz,eq,Nat.add_assoc]

structure Spot where
  E : Nat
  d : Nat
  j : Nat
  t : Nat
  U : Nat
  v : Nat

def Spot.Valid (r : Spot) : Prop :=
  18 ≤ r.E ∧ 9 ∣ r.E-7 ∧ 9 ≤ r.d ∧ 9 ∣ r.d ∧ r.j ≤ 1000 ∧ r.U < 10^9 ∧
    ∀ i, Ready r.E r.U r.j r.d r.U (r.t+(683-count i)/3) i

instance (r : Spot) : Decidable r.Valid := by
  unfold Spot.Valid
  infer_instance

def Phase (r : Spot) (a v b n : Nat) : Prop :=
  1 ≤ b ∧ b ≤ 99 ∧ v ≤ r.v ∧ v ≤ 9 ∧ r.U / 10^v ≤ (b-1)%10 ∧
    r.E+r.d+9*v+18 < 10^v ∧ ((r.E+r.d+r.U)*2^((n+1)%6))%9=a ∧
    Between v b (r.E+r.d) r.U n

instance (r : Spot) (a v b n : Nat) : Decidable (Phase r a v b n) := by
  unfold Phase
  infer_instance

def Short (m H : Nat) := ∃ d, 9 ∣ d ∧ 9 ≤ d ∧ ∃ h, H+d ≤ h ∧ Done h d m

def Segment (l t : Nat) := ∀ m H, l ≤ m → m < t → m%3 ≠ 0 → Short m H

private theorem lift_reach (A d U z X : Nat)
    (sum : ∀ x < X, D.s (A+x)=7+D.s x)
    (h : D.Reaches (d+7) U z) (hz : z<X) :
    D.Reaches d (A+U) (A+z) := by
  obtain ⟨n,e⟩ := h
  refine ⟨n,?_⟩
  induction n generalizing U with
  | zero =>
    change U=z at e
    rw [e]
    rfl
  | succ n ih =>
    have hu := (D.iterLower (d+7) U (n+1)).trans_lt (e.trans_lt hz)
    have eq : D.T d (A+U) = A+D.T (d+7) U := by
      change A+U+D.s (A+U)+d=A+(U+D.s U+(d+7))
      rw [sum _ hu]
      omega
    rw [ZeroCycle.Short.Radix.iter,eq]
    exact ih _ e

theorem stretch (r : Spot) (a t : Nat)
    (ready : r.Valid) (low : r.d+9*r.v+8 < a) (high : t+17 ≤ r.E+r.d+1)
    (cert : ∀ u : Fin 9, u.val%3 ≠ 0 → ∃ v b n, Phase r u.val v b n) :
    Segment a t := by
  intro m H ha ht hm
  obtain ⟨he,hE,hd,hd',hj,cap,fill⟩ := ready
  let u : Fin 9 := ⟨m%9,Nat.mod_lt _ (by decide)⟩
  obtain ⟨v,b,n,hb,hb',hv,hv',gap,sz,phase,hit⟩ :=
    cert u (by change m%9%3 ≠ 0; omega)
  obtain ⟨below,beyond⟩ := between _ _ _ _ _ hv' hb' (by omega) hit
  obtain ⟨C,z,hC,hs,hz,hz',endpath,adjust⟩ :=
    carry_bridge_full (H+r.d) r.E r.d v r.U b n m he sz (by omega) (by omega)
      hb hb' below beyond phase
  refine ⟨r.d,hd',hd,terminal_bridge (H+r.d) C v r.j r.d m hC (by rw [hs]; exact hE) hj ?_⟩
  intro A h _ _ bounds i
  have hJ : A+z < 10^(h+h) := (bounds _ hz).2.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have good : ∀ x ≤ r.U, D.s (A+C*10^v+x)=r.E+D.s x ∧ A+C*10^v+x<10^h := by
    intro x hx
    have hq : x < 100*10^v := (Nat.div_lt_iff_lt_mul
      (Nat.pow_pos (by decide : 0<10))).mp
      (lt_of_le_of_lt (Nat.div_le_div_right hx) (by omega))
    have good := bounds (C*10^v+x) (by rw [Nat.add_mul]; omega)
    rw [Nat.add_assoc]
    refine ⟨?_,good.2⟩
    rw [good.1,wider C v b r.U r.E gap hb hs adjust x hx]
    omega
  refine ⟨z,hz,hz',finish r.E r.U r.j (A+C*10^v) h r.d r.U _ _ i cap le_rfl
    good (fill i) ?_ hJ⟩
  rw [Nat.add_assoc]
  exact lift_reach A r.d _ z _ (fun x hx => (bounds x hx).1) endpath hz

end RiverBand.Span

namespace RiverBand.Span
open Classification Classification.Decimal

def low (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 11569
  | 1 => 12825
  | 2 => 12792
  | 3 => 13015
  | 4 => 13020
  | _ => 12859

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem low_ok : ∀ i, 0 < init 16 999999 0 i ∧ init 16 999999 0 i = low i := by
  decide +kernel

def alt (x : Nat) := x%256*9
def waitAt (x : Nat) (i : Fin 6) := x/256^(i.val+1)%256
def testLow (m x : Nat) : Prop :=
  m%3 = 0 ∨
    (9 ≤ alt x ∧ ∀ i : Fin 6,
      let z := move (16+alt x) (low i) (waitAt x i)
      z ≤ 999999 ∧ alt x+16+d9 z=m)

instance (m x : Nat) : Decidable (testLow m x) := by
  unfold testLow
  infer_instance

theorem low_hit (m x H : Nat) (hu : m%3 ≠ 0) (ht : testLow m x) : Short m H := by
  obtain ⟨hp,f⟩ := ht.resolve_left hu
  refine ⟨alt x,dvd_mul_left _ _,hp,?_⟩
  apply from_seeds (H+alt x) 16 6 (alt x) m (by decide) (by decide)
  intro A h _ _ g i
  let z := move (16+alt x) (low i) (waitAt x i)
  have hz : z ≤ 999999 ∧ alt x+16+d9 z=m := f i
  have fit (n : Nat) (hn : n ≤ 999999) := g n (show n<10^6 by omega)
  have hj : A+z < 10^(h+h) := (fit z hz.1).2.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  refine ⟨z,by omega,?_,?_⟩
  · rw [val9 z (by omega)]
    exact hz.2
  · have ready : Ready 16 999999 0 (alt x) z (waitAt x i) i :=
      ⟨(low_ok i).1, by rw [(low_ok i).2]⟩
    exact finish 16 999999 0 A h _ _ _ _ i (by decide) hz.1 fit ready
      (D.reachRefl _ _) hj

def screen (a : Nat) : List Nat → Bool
  | [] => true
  | x::l => decide (testLow a x) && screen (a+1) l

theorem screen_ok (a : Nat) (xs : List Nat) (g : screen a xs = true) :
    Segment a (a+xs.length) := by
  intro m H ha ht hu
  induction xs generalizing a with
  | nil => simp at ht; omega
  | cons x xs ih =>
    simp only [screen,Bool.and_eq_true,decide_eq_true_eq] at g
    by_cases t : a=m
    · subst a; exact low_hit m x H hu g.1
    · rw [List.length_cons] at ht
      exact ih (a+1) g.2 (by omega) (by omega)

theorem join {a b c : Nat} (h : Segment a b) (k : Segment b c) : Segment a c := by
  intro m H hl hu ht
  by_cases z : m < b
  · exact h m H hl z ht
  · exact k m H (by omega) hu ht

def slot (a : List Nat) (u : Fin 9) := a[u.val]?.getD 0
def Bank (r : Spot) (a : List Nat) : Prop :=
  ∀ u : Fin 9, u.val%3 ≠ 0 →
    Phase r u.val (slot a u%10) (slot a u/10%100) (slot a u/1000)

instance (r : Spot) (a : List Nat) : Decidable (Bank r a) := by
  unfold Bank
  infer_instance

theorem bank_ok (r : Spot) (a t : Nat) (xs : List Nat) (ready : r.Valid)
    (low : r.d+9*r.v+8 < a) (high : t+17 ≤ r.E+r.d+1)
    (cert : Bank r xs) : Segment a t :=
  stretch r a t ready low high (fun u hu => ⟨_,_,_,cert u hu⟩)

end RiverBand.Span

namespace RiverBand.Span

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem early31 : Segment 31 91 :=
  screen_ok 31 [844449156697345,1857753828506113,0,3124816509666049,1126999670459905,0,1974735869577985,2257314770781697,0,2539919239676161,3381007030748161,0,1409604240017665,2822497939161601,0,299157357200641,588281687506945,0,857640578318594,1692208609823234,0,3111622369346306,1133596639561731,0,285911678059778,575061778169858,0,851043508551939,1692157170091011,0,1416175439315715,2815875300917763,0,292482978022659,568542018600963,0,851043609608452,1692157069427716,0,3098428129149700,4517893329192965,0,1974735869577989,581658948601349,0,2553139148620037,1692157069036037,0,1409578369549061,1127025339990533,0,299131587396869,568464809461254,0,851043709878534,1692157069034502,0,1409578268885766,2815875099197958,0] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem early91 : Segment 91 151 :=
  screen_ok 91 [285885908653830,2263937408237574,0,14375062301183238,1692157069036039,0,1409629808493319,1133622308700679,0,285885908652295,568464708404744,0,851043609216776,3381032799767048,0,1416201209124104,1133622308700680,0,3670182899877129,5641611358963209,0,857640779646729,1692157069036041,0,1416226978923273,6200171990155785,0,285937448258313,568516349067273,0,851043508553482,1692157069820938,0,1409655578297098,1133622308700682,0,285885908649226,2263911638433802,0,851069278355723,1698754139590667,0,1409604038689547,2822497938768395,0,1974735768523019,568490780198412,0,857640578711820,3381007030354956,0,1409578268887308,2829069339394572,0,1974761538716940,2263911639220236,0,851121019289869,29772797250060,0] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem early151 : Segment 151 211 :=
  screen_ok 151 [1416175338653965,1127025339597325,0,1981332839079181,3946215968538637,0,897222996918542,1698754340915726,0,1409578268888846,1127205627560462,0,292483078685967,5635014289588238,0,851223897571599,5069856790742031,0,1409578268885775,1127076979868175,0,3663637168789263,568464809068048,0,2539944908423440,1692157170091024,0,1409578369550608,1127025339597328,0,3663585629573392,2263937409024016,0,851069280715025,3381006929693201,0,3098428129151249,2815900869001745,0,1974735768519953,2257314568667153,0,4235340399511313,1718545650484242,0,1409604038689554,1133622309487122,0,3663585629177106,568464809068051,0,851069278358803,1692157069430803,0,4793926699454227,1133648078506003,0,1974761539110163,3959436180258835,0] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem early211 : Segment 211 271 :=
  screen_ok 211 [851043509339924,1692157169697812,0,1409655578298644,1133622309095444,0,1974735768914708,581658948599828,0,851043508553493,1698754138801173,0,3098453898955029,1133622308702229,0,292482978022677,568490478210070,0,857640578711830,1698754239464470,0,3098428129149718,2822472169363990,0,285911678065942,2263911840153622,0,2539893369209111,3332979362326,0,1409578268885783,1127025339992087,0,1974735768913175,568464709584408,0,851043508551960,1698754138801176,0,3098428330480920,1127102548346904,0,1981332838681368,3946164429325849,0,857692118319385,1698754138801177,0,1409578268885785,2815875099591193,0,1987929908839705,2257314568668698,0,2539893369209114,1692157069034522,0,3098428129149722,1127025238935578,0] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem early271 : Segment 271 331 :=
  screen_ok 271 [1974735768524570,575061778564635,0,864263518556954,1692157069820955,0,1409578369549083,2815875099985947,0,1981332838286619,2257340439134235,0,851043709880091,23150058737691,0,1409578268885788,2815875099202588,0,1981332838288156,3959384438931484,0,5944033109344540,3307310223388,0,1409604139352861,9571249173891102,0,1974735768916253,5635014389858333,0,2539893368817438,3381006929301534,0,1409758758175518,1140219378467358,0,3676779768711966,621292806144030,0,870860487657247,1718545348101151,0,1409629909158175,6219988868599327,0,285885908262175,568542118477855,0,2539893469872415,3359252482591,0,1409578268885792,1133622308702240,0,285885908256032,2263912141750304,0,2539919241249056,3332980540448,0] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem early331 : Segment 331 391 :=
  screen_ok 331 [1409578369549089,1127205627569697,0,292483380675874,2257366208938017,0,5917593089343778,5069882962019362,0,1416175338652450,2815875099199522,0,285886109582627,2257314669330466,0,864315360149795,3381006929300003,0,1409578268885795,1127076778541603,0,8756549258843939,568464909729827,0,2539944908423460,3381007231289892,0,1409578369549092,2815875099197988,0,1974735768521508,575139190210596,0,5917618859540773,1698754138802725,0,1409578268885797,1127051210065957,0,1974787308127525,568464809066533,0,2539919138621222,1692183141221414,0,1409578268888870,1127025239722022,0,1981358608090406,2257340539797542,0,2539970678228775,1692182839233063,0,3111622268683047,1127025238934055,0,1974735768519975,2257314669330471,0] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem early391 : Segment 391 451 :=
  screen_ok 391 [4235340399903015,1692183241491496,0,1416226878260008,1140219479523880,0,1974735769699624,568464708796456,0,851069278357289,9904278933544,0,3098479769422121,1133622409364009,0,299105817593129,581710387937321,0,864237649266474,1692157169697834,0,1409578268885802,1140219479525418,0,285911678059818,575061879226410,0,851043508553515,5069934199637035,0,3098428129149739,1127025339598891,0,285885908256043,2263937508900907,0,851043508553516,16501348698667,0,8171574779708204,1127051009528876,0,285937447865132,568464809459756,0,857640679376685,9904278932012,0,1416175338653997,1127025339990573,0,1974787308520749,575061879226413,0,2539919138622765,1692157069034542,0,3098428129149742,1127154188616238,0] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem early451 : Segment 451 511 :=
  screen_ok 451 [3683376838085422,568593658478638,0,864289188089135,1692157069034543,0,1409578268885807,2815875100377647,0,1974735768519983,568465111056431,0,851043509338416,6758783959237680,0,1409578268885808,1127025238937136,0,5352512798459184,581736157349425,0,870886257459505,1692234378839089,0,1416175439318833,1127076879206449,0,1974735768519985,2257314871050289,0,5917593190401841,5069934098975282,0,1416175338658610,2815875099198002,0,1974735768521522,568464708403250,0,7606468719413042,9904582100018,0,8165132430215474,1146945297252915,0,1974736576187188,568464708796467,0,2546490439369012,3307309828659,0,3105025299579700,2822498039431732,0,338688236193076,575267936993332,0,851095049339189,3381006929298485,0] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem early511 : Segment 511 571 :=
  screen_ok 511 [1416175338654005,1127025440260661,0,312274187324213,568542118477877,0,851043508551990,3387604502381622,0,1409578369550646,1127025238935606,0,285885908257590,568464809066550,0,2546516310230838,3410288380470,0,1409578268885815,2815875099198007,0,292482978025783,568542320197687,0,2539893368818999,1692157371024440,0,1409578268885816,2815875199861304,0,1974735768914744,594878857936952,0,864237648088376,1692285918053433,0,3118245512482616,1127025238934073,0,5352435489047865,568464809066553,0,851069278355770,9930149403705,0,1416175439315770,1127025238934074,0,1981332838286650,568490578870330,0,4228794768687419,1692157069034555,0,4787277989413691,2815952408610875,0,1974813077931323,568464809459771,0] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem early571 : Segment 571 631 :=
  screen_ok 571 [2553164918423868,1692157170879036,0,1409578570875708,1127025238934076,0,5372226698347836,2257340338470972,0,851043508946748,10007357752380,0,3098428129151293,1127025238934077,0,285885908649277,2257340338470973,0,7632831229069117,3333482284093,0,1409604038689598,1133622311453246,0,285885909042494,2257314568667198,0,2539893469479231,3332978967614,0,3105025198916415,1127025238934079,0,312274187715903,3966058718234176,0,857640779645248,16527119680575,0,1409578268887360,4504750730838592,0,285885908650816,568464809066560,0,857640578711873,3332979362368,0,6476127849677633,1127025238934081,0,285885909435713,2263911839760449,0,2539919239284545,3332979362369,0,4787278090076994,1127051009524290,0] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem early631 : Segment 631 691 :=
  screen_ok 631 [285937447865154,3946164531560514,0,851069379807042,3381007130629699,0,1409578268885827,1127025340383811,0,1974735768520003,3946164529594435,0,851043609219907,9955818539587,0,1416175338652484,1127051008737860,0,1974735769309508,3972604549595204,0,857666448785733,3440380557198405,0,1409578369549125,1127051008737861,0,1974735768913221,9012714110386245,0,2539893570541893,3333181085253,0,1409578268885830,1127231598692422,0,1974890387737414,588255917703238,0,5917618859147591,5069856793101383,0,1409578671539015,1127025240113735,0,299105817593159,2257314568667207,0,857640580677960,3381006929300040,0,1409681348100936,2815926638805576,0,285911678062920,2270508708200520,0,4228769000456521,1692208608642121,0] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem early691 : Segment 691 751 :=
  screen_ok 691 [1422849717830473,1146816548897353,0,285885908650825,3946164428931145,0,2539893469479242,3381006929298506,0,3098428129149770,6193574819725898,0,285911678453066,575113317777482,0,870860488050506,1692157069034571,0,1409578268885835,7882424679991371,0,285911678456139,568464809066571,0,851043508552012,1692157169697868,0,1409578268885836,1127025238935628,0,299080047790924,2257314669330508,0,2553164919605068,1692157069034573,0,1409578268885837,4504725060126797,0,285885908256077,5635014591578189,0,851069279142222,5069908429833294,0,1409578268885838,4504725060126798,0,5352461258854734,575087547975247,0,851069278749007,9904278932046,0,4800472330276687,1127025943578703,0,1981332839073103,2257392079798351,0] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem early751 : Segment 751 756 :=
  screen_ok 751 [857666348515664,3381007131019856,0,1409578268885840,6193574819725904] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem line0 : Segment 756 999 :=
  bank_ok ⟨349,693,231,92,345154,6⟩ 756 999 [0,238065,425085,0,144055,51045,0,518095,331075]
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem line1 : Segment 999 1377 :=
  bank_ok ⟨466,936,604,74,436324,6⟩ 999 1377 [0,184075,815165,0,114065,393016,0,44055,1093026]
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem line2 : Segment 1377 1917 :=
  bank_ok ⟨655,1314,599,47,553995,6⟩ 1377 1917 [0,223016,122085,0,573175,72075,0,23065,172095]
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem line3 : Segment 1917 2727 :=
  bank_ok ⟨925,1854,384,3,651813,6⟩ 1917 2727 [0,123016,52085,0,17075,836036,0,373175,444195]
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem line4 : Segment 2727 3726 :=
  bank_ok ⟨1321,2655,291,84,1250008,7⟩ 2727 3726 [0,936056,187026,0,1436076,437036,0,1186066,687046]
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem line5 : Segment 3726 5382 :=
  bank_ok ⟨1825,3654,165,16,1345006,7⟩ 3726 5382 [0,482046,663056,0,118026,1207086,0,300036,845066]
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem line6 : Segment 5382 7389 :=
  bank_ok ⟨2653,5310,732,21,1995999,7⟩ 5382 7389 [0,375056,250046,0,125036,500066,0,625076,26]
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem line7 : Segment 7389 10719 :=
  bank_ok ⟨3652,7317,669,31,2850987,7⟩ 7389 10719 [0,377076,468086,0,13036,286066,0,195056,104046]
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem line8 : Segment 10719 14265 :=
  bank_ok ⟨5317,10647,312,73,4812015,7⟩ 10719 14265 [0,11056,324017,0,199086,136076,0,261096,74066]
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem line9 : Segment 14265 20844 :=
  bank_ok ⟨7090,14193,793,27,5435412,7⟩ 14265 20844 [0,495166,214017,0,167096,26066,0,73076,120086]
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem line10 : Segment 20844 30726 :=
  bank_ok ⟨10375,20772,542,24,7851166,7⟩ 20844 30726 [0,36096,325186,0,68017,389027,0,4086,357196]
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem line11 : Segment 30726 45198 :=
  bank_ok ⟨15316,30645,303,92,14706985,8⟩ 30726 45198 [0,1636097,767057,0,984067,549047,0,332037,115027]
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem line12 : Segment 45198 66060 :=
  bank_ok ⟨22552,45117,558,46,18534403,8⟩ 45198 66060 [0,464057,21027,0,760077,169037,0,612067,317047]
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem line13 : Segment 66060 94068 :=
  bank_ok ⟨32983,65979,784,50,27496003,8⟩ 66060 94068 [0,328067,227057,0,126047,429077,0,530087,25037]
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem line14 : Segment 94068 140355 :=
  bank_ok ⟨46978,93987,77,9,33369990,8⟩ 94068 140355 [0,117057,472018,0,47047,188067,0,259077,330087]
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem line15 : Segment 140355 210069 :=
  bank_ok ⟨70126,140274,159,11,50225922,8⟩ 140355 210069 [0,1519377,236018,0,711028,1044277,0,521167,46067]
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem line16 : Segment 210069 288081 :=
  bank_ok ⟨104974,209988,829,8,74240005,8⟩ 210069 288081 [0,970387,2621098,0,1986078,81018,0,716038,1351058]
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem line17 : Segment 288081 429093 :=
  bank_ok ⟨143971,287991,596,15,104833977,9⟩ 288081 429093 [0,1377078,220028,0,683048,914058,0,451038,1146068]
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem line18 : Segment 429093 636075 :=
  bank_ok ⟨214495,429003,970,40,172265023,9⟩ 429093 636075 [0,1286019,975088,0,664068,43028,0,198038,353048]
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem line19 : Segment 636075 922500 :=
  bank_ok ⟨317977,635985,203,18,234367981,9⟩ 636075 922500 [0,1326158,6043069,0,1850029,173048,0,802019,4995059]
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

private theorem complete : Segment 31 922500 :=
  (join (join (join (join (join early31 early91) (join early151 early211)) (join (join early271 early331) (join early391 early451))) (join (join (join early511 early571) (join early631 early691)) (join (join early751 line0) (join line1 line2)))) (join (join (join (join line3 line4) (join line5 line6)) (join (join line7 line8) (join line9 line10))) (join (join (join line11 line12) (join line13 line14)) (join (join line15 line16) (join line17 (join line18 line19))))))

end RiverBand.Span

theorem RiverBand.short_hit (m H:Nat) (hm : 31 ≤ m) (ht : m < 922500)
    (hu : m%3 ≠ 0) : ∃ d, 9 ∣ d ∧ 9 ≤ d ∧ ∃ h, H+d ≤ h ∧ RiverBand.Done h d m :=
  RiverBand.Span.complete m H hm ht hu

namespace RiverBand
open Classification.Decimal OMA.S_oeis_a065075

theorem all_marks (m H : Nat) (hm : 31 ≤ m) (hu : m%3 ≠ 0) :
    ∃ d, 9 ∣ d ∧ 9 ≤ d ∧ ∃ h, H+d ≤ h ∧ Done h d m := by
  by_cases hs : m < 922500
  · exact short_hit m H hm hs hu
  obtain ⟨d,hd,hp,hq⟩ := large_hit m H (by omega) hu
  exact ⟨d,hd,by omega,hq⟩

theorem answer {H : Nat} (input : ∀ h, H ≤ h → EntryPath h) :
    ∀ m : Nat, m%3 ≠ 0 → ∃ n : Nat, 1 ≤ n ∧ a065075 n=m := by
  intro m hu
  by_cases hs : m<31
  · obtain ⟨y,h1,h2⟩ := early_hit m hs hu
    exact occurrence h1 h2
  obtain ⟨d,hd,hp,h,hh,hDone⟩ := all_marks m (H+100) (by omega) hu
  obtain ⟨y,h1,h2⟩ := onRiver hd hp (by omega) hDone (input h (by omega))
  exact occurrence h1 h2

end RiverBand

namespace RiverBand
open Classification Classification.Decimal

/-- The entry estimates apply at every sufficiently large height.
We do not prescribe the destination after the terminal mark. -/
theorem eventual_entry (marks : ToMarks) :
    ∃ H : Nat, ∀ h : Nat, H ≤ h → EntryPath h := by
  obtain ⟨L,hit⟩ := marks
  refine ⟨L + D.b^D.B + 100, ?_⟩
  intro h hh u hu hres
  have big : D.b^D.B ≤ h := by omega
  have room : 20000 ≤ 10^h := by
    exact Nat.le_trans (by decide : 20000 ≤ 10^5)
      (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega))
  have grow : 16*h+16 < 10^h := D.linearGrowth h (by omega)
  let s : Scale := ⟨L, h, by omega, room, by omega⟩
  have enter0 : Entry s 3 u := by
    refine ⟨hu, unitLabelOf ?_, doubled _⟩
    exact fun hj => hres (Nat.mod_eq_zero_of_dvd hj)
  obtain ⟨v,t2,r2⟩ := carry (s:=s) (j:=2) big (by decide) enter0
  obtain ⟨w,t1,r1⟩ := carry (s:=s) (j:=1) big (by decide) t2.2
  obtain ⟨z,t0,r0⟩ := carry (s:=s) (j:=0) big (by decide) t1.2
  refine ⟨v,w,z,r2,r1,r0,?_⟩
  rcases hit s (Nat.le_refl L) u v w z enter0 t2 t1 t0 with h0|h1|h2|h3|h4|h5
  · exact ⟨0,h0⟩
  · exact ⟨1,h1⟩
  · exact ⟨2,h2⟩
  · exact ⟨3,h3⟩
  · exact ⟨4,h4⟩
  · exact ⟨5,h5⟩

end RiverBand

theorem OMA.solution : type_of% @OMA.S_oeis_a065075.main := by
  obtain ⟨H,hit⟩ := RiverBand.eventual_entry Classification.Decimal.allMarks
  exact RiverBand.answer hit
