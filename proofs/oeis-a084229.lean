import OMAStatements.S_oeis_a084229
import Mathlib

/-!
# The cubic bound in OEIS A084229 fails

Problem by Benoit Cloitre, 21 June 2003, https://oeis.org/A084229.
Formal statement credited to Sudharsan Rajendiran.
Credit: @JinhyeokYun, with OpenAI Codex.

Let F(x) = x + s(x), with s the sum of decimal digits. The key result
is Classification.Decimal.PairEndgame.threePositions. For every
sufficiently large a the orbit from 3 contains 10^n + 10^a + 10^5
for some n > a. We choose 9h = 10^a + 737 and work just below a
decimal carry with P = 10^h. The running total then visits one of
two prescribed offsets. Both suffixes reach 100000.

The signed-row method, recovery, exit, lag and cell estimates are based
on Woohyuk Cho, Exactly three digital rivers in base ten, v1,
23 December 2026, https://doi.org/10.5281/zenodo.25549638.
We adapt the MIT-licensed Lean sources in A096303/generalization
and reuse our base-ten infrastructure from PR 403482. For the two
residues 3 and 6 we use a cell weight of 4/5, restrict the entry
through the third block, control two types of reset in the second
block, and coordinate the last block and its terminal carry.

The counting implication comes from the author of PR 112793, cited
below. See the notes at https://lefttosolve.com/p/oeis-a084229/agent.txt.
The note of 24 December 2026 at 21:21 already proposed the shape
10^n + 10^a + 10^5. Note 719037 examined paths reaching 100000.
See also the notes of 12 December at 01:53 for backward chains and
29 December at 07:05 for the direction of the conjecture. Here we
prove an infinite family of these hits on the actual orbit from 3,
at n = (10^h - 9h - 1)/9 + 2h.
-/

/-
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

-- RiverBase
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

-- PairCount
/-!
# From unbounded digit-sum-three visits to the official OEIS A084229 disproof

The counting argument below is prior work from the contributor of the accepted
first reduction. Only the implication needed to rule out boundedness is used.
Left to Solve, copyright 2026 Guillaume Baud and the Left to Solve contributors.
SPDX-License-Identifier: Apache-2.0

This copy changes the enclosing namespace and removes the unused reverse
implication and the subsequent split of the visit set.
-/

namespace Classification.Decimal.PairEndgame
open OMA.S_oeis_a084229

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0386e9064f2d9b93bbeb9f2eef3f7e4a08fd914/reductions/oeis-a084229.R1.lean
-- Original counting proof and contribution record: https://github.com/lefttosolve2/open-math-agents/pull/112793
private def places : List ℕ → List ℕ
  | [] => []
  | d :: ds => List.replicate d 0 ++ (places ds).map Nat.succ

private lemma places_length (ds : List ℕ) : (places ds).length = ds.sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [places, ih]

private lemma places_lt (ds : List ℕ) (i : ℕ) (hi : i ∈ places ds) : i < ds.length := by
  induction ds generalizing i with
  | nil => simp [places] at hi
  | cons d ds ih =>
    simp only [places, List.mem_append, List.mem_replicate, List.mem_map] at hi
    rcases hi with ⟨_,rfl⟩ | ⟨j,hj,rfl⟩
    · simp
    · simpa using Nat.succ_lt_succ (ih j hj)

private lemma places_value (ds : List ℕ) :
    ((places ds).map (fun i => 10^i)).sum = Nat.ofDigits 10 ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [places,List.map_append,List.map_replicate,List.map_map,List.sum_append,
      pow_zero,List.sum_replicate,nsmul_eq_mul,mul_one,Nat.ofDigits_cons]
    change d + ((places ds).map (fun i => 10^(i+1))).sum = _
    simp_rw [pow_succ, List.sum_map_mul_right, ih]
    omega

private lemma three_powers {x D : ℕ} (hx : x < 10^D) (hs : (Nat.digits 10 x).sum = 3) :
    ∃ t : Fin D × Fin D × Fin D, x = 10^t.1.val + 10^t.2.1.val + 10^t.2.2.val := by
  let ds := Nat.digits 10 x
  have len : (places ds).length = 3 := (places_length ds).trans hs
  obtain ⟨a,b,c,hp⟩ := List.length_eq_three.mp len
  have bound (i : ℕ) (hi : i ∈ [a,b,c]) : i < D :=
    (places_lt ds i (hp ▸ hi)).trans_le ((Nat.digits_length_le_iff (by decide) x).mpr hx)
  refine ⟨(⟨a,bound a (by simp)⟩,⟨b,bound b (by simp)⟩,⟨c,bound c (by simp)⟩),?_⟩
  have v := (places_value ds).trans (Nat.ofDigits_digits 10 x)
  rw [hp] at v
  simpa [add_assoc] using v.symm

private lemma digit_sum_le (x : ℕ) : (Nat.digits 10 x).sum ≤ x :=
  (Nat.sum_le_ofDigits (Nat.digits 10 x) (by decide : 1 ≤ 10)).trans_eq (Nat.ofDigits_digits 10 x)

private lemma digit_sum_pos {x : ℕ} (hx : 0 < x) : 0 < (Nat.digits 10 x).sum := by
  by_contra! h
  have no : places (Nat.digits 10 x) = [] := List.length_eq_zero_iff.mp (by
    rw [places_length]; omega)
  have v := (places_value (Nat.digits 10 x)).trans (Nat.ofDigits_digits 10 x)
  simp [no] at v
  omega

private lemma digit_sum_len (x : ℕ) : (Nat.digits 10 x).sum ≤ 9 * (Nat.digits 10 x).length := by
  have aux (l : List ℕ) (h : ∀ i ∈ l, i < 10) : l.sum ≤ 9*l.length := by
    induction l with
    | nil => simp
    | cons d l ih =>
      have h₁ := h d (by simp)
      have h₂ := ih (fun i hi => h i (by simp [hi]))
      simp only [List.sum_cons, List.length_cons]
      omega
  exact aux _ (fun _ h => Nat.digits_lt_base (by decide) h)

private abbrev total (n : ℕ) := (st n).2

private lemma total_pos (n : ℕ) : 0 < total (n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      change 0 < total (n+2) + _
      exact Nat.add_pos_left ih _

private lemma total_increasing : StrictMono total := by
  apply strictMono_nat_of_lt_succ
  intro n
  match n with
  | 0 => decide
  | 1 => decide
  | n+2 =>
    change total (n+2) < total (n+2) + _
    exact Nat.lt_add_of_pos_right (digit_sum_pos (total_pos (n+1)))

private lemma total_exp (n : ℕ) : total n < 10^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | n+2 =>
      change total (n+2) + (Nat.digits 10 (total (n+2))).sum < 10^((n+2+1)+1)
      rw [pow_succ]
      calc
        _ ≤ total (n+2) + total (n+2) := Nat.add_le_add_left (digit_sum_le _) _
        _ < 10^(n+2+1) + 10^(n+2+1) := Nat.add_lt_add ih ih
        _ = 10^(n+2+1) * 2 := (Nat.mul_two _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ (by decide : 2 ≤ 10)

private lemma total_quad (n : ℕ) : total n ≤ 9*(n+1)^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | n+2 =>
      have len := (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr (total_exp (n+2))
      have h := digit_sum_len (total (n+2))
      change total (n+2) + _ ≤ _
      nlinarith

private lemma hit_index {k : ℕ} (h : b k = 3) :
    3 ≤ k ∧ (Nat.digits 10 (total (k-1))).sum = 3 := by
  match k with
  | 0 | 1 | 2 => contradiction
  | n+3 => exact ⟨by omega,h⟩

private lemma count_hits {N D : ℕ} (hi : (Set.ofPred (fun k => b k = 3)).Infinite)
    (bound : ∀ i < N, total (Nat.nth (fun k => b k = 3) i - 1) < 10^D) : N ≤ D^3 := by
  classical
  let f := Nat.nth (fun k => b k = 3)
  have hits (i : ℕ) : 3 ≤ f i ∧ (Nat.digits 10 (total (f i-1))).sum = 3 :=
    hit_index (Nat.nth_mem_of_infinite hi i)
  have data (i : Fin N) := three_powers (bound i i.isLt) (hits i).2
  choose g hg using data
  have inj : Function.Injective g := by
    intro i j eq
    have heq : total (f i-1) = total (f j-1) := by rw [hg i,hg j,eq]
    have idx := total_increasing.injective heq
    have h₁ := (hits i).1
    have h₂ := (hits j).1
    exact Fin.ext (Nat.nth_injective hi (show f i = f j by omega))
  simpa [pow_succ, Nat.mul_assoc] using Fintype.card_le_of_injective g inj

private lemma exponential_wins (u : ℕ) : (10*(u+10))^3 < 10^(u+10) := by
  induction u with
  | zero => decide
  | succ u ih =>
    rw [show u+1+10 = (u+10)+1 by omega, pow_succ 10 (u+10)]
    nlinarith only [ih, Nat.zero_le u, Nat.zero_le (u^2), Nat.zero_le (u^3)]

/-- If the list of visits is infinite, its indices cannot satisfy the conjectured cubic bound. -/
theorem infinite_excludes_bound (hi : (Set.ofPred (fun k => b k = 3)).Infinite) :
    ¬ (type_of% @OMA.S_oeis_a084229.main) := by
  rintro ⟨C, upper⟩
  obtain ⟨M, hM⟩ := exists_nat_gt C
  let t := M+10
  let N := 10^t
  have hN : 0 < N := by dsimp [N]; positivity
  have coeff : M ≤ N := by
    have v := Nat.lt_pow_self (n:=t) (by decide : 1 < 10)
    change M ≤ 10^t
    exact (show M ≤ t by dsimp [t]; omega).trans v.le
  have mainBound : a N ≤ M*N^3 := by
    have v := (div_le_iff₀ (by exact_mod_cast Nat.pow_pos hN (n:=3))).mp (upper N hN)
    exact_mod_cast v.trans (mul_le_mul_of_nonneg_right hM.le (by positivity))
  have high : N^4 < 10^(4*t+1) := by
    change (10^t)^4 < 10^(4*t+1)
    rw [← pow_mul, Nat.mul_comm t 4]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have visits (i : ℕ) (h : i < N) : Nat.nth (fun k => b k = 3) i ≤ N^4 := by
    calc
      _ ≤ a N := (Nat.nth_monotone hi) (show i ≤ N-1 by omega)
      _ ≤ M*N^3 := mainBound
      _ ≤ N*N^3 := Nat.mul_le_mul_right _ coeff
      _ = _ := by ring
  have limit (i : ℕ) (h : i < N) :
      total (Nat.nth (fun k => b k = 3) i - 1) < 10^(10*t) := by
    let k := Nat.nth (fun j => b j = 3) i
    have kp : 3 ≤ k := (hit_index (Nat.nth_mem_of_infinite hi i)).1
    have ki : k-1+1 ≤ 10^(4*t+1) := by
      have hh : k ≤ N^4 := visits i h
      omega
    calc
      total (k-1) ≤ 9*(k-1+1)^2 := total_quad _
      _ ≤ 9*(10^(4*t+1))^2 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left ki 2)
      _ < 10^(2*(4*t+1)+1) := by
        rw [← pow_mul, Nat.mul_comm (4*t+1) 2, pow_succ]
        have xpos : 0 < (10:ℕ)^(2*(4*t+1)) := by positivity
        nlinarith only [xpos]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [t]; omega)
  have many := count_hits hi limit
  exact (Nat.not_lt_of_ge many) (exponential_wins M)

-- End of the counting argument from the first reduction.

open ZeroCycle.Short.Radix (iter iter_add)

private theorem decimalSum (x : Nat) : D.s x = (Nat.digits 10 x).sum := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hx : x=0
    · simp [hx,D.s_zero]
    have d : D.s x=D.s (x/10)+x%10 := D.s_div x
    rw [d,ih (x/10) (by omega),Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hx),
      List.sum_cons,Nat.add_comm]

private theorem orbit (n : Nat) : total (n+2) = iter (D.T 0) n 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iter_add (D.T 0) n 1 3,← ih]
    change total (n+2) + (Nat.digits 10 (total (n+2))).sum =
      total (n+2) + D.s (total (n+2)) + 0
    simp only [decimalSum,Nat.add_zero]

theorem disprove (hits : ∀ N : Nat, ∃ x : Nat, N ≤ x ∧ D.Reaches 0 3 x ∧ D.s x = 3) :
    ¬ (type_of% @OMA.S_oeis_a084229.main) := by
  apply infinite_excludes_bound
  intro finite
  obtain ⟨M,lim⟩ := finite.bddAbove
  obtain ⟨x,large,⟨n,reach⟩,sum⟩ := hits (total M+1)
  have eq := (orbit n).trans reach
  have hit : b (n+3) = 3 := by
    change (Nat.digits 10 (total (n+2))).sum=3
    rw [eq,← decimalSum,sum]
  have le : n+3 ≤ M := lim (show n+3 ∈ Set.ofPred (fun k => b k=3) from hit)
  have := total_increasing.monotone (by omega : n+2 ≤ M)
  omega

end Classification.Decimal.PairEndgame

-- RiverEntry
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

-- RiverZero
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

-- RiverSafe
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

-- PairTrack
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
def Tagged (c d i x : Nat) := phase c d i x=3 ∨ phase c d i x=6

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

theorem phases (tag : Tagged c d i x) : phase c d i x∈[3,6] := by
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

-- PairExit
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

end Classification.Decimal.Ascend
end

section
namespace Classification.Decimal.Ascend
variable {i x c C m : Nat}
theorem finish (time : i≤100) (high : 100≤ x) : Reaches100 c C i x :=
  ⟨C+i,C+x,by omega,by omega,.refl _ _⟩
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
theorem mediumWord : revCheck 100 224 1 1000 224 = true := by decide +kernel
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

end Classification.Decimal.Ascend
end

section
namespace Classification.Decimal.PairCycle
variable {h x z : Nat}
private theorem localPrefix {n J u : Nat} (div : 10^n ∣ J) (lt : u<10^n) :
    D.s (J+u)= D.s J+D.s u := by
  obtain ⟨q,h⟩ := div
  have g : D.s (q*10^n+0)= D.s q+D.s 0 := D.prefixSum q n 0 (D.pow_pos _)
  rw [D.s_zero,Nat.add_zero,Nat.add_zero] at g
  rw [h,Nat.mul_comm _ q,g];exact D.prefixSum q n _ lt
private theorem localShort (hh : 64≤ h) (small : x≤81*h) : D.s x≤ h := by
  let p := h/9-1
  have g : 300*p+600<10^p := Reverse.growth D p (by unfold p;omega)
  have bound : x<10^(p+1) := by rw [Nat.pow_succ];unfold p at *;omega
  have low : D.s x≤9*(p+1) := D.lowDigits (p+1) x bound
  unfold p at *;omega
private theorem localBlock (le : x≤ z) (same : x%9= z%9) (hi : x/1000= z/1000) :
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
end Classification.Decimal.PairCycle
end

-- Classification.Decimal.PairCycle.Defs
section
namespace Classification.Decimal.PairCycle
open Ascend

/-- Three clock comparisons for the two-cycle modulo nine. -/
def Mode (c p : Nat) := (c=0 ∧ p=6) ∨ (c=1 ∧ (p=3 ∨ p=6))

def Tag (c p i x : Nat) :=
  (x+c+8*(i+1))%9= if i%2=0 then p else 9-p

/-- At clock C-j, the height is C-1-x, with C divisible by 100. -/
def Deficit (c p j x : Nat) :=
  (j+c+8*(x+2))%9= if j%2=0 then p else 9-p

def Ready (c p i x : Nat) :=
  i+1≤ x+c ∧ (c=0 → i%10≤2) ∧ (c=1 → p=6 → i≤2 ∨ 8≤ i)

def Limit (m : Nat) := if m≤13 then 10 else 21
def Cap (m : Nat) := if m=2 then 36 else if m=3 then 90 else if m≤13 then 180
  else if m≤111 then 1839 else 12*(9*m)

/-- Dips below an aligned boundary are measured in the previous
    suffix. The first positive return may be delayed. -/
def Boundary (C m : Nat) :=
  2≤ m ∧ 10^m ∣ C ∧ 0< C ∧ D.s (C-1)+1= D.s C+9*m

variable {c p i x j y C m : Nat}

theorem Tag.shift (align : 100 ∣ C) (h : Tag c p (C+i) (C+x)) :
    Tag c p i x := by
  unfold Tag at *
  split at h <;> split <;> omega

theorem Tag.step (a : Mode c p) (h : Tag c p i x) (step : y+D.s i= x+D.s x+c) :
    Tag c p (i+1) y := by
  have := residue i
  have := residue x
  unfold Tag at *
  unfold Mode at a
  split at h <;> split <;> omega

theorem Tag.path (a : Mode c p) (h : Tag c p i x) (q : Path c i x j y) : Tag c p j y := by
  induction q with
  | refl => exact h
  | step e _ ih => exact ih (h.step a e)

end Classification.Decimal.PairCycle
end

-- Classification.Decimal.PairCycle.Short
section
namespace Classification.Decimal.PairCycle

/-- A bound before each row in decreasing order. A new deficit
    can be injected at any row. -/
structure Ceiling (c p m : Nat) (f : Nat → Nat) : Prop where
  bound : ∀ i, f i≤ Cap m
  fall : ∀ i, 9*m≤ f i+2+c+D.s i
  stay : ∀ i x, x≤ f (i+1) → Deficit c p (i+1) x → x+D.s x≤ f i+c+D.s i

namespace Short

def round (c p d i v : Nat) :=
  v-(v+1+8*(i+d+c)+(if i%2=0 then 9-p else p))%9

def next (c p H d i v : Nat) :=
  let z := round c p d i v
  max (H-2) (z+dig z)-(c+d+dig i)

def scan (c p H V d : Nat) : Nat → Nat → Bool
  | 0,v => decide (v≤ V)
  | i+1,v => decide (v≤ V) && scan c p H V d i (next c p H d i v)

def test (H V : Nat) := (List.range 9).all fun d =>
  scan 0 6 H V d 100 V && scan 1 3 H V d 100 V && scan 1 6 H V d 100 V

set_option maxHeartbeats 3000000 in
theorem checks : test 18 36= true ∧ test 27 90= true ∧ test 117 180= true := by
  decide +kernel

variable {c p H V d i j v x n : Nat}

theorem sound (ok : scan c p H V d n v= true) :
    ∃ f : Nat → Nat, f n= v ∧ (∀ i≤ n, f i≤ V) ∧
      ∀ i< n, f i= next c p H d i (f (i+1)) := by
  induction n generalizing v with
  | zero =>
    rw [scan,decide_eq_true_eq] at ok
    exact ⟨fun _ => v,rfl,fun _ _ => ok,by intro;omega⟩
  | succ n ih =>
    rw [scan,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨f,last,bd,step⟩ := ih ok.2
    let g := fun i => if i≤ n then f i else v
    refine ⟨g,by unfold g;rw [if_neg (by omega)],?_,?_⟩
    · intro i _
      unfold g;split
      next a => exact bd _ a
      exact ok.1
    intro i hi
    rw [show g i= f i by unfold g;rw [if_pos (by omega)]]
    by_cases eq : i= n
    · subst i;rw [last,show g (n+1)= v by unfold g;rw [if_neg (by omega)]]
    rw [show g (i+1)= f (i+1) by unfold g;rw [if_pos (by omega)]]
    exact step _ (by omega)

theorem rounded (small : v<1000) (le : x≤ v)
    (tag : Deficit c p (j+1) x) :
    let z := round c p (j/100%9) (j%100) v
    x+D.s x≤ z+dig z := by
  intro z
  have g : x≤ z ∧ x%9= z%9 := by
    unfold z round
    unfold Deficit at tag
    split at tag <;> split <;> omega
  have low : z≤ v := Nat.sub_le _ _
  rw [← digEq _ (by omega)]
  exact localBlock g.1 g.2 (by omega)

theorem ceiling {m : Nat} (mode : Mode c p) (ok : test H (Cap m)= true)
    (hi : Cap m<1000) (le : 9*m≤ H) : ∃ f, Ceiling c p m f := by
  have words (d : Nat) : ∃ f : Nat → Nat, f 100= Cap m ∧ (∀ i≤100, f i≤ Cap m) ∧
      ∀ i<100, f i= next c p H (d%9) i (f (i+1)) := by
    apply sound
    have check := List.all_eq_true.mp ok (d%9) (List.mem_range.mpr (by omega))
    rw [Bool.and_eq_true,Bool.and_eq_true] at check
    rcases mode with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩
    · exact check.1.1
    · exact check.1.2
    exact check.2
  let f := fun d => Classical.choose (words d)
  have spec (d : Nat) : f d 100= Cap m ∧ (∀ i≤100, f d i≤ Cap m) ∧
      ∀ i<100, f d i= next c p H (d%9) i (f d (i+1)) := Classical.choose_spec (words d)
  let b := fun j => f (j/100) (j%100)
  have bd (j : Nat) : b j≤ Cap m := (spec _).2.1 _ (by omega)
  have digit (j : Nat) : j/100%9+dig (j%100)≤ D.s j := by
    have a : D.s j= D.s (j/100)+D.s (j%100) := D.splitDigit j 2
    rw [a,← digEq _ (by omega),residue (j/100)]
    exact Nat.add_le_add_right (Nat.mod_le _ _) _
  refine ⟨b,bd,?_,?_⟩
  · intro j
    have eq : b j=_ := (spec (j/100)).2.2 (j%100) (by omega)
    have := digit j
    dsimp only [next] at eq;omega
  intro j x hx phase
  have same : b (j+1)≤ f (j/100) (j%100+1) := by
    by_cases last : j%100+1=100
    · rw [last,(spec _).1];exact bd _
    unfold b
    rw [show (j+1)/100= j/100 by omega,show (j+1)%100= j%100+1 by omega]
  have eq : b j=_ := (spec (j/100)).2.2 (j%100) (by omega)
  have g := rounded (Nat.lt_of_le_of_lt ((spec (j/100)).2.1 (j%100+1) (by omega)) hi)
    (Nat.le_trans hx same) phase
  have := digit j
  dsimp only [next] at eq;dsimp only at g;omega

theorem small {m : Nat} (mode : Mode c p) (hm : 2≤ m) (small : m≤13) :
    Cap m<10^m ∧ ∃ f, Ceiling c p m f := by
  obtain ⟨a,b,g⟩ := checks
  by_cases two : m=2
  · subst m;exact ⟨by decide,ceiling mode a (by decide) (by decide)⟩
  by_cases three : m=3
  · subst m;exact ⟨by decide,ceiling mode b (by decide) (by decide)⟩
  have lim : 10000≤10^m := D.pow_mono (by omega : 4≤ m)
  have eq : Cap m=180 := by rw [Cap,if_neg two,if_neg three,if_pos small]
  exact ⟨by omega,ceiling (H:=117) mode (by rw [eq];exact g) (by omega) (by omega)⟩

end Short
end Classification.Decimal.PairCycle
end

-- Classification.Decimal.PairCycle.After
section
namespace Classification.Decimal.PairCycle
open Ascend

variable {C c m x n t H v : Nat}

/-- Below ten the completed tens row in Ascend.cap is absent. -/
private def upper (v : Nat) := if v<10 then 2*v else Ascend.cap v

private theorem upperBound {r : Nat} (le : r≤ v) (small : v<2000) :
    r+D.s r≤ upper v := by
  unfold upper
  split
  · rw [D.small r (by change _<10;omega)]
    omega
  exact capBound le small

/-- H is a lower bound on the carry weight. Stop at a strictly
    negative deficit, and require all intermediate bounds to decrease. -/
private def clear (H : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | n+1,t,v =>
    let r := upper v+1+dig t
    decide (v<2000) && (decide (r< H) ||
      (decide (r-H≤ v) && clear H n (t+1) (r-H)))

private theorem smallChecks :
    clear 18 5 0 36= true ∧ clear 27 10 0 90= true ∧
    clear 36 10 0 180= true ∧ clear 126 19 0 1839= true := by
  decide +kernel

private theorem next (bd : PairCycle.Boundary C m) (time : t<21)
    (neg : x< C) (room : C-1-x+12≤10^m) (c : Nat) :
    ∃ y, y+D.s (C+t)= x+D.s x+c ∧
      (y< C → C-1-y+9*m+c= C-1-x+D.s (C-1-x)+1+D.s t) := by
  obtain ⟨order,div,pos,drop⟩ := bd
  have below := leftDigits div pos (by omega : C-1-x<10^m)
  rw [show C-1-(C-1-x)= x by omega] at below
  have high : 100≤10^m := D.pow_mono order
  have above := localPrefix div (by omega : t<10^m)
  have dx : D.s (C-1-x)≤9*m := D.lowDigits m _ (by change _<10^m;omega)
  have dt : D.s t≤10 := by rw [digit (by omega),sum];omega
  have := Nat.le_of_dvd pos div
  have enough : D.s (C+t)≤ x+D.s x+c := by omega
  refine ⟨x+D.s x+c-D.s (C+t),by omega,?_⟩
  intro h
  omega

private def ReturnBy (C c x t n : Nat) :=
  ∃ j y, j≤ t+n ∧ C≤ y ∧ Path c (C+t) x (C+j) y

private theorem checkedReturn (bd : PairCycle.Boundary C m) (time : t+n≤21)
    (weight : H≤9*m) (size : v+12≤10^m) (low : C≤ x+1+v)
    (test : clear H n t v= true) : ReturnBy C c x t n := by
  induction n generalizing x t v with
  | zero => rw [clear] at test;contradiction
  | succ n ih =>
    by_cases hit : C≤ x
    · exact ⟨t,x,by omega,hit,.refl _ _⟩
    simp only [clear,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at test
    obtain ⟨y,step,nextDef⟩ := next bd (by omega : t<21) (by omega : x< C) (by omega) c
    by_cases enough : C≤ y
    · exact ⟨t+1,y,by omega,enough,.step step (.refl _ _)⟩
    have eq := nextDef (by omega)
    have := upperBound (by omega : C-1-x≤ v) test.1
    have := digEq t (by omega)
    obtain ⟨smaller,more⟩ := test.2.resolve_left (by omega)
    obtain ⟨j,z,lim,top,p⟩ := ih (x:= y) (by omega) (by omega) (by omega) more
    exact ⟨j,z,by omega,top,.step step p⟩

/-- At large orders the deficit decreases by at least 6m every step. -/
private theorem largeReturn (bd : PairCycle.Boundary C m) (big : 112≤ m)
    (time : t+n≤21) (low : C≤ x+n*(6*m)) : ReturnBy C c x t n := by
  induction n generalizing x t with
  | zero =>
    rw [Nat.zero_mul] at low
    by_cases high : C≤ x
    · exact ⟨t,x,by omega,high,.refl _ _⟩
    omega
  | succ n ih =>
    by_cases high : C≤ x
    · exact ⟨t,x,by omega,high,.refl _ _⟩
    have room : 300*m+600<10^m := Reverse.growth D _ (by omega)
    have bound := Nat.mul_le_mul_right (6*m) (by omega : n+1≤21)
    rw [Nat.succ_mul] at low bound
    obtain ⟨y,step,nextDef⟩ := next bd (by omega : t<21) (by omega : x< C) (by omega) c
    by_cases done : C≤ y
    · exact ⟨t+1,y,by omega,done,.step step (.refl _ _)⟩
    have := nextDef (by omega)
    have := localShort (by omega : 64≤2*m) (by omega : C-1-x≤81*(2*m))
    have : D.s t≤10 := by rw [digit (by omega),sum];omega
    obtain ⟨j,z,lim,top,p⟩ := ih (x:= y) (t:= t+1) (by omega) (by omega)
    exact ⟨j,z,by omega,top,.step step p⟩

theorem after {C c m x : Nat} (bd : PairCycle.Boundary C m) (cap : Cap m<10^m)
    (low : C≤ x+1+Cap m) (neg : x< C) :
    ∃ t y, t≤ Limit m ∧ C≤ y ∧ Path c C x (C+t) y := by
  have order := bd.1
  have enough : C-1-x≤ Cap m ∧ C-1-x<10^m := by omega
  obtain ⟨two,three,four,more⟩ := smallChecks
  suffices endAt : ∃ n≤ Limit m, ReturnBy C c x 0 n by
    obtain ⟨n,le,t,y,lim,high,p⟩ := endAt
    rw [Nat.add_zero] at p
    exact ⟨t,y,by omega,high,p⟩
  unfold Cap at enough
  unfold Limit
  by_cases m2 : m=2
  · subst m
    rw [if_pos rfl] at enough
    exact ⟨5,by decide,checkedReturn bd (by decide) (by decide) (by decide) (by omega) two⟩
  rw [if_neg m2] at enough
  by_cases m3 : m=3
  · subst m
    rw [if_pos rfl] at enough
    exact ⟨10,by decide,checkedReturn bd (by decide) (by decide) (by decide) (by omega) three⟩
  rw [if_neg m3] at enough
  by_cases m13 : m≤13
  · rw [if_pos m13] at enough ⊢
    have : 10000≤10^m := D.pow_mono (by omega : 4≤ m)
    exact ⟨10,by decide,checkedReturn bd (by decide) (by omega) (by omega) (by omega) four⟩
  rw [if_neg m13] at enough ⊢
  by_cases m111 : m≤111
  · rw [if_pos m111] at enough
    have : 10000≤10^m := D.pow_mono (by omega : 4≤ m)
    exact ⟨19,by decide,checkedReturn bd (by decide) (by omega) (by omega) (by omega) more⟩
  rw [if_neg m111] at enough
  exact ⟨21,by decide,largeReturn bd (by omega) (by decide) (by omega)⟩

end Classification.Decimal.PairCycle
end

-- Classification.Decimal.PairCycle.Large
section
namespace Classification.Decimal.PairCycle

open Ascend (cap capBound)

/-- Check a reverse word with a nonnegative extra coefficient L. -/
private def test (H V L : Nat) : Nat → Nat → Bool
  | 0,y => decide (y≤ V)
  | i+1,y => decide (y≤ V) && test H V L i (max H (cap y+L-dig i))

variable {H V L N y : Nat}

/-- A word starting at y in reverse time. Its last value may be
    smaller than its first, so it can be repeated at aligned clocks. -/
private theorem revSound (small : V<2000) (floor : H≤ y) (len : N≤10000)
    (check : test H V L N y= true) :
    ∃ f : Nat → Nat, f N= y ∧ (∀ i≤ N, H≤ f i ∧ f i≤ V) ∧
      ∀ i< N, ∀ x≤ f (i+1), x+D.s x+L≤ f i+D.s i := by
  induction N generalizing y with
  | zero =>
    rw [test] at check
    exact ⟨fun _ => y,rfl,fun _ _ => ⟨floor,of_decide_eq_true check⟩,by intro;omega⟩
  | succ j ih =>
    rw [test,Bool.and_eq_true,decide_eq_true_eq] at check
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

private theorem cyclic (small : V<2000) (floor : H≤ V)
    (check : test H V L 10000 V= true) : D.Rev (L:Int) H V false := by
  obtain ⟨f,e,h,g⟩ := revSound small floor (Nat.le_refl _) check
  intro c hc
  refine ⟨fun i => f (i%10000),?_⟩
  intro i
  have li : i%10000<10000 := by omega
  refine ⟨(h _ (Nat.le_of_lt li)).1,(h _ (Nat.le_of_lt li)).2,?_⟩
  intro x hx _
  have upper : x≤ f (i%10000+1) := by
    by_cases last : i%10000+1=10000
    · rw [last,e];exact Nat.le_trans hx (h ((i+1)%10000) (by omega)).2
    rw [show i%10000+1=(i+1)%10000 by omega];exact hx
  have t := g _ li x upper
  have digitEq : D.s i= D.s (i/10000)+D.s (i%10000) := D.splitDigit i 4
  change ((x+D.s x:Nat):Int)+c≤(f (i%10000):Int)+D.s i
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem zeroWord : D.Rev 0 1000 1839 false :=
  cyclic (L:=0) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem oneWord : D.Rev 1 108 1177 false :=
  cyclic (L:=1) (by decide) (by decide) (by decide +kernel)

/-- With four starting digits a separation of nine digits leaves
    three more for bounding the loss. This reaches length twelve. -/
private theorem raised : D.Rev 1 1000 (10^12) false := by
  apply D.boost (C:=1) (u:=4) (j:=9) (v:=12)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact D.revMono zeroWord (by decide) (by decide) (by decide)

/-- At the first power above 9m, the excess only needs to handle
    a floor equal to nine times the digit length p. For large p
    reuse the bound at p, then raise its coefficient once. -/
private theorem unbounded (m : Nat) (hm : 112≤ m) :
    D.Rev 0 (9*m) (12*(9*m)) false := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    obtain ⟨q,lo,hi⟩ := D.ilog (9*m) (by omega)
    change 10^q≤9*m at lo
    change 9*m<10^(q+1) at hi
    let p := q+1
    have top : 10^p≤10*(9*m) := by unfold p;rw [Nat.pow_succ];omega
    have extra : D.Rev 1 (9*p) (2*(9*m)) false := by
      by_cases short : p≤12
      · exact D.revMono oneWord (by omega) (by omega) (by omega)
      by_cases mid : p≤111
      · have : 10^12≤10^q := D.pow_mono (by unfold p at short;omega : 12≤ q)
        exact D.revMono raised (by omega) (by omega) (by omega)
      have growth : 300*q+600<10^q := Reverse.growth D _ (by unfold p at mid;omega)
      have prev := ih p (by unfold p;omega) (by omega)
      let t := q/4
      have ht : 4≤ t ∧ 4*t≤ q ∧ q<4*(t+1) ∧ 5≤ t-1 := by
        unfold p at mid;unfold t;omega
      have size : 12*(9*p)≤10^t := by
        have g : 300*(t-1)+600<10^(t-1) := Reverse.growth D _ ht.2.2.2
        have eq : 10^t=10*10^(t-1) := by rw [← Nat.pow_succ',show (t-1).succ= t by omega]
        unfold p;omega
      have base : D.Rev 0 (9*p) (10^t) false :=
        D.revMono prev (by omega) (Nat.le_refl _) size
      have rise : D.Rev 1 (9*p) (10^(4*t)) false :=
        D.boostFour (u:= t) (c:=1) ht.1 (by decide) base
      have : 10^(4*t)≤10^q := D.pow_mono ht.2.1
      exact D.revMono rise (by omega) (Nat.le_refl _) (by omega)
    have start : 9*m≤10^p+9*p := by unfold p;omega
    have pivot : D.Rev 0 (9*m) (10^p+2*(9*m)) false :=
      D.powPivot (C:=0) (L:=9*p) p start (by change ((9*p:Nat):Int)+0≤(9*p:Nat);omega) extra
    exact D.revMono pivot (by omega) (Nat.le_refl _) (by omega)

theorem large {m : Nat} (hm : 14≤ m) : D.Rev 0 (9*m) (Cap m) false ∧ Cap m<10^m := by
  have size : 300*m+600<10^m := Reverse.growth D m (by omega)
  rw [Cap,if_neg (by omega : m≠2),if_neg (by omega : m≠3),if_neg (by omega : ¬m≤13)]
  split
  · exact ⟨D.revMono zeroWord (by omega) (by omega) (Nat.le_refl _),by omega⟩
  exact ⟨unbounded m (by omega),by omega⟩

end Classification.Decimal.PairCycle
end

-- Classification.Decimal.PairCycle.Before
section
namespace Classification.Decimal.PairCycle
open Ascend (Path Return leftDigits)

variable {m c p i j x y v C : Nat} {f : Nat → Nat}

theorem Boundary.aligned (g : Boundary C m) : 100 ∣ C :=
  Nat.dvd_trans (Nat.pow_dvd_pow 10 g.1) g.2.1

theorem Deficit.ofTag (bd : Boundary C m) (time : i+j= C) (low : x< C)
    (tag : Tag c p i x) : Deficit c p j (C-1-x) := by
  have := bd.aligned
  unfold Tag at tag
  unfold Deficit
  split at tag <;> split <;> omega

theorem control (mode : Mode c p) (hm : 2≤ m) : Cap m<10^m ∧ ∃ f, Ceiling c p m f := by
  by_cases sm : m≤13
  · exact Short.small mode hm sm
  obtain ⟨rev,room⟩ := large (by omega : 14≤ m)
  obtain ⟨f,g⟩ := rev 0 (by decide)
  refine ⟨room,f,fun i => (g i).2.1,fun i => ?_,?_⟩
  · have := (g i).1;omega
  intro i x hx _
  have h := (g i).2.2 x hx (by intro a;cases a)
  unfold ZeroCycle.Short.Radix.F at h;omega

theorem before (mode : Mode c p) (bd : Boundary C m) (small : Cap m<10^m)
    (rev : Ceiling c p m f) (time : i+j= C) (room : j≤10^m)
    (tag : Tag c p i x) (low : x< C) (bound : C-1-x≤ f j) :
    Return C c (Limit m) i x := by
  induction j generalizing i x with
  | zero =>
    rw [Nat.add_zero] at time
    subst i
    have := rev.bound 0
    obtain ⟨t,y,b,h,g⟩ := after (c:= c) bd small (by omega : C≤ x+1+Cap m) low
    exact ⟨C+t,y,g.strict (by omega),by omega,h,g⟩
  | succ j ih =>
    have cap := rev.bound (j+1)
    have cur := rev.bound j
    have prev := rev.stay j _ bound (Deficit.ofTag bd time low tag)
    obtain ⟨_,div,pos,eq⟩ := bd
    have large := Nat.le_of_dvd pos div
    have d := leftDigits div pos (by omega : C-1-x<10^m)
    rw [show C-1-(C-1-x)= x by omega] at d
    have cost := leftDigits div pos (by omega : j<10^m)
    rw [show C-1-j= i by omega] at cost
    let z := x+D.s x+c-D.s i
    have step : z+D.s i= x+D.s x+c := by unfold z;omega
    by_cases done : C≤ z
    · exact ⟨i+1,z,by omega,by omega,done,.step step (.refl _ _)⟩
    obtain ⟨t,y,g,l,b,pth⟩ := ih (i:= i+1) (by omega) (by omega)
      (tag.step mode step) (by omega) (by omega)
    exact ⟨t,y,by omega,l,b,.step step pth⟩

theorem returnAt (mode : Mode c p) (bd : Boundary C m) (tag : Tag c p i x)
    (time : i+1+j= C) (room : j<10^m) (high : C≤ x) (digit : D.s C≤ D.s x) :
    Return C c (Limit m) i x := by
  obtain ⟨small,f,rev⟩ := control mode bd.1
  have pos := bd.2.2.1
  have div := bd.2.1
  have eq := bd.2.2.2
  have size := Nat.le_of_dvd pos div
  have := rev.bound j
  have fall := rev.fall j
  have cost := leftDigits div pos room
  rw [show C-1-j= i by omega] at cost
  let z := x+D.s x+c-D.s i
  have step : z+D.s i= x+D.s x+c := by unfold z;omega
  by_cases done : C≤ z
  · exact ⟨i+1,z,by omega,by omega,done,.step step (.refl _ _)⟩
  obtain ⟨t,y,g,l,b,pth⟩ := before mode bd small rev time (Nat.le_of_lt room)
    (tag.step mode step) (by omega) (by omega)
  exact ⟨t,y,by omega,l,b,.step step pth⟩

end Classification.Decimal.PairCycle
end

-- Classification.Decimal.PairCycle.Local
section
namespace Classification.Decimal.PairCycle
open Ascend


/-- Each recursive call advances one step, or two if a dip occurs.
    At m=0 dips are forbidden. At m=14 each dip must clear the target
    in its next step, so the same test works for all larger m. -/
private def exitRowTest (c m : Nat) : Nat → Nat → Nat → Bool
  | 0,_,x => decide (100≤ x)
  | n+1,i,x =>
    if 100≤ x then true
    else decide (i<100) &&
      (if sum i≤ x+sum x+c then exitRowTest c m n (i+1) (x+sum x+c-sum i)
       else
         let r := sum i-(x+sum x+c)-1
         let cost := r+sum r+sum (i+1)+2
         decide (2≤ m) && decide (i+2≤100) && decide (r<100) &&
         decide (cost≤9*m+c) &&
         (if m=14 then decide (100+cost≤9*m+c)
          else exitRowTest c m n (i+2) (9*m+c-cost)))

private def first (c p i : Nat) :=
  (i+1+9+(if i%2=0 then p else 9-p)-c)%9

private instance {c p i x : Nat} : Decidable (PairCycle.Ready c p i x) := by
  unfold PairCycle.Ready
  infer_instance

/-- Exactly one residue modulo nine must be tested at each clock.
    Twelve consecutive candidates cover its representatives below 100. -/
private def rows (c p m : Nat) :=
  (List.range (if m=0 then 100 else Limit m+1)).all fun i =>
    (List.range 12).all fun k =>
      let x := first c p i+9*k
      (m==0 && !decide (PairCycle.Ready c p i x)) || exitRowTest c m 100 i x

private def tests (c p : Nat) :=
  rows c p 0 && (List.range' 2 13).all (fun m => rows c p m)

section



set_option maxHeartbeats 14000000 in
set_option maxRecDepth 4096 in
private theorem test06 : tests 0 6= true := by decide +kernel
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 4096 in
private theorem test13 : tests 1 3= true := by decide +kernel
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 4096 in
private theorem test16 : tests 1 6= true := by decide +kernel

end

variable {c p C i x m n : Nat}

private theorem tested (mode : Mode c p) (ord : m=0 ∨ (2≤ m ∧ m≤14))
    (tag : Tag c p i x) (time : i<(if m=0 then 100 else Limit m+1))
    (small : x<100) (ok : m=0 → PairCycle.Ready c p i x) :
    exitRowTest c m 100 i x= true := by
  have suite : tests c p= true := by
    rcases mode with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩
    · exact test06
    · exact test13
    exact test16
  rw [tests,Bool.and_eq_true,List.all_eq_true] at suite
  have h : rows c p m= true := by
    rcases ord with rfl|bounds
    · exact suite.1
    exact suite.2 m (List.mem_range'_1.mpr (by omega))
  have shift : first c p i+9*(x/9)= x := by
    unfold first
    unfold Tag at tag
    unfold Mode at mode
    split at tag <;> split <;> omega
  simp only [rows,List.all_eq_true,List.mem_range] at h
  have g := h i time (x/9) (by omega)
  rw [shift,Bool.or_eq_true] at g
  apply g.resolve_left
  intro bad
  rw [Bool.and_eq_true,beq_iff_eq] at bad
  have e := bad.2
  rw [decide_eq_true (ok bad.1)] at e
  contradiction

private theorem sound (align : 100 ∣ C)
    (bd : 2≤ m → ∃ M, PairCycle.Boundary C M ∧ (M= m ∨ m=14 ∧ 14≤ M))
    (time : i≤100) (g : exitRowTest c m n i x= true) : Reaches100 c C i x := by
  induction n generalizing i x with
  | zero =>
    rw [exitRowTest,decide_eq_true_eq] at g
    exact finish time g
  | succ n ih =>
    by_cases top : 100≤ x
    · exact finish time top
    rw [exitRowTest,if_neg top,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨ht,check⟩ := g
    have hx : x<100 := by omega
    have clock := localPrefix (n:=2) align ht
    have value := localPrefix (n:=2) align hx
    rw [digit ht] at clock
    rw [digit hx] at value
    split at check
    next pos =>
      obtain ⟨j,y,h,b,path⟩ := ih (by omega) check
      exact ⟨j,y,h,b,.step (by omega) path⟩
    next neg =>
      let r := sum i-(x+sum x+c)-1
      let cost := r+sum r+sum (i+1)+2
      change (decide (2≤ m) && decide (i+2≤100) && decide (r<100) &&
        decide (cost≤9*m+c) && (if m=14 then decide (100+cost≤9*m+c)
          else exitRowTest c m n (i+2) (9*m+c-cost)))= true at check
      simp only [Bool.and_eq_true,decide_eq_true_eq] at check
      obtain ⟨⟨⟨⟨hm,t⟩,hr⟩,pay⟩,later⟩ := check
      obtain ⟨M,⟨_,_,pos,drop⟩,matchM⟩ := bd hm
      have a := Ascend.boundary align pos drop
      have room := a.room (by omega)
      have below := a.below (by omega) r hr
      rw [digit hr] at below
      have clk := a.above (i+1) (by omega)
      rw [digit (by omega : i+1<100)] at clk
      have tail : Reaches100 c C (i+2) (9*M+c-cost) := by
        split at later
        next last =>
          rw [decide_eq_true_eq] at later
          exact finish t (by omega)
        next small =>
          rw [show M= m by omega]
          exact ih t later
      obtain ⟨j,y,h,b,path⟩ := tail
      refine ⟨j,y,h,b,.step (y:= C-1-r) ?_ (.step ?_ path)⟩
      · unfold r;omega
      rw [Nat.add_assoc C i 1]
      unfold cost at *;omega

theorem start100 {C c p i x : Nat} (mode : Mode c p) (align : 100 ∣ C)
    (tag : Tag c p i x) (lim : i<100) (good : PairCycle.Ready c p i x) :
    Reaches100 c C i x := by
  by_cases top : 100≤ x
  · exact finish (by omega) top
  exact sound align (by intro;omega) (by omega)
    (tested mode (m:=0) (.inl rfl) tag lim (by omega) (fun _ => good))

theorem return100 {C c p i x m : Nat} (mode : Mode c p) (bd : PairCycle.Boundary C m)
    (tag : Tag c p i x) (lim : i≤ Limit m) : Reaches100 c C i x := by
  have hm := bd.1
  have align : 100 ∣ C := Nat.dvd_trans (Nat.pow_dvd_pow 10 hm) bd.2.1
  have hi : i≤100 := by unfold Limit at lim;split at lim <;> omega
  by_cases top : 100≤ x
  · exact finish hi top
  have time : i<(if min m 14=0 then 100 else Limit (min m 14)+1) := by
    rw [if_neg (by omega : min m 14≠0)]
    unfold Limit at *
    split at lim <;> split <;> omega
  have g := tested mode (m:= min m 14) (by omega) tag time (by omega) (by intro;omega)
  exact sound align (fun _ => ⟨m,bd,by omega⟩) hi g

end Classification.Decimal.PairCycle
end

-- Classification.Decimal.PairCycle.Exit
section
namespace Classification.Decimal.PairCycle
open Ascend (Path Reaches100 chooseBoundary)

variable {m c p i j x y C E : Nat}

def Reached (C i x : Nat) := 100 ∣ C ∧ C≤ x ∧
  (i≤ C ∨ ∃ m, Boundary C m ∧ i≤ C+Limit m)

/-- If the position is ahead by a whole aligned block, use the highest
    differing digit to find a boundary whose next return we control. -/
theorem wait (mode : Mode c p) (tag : Tag c p i x) (align : 100 ∣ C) (early : i< C)
    (top : C≤ x) : ∃ B j y, B≤ x ∧ i< j ∧ Path c i x j y ∧ Reached B j y := by
  obtain ⟨m,hm,B,t,div,drop,eq,lt,high,dig⟩ := chooseBoundary align early top
  have bd : Boundary B m := ⟨hm,div,by omega,drop⟩
  obtain ⟨j,y,prog,lim,up,path⟩ := returnAt mode bd tag eq lt high dig
  exact ⟨B,j,y,high,prog,path,bd.aligned,up,.inr ⟨m,bd,lim⟩⟩

theorem nextBlock (mode : Mode c p) (tag : Tag c p i x)
    (reached : Reached C i x) (now : C≤ i) :
    ∃ j y, j≤ C+100 ∧ C+100≤ y ∧ Path c i x j y := by
  obtain ⟨align,high,delay⟩ := reached
  have ti := Nat.add_sub_of_le now
  have vx := Nat.add_sub_of_le high
  have localTag := Tag.shift (c:= c) (p:= p) (i:= i-C) (x:= x-C) align (by rw [ti,vx];exact tag)
  have hit : Reaches100 c C (i-C) (x-C) := by
    rcases delay with a|⟨m,bd,late⟩
    · apply start100 mode align localTag (by omega)
      have e : i-C=0 := by omega
      rw [e] at localTag ⊢
      unfold Tag at localTag
      rw [if_pos (by decide)] at localTag
      unfold Mode at mode
      unfold Ready;omega
    exact return100 mode bd localTag (by omega)
  unfold Reaches100 at hit
  rwa [ti,vx] at hit

theorem reach {i x C : Nat} (mode : Mode c p) (tag : Tag c p i x) (align : 100 ∣ E)
    (time : i≤ E) (r : Reached C i x) : ∃ j y, j≤ E ∧ E≤ y ∧ Path c i x j y := by
  by_cases done : E≤ x
  · exact ⟨i,x,time,done,.refl _ _⟩
  have bound {B : Nat} (b : 100 ∣ B) (low : B≤ x) : B+100≤ E := by omega
  have prog : ∃ B j y, i< j ∧ j≤ E ∧ Path c i x j y ∧ Reached B j y := by
    by_cases early : i< C
    · obtain ⟨B,j,y,lo,lt,q,g⟩ := wait mode tag r.1 early r.2.1
      have := bound g.1 lo
      refine ⟨B,j,y,lt,?_,q,g⟩
      rcases g.2.2 with t|⟨m,_,t⟩
      · omega
      unfold Limit at t;split at t <;> omega
    have le := bound r.1 r.2.1
    by_cases front : C+100≤ x
    · have g : i< C+100 := by
        rcases r.2.2 with t|⟨m,_,t⟩
        · omega
        unfold Limit at t;split at t <;> omega
      obtain ⟨B,j,y,lo,lt,q,h⟩ := wait mode tag
        (Nat.dvd_add r.1 (Nat.dvd_refl _)) g front
      have := bound h.1 lo
      refine ⟨B,j,y,lt,?_,q,h⟩
      rcases h.2.2 with t|⟨m,_,t⟩
      · omega
      unfold Limit at t;split at t <;> omega
    obtain ⟨j,y,t,top,q⟩ := nextBlock mode tag r (by omega)
    exact ⟨C+100,j,y,q.strict (by omega),by omega,q,Nat.dvd_add r.1 (Nat.dvd_refl _),top,.inl t⟩
  obtain ⟨B,j,y,lt,hi,path,next⟩ := prog
  obtain ⟨k,z,lim,up,last⟩ := reach (i:= j) (x:= y) (C:= B) mode (tag.path mode path) align hi next
  exact ⟨k,z,lim,up,path.trans last⟩
termination_by E-i
decreasing_by omega

theorem existsBoundary (align : 100 ∣ C) (pos : 0< C) : ∃ m, Boundary C m := by
  obtain ⟨m,hm,B,t,div,drop,eq,_,high,_⟩ :=
    chooseBoundary (x:= C) align (by omega : C-1< C) (Nat.le_refl _)
  rw [show B= C by omega] at div drop
  exact ⟨m,hm,div,pos,drop⟩

/-- This includes every starting clock in the two exit criteria.
    The target may be any positive multiple of one hundred. -/
theorem exit (mode : Mode c p) (tag : Tag c p i x) (align : 100 ∣ E)
    (time : i≤ E) (good : Ready c p i x) :
    ∃ j y, j≤ E ∧ E≤ y ∧ Path c i x j y := by
  have ge : i≤ x := by have := good.1;unfold Mode at mode;omega
  by_cases done : E≤ x
  · exact ⟨i,x,time,done,.refl _ _⟩
  let C := 100*(i/100)
  have div : 100 ∣ C := Nat.dvd_mul_right _ _
  have t : C≤ i ∧ i< C+100 := by unfold C;omega
  have top : C+100≤ E := by omega
  have ti := Nat.add_sub_of_le t.1
  have vx := Nat.add_sub_of_le (Nat.le_trans t.1 ge)
  have ph := Tag.shift (c:= c) (p:= p) (i:= i-C) (x:= x-C) div (by rw [ti,vx];exact tag)
  have block : Reaches100 c C (i-C) (x-C) := by
    by_cases late : 0< C ∧ i-C≤10
    · obtain ⟨m,bd⟩ := existsBoundary div late.1
      exact return100 mode bd ph (by unfold Limit;split <;> omega)
    apply start100 mode div ph (by omega)
    unfold Ready at *;omega
  unfold Reaches100 at block
  rw [ti,vx] at block
  obtain ⟨j,y,lim,high,q⟩ := block
  have next : Reached (C+100) j y := ⟨Nat.dvd_add div (Nat.dvd_refl _),high,.inl lim⟩
  obtain ⟨k,z,stop,up,r⟩ := reach mode (tag.path mode q) align (by omega) next
  exact ⟨k,z,stop,up,q.trans r⟩

end Classification.Decimal.PairCycle
end

-- PairRows
section
-- Cho, Classification.Decimal.PairCycle.Front

namespace Classification.Decimal.PairCycle
open ZeroCycle.Short

/- Write A=10^(n+1), Q=10^n. At the front of a row a small
    offset follows the reverse ceiling. The alternative tracks
    its distance from 3Q in a nonnegative comparison. -/
namespace PairFront


structure Roof (n : Nat) (f : Nat → Nat) : Prop where
  low : ∀ t, 9*(n+1)+7≤ f t
  high : ∀ t, f t≤10*(n+1)
  next : ∀ t x, x≤ f (t+1) → x+D.s x+7≤ f t+D.s t

theorem roofs : ∃ L, ∀ n≥ L, ∃ f, Roof n f := by
  obtain ⟨T,est⟩ := Reverse.sharp D 7 2
  refine ⟨T+64,?_⟩
  intro n hn
  obtain ⟨E,lim,rev⟩ := est (9*(n+1)+7) (by omega)
  change 100*E≤9*(n+1)+7 at lim
  obtain ⟨f,g⟩ := rev 7 (by decide)
  refine ⟨f,fun t => (g t).1,fun t => ?_,?_⟩
  · have := (g t).2.1;omega
  intro t x hx
  have b := (g t).2.2 x hx (by intro bad;cases bad)
  unfold Radix.F at b;omega


end PairFront
end Classification.Decimal.PairCycle
end

section
-- Cho, Classification.Decimal.PairCycle.Sort.Defs

namespace Classification.Decimal.PairCycle.Sort
open Clock

def Signed (c p i : Nat) (w : Int) :=
  (p=3 ∨ p=6) ∧ (w-(i:Int)+c-1)%9= if i%2=0 then (p:Int) else 9-(p:Int)

structure Scale (h : Nat) (f : Nat → Nat) : Prop where
  big : 96≤ h
  low : ∀ t, 9*h+7≤ f t
  high : ∀ t, f t≤10*h
  next : ∀ t x, x≤ f (t+1) → x+D.s x+7≤ f t+D.s t

structure State (h : Nat) (f : Nat → Nat) (c p i : Nat) (w : Int) : Prop where
  coeff : c≤3
  time : i≤10^h
  top : w<((10^h:Nat):Int)
  floor : -1-w≤(f (10^h-1-i):Int)
  endFloor : i=10^h → -1-w≤((9*h+7:Nat):Int)
  tag : Signed c p i w

def Walk (h c i : Nat) (w : Int) (j : Nat) (z : Int) :=
  D.Reaches (drift D h c) (pos D h i w) (pos D h j z)

variable {h c p i j k : Nat} {w z v : Int} {f : Nat → Nat}

theorem Walk.refl (h c i w) : Walk h c i w i w := D.reachRefl _ _

theorem Walk.trans (a : Walk h c i w j z) (b : Walk h c j z k v) :
    Walk h c i w k v := D.reachTrans a b

theorem State.valid (s : Scale h f) (g : State h f c p i w) : Valid D h w := by
  have := s.high (10^h-1-i)
  have := g.floor
  have : 300*h+600<10^h := Reverse.growth D _ (by have := s.big;omega)
  exact ⟨by change -((10^h:Nat):Int)≤ w;omega,g.top⟩

theorem Signed.tag (a : Signed c p i w) (pos : 0≤ w) : Tag c p i w.toNat := by
  unfold Tag
  obtain ⟨_,t⟩ := a
  split at t <;> split <;> omega

theorem scales : ∃ L, ∀ h≥ L, ∃ f, Scale h f := by
  obtain ⟨T,g⟩ := PairFront.roofs
  refine ⟨T+96,?_⟩
  intro h hh
  obtain ⟨n,rfl⟩ : ∃ n, h= n+1 := ⟨h-1,by omega⟩
  obtain ⟨f,b⟩ := g n (by omega)
  exact ⟨f,by omega,b.low,b.high,b.next⟩


theorem Scale.fit (s : Scale h f) (hc : c≤3) : 9*h+c≤10^h := by
  have g : 300*h+600<10^h := Reverse.growth D _ (by have := s.big;omega)
  omega

theorem walkMove (s : Scale h f) (g : State h f c p i w) (_lt : i<10^h)
    (a : Move D h c i w j z) : Walk h c i w j z := by
  refine ⟨1,?_⟩
  exact moveStep D (s.fit g.coeff) a

theorem shortDigits {h x : Nat} (hh : 64≤ h) (small : x≤81*h) : D.s x≤ h := by
  let p := h/9-1
  have g : 300*p+600<10^p := Reverse.growth D p (by unfold p;omega)
  have bound : x<10^(p+1) := by rw [Nat.pow_succ];unfold p at *;omega
  have low : D.s x≤9*(p+1) := D.lowDigits (p+1) x bound
  unfold p at *;omega

end Classification.Decimal.PairCycle.Sort
end

section
-- Cho, Classification.Decimal.PairCycle.Sort.Step

namespace Classification.Decimal.PairCycle.Sort
open Clock

variable {h c p i : Nat} {w : Int} {f : Nat → Nat}

/-- The tentative output doubles the signed comparison phase, including
    a step whose input lies below the boundary. -/
private theorem signedTrial (tag : Signed c p i w) :
    Signed c p (i+1) (trial D h c i w) := by
  have e : (trial D h c i w-((i+1:Nat):Int)+c-1)%9=
      2*((w-i+c-1)%9)%9 := by
    rw [trial]
    split
    · have := residue w.toNat
      have := residue i
      omega
    change (w+(9*h:Nat)+c-D.s (-1-w).toNat-D.s (i+1)-((i+1:Nat):Int)+c-1)%9=_
    have := residue (-1-w).toNat
    have := residue (i+1)
    omega
  obtain ⟨mode,a⟩ := tag
  refine ⟨mode,?_⟩
  rw [e,a]
  split <;> split <;> omega

/-- For negative inputs the digit sum charged to the step is that
    of i+1, so the complementary clock is indexed by P−1−(i+1).
    The very last step is estimated separately. -/
private theorem floorTrial (s : Scale h f) (g : State h f c p i w) (lt : i<10^h) :
    -1-trial D h c i w≤(f (10^h-1-(i+1)):Int) ∧
    (i+1=10^h → -1-trial D h c i w≤((9*h+7:Nat):Int)) := by
  have low := s.low (10^h-1-(i+1))
  by_cases pos : 0≤ w
  · rw [trial,if_pos pos]
    have : D.s i≤9*h := D.lowDigits h _ lt
    omega
  have bound := g.floor
  let x := (-1-w).toNat
  have hx : x≤ f (10^h-1-i) := by unfold x;omega
  have eq : -1-trial D h c i w=(x:Int)+D.s x+D.s (i+1)-(9*h:Nat)-c := by
    rw [trial,if_neg pos]
    change -1-(w+(9*h:Nat)+c-D.s x-D.s (i+1))=_
    unfold x;omega
  rw [eq]
  by_cases last : i+1=10^h
  · have := s.high (10^h-1-i)
    have small := shortDigits (by have := s.big;omega : 64≤ h) (by omega : x≤81*h)
    have cost : D.s (i+1)=1 := by rw [last];exact D.powSum _
    omega
  let t := 10^h-1-(i+1)
  have clock : D.s t+D.s (i+1)=9*h := D.complement h _ (by change i+1<10^h;omega)
  rw [show 10^h-1-i= t+1 by unfold t;omega] at hx
  have := s.next t x hx
  change _≤(f t:Int) ∧ _
  omega

theorem advance (s : Scale h f) (g : State h f c p i w) (lt : i<10^h)
    (small : trial D h c i w<((10^h:Nat):Int)) :
    State h f c p (i+1) (trial D h c i w) := by
  have b := floorTrial s g lt
  exact ⟨g.coeff,lt,small,b.1,b.2,signedTrial g.tag⟩

theorem repeatRow (s : Scale h f) (g : State h f c p i w) (lt : i<10^h)
    (hit : (10^h:Nat)≤ trial D h c i w) :
    State h f c (9-p) i (trial D h c i w-(10^h:Nat)) := by
  have big : 300*h+600<10^h := Reverse.growth D _ (by have := s.big;omega)
  have fit : 9*h+c≤10^h := by have := g.coeff;omega
  have small := (repeatSmall D fit (State.valid s g) hit).2.2.2.2
  refine ⟨g.coeff,g.time,small,by omega,by intro;omega,?_⟩
  obtain ⟨a,b⟩ := signedTrial (h:= h) g.tag
  have := power h
  refine ⟨by omega,?_⟩
  split at b <;> split <;> omega


theorem switch (s : Scale h f) (g : State h f (c+1) p (10^h) w) :
    State h f c p 0 w := by
  have endp := g.endFloor rfl
  have := s.low (10^h-1-0)
  have pos : 0<10^h := D.pow_pos _
  refine ⟨by have := g.coeff;omega,Nat.zero_le _,g.top,by omega,by intro;omega,?_⟩
  have even : 10^h%2=0 := by
    rw [show 10^h=10*10^(h-1) by rw [← Nat.pow_succ',show (h-1).succ= h by have := s.big;omega]]
    omega
  obtain ⟨a,b⟩ := g.tag
  rw [if_pos even] at b
  have := power h
  exact ⟨a,by rw [if_pos (by decide : 0%2=0)];omega⟩

end Classification.Decimal.PairCycle.Sort
end

section
-- Cho, Classification.Decimal.PairCycle.Sort.Size

namespace Classification.Decimal.PairCycle.Sort
open Clock
open Envelope (Track)

def floor (h : Nat) := 10^(h/10)
def cut (h : Nat) := 10^(2*(h/10)+10)
def peak (h : Nat) := 2*10^(h/10+4)

variable {h c p i j x y : Nat} {w : Int} {f : Nat → Nat}

theorem ample (s : Scale h f) :
    11*h+10≤ floor h ∧ floor h≤ peak h ∧ peak h<10^(h/5) ∧ 10^(h/5)<10^h ∧
    2*floor h+(9*h+3)*cut h<10^(h-1) := by
  have hh := s.big
  let b := h/10
  have fit : 9≤ b ∧ h≤10*b+9 ∧ b+4< h/5 ∧ 3*b+11≤ h-1 := by unfold b;omega
  have size : 300*b+600<10^b := Reverse.growth D _ (by omega)
  have bigger : 10^b≤10^(b+4) := D.pow_mono (by omega : b≤ b+4)
  have small : 2*10^(b+4)<10^(h/5) := D.double (by omega : b+4< h/5)
  have big : 10^(h/5)<10^h := D.powStrict (by omega : h/5< h)
  have count := Nat.mul_le_mul_right (cut h) (by omega : 9*h+3≤10^b)
  have e : 10^b*cut h=10^(3*b+10) := by
    unfold cut;rw [← Nat.pow_add,show b+(2*(h/10)+10)=3*b+10 by unfold b;omega]
  rw [e] at count
  have : 10^b≤10^(3*b+10) := D.pow_mono (by omega : b≤3*b+10)
  have lim : 10^(3*b+11)≤10^(h-1) := D.pow_mono (by omega : 3*b+11≤ h-1)
  rw [show 10^(3*b+11)=10*10^(3*b+10) from Nat.pow_succ'] at lim
  change 11*h+10≤10^b ∧ 10^b≤2*10^(b+4) ∧ 2*10^(b+4)<10^(h/5) ∧
    10^(h/5)<10^h ∧ 2*10^b+(9*h+3)*cut h<10^(h-1)
  omega

theorem gain (g : State h f c p i w) :
    (trial D h c i w).toNat≤ w.toNat+(9*h+3) := by
  have top := g.top
  have := g.coeff
  have pos : 0<10^h := D.pow_pos _
  have : D.s w.toNat≤9*h := D.lowDigits h _ (by change _<10^h;omega)
  rw [trial];split
  · omega
  change (w+(9*h:Nat)+c-D.s (-1-w).toNat-D.s (i+1)).toNat≤_
  omega


end Classification.Decimal.PairCycle.Sort
end

-- PairRun
namespace Classification.Decimal.PairCycle.Sort
open Clock

def Advance (h : Nat) (f : Nat → Nat) :=
  ∀ {c p i : Nat} {w : Int}, State h f c p i w → i<10^h →
    trial D h c i w<((10^h:Nat):Int) →
    State h f c p (i+1) (trial D h c i w) ∧ Walk h c i w (i+1) (trial D h c i w)



variable {h c p i j k x y : Nat} {w z v : Int} {f : Nat → Nat}

theorem advancing (s : Scale h f) : Advance h f := by
  intro c p i w g lt small
  exact ⟨advance s g lt small,walkMove s g lt (.advance (g.valid s) small)⟩

def Reset (h : Nat) (f : Nat → Nat) (c p i : Nat) (w : Int) (j : Nat) :=
  j<10^h ∧ ∃ x : Nat, x≤9*h+3 ∧ State h f c (9-p) j (x:Nat) ∧ Walk h c i w j (x:Nat)

theorem reset (s : Scale h f) (g : State h f c p i w) (lt : i<10^h)
    (hit : (10^h:Nat)≤ trial D h c i w) : Reset h f c p i w i := by
  have co := g.coeff
  have := ample s
  have fit : 9*h+c≤10^h := by omega
  have small := repeatSmall D fit (g.valid s) hit
  let v := trial D h c i w-(10^h:Nat)
  have low : 0≤ v := small.2.1
  have hi : v<((9*h+c:Nat):Int) := small.2.2.1
  refine ⟨lt,v.toNat,by omega,?_⟩
  rw [Int.toNat_of_nonneg low]
  exact ⟨repeatRow s g lt hit,walkMove s g lt (.repeatRow (g.valid s) hit)⟩

theorem Reset.prepend (path : Walk h c i w j z) (a : Reset h f c p j z k) :
    Reset h f c p i w k := by
  obtain ⟨lt,x,sm,b,r⟩ := a
  exact ⟨lt,x,sm,b,path.trans r⟩


/- A stretch ends before any repeated row. We retain all intermediate
   values implicitly so an exact lower path can be compared with it. -/
inductive Stretch (h c : Nat) : Nat → Int → Nat → Int → Prop
  | done (i : Nat) (w : Int) : Stretch h c i w i w
  | next {i : Nat} {w : Int} {j : Nat} {z : Int} (small : trial D h c i w<((10^h:Nat):Int))
      (tail : Stretch h c (i+1) (trial D h c i w) j z) :
      Stretch h c i w j z

theorem Stretch.order (r : Stretch h c i w j z) : i≤ j := by
  induction r <;> omega

theorem Stretch.same (r : Stretch h c i w j z) (e : i= j) : w= z := by
  cases r with
  | done => rfl
  | next _ tail => have := tail.order;omega

theorem Stretch.first (r : Stretch h c i w j z) (t : i< j) :
    trial D h c i w<((10^h:Nat):Int) ∧
    Stretch h c (i+1) (trial D h c i w) j z := by
  cases r with
  | done => omega
  | next sm tail => exact ⟨sm,tail⟩

theorem Stretch.split (r : Stretch h c i w j z) (a : i≤ k) (b : k≤ j) :
    ∃ y, Stretch h c i w k y ∧ Stretch h c k y j z := by
  induction r with
  | done =>
    obtain rfl : k=_ := Nat.le_antisymm b a
    exact ⟨_,.done _ _,.done _ _⟩
  | @next i w j z sm tail ih =>
    by_cases e : i= k
    · subst k;exact ⟨w,.done _ _,.next sm tail⟩
    obtain ⟨y,l,t⟩ := ih (by omega) b
    exact ⟨y,.next sm l,t⟩

theorem Stretch.trans (r : Stretch h c i w j z) (t : Stretch h c j z k v) :
    Stretch h c i w k v := by
  induction r with
  | done => exact t
  | next sm _ ih => exact .next sm (ih t)

theorem Stretch.follow (r : Stretch h c i w j z) (s : Scale h f)
    (g : State h f c p i w) (hi : j≤10^h) :
    State h f c p j z ∧ Walk h c i w j z := by
  induction r with
  | done => exact ⟨g,.refl _ _ _ _⟩
  | @next i w j z sm tail ih =>
    have lt : i<10^h := by have := tail.order;omega
    obtain ⟨b,q⟩ := advancing s g lt sm
    obtain ⟨e,u⟩ := ih b hi
    exact ⟨e,q.trans u⟩

def Crash (h c i : Nat) (w : Int) (j : Nat) :=
  ∃ z, Stretch h c i w j z ∧ (10^h:Nat)≤ trial D h c j z

theorem Crash.reset (r : Crash h c i w j) (s : Scale h f) (g : State h f c p i w)
    (lt : j<10^h) : Reset h f c p i w j := by
  obtain ⟨z,t,hit⟩ := r
  obtain ⟨e,q⟩ := t.follow s g (by omega)
  exact (Sort.reset s e lt hit).prepend q


theorem Crash.fresh (r : Crash h c i w j) (s : Scale h f) (g : State h f c p i w)
    (lt : j<10^h) :
    ∃ x : Nat, x≤9*h+3 ∧ x+1≤ c+D.s (10^h-1-j) ∧
      State h f c (9-p) j x ∧ Walk h c i w j x := by
  obtain ⟨z,t,hit⟩ := r
  obtain ⟨e,q⟩ := t.follow s g (by omega)
  have co := e.coeff
  obtain ⟨pos,lo,hi,_⟩ := repeatSmall D (s.fit co) (e.valid s) hit
  let u := trial D h c j z-(10^h:Nat)
  change 0≤ u at lo
  change u<((9*h+c:Nat):Int) at hi
  refine ⟨u.toNat,by omega,?_,?_⟩
  · have ds : D.s (10^h-1-j)+D.s j=9*h := D.complement h _ lt
    have top := e.top
    have ds' : D.s z.toNat≤9*h := D.lowDigits h _ (by change _<10^h;omega)
    have id : u= z+D.s z.toNat+(c:Nat)-D.s j-(10^h:Nat) := by
      unfold u;rw [trial,if_pos pos]
    omega
  rw [Int.toNat_of_nonneg lo]
  exact ⟨repeatRow s e lt hit,q.trans (walkMove s e lt (.repeatRow (e.valid s) hit))⟩

theorem firstPart {i : Nat} {w : Int} (le : i≤ k) :
    (∃ z, Stretch h c i w k z) ∨ (∃ j, i≤ j ∧ j< k ∧ Crash h c i w j) := by
  by_cases eq : i= k
  · subst k;exact .inl ⟨_,.done _ _⟩
  by_cases hit : (10^h:Nat)≤ trial D h c i w
  · exact .inr ⟨i,by omega,by omega,w,.done _ _,hit⟩
  rcases firstPart (w:= trial D h c i w) (by omega : i+1≤ k) with
    ⟨z,r⟩|⟨j,lo,b,z,r,a⟩
  · exact .inl ⟨z,.next (by omega) r⟩
  exact .inr ⟨j,by omega,b,z,.next (by omega) r,a⟩
termination_by k-i
decreasing_by omega

/-- Earlier reset times can be discarded once the resulting small state
    satisfies the invariant of interest. -/
theorem lastPart {i p : Nat} {w : Int} (s : Scale h f)
    (good : Nat → Nat → Int → Prop) (g : State h f c p i w) (start : good p i w)
    (next : ∀ {p i w j}, State h f c p i w → good p i w → i≤ j → j<10^h →
      Crash h c i w j → ∀ x : Nat, x≤9*h+3 → x+1≤ c+D.s (10^h-1-j) →
        State h f c (9-p) j x → good (9-p) j x) :
    ∃ a y q z, State h f c q a y ∧ good q a y ∧ Walk h c i w a y ∧
      Stretch h c a y (10^h) z := by
  rcases firstPart (h:= h) (c:= c) (w:= w) g.time with ⟨z,r⟩|⟨j,lo,hi,b⟩
  · exact ⟨i,w,p,z,g,start,.refl _ _ _ _,r⟩
  obtain ⟨x,cap,clip,state,path⟩ := b.fresh s g hi
  have gap : i= j → 9*h+3< w.toNat := by
    intro e
    subst j
    obtain ⟨z,t,hit⟩ := b
    rw [← t.same rfl] at hit
    have huge : 300*h+600<10^h := Reverse.growth D _ (by have := s.big;omega)
    have := gain g
    omega
  obtain ⟨a,y,q,z,v,a₀,r,t⟩ :=
    lastPart s good state (next g start lo hi b x cap clip state) next
  exact ⟨a,y,q,z,v,a₀,path.trans r,t⟩
termination_by (10^h-i, if w.toNat≤9*h+3 then (0:Nat) else 1)
decreasing_by
  by_cases e : i= j
  · subst j
    have := gap rfl
    apply Prod.Lex.right
    split_ifs <;> omega
  · apply Prod.Lex.left;omega

theorem entry {u : Nat} (s : Scale h f) (hc : c≤3)
    (size : u≤10^h+9*h+7)
    (tag : (u+drift D h c)%9=3 ∨ (u+drift D h c)%9=6) :
    ∃ p, State h f c p 0 ((10^h:Nat)-1-(u:Int)) := by
  have big : 300*h+600<10^h := Reverse.growth D _ (by have := s.big;omega)
  have lo := s.low (10^h-1-0)
  have r := power h
  change (u+(10^h-9*h-c))%9=3 ∨ (u+(10^h-9*h-c))%9=6 at tag
  refine ⟨9-((u+(10^h-9*h-c))%9),hc,by omega,by omega,by omega,by intro;omega,?_⟩
  unfold Signed
  rw [if_pos (by decide : 0%2=0)]
  omega

end Classification.Decimal.PairCycle.Sort

-- PairLag
section
-- Cho, Classification.Decimal.ScanData

namespace Classification.Decimal.Envelope

/-- The greatest argument with the given residue in the previous
    thousand, or zero if there is no previous thousand. -/
def prior (z : Nat) := z-9*((z%1000)/9+1)
def score (z : Nat) := max (z+dig z) (prior z+dig (prior z))

def cut (v c i q : Nat) := v-(v+c+q+8*(i+1))%9
def boundStep (c H i q y : Nat) := score (cut (max H y) c i q)+c-dig i


end Classification.Decimal.Envelope
end

section
-- Cho, Classification.Decimal.Scan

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


end Classification.Decimal.Envelope
end

section
-- Cho, Classification.Decimal.Floors
namespace Classification.Decimal.Envelope

theorem growth (p : Nat) (g : 3≤ p) : 27*p+130≤10^p := by
  induction p with
  | zero => omega
  | succ p ih =>
    by_cases h : 3≤ p
    · have := ih h
      rw [Nat.pow_succ];omega
    rw [show p=2 by omega];decide


end Classification.Decimal.Envelope
end

section
-- Cho, Classification.Decimal.Lag.Tail
namespace Classification.Decimal.Lag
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
end Classification.Decimal.Lag
end

section
-- Cho, Classification.Decimal.Gate.Catch
namespace Classification.Decimal.PairCycle
theorem splitDigits  {n J u : Nat} (div : 10^n ∣ J) (lt : u<10^n) :
    D.s (J+u)= D.s J+D.s u := by
  obtain ⟨q,h⟩ := div
  have g : D.s (q*10^n+0)= D.s q+D.s 0 := D.prefixSum q n 0 (D.pow_pos _)
  rw [D.s_zero,Nat.add_zero,Nat.add_zero] at g
  rw [h,Nat.mul_comm _ q,g];exact D.prefixSum q n _ lt
end Classification.Decimal.PairCycle
end

section
-- Cho, Classification.Decimal.PairCycle.Track

namespace Classification.Decimal.PairCycle
open Envelope

/-- The phase used here has the opposite sign to Envelope.phase. -/
def Stamp (p c d i x : Nat) :=
  (p=3 ∨ p=6) ∧ phase c d i x=(if i%2=0 then 9-p else p)

def Weak (p d : Nat) := p=3 ∨ (p=6 ∧ 1≤ d)

def Bound (p c d N H V W : Nat) :=
  ∀ {i j x y}, j≤ N → x≤ H → Stamp p c d i x → Track c d i x j y →
    y≤ V ∧ (j= N → y≤ W)

def Block (p c d J L B H V W : Nat) :=
  ∀ ⦃i j x y⦄, J≤ i → j≤ J+L → x≤ B+H → Stamp p c d i x → Track c d i x j y →
    y≤ B+V ∧ (j= J+L → y≤ B+W)

variable {p c d i j x y : Nat}

theorem Stamp.step (g : Stamp p c d i x)
    (eq : phase c d (i+1) y=2*phase c d i x%9) : Stamp p c d (i+1) y := by
  obtain ⟨s,a⟩ := g
  refine ⟨s,?_⟩
  rw [eq,a]
  split <;> split <;> omega

theorem Stamp.last (g : Stamp p c d i x) (t : Track c d i x j y) : Stamp p c d j y := by
  induction t with
  | start => exact g
  | step _ _ eq ih => exact ih.step eq

theorem Stamp.tag (g : Stamp p c 0 i x) : Tag c p i x := by
  obtain ⟨a,b⟩ := g
  unfold Tag
  unfold phase at b
  split at b <;> split <;> omega

theorem ofTag (a : p=3 ∨ p=6) (g : Tag c p i x) : Stamp p c 0 i x := by
  unfold Tag at g
  refine ⟨a,?_⟩
  unfold phase
  split at g <;> split <;> omega

end Classification.Decimal.PairCycle
end

section
-- Cho, Classification.Decimal.PairCycle.Blocks

namespace Classification.Decimal.PairCycle
open Envelope (Track excessPhase originPhase removeClock)

variable {p c d i j x y c' d' B H V W n Q J L R : Nat}

/-- A nonempty decimal suffix makes the removed clock prefix even,
    preserving the position in the alternating pair. -/
theorem Stamp.removeClock (tag : Stamp p c d (Q*10^n+i) x) (hn : 1≤ n) :
    Stamp p c (d+D.s Q) i x := by
  have even : 2 ∣ Q*10^n :=
    Nat.dvd_mul_left_of_dvd (Nat.dvd_trans (by decide : 2 ∣ 10^1)
      (Nat.pow_dvd_pow 10 hn)) Q
  unfold Stamp at tag
  rw [originPhase,show (Q*10^n+i)%2= i%2 by omega] at tag
  exact tag

theorem Stamp.excess (tag : Stamp p c d i x) (balance : c'+d= c+D.s B+d')
    (top : B≤ x) : Stamp p c' d' i (x-B) := by
  unfold Stamp at tag
  rw [excessPhase balance top] at tag
  exact tag

/-- Use the last entry above B. Subadditivity suffices above the
    threshold, even when the excess spans more than one suffix. -/
theorem excess (balance : c'+d= c+D.s B+d')
    (inject : ∀ z< B, z+D.s z+c≤ B+H+d)
    (small : x≤ B+H) (tag : Stamp p c d i x)
    (path : Track c d i x j y) (top : B≤ y) :
    ∃ k v, v≤ H ∧ Stamp p c' d' k v ∧ Track c' d' k v j (y-B) := by
  induction path with
  | start =>
    exact ⟨i,x-B,by omega,tag.excess balance top,.start⟩
  | @step t v w past step e ih =>
    by_cases before : v< B
    · have b := inject v before
      have g := tag.last (Track.step past step e)
      exact ⟨t+1,w-B,by omega,g.excess balance top,.start⟩
    have low : B≤ v := by omega
    obtain ⟨k,z,sz,h,r⟩ := ih low
    have b := D.subadd B (v-B)
    rw [Nat.add_sub_of_le low] at b
    rw [excessPhase balance top,excessPhase balance low] at e
    exact ⟨k,z,sz,h,.step r (by omega) e⟩

theorem translate (hn : 1≤ n) (balance : c'+(d+D.s Q)= c+D.s B+d')
    (inject : ∀ z< B, z+D.s z+c≤ B+H+(d+D.s Q))
    (g : Bound p c' d' (10^n) H V W) :
    Block p c d (Q*10^n) (10^n) B H V W := by
  intro i j x y hi hj small tag path
  by_cases top : B≤ y
  · have lo := path.time
    have hp : Track c d (Q*10^n+(i-Q*10^n)) x (Q*10^n+(j-Q*10^n)) y := by
      rw [Nat.add_sub_of_le hi,Nat.add_sub_of_le (by omega)]
      exact path
    have tagged : Stamp p c (d+D.s Q) (i-Q*10^n) x := by
      apply Stamp.removeClock (Q:= Q) (n:= n) _ hn
      rw [Nat.add_sub_of_le hi];exact tag
    obtain ⟨k,z,sz,t,r⟩ := excess balance inject small tagged (removeClock hp (by omega)) top
    have b := g (by omega) sz t r
    exact ⟨by omega,fun e => by have := b.2 (by omega);omega⟩
  omega

/-- Join n+1 adjacent clock blocks. The origins of the position
    windows can stay fixed (R=0) or advance at a fixed speed. -/
theorem concat (step : W≤ R+H)
    (blocks : ∀ t≤ n, Block p c d (J+t*L) L (B+t*R) H V W) :
    Block p c d J ((n+1)*L) B H (n*R+V) (n*R+W) := by
  induction n with
  | zero =>
    simpa only [Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.one_mul] using
      blocks 0 (Nat.le_refl _)
  | succ n ih =>
    have left := ih (fun t ht => blocks t (by omega))
    have right := blocks (n+1) (by omega)
    intro i j x y hi hj hx tag path
    rw [Nat.succ_mul (n+1),← Nat.add_assoc J] at hj ⊢
    by_cases late : J+(n+1)*L≤ i
    · have u := right late hj (by omega) tag path
      rw [Nat.add_assoc B,Nat.add_assoc B] at u
      exact u
    by_cases early : j< J+(n+1)*L
    · have b := left hi (by omega) hx tag path
      rw [Nat.succ_mul n R]
      omega
    obtain ⟨z,l,r⟩ := path.cutAt (by omega : i≤ J+(n+1)*L) (by omega)
    have lim := (left hi (Nat.le_refl _) hx tag l).2 rfl
    have u := right (Nat.le_refl _) hj (by rw [Nat.succ_mul n R];omega) (tag.last l) r
    rw [Nat.add_assoc B,Nat.add_assoc B] at u
    exact u

/-- A peak and return estimate on a word works at every longer
    power of ten, uniformly over the additional clock cost. -/
theorem extendPower {m : Nat} (pos : 1≤ n) (hm : n≤ m)
    (localRule : ∀ b, Bound p c (d+b) (10^n) H V H) :
    Bound p c d (10^m) H V H := by
  let t := 10^(m-n)-1
  have size : (t+1)*10^n=10^m := by
    unfold t
    rw [Nat.sub_add_cancel (Nat.pow_pos (by decide : 0<10)),← Nat.pow_add,
      Nat.sub_add_cancel hm]
  have blocks (q : Nat) (_ : q≤ t) :
      Block p c d (0+q*10^n) (10^n) (0+q*0) H V H := by
    rw [Nat.zero_add,Nat.mul_zero,Nat.zero_add]
    apply translate (c':= c) (d':= d+D.s q) pos _ _ (localRule _)
    · rw [D.s_zero];omega
    intro;omega
  have g := concat (R:=0) (by omega) blocks
  rw [size,Nat.mul_zero,Nat.zero_add,Nat.zero_add] at g
  intro i j x y time hx tag path
  have e := g (Nat.zero_le i) (by omega) (by omega) tag path
  simpa only [Nat.zero_add] using e

end Classification.Decimal.PairCycle
end

section
-- Cho, Classification.Decimal.PairCycle.Peak

namespace Classification.Decimal.PairCycle
open Envelope (Track previous)

variable {a c d i j x y H V W k q n m : Nat}

theorem Weak.add (w : Weak a d) (b : Nat) : Weak a (d+b) := by
  unfold Weak at *;omega

/-- Once each remaining clock prefix pays for the excess, concatenate
    aligned words. The initial clock may lie inside the first word. -/
theorem suffix {B : Nat} (pos : 1≤ n) (len : n≤ m) (later : q<10^(m-n))
    (inject : ∀ u< B, u+D.s u+c≤ B+H+d)
    (charge : ∀ t, q≤ t → t<10^(m-n) →
      ∃ b, b+(c+D.s B)= d+D.s t ∧ Weak a b)
    (bound : ∀ b, Weak a b → Bound a 0 b (10^n) H V H) :
    Block a c d (q*10^n) (10^m-q*10^n) B H V H := by
  let z := 10^(m-n)-q-1
  have span : q*10^n+(z+1)*10^n=10^m := by
    rw [← Nat.add_mul,show q+(z+1)=10^(m-n) by unfold z;omega,← Nat.pow_add,Nat.sub_add_cancel len]
  have family (t : Nat) (ht : t≤ z) :
      Block a c d (q*10^n+t*10^n) (10^n) (B+t*0) H V H := by
    rw [Nat.mul_zero,Nat.add_zero,← Nat.add_mul]
    obtain ⟨b,e,w⟩ := charge (q+t) (by omega) (by unfold z at ht;omega)
    apply translate pos _ _ (bound b w)
    · omega
    intro u hu;have := inject u hu;omega
  have r := concat (R:=0) (by omega) family
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at r
  rw [show 10^m-q*10^n=(z+1)*10^n by omega]
  exact r

theorem peak {B : Nat} (pivot : x≤ B) (time : j≤10^m)
    (tag : Stamp a c d i x) (path : Track c d i x j y)
    (early : ∀ t v, Track c d i x t v → t≤ q → v≤ B)
    (tail : Block a c d (q) (10^m-(q)) B H V H) :
    y≤ B+V := by
  by_cases late : q≤ i
  · exact (tail late (by omega) (by omega) tag path).1
  by_cases stop : j≤ q
  · have := early _ _ path stop;omega
  obtain ⟨v,l,r⟩ := path.cutAt (by omega : i≤ q) (by omega)
  have := early _ _ l (Nat.le_refl _)
  exact (tail (Nat.le_refl _) (by omega) (by omega) (tag.last l) r).1

/-- If the last V steps strictly decrease whenever their output is
    above B+W, a peak bound B+V forces the final bound B+W. -/
theorem drain {B N : Nat}
    (initial : H≤ B+W)
    (cap : ∀ ⦃i j x y⦄, j≤ N → x≤ H → Stamp a c d i x → Track c d i x j y → y≤ B+V)
    (fall : ∀ t v z, t< N → N≤ t+V → v≤ B+V → B+W< z →
      z+D.s t+d≤ v+D.s v+c → z< v)
    (small : x≤ H) (tag : Stamp a c d i x) (p : Track c d i x N y) :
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

end Classification.Decimal.PairCycle
end

section
-- Cho, Classification.Decimal.PairCycle.Floors

namespace Classification.Decimal.PairCycle
open Envelope (Track growth)
variable {a d p n H V : Nat}

private theorem lastDigits {t m k : Nat} (time : t<10^m) (late : 10^m≤ t+10^k) :
    9*m≤ D.s t+9*k := by
  have e : D.s (10^m-1-t)+D.s t=9*m := D.complement m t time
  have : D.s (10^m-1-t)≤9*k := D.lowDigits k _ (by change _<10^k;omega)
  omega

/-- Raise a smaller floor estimate. The first word is bounded by
    summing worst-case increments. Subsequent words lose at least one
    digit of clock cost to the prefix. -/
theorem floorStep (w : Weak a d) (pos : 1≤ n)
    (size : n≤2*p+9) (low : 9*(p+4)≤ H) (peakSize : V≤10^(p+4))
    (early : 10^p+(9*(p+4)+1)*10^n<10^(p+4))
    (b : ∀ cost, Weak a cost → Bound a 0 cost (10^n) H V H) :
    Bound a 0 d (10^(2*p+10)) (10^p) (2*10^(p+4)) (10^p) := by
  have cap : ∀ ⦃i j x y⦄, j≤10^(2*p+10) → x≤10^p → Stamp a 0 d i x →
      Track 0 d i x j y → y≤0+2*10^(p+4) := by
    intro i j x y time hx tag path
    have enough : 1<10^(2*p+10-n) := by
      have : 10^1≤10^(2*p+10-n) := D.pow_mono (by omega : 1≤2*p+10-n)
      omega
    have g := suffix (q:=1) (B:=10^(p+4)) (c:=0) (d:= d) pos
      (by omega : n≤2*p+10) enough (by
        intro u hu
        have : D.s u≤9*(p+4) := D.lowDigits _ _ hu
        omega) (by
        intro t ht _
        have := D.s_pos t ht
        rw [show D.s (10^(p+4))=1 from D.powSum _]
        exact ⟨d+(D.s t-1),by omega,w.add _⟩) b
    have start : x≤10^(p+4) := Nat.le_trans hx (D.pow_mono (by omega : p≤ p+4))
    have t := peak start time tag path (by
      intro t z r hr
      rw [Nat.one_mul] at hr
      suffices z≤10^p+(9*(p+4)+1)*t by
        have := Nat.mul_le_mul_left (9*(p+4)+1) hr
        omega
      induction r with
      | start => omega
      | @step i v v' past le _ ih =>
        have := ih (by omega)
        have := Nat.mul_le_mul_left (9*(p+4)+1) (by omega : i≤10^n)
        have : D.s v≤9*(p+4) := D.lowDigits _ _ (by change v<10^(p+4);omega)
        rw [Nat.mul_succ];omega) g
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

theorem floors (weakWord : ∀ d, Weak a d → Bound a 0 d 10000 240 1330 240)
    (hp : 3≤ p) (d : Nat) (w : Weak a d) :
    Bound a 0 d (10^(2*p+10)) (10^p) (2*10^(p+4)) (10^p) := by
  induction p using Nat.strongRecOn generalizing d with
  | ind p ih =>
    by_cases small : p≤15
    · apply floorStep (n:=4) (H:=240) (V:=1330) w (by omega) (by omega) (by omega) _ _ weakWord
      · have : 10^7≤10^(p+4) := D.pow_mono (by omega : 7≤ p+4)
        omega
      rw [Nat.pow_add]
      have big : 10^3≤10^p := D.pow_mono hp
      omega
    let t := (p-7)/3
    have ht : 3≤ t ∧ t< p ∧ p≤3*t+9 ∧ 3*t+10≤ p+3 := by unfold t;omega
    have budget : 9*(p+4)+1≤10^t := by have := growth t ht.1;omega
    apply floorStep (n:=2*t+10) (H:=10^t) (V:=2*10^(t+4)) w (by omega) (by omega) (by omega)
      (Nat.le_of_lt (D.double (by omega : t+4< p+4))) _ (ih t ht.2.1 ht.1)
    have u := Nat.mul_le_mul_right (10^(2*t+10)) budget
    rw [← Nat.pow_add] at u
    have : 10^(t+(2*t+10))≤10^(p+3) := D.pow_mono (by omega : t+(2*t+10)≤ p+3)
    have : 10^p≤10^(p+3) := D.pow_mono (by omega : p≤ p+3)
    have : 2*10^(p+3)<10^(p+4) := D.double (by omega : p+3< p+4)
    omega

theorem floorAt (weakWord : ∀ d, Weak a d → Bound a 0 d 10000 240 1330 240)
    (hp : 3≤ p) (hn : 2*p+10≤ n) (w : Weak a d) :
    Bound a 0 d (10^n) (10^p) (2*10^(p+4)) (10^p) :=
  extendPower (by omega) hn (fun b => floors weakWord hp _ (w.add b))

end Classification.Decimal.PairCycle
end

section
-- Cho, Classification.Decimal.PairCycle.LagDefs

namespace Classification.Decimal.PairCycle

/-- The lag restriction is imposed at clocks ending in two. -/
inductive Lag : Nat → Nat → Nat → Nat → Prop
  | start {i x} (tag : Stamp 3 1 0 i x) : Lag i x i x
  | step {i x j y z} (past : Lag i x j y) (lag : j%10=2 → y< j)
      (le : z+D.s j≤ y+D.s y+1)
      (update : Envelope.phase 1 0 (j+1) z=2*Envelope.phase 1 0 j y%9) :
      Lag i x (j+1) z

end Classification.Decimal.PairCycle
end

section
-- Cho, Classification.Decimal.PairCycle.Scan

namespace Classification.Decimal.PairCycle
open Envelope

/-- Insert fresh starts before imposing the lag condition. Only the
    coefficient-one scan uses the restriction at clocks ending in two. -/
private def cap (c i v : Nat) :=
  if c=1 ∧ i%10=2 then min (i-1) (max 240 v) else max 240 v

/-- The phase for boundStep has zero extra clock cost. -/
private def label (p d i : Nat) :=
  ((if i%2=0 then 9-p else p)+9-d)%9

private def scan (p c d : Nat) : Nat → Nat → Nat → Bool
  | 0,_,v => decide (v≤232)
  | n+1,i,v => decide (v≤1322) && scan p c d n (i+1)
      (boundStep c 0 i (label p d i) (cap c i v)-d)

section



set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem firstLag : scan 3 0 0 10000 0 240= true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem second : scan 6 0 1 10000 0 240= true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem third : scan 3 1 0 10000 0 240= true := by decide +kernel

end


variable {p c d i j k x y : Nat}

private def Covered (p c d k i x : Nat) :=
  Stamp p c d i x ∧ ∃ v, scan p c d (10000-i) i v= true ∧ x≤ max 240 v ∧ (k< i → x≤ v)

private theorem seed (test : scan p c d 10000 0 240= true)
    (tag : Stamp p c d i x) (time : i≤10000) (low : x≤240) : Covered p c d i i x := by
  suffices suffix : ∀ k≤10000, ∃ v, scan p c d (10000-k) k v= true by
    obtain ⟨v,g⟩ := suffix i time
    exact ⟨tag,v,g,by omega,by omega⟩
  intro k
  induction k with
  | zero => intro _;exact ⟨240,test⟩
  | succ k ih =>
    intro lim
    obtain ⟨v,g⟩ := ih (by omega)
    rw [show 10000-k=10000-(k+1)+1 by omega,scan,Bool.and_eq_true] at g
    exact ⟨_,g.2⟩

private theorem Covered.next (g : Covered p c d k i x) (time : i<10000) (cost : d≤1)
    (lag : c=1 → i%10=2 → x< i) (le : y+D.s i+d≤ x+D.s x+c)
    (update : phase c d (i+1) y=2*phase c d i x%9) : Covered p c d k (i+1) y := by
  obtain ⟨tag,v,check,low,_⟩ := g
  rw [show 10000-i=10000-(i+1)+1 by omega,scan,Bool.and_eq_true,decide_eq_true_eq] at check
  have eq : phase c 0 i x= label p d i := by
    unfold label
    rw [← tag.2]
    unfold phase;omega
  have room : x≤ cap c i v ∧ cap c i v≤1322 := by
    unfold cap
    split
    next h => have := lag h.1 h.2;omega
    omega
  have top := boundStepSpec (H:=0) (v:= cap c i v) (by omega) (by omega) time eq
    (by omega : y+d+D.s i≤ x+D.s x+c)
  have raw : y≤ boundStep c 0 i (label p d i) (cap c i v)-d := by omega
  exact ⟨tag.step update,_,check.2,Nat.le_trans raw (Nat.le_max_right _ _),fun _ => raw⟩

private theorem Covered.bound (g : Covered p c d i j y) (time : j≤10000) :
    y≤1322 ∧ (j=10000 → i< j → y≤232) := by
  obtain ⟨_,v,check,low,last⟩ := g
  by_cases e : j=10000
  · rw [show 10000-j=0 by omega,scan,decide_eq_true_eq] at check
    exact ⟨by omega,fun _ a => Nat.le_trans (last a) check⟩
  rw [show 10000-j=10000-(j+1)+1 by omega,scan,Bool.and_eq_true,decide_eq_true_eq] at check
  exact ⟨by omega,by omega⟩

private theorem basic (test : scan p 0 d 10000 0 240= true) (cost : d≤1)
    (time : j≤10000) (low : x≤240) (tag : Stamp p 0 d i x) (path : Track 0 d i x j y) :
    Covered p 0 d i j y := by
  induction path with
  | start => exact seed test tag time low
  | step _ le eq ih => exact (ih (by omega)).next time cost (by intro;omega) le eq

theorem weak {p d : Nat} (h : Weak p d) : PairCycle.Bound p 0 d 10000 240 1330 240 := by
  obtain ⟨k,e,hk,test⟩ : ∃ k e, d= k+e ∧ k≤1 ∧ scan p 0 k 10000 0 240= true := by
    rcases h with rfl|⟨rfl,hd⟩
    · exact ⟨0,d,by omega,by decide,firstLag⟩
    exact ⟨1,d-1,by omega,by decide,second⟩
  obtain ⟨small,check⟩ := test
  subst d
  intro i j x y time low tag path
  by_cases tiny : y< e%9
  · omega
  have order := path.time
  by_cases same : j= i
  · rw [path.same same];omega
  obtain ⟨le,q⟩ := shiftPath (by decide : 0≤1) path (by omega)
  have st : Stamp p 0 k i (x-e%9) := by
    refine ⟨tag.1,?_⟩
    rw [← shiftPhase le]
    exact tag.2
  have b := (basic check small time (by omega) st q).bound time
  exact ⟨by omega,fun last => by have := b.2 last (by omega);omega⟩

theorem lagShort {i x y : Nat} (hx : x≤240) (p : Lag i x 10000 y) : y≤240 := by
  suffices follow : ∀ j z, j≤10000 → Lag i x j z → Covered 3 1 0 i j z by
    have g := follow 10000 y (Nat.le_refl _) p
    obtain ⟨_,v,check,low,_⟩ := g
    rw [Nat.sub_self,scan,decide_eq_true_eq] at check
    omega
  intro j z time path
  induction path with
  | start tag => exact seed third tag time hx
  | step _ lag le eq ih =>
    exact (ih (by omega)).next time (by decide) (fun _ => lag) le eq

end Classification.Decimal.PairCycle
end

section
-- Cho, Classification.Decimal.PairCycle.Late

namespace Classification.Decimal.PairCycle
open Envelope (Track growth)

variable {a c d n m i j x y p : Nat}

theorem longFloor (hp : 3≤ p) (hn : 2*p+10≤ n) (w : Weak a d) :
    Bound a 0 d (10^n) (10^p) (2*10^(p+4)) (10^p) :=
  floorAt (fun _ => weak) hp hn w

/-- For a delayed start the first clock digit already pays one unit.
    Phase 3 permits coefficient 1, and phase 6 permits coefficient 0. -/
theorem late (hp : 3≤ p) (hn : 2*p+10≤ n) (hm : n< m)
    (cost : (a=3 ∧ c≤1+d) ∨ (a=6 ∧ c≤ d)) (lo : 10^n≤ i) (hi : j≤10^m)
    (small : x≤10^p) (tag : Stamp a c d i x) (path : Track c d i x j y) :
    y≤2*10^(p+4) ∧ (j=10^m → y≤10^p) := by
  have t : 10≤10^(m-n) := D.pow_mono (by omega : 1≤ m-n)
  have g := suffix (a:= a) (c:= c) (d:= d) (B:=0) (q:=1) (n:= n) (m:= m)
    (by omega) (by omega) (by omega) (by intro;omega) (by
      intro v hv _
      have := D.s_pos v hv
      rw [D.s_zero]
      exact ⟨d+D.s v-c,by omega,by unfold Weak;omega⟩)
    (fun _ h => longFloor hp hn h)
  rw [Nat.one_mul] at g
  have := path.time
  have h := g lo (by omega) (by omega) tag path
  exact ⟨by omega,fun e => by have := h.2 (by omega);omega⟩

/-- Scalar increment bound with a possibly delayed starting time. -/
theorem waitBelow (room : x+(9*n+c)*(j-i)<10^n)
    (path : Track c d i x j y) : y<10^n := by
  suffices y≤ x+(9*n+c)*(j-i) by omega
  induction path with
  | start => simp
  | @step t v w past le _ ih =>
    have := past.time
    rw [show t+1-i= t-i+1 by omega,Nat.mul_succ] at room ⊢
    have a := ih (by omega)
    have : D.s v≤9*n := D.lowDigits n _ (by change v<10^n;omega)
    omega

/-- A delayed comparison above 10^n has effective coefficient at most
    zero in every remaining word. -/
theorem afterGap (hn : 22≤ n) (lo : 10^n≤ i) (hi : j≤10^(n+1))
    (gap : 40*x≤37*10^n) (cost : (a=3 ∧ c=1) ∨ (a=6 ∧ c=0))
    (tag : Stamp a c 0 i x) (path : Track c 0 i x j y) :
    y≤10^n+10^(n-1) := by
  let p := (n-12)/3
  let b := 2*p+10
  let q := 10^(n-b)
  let L := 10^b
  let T := 10^n+L
  have sizes : 3≤ p ∧ p+5≤ n-1 ∧ p+b≤ n-2 ∧ n≤3*p+14 := by unfold b p;omega
  have room : 9*n+c≤10^p := by
    have := growth p sizes.1
    omega
  have early (t z : Nat) (p' : Track c 0 i x t z) (ht : t≤ T) : z<10^n := by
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
  have endAt : 10^(n+1-b)=10*q := by
    unfold q;rw [← Nat.pow_succ',show (n-b).succ= n+1-b by omega]
  have lim : q+1<10^(n+1-b) := by omega
  have g := suffix (B:=10^n) (c:= c) (a:= a) (d:=0) (by unfold b;omega : 1≤ b)
    (by omega : b≤ n+1) lim (by
      intro v hv
      have : D.s v≤9*n := D.lowDigits n v hv
      omega) (by
      intro t ht lt
      have := Decimal.Lag.charge (show 10^(n-b)< t from ht) (by change t<10*q;omega)
      rw [show D.s (10^n)=1 from D.powSum n]
      exact ⟨D.s t-(c+1),by omega,by unfold Weak;omega⟩)
    (fun _ h => longFloor sizes.1 (Nat.le_refl b) h)
  rw [show (q+1)*10^b= T by change (q+1)*L=10^n+L;rw [Nat.succ_mul,power]] at g
  have t := peak (by omega) hi tag path (fun t z r b => Nat.le_of_lt (early t z r b)) g
  have : 2*10^(p+4)<10^(n-1) := D.double (by omega : p+4< n-1)
  omega

end Classification.Decimal.PairCycle
end

section
-- Cho, Classification.Decimal.PairCycle.LagShift

namespace Classification.Decimal.PairCycle
open Envelope

variable {i x j y : Nat}

theorem Lag.track (p : Lag i x j y) : Track 1 0 i x j y := by
  induction p with
  | start => exact .start
  | step _ _ le e ih => exact .step ih le e

theorem Lag.tag (p : Lag i x j y) : Stamp 3 1 0 i x := by
  induction p with
  | start t => exact t
  | step _ _ _ _ ih => exact ih

theorem Lag.last (p : Lag i x j y) : Stamp 3 1 0 j y := p.tag.last p.track

theorem Lag.cut {b : Nat} (p : Lag i x j y) (lo : i≤ b) (hi : b< j) :
    ∃ z, Lag i x b z ∧ Lag b z j y ∧ (b%10=2 → z< b) := by
  induction p with
  | start => omega
  | @step t v w past lag le e ih =>
    by_cases eq : b= t
    · subst b;exact ⟨v,past,.step (.start past.last) lag le e,lag⟩
    obtain ⟨z,l,r,a⟩ := ih (by omega)
    exact ⟨z,l,.step r lag le e,a⟩

private theorem removePhase {B j y : Nat} (time : B≤ j) (top : B≤ y) :
    phase 1 0 j y= phase 1 0 (j-B) (y-B) := by
  unfold phase;omega

private theorem removeStamp {B j y : Nat} (ten : 10 ∣ B) (time : B≤ j) (top : B≤ y)
    (tag : Stamp 3 1 0 j y) : Stamp 3 1 0 (j-B) (y-B) := by
  unfold Stamp at tag ⊢
  rw [removePhase time top,show j%2=(j-B)%2 by omega] at tag
  exact tag

/-- Keep only the last portion above B. A common shift by a multiple
    of ten preserves both the phase parity and the lag test. -/
private theorem strip {m B i x j y : Nat} (align : 10^m ∣ B) (ten : 10 ∣ B)
    (room : B≤9*10^m) (start : B≤ i) (small : x≤ B+9*m+40)
    (path : Lag i x j y) (stop : j≤ B+10^m) (top : B≤ y) :
    ∃ a b, b≤9*m+40 ∧ Lag a b (j-B) (y-B) := by
  induction path with
  | start tag =>
    exact ⟨_,_,by omega,.start (removeStamp ten start top tag)⟩
  | @step t v w past lag le update ih =>
    have time : B≤ t := Nat.le_trans start past.track.time
    by_cases low : v< B
    · have bound : D.s v≤9*(m+1) :=
        D.lowDigits (m+1) v (by change v<10^(m+1);rw [Nat.pow_succ];omega)
      have tag := (Lag.step past lag le update).last
      exact ⟨_,_,by omega,.start (removeStamp ten (by omega) top tag)⟩
    have above : B≤ v := by omega
    obtain ⟨a,b,h,r⟩ := ih (by omega) above
    have digits := splitDigits align (by omega : t-B<10^m)
    rw [Nat.add_sub_of_le time] at digits
    have bound := D.subadd B (v-B)
    rw [Nat.add_sub_of_le above] at bound
    rw [removePhase (by omega : B≤ t+1) top,removePhase time above,
      show t+1-B= t-B+1 by omega] at update
    rw [show t+1-B= t-B+1 by omega]
    exact ⟨a,b,h,.step r (by omega) (by omega) update⟩

theorem lastTenth {m i x y : Nat} (big : 4≤ m) (low : x≤9*(m+2)+40)
    (path : Lag i x (10^(m+1)) y)
    (ih : ∀ {a b z}, b≤9*m+40 → Lag a b (10^m) z → 4*z≤10^m) :
    4*y≤37*10^m := by
  let B := 9*10^m
  have size : 10000≤10^m := D.pow_mono big
  have align : 10^m ∣ B := Nat.dvd_mul_left _ _
  have ten : 10 ∣ B := Nat.dvd_trans (Nat.pow_dvd_pow 10 (by omega : 1≤ m)) align
  have eq : 10^(m+1)= B+10^m := by unfold B;rw [Nat.pow_succ];omega
  rw [eq] at path
  by_cases early : y< B
  · unfold B at early;omega
  have segment : ∃ t v, B≤ t ∧ v≤ B+9*m+40 ∧ Lag t v (B+10^m) y := by
    by_cases late : B+2≤ i
    · exact ⟨i,x,by omega,by unfold B;omega,path⟩
    obtain ⟨z,l,r,h⟩ := path.cut (by omega : i≤ B+2) (by omega)
    have below : z< B := by
      have lag := h (by omega)
      have label := l.last.2
      rw [if_pos (by omega : (B+2)%2=0)] at label
      unfold phase at label;omega
    exact ⟨B+2,z,by omega,by omega,r⟩
  obtain ⟨t,v,time,small,q⟩ := segment
  obtain ⟨a,b,h,r⟩ := strip align ten (Nat.le_refl _) time small q (Nat.le_refl _) (by omega)
  rw [Nat.add_sub_cancel_left] at r
  have := ih h r
  unfold B at *;omega

end Classification.Decimal.PairCycle
end

section
-- Cho, Classification.Decimal.PairCycle.LagBound

namespace Classification.Decimal.PairCycle

variable {n i x y : Nat}

theorem smallEnd (hn : 4≤ n) (low : x≤240) (p : Lag i x (10^n) y) : y≤240 := by
  by_cases eq : n=4
  · subst n;exact lagShort low p
  let a := 10^(n-4)-2
  have g : 10≤10^(n-4) := D.pow_mono (by omega : 1≤ n-4)
  have span : 10000+(a+1)*10000=10^n := by
    rw [Nat.add_comm 10000,← Nat.succ_mul,show (a+1).succ=10^(n-4) by unfold a;omega,
        show 10000=10^4 by decide,← Nat.pow_add,Nat.sub_add_cancel hn]
  have blocks (t : Nat) (ht : t≤ a) :
      Block 3 1 0 (10000+t*10000) 10000 (0+t*0) 240 1330 240 := by
    rw [Nat.add_comm 10000,← Nat.succ_mul,Nat.mul_zero,Nat.zero_add]
    have dig : 0< D.s (t+1) := D.s_pos (t+1) (by omega)
    apply translate (n:=4) (c':=0) (d':= D.s (t+1)-1) (by decide) _ _ (weak (.inl rfl))
    · rw [D.s_zero,Nat.succ_eq_add_one];omega
    intro;omega
  have b := concat (R:=0) (by omega) blocks
  simp only [Nat.mul_zero,Nat.zero_add] at b
  by_cases late : 10000≤ i
  · exact (b late (by omega) low p.tag p.track).2 span.symm
  obtain ⟨z,l,r,_⟩ := p.cut (by omega : i≤10000) (by omega)
  exact (b (Nat.le_refl _) (by omega) (lagShort low l) r.tag r.track).2 span.symm

theorem quarter (hn : 4≤ n) (low : x≤9*n+40) (p : Lag i x (10^n) y) :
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
    have a : ∃ t v, 10^(m+1)≤ t ∧ 40*v≤37*10^(m+1) ∧ Lag t v (10^n) y := by
      by_cases late : 10^(m+1)≤ i
      · exact ⟨i,x,late,by omega,p⟩
      have lt : 10^(m+1)<10^n := D.powStrict (by omega : m+1< n)
      obtain ⟨z,b,r,_⟩ := p.cut (by omega : i≤10^(m+1)) lt
      have t := lastTenth (by omega : 4≤ m) (by omega) b
        (fun l q => ih m (by omega) (by omega) l q)
      refine ⟨_,z,Nat.le_refl _,?_,r⟩
      rw [Nat.pow_succ];omega
    obtain ⟨t,v,lo,gap,q⟩ := a
    have v := afterGap (by omega : 22≤ m+1) lo (by rw [eq]) gap (by decide) q.tag q.track
    rw [eq,Nat.pow_succ',Nat.pow_succ']
    rw [Nat.add_sub_cancel,Nat.pow_succ'] at v
    omega

end Classification.Decimal.PairCycle
end

-- PairZone
namespace Classification.Decimal.PairCycle.Sort
open Clock
open Envelope (Track)
variable {h c p i j k x y a B T : Nat} {w z v : Int} {f : Nat → Nat}

/-- B is the row where the coefficient is critical for the given type. -/
structure Zone (h c p a B T : Nat) : Prop where
  crit : (p=3 ∧ a=1) ∨ (p=6 ∧ a=0)
  sum : B+T=10^h
  lo : 10^(h-1)≤ B
  room : 10^(h-1)≤ T
  even : B%2=0
  aligned : 100 ∣ T
  headDigits : D.s B+a= c
  digits : ∀ t< T, D.s (B+t)+a= D.s t+c

theorem ten (s : Scale h f) : 10^h=10*10^(h-1) := by
  rw [← Nat.pow_succ',show (h-1).succ= h by have := s.big;omega]

theorem Zone.make {b : Nat} (s : Scale h f)
    (crit : (p=3 ∧ a=1) ∨ (p=6 ∧ a=0))
    (cnt : b+a= c) (hb : 1≤ b ∧ b≤3) :
    Zone h c p a (b*10^(h-1)) ((10-b)*10^(h-1)) := by
  let Q := 10^(h-1)
  have sum : b*Q+(10-b)*Q=10*Q := by
    rw [← Nat.add_mul,Nat.add_sub_of_le (by omega)]
  have div : 100 ∣ Q := Nat.pow_dvd_pow 10 (by have := s.big;omega : 2≤ h-1)
  have even : 2 ∣ b*Q := dvd_trans (by decide : 2 ∣ 100) (Nat.dvd_mul_left_of_dvd div _)
  have high : 1≤10-b := by omega
  refine ⟨crit,by rw [ten s];exact sum,Nat.le_mul_of_pos_left _ hb.1,
    Nat.le_mul_of_pos_left _ high,Nat.mod_eq_zero_of_dvd even,
    Nat.dvd_mul_left_of_dvd div _,?_,?_⟩
  · have digits : D.s (b*Q+0)= D.s b+D.s 0 := D.prefixSum b (h-1) 0 (D.pow_pos _)
    rw [D.s_zero,Nat.add_zero,Nat.add_zero,D.small b (by change _<10;omega)] at digits
    change D.s (b*Q)+a= c
    rw [digits];exact cnt
  intro t ht
  have pos : 0< Q := D.pow_pos _
  have limit : t/Q<10-b := (Nat.div_lt_iff_lt_mul pos).mpr ht
  have rem : t%Q< Q := Nat.mod_lt t pos
  have id : b*Q+t=(b+t/Q)*Q+(t%Q) := by
    rw [Nat.add_mul,Nat.add_assoc,Nat.mul_comm (t/Q) Q,Nat.div_add_mod t Q]
  have start : D.s t= D.s (t/Q)+D.s (t%Q) := D.splitDigit t (h-1)
  have finish : D.s ((b+t/Q)*Q+(t%Q))= D.s (b+t/Q)+D.s (t%Q) :=
    D.prefixSum _ (h-1) _ rem
  change D.s (b*Q+t)+a=_
  rw [start,id,finish,D.small (b+t/Q) (by change _<10;omega),
    D.small (t/Q) (by change _<10;omega)]
  omega

theorem Zone.tag (o : Zone h c p a B T)
    (g : State h f c p (B+i) w) (pos : 0≤ w) : Tag a p i w.toNat := by
  have u := g.tag.tag pos
  have := residue B
  have := o.headDigits
  have := o.even
  unfold Tag at u ⊢
  split at u <;> split <;> omega

theorem Zone.step (o : Zone h c p a B T) (lt : i< T) (pos : 0≤ w) :
    trial D h c (B+i) w + D.s i = (w:Int)+D.s w.toNat+(a:Nat) := by
  have := o.digits i lt
  rw [trial,if_pos pos]
  omega

theorem Zone.retention (o : Zone h c p a B T) (s : Scale h f)
    (g : State h f c p i w) (lt : i<10^h)
    (rank : (T:Int)-1-w≤(f (10^h-i):Int)) :
    (T:Int)-1-trial D h c i w≤(f (10^h-(i+1)):Int) := by
  let t := 10^h-1-i
  have low := s.low t
  have high := s.high (10^h-i)
  have large := o.room
  have room : 300*(h-1)+600<10^(h-1) := Reverse.growth D _ (by have := s.big;omega)
  have pos : 0≤ w := by omega
  have ds : D.s i≤9*h := D.lowDigits h _ lt
  rw [trial,if_pos pos,show 10^h-(i+1)= t by unfold t;omega]
  by_cases before : (T:Int)≤ w
  · omega
  let r := ((T:Int)-1-w).toNat
  have re : r=(T:Int)-1-w := by unfold r;omega
  have rank' : r≤ f (t+1) := by
    rw [show t+1=10^h-i by unfold t;omega];omega
  have dyn := s.next t r rank'
  have clock : D.s t+D.s i=9*h := D.complement h i lt
  have comp : D.s (10^h-1-w.toNat)+D.s w.toNat=9*h :=
    D.complement h _ (by change _<10^h;have := g.top;omega)
  have sub := D.subadd B r
  rw [show B+r=10^h-1-w.toNat by have := o.sum;omega] at sub
  have := g.coeff
  have := o.headDigits
  omega

theorem Zone.keep (o : Zone h c p a B T) (s : Scale h f)
    (r : Stretch h c i w j z) (g : State h f c p i w) (hi : j≤10^h)
    (rank : (T:Int)-1-w≤(f (10^h-i):Int)) : (T:Int)≤ z+10*h+1 := by
  induction r with
  | @done i w =>
    have := s.high (10^h-i)
    omega
  | @next i w j z sm tail ih =>
    have lt : i<10^h := by have := tail.order;omega
    exact ih (advance s g lt sm) hi (o.retention s g lt rank)

theorem Zone.matchPath (o : Zone h c p a B T) (s : Scale h f)
    (path : Ascend.Path a i x j y)
    (g : State h f c p (B+i) x)
    (r : Stretch h c (B+i) x (10^h) z) (le : j≤ T) :
    State h f c p (B+j) y ∧ Stretch h c (B+j) y (10^h) z := by
  induction path with
  | refl => exact ⟨g,r⟩
  | @step t u v k w eq rest ih =>
    have lt : t< T := by have := rest.order;omega
    have early : B+t<10^h := by have := o.sum;omega
    have id : trial D h c (B+t) u=(v:Int) := by
      have l := o.step (w:= u) lt (by omega)
      rw [Int.toNat_natCast] at l
      omega
    obtain ⟨sm,tail⟩ := r.first early
    have next := advance s g early sm
    rw [id,Nat.add_assoc] at next tail
    exact ih next tail le

theorem Zone.noReady (o : Zone h c p a B T) (s : Scale h f)
    (g : State h f c p (B+i) w)
    (r : Stretch h c (B+i) w (10^h) z) (low : z+10*h+1<(T:Int))
    (pos : 0≤ w) : ¬ Ready a p i w.toNat := by
  intro ready
  have mode : Mode a p := by have := o.crit;unfold Mode;omega
  have le : i≤ T := by have := g.time;have := o.sum;omega
  obtain ⟨j,y,lim,upper,path⟩ := exit mode (o.tag g pos) o.aligned le ready
  have g' := g
  have r' := r
  rw [← Int.toNat_of_nonneg pos] at g' r'
  obtain ⟨state,last⟩ := o.matchPath s path g' r' lim
  have := o.keep s last state (Nat.le_refl _) (by omega)
  omega


end Classification.Decimal.PairCycle.Sort

-- PairQuarter
namespace Classification.Decimal.PairCycle
open Envelope (Track growth)
variable {a c d n m i j x y p : Nat}
theorem gapTight (hn : 95≤ n) (lo : 10^n≤ i) (hi : j≤10^(n+1))
    (gap : 40*x≤37*10^n) (cost : (a=3 ∧ c=1) ∨ (a=6 ∧ c=0))
    (tag : Stamp a c 0 i x) (path : Track c 0 i x j y) :
    y≤10^n+10^((n+1)/4) := by
  let p := n/10
  let b := 2*p+10
  let q := 10^(n-b)
  let L := 10^b
  let T := 10^n+L
  have sizes : 3≤ p ∧ p+5≤(n+1)/4 ∧ p+b≤ n-2 ∧ n≤10*p+9 := by unfold b p;omega
  have room : 9*n+c≤10^p := by
    have huge : 300*p+600<10^p := Reverse.growth D _ (by omega)
    omega
  have early (t z : Nat) (p' : Track c 0 i x t z) (ht : t≤ T) : z<10^n := by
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
  have endAt : 10^(n+1-b)=10*q := by
    unfold q;rw [← Nat.pow_succ',show (n-b).succ= n+1-b by omega]
  have lim : q+1<10^(n+1-b) := by omega
  have g := suffix (B:=10^n) (c:= c) (a:= a) (d:=0) (by unfold b;omega : 1≤ b)
    (by omega : b≤ n+1) lim (by
      intro v hv
      have : D.s v≤9*n := D.lowDigits n v hv
      omega) (by
      intro t ht lt
      have := Decimal.Lag.charge (show 10^(n-b)< t from ht) (by change t<10*q;omega)
      rw [show D.s (10^n)=1 from D.powSum n]
      exact ⟨D.s t-(c+1),by omega,by unfold Weak;omega⟩)
    (fun _ h => longFloor sizes.1 (Nat.le_refl b) h)
  rw [show (q+1)*10^b= T by change (q+1)*L=10^n+L;rw [Nat.succ_mul,power]] at g
  have t := peak (by omega) hi tag path (fun t z r b => Nat.le_of_lt (early t z r b)) g
  have : 2*10^(p+4)<10^((n+1)/4) := D.double (by omega : p+4<(n+1)/4)
  omega



theorem lagTight (hn : 95≤ n) (start : x≤9*n+40)
    (lo : 10^n≤ j) (hi : j≤10^(n+1)) (g : Lag i x j y) : y≤10^n+10^((n+1)/4) := by
  have big : 300*n+600<10^n := Reverse.growth D n (by omega)
  by_cases same : j=10^n
  · subst j
    have := quarter (by omega : 4≤ n) start g
    exact Nat.le_trans (by omega : y≤10^n) (Nat.le_add_right _ _)
  by_cases late : 10^n≤ i
  · exact gapTight hn late hi (by omega) (by decide) g.tag g.track
  obtain ⟨v,a,b,_⟩ := g.cut (by omega : i≤10^n) (by omega)
  have := quarter (by omega : 4≤ n) start a
  exact gapTight hn (Nat.le_refl _) hi (by omega) (by decide) b.tag b.track

end Classification.Decimal.PairCycle

namespace Classification.Decimal.PairCycle.Sort
open Clock
open Envelope (Track)
variable {h c p i j k x y a B T : Nat} {w z v : Int} {f : Nat → Nat}

def LagAt (h a t : Nat) (w : Int) :=
  0≤ w → ∃ u x, x≤9*h+3 ∧ Lag u x (t+1-a) w.toNat

theorem Zone.beginLag (o : Zone h c p a B T) (g : State h f c p (B+i) w)
    (small : w.toNat≤9*h+3) : LagAt h a i w := by
  intro pos
  refine ⟨_,_,small,Lag.start ?_⟩
  have tag := o.tag g pos
  have := o.crit
  unfold Tag at tag
  unfold Stamp Envelope.phase
  split at tag <;> split <;> omega

theorem Zone.nextLag (o : Zone h c p a B T) (s : Scale h f)
    (g : State h f c p (B+i) w)
    (r : Stretch h c (B+i) w (10^h) z) (low : z+10*h+1<(T:Int))
    (lt : i< T) (start : LagAt h a i w) :
    LagAt h a (i+1) (trial D h c (B+i) w) := by
  let v := trial D h c (B+i) w
  have hh : B+i<10^h := by have := o.sum;omega
  by_cases pos : 0≤ w
  · have notReady := o.noReady s g r low pos
    have eq := o.step lt pos
    have crit := o.crit
    obtain ⟨u,x,height,old⟩ := start pos
    intro high
    refine ⟨u,x,height,?_⟩
    rw [show i+1+1-a= i+1-a+1 by omega]
    apply Lag.step old
    · intro rem
      unfold Ready at notReady
      omega
    · have ds := D.nextDigit i
      rcases crit with ⟨_,e⟩ | ⟨_,e⟩
      · subst a
        rw [Nat.add_sub_cancel]
        omega
      subst a
      rw [Nat.sub_zero]
      omega
    have := residue i
    have := residue w.toNat
    unfold Envelope.phase
    omega
  have step := gain g
  have next := advance s g hh (r.first hh).1
  rw [Nat.add_assoc] at next
  exact o.beginLag next (by omega)

theorem Zone.finishLag {i : Nat} {w : Int} (o : Zone h c p a B T) (s : Scale h f)
    (g : State h f c p (B+i) w)
    (r : Stretch h c (B+i) w (10^h) z) (low : z+10*h+1<(T:Int))
    (start : LagAt h a i w) : LagAt h a T z := by
  by_cases e : i= T
  · subst i
    rw [← r.same o.sum]
    exact start
  have lt : i< T := by have := g.time;have := o.sum;omega
  have hh : B+i<10^h := by have := o.sum;omega
  obtain ⟨sm,t⟩ := r.first hh
  have q := advance s g hh sm
  rw [Nat.add_assoc] at q t
  exact o.finishLag s q t low (o.nextLag s g r low lt start)
termination_by T-i
decreasing_by omega

theorem Zone.initialBelow (o : Zone h c p a B T) (s : Scale h f)
    (g : State h f c p B w)
    (r : Stretch h c B w (10^h) z) (low : z+10*h+1<(T:Int)) : w<0 := by
  by_contra bad
  have pos : 0≤ w := by omega
  have notReady := o.noReady (i:=0) s g r low pos
  have tag := o.tag (i:=0) g pos
  have := o.crit
  unfold Ready at notReady
  unfold Tag at tag
  rw [if_pos (by decide : 0%2=0)] at tag
  omega

theorem Zone.bounds (o : Zone h c p a B T) (s : Scale h f)
    (g : State h f c p i w) (r : Stretch h c i w (10^h) z)
    (fresh : i≤ B ∨ w.toNat≤9*h+3) :
    (T:Int)≤ z+10*h+1 ∨ z.toNat≤10^(h-1)+10^(h/4) := by
  by_cases done : (T:Int)≤ z+10*h+1
  · exact .inl done
  right
  have low : z+10*h+1<(T:Int) := by omega
  have endLag : LagAt h a T z := by
    by_cases early : i≤ B
    · have hi : B≤10^h := by have := o.sum;omega
      obtain ⟨u,fst,lst⟩ := r.split early hi
      have state := (fst.follow s g hi).1
      have neg := o.initialBelow s state lst low
      exact o.finishLag (i:=0) s state lst low (by intro x;omega)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : B≤ i)
    exact o.finishLag s g r low (o.beginLag g (by omega))
  by_cases pos : 0≤ z
  · obtain ⟨u,x,small,run⟩ := endLag pos
    have hh := s.big
    have crit := o.crit
    have room := o.room
    have lo := o.lo
    have sum := o.sum
    have positive : 0<10^(h-1) := D.pow_pos _
    have id : h-1+1= h := by omega
    have cap := lagTight (by omega : 95≤ h-1) (by omega)
      (by omega) (by rw [id];omega) run
    rw [id] at cap
    exact cap
  rw [show z.toNat=0 by omega];exact Nat.zero_le _

/-- The high alternative is stated in terms of the exact exiting height. -/
def Margin (h p : Nat) (w : Int) :=
  w.toNat≤10^(h-1)+10^(h/4) ∨
  (p=3 ∧ (8*10^(h-1):Nat)≤ w+10*h+1) ∨
  (p=6 ∧ (7*10^(h-1):Nat)≤ w+10*h+1)

theorem three (s : Scale h f) (g : State h f 3 p 0 w) :
    ∃ q z, State h f 3 q (10^h) z ∧ Walk h 3 0 w (10^h) z ∧ Margin h q z := by
  obtain ⟨i,u,q,z,state,fresh,path,last⟩ :=
    lastPart s (fun _ i y => i=0 ∨ y.toNat≤9*h+3) g (.inl rfl) (by
      intro p i w j _ _ _ _ _ x cap _ _
      exact .inr (by omega))
  obtain ⟨fin,r⟩ := last.follow s state (Nat.le_refl _)
  refine ⟨q,z,fin,path.trans r,?_⟩
  rcases state.tag.1 with e|e
  · subst q
    have o := Zone.make (c:=3) (p:=3) (a:=1) (b:=2) s (by decide) rfl (by decide)
    rcases o.bounds s state last (by change i=0 ∨ _ at fresh;omega) with high|low
    · exact .inr (.inl ⟨rfl,high⟩)
    exact .inl low
  subst q
  have o := Zone.make (c:=3) (p:=6) (a:=0) (b:=3) s (by decide) rfl (by decide)
  rcases o.bounds s state last (by change i=0 ∨ _ at fresh;omega) with high|low
  · exact .inr (.inr ⟨rfl,high⟩)
  exact .inl low

end Classification.Decimal.PairCycle.Sort

-- PairDelay
namespace Classification.Decimal.PairCycle.Sort
open Clock
open Envelope (Track)
variable {h c p i j k x y a B T : Nat} {w z v : Int} {f : Nat → Nat}

theorem Stretch.ext (r : Stretch h c i w j z) (t : Stretch h c i w j v) : z= v := by
  induction r with
  | done => exact t.same rfl
  | next _ tail ih => exact ih (t.first (by have := tail.order;omega)).2

theorem Stretch.avoid (r : Stretch h c i w j z) (t : Crash h c i w k) : j≤ k := by
  obtain ⟨u,run,hit⟩ := t
  by_contra bad
  obtain ⟨v,a,b⟩ := r.split run.order (by omega)
  rw [run.ext a] at hit
  have := (b.first (by omega)).1
  omega

theorem Crash.unique (r : Crash h c i w j) (t : Crash h c i w k) : j= k := by
  exact Nat.le_antisymm (by obtain ⟨z,a,_⟩ := r;exact a.avoid t)
    (by obtain ⟨v,b,_⟩ := t;exact b.avoid r)

def History (c p L i : Nat) (w : Int) :=
  0≤ w → ∃ k x, x≤ L ∧ Stamp p c 0 k x ∧ Track c 0 k x i w.toNat

theorem History.begin {L : Nat} (g : State h f c p i w) (sm : w.toNat≤ L) :
    History c p L i w :=
  fun pos => ⟨i,w.toNat,sm,ofTag g.tag.1 (g.tag.tag pos),.start⟩

theorem History.next {L : Nat} (s : Scale h f) (g : State h f c p i w)
    (hist : History c p L i w) (cap : 9*h+3≤ L) (lt : i<10^h) :
    History c p L (i+1) (trial D h c i w) := by
  by_cases pos : 0≤ w
  · intro high
    obtain ⟨k,x,lo,tag,path⟩ := hist pos
    refine ⟨k,x,lo,tag,Track.step path ?_ ?_⟩
    all_goals
      have eq : trial D h c i w= w+D.s w.toNat+(c:Nat)-D.s i := by rw [trial,if_pos pos]
    · omega
    have := residue i
    have := residue w.toNat
    unfold Envelope.phase
    omega
  have small := gain g
  have big : 300*h+600<10^h := Reverse.growth D _ (by have := s.big;omega)
  have b := advance s g lt (by omega)
  exact History.begin b (by omega)

theorem Stretch.history {L : Nat} (r : Stretch h c i w j z) (s : Scale h f)
    (g : State h f c p i w) (hist : History c p L i w)
    (cap : 9*h+3≤ L) (hi : j≤10^h) : History c p L j z := by
  induction r with
  | done => exact hist
  | next sm tail ih =>
    have lt := Nat.lt_of_lt_of_le (Nat.lt_of_succ_le tail.order) hi
    exact ih (advance s g lt sm) (hist.next s g cap lt) hi

theorem Crash.trace {L : Nat} (r : Crash h c i w j) (s : Scale h f)
    (g : State h f c p i w) (sm : w.toNat≤ L) (cap : 9*h+3≤ L) (lt : j<10^h) :
    ∃ k x y, x≤ L ∧ Stamp p c 0 k x ∧ Track c 0 k x (j+1) y ∧ 10^h≤ y := by
  obtain ⟨z,t,hit⟩ := r
  have a := t.history s g (History.begin g sm) cap (by omega)
  have state := (t.follow s g (by omega)).1
  obtain ⟨k,x,lo,tag,b⟩ := a.next s state cap lt (by omega)
  exact ⟨k,x,_,lo,tag,b,by omega⟩

/-- In the type-three critical phase any stretch beginning no later than
    the shift reaches the large boundary, even if it starts below zero. -/
theorem highAtQ (s : Scale h f) (g : State h f 2 3 i w)
    (r : Stretch h 2 i w (10^h) z) (early : i≤10^(h-1)) :
    (9*10^(h-1):Nat)≤ z+10*h+1 := by
  let Q := 10^(h-1)
  change i≤ Q at early
  have o : Zone h 2 3 1 Q (9*Q) := by
    simpa only [Nat.one_mul] using Zone.make (c:=2) (a:=1) (p:=3) (b:=1) s (by decide) rfl (by decide)
  have huge : 300*(h-1)+600< Q := Reverse.growth D _ (by have := s.big;omega)
  have eq : Q+9*Q=10^h := o.sum
  have hi : Q≤10^h := by omega
  obtain ⟨u,l,t⟩ := r.split early hi
  have head := (l.follow s g hi).1
  by_contra bad
  have low : z+10*h+1<((9*Q:Nat):Int) := by change ¬ ((9*Q:Nat):Int)≤_ at bad;omega
  have neg : u<0 := by
    by_contra nonneg
    have test := o.noReady (i:=0) s head t low (by omega)
    unfold Ready at test
    omega
  obtain ⟨small,tail⟩ := t.first (by omega)
  have one := advance s head (by omega) small
  have below : trial D h 2 Q u<0 := by
    by_contra n
    have pos : 0≤ trial D h 2 Q u := by omega
    have test := o.noReady (i:=1) s one tail low pos
    have tag := o.tag (i:=1) one pos
    unfold Ready at test
    unfold Tag at tag
    rw [if_neg (by decide : ¬1%2=0)] at tag
    omega
  obtain ⟨small',tail'⟩ := tail.first (by omega)
  have two := advance s one (by omega) small'
  have leading (j : Nat) (hj : j≤2) : D.s (Q+j)=1+j := by
    have d := splitDigits (n:= h-1) (J:= Q) (u:= j) (Nat.dvd_refl _) (by omega)
    rw [d,D.small j (by change j<10;omega),show D.s Q=1 from D.powSum _]
  have bound (j : Nat) (hj : j≤1) (v : Int)
      (state : State h f 2 3 (Q+j) v) (neg : v<0) :
      v+(8*h:Nat)-1≤ trial D h 2 (Q+j) v := by
    have lo := state.floor
    have hi' := s.high (10^h-1-(Q+j))
    have ds := shortDigits (by have := s.big;omega : 64≤ h) (by omega : (-1-v).toNat≤81*h)
    rw [trial,if_neg (by omega : ¬0≤ v)]
    change v+(8*h:Nat)-1≤ v+(9*h:Nat)+2-D.s (-1-v).toNat-D.s (Q+j+1)
    rw [Nat.add_assoc Q j 1,leading _ (by omega)]
    omega
  have b := bound 0 (by decide) u head neg
  have d := bound 1 (by decide) (trial D h 2 Q u) one below
  rw [Nat.add_zero] at b
  have e := head.floor
  have := s.high (10^h-1-Q)
  have := s.big
  unfold Q at *
  have test := o.noReady (i:=2) s two tail' low (by omega)
  unfold Ready at test
  omega

end Classification.Decimal.PairCycle.Sort

-- PairLate
namespace Classification.Decimal.PairCycle.Sort
open Clock
open Envelope (Track)
variable {h c p i j k x y a B T : Nat} {w z v : Int} {f : Nat → Nat}

/-- An uninterrupted nonnegative portion remembers the exact loss
    on a late re-entry from below zero or on a repeated row. -/
def Suffix (h p a B i : Nat) (w : Int) :=
  0≤ w → ∃ k x, cut h≤ k ∧ x≤9*h+3 ∧ x≤1+D.s (10^h-1-(B+k)) ∧
      Stamp p a 0 k x ∧ Track a 0 k x i w.toNat

theorem Zone.seed (o : Zone h 2 p a B T)
    (g : State h f 2 p (B+i) w) (lo : cut h≤ i)
    (sm : w.toNat≤9*h+3)
    (clip : w.toNat≤1+D.s (10^h-1-(B+i))) :
    Suffix h p a B i w := by
  intro pos
  have typ := g.tag.1
  exact ⟨i,w.toNat,lo,sm,clip,ofTag typ (o.tag g pos),.start⟩

theorem Zone.extendSuffix (o : Zone h 2 p a B T) (s : Scale h f)
    (g : State h f 2 p (B+i) w) (lo : cut h≤ i)
    (start : Suffix h p a B i w) (below : i+1< T)
    (sm : trial D h 2 (B+i) w<(10^h:Nat)) :
    Suffix h p a B (i+1) (trial D h 2 (B+i) w) := by
  have hh : B+i<10^h := by have := o.sum;omega
  have lt : i< T := by omega
  by_cases pos : 0≤ w
  · intro high
    obtain ⟨k,x,lo,small,clip,tag,t⟩ := start pos
    have eq := o.step lt pos
    refine ⟨k,x,lo,small,clip,tag,Track.step t (by omega) ?_⟩
    have := residue i
    have := residue w.toNat
    unfold Envelope.phase
    omega
  have next := advance s g hh sm
  rw [Nat.add_assoc] at next
  have cap := gain g
  apply o.seed next (by omega) (by omega)
  have comp : D.s (10^h-1-(B+(i+1)))+D.s (B+(i+1))=9*h :=
    D.complement h _ (by change B+(i+1)<10^h;have := o.sum;omega)
  rw [trial,if_neg pos]
  change (w+(9*h:Nat)+2-D.s (-1-w).toNat-D.s (B+i+1)).toNat≤_
  rw [Nat.add_assoc B i 1]
  omega

theorem Zone.collect {i : Nat} {w : Int} (o : Zone h 2 p a B T) (s : Scale h f)
    (g : State h f 2 p (B+i) w) (lo : cut h≤ i)
    (start : Suffix h p a B i w)
    (r : Stretch h 2 (B+i) w (10^h-1) z) :
    Suffix h p a B (T-1) z := by
  have hi := r.order
  have lim := o.sum
  by_cases e : i= T-1
  · subst i
    rw [← r.same (by omega)]
    exact start
  have lt : B+i<10^h-1 := by omega
  obtain ⟨sm,tail⟩ := r.first lt
  have state := advance s g (by omega) sm
  rw [Nat.add_assoc] at state tail
  exact o.collect s state (by omega) (o.extendSuffix s g lo start (by omega) sm) tail
termination_by T-i
decreasing_by omega

theorem Zone.suffixCap (o : Zone h 2 p a B T) (s : Scale h f)
    (lo : cut h≤ k) (small : x≤9*h+3)
    (tag : Stamp p a 0 k x) (r : Track a 0 k x j y) (hi : j< T) :
    y≤ peak h := by
  have span := o.sum
  have fit := ample s
  have hh := s.big
  have cap : x≤10^(h/10) := by change x≤ floor h;omega
  exact (late (by omega : 3≤ h/10) (Nat.le_refl (2*(h/10)+10))
    (by omega : 2*(h/10)+10< h) (by have := o.crit;omega)
    lo (by omega) cap tag r).1

theorem Zone.drainSuffix (o : Zone h 2 p a B T) (s : Scale h f)
    (lo : cut h≤ k) (small : x≤9*h+3)
    (tag : Stamp p a 0 k x) (r : Track a 0 k x j y) (hi : j< T) :
    y+(j-max k (T-10^(h/5)))≤ peak h ∧
      (T-10^(h/5)≤ k → k< j → y+3*h≤ x) := by
  induction r with
  | start =>
    have := ample s
    omega
  | @step t u v path le update ih =>
    have before := path.time
    have prev := ih (by omega)
    by_cases early : t< T-10^(h/5)
    · have top := o.suffixCap s lo small tag (Track.step path le update) hi
      omega
    have top := o.suffixCap s lo small tag path (by omega)
    have fit := ample s
    have ds : D.s u≤9*(h/5) := D.lowDigits (h/5) _ (by change _<10^(h/5);omega)
    have id := o.sum
    have near : 10^h-1-(B+t)<10^(h/5) := by omega
    have cost : D.s (10^h-1-(B+t))≤9*(h/5) := D.lowDigits (h/5) _ near
    have comp : D.s (10^h-1-(B+t))+D.s (B+t)=9*h :=
      D.complement h _ (by change _<10^h;omega)
    have digits := o.digits t (by omega)
    have := s.big
    have fall : v+3*h≤ u := by omega
    have eq : k= t → u= x := fun e => path.same e.symm
    omega

theorem Zone.negative (o : Zone h 2 p a B T) (s : Scale h f)
    (g : State h f 2 p (10^h-1) z) (b : Suffix h p a B (T-1) z) : z<0 := by
  by_contra bad
  obtain ⟨k,x,lo,sm,clip,tag,r⟩ := b (by omega)
  have top := r.time
  have span := o.sum
  have pos : 0<10^h := D.pow_pos _
  have Tpos := o.room
  have posQ : 0<10^(h-1) := D.pow_pos _
  have drop := o.drainSuffix s lo sm tag r (by omega)
  have big := s.big
  have huge : 2*10^(h/10+4)<10^(h/5-1) :=
    D.double (by omega : h/10+4< h/5-1)
  have pow : 10^(h/5)=10*10^(h/5-1) := by
    rw [← Nat.pow_succ',show (h/5-1).succ= h/5 by omega]
  change peak h<10^(h/5-1) at huge
  have near : 10^h-1-(B+k)<10^(h/5) := by omega
  have bound : D.s (10^h-1-(B+k))≤9*(h/5) := D.lowDigits (h/5) _ near
  have e : k= T-1 := by omega
  rw [show 10^h-1-(B+k)=0 by omega,D.s_zero] at clip
  have eq := r.same e.symm
  have even : 10^h%2=0 := by rw [ten s];omega
  have r9 := power h
  obtain ⟨typ,ph⟩ := g.tag
  split at ph <;> omega

theorem Zone.lastNegative (o : Zone h 2 p a B T) (s : Scale h f)
    (g : State h f 2 p i w) (lo : B+cut h≤ i)
    (small : w.toNat≤9*h+3) (clip : w.toNat≤1+D.s (10^h-1-i))
    (lt : i<10^h) (r : Stretch h 2 i w (10^h) z) :
    ∃ u, State h f 2 p (10^h-1) u ∧ Walk h 2 i w (10^h-1) u ∧ u<0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : B≤ i)
  obtain ⟨u,front,_⟩ := r.split (by omega : B+k≤10^h-1) (by omega)
  obtain ⟨state,path⟩ := front.follow s g (by omega)
  have a := o.seed g (by omega) small clip
  exact ⟨u,state,path,o.negative s state (o.collect s g (by omega) a front)⟩

end Classification.Decimal.PairCycle.Sort

-- PairCell
-- Data
section
namespace Classification.Decimal.Cell

/-- A six-bit increment for the upper envelope in each residue class. -/
def increments : Nat :=
  0x9238a181f79d71b8e28607de75c6da8a181f79d71b6998607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d28e28607de75c6da8a181f79d71b6998607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134918a181f79d71b6998607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d24508607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f81f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce7de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d79d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c75c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49a6585d65544d28e28607de75c6da8a181f79d71b6998607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134918a181f79d71b6998607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d24508607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f81f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce7de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d79d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c75c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894596175955134918a181f79d71b6998607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d24508607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f81f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce7de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d79d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c75c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2486585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2484185d65544d24508607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f81f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce7de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d79d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c75c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2486585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b28920761759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073d759551349140f81f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce7de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d79d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c75c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2486585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b28920761759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c65d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c63965544d24503ce7de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d79d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c75c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2486585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b28920761759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c65d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718559551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718535551349140f38d79d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c75c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2486585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b28920761759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c65d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718559551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c61445544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c61443144d24503ce34c75c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2486585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b28920761759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c65d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718559551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c61445544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b28920718510351349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b2892071851032d349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2486585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b28920761759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c65d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718559551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c61445544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b28920718510351349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b2892071851032ca2481c61440c24d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b2892071851032ca2481c61440c22924503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2486585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b28920761759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c65d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718559551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c61445544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b28920718510351349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b2892071851032ca2481c61440c24d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b2892071851032ca2481c61440c228920718510308149140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b2892071851032ca2481c61440c22892071851030812481c61440c2040

def ceiling (x : Nat) := x+(increments >>> (6*x))%64

/-- Index k represents the signed increment k-53, with half-prices
    floor(5000 * (4/5)^(58-k)) for coefficient five. -/
def rates : Nat :=
  0x143bb00a1dd8050eec0287760143bb00a1dd8050eec0287760143bb00a1dd8050eec0287760143bb00a1dd8050eec0287760143bb00a1dd8050eec0287760143bb00a1dd8050eec0287760143bb00a1dd8050eec0287760143bb00a1dd8050eec0287760143bb00a1dd8050eec0287760143bb00a1dd8050eec0287760143bb00a1dd80422ca81a78400a9680043c3301b1ae00ad78c04563801bc1600b1a280470dc01c6be00b5e60048c2001d1a800ba42004a81001dcd000bebc004c4a001e84000c350004e20001f40000c800005000002000000ccc00051e00020c0000d1800053e0002180000d6800055c0002240000db00005780002300000e000005a00002400000e400005c00002400000e800005c00002400000f000006000002400000e000006000002000000c000006000002000001000000400000200000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def half (k : Nat) := (rates >>> (k*25))%33554432

def schedule : Nat :=
  0x287760a1dd8287760a1dd8287760a1dd8287760a1dd8287760a1dd8287760a1dd8287760a1dd8287760a1dd8287760a1dd82876eca1dbb2876eca1dbb2876eca1caf2854a4a15292854a4a15292854a4a15292854a4a15292854a4a1529282e34a0b8d282e34a0b8d282e34a07cd281f34a07cd281f34a07cd281f349fd1b27e1349f84d27e1349f84d27e1349f84d27d2349f48d27c5d49d6792759e49d679274ae49d2b9274ae49d2b9274ae49d2b9274ae49d2b9274a949d2a527448c9cdeb2737ac9cdeb2737ac9cbe1272f849cbe127194c9c65327194c9c6532706649c1992706649c1772705dc9c1772705dc9be8526fa149b0e526c3949b0e526c3949b0e526c3949b0c326a10c9a84326a10c9a84326a10c998d726635c998d726635c998d726635c9935d264d749935d25ccbc96e7525b9d496e7525b9d496e5325b94c968fb25a3ec968fb25a3ec968fb25a3ec966b9259ae4966b9259ae4966b925983496119258464961192564649591925646495379254de495379254de495379254de495379254de495379254ddc944392510e4944392510e49443924fa6493e9924fa6493e9924fa6493e9924b794926292498a4926292498a4926292498a49208724821c91b7723c4548f11523c4548eb7523add48eb7523add48eb7323adcc8eb7323adcc8eb7323adcc8eab7238fc48e3f1238fc48e3f123830c8e0c323830c8e0c32366548d9952360d48d0772341dc8d0772341dc8d0772341dc8d077232f8c8cbe322d9848b66122d9848b66122d9848b66122d9848aa9f22aa7c8aa9f22aa7c8aa9f224334890cd224334890cd224334890cd22342488d092234248577b21397484e5d21397484e5d21397484e5d21397484a99212a6484a99212a6484a9921147c8451f21147c8451f21147c8432920e5f48397d20e5f482f9d20be7482f9d20be74823fb208fec823fb208fec823fb208fec823fb208fec823fb20385480e1520385480e1520385480e15200d748035d200d748035d200d747e9471f7c7c7df1f1f7c7c7df1f1f7c7c7df1f1f519c7d4671f39ac78ce51e2fec78bfb1e050c781431e050c781431e050c781431e050c781431e050c781431e050c7788f1de23c7788f1de23c7708f1dc23c7708f1dc23c7708f1dc23c763331d5b9c756e71d5b9c756e71d5b9c756e71d5b9c756e71d4bf4731291cb87c72e1f1cb87c72e1f1cb87c72e1f1cb87c72e1f1cb87c72e1f1cb87c6f6751bd9d46f6751bd9d46f6751bd9d46ebbb1baeec6ebbb1b863468e711a39a468b671a2d9c68b671a2d9c68b671a0edc683b71a0edc683b71a0edc6811519eca467b2919eca467b2919da1c6766319b75466dd5196554659551965546595519300464c0119300464c0119300464c0119300464c0119300462363188d8c62363188d8c62363188d8c619051864146190518641461905184abc5d9fd1767f45d9fd1767f45d9fd1767f45c9491725245bfe7156b64557e3155f8c54d8515361454d851536145472f151cbc5472f151cbc5472f151cbc5472f14ec9c53b2714ec9c53b2714cdbc52f2114bc8452f2114bc8452f21147a3c504bf1412fc504bf1412fc504bf1412fc504bf1412fc504bf13f2c04cb6b132dac4cb6b132dac4cb6b1314044c5011314044c5011314044c50111be9c46fa711be9c46fa711be9c46fa71184b84612e1184b844f090f33bc3ccef0f33bc3c6850f1a143c6850ef9d83be760ef9d83be760ef9d83be760ee03c3b80f0ebe3c3af8f0ebe3c3af8f0e979c399ff0e67fc3994e0e653838bd10e2f44364eb0d93ac364eb0d59c8356720d59c8356720d59c8356720c8f34323cd0c8f34323cd0c8f34323cd0c1b08306c20c1b08306c20c1b08306c20ac44c2b1130ac44c2b1130ac44c2b1130a3aa028ea80a212c20b6407964c1e593075c041d7010722201c8880722201c783070ca01c328070ca01b0ef06c3bc1a6f8069be01a6f80649bc1926f0649bc1926f0649bc19208060c68179d005dfe81706e05a4301579405598014c2605229813f0604d7e811e2d042e0410b81042e040f4270328300c4ac0312b00b273029de80958001ed50068be01a2f805435010d600249c003560005720000e40000000000000000

def credit (j : Nat) := (schedule >>> (j*22))%4194304
def fee (x : Nat) := credit (x/18)
def top (j : Nat) := (j+1)*18-1
def goal : Nat := 663000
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

def phases : List Nat := [3,6]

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
  blocks : ∀ j<555, fullCheck j= true

/-- Both kinds of word use the envelope of a fixed residue class. -/
def Account (b n x p : Nat) :=
  goal≤ p ∨ ∃ y u, x≤ y ∧ y<10000 ∧ x%9= y%9 ∧ u≤ p ∧ run b n y u= true

variable {b n x y p q j : Nat}

private theorem orderCheck :
    (List.range 555).all (fun t => decide (credit t≤ credit (t+1)) &&
      decide (credit t< goal → top t<10000))= true := by decide +kernel

theorem scheduleSpec (hj : j<555) :
    credit j≤ credit (j+1) ∧ (credit j< goal → top j<10000) := by
  have g := List.all_eq_true.mp orderCheck j (List.mem_range.mpr hj)
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using g

theorem creditMono (le : x≤ y) (hi : y≤555) : credit x≤ credit y := by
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
    ∃ j, j<555 ∧ credit j= fee x ∧ credit j≠credit (j+1) ∧
      x≤ top j ∧ top j<10000 := by
  have last : credit 555= goal := by decide +kernel
  suffices walk : ∀ n j, j+n=555 → credit j= fee x → x≤ top j →
      ∃ t, t<555 ∧ credit t= fee x ∧ credit t≠credit (t+1) ∧
        x≤ top t ∧ top t<10000 from
    walk (555-x/18) (x/18) (by omega) rfl (by unfold top;omega)
  intro n
  induction n with
  | zero =>
    intro j lim e _
    rw [show j=555 by omega,last] at e
    omega
  | succ n ih =>
    intro j lim e fit
    by_cases g : credit j= credit (j+1)
    · exact ih (j+1) (by omega) (g.symm.trans e) (Nat.le_trans fit (top_step j))
    exact ⟨j,by omega,e,g,fit,(scheduleSpec (by omega : j<555)).2 (by omega)⟩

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

def price (h s : Nat) := 4^s*5^(9*h-s)
def wt (h x : Nat) := price h (D.s x)

def unit (h c A : Nat) := 5^(5-c)*wt h A
def clk (h c i : Nat) := 4^(5-c)*wt h i

variable {h i A k u v p l c : Nat}

theorem exchange (hu : u≤9*h) (hv : v≤9*h) (eq : u+p= v+k) :
    price h u*(4^p*5^k)= price h v*(4^k*5^p) := by
  have id (x y z : Nat) :
      price h x*(4^y*5^z)=4^(x+y)*5^(9*h-x+z) := by
    rw [price,Nat.pow_add,Nat.pow_add]
    simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  rw [id,id,eq,show 9*h-u+k=9*h-v+p by omega]

theorem smaller (le : u≤ v) (hi : v≤9*h) : price h v≤ price h u := by
  have e := exchange hi (Nat.le_trans le hi) (by omega : v+0= u+(v-u))
  simp only [Nat.pow_zero,Nat.one_mul,Nat.mul_one] at e
  have g := Nat.mul_le_mul_left (price h u) (Nat.pow_le_pow_left (by decide : 4≤5) (v-u))
  rw [← e] at g
  exact Nat.le_of_mul_le_mul_right g (Nat.pow_pos (by decide))

theorem ratio (hi : u+l≤9*h) :
    price h (u+l)*5^l= price h u*4^l := by
  have g := exchange hi (show u≤9*h by omega) (show u+l+0= u+l by omega)
  simpa only [Nat.pow_zero,Nat.one_mul,Nat.mul_one] using g

/-- Moving the coefficient from c to five shifts the exponent on the
    clock side by 5-c. -/
private theorem shifted {d : Nat} (hu : u≤9*h) (hv : v≤9*h) (eq : u+p= v+d+k) :
    (5^d*price h u)*(4^p*5^k)=(4^d*price h v)*(4^k*5^p) := by
  have e := exchange hu hv (show u+p= v+(d+k) by omega)
  rw [Nat.pow_add,Nat.pow_add] at e
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] at e ⊢
  exact e

private theorem checkRates : (List.range 122).all (fun k =>
    decide (half k*5^58*4^k≤5000*4^58*5^k) &&
    decide (104≤ k → goal≤ half k))= true := by decide +kernel

theorem costSpec (hk : k<122) :
    half k*5^58*4^k≤5000*4^58*5^k ∧ (104≤ k → goal≤ half k) := by
  have t := List.all_eq_true.mp checkRates k (List.mem_range.mpr hk)
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using t

/-- k represents the effective single-step coefficient plus 53.
    All comparisons use the same integer denominator. -/
theorem charge (hc : c≤5) (hk : k<122) (hi : D.s i≤9*h) (hA : D.s A≤9*h)
    (eq : D.s A+c+53= D.s i+k) : half k*unit h c A≤5000*clk h c i := by
  have step := shifted hA hi (show D.s A+58= D.s i+(5-c)+k by omega)
  have t := (costSpec hk).1
  have g := Nat.mul_le_mul_left (5^(5-c)*price h (D.s A)) t
  rw [Nat.mul_assoc (half k),Nat.mul_left_comm _ (half k),Nat.mul_assoc 5000,
    Nat.mul_left_comm _ 5000,step] at g
  rw [Nat.mul_comm (5^58),← Nat.mul_assoc (half k),← Nat.mul_assoc 5000] at g
  exact Nat.le_of_mul_le_mul_right g
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

theorem ratioBound {M N : Nat} (hi : D.s A≤9*h) (gap : D.s i+(5-c)+l≤ D.s A)
    (test : M*4^l≤ N*5^l) : M*unit h c A≤ N*clk h c i := by
  have g := Nat.mul_le_mul_left M (Nat.mul_le_mul_left (5^(5-c)) (smaller gap hi))
  have r := shifted (Nat.le_trans gap hi) (show D.s i≤9*h by omega)
    (show D.s i+(5-c)+l+0= D.s i+(5-c)+l by omega)
  simp only [Nat.pow_zero,Nat.one_mul,Nat.mul_one] at r
  have t := Nat.mul_le_mul_left (4^(5-c)*price h (D.s i)) test
  apply Nat.le_trans g
  suffices q : M*(5^(5-c)*price h (D.s i+(5-c)+l))*5^l≤ N*(4^(5-c)*price h (D.s i))*5^l from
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
  have step := Nat.pow_le_pow_left (by decide : 2*4^10≤5^10) l
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at step
  have g := Nat.mul_le_mul (show goal*4^187≤2*5^187 by decide +kernel) step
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

def den : Nat := 5^9
def factor (q : Nat) := 4^q*5^(9-q)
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
    997*radixSum^k+1000*margin k≤1000*total (mass k) (10^k) := by
  rw [eq]
  have numeric : 997*radixSum^4+1000*margin 4≤1000*radixSum^4 := by decide +kernel
  exact Nat.le_trans numeric (Nat.mul_le_mul_left 1000 baseMass)

theorem withMargin {k : Nat} (hk : 4≤ k) :
    997*radixSum^k+1000*margin k≤1000*total (mass k) (10^k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : k=3
    · exact initialStep (by omega : k.succ=4)
    have h := Nat.mul_le_mul_left radixSum (ih (by omega))
    rw [Nat.mul_add,Nat.mul_left_comm radixSum 997,Nat.mul_left_comm radixSum 1000,
      Nat.mul_left_comm radixSum 1000 (total _ _)] at h
    have := marginStep (by omega : 4≤ k)
    have := copies k
    rw [show radixSum^k.succ= radixSum*radixSum^k from Nat.pow_succ']
    omega

theorem lower {k : Nat} (hk : 4≤ k) :
    997*radixSum^k≤1000*total (mass k) (10^k) :=
  Nat.le_trans (Nat.le_add_right _ _) (withMargin hk)

theorem goodBound {k : Nat} (hk : 4≤ k) (n : Nat) :
    997*(den^n*radixSum^k)≤1000*total (mass (n+k)) (10^k) := by
  have g := Nat.mul_le_mul_left (den^n) (lower hk)
  rw [goodTotal,Nat.mul_left_comm 997,Nat.mul_left_comm 1000]
  exact g

theorem keep (hk : 40≤ k) :
    996*radixSum^k≤1000*span (mass k) (10^(k-12)) (10^k) := by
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
    996*radixSum^k*wt n p≤1000*span (mass (n+k)) (p*10^k+10^(k-12)) ((p+1)*10^k) := by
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
    996*radixSum^k*span (wt n) x y≤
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
  if x<10000*A ∧ 10000*(A+1)≤ y then goal*(5^(5-c)*mass h A) else 0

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
    goal*5^(5-c)*span (mass h) M N≤10004*4^(5-c)*span (wt h) i j := by
  obtain ⟨f,b,g⟩ := ledger data hc lim small time tag path
  have e : span (clk h c) i j=4^(5-c)*span (wt h) i j := spanMul _ _ _ _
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
    (test : 1000*(10004*a*(quick 4 2001*radixSum^4))+goal*b*(1000*den^8) <
      goal*b*(997*(den^4*radixSum^4))) :
    10004*a*total (wt (4+k)) (2001*10^k) <
      goal*b*span (mass (4+k)) (10^(k-4)) (10^k) := by
  have clock : total (wt (4+k)) (2001*10^k)= quick 4 2001*radixSum^k := by
    rw [weightScale k (by decide),quickCorrect (by decide)]
  have lost : total (mass (4+k)) (10^(k-4))≤ den^8*radixSum^(k-4) := by
    rw [← shortTotal,show 8+(k-4)=4+k by omega]
    apply Octal.Cell.mono
    intro i _
    unfold mass
    split <;> omega
  have scale := Nat.mul_lt_mul_of_pos_right test
    (show 0< radixSum^(k-4) from Nat.pow_pos (by decide))
  rw [Nat.add_mul] at scale
  simp only [Nat.mul_assoc _ _ (radixSum^(k-4)),← Nat.pow_add,
    Nat.add_sub_of_le (show 4≤ k by omega)] at scale
  have upper := Nat.mul_le_mul_left (goal*b) (Nat.mul_le_mul_left 1000 lost)
  have lower := Nat.mul_le_mul_left (goal*b) (goodBound hk 4)
  rw [Nat.mul_left_comm (goal*b) 1000] at lower
  rw [Nat.mul_left_comm (goal*b) 1000 (total _ _)] at upper
  rw [clock,span,Nat.mul_sub]
  omega

theorem budget {k : Nat} (hk : 4≤ k) :
    10004*4^4*total (wt (4+k)) (2001*10^k) <
      goal*5^4*span (mass (4+k)) (10^(k-4)) (10^k) :=
  budgetCore hk (by decide +kernel)

end Classification.Decimal.Cell
end

-- Delay
section
namespace Classification.Decimal.Cell
open Envelope Octal.Grid
open Octal.Cell (total extendTotal)

theorem delayCore {k c : Nat} (data : DataOK) (hk : 4≤ k) (hc : c≤5)
    (test : 10004*4^(5-c)*total (wt (4+k)) (2001*10^k) <
      goal*5^(5-c)*span (mass (4+k)) (10^(k-4)) (10^k)) :
    Delay c 0 ((10^k-1)) (10^(4+k)) (2001*10^k) := by
  intro i j x y time low tag path
  have size : 10^k≤10^(4+k) := D.pow_mono (by omega : k≤4+k)
  have big : 10000*10^k=10^(4+k) := by rw [Nat.pow_add]
  have gap : 10^k-1<10000*10^(k-4) := by
    change _<10^4*10^(k-4)
    rw [← Nat.pow_add,Nat.add_sub_of_le hk]
    have : 0<10^k := Nat.pow_pos (by decide)
    omega
  have lim : j≤10^(4+k) := by rw [← big];omega
  by_cases top : 10^(4+k)≤ y
  · have g := passage data hc size (Nat.lt_of_le_of_lt low gap) lim
      (by rw [big];exact top : 10000*10^k≤ y) tag path
    have cost := Nat.le_trans (spanTotal (wt (4+k)) i j) (extendTotal _ time)
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans g (Nat.mul_le_mul_left _ cost)) test)
  omega

theorem delay {m : Nat} (data : DataOK) (hm : 8≤ m) :
    Delay 1 0 (10^(m-4)-1) (10^m) (2001*10^(m-4)) := by
  have t : 4≤ m-4 := by omega
  have g := delayCore (c:=1) data t (by decide) (budget t)
  rw [Nat.add_sub_of_le (by omega : 4≤ m)] at g
  exact g

end Classification.Decimal.Cell
end

-- PairChart
/-! Coefficient intervals for the paired phases. The data specify candidate
bounds only. The comparison and the coverage are checked in Lean. -/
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
    by_cases hit : x=y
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
    have f : credit 555 = goal := by decide +kernel
    exact Nat.le_trans (creditMono (show x/18 ≤ 555 by omega) (Nat.le_refl _))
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
namespace Classification.Decimal.Cell

/-- At length 100 the initial row is a full bin. Otherwise it is
    an initial suffix ending at the next word boundary. -/
def origin (j n b : Nat) := if n=100 then top j else 19+index b n
def purse (j n b : Nat) := if n=100 then credit j else half (index b n)
def limit (n : Nat) := if n=100 then 104 else 104-(n/10+n%10)
def exactPhase (j n b q : Nat) := run b n (round (origin j n b) b q n) (purse j n b)
def classTest (j n b q : Nat) (small : Bool) :=
  let x := origin j n b
  if small then
    guide true b b n (x-(x+b+q+8*(100-n))%3) (purse j n b)
  else exactPhase j n b (q+3) && exactPhase j n b (q+6)

def strip (j n l u m : Nat) :=
  if m=0 then guide false l u n (origin j n u) (purse j n l)
  else decide (l=u) && classTest j n l 0 (decide (m = 1))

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

theorem originBounds (hj : j < 555) (hn : n ≤ 100) (hb : b < 104) :
    9 ≤ origin j n b ∧ origin j n b < 10000 := by
  unfold origin index top
  split <;> omega

theorem classSound {small : Bool} (hj : j < 555) (hn : n ≤ 100) (hb : b < 104)
    (ok : classTest j n b r small = true) (mem : q=r+3 ∨ q=r+6) :
    exactPhase j n b q = true := by
  cases small with
  | false =>
    simp only [classTest,Bool.false_eq_true,if_false,Bool.and_eq_true] at ok
    rcases mem with rfl|rfl
    · exact ok.1
    exact ok.2
  | true =>
    simp only [classTest,if_true] at ok
    have h := originBounds hj hn hb
    unfold exactPhase
    refine guideSound (Nat.le_refl _) (Nat.le_refl _) hb hn ?_ ?_ (Nat.le_refl _) ?_ ok
    · unfold round
      omega
    · omega
    intro _
    unfold round
    exact ⟨rfl,by omega⟩

theorem stripSound (hj : j < 555) (hn : n ≤ 100) (lo : l ≤ b) (hi : b ≤ u)
    (hu : u < 104) (ok : strip j n l u m = true) (mem : q ∈ phases) :
    exactPhase j n b q = true := by
  have hb : b < 104 := by omega
  unfold strip at ok
  split at ok
  · unfold exactPhase
    refine guideSound lo hi hb hn ?_ (originBounds hj hn hu).2 ?_ (by simp) ok
    · unfold round origin index
      split <;> omega
    unfold purse
    split
    · exact Nat.le_refl _
    exact halfMono (by unfold index; omega) (by unfold index; omega)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨eq,hit⟩ := ok
  rw [show b=l by omega]
  simp only [phases,List.mem_cons,List.not_mem_nil,or_false] at mem
  exact classSound hj hn (by omega) hit (by omega)

theorem partitionSound (hj : j < 555) (hn : n ≤ 100)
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
namespace Classification.Decimal.Cell

/-- Rows are 17 instructions of ten bits each, indexed by the bin or length.
    Every use checks the endpoints, membership, and the selected trajectories. -/
private def fullWords : Nat := 0x6704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006716c1200000000000000000000000670fc1a0551424c920440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006713c1d26117458150500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006710c1c46017054140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670811a0651805c150000000000000000000019c330751a4641805c1605400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c2a0701a064170580000000000000000000000000000000000000000000000000000000000000000000000670851b0681805400000000000000067150214751c46d1a4651825c160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c3d0811d4711b46919260174408f038000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670891d4709b468990601103c000000000000000000000000000000000000000000000000000000000000670891d4701b468990601204000000000006714c214751c06d1a2641824c12244100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067114202751c46c9a0649404c1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c274789d0711b268194591545093248910400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c254791d4709b06917459152501304800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006709c1e0749c06d1725815050130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c260781d2701b46017058150501200000000000000000000000000000000000000000000000000000670ac9f2789d0711a4651845d16254140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c4c0841e0751a2649805c1500000000000000019c2907c1e0751b469192601705400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000671542207c1e4711b4689926017000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c2407d1d4709b068170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c242801f4791d4711b4691926097058000000000067100222801f4791d4711b469192601700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067154230811f4791d4711b468990600e0000000000000000000000000000000000000000000000000019c240811f4791d4711b46899061122441000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c310851f4791d0711b2681904c120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c310851f4781d0709b068140480000000000670c02147c9e2751c26c1a2541404c1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c3f0891f4781d4701b45d164549424c920440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c3e0891f4789d2701b4611745895050130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670901f0781d071190601705400000000000019c3b0881f2781d46919260172581500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670942007c1e46c9a064170580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c280841f0751c26d1a0641805c0000000000000006709c2107d1d4711b0681906017000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c250811d0701b068180000000000000000000000000000000000000000000000000000000000000006711c230809e4741c06817000000000019c3808c210811f4791d4711b4689906000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067134240852047d1e4751c46c9a06492244100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c250852047d1e4751c46c9a06412000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670ac222811f4781d4709b0681200000000670ac224811f4781d4709b068950509304800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670d8234811f2791d2701b258150500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c3208d2027c1e2741c461172581504c000000000000000000000000000000000000000000000000000019c4d0912007c1e2741c0611705815050000000019c4a0912047d1e2741c4651825c96054140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670942007c9e0751a0641805c16050000000000000000000000000000000000000000000000000000019c2a088a027c1e4711b46919460970580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006709c210801f4751c46c9a064170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c58094210811e4751c26c9a06400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c260851e2741c0640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067098a20852047d1e4751c46c9a26418000000000019c33090a20852047d1e4751c46c9a06400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c65098224811f4791d4709b068120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c2c08d214811f2791d2701b05000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670cc244852007c1e2741c05414000000000019c33091212811f4789d0711725815050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670c4244852007d1e075194611725895250130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670c824484a047c9e0751a4651825c162541400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670a823084a007d1c46c9a2649805c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006709c22084204749c26c1a064000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c2a08c214789d4701b2681900000000000000019c2908c2147d1e4741c26c1a064000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c2a08c2147c1e0741c06800000000000000000000000000000000000000000000000000000000000000000670c0240851f0781c0640000000000670d02528c224852047d1e4751c26c1a000000000019c34094a3089214811f4791d4709b068000000000000000000000000000000000000000000000670f82608d224852047d1e4749c06c1a25093048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670b424489214801f4789d070970581400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c3409522484a047c9e07519260172581500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c34095220842027c1e06919060170000019c3309522484a027c1e2711b468992601705800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c5e09c220842007d1c06c1a0580000000000670b024288a10811e4751c46d1a26418000000000019c5409c23288a10811e4751c46c9a06400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000671202708c224811f4789d2701b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c2808d2027c1e0701b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c39098234852007c1d0680000000000670d42629023489214811f4791d2701b0000000000000670fc27091224852047d1e2741c0540000000000671002709123489214811f4789d070130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006717828091224852047d1e2741c05000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670b82548d22484a047c9e07415000000000019c2e09523489210811f2781d05c1605400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670d82648d224842027c1e06417058000000000000000670d82648ca24842027c1e06417000000000019c3509923088a12809f0781926017058000000000000000000000000000000000000000000000670cc2648d220852007d1c46d1a4649825c96054000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670d02648d22284a007d1c46d1a2641805c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c4e0a0a428ca20851f4791d4709b268190000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c33098230891f2781d0701b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670b42508c1f0781d06c00000000000019c3b09c2408d214811f2789d2701b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c29091212801f0741c00000000000000000000000000000000000000000000000000000000000019c3a09c24489210801e0741b000000000019c3609ca509123489214811f4789d0700000000000670d8272942448d224852047d1e2741c0000000000000000000000000000000000000000000000000000067100280952448d224852047c9e0741400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c560a42549123489214811f2781d2581500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670bc2649123488214809f078990601705800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670bc2649123489212801f0681905c0000000000670c026490a3289212801f0781a06017000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670d82749023088a10801c06c1a06400000670d42749123288a10801e4751c46c9a0641800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006710028090230891e0741c06800000000000019c3309ca428c224811f4791d2701b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670d027090234811f0789c06c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c4a0a425091224852047c9e074000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c2a095222842007c1e074000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670ec28095234882107c1c000000000019c370a0a60952448d224852047c9e0740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067104290992549123489214809f078140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c570a8264952448d224852027c1e0580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006715c2a0992549123289212801f05c0000000000000000000000000000000000000000000000000000000670c0274952448c22484a007c1905c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c370a12529123088a10801a0640000000000670dc284942428ca22842006c1a0641800000000000000000000000000000000000000000000000000000670dc284942408ca22842006c1a06417000000000000000000000000000000000000000000000000000000019c370a12529023288210709b268190000000000000000000000000000000000000000000000000019c360a125490a3288214791d4709b268190000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c340a025090a30891f4791d4709b0680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000671402a298a5290234852047d1e2741c06c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670ac26094244852027c1e074000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670f0290982548d22484a027c9e07400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670ec290992448c220841f078000000000000000000000000000000000000000000000000000000000000670f0290992448c220841f07400000000000019c2f0a0264952448d224852027c1e000000000019c380a4a70992549123489214809f078000000000000000000000000000000000000000000000000000019c420a8274992549123489212801f05800000000000000000000000000000000000000000019c420a8274992549123489212801f4649825c96054000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000671602b09d264952448d22484a007c99060170000019c580ac274992549123488a10811a2641805c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670dc2909d264952448d222842046c9a06418000000000000000000000000000000000000000000000000670c4284992549123488a10811c26c1a0641800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c310a1264952448ca20851d4709b06899060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000670e02949925091230891e2749c06c18000000000019c370a5264942428c224789d0701b0680000000000670dc2949825090a30891f2789d0701b000000000019c370a5264942428c2247c9e0741c068000000019c370a4a6294a428c2247c1e0741c06c1900000000671082a298a5290a30891f2789d0701b06400000670d429098a5290230892047d1e0741c06c1a00000000670d42909825290230892027c1e0741c06c000000019c350a426094a408c224809f2781d0701b00000000670d42909825290230892027c1e0741c06c00000670c0280982529023089214801f2789d0701a00000000670bc280982529023089214809f2781d068000000019c510aca7098a5090224852027c9e0741c00000000671442b29ca62942428d224852047c1e0740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c2c09c262942428d224852027c9e0741b000000000019c2c09c262952448d224852027c1e0700000000000670b0270982549123489214809f0781d0000000000000000000000000000000000000000000000000019c4d0ac272982549123489212809f0781d000000000019c2f0a0a60952448d22484a027c1e07000000000006712c2b09ca60952448d22484a007c1c000000000019c3d0a8272992549123489212801f07800000000000019c3c0a8270992549123489210801e00000000000000000000000000000000000000000000000000000670ec2a09c264952448ca22842007c1d000000000019c2e0a0270992549123488a10801f07400000000000019c2f0a0270992549123488210801e0000000000000670cc2909ca64952448ca22842007c000000000000000670c42909ca64952448ca20842000000000000000019c310a42729925490a30882107c00000000000019c310a42729925490a3088210801e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def startWords : Nat := 0x550b82809d264952428c2208420078000000000000158300a42749925490a3288210801e0000000000000570c02909d264952428ca2084200780000000000581002b0a02749925490a3288210801e0000000000000590f82b0a02749925490a308821078000000000000168300a42849d264952428c220841e00000000000005b0d42a0a0a7499254902308821078000000000000170330a82829d264952408c220841e00000000000005d0d02a0a0a7499252902308821078000000000000178340a82849d26494a408c220841e0000000000000560d02a0a0a749925290230882107800000000000015c320a82849d26494a408c220841e0000000000160550b4290a12749925290a3088210780000000000591502d0a42849d26494a428c220841e00000000000005a1002c0a42849d26494a408c220780000000000000005b0c82a0a52749925290230881e000000000000000170360ac2949d264942408c220780000000000000005d0d82b0a52749925090230881e000000000000000178360ac2949d262942408c220780000000000000005f0dc2b0a527498a5090230881e00000000000000015c300a82849d262942408c22078000000000000000580bc2a4a127498a5290230881e0000000000000590b82a0a52849d26294a408c22078000000000000168560b82a4a127498a5290230881e00000000000000016c440b42a4a127498a5090230780000000000000005c1102d0a92849d264942408c1e000000000000000174440b42a4a12749825090230780000000000000005e1482e0a92849d260942408c1e00000000000000017c380b0a94a1272982509023078000000000000000600e02c2a52849ca60942408c1e000000000000000160390b0294a1272982509023078000000000000000590e42c0a52849ca62942408c1e000000000000000168370b1294a127298a50902307c00000000000016c580bc2b4a52849d262942408c1f0000000000000000005c0c02b4a52849d260942407c0000000000000005d11c2e0ad294a127498250901f000000000000000178450b82b4a52849c260942407c0000000000000005f1542f0ad294a127098250901f000000000000000180440b82b4a52829c260942407c000000000000000611102e0ad294a027098250901f000000000000000164420b8aa4a52809ca60942407c0000000000000005a1082e4a9294a127298250901f00000000000000016c320b12a4a52849ca6094240800000000000000005c0c42c4a9294a1272982509020000000000000000174590c02c4a9294a127098250800000000000000005e15c300b12a4a52849c26094200000000000000000005f0c4ab4a9294a0270982508000000000000000060158302ad2a4a52809c2609420000000000000000184560c12b4a9292a0270982508000000000000000000188314ad2a4a4a809c2609420000000000000000168450bcab4a9292a0a7098250800000000000000005b1182f4ad2a4a52829c2609420000000000000000170330b52b4a9294a0a7098250840000000000000005d0cc2c4ad2a4a52829c26094210000000000000000005e0c82c4ad2a4a52829c260840000000000000000017c340b52b4a9294a02709821000000000000000000600d42d4ad2a4a4a809c2608400000000000000061164314b12b4a9292a027098210000000000000001884d0c12c4ad2a2a4a809c2608400000000000000063160314b12b4a8292a0270982100000000000000016c370b8ac4ad2a2a4a809c260840000000000000005c0e02e0b12b4a8a94a02709821000000000000000174380b92c4ad2a4a52809c260880000000000000005e0cc2d4b12b4a9294a0270982200000000000000017c500c42d4b12b4a9292a027088000000000000000001803a0b92c4ad2a4a42809c22000000000000000000610e82e4b12b4a8a90a02708800000000000000062108304b4ac4ad2a2a42809c2200000000000000018c4a0c52d2b12b2a8a90a02708800000000000000064104304b42c4ac2a2a42809c220000000000000001703f0bcad0b12b0a8a90a0270880000000000000005d0f82f2b52c4ad2a2a42809c220000000000000001783a0bc2d4b12b4a8a90a02708c0000000000000005f10c310b92c4ad2a4a4a809c23000000000000000180430c02e4b52c4ad2a2a42808c00000000000000000184350bd2d4b12b4a8290a023000000000000000000620d42f4b4ac4acaa0a42808c00000000000000000000630d42f2b42c4ac2a0a02300000000000000000000190350bcad0b0ab0a82808c000000000000000001944d0c4ad0b02b0a8290a0230000000000000001744c0c42e0b52c0ac2a0a4280880000000000000005e110312b82d4b02b0a8290a02300000000000005f158330bc2e4b52c2ad2a0a42809000000000000000060164330bd2d4b0ab4a8290a024000000000000000000610d4304b92d4b12b2a82909000000000000000000188350c12e4b4ac4ac2a0a4240000000000000000000018c370c12e2b4ac0ac2909000000000000000000190380c4ae2b52c0ac2909424000000000000000000650e4310bcae2b42c0a4250900000000000000000000066108320b82d0b02909424000000000000000178460cc2f2b82d2a8292982508c00000000000017c420cc300bc2e2acaa0a4a7098240000000000000001803e0cc300bd2c2ac2a2a027090000000000000000610e4320c12e4b52c0aca90a02400000000000006210c352c8314bd2e4b42c0a8280900000000000000000018c3c0d1302bd2e0b42c0a4240000000000000000000000064128370ccae0b42a09000000000000000000000001943d0d8b00bcac0ac25000000000000000000000000000000198480dc2e094000000000000000000000000067118344952428c22

def checkFull (j : Nat) :=
  (credit j == credit (j+1)) ||
    partitionTest j 100 17 0 ((fullWords >>> (170*j)) % (2^170))

def checkStart (n : Nat) :=
  partitionTest 0 n 17 0 ((startWords >>> (170*n)) % (2^170))

theorem fullSound {j : Nat} (hj : j < 555) (h : checkFull j = true) :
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
  have pr := partitionSound (by decide : 0 < 555) (Nat.le_of_lt hn) h (Nat.zero_le b) high hq
  simpa only [exactPhase,origin,purse,if_neg ne] using pr

end Classification.Decimal.Cell

-- PairCertified
namespace Classification.Decimal.Cell

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem fullRows0 : (List.range' 0 12).all checkFull = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem fullRows1 : (List.range' 12 11).all checkFull = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem fullRows2 : (List.range' 23 9).all checkFull = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem fullRows3 : (List.range' 32 16).all checkFull = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem fullRows4 : (List.range' 48 23).all checkFull = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem fullRows5 : (List.range' 71 28).all checkFull = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem fullRows6 : (List.range' 99 34).all checkFull = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem fullRows7 : (List.range' 133 33).all checkFull = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem fullRows8 : (List.range' 166 35).all checkFull = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem fullRows9 : (List.range' 201 20).all checkFull = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem fullRows10 : (List.range' 221 33).all checkFull = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem fullRows11 : (List.range' 254 34).all checkFull = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem fullRows12 : (List.range' 288 45).all checkFull = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem fullRows13 : (List.range' 333 34).all checkFull = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem fullRows14 : (List.range' 367 31).all checkFull = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem fullRows15 : (List.range' 398 40).all checkFull = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem fullRows16 : (List.range' 438 30).all checkFull = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem fullRows17 : (List.range' 468 32).all checkFull = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem fullRows18 : (List.range' 500 55).all checkFull = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fullRows : (List.range 555).all checkFull = true := by
  have eq : List.range 555 =
    List.range' 0 12 ++
    List.range' 12 11 ++
    List.range' 23 9 ++
    List.range' 32 16 ++
    List.range' 48 23 ++
    List.range' 71 28 ++
    List.range' 99 34 ++
    List.range' 133 33 ++
    List.range' 166 35 ++
    List.range' 201 20 ++
    List.range' 221 33 ++
    List.range' 254 34 ++
    List.range' 288 45 ++
    List.range' 333 34 ++
    List.range' 367 31 ++
    List.range' 398 40 ++
    List.range' 438 30 ++
    List.range' 468 32 ++
    List.range' 500 55 := by decide +kernel
  rw [eq]
  simp only [List.all_append,fullRows0,fullRows1,fullRows2,fullRows3,fullRows4,fullRows5,
    fullRows6,fullRows7,fullRows8,fullRows9,fullRows10,fullRows11,
    fullRows12,fullRows13,fullRows14,fullRows15,fullRows16,fullRows17,
    fullRows18,Bool.and_self]
theorem full : (List.range 555).all fullCheck = true := by
  rw [List.all_eq_true]
  intro z h
  exact fullSound (List.mem_range.mp h) (List.all_eq_true.mp fullRows z h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem startRows0 : (List.range' 0 47).all checkStart = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem startRows1 : (List.range' 47 19).all checkStart = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem startRows2 : (List.range' 66 14).all checkStart = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem startRows3 : (List.range' 80 11).all checkStart = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem startRows4 : (List.range' 91 9).all checkStart = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem startRows : (List.range 100).all checkStart = true := by
  have eq : List.range 100 =
    List.range' 0 47 ++
    List.range' 47 19 ++
    List.range' 66 14 ++
    List.range' 80 11 ++
    List.range' 91 9 := by decide +kernel
  rw [eq]
  simp only [List.all_append,startRows0,startRows1,startRows2,startRows3,startRows4,Bool.and_self]
theorem start : (List.range 100).all startCheck = true := by
  rw [List.all_eq_true]
  intro z h
  exact startSound (List.mem_range.mp h) (List.all_eq_true.mp startRows z h)

theorem certified : DataOK := by
  have s := start
  have f := full
  simp only [List.all_eq_true,List.mem_range] at s f
  exact ⟨s,f⟩

end Classification.Decimal.Cell

-- PairRoute
-- Classification.Decimal.Grid.Defs
section
namespace Classification.Decimal.Grid
open Cell

def space (k X : Nat) := X*10^(k+4)
def time (k T : Nat) := T*10^(k+3)
def slack (k : Nat) := 10^(k-9)

def pad (k c : Nat) := 10^(k-(4*c+1))

def budget (c X T Y Z : Nat) :=
  10004*4^(5-c)*((quick 5 Z-quick 5 T)*radixSum^12+den^17) <
    (663*996*5^(5-c))*radixSum^9*(den^3*(quick 5 Y-quick 5 X))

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
    996*radixSum^k*(den^3*span (wt 5) x y)≤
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
    10004*4^(5-c)*span (wt (8+k)) (time k T) (time k Z+slack k) <
    goal*5^(5-c)*span (mass (8+k)) (X*10^k+10^(k-12)) (Y*10^k) := by
  unfold budget at b
  rw [quickCorrect (Nat.le_of_lt u),quickCorrect (Nat.le_trans l (Nat.le_of_lt u)),
    quickCorrect lim,quickCorrect (Nat.le_trans (Nat.le_of_lt lt) lim)] at b
  have w := Nat.mul_lt_mul_of_pos_right b
    (Nat.pow_pos (by decide +kernel : 0< radixSum) (n:= k-9))
  have h := Nat.mul_le_mul_left (663*5^(5-c)) (priced (by omega : 40≤ k) lt lim)
  rw [← Nat.mul_assoc _ 1000,Nat.mul_right_comm 663 _ 1000,show 663*1000= goal by decide] at h
  apply Nat.lt_of_lt_of_le _ h
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (10004*4^(5-c)) (clockCap hk l u))
  rw [Nat.mul_assoc (10004*4^(5-c)),Nat.mul_right_comm (663*996*5^(5-c)*radixSum^9),
    Nat.mul_assoc (663*996*5^(5-c)),← Nat.pow_add,show 9+(k-9)= k by omega] at w
  rw [← Nat.mul_assoc (663*5^(5-c)),← Nat.mul_assoc (663*5^(5-c)),Nat.mul_right_comm 663 _ 996]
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
    have larger := Nat.mul_le_mul_left (10004*4^(5-c)) (contained (wt (8+k)) start stop)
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
    the effective coefficient to zero (phase 3) or minus one (both phases). -/
theorem wait {k Y Z U i j x y c a : Nat} (hk : 80≤ k) (hc : 3≤ c ∧ c≤4 ∧ (c=3 → a=3))
    (lim : Y≤10^5) (gap : Z< U)
    (cost : D.s Y+c≤ D.s Z+2 ∧ ∀ t, Z< t → t< U → D.s Y+c≤ D.s t+1)
    (lo : time k Z+slack k≤ i) (hi : j≤ time k U)
    (small : x≤ space k Y) (tag : PairCycle.Stamp a 2 0 i x) (p : Track 2 0 i x j y) :
    y≤ space k Y+pad k 2 := by
  let L := 10^(k-9)
  let B := Z*10^12+1
  let n := U*10^12-B-1
  let u := (k-20)/2
  have size : 3≤ u ∧ 2*u+10≤ k-9 ∧ k≤2*u+21 := by unfold u;omega
  have big : 300*u+600<10^u := Reverse.growth D _ (by omega)
  have cap : 9*(k+9)+2≤10^u := by omega
  have room : B< U*10^12 := by unfold B;omega
  have eq (t : Nat) : time k t= t*10^12*L := by
    unfold time L;rw [Nat.mul_assoc,← Nat.pow_add,show 12+(k-9)= k+3 by omega]
  have start : time k Z+slack k= B*L := by unfold B;rw [eq,Nat.succ_mul];rfl
  have stop : time k U= B*L+(n+1)*L := by
    rw [← Nat.add_mul,show B+(n+1)= U*10^12 by unfold n;omega,eq]
  have blocks (t : Nat) (ht : t≤ n) :
      PairCycle.Block a 2 0 (B*L+t*L) L (space k Y+t*0) (10^u) (2*10^(u+4)) (10^u) := by
    rw [Nat.mul_zero,Nat.add_zero,← Nat.add_mul]
    have digits := heavy cost (by unfold B;omega : Z*10^12+1≤ B+t) (clockLess (a:= B) (b:= U*10^12) (t:= t) room ht)
    have cls := tag.1
    have calm : PairCycle.Weak a (D.s (B+t)-(D.s Y+2)) := by
      unfold PairCycle.Weak
      by_cases sel : c=3
      · exact Or.inl (hc.2.2 sel)
      omega
    apply PairCycle.translate (n:= k-9) (c':=0) (d':= D.s (B+t)-(D.s Y+2)) (by omega) _ _
      (PairCycle.longFloor size.1 size.2.1 calm)
    · rw [spaceDigits];omega
    intro v hv
    rw [Nat.add_assoc v]
    have bound := Nat.le_trans (Nat.add_le_add_right (below lim hv) 2) cap
    exact Nat.le_trans (Nat.add_le_add (Nat.le_of_lt hv) bound) (Nat.le_add_right _ _)
  have b := PairCycle.concat (R:=0) (by omega) blocks
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at b
  rw [start] at lo
  rw [stop] at hi
  have v := (b lo hi (Nat.le_trans small (Nat.le_add_right _ _)) tag p).1
  have : 2*10^(u+4)< pad k 2 := D.double (by unfold u;omega : u+4< k-(4*2+1))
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
  price : budget 2 X T Y Z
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
  decide (U≤10^5) && decide (budget 2 X T Y Z) &&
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

end Classification.Decimal.Grid
end

-- Classification.Decimal.Grid.Move
section
namespace Classification.Decimal.Grid
open Envelope

theorem unstamp {a i x : Nat} (g : PairCycle.Stamp a 2 0 i x) : Tagged 2 0 i x := by
  unfold PairCycle.Stamp at g
  unfold Tagged
  split at g <;> omega

variable {a c X T Y U Z k i x j y : Nat}

/-- Every prefix of the given comparison up to clock T stays below X
    with an explicit allowance for the next change of coordinates. -/
def At (_c k i x X T : Nat) :=
  x≤ space k X+pad k 2 ∧ ∀ ⦃j y⦄, Track 2 0 i x j y →
    j≤ time k T → y≤ space k X+pad k 2


theorem move (hk : 80≤ k) (hc : 3≤ c ∧ c≤4 ∧ (c=3 → a=3)) (tag : PairCycle.Stamp a 2 0 i x)
    (start : At c k i x X T) (g : Arrow c X T Y U Z) :
    At c k i x Y U ∧ (∀ ⦃j y⦄, Track 2 0 i x j y → j≤ time k Z+slack k → y< space k Y) := by
  have lim := Nat.le_of_lt g.range
  have size : pad k 2≤ slack k := D.pow_mono (by omega : k-(4*2+1)≤ k-9)
  have sx := start.1
  have gap : space k X+slack k< space k Y := by
    have t := Nat.mul_le_mul_right (10^(k+4)) g.grow
    rw [Nat.succ_mul X] at t
    have : 10^(k-9)<10^(k+4) := D.powStrict (by omega : k-9< k+4)
    unfold space slack;omega
  have first : ∀ ⦃j y⦄, Track 2 0 i x j y → j≤ time k Z+slack k → y< space k Y := by
    intro j y p hi
    by_cases early : j≤ time k T
    · have := start.2 p early;omega
    by_cases late : time k T≤ i
    · exact exclude (by omega : 64≤ k) (by decide : 2≤5) g.grow lim g.begins g.cut g.price late hi (by omega) (unstamp tag) p
    obtain ⟨v,b,a⟩ := p.cutAt (by omega : i≤ time k T) (by omega)
    exact exclude (by omega : 64≤ k) (by decide : 2≤5) g.grow lim g.begins g.cut g.price (Nat.le_refl _) hi
      (Nat.le_trans (start.2 b (Nat.le_refl _)) (Nat.add_le_add_left size _)) (unstamp (tag.last b)) a
  refine ⟨⟨by omega,?_⟩,first⟩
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
    (Nat.le_of_lt (first b (Nat.le_refl _))) (tag.last b) a

abbrev Rows := List (Nat × Nat × Nat)

def verify (c : Nat) : Nat → Nat → Nat → Nat → Rows → Bool
  | X,T,F,G,[] => X== F && T== G
  | X,T,F,G,(Y,U,Z)::rows => massTest c X T Y U Z && verify c Y U F G rows

theorem follow {F G : Nat} {rows : Rows} (hk : 80≤ k) (hc : 3≤ c ∧ c≤4 ∧ (c=3 → a=3))
    (tag : PairCycle.Stamp a 2 0 i x) (start : At c k i x X T)
    (test : verify c X T F G rows= true) : At c k i x F G := by
  induction rows generalizing X T with
  | nil =>
    simp only [verify,Bool.and_eq_true,beq_iff_eq] at test
    rw [← test.1,← test.2];exact start
  | cons row rest ih =>
    obtain ⟨Y,U,Z⟩ := row
    rw [verify,Bool.and_eq_true] at test
    exact ih (move hk hc tag start (checked test.1)).1 test.2

theorem initial (small : x≤ space k X+pad k 2) : At c k i x X 0 := by
  refine ⟨small,?_⟩
  intro j y p hi
  rw [time,Nat.zero_mul] at hi
  have := p.time
  rw [p.same (by omega)]
  exact small

end Classification.Decimal.Grid
end


namespace Classification.Decimal.PairCycle
open Grid Envelope
variable {h p i x j y : Nat}

theorem roomAt (hh : 96≤ h) :
    9*h+3≤10^(h-8-9) ∧ 10^(h/4)≤10^(h-8-9) := by
  have a : 300*(h-8-9)+600<10^(h-8-9) := Reverse.growth D _ (by omega)
  exact ⟨by omega,D.pow_mono (by omega : h/4≤ h-8-9)⟩

private def quietRoute : Rows :=
  [ (300,1000,500),(1000,2000,1500),(1100,3000,2200),(1200,4000,3200),(1300,5000,4200),
    (1400,6000,5200),(1500,7000,6200),(1600,8000,7200),(1700,9000,8200),(1800,10000,9200),
    (2500,11000,10900),(3200,12000,11500),(4000,13000,12600),(4300,14000,13500),(5000,15000,14500),
    (5100,16000,15200),(5200,17000,16200),(5300,18000,17200),(5400,19000,18200),(5500,20000,19200) ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem quietPlan : verify 4 0 0 5500 20000 quietRoute= true ∧
    massTest 4 5500 20000 10000 22000 22000= true := by decide +kernel

theorem quiet (_data : Cell.DataOK) (hh : 96≤ h) (low : x≤9*h+3)
    (lab : Stamp p 2 0 i x) (t : Track 2 0 i x j y) (clock : 100*j≤21*10^h) :
    y<10^h := by
  let k := h-8
  have hk : 80≤ k := by unfold k;omega
  have power : 10^h=100000*10^(k+3) := by
    change 10^h=10^5*10^(k+3)
    rw [← Nat.pow_add,show 5+(k+3)= h by unfold k;omega]
  have spaceEq : 10^h= space k 10000 := by
    change 10^h=10^4*10^(k+4)
    rw [← Nat.pow_add,show 4+(k+4)= h by unfold k;omega]
  have stamp : 3≤4 ∧ 4≤4 ∧ (4=3 → p=3) := by omega
  have small : x≤ space k 0+pad k 2 := by
    have both := roomAt hh
    unfold space pad k
    rw [show 4*2+1=9 by decide]
    omega
  have init : At 4 k i x 0 0 := initial small
  have before := follow hk stamp lab init quietPlan.1
  have stop : j≤ Grid.time k 22000+slack k := by
    rw [power] at clock
    unfold Grid.time
    omega
  rw [spaceEq]
  exact (move hk stamp lab before (checked quietPlan.2)).2 t stop

private def lowBothRoute : Rows :=
  [ (2000,1000,700),(3300,3000,2600),(4000,4000,3300),(4300,5000,4500),(5000,6000,5500),
    (5100,7000,6200),(5200,8000,7200),(5300,9000,8200),(5400,10000,9200) ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem lowBothPlan : verify 4 1100 0 5400 10000 lowBothRoute= true ∧
    massTest 4 5400 10000 10000 11500 11500= true := by decide +kernel

theorem lowBoth (_data : Cell.DataOK) (hh : 96≤ h) (low : x≤10^(h-1)+10^(h/4))
    (lab : Stamp p 2 0 i x) (t : Track 2 0 i x j y) (clock : 200*j≤23*10^h) :
    y<10^h := by
  let k := h-8
  have hk : 80≤ k := by unfold k;omega
  have power : 10^h=100000*10^(k+3) := by
    change 10^h=10^5*10^(k+3)
    rw [← Nat.pow_add,show 5+(k+3)= h by unfold k;omega]
  have spaceEq : 10^h= space k 10000 := by
    change 10^h=10^4*10^(k+4)
    rw [← Nat.pow_add,show 4+(k+4)= h by unfold k;omega]
  have stamp : 3≤4 ∧ 4≤4 ∧ (4=3 → p=3) := by omega
  have small : x≤ space k 1100+pad k 2 := by
    have both := roomAt hh
    unfold space pad k
    rw [show 4*2+1=9 by decide]
    have pow : 10^(h-1)=1000*10^(h-8+4) := by
      change 10^(h-1)=10^3*10^(h-8+4)
      rw [← Nat.pow_add,show 3+(h-8+4)= h-1 by omega]
    omega
  have init : At 4 k i x 1100 0 := initial small
  have before := follow hk stamp lab init lowBothPlan.1
  have stop : j≤ Grid.time k 11500+slack k := by
    rw [power] at clock
    unfold Grid.time
    omega
  rw [spaceEq]
  exact (move hk stamp lab before (checked lowBothPlan.2)).2 t stop

private def lowThreeRoute : Rows :=
  [ (1060,100,80),(1120,200,140),(1200,300,260),(1220,400,330),(1280,500,480),
    (1300,1000,500),(1410,1100,1060),(1710,1300,1270),(1900,1400,1380),(2000,2000,1420),
    (2020,2100,2030),(2080,2200,2180),(2100,3000,2200),(2120,3100,3030),(2180,3200,3180),
    (2200,4000,3200),(2220,4100,4030),(2280,4200,4180),(2300,5000,4200),(2320,5100,5030),
    (2380,5200,5180),(2400,6000,5200),(2420,6100,6030),(2480,6200,6180),(2500,7000,6200),
    (2520,7100,7030),(2580,7200,7180),(2600,8000,7200),(2620,8100,8030),(2680,8200,8180),
    (2700,9000,8200),(2720,9100,9030),(2780,9200,9180),(2800,10000,9200),(3030,10100,10060),
    (3110,10200,10140),(3200,10300,10270),(3260,10400,10380),(3320,10500,10440),(3400,10600,10560),
    (3420,10700,10630),(3480,10800,10780),(3500,11000,10800),(4010,11200,11130),(4070,11300,11280),
    (4110,11400,11320),(4130,11500,11430),(4190,11600,11580),(4200,12000,11600),(4310,12100,12060),
    (4610,12300,12270),(4800,12400,12380),(5000,13000,12460),(5060,13100,13080),(5120,13200,13140),
    (5200,13300,13260),(5220,13400,13330),(5280,13500,13480),(5300,14000,13500),(5410,14100,14060),
    (5710,14300,14270),(5900,14400,14380),(6000,15000,14420),(6020,15100,15030),(6080,15200,15180),
    (6100,16000,15200),(6120,16100,16030),(6180,16200,16180),(6200,17000,16200),(6220,17100,17030),
    (6280,17200,17180),(6300,18000,17200),(6320,18100,18030),(6380,18200,18180),(6400,19000,18200),
    (6420,19100,19030),(6480,19200,19180),(6500,20000,19200),(8010,20400,20350),(8100,20500,20440),
    (8200,20600,20570),(8300,20700,20670),(8400,20800,20770),(8500,20900,20870),(8600,21000,20970) ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem lowThreePlan : verify 3 1000 0 8600 21000 lowThreeRoute= true ∧
    massTest 3 8600 21000 10000 21220 21220= true := by decide +kernel

theorem lowThree (_data : Cell.DataOK) (hh : 96≤ h) (low : x≤10^(h-1)+10^(h/4))
    (lab : Stamp 3 2 0 i x) (t : Track 2 0 i x j y) (clock : 100*j≤21*10^h) :
    y<10^h := by
  let k := h-8
  have hk : 80≤ k := by unfold k;omega
  have power : 10^h=100000*10^(k+3) := by
    change 10^h=10^5*10^(k+3)
    rw [← Nat.pow_add,show 5+(k+3)= h by unfold k;omega]
  have spaceEq : 10^h= space k 10000 := by
    change 10^h=10^4*10^(k+4)
    rw [← Nat.pow_add,show 4+(k+4)= h by unfold k;omega]
  have stamp : 3≤3 ∧ 3≤4 ∧ (3=3 → 3=3) := by omega
  have small : x≤ space k 1000+pad k 2 := by
    have both := roomAt hh
    unfold space pad k
    rw [show 4*2+1=9 by decide]
    have pow : 10^(h-1)=1000*10^(h-8+4) := by
      change 10^(h-1)=10^3*10^(h-8+4)
      rw [← Nat.pow_add,show 3+(h-8+4)= h-1 by omega]
    omega
  have init : At 3 k i x 1000 0 := initial small
  have before := follow hk stamp lab init lowThreePlan.1
  have stop : j≤ Grid.time k 21220+slack k := by
    rw [power] at clock
    unfold Grid.time
    omega
  rw [spaceEq]
  exact (move hk stamp lab before (checked lowThreePlan.2)).2 t stop

end Classification.Decimal.PairCycle

-- PairFinish
namespace Classification.Decimal.PairCycle.Sort
open Clock
open Envelope (Track)
variable {h c p i j k x y a B T : Nat} {w z v : Int} {f : Nat → Nat}

/-- Entry to the last block. The signed step can also be a mere rewriting
    of the first point beyond the penultimate block. -/
def TargetTwo (h : Nat) (f : Nat → Nat) (i : Nat) (w : Int) :=
  ∃ q u, State h f 1 q 0 u ∧ Walk h 2 i w (10^h) u ∧
    ((q=3 ∧ (9*10^(h-1):Nat)≤ u+10*h+1) ∨ (q=6 ∧ (10^h:Nat)≤ u+10*h+1))

theorem TargetTwo.prepend (u : TargetTwo h f j z) (r : Walk h 2 i w j z) :
    TargetTwo h f i w := by
  obtain ⟨q,v,state,path,b⟩ := u
  exact ⟨q,v,state,r.trans path,b⟩

theorem swapNegative (s : Scale h f) (g : State h f 2 p (10^h-1) z) (neg : z<0) :
    TargetTwo h f (10^h-1) z := by
  let v := z+(10^h:Nat)
  have big : 300*h+600<10^h := Reverse.growth D _ (by have := s.big;omega)
  have bound := g.floor
  have top := s.high (10^h-1-(10^h-1))
  have size : (10^h:Nat)≤ v+10*h+1 := by unfold v;omega
  have e : 10^h%2=0 := by rw [ten s];omega
  have r9 := power h
  obtain ⟨p36,t⟩ := g.tag
  have st : State h f 1 (9-p) 0 v := by
    refine ⟨by decide,by omega,by unfold v;omega,by omega,by intro;omega,?_⟩
    unfold Signed v
    rw [if_pos (by decide : 0%2=0)]
    split at t <;> omega
  have eq := Clock.reset D h (10^h-1) v
  change pos D h (10^h-1) (v-(10^h:Nat))= pos D h (10^h-1+1) v at eq
  rw [show v-(10^h:Nat)= z by unfold v;omega,show 10^h-1+1=10^h by omega] at eq
  refine ⟨9-p,v,st,?_,?_⟩
  · unfold Walk
    rw [eq]
    exact D.reachRefl _ _
  rcases p36 with a|a
  · exact .inr ⟨by omega,size⟩
  have := ten s
  exact .inl ⟨by omega,by omega⟩

theorem earlyThree (s : Scale h f) (g : State h f 2 3 i w)
    (r : Stretch h 2 i w (10^h) z) (early : i≤10^(h-1)) :
    TargetTwo h f i w := by
  obtain ⟨state,path⟩ := r.follow s g (Nat.le_refl _)
  exact ⟨3,z,switch s state,path,.inl ⟨rfl,highAtQ s g r early⟩⟩

def Clear (h p i : Nat) :=
  (p=3 ∧ (i≤10^(h-1) ∨ 10^(h-1)+cut h≤ i)) ∨
  (p=6 ∧ 2*10^(h-1)+cut h≤ i)

def Fresh (h p i : Nat) (w : Int) :=
  i<10^h ∧ w.toNat≤9*h+3 ∧ w.toNat≤1+D.s (10^h-1-i) ∧ Clear h p i

theorem cutoff (s : Scale h f) : 1000*cut h<10^(h-1) := by
  have hh := s.big
  change 10^3*10^(2*(h/10)+10)<10^(h-1)
  rw [← Nat.pow_add]
  exact D.powStrict (by omega)

theorem Clear.late (s : Scale h f) (typ : p=3 ∨ p=6)
    (lim : 21*10^h<100*(j+1)) : Clear h p j := by
  have a := cutoff s
  have b := ten s
  have hh := s.big
  have big : 300*(h-1)+600<10^(h-1) := Reverse.growth D _ (by omega)
  unfold Clear
  omega

theorem Crash.afterSmall (s : Scale h f) (g : State h f 2 p i w)
    (small : w.toNat≤9*h+3) (lt : j<10^h) (r : Crash h 2 i w j) :
    Clear h (9-p) j := by
  apply Clear.late s (by have := g.tag.1;omega)
  obtain ⟨k,x,y,sm,tag,t,big⟩ := r.trace s g small (Nat.le_refl _) lt
  by_contra bad
  have := quiet Cell.certified s.big sm tag t (by omega)
  omega

theorem Crash.afterLowSix (s : Scale h f) (g : State h f 2 6 i w)
    (small : w.toNat≤10^(h-1)+10^(h/4)) (lt : j<10^h) (r : Crash h 2 i w j) :
    Clear h 3 j := by
  have huge : 300*(h-1)+600<10^(h-1) := Reverse.growth D _ (by have := s.big;omega)
  have pos : 0<10^(h/4) := D.pow_pos _
  obtain ⟨k,x,y,sm,tag,t,big⟩ := r.trace s g small (by omega) lt
  have limit : 23*10^h<200*(j+1) := by
    by_contra bad
    have := lowBoth Cell.certified s.big sm tag t (by omega)
    omega
  have := cutoff s
  have := ten s
  exact .inl ⟨rfl,.inr (by omega)⟩

theorem Crash.afterLowThree (s : Scale h f) (g : State h f 2 3 i w)
    (small : w.toNat≤10^(h-1)+10^(h/4)) (lt : j<10^h) (r : Crash h 2 i w j) :
    Clear h 6 j := by
  have huge : 300*(h-1)+600<10^(h-1) := Reverse.growth D _ (by have := s.big;omega)
  have pos : 0<10^(h/4) := D.pow_pos _
  obtain ⟨k,x,y,sm,tag,t,big⟩ := r.trace s g small (by omega) lt
  apply Clear.late s (.inr rfl)
  by_contra bad
  have := lowThree Cell.certified s.big sm tag t (by omega)
  omega

theorem finishFresh (s : Scale h f) (g : State h f 2 p i w)
    (ok : Fresh h p i w) : TargetTwo h f i w := by
  obtain ⟨j,u,q,v,state,fresh,path,last⟩ := lastPart s (Fresh h) g ok (by
    intro p i w j g start _ lt crash x cap clip _
    exact ⟨lt,by omega,by omega,crash.afterSmall s g start.2.1 lt⟩)
  apply TargetTwo.prepend _ path
  obtain ⟨lt,small,clip,clear⟩ := fresh
  rcases clear with ⟨rfl,early|late⟩|⟨rfl,late⟩
  · exact earlyThree s state last early
  · have o := Zone.make (p:=3) (a:=1) (b:=1) (c:=2) s (by decide) rfl (by decide)
    obtain ⟨y,st,r,neg⟩ := o.lastNegative s state (by simpa only [Nat.one_mul] using late)
      small clip lt last
    exact (swapNegative s st neg).prepend r
  have o := Zone.make (p:=6) (a:=0) (b:=2) (c:=2) s (by decide) rfl (by decide)
  obtain ⟨y,st,r,neg⟩ := o.lastNegative s state late small clip lt last
  exact (swapNegative s st neg).prepend r

theorem Crash.finish (s : Scale h f) (g : State h f 2 p i w)
    (lt : j<10^h) (r : Crash h 2 i w j) (good : Clear h (9-p) j) :
    TargetTwo h f i w := by
  obtain ⟨x,lo,clip,state,path⟩ := r.fresh s g lt
  exact (finishFresh s state ⟨lt,by omega,by omega,good⟩).prepend path

/-- The three startup facts are supplied by the independent ascent and
    restart calculation. -/
theorem twoWith (s : Scale h f)
    (highSix : ∀ {u : Int}, State h f 2 6 0 u → (7*10^(h-1):Nat)≤ u+10*h+1 →
      ∃ j, j≤3*10^(h-2) ∧ Crash h 2 0 u j)
    (highThree : ∀ {u : Int}, State h f 2 3 0 u → (8*10^(h-1):Nat)≤ u+10*h+1 →
      ∃ j, j≤2*10^(h-2) ∧ Crash h 2 0 u j)
    (sixCrash : ∀ {i : Nat} {u : Int}, State h f 2 6 i u →
      (i=0 ∨ (i≤2*10^(h-2) ∧ 0≤ u ∧ u.toNat≤9*h+3)) →
      ∃ j, j<10^h ∧ Crash h 2 i u j)
    (g : State h f 2 p 0 w) (margin : Margin h p w) :
    TargetTwo h f 0 w := by
  have d0 := ten s
  have d1 : 10^(h-1)=10*10^(h-2) := by
    rw [← Nat.pow_succ',show (h-2).succ= h-1 by have := s.big;omega]
  have pos : 0<10^(h-2) := D.pow_pos _
  rcases margin with low | ⟨rfl,high⟩ | ⟨rfl,high⟩
  · rcases g.tag.1 with e|e
    · subst p
      rcases firstPart (h:= h) (c:=2) (w:= w) g.time with ⟨z,t⟩|⟨j,_,lt,r⟩
      · exact earlyThree s g t (Nat.zero_le _)
      exact r.finish s g lt (r.afterLowThree s g low lt)
    subst p
    obtain ⟨j,lt,r⟩ := sixCrash g (.inl rfl)
    exact r.finish s g lt (r.afterLowSix s g low lt)
  · obtain ⟨j,lim,r⟩ := highThree g high
    obtain ⟨x,cap,_,state,path⟩ := r.fresh s g (by omega)
    change State h f 2 6 j x at state
    obtain ⟨k,lt,t⟩ := sixCrash state (.inr ⟨lim,by omega,by omega⟩)
    exact (t.finish s state lt (t.afterSmall s state (by omega) lt)).prepend path
  obtain ⟨j,lim,r⟩ := highSix g high
  exact r.finish s g (by omega) (.inl ⟨rfl,.inl (by omega)⟩)

end Classification.Decimal.PairCycle.Sort

-- PairLeap
/-!
The first two advances near a decimal prefix. Until the next repetition a
translated nonnegative path can be compared to the real signed rows.
-/
namespace Classification.Decimal.PairCycle.Sort
open Clock
open Ascend (Path)

variable {a c h p i x j y T A : Nat} {w z : Int} {f : Nat → Nat}

theorem prefixGain (hh : 96≤h) (ha : 1≤a) (small : i≤1)
    (near : ((a*10^(h-1):Nat):Int)≤w+10*h+1)
    (below : w<((a*10^(h-1):Nat):Int)) :
    w+7*h≤trial D h c i w := by
  have g : 300*(h-1)+600<10^(h-1) := Reverse.growth D _ (by omega)
  have e : (a-1)*10^(h-1)+10^(h-1)=a*10^(h-1) := by
    rw [← Nat.succ_mul,show (a-1).succ=a by omega]
  let d := a*10^(h-1)-1-w.toNat
  have smallD : d≤10*h := by unfold d;omega
  have bound := shortDigits (by omega : 64≤h) (by omega : d≤81*h)
  have top : D.s (10^(h-1)-1-d)+D.s d=9*(h-1) :=
    D.complement (h-1) d (by change d<10^(h-1);omega)
  have head : D.s w.toNat=D.s (a-1)+D.s (10^(h-1)-1-d) := by
    have b : w.toNat=(a-1)*10^(h-1)+(10^(h-1)-1-d) := by unfold d;omega
    rw [b]
    exact D.prefixSum _ (h-1) _ (by change 10^(h-1)-1-d<10^(h-1);omega)
  rw [trial,if_pos (by omega),D.small i (by change i<10;omega)]
  omega

theorem reachPrefix (s : Scale h f) (g : State h f c p 0 w)
    (ha : 1≤a) (near : ((a*10^(h-1):Nat):Int)≤w+10*h+1)
    (two : 2≤T) (all : Stretch h c 0 w T z) :
    ∃ i v, i≤2 ∧ ((a*10^(h-1):Nat):Int)≤v ∧ State h f c p i v ∧ Stretch h c i v T z := by
  have fit := s.fit g.coeff
  have hh := s.big
  by_cases good : ((a*10^(h-1):Nat):Int)≤w
  · exact ⟨0,w,by decide,good,g,all⟩
  obtain ⟨ok,r⟩ := all.first (by omega)
  have g1 := (advancing s g (by omega) ok).1
  have q1 := prefixGain (c:=c) hh ha (by decide : 0≤1) near (by omega)
  by_cases good1 : ((a*10^(h-1):Nat):Int)≤trial D h c 0 w
  · exact ⟨1,_,by decide,good1,g1,r⟩
  obtain ⟨ok2,t⟩ := r.first (by omega)
  have g2 := (advancing s g1 (by omega) ok2).1
  have q2 := prefixGain (c:=c) (w:=trial D h c 0 w) hh ha (by decide : 0+1≤1)
    (by omega) (by omega)
  exact ⟨2,_,by decide,by omega,g2,t⟩

theorem addTopDigit {n : Nat} (top : a*10^n+x<10*10^n) :
    D.s (a*10^n+x)=a+D.s x := by
  obtain ⟨q,r,hr,rfl⟩ : ∃ q r : Nat, r<10^n ∧ x=q*10^n+r :=
    ⟨x/10^n,x%10^n,Nat.mod_lt _ (Nat.pow_pos (by decide)),by
      rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]⟩
  rw [← Nat.add_assoc,← Nat.add_mul] at top ⊢
  have hi : a+q<10 := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) top)
  rw [show D.s ((a+q)*10^n+r)=D.s (a+q)+D.s r from D.prefixSum _ n _ hr,
    show D.s (q*10^n+r)=D.s q+D.s r from D.prefixSum _ n _ hr,
    D.small (a+q) hi,D.small q (by change q<10;omega),Nat.add_assoc]

theorem followTranslated (split : ∀ v, A+v<10^h → D.s (A+v)=a+D.s v)
    (path : Path (c+a) i x j y) (r : Stretch h c i ((A+x:Nat):Int) T z)
    (beg : A+x<10^h) (le : j≤T) : A+y<10^h := by
  induction path with
  | refl => exact beg
  | @step i x b j y eq path ih =>
    obtain ⟨ok,q⟩ := r.first (Nat.lt_of_lt_of_le path.order le)
    have u : trial D h c i ((A+x:Nat):Int)=((A+b:Nat):Int) := by
      rw [trial,if_pos (by omega),Int.toNat_natCast,split x beg]
      omega
    rw [u] at q ok
    exact ih q (by omega) le

theorem earlyCycle (s : Scale h f) (g : State h f c p 0 w)
    (ha : 1≤a) (near : ((a*10^(h-1):Nat):Int)≤w+10*h+1)
    (two : 2≤T)
    (quick : ∀ i x, i≤2 → Tag (c+a) p i x →
      ∃ j y, j≤T ∧ 10^h≤a*10^(h-1)+y ∧ Path (c+a) i x j y) :
    ∃ j, j<T ∧ Crash h c 0 w j := by
  rcases firstPart (h:=h) (c:=c) (w:=w) (Nat.zero_le T) with ⟨z,all⟩|⟨j,_,jt,b⟩
  · obtain ⟨i,v,hi,hv,good,rem⟩ := reachPrefix s g ha near two all
    let A := a*10^(h-1)
    have pow : 10^h=10*10^(h-1) := by
      rw [← Nat.pow_succ',show (h-1).succ=h by have := s.big;omega]
    have split : ∀ v, A+v<10^h → D.s (A+v)=a+D.s v := fun v small =>
      addTopDigit (by rw [pow] at small;exact small)
    have top := good.top
    change (A:Int)≤v at hv
    obtain ⟨x,rfl⟩ : ∃ x : Nat, v=((A+x:Nat):Int) := ⟨v.toNat-A,by omega⟩
    have tag := good.tag.tag (by omega)
    have hA : D.s A=a := by simpa only [Nat.add_zero,D.s_zero] using split 0 (by omega)
    have modA := residue A
    rw [hA] at modA
    have ph : Tag (c+a) p i x := by
      unfold Tag at tag ⊢
      split at tag <;> split <;> omega
    obtain ⟨j,y,t,large,path⟩ := quick _ _ hi ph
    have up := followTranslated split path rem (by omega) t
    change 10^h≤A+y at large
    omega
  exact ⟨j,jt,b⟩

theorem highClose (s : Scale h f) (g : State h f 1 6 0 w)
    (near : ((10^h:Nat):Int)≤w+10*h+1) :
    ∃ j, j≤1 ∧ Crash h 1 0 w j := by
  rcases firstPart (h:=h) (c:=1) (w:=w) (by decide : 0≤2) with ⟨z,r⟩|⟨j,_,t,b⟩
  · have pow : 10*10^(h-1)=10^h := by
      rw [← Nat.pow_succ',show (h-1).succ=h by have := s.big;omega]
    obtain ⟨_,_,_,hi,g',_⟩ := reachPrefix s g (by decide : 1≤10) (by rw [pow];exact near)
      (Nat.le_refl 2) r
    rw [pow] at hi
    exact False.elim (not_lt_of_ge hi g'.top)
  exact ⟨j,by omega,b⟩

end Classification.Decimal.PairCycle.Sort

-- PairReturn
namespace Classification.Decimal.PairLaunch
open Ascend (Path)
open PairCycle (Tag Deficit Ceiling Cap)
variable {h m n B C i j t X Y Z r a b c e : Nat}

def extra (B e X : Nat) := if X < B then e else 0

def Jump (B e c i X Y : Nat) :=
  Y+D.s (i+extra B e X) = X+D.s X+c+extra B e X

inductive Trail (B e c : Nat) : Nat → Nat → Nat → Nat → Prop
  | refl (i X : Nat) : Trail B e c i X i X
  | step {i j X Y Z : Nat} (move : Jump B e c i X Y)
      (next : Trail B e c (i+1) Y j Z) : Trail B e c i X j Z

theorem jumpExists (B e : Nat) (ok : D.s i ≤ X+D.s X+c) :
    ∃ Y, Jump B e c i X Y := by
  have := D.addSmall i (extra B e X)
  exact ⟨X+D.s X+c+extra B e X-D.s (i+extra B e X),by unfold Jump;omega⟩

theorem Jump.le (g : Jump B e c i X Y) : X+D.s X+c ≤ Y+D.s i := by
  have := D.addSmall i (extra B e X)
  unfold Jump at g
  omega

theorem Jump.tag (g : Jump B e c i X Y) (tag : Tag c 6 i X) :
    Tag c 6 (i+1) Y := by
  have := residue (i+extra B e X)
  have := residue X
  unfold Jump at g
  unfold Tag at *
  split at tag <;> split <;> omega

theorem Trail.order (g : Trail B e c i X j Y) : i ≤ j := by
  induction g with
  | refl => omega
  | step => omega

theorem Trail.tag (g : Trail B e c i X j Y) (ph : Tag c 6 i X) :
    Tag c 6 j Y := by
  induction g with
  | refl => exact ph
  | step q _ ih => exact ih (q.tag ph)

theorem Trail.trans (g : Trail B e c i X j Y) (q : Trail B e c j Y t Z) :
    Trail B e c i X t Z := by
  induction g with
  | refl => exact q
  | step m _ ih => exact .step m (ih q)

theorem Trail.plain (g : Trail B 0 c i X j Y) : Path c i X j Y := by
  induction g with
  | refl => exact .refl _ _
  | step q _ ih =>
    simp only [Jump,extra,ite_self,Nat.add_zero] at q
    exact .step q ih

theorem plainTag (q : Path c i X j Y) (ph : Tag c 6 i X) : Tag c 6 j Y := by
  induction q with
  | refl => exact ph
  | step s _ ih =>
    apply ih
    exact Jump.tag (B:=0) (e:=0) (by simpa only [Jump,extra,ite_self,Nat.add_zero] using s) ph

theorem pref {k J u : Nat} (div : 10^k ∣ J) (lt : u < 10^k) :
    D.s (J+u) = D.s J+D.s u := by
  obtain ⟨q,h⟩ := div
  have g : D.s (q*10^k+0) = D.s q+D.s 0 := D.prefixSum q k 0 (D.pow_pos _)
  rw [D.s_zero,Nat.add_zero,Nat.add_zero] at g
  rw [h,Nat.mul_comm _ q,g]
  exact D.prefixSum q k _ lt

structure Anchor (m c C B : Nat) : Prop where
  order : 2 ≤ m
  clock : 10^m ∣ C
  position : 10^m ∣ B
  pos : 0 < B
  phase : C%9 = (B+c)%9
  before : D.s (C-1) ≤ D.s (B-1)+c
  after : D.s C + 9*m+8 ≤ D.s (B-1)+c

def delay (m : Nat) := if m=2 then 3 else if m=3 then 4 else 21

theorem delay_le (m : Nat) : delay m ≤ 21 := by unfold delay;split_ifs <;> omega

theorem Anchor.even (q : Anchor m c C B) : 100 ∣ C :=
  Nat.dvd_trans (Nat.pow_dvd_pow 10 q.order) q.clock

theorem Anchor.deficit (q : Anchor m c C B) (tag : Tag c 6 i X)
    (row : i+j=C) (low : X < B) : Deficit 0 6 j (B-1-X) := by
  have := q.even
  have := q.phase
  unfold Tag at tag
  unfold Deficit
  split at tag <;> split <;> omega

theorem Anchor.boundStep {f : Nat → Nat} (q : Anchor m c C B)
    (rev : Ceiling 0 6 m f) (small : Cap m < 10^m) (tag : Tag c 6 i X)
    (time : i+1+j=C) (cost : D.s i+D.s j = D.s (C-1))
    (high : B ≤ X → D.s (C-1)+1 ≤ D.s X+c+9*m)
    (le : B ≤ X+1+f (j+1)) (e : Nat) :
    ∃ Y, Jump B e c i X Y ∧ B ≤ Y+1+f j := by
  have big := Nat.le_of_dvd q.pos q.position
  have := rev.bound j
  have := rev.bound (j+1)
  have upper : B+D.s i ≤ X+D.s X+c+1+f j := by
    by_cases top : B ≤ X
    · have := high top
      have := rev.fall j
      omega
    have h := rev.stay j (B-1-X) (by omega) (q.deficit tag (by omega) (by omega))
    have d := Ascend.leftDigits q.position q.pos (by omega : B-1-X < 10^m)
    rw [show B-1-(B-1-X)=X by omega] at d
    have := q.before
    omega
  obtain ⟨Y,y⟩ := jumpExists B e (by omega : D.s i ≤ X+D.s X+c)
  have := y.le
  exact ⟨Y,y,by omega⟩

theorem Anchor.afterStep (q : Anchor m c C B) (time : t < 21) (low : X < B)
    (room : B-1-X+12 ≤ 10^m) (e : Nat) :
    ∃ Y, Jump B e c (C+t) X Y ∧
      (Y < B → B-1-Y+9*m+8 ≤ B-1-X+D.s (B-1-X)+D.s t) := by
  have below := Ascend.leftDigits q.position q.pos (by omega : B-1-X < 10^m)
  rw [show B-1-(B-1-X)=X by omega] at below
  have big := Nat.le_of_dvd q.pos q.position
  have hi : 100 ≤ 10^m := D.pow_mono q.order
  have above := pref q.clock (by omega : t < 10^m)
  have dx : D.s (B-1-X) ≤ 9*m := D.lowDigits m _ (by change _ < 10^m;omega)
  have dt : D.s t ≤ 10 := by rw [Ascend.digit (by omega),Ascend.sum];omega
  have := q.after
  obtain ⟨Y,y⟩ := jumpExists B e (by omega : D.s (C+t) ≤ X+D.s X+c)
  have := y.le
  exact ⟨Y,y,by intro;omega⟩

private def clear (H : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | n+1,t,v =>
    let s := Ascend.cap v+dig t
    decide (v < 2000) && (decide (s < H) ||
      (decide (s-H ≤ v) && clear H n (t+1) (s-H)))

private theorem clear_all : clear 26 3 0 36 = true ∧ clear 35 4 0 82 = true ∧
    clear 44 21 0 180 = true ∧ clear 134 21 0 1839 = true := by
  decide +kernel

private def Returned (B C e c t X n : Nat) :=
  ∃ u Y, u ≤ t+n ∧ B ≤ Y ∧ Trail B e c (C+t) X (C+u) Y

private theorem smallAfter {H v : Nat} (q : Anchor m c C B) (time : t+n ≤ 21)
    (room : v+12 ≤ 10^m) (budget : H ≤ 9*m+8) (le : B ≤ X+1+v)
    (check : clear H n t v = true) : Returned B C e c t X n := by
  induction n generalizing X v t with
  | zero => simp [clear] at check
  | succ n ih =>
    by_cases top : B ≤ X
    · exact ⟨t,X,by omega,top,.refl _ _⟩
    rw [clear,Bool.and_eq_true,Bool.or_eq_true,Bool.and_eq_true,
        decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq] at check
    obtain ⟨Y,g,h⟩ := q.afterStep (by omega : t < 21) (by omega : X < B) (by omega) e
    by_cases done : B ≤ Y
    · exact ⟨t+1,Y,by omega,done,.step g (.refl _ _)⟩
    have := h (by omega)
    have := Ascend.capBound (by omega : B-1-X ≤ v) check.1
    have := digEq t (by omega)
    obtain ⟨less,test⟩ := check.2.resolve_left (by omega)
    obtain ⟨u,Z,ub,pos,p⟩ := ih (X:=Y) (by omega) (by omega) (by omega) test
    exact ⟨u,Z,by omega,pos,.step g p⟩

private theorem tinyDigits {k v : Nat} (hk : 64 ≤ k) (hv : v ≤ 81*k) : D.s v ≤ k := by
  let b := k/9-1
  have g : 300*b+600 < 10^b := Reverse.growth D b (by unfold b;omega)
  have bound : v < 10^(b+1) := by rw [Nat.pow_succ];unfold b at *;omega
  have low : D.s v ≤ 9*(b+1) := D.lowDigits (b+1) v bound
  unfold b at *;omega

private theorem largeAfter (q : Anchor m c C B) (big : 112 ≤ m)
    (time : t+n ≤ 21) (le : B ≤ X+n*(6*m)) : Returned B C e c t X n := by
  induction n generalizing X t with
  | zero =>
    rw [Nat.zero_mul] at le
    exact ⟨t,X,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    by_cases top : B ≤ X
    · exact ⟨t,X,by omega,top,.refl _ _⟩
    have growth : 300*m+600 < 10^m := Reverse.growth D _ (by omega)
    have lim := Nat.mul_le_mul_right (6*m) (by omega : n+1 ≤ 21)
    rw [Nat.succ_mul] at le lim
    obtain ⟨Y,g,h⟩ := q.afterStep (by omega : t < 21) (by omega : X < B) (by omega) e
    by_cases done : B ≤ Y
    · exact ⟨t+1,Y,by omega,done,.step g (.refl _ _)⟩
    have := h (by omega)
    have := tinyDigits (by omega : 64 ≤ 2*m) (by omega : B-1-X ≤ 81*(2*m))
    have : D.s t ≤ 10 := by rw [Ascend.digit (by omega),Ascend.sum];omega
    obtain ⟨u,Z,ub,pos,p⟩ := ih (X:=Y) (t:=t+1) (by omega) (by omega)
    exact ⟨u,Z,by omega,pos,.step g p⟩

private theorem recoverAt (q : Anchor m c C B) (tag : Tag c 6 C X)
    (le : B ≤ X+1+Cap m) : Returned B C e c 0 X (delay m) := by
  obtain ⟨one,two,three,four⟩ := clear_all
  have hm := q.order
  by_cases eq : m=2
  · subst m
    exact smallAfter q (by decide) (by decide : 36+12 ≤ 10^2) (by decide) le one
  by_cases eq' : m=3
  · subst m
    have small : B ≤ X+1+82 := by
      change B ≤ X+1+90 at le
      by_cases top : B ≤ X
      · omega
      have g := q.deficit (j:=0) tag rfl (by omega)
      unfold Deficit at g
      rw [if_pos (by decide)] at g
      omega
    exact smallAfter q (by decide) (by decide : 82+12 ≤ 10^3) (by decide) small two
  rw [delay,if_neg eq,if_neg eq']
  rw [Cap,if_neg eq,if_neg eq'] at le
  have size : 10000 ≤ 10^m := D.pow_mono (by omega : 4 ≤ m)
  split at le
  · exact smallAfter q (by decide) (by omega : 180+12 ≤ 10^m)
      (by omega : 44 ≤ 9*m+8) le three
  split at le
  · exact smallAfter q (by decide) (by omega : 1839+12 ≤ 10^m)
      (by omega : 134 ≤ 9*m+8) le four
  exact largeAfter q (by omega) (by decide) (by omega)

/-- If stop Y holds after an early crossing it is safe to finish immediately.
    Otherwise continue the estimate to the clock C and recover there. -/
theorem Anchor.returnFrom {f : Nat → Nat} (q : Anchor m c C B)
    (rev : Ceiling 0 6 m f) (small : Cap m < 10^m) (stop : Nat → Prop)
    (high : ∀ v, B ≤ v → ¬ stop v → D.s (C-1)+1 ≤ D.s v+c+9*m)
    (time : i+j=C) (cost : ∀ u v, i ≤ u → u+1+v=C → D.s u+D.s v = D.s (C-1))
    (tag : Tag c 6 i X) (le : B ≤ X+1+f j) (e : Nat) :
    ∃ t Y, t ≤ C+delay m ∧ B ≤ Y ∧ (C ≤ t ∨ stop Y) ∧ Trail B e c i X t Y := by
  classical
  induction j generalizing i X with
  | zero =>
    rw [Nat.add_zero] at time
    subst i
    obtain ⟨u,Y,lim,top,p⟩ := recoverAt (e:=e) q tag (le.trans (Nat.add_le_add_left (rev.bound 0) _))
    exact ⟨C+u,Y,by omega,top,Or.inl (by omega),p⟩
  | succ j ih =>
    by_cases done : B ≤ X ∧ stop X
    · exact ⟨i,X,by omega,done.1,Or.inr done.2,.refl _ _⟩
    have ok : B ≤ X → D.s (C-1)+1 ≤ D.s X+c+9*m :=
      fun b => high X b (fun f => done ⟨b,f⟩)
    obtain ⟨Y,g,l⟩ := q.boundStep rev small tag (by omega : i+1+j=C)
      (cost i j le_rfl (by omega)) ok le e
    obtain ⟨t,Z,lim,top,cond,p⟩ := ih (i:=i+1) (by omega)
      (fun u v ge => cost u v (by omega)) (g.tag tag) l
    exact ⟨t,Z,lim,top,cond,.step g p⟩

theorem Anchor.start (q : Anchor m c C B) (stop : Nat → Prop)
    (high : ∀ v, B ≤ v → ¬ stop v → D.s (C-1)+1 ≤ D.s v+c+9*m)
    (time : i ≤ C) (cost : ∀ u v, i ≤ u → u+1+v=C → D.s u+D.s v = D.s (C-1))
    (tag : Tag c 6 i X) (le : B ≤ X) (e : Nat) :
    ∃ t Y, t ≤ C+delay m ∧ B ≤ Y ∧ (C ≤ t ∨ stop Y) ∧ Trail B e c i X t Y := by
  obtain ⟨sm,f,rev⟩ := PairCycle.control (c:=0) (p:=6) (.inl ⟨rfl,rfl⟩) q.order
  exact q.returnFrom rev sm stop high (by omega : i+(C-i)=C) cost tag (by omega) e

end Classification.Decimal.PairLaunch

-- PairFast
namespace Classification.Decimal.PairLaunch
open Ascend (Path)
open PairCycle (Tag)
variable {i x n C m T : Nat}

private def startOfRow (q : Nat) := 10*q+dig (10*q)

private def bottom (x : Nat) :=
  min (x+dig x) (min (startOfRow (x/10+1)) (min (startOfRow (x/10+2))
    (min (startOfRow (x/10+3)) (startOfRow (x/10+4)))))

private theorem lowerBound {x y : Nat} (small : x < 2200) (le : x ≤ y) :
    bottom x ≤ y+D.s y := by
  have dx : D.s x = D.s (x/10)+x%10 := D.s_div _
  have dy : D.s y = D.s (y/10)+y%10 := D.s_div _
  have upper : D.s x ≤ 36 := D.lowDigits 4 _ (by change _ < 10000;omega)
  unfold bottom
  rw [← digEq _ (by omega)]
  by_cases far : x+36 ≤ y
  · omega
  by_cases same : x/10=y/10
  · rw [same] at dx;omega
  have row : startOfRow (y/10) ≤ y+D.s y := by
    unfold startOfRow
    rw [← digEq _ (by omega)]
    have h : D.s (10*(y/10)+0)=D.s (y/10)+0 := D.digit _ _ D.pos
    rw [Nat.add_zero,Nat.add_zero] at h
    omega
  have cases : y/10=x/10+1 ∨ y/10=x/10+2 ∨ y/10=x/10+3 ∨ y/10=x/10+4 := by omega
  rcases cases with e|e|e|e <;> rw [e] at row <;> omega

private def rounded (i z : Nat) := z+(i+1+8*z+(if i%2=0 then 6 else 3))%9

private def check : Nat → Nat → Nat → Bool
  | 0,i,z => decide (10*i ≤ rounded i z)
  | n+1,i,z =>
    let r := rounded i z
    decide (10*i ≤ r) || (decide (dig i ≤ bottom r+9) &&
      check n (i+1) (bottom r+9-dig i))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem certificates :
    (List.range 5).all (fun i => check (26-i) i 0) = true ∧
    (List.range 22).all (fun i => check (216-i) i 0) = true := by
  decide +kernel

private theorem roundBound {z : Nat} (div : 10^m ∣ C) (hm : 2 ≤ m)
    (tag : Tag 9 6 (C+i) (10*C+x)) (low : z ≤ x) : rounded i z ≤ x := by
  have : 100 ∣ C := Nat.dvd_trans (Nat.pow_dvd_pow 10 hm) div
  unfold Tag at tag
  unfold rounded
  split at tag <;> split <;> omega

private theorem localRun (hm : 2 ≤ m) (hi : i+n ≤ 216) (room : i+n ≤ 10^m)
    (div : 10^m ∣ C) {z : Nat} (low : z ≤ x) (tag : Tag 9 6 (C+i) (10*C+x))
    (test : check n i z = true) :
    ∃ j y, j ≤ C+(i+n) ∧ 10*j ≤ y ∧ Path 9 (C+i) (10*C+x) j y := by
  induction n generalizing i x z with
  | zero =>
    rw [check,decide_eq_true_eq] at test
    have := roundBound div hm tag low
    exact ⟨C+i,10*C+x,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    by_cases high : 10*i ≤ x
    · exact ⟨C+i,10*C+x,by omega,by omega,.refl _ _⟩
    have bound := roundBound div hm tag low
    rw [check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at test
    obtain ⟨safe,next⟩ := test.resolve_left (by omega)
    have w := lowerBound (by omega : rounded i z < 2200) bound
    have d := digEq i (by omega)
    let y := x+D.s x+9-D.s i
    have b : bottom (rounded i z)+9-dig i ≤ y := by unfold y;omega
    have step : 10*C+y+D.s (C+i)=10*C+x+D.s (10*C+x)+9 := by
      have align : 10^(m+1) ∣ 10*C := by rw [Nat.pow_succ'];exact Nat.mul_dvd_mul_left 10 div
      have lt : x < 10^(m+1) := by rw [Nat.pow_succ];omega
      rw [pref div (show i < 10^m by omega),pref align lt,
        show D.s (10*C) = D.s C by
          have e : D.s (10*C+0) = D.s C+0 := D.digit _ _ D.pos
          simpa only [Nat.add_zero] using e]
      unfold y;omega
    have nxt : Tag 9 6 (C+(i+1)) (10*C+y) :=
      plainTag (.step step (.refl _ _)) tag
    obtain ⟨j,v,lim,top,path⟩ := ih (by omega) (by omega) b nxt next
    exact ⟨j,v,by omega,top,.step step path⟩

private theorem localShort (div : 100 ∣ C) (hi : i ≤ 4) (tag : Tag 9 6 (C+i) (10*C+x)) :
    ∃ j y, j ≤ C+26 ∧ 10*j ≤ y ∧ Path 9 (C+i) (10*C+x) j y := by
  have g := certificates.1
  simp only [List.all_eq_true,List.mem_range] at g
  have h := localRun (m:=2) (by decide) (by omega) (by omega) div (Nat.zero_le x) tag (g i (by omega))
  rw [Nat.add_sub_of_le (by omega : i ≤ 26)] at h
  exact h

private theorem localLong (div : 10^m ∣ C) (hm : 3 ≤ m) (hi : i ≤ 21)
    (tag : Tag 9 6 (C+i) (10*C+x)) :
    ∃ j y, j ≤ C+216 ∧ 10*j ≤ y ∧ Path 9 (C+i) (10*C+x) j y := by
  have g := certificates.2
  simp only [List.all_eq_true,List.mem_range] at g
  have big : 1000 ≤ 10^m := D.pow_mono hm
  have h := localRun (by omega) (by omega) (by omega) div (Nat.zero_le x) tag (g i (by omega))
  rw [Nat.add_sub_of_le (by omega : i ≤ 216)] at h
  exact h

private theorem fastAnchor (order : 2 ≤ m) (align : 10^m ∣ C)
    (pos : 0 < C) (drop : D.s (C-1)+1=D.s C+9*m) : Anchor m 9 C (10*C) := by
  have g : D.s (10*C-1)=D.s (C-1)+9 := by
    rw [show 10*C-1=10*(C-1)+9 by omega]
    exact D.digit _ _ (by decide)
  exact ⟨order,align,Nat.dvd_mul_left_of_dvd align 10,by omega,by omega,by omega,by omega⟩

private theorem close (track : 10*i ≤ x) (same : i/100=x/10/100) (tag : Tag 9 6 i x) :
    ∃ y, 10*(i+1) ≤ y ∧ y+D.s i=x+D.s x+9 := by
  have g : D.s x=D.s (x/10)+x%10 := D.s_div x
  have e (v : Nat) : D.s v=D.s (v/100)+((v%100)%10+(v%100)/10) := by
    have t : D.s v=D.s (v/100)+D.s (v%100) := D.splitDigit v 2
    rw [t,Ascend.digit (x:=v%100) (by omega),Ascend.sum]
  have a := e i
  rw [same] at a
  have b := e (x/10)
  suffices h : 10*(i+1)+D.s i ≤ x+D.s x+9 by
    exact ⟨x+D.s x+9-D.s i,by omega,by omega⟩
  by_cases eq : i=x/10
  · have different : x ≠ 10*i := by unfold Tag at tag;split at tag <;> omega
    rw [eq];omega
  by_cases one : i+1=x/10
  · have rel : x/10%100=i%100+1 := by omega
    rw [rel] at b
    omega
  omega

private theorem fastReturn {j : Nat} (order : 2 ≤ m) (div : 10^m ∣ C)
    (drop : D.s (C-1)+1=D.s C+9*m) (time : i+1+j=C) (left : j < 10^m)
    (high : C ≤ x/10) (dig : D.s C ≤ D.s (x/10)) (tag : Tag 9 6 i x) :
    ∃ t y, i < t ∧ t ≤ C+delay m ∧ 10*C ≤ y ∧ Path 9 i x t y := by
  have q := fastAnchor order div (by omega) drop
  obtain ⟨sm,f,rev⟩ := PairCycle.control (c:=0) (p:=6) (.inl ⟨rfl,rfl⟩) order
  have cost (u v : Nat) (lo : i ≤ u) (row : u+1+v=C) :
      D.s u+D.s v=D.s (C-1) := by
    have e := Ascend.leftDigits div (by omega) (by omega : v < 10^m)
    rw [show C-1-v=u by omega] at e
    exact e
  have digit : D.s x=D.s (x/10)+x%10 := D.s_div x
  obtain ⟨Y,g,h⟩ := q.boundStep rev sm tag time (cost _ _ le_rfl time) (by intro;omega) (by omega) 0
  obtain ⟨t,Z,lim,top,_,path⟩ := q.returnFrom rev sm (fun _ => True)
    (fun _ _ bad => (bad trivial).elim) time (fun u v lo => cost u v (by omega)) (g.tag tag) h 0
  have := path.order
  exact ⟨t,Z,by omega,lim,top,(Trail.step g path).plain⟩

private theorem advance (room : T=100 ∨ T=200 ∨ 1000 ∣ T)
    (track : 10*i ≤ x) (small : x < 10*T) (tag : Tag 9 6 i x) :
    ∃ t y, i < t ∧ t ≤ T ∧ 10*t ≤ y ∧ Path 9 i x t y := by
  by_cases same : i/100=x/10/100
  · obtain ⟨v,high,eq⟩ := close track same tag
    exact ⟨i+1,v,by omega,by omega,high,.step eq (.refl _ _)⟩
  let N := 100*(i/100+1)
  obtain ⟨m,order,B,j,div,drop,eq,lt,high,dig⟩ :=
    Ascend.chooseBoundary (i:=i) (C:=N) (x:=x/10)
      (Nat.dvd_mul_right _ _) (by unfold N;omega) (by unfold N;omega)
  have big : 0 < B := by omega
  have stop : B+100 ≤ T ∧ (3 ≤ m → B+1000 ≤ T) := by
    have : 100 ∣ B := Nat.dvd_trans (Nat.pow_dvd_pow 10 order) div
    refine ⟨by omega,fun ge => ?_⟩
    have : 1000 ∣ B := Nat.dvd_trans (Nat.pow_dvd_pow 10 ge) div
    omega
  obtain ⟨t,y,prog,lim,front,p⟩ := fastReturn order div drop eq lt high dig tag
  by_cases early : t ≤ B
  · exact ⟨t,y,prog,by omega,by omega,p⟩
  have t0 : B+(t-B)=t := by omega
  have y0 : 10*B+(y-10*B)=y := by omega
  have tg : Tag 9 6 (B+(t-B)) (10*B+(y-10*B)) := by
    rw [t0,y0]
    exact plainTag p tag
  have recov : ∃ j z, j ≤ T ∧ 10*j ≤ z ∧ Path 9 t y j z := by
    by_cases short : m=2
    · subst m
      have : delay 2 = 3 := rfl
      obtain ⟨j,z,h,r,a⟩ := localShort div (by omega : t-B ≤ 4) tg
      rw [t0,y0] at a
      exact ⟨j,z,by omega,r,a⟩
    have bound := stop.2 (by omega)
    have := delay_le m
    obtain ⟨j,z,h,r,a⟩ := localLong div (by omega) (by omega : t-B ≤ 21) tg
    rw [t0,y0] at a
    exact ⟨j,z,by omega,r,a⟩
  obtain ⟨j,z,h,r,a⟩ := recov
  have := a.order
  exact ⟨j,z,by omega,h,r,p.trans a⟩

private theorem onLine {i x : Nat} (room : T=100 ∨ T=200 ∨ 1000 ∣ T)
    (time : i ≤ T) (track : 10*i ≤ x) (tag : Tag 9 6 i x) :
    ∃ j y, j ≤ T ∧ 10*T ≤ y ∧ Path 9 i x j y := by
  by_cases top : 10*T ≤ x
  · exact ⟨i,x,time,top,.refl _ _⟩
  obtain ⟨t,v,prog,lim,ok,p⟩ := advance room track (by omega : x < 10*T) tag
  obtain ⟨j,y,b,h,q⟩ := onLine room lim ok (plainTag p tag)
  exact ⟨j,y,b,h,p.trans q⟩
termination_by T-i
decreasing_by omega

/-- The missing unit at coefficient nine is supplied by the phase:
    a height on or above the line cannot be exactly ten times the clock. -/
theorem speed (room : T=100 ∨ T=200 ∨ 1000 ∣ T) (pos : 0 < T) (hi : i ≤ 21)
    (short : T ≤ 200 → i ≤ 4) (tag : Tag 9 6 i x) :
    ∃ j y, j ≤ T ∧ 10*T ≤ y ∧ Path 9 i x j y := by
  have tg : Tag 9 6 (0+i) (10*0+x) := by simpa only [Nat.mul_zero,Nat.zero_add] using tag
  have start : ∃ t v, t ≤ T ∧ 10*t ≤ v ∧ Path 9 i x t v := by
    by_cases brief : T ≤ 200
    · obtain ⟨t,v,lim,ok,p⟩ := localShort (C:=0) (Nat.dvd_zero _) (short brief) tg
      rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at p
      exact ⟨t,v,by omega,ok,p⟩
    obtain ⟨t,v,lim,ok,p⟩ := localLong (C:=0) (Nat.dvd_zero (10^3)) (by decide) hi tg
    rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at p
    exact ⟨t,v,by omega,ok,p⟩
  obtain ⟨t,v,h,ok,p⟩ := start
  obtain ⟨j,y,b,k,q⟩ := onLine room h ok (plainTag p tag)
  exact ⟨j,y,b,k,p.trans q⟩

end Classification.Decimal.PairLaunch

-- PairTen
namespace Classification.Decimal.PairLaunch.Ten
open Ascend (Path)
open PairCycle (Tag Boundary Ceiling Cap Limit Deficit)
variable {i x n C m T : Nat}

private theorem tagPath {j y : Nat} (q : Path 10 i x j y) (tag : Tag 10 3 i x) :
    Tag 10 3 j y := by
  induction q with
  | refl => exact tag
  | @step i x v j w step _ ih =>
    apply ih
    have := residue x
    have := residue i
    unfold Tag at tag ⊢
    split at tag <;> split <;> omega

private def startOfRow (q : Nat) := 10*q+dig (10*q)

private def bottom (x : Nat) :=
  min (x+dig x) (min (startOfRow (x/10+1)) (min (startOfRow (x/10+2))
    (min (startOfRow (x/10+3)) (startOfRow (x/10+4)))))

private theorem lowerBound {x y : Nat} (small : x < 2200) (le : x ≤ y) :
    bottom x ≤ y+D.s y := by
  have dx : D.s x = D.s (x/10)+x%10 := D.s_div _
  have dy : D.s y = D.s (y/10)+y%10 := D.s_div _
  have upper : D.s x ≤ 36 := D.lowDigits 4 _ (by change _ < 10000;omega)
  unfold bottom
  rw [← digEq _ (by omega)]
  by_cases far : x+36 ≤ y
  · omega
  by_cases same : x/10=y/10
  · rw [same] at dx;omega
  have row : startOfRow (y/10) ≤ y+D.s y := by
    unfold startOfRow
    rw [← digEq _ (by omega)]
    have h : D.s (10*(y/10)+0)=D.s (y/10)+0 := D.digit _ _ D.pos
    rw [Nat.add_zero,Nat.add_zero] at h
    omega
  have cases : y/10=x/10+1 ∨ y/10=x/10+2 ∨ y/10=x/10+3 ∨ y/10=x/10+4 := by omega
  rcases cases with e|e|e|e <;> rw [e] at row <;> omega

private def rounded (i z : Nat) := z+(i+8*z+(if i%2=0 then 3 else 6))%9

private def check : Nat → Nat → Nat → Bool
  | 0,i,z => decide (10*i ≤ rounded i z)
  | n+1,i,z =>
    let r := rounded i z
    decide (10*i ≤ r) || (decide (dig i ≤ bottom r+10) &&
      check n (i+1) (bottom r+10-dig i))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem certificates :
    (List.range 11).all (fun i => check (38-i) i 0) = true ∧
    (List.range 22).all (fun i => check (128-i) i 0) = true := by
  decide +kernel

private theorem roundBound {z : Nat} (div : 10^m ∣ C) (hm : 2 ≤ m)
    (tag : Tag 10 3 (C+i) (10*C+x)) (low : z ≤ x) : rounded i z ≤ x := by
  have : 100 ∣ C := Nat.dvd_trans (Nat.pow_dvd_pow 10 hm) div
  unfold Tag at tag
  unfold rounded
  split at tag <;> split <;> omega

private theorem localRun (hm : 2 ≤ m) (hi : i+n ≤ 128) (room : i+n ≤ 10^m)
    (div : 10^m ∣ C) {z : Nat} (low : z ≤ x) (tag : Tag 10 3 (C+i) (10*C+x))
    (test : check n i z = true) :
    ∃ j y, j ≤ C+(i+n) ∧ 10*j ≤ y ∧ Path 10 (C+i) (10*C+x) j y := by
  induction n generalizing i x z with
  | zero =>
    rw [check,decide_eq_true_eq] at test
    have := roundBound div hm tag low
    exact ⟨C+i,10*C+x,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    by_cases high : 10*i ≤ x
    · exact ⟨C+i,10*C+x,by omega,by omega,.refl _ _⟩
    have bound := roundBound div hm tag low
    rw [check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at test
    obtain ⟨safe,next⟩ := test.resolve_left (by omega)
    have w := lowerBound (by omega : rounded i z < 2200) bound
    have d := digEq i (by omega)
    let y := x+D.s x+10-D.s i
    have b : bottom (rounded i z)+10-dig i ≤ y := by unfold y;omega
    have step : 10*C+y+D.s (C+i)=10*C+x+D.s (10*C+x)+10 := by
      have align : 10^(m+1) ∣ 10*C := by rw [Nat.pow_succ'];exact Nat.mul_dvd_mul_left 10 div
      have lt : x < 10^(m+1) := by rw [Nat.pow_succ];omega
      rw [pref div (show i < 10^m by omega),pref align lt,
        show D.s (10*C) = D.s C by
          have e : D.s (10*C+0) = D.s C+0 := D.digit _ _ D.pos
          simpa only [Nat.add_zero] using e]
      unfold y;omega
    have nxt : Tag 10 3 (C+(i+1)) (10*C+y) :=
      tagPath (.step step (.refl _ _)) tag
    obtain ⟨j,v,lim,top,path⟩ := ih (by omega) (by omega) b nxt next
    exact ⟨j,v,by omega,top,.step step path⟩

private theorem localShort (div : 100 ∣ C) (hi : i ≤ 10) (tag : Tag 10 3 (C+i) (10*C+x)) :
    ∃ j y, j ≤ C+38 ∧ 10*j ≤ y ∧ Path 10 (C+i) (10*C+x) j y := by
  have g := certificates.1
  simp only [List.all_eq_true,List.mem_range] at g
  have h := localRun (m:=2) (by decide) (by omega) (by omega) div (Nat.zero_le x) tag (g i (by omega))
  rw [Nat.add_sub_of_le (by omega : i ≤ 38)] at h
  exact h

private theorem localLong (div : 10^m ∣ C) (hm : 3 ≤ m) (hi : i ≤ 21)
    (tag : Tag 10 3 (C+i) (10*C+x)) :
    ∃ j y, j ≤ C+128 ∧ 10*j ≤ y ∧ Path 10 (C+i) (10*C+x) j y := by
  have g := certificates.2
  simp only [List.all_eq_true,List.mem_range] at g
  have big : 1000 ≤ 10^m := D.pow_mono hm
  have h := localRun (by omega) (by omega) (by omega) div (Nat.zero_le x) tag (g i (by omega))
  rw [Nat.add_sub_of_le (by omega : i ≤ 128)] at h
  exact h

private theorem prevDigit (pos : 0 < C) : D.s (10*C-1)=D.s (C-1)+9 := by
  rw [show 10*C-1=10*(C-1)+9 by omega]
  exact D.digit _ _ (by decide)

/-- As long as the projected position is in the last block before C,
    adding nine times C increases its digit sum by exactly nine. -/
private theorem project (bd : Boundary C m) (lo : C ≤ x+10^m) (low : x < C) :
    D.s (9*C+x) = D.s x+9 := by
  obtain ⟨_,div,pos,_⟩ := bd
  have r : C-1-x < 10^m := by omega
  have a := Ascend.leftDigits div pos r
  have b := Ascend.leftDigits (Nat.dvd_mul_left_of_dvd div 10) (by omega) r
  rw [show C-1-(C-1-x)=x by omega] at a
  rw [show 10*C-1-(C-1-x)=9*C+x by omega,prevDigit pos] at b
  omega

private theorem liftLate {j y : Nat} (bd : Boundary C m) (path : Path 19 i x j y)
    (start : C ≤ i) (time : j ≤ C+Limit m) (floor : C ≤ x+10^m) (hit : C ≤ y) :
    ∃ t z, t ≤ C+Limit m ∧ 10*C ≤ z ∧ Path 10 i (9*C+x) t z := by
  induction path with
  | refl => exact ⟨_,_,time,by omega,.refl _ _⟩
  | @step i x v j w step rest ih =>
    by_cases ready : C ≤ x
    · have := rest.order
      exact ⟨i,9*C+x,by omega,by omega,.refl _ _⟩
    have digits := project bd floor (by omega : x < C)
    have lim : Limit m ≤ 21 := by unfold Limit;split <;> omega
    have := rest.order
    obtain ⟨ord,div,pos,drop⟩ := bd
    have big : 100 ≤ 10^m := D.pow_mono ord
    have a := Ascend.leftDigits div pos (by omega : C-1-x < 10^m)
    rw [show C-1-(C-1-x)=x by omega] at a
    have b : D.s (C-1-x) ≤ 9*m := D.lowDigits m _ (by change _ < 10^m;omega)
    have d := pref div (by omega : i-C < 10^m)
    rw [Nat.add_sub_of_le start] at d
    have small : D.s (i-C) ≤ 10 := by rw [Ascend.digit (by omega),Ascend.sum];omega
    obtain ⟨t,z,early,top,p⟩ := ih (by omega) time (by omega) hit
    exact ⟨t,z,early,top,.step (y:=9*C+v) (by omega) p⟩

private theorem before {j : Nat} {f : Nat → Nat} (bd : Boundary C m)
    (room : Cap m < 10^m) (rev : Ceiling 1 3 m f) (time : i+j=C) (width : j ≤ 10^m)
    (low : x < 10*C) (tag : Tag 10 3 i x) (bound : 10*C-1-x ≤ f j) :
    ∃ t y, t ≤ C+Limit m ∧ 10*C ≤ y ∧ Path 10 i x t y := by
  have size := Nat.le_of_dvd bd.2.2.1 bd.2.1
  induction j generalizing i x with
  | zero =>
    rw [Nat.add_zero] at time
    subst i
    have := rev.bound 0
    let z := x-9*C
    have ge : C ≤ z+1+Cap m := by unfold z;omega
    have lt : z < C := by unfold z;omega
    obtain ⟨t,w,early,top,q⟩ := PairCycle.after (c:=19) bd room ge lt
    have r := liftLate bd q le_rfl (by omega) (by omega) top
    rw [show 9*C+z=x by unfold z;omega] at r
    exact r
  | succ j ih =>
    have cap := rev.bound (j+1)
    have cur := rev.bound j
    have df : Deficit 1 3 (j+1) (10*C-1-x) := by
      have := bd.aligned
      unfold Tag at tag
      unfold Deficit
      split at tag <;> split <;> omega
    have prev := rev.stay j _ bound df
    have pos := bd.2.2.1
    have div := bd.2.1
    have dig := Ascend.leftDigits (Nat.dvd_mul_left_of_dvd div 10) (by omega)
      (by omega : 10*C-1-x < 10^m)
    rw [show 10*C-1-(10*C-1-x)=x by omega,prevDigit pos] at dig
    have cost := Ascend.leftDigits div pos (by omega : j < 10^m)
    rw [show C-1-j=i by omega] at cost
    let z := x+D.s x+10-D.s i
    have step : z+D.s i=x+D.s x+10 := by unfold z;omega
    by_cases done : 10*C ≤ z
    · exact ⟨i+1,z,by omega,done,.step step (.refl _ _)⟩
    have ph := tagPath (.step step (.refl _ _)) tag
    obtain ⟨t,y,h,g,p⟩ := ih (by omega) (by omega) (by omega) ph (by omega)
    exact ⟨t,y,h,g,.step step p⟩

private theorem fastReturn {j : Nat} (order : 2 ≤ m) (div : 10^m ∣ C)
    (drop : D.s (C-1)+1=D.s C+9*m) (time : i+1+j=C) (left : j < 10^m)
    (high : C ≤ x/10) (dig : D.s C ≤ D.s (x/10)) (tag : Tag 10 3 i x) :
    ∃ t y, i < t ∧ t ≤ C+Limit m ∧ 10*C ≤ y ∧ Path 10 i x t y := by
  have bd : Boundary C m := ⟨order,div,by omega,drop⟩
  obtain ⟨sm,f,rev⟩ := PairCycle.control (c:=1) (p:=3) (.inr ⟨rfl,.inl rfl⟩) order
  have cost := Ascend.leftDigits div (by omega) left
  rw [show C-1-j=i by omega] at cost
  have digit : D.s x=D.s (x/10)+x%10 := D.s_div x
  have size := Nat.le_of_dvd bd.2.2.1 div
  have := rev.bound j
  have := rev.fall j
  let z := x+D.s x+10-D.s i
  have step : z+D.s i=x+D.s x+10 := by unfold z;omega
  by_cases done : 10*C ≤ z
  · exact ⟨i+1,z,by omega,by omega,done,.step step (.refl _ _)⟩
  have ph := tagPath (.step step (.refl _ _)) tag
  obtain ⟨t,y,h,g,p⟩ := before bd sm rev time (by omega) (by omega) ph (by omega)
  have := p.order
  exact ⟨t,y,by omega,h,g,.step step p⟩

private theorem close (track : 10*i ≤ x) (same : i/100=x/10/100) :
    ∃ y, 10*(i+1) ≤ y ∧ y+D.s i=x+D.s x+10 := by
  have g : D.s x=D.s (x/10)+x%10 := D.s_div x
  have e (v : Nat) : D.s v=D.s (v/100)+((v%100)%10+(v%100)/10) := by
    have t : D.s v=D.s (v/100)+D.s (v%100) := D.splitDigit v 2
    rw [t,Ascend.digit (x:=v%100) (by omega),Ascend.sum]
  have a := e i
  rw [same] at a
  have b := e (x/10)
  suffices h : 10*(i+1)+D.s i ≤ x+D.s x+10 by
    exact ⟨x+D.s x+10-D.s i,by omega,by omega⟩
  by_cases eq : i=x/10
  · rw [eq];omega
  by_cases one : i+1=x/10
  · have rel : x/10%100=i%100+1 := by omega
    rw [rel] at b
    omega
  omega

private theorem advance (room : T=100 ∨ T=200 ∨ 1000 ∣ T)
    (track : 10*i ≤ x) (small : x < 10*T) (tag : Tag 10 3 i x) :
    ∃ t y, i < t ∧ t ≤ T ∧ 10*t ≤ y ∧ Path 10 i x t y := by
  by_cases same : i/100=x/10/100
  · obtain ⟨v,high,eq⟩ := close track same
    exact ⟨i+1,v,by omega,by omega,high,.step eq (.refl _ _)⟩
  let N := 100*(i/100+1)
  obtain ⟨m,order,B,j,div,drop,eq,lt,high,dig⟩ :=
    Ascend.chooseBoundary (i:=i) (C:=N) (x:=x/10)
      (Nat.dvd_mul_right _ _) (by unfold N;omega) (by unfold N;omega)
  have big : 0 < B := by omega
  have stop : B+100 ≤ T ∧ (3 ≤ m → B+1000 ≤ T) := by
    have : 100 ∣ B := Nat.dvd_trans (Nat.pow_dvd_pow 10 order) div
    refine ⟨by omega,fun ge => ?_⟩
    have : 1000 ∣ B := Nat.dvd_trans (Nat.pow_dvd_pow 10 ge) div
    omega
  obtain ⟨t,y,prog,lim,front,p⟩ := fastReturn order div drop eq lt high dig tag
  by_cases early : t ≤ B
  · exact ⟨t,y,prog,by omega,by omega,p⟩
  have t0 : B+(t-B)=t := by omega
  have y0 : 10*B+(y-10*B)=y := by omega
  have tg : Tag 10 3 (B+(t-B)) (10*B+(y-10*B)) := by
    rw [t0,y0]
    exact tagPath p tag
  have recov : ∃ j z, j ≤ T ∧ 10*j ≤ z ∧ Path 10 t y j z := by
    by_cases short : m=2
    · subst m
      have : Limit 2 = 10 := rfl
      obtain ⟨j,z,h,r,a⟩ := localShort div (by omega : t-B ≤ 10) tg
      rw [t0,y0] at a
      exact ⟨j,z,by omega,r,a⟩
    have bound := stop.2 (by omega)
    have : Limit m ≤ 21 := by unfold Limit;split <;> omega
    obtain ⟨j,z,h,r,a⟩ := localLong div (by omega) (by omega : t-B ≤ 21) tg
    rw [t0,y0] at a
    exact ⟨j,z,by omega,r,a⟩
  obtain ⟨j,z,h,r,a⟩ := recov
  have := a.order
  exact ⟨j,z,by omega,h,r,p.trans a⟩

private theorem onLine {i x : Nat} (room : T=100 ∨ T=200 ∨ 1000 ∣ T)
    (time : i ≤ T) (track : 10*i ≤ x) (tag : Tag 10 3 i x) :
    ∃ j y, j ≤ T ∧ 10*T ≤ y ∧ Path 10 i x j y := by
  by_cases top : 10*T ≤ x
  · exact ⟨i,x,time,top,.refl _ _⟩
  obtain ⟨t,v,prog,lim,ok,p⟩ := advance room track (by omega : x < 10*T) tag
  obtain ⟨j,y,b,h,q⟩ := onLine room lim ok (tagPath p tag)
  exact ⟨j,y,b,h,p.trans q⟩
termination_by T-i
decreasing_by omega

theorem run (align : 1000 ∣ T) (pos : 0 < T) (hi : i ≤ 21) (tag : Tag 10 3 i x) :
    ∃ j y, j ≤ T ∧ 10*T ≤ y ∧ Path 10 i x j y := by
  have tg : Tag 10 3 (0+i) (10*0+x) := by simpa only [Nat.mul_zero,Nat.zero_add] using tag
  have big := Nat.le_of_dvd pos align
  obtain ⟨t,v,lim,ok,p⟩ := localLong (C:=0) (Nat.dvd_zero (10^3)) (by decide) hi tg
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at p
  obtain ⟨j,y,b,k,q⟩ := onLine (.inr (.inr align)) (by omega : t ≤ T) ok (tagPath p tag)
  exact ⟨j,y,b,k,p.trans q⟩

end Classification.Decimal.PairLaunch.Ten

namespace Classification.Decimal.PairLaunch

theorem speed10 {T i x : Nat} (align : 1000 ∣ T) (pos : 0 < T) (hi : i ≤ 3)
    (tag : PairCycle.Tag 10 3 i x) :
    ∃ j y, j ≤ T ∧ 10*T ≤ y ∧ Ascend.Path 10 i x j y :=
  Ten.run align pos (by omega) tag

end Classification.Decimal.PairLaunch

-- PairHigh
/-!
If a leading digit is almost reached, translate by it first. Even when the
remaining height uses more than a tenth of the block, there is no carry
before the first repeat.
-/
namespace Classification.Decimal.PairCycle.Sort
variable {h : Nat} {w : Int} {f : Nat → Nat}

private theorem scaleData (hh : 96≤h) :
    10^h=100*10^(h-2) ∧ 10^(h-1)=10*10^(h-2) ∧
    1000 ∣ 10^(h-2) ∧ 1000≤10^(h-2) := by
  refine ⟨?_,?_,Nat.pow_dvd_pow 10 (by omega : 3≤h-2),D.pow_mono (by omega : 3≤h-2)⟩
  · change 10^h=10^2*10^(h-2)
    rw [← Nat.pow_add,show 2+(h-2)=h by omega]
  rw [← Nat.pow_succ',show (h-2).succ=h-1 by omega]

theorem highSix (s : Scale h f) (g : State h f 2 6 0 w)
    (high : ((7*10^(h-1):Nat):Int)≤w+10*h+1) :
    ∃ j, j≤3*10^(h-2) ∧ Crash h 2 0 w j := by
  obtain ⟨P,Q,dv,lo⟩ := scaleData s.big
  have align : 1000 ∣ 3*10^(h-2) := dvd_mul_of_dvd_right dv _
  have early : ∃ j, j<3*10^(h-2) ∧ Crash h 2 0 w j := by
    apply earlyCycle s g (by decide : 1≤7) high (by omega)
    intro i x hi tag
    obtain ⟨j,y,b,top,t⟩ := PairLaunch.speed (.inr (.inr align)) (by omega) (by omega : i≤21) (by omega) tag
    exact ⟨j,y,b,by omega,t⟩
  obtain ⟨j,t,b⟩ := early
  exact ⟨j,by omega,b⟩

theorem highThree (s : Scale h f) (g : State h f 2 3 0 w)
    (high : ((8*10^(h-1):Nat):Int)≤w+10*h+1) :
    ∃ j, j≤2*10^(h-2) ∧ Crash h 2 0 w j := by
  obtain ⟨P,Q,dv,lo⟩ := scaleData s.big
  have align : 1000 ∣ 2*10^(h-2) := dvd_mul_of_dvd_right dv _
  have early : ∃ j, j<2*10^(h-2) ∧ Crash h 2 0 w j := by
    apply earlyCycle s g (by decide : 1≤8) high (by omega)
    intro i x hi tag
    obtain ⟨j,y,b,top,t⟩ := PairLaunch.speed10 align (by omega) (by omega : i≤3) tag
    exact ⟨j,y,b,by omega,t⟩
  obtain ⟨j,t,b⟩ := early
  exact ⟨j,by omega,b⟩

theorem highFinal (s : Scale h f) (g : State h f 1 3 0 w)
    (high : ((9*10^(h-1):Nat):Int)≤w+10*h+1) :
    ∃ j, j≤1*10^(h-2) ∧ Crash h 1 0 w j := by
  obtain ⟨P,Q,dv,lo⟩ := scaleData s.big
  have align : 1000 ∣ 1*10^(h-2) := dvd_mul_of_dvd_right dv _
  have early : ∃ j, j<1*10^(h-2) ∧ Crash h 1 0 w j := by
    apply earlyCycle s g (by decide : 1≤9) high (by omega)
    intro i x hi tag
    obtain ⟨j,y,b,top,t⟩ := PairLaunch.speed10 align (by omega) (by omega : i≤3) tag
    exact ⟨j,y,b,by omega,t⟩
  obtain ⟨j,t,b⟩ := early
  exact ⟨j,by omega,b⟩

end Classification.Decimal.PairCycle.Sort

-- PairStages
namespace Classification.Decimal.PairLaunch
open Ascend (Path)
open PairCycle (Tag)
variable {m i j b a e X Y : Nat}

/-- A power of ten followed by zeroes separates a one-digit prefix. -/
theorem shiftSum {t : Nat} (hb : b < 10) (small : t < (10-b)*10^m) :
    D.s (b*10^m+t) = b+D.s t := by
  have pos : 0 < 10^m := D.pow_pos _
  have lo : t/10^m < 10-b := (Nat.div_lt_iff_lt_mul pos).mpr small
  have lt := Nat.mod_lt t pos
  have eq : b*10^m+t=(b+t/10^m)*10^m+t%10^m := by
    rw [Nat.add_mul,Nat.add_assoc,Nat.div_add_mod' t]
  have q : D.s ((b+t/10^m)*10^m+t%10^m) = D.s (b+t/10^m)+D.s (t%10^m) := D.prefixSum _ m _ lt
  rw [eq,q,D.small _ (by change _ < 10;omega)]
  have g : D.s t = D.s (t/10^m)+D.s (t%10^m) := D.splitDigit _ m
  rw [D.small (t/10^m) (by change _ < 10;omega)] at g
  omega

theorem headSum (hb : b < 10) (m : Nat) : D.s (b*10^m) = b := by
  have d := shiftSum (m:=m) (t:=0) hb (Nat.mul_pos (by omega) (D.pow_pos _))
  simpa only [Nat.add_zero,D.s_zero] using d

theorem prevSum (lo : 1 ≤ b) (hi : b ≤ 10) (m : Nat) :
    D.s (b*10^m-1)+1 = 9*m+b := by
  have pos : 0 < 10^m := D.pow_pos _
  have eq : b*10^m-1=(b-1)*10^m+(10^m-1) := by
    rw [Nat.sub_mul,Nat.one_mul]
    have := Nat.le_mul_of_pos_left (10^m) lo
    omega
  have endSum : D.s (10^m-1-0)+D.s 0 = 9*m := D.complement m 0 pos
  rw [Nat.sub_zero,D.s_zero] at endSum
  have q : D.s ((b-1)*10^m+(10^m-1))=D.s (b-1)+D.s (10^m-1) := D.prefixSum _ m _ (by change _ < 10^m;omega)
  rw [eq,q,D.small (b-1) (by change _ < 10;omega)]
  omega

theorem ten_eq (m : Nat) : 10^(m+1) = 10*10^m := Nat.pow_succ'

theorem hundred_eq (m : Nat) : 10^(m+2) = 100*10^m := by
  rw [Nat.pow_succ',Nat.pow_succ']
  omega

theorem bigPower (hm : 2 ≤ m) : 100 ≤ 10^m := D.pow_mono hm

theorem multiple (hm : 2 ≤ m) : 100 ∣ 10^m := Nat.pow_dvd_pow 10 hm

theorem startAnchor (hm : 2 ≤ m) (ha : a ≤ 1) :
    Anchor m a ((a+1)*10^m) (10^(m+2)) := by
  have d := prevSum (by omega : 1 ≤ a+1) (by omega) m
  have q := headSum (by omega : a+1 < 10) m
  have pos : 0 < 10^(m+2) := D.pow_pos _
  have t : D.s (10^(m+2)-1-0)+D.s 0 = 9*(m+2) := D.complement (m+2) 0 pos
  rw [Nat.sub_zero,D.s_zero] at t
  refine ⟨hm,Nat.dvd_mul_left _ _,Nat.pow_dvd_pow 10 (by omega),pos,?_,by omega,by omega⟩
  rw [Nat.mul_mod,power m,Nat.mul_one,Nat.mod_mod,Nat.add_mod (10^(m+2)) a,power (m+2)]
  omega

theorem middleAnchor (hm : 2 ≤ m) (ha : a ≤ 1) :
    Anchor m (a+1) (10^(m+1)) ((9-a)*10^m) := by
  have d := prevSum (by omega : 1 ≤ 9-a) (by omega) m
  have q : D.s (10^(m+1)) = 1 := D.powSum _
  have pos : 0 < 10^(m+1) := D.pow_pos _
  have t : D.s (10^(m+1)-1-0)+D.s 0 = 9*(m+1) := D.complement (m+1) 0 pos
  rw [Nat.sub_zero,D.s_zero] at t
  refine ⟨hm,Nat.pow_dvd_pow 10 (by omega),Nat.dvd_mul_left _ _,
    Nat.mul_pos (by omega) (D.pow_pos _),?_,by omega,by omega⟩
  rw [power (m+1),Nat.add_mod,Nat.mul_mod,power m,Nat.mul_one,Nat.mod_mod]
  omega

theorem firstPart (hm : 2 ≤ m) (ha : a ≤ 1)
    (early : i ≤ (a+1)*10^m) (high : 10^(m+2) ≤ X) (tag : Tag a 6 i X) (e : Nat) :
    ∃ t w, t ≤ delay m ∧ Tag 0 6 t w ∧
      Trail (10^(m+2)) e a i X ((a+1)*10^m+t) (10^(m+2)+w) := by
  let K := (a+1)*10^m
  let L := (9-a)*10^m
  have sum : L+K=10^(m+1) := by
    unfold L K
    rw [← Nat.add_mul,show 9-a+(a+1)=10 by omega,ten_eq]
  have d : D.s (K-1)+1 = 9*m+(a+1) :=
    prevSum (by omega : 1 ≤ a+1) (by omega) m
  have cost (u v : Nat) (_ : i ≤ u) (row : u+1+v=K) : D.s u+D.s v=D.s (K-1) := by
    have comp : D.s (10^(m+1)-1-(L+v))+D.s (L+v) = 9*(m+1) :=
      D.complement _ _ (by change _ < 10^(m+1);omega)
    have sh : D.s (L+v) = 9-a+D.s v := by
      apply shiftSum (by omega)
      rw [show 10-(9-a)=a+1 by omega]
      exact lt_of_lt_of_eq (by omega : v < K) rfl
    rw [show 10^(m+1)-1-(L+v)=u by omega,sh] at comp
    omega
  have value (Y : Nat) (g : 10^(m+2) ≤ Y) (_ : ¬ False) :
      D.s (K-1)+1 ≤ D.s Y+a+9*m := by
    have pos : 0 < 10^(m+2) := D.pow_pos _
    have := D.s_pos Y (by omega)
    omega
  obtain ⟨j,Y,lim,top,late,tr⟩ :=
    (startAnchor hm ha).start (fun _ => False) value early cost tag high e
  change K ≤ j ∨ False at late
  change j ≤ K+delay m at lim
  have lt : K ≤ j := late.resolve_right id
  have eq : K+(j-K)=j := Nat.add_sub_of_le lt
  have eh := Nat.add_sub_of_le top
  refine ⟨j-K,Y-10^(m+2),by omega,?_,?_⟩
  · have h := tr.tag tag
    have := power m
    have := power (m+2)
    have ev : 100 ∣ K := Nat.dvd_mul_left_of_dvd (multiple hm) _
    have residueK : K%9 = a+1 := by
      unfold K
      rw [Nat.mul_mod,power m,Nat.mul_one,Nat.mod_mod]
      omega
    unfold Tag at *
    split at h <;> split <;> omega
  change Trail _ _ _ _ _ (K+(j-K)) _
  rw [eq,eh]
  exact tr

theorem middlePart (hm : 2 ≤ m) (ha : a ≤ 1)
    (time : i ≤ 10^(m+1)) (top : (9-a)*10^m ≤ X) (tag : Tag (a+1) 6 i X) :
    ∃ j Y, j ≤ 10^(m+1)+delay m ∧ (9-a)*10^m ≤ Y ∧
      (10^(m+1) ≤ j ∨ 10^(m+1) ≤ Y) ∧ Path (a+1) i X j Y := by
  let B := (9-a)*10^m
  let C := 10^(m+1)
  have pos : 0 < C := D.pow_pos _
  have d : D.s (C-1-0)+D.s 0 = 9*(m+1) := D.complement _ 0 pos
  rw [Nat.sub_zero,D.s_zero] at d
  have cost (u v : Nat) (_ : i ≤ u) (row : u+1+v=C) : D.s u+D.s v=D.s (C-1) := by
    have q : D.s (C-1-v)+D.s v=9*(m+1) := D.complement _ _ (by change _ < C;omega)
    rw [show C-1-v=u by omega] at q
    omega
  have value (Y : Nat) (g : B ≤ Y) (u : ¬ C ≤ Y) :
      D.s (C-1)+1 ≤ D.s Y+(a+1)+9*m := by
    have sh : D.s (B+(Y-B)) = 9-a+D.s (Y-B) := by
      apply shiftSum (by omega)
      have eq : B+(10-(9-a))*10^m=C := by
        unfold B C
        rw [← Nat.add_mul,show 9-a+(10-(9-a))=10 by omega,ten_eq]
      omega
    rw [Nat.add_sub_of_le g] at sh
    omega
  obtain ⟨j,Y,lim,high,dis,tr⟩ := (middleAnchor hm ha).start
    (fun v => C ≤ v) value time cost tag top 0
  exact ⟨j,Y,lim,high,dis,tr.plain⟩

/-- Check until the first dip, followed by a lower envelope on the
    corresponding residue. The coefficient of the local track is zero. -/
private def hundred (M : Nat) : Nat → Nat → Nat → Bool → Bool
  | 0,_,w,_ => decide (100 ≤ w)
  | n+1,t,w,exactRow =>
    if 100 ≤ w then true
    else decide (t < 100) &&
      (if Ascend.sum t ≤ w+Ascend.sum w then
        hundred M n (t+1) (w+Ascend.sum w-Ascend.sum t) exactRow
      else
        let r := Ascend.sum t-(w+Ascend.sum w)-1
        let k := r+Ascend.sum r+Ascend.sum (t+1)+2
        exactRow && decide (t+2 ≤ 100) && decide (r < 100) && decide (k ≤ 9*(M+2)) &&
          hundred M n (t+2) (9*(M+2)-k) false)

private def minOrder (t : Nat) := if t ≤ 3 then 2 else if t ≤ 4 then 3 else 4
private def baseRow (t : Nat) := (t+1+(if t%2=0 then 6 else 3))%9

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem hundred_ok : (List.range 22).all (fun i =>
    (List.range 12).all (fun k => hundred (minOrder i) 100 i (baseRow i+9*k) true)) = true := by
  decide +kernel

private theorem localSum {t : Nat} (hm : 2 ≤ m) (ha : a ≤ 1) (u : t ≤ 100) :
    D.s ((a+1)*10^m+t) = a+1+D.s t := by
  have big := bigPower hm
  apply shiftSum (by omega)
  rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;> omega

private theorem signedCross {w t : Nat} (hm : 2 ≤ m) (ha : a ≤ 1)
    (ht : t < 100) (hw : w < 100) (d : w+Ascend.sum w < Ascend.sum t) :
    let r := Ascend.sum t-(w+Ascend.sum w)-1
    Jump (10^(m+2)) e a ((a+1)*10^m+t) (10^(m+2)+w) (10^(m+2)-1-r) := by
  intro r
  have big := bigPower hm
  have top := hundred_eq m
  have lt : r < 100 := by unfold r Ascend.sum;omega
  have H : D.s (10^(m+2)+w)=1+D.s w := by
    rw [pref (Nat.dvd_refl _) (show w < 10^(m+2) by omega),
      show D.s (10^(m+2))=1 from D.powSum _]
  rw [Jump,extra,if_neg (by omega),Nat.add_zero ((a+1)*10^m+t),localSum hm ha (by omega : t ≤ 100),H,
    Ascend.digit ht,Ascend.digit hw]
  unfold r;omega

private theorem signedRepair {t r M : Nat} (hm : 2 ≤ m) (ha : a ≤ 1)
    (ht : t+2 ≤ 100) (hr : r < 100) (hM : M ≤ m) (he : e ≤ 1)
    (budget : r+Ascend.sum r+Ascend.sum (t+1)+2 ≤ 9*(M+2)) :
    let k := r+Ascend.sum r+Ascend.sum (t+1)+2
    ∃ w, 9*(M+2)-k ≤ w ∧ (9*(M+2)-k)%9=w%9 ∧
      Jump (10^(m+2)) e a ((a+1)*10^m+(t+1)) (10^(m+2)-1-r) (10^(m+2)+w) := by
  intro k
  have big := bigPower hm
  have top := hundred_eq m
  have d : D.s (10^(m+2)-1-r)+D.s r = 9*(m+2) :=
    D.complement _ _ (by change _ < 10^(m+2);omega)
  rw [Ascend.digit hr] at d
  have dh := D.addSmall (t+1) e
  have h1 := residue (t+1)
  have h2 := residue (t+1+e)
  rw [Ascend.digit (by omega : t+1 < 100)] at dh h1
  let w := 9*(m+2)+e-(r+Ascend.sum r+D.s (t+1+e)+2)
  refine ⟨w,by unfold w k;omega,by unfold w k;omega,?_⟩
  rw [Jump,extra,if_pos (by omega),Nat.add_assoc _ (t+1) e,
    localSum hm ha (by omega : t+1+e ≤ 100)]
  unfold w;omega

private theorem positiveRow {w t : Nat} (hm : 2 ≤ m) (ha : a ≤ 1)
    (ht : t < 100) (hw : w < 100) (pay : Ascend.sum t ≤ w+Ascend.sum w) :
    Jump (10^(m+2)) e a ((a+1)*10^m+t) (10^(m+2)+w)
      (10^(m+2)+(w+Ascend.sum w-Ascend.sum t)) := by
  have big := bigPower hm
  have top := hundred_eq m
  have H : D.s (10^(m+2)+w)=1+D.s w := by
    rw [pref (Nat.dvd_refl _) (show w < 10^(m+2) by omega),
      show D.s (10^(m+2))=1 from D.powSum _]
  rw [Jump,extra,if_neg (by omega),Nat.add_zero ((a+1)*10^m+t),localSum hm ha (by omega : t ≤ 100),H,
    Ascend.digit ht,Ascend.digit hw]
  omega

private theorem residueLower {x w : Nat} (hx : x < 100) (le : w ≤ x)
    (same : w%9=x%9) : w+Ascend.sum w ≤ x+Ascend.sum x := by
  have g : D.EqD w x := by
    refine ⟨((w/9:Nat):Int)-((x/9:Nat):Int),?_⟩
    change ((_ : Nat):Int)=_+9*_
    omega
  have h : w+D.s w ≤ x+D.s x := D.monotone g le (by change x < 1000;omega)
  rw [Ascend.digit (by omega : w < 100),Ascend.digit hx] at h
  exact h

private theorem checkpoint {M n i x w : Nat} {exactRow : Bool}
    (hm : 2 ≤ m) (ha : a ≤ 1) (he : e ≤ 1) (hM : M ≤ m) (ht : i ≤ 100)
    (lower : w ≤ x) (same : w%9=x%9) (first : exactRow=true → w=x)
    (test : hundred M n i w exactRow = true) :
    ∃ j y, j ≤ 100 ∧ 100 ≤ y ∧
      Trail (10^(m+2)) e a ((a+1)*10^m+i) (10^(m+2)+x) ((a+1)*10^m+j) (10^(m+2)+y) := by
  induction n generalizing i x w exactRow with
  | zero =>
    rw [hundred,decide_eq_true_eq] at test
    exact ⟨i,x,ht,by omega,.refl _ _⟩
  | succ n ih =>
    by_cases top : 100 ≤ x
    · exact ⟨i,x,ht,top,.refl _ _⟩
    rw [hundred,if_neg (by omega : ¬100 ≤ w),Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨ti,check⟩ := test
    split at check
    next enough =>
      have le := residueLower (by omega : x < 100) lower same
      have pay : Ascend.sum i ≤ x+Ascend.sum x := enough.trans le
      let z := x+Ascend.sum x-Ascend.sum i
      have edge := positiveRow (e:=e) hm ha ti (by omega : x < 100) pay
      have a1 := residue x
      have a2 := residue w
      rw [Ascend.digit (by omega : x < 100)] at a1
      rw [Ascend.digit (by omega : w < 100)] at a2
      obtain ⟨j,y,lim,high,p⟩ := ih (i:=i+1) (x:=z) (by omega) (by unfold z;omega)
        (by unfold z;omega) (fun good => by unfold z;rw [first good]) check
      exact ⟨j,y,lim,high,.step edge p⟩
    next short =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at check
      obtain ⟨⟨⟨⟨exactly,more⟩,hr⟩,pay⟩,later⟩ := check
      have eq := first exactly
      subst x
      have g := signedCross (e:=e) hm ha ti (by omega : w < 100) (by omega)
      obtain ⟨v,hv,ph,s⟩ := signedRepair hm ha more hr hM he pay
      obtain ⟨j,y,lim,high,p⟩ := ih (i:=i+2) (x:=v) more hv ph (by intro;contradiction) later
      exact ⟨j,y,lim,high,.step g (.step s p)⟩

theorem firstHundred {t w : Nat} (hm : 2 ≤ m) (ha : a ≤ 1) (he : e ≤ 1)
    (time : t ≤ delay m) (tag : Tag 0 6 t w) :
    ∃ j y, j ≤ 100 ∧ 100 ≤ y ∧
      Trail (10^(m+2)) e a ((a+1)*10^m+t) (10^(m+2)+w) ((a+1)*10^m+j) (10^(m+2)+y) := by
  have lim := delay_le m
  by_cases top : 100 ≤ w
  · exact ⟨t,w,by omega,top,.refl _ _⟩
  have bound : minOrder t ≤ m := by
    unfold minOrder
    unfold delay at time
    split_ifs at * <;> omega
  have ht := List.all_eq_true.mp hundred_ok t (List.mem_range.mpr (by omega))
  have g := List.all_eq_true.mp ht (w/9) (List.mem_range.mpr (by omega))
  have eq : baseRow t+9*(w/9)=w := by
    unfold baseRow
    unfold Tag at tag
    split at tag <;> split <;> omega
  rw [eq] at g
  exact checkpoint hm ha he bound (by omega) le_rfl rfl (fun _ => rfl) g

end Classification.Decimal.PairLaunch

-- PairJump
namespace Classification.Decimal.PairLaunch
open Ascend (Path)
open PairCycle (Tag)
variable {i j x y A B K L m a c d t : Nat}

private theorem shift (price : d+D.s A = c+D.s B)
    (cl : ∀ u < K, D.s (A+u)=D.s A+D.s u)
    (ht : ∀ u < L, D.s (B+u)=D.s B+D.s u)
    (p : Path d i x j y) (time : j ≤ K) (high : L ≤ y) :
    ∃ k z, k ≤ A+K ∧ B+L ≤ z ∧ Path c (A+i) (B+x) k z := by
  induction p with
  | refl => exact ⟨_,_,by omega,by omega,.refl _ _⟩
  | @step i x v j w eq rest ih =>
    have lim := rest.order
    by_cases done : L ≤ x
    · exact ⟨_,_,by omega,by omega,.refl _ _⟩
    obtain ⟨k,z,lo,up,g⟩ := ih time high
    exact ⟨k,z,lo,up,.step (y:=B+v) (by rw [cl i (by omega),ht x (by omega)];omega) g⟩

theorem across (hm : 2 ≤ m) (ha : a ≤ 1) (time : i ≤ 100)
    (top : 100 ≤ x) (tag : Tag 0 6 i x) :
    ∃ j y, j ≤ 10^(m+1) ∧ (9-a)*10^m ≤ y ∧
      Path (a+1) ((a+1)*10^m+i) x j y := by
  let K := (a+1)*10^m
  let L := (9-a)*10^m
  have eq : K+L = 10^(m+1) := by
    unfold K L
    rw [← Nat.add_mul,show a+1+(9-a)=10 by omega,ten_eq]
  have b := bigPower hm
  have c : 100 ≤ L := by
    have := Nat.le_mul_of_pos_left (10^m) (by omega : 0 < 9-a)
    exact b.trans this
  have align : 100 ∣ L := Nat.dvd_mul_left_of_dvd (multiple hm) _
  obtain ⟨j,y,lim,hit,p⟩ := PairCycle.reach (C:=100) (c:=0) (p:=6)
    (.inl ⟨rfl,rfl⟩) tag align (time.trans c) ⟨dvd_refl _,top,Or.inl time⟩
  have d : D.s K = a+1 := headSum (by omega) _
  have cl (u : Nat) (low : u < L) : D.s (K+u) = D.s K+D.s u := by
    rw [d]
    apply shiftSum (by omega)
    rw [show 10-(a+1)=9-a by omega]
    exact low
  have ht (u : Nat) (_ : u < L) : D.s (0+u)=D.s 0+D.s u := by rw [D.s_zero,Nat.zero_add,Nat.zero_add]
  obtain ⟨k,z,h,up,q⟩ := shift (by rw [d,D.s_zero];omega : 0+D.s K = a+1+D.s 0)
    cl ht p lim hit
  rw [Nat.zero_add] at q up
  exact ⟨k,z,by omega,up,q⟩

private theorem clockBound (hm : 3 ≤ m) (ha : a ≤ 1) :
    10*((a+1)*10^(m-1))=(a+1)*10^m ∧
    (a+1)*10^(m-1) < 10^(m+1) ∧ 100 ≤ (a+1)*10^(m-1) := by
  have eq : 10*10^(m-1)=10^m := by rw [← Nat.pow_succ',show (m-1).succ=m by omega]
  have big := bigPower (by omega : 2 ≤ m-1)
  rw [ten_eq m]
  rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;> omega

theorem fastPart (hm : 3 ≤ m) (ha : a ≤ 1) (time : t ≤ delay m)
    (high : (9-a)*10^m ≤ x) (tag : Tag (a+1) 6 (10^(m+1)+t) x) :
    ∃ u y, u ≤ (a+1)*10^(m-1) ∧ 10^(m+1) ≤ y ∧
      Path (a+1) (10^(m+1)+t) x (10^(m+1)+u) y := by
  let C := 10^(m+1)
  let B := (9-a)*10^m
  let K := (a+1)*10^(m-1)
  obtain ⟨clock,small,big⟩ := clockBound hm ha
  change 10*K=(a+1)*10^m at clock
  change K < C at small
  change 100 ≤ K at big
  change B ≤ x at high
  have align : 100 ∣ C := multiple (by omega : 2 ≤ m+1)
  have g := middleAnchor (by omega : 2 ≤ m) ha
  have tag9 : Tag 9 6 t (x-B) := by
    have ph : C%9=(B+(a+1))%9 := g.phase
    change Tag (a+1) 6 (C+t) x at tag
    unfold Tag at *
    split at tag <;> split <;> omega
  have wide : 4 ≤ m → 1000 ∣ K := fun b =>
    Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 10 (by omega : 3 ≤ m-1)) _
  have room : K=100 ∨ K=200 ∨ 1000 ∣ K := by
    by_cases small : m=3
    · subst m
      unfold K
      rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;> decide
    exact Or.inr (Or.inr (wide (by omega)))
  have early : K ≤ 200 → t ≤ 4 := by
    intro k
    by_cases isThree : m=3
    · subst m
      exact time
    have := wide (by omega)
    omega
  obtain ⟨j,y,lim,top,p⟩ := speed room (by omega) (time.trans (delay_le m)) early tag9
  have dc : D.s C = 1 := D.powSum _
  have db : D.s B = 9-a := headSum (by omega) _
  have cl (u : Nat) (hu : u < K) : D.s (C+u) = D.s C+D.s u :=
    pref (Nat.dvd_refl (10^(m+1))) (hu.trans small)
  have ht (u : Nat) (hu : u < 10*K) : D.s (B+u) = D.s B+D.s u := by
    rw [db]
    apply shiftSum (by omega)
    rw [show 10-(9-a)=a+1 by omega,← clock]
    exact hu
  obtain ⟨l,z,hl,hz,q⟩ := shift (by omega : 9+D.s C=a+1+D.s B) cl ht p lim top
  rw [Nat.add_sub_of_le high] at q
  have ord := q.order
  have eq : B+10*K=C := by
    rw [clock]
    unfold B C
    rw [← Nat.add_mul,show 9-a+(a+1)=10 by omega,ten_eq]
  rw [eq] at hz
  refine ⟨l-C,z,by omega,hz,?_⟩
  change Path _ _ _ (C+(l-C)) _
  rw [Nat.add_sub_of_le (by omega : C ≤ l)]
  exact q


private def advanceBase (a : Nat) : Nat → Nat → Nat → Bool
  | 0,i,x => decide (i ≤ x)
  | n+1,i,x => if i ≤ x then true else
    decide (dig i ≤ x+dig x+(a+1)) &&
      advanceBase a n (i+1) (x+dig x+(a+1)-dig i)

private def shiftAt (t : Nat) := (t+1+(if t%2=0 then 6 else 3))%9

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem allBase :
    (List.range 2).all (fun a => (List.range 4).all (fun t =>
      (List.range 24).all (fun k =>
        advanceBase a 24 (1000+t) ((9-a)*100+shiftAt t+9*k)))) = true := by
  decide +kernel

private theorem advance_sound {n : Nat} (time : i+n ≤ 1100)
    (check : advanceBase a n i x = true) :
    ∃ j y, j ≤ 1100 ∧ j ≤ y ∧ Path (a+1) i x j y := by
  induction n generalizing i x with
  | zero =>
    rw [advanceBase,decide_eq_true_eq] at check
    exact ⟨i,x,by omega,check,.refl _ _⟩
  | succ n ih =>
    by_cases done : i ≤ x
    · exact ⟨i,x,by omega,done,.refl _ _⟩
    rw [advanceBase,if_neg done,Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨j,y,lim,top,q⟩ := ih (i:=i+1) (by omega) check.2
    have := digEq x (by omega)
    have := digEq i (by omega)
    have := check.1
    exact ⟨j,y,lim,top,.step (y:=x+dig x+(a+1)-dig i) (by omega) q⟩

theorem lastPart (ha : a ≤ 1) (time : t ≤ 3)
    (high : (9-a)*100 ≤ x) (tag : Tag (a+1) 6 (1000+t) x) :
    ∃ j y, j ≤ 1100 ∧ j ≤ y ∧ Path (a+1) (1000+t) x j y := by
  by_cases done : 1000+t ≤ x
  · exact ⟨_,_,by omega,done,.refl _ _⟩
  let k := (x-(9-a)*100)/9
  have ht := List.all_eq_true.mp allBase a (List.mem_range.mpr (by omega))
  have hk := List.all_eq_true.mp ht t (List.mem_range.mpr (by omega))
  have test := List.all_eq_true.mp hk k (List.mem_range.mpr (by unfold k;omega))
  have eq : (9-a)*100+shiftAt t+9*k = x := by
    unfold k shiftAt
    unfold Tag at tag
    split at tag <;> split <;> omega
  rw [eq] at test
  exact advance_sound (by omega) test

end Classification.Decimal.PairLaunch

-- PairRestart
namespace Classification.Decimal.PairLaunch
open Ascend (Path)
open PairCycle (Tag)

variable {a e h i j m X Y x y : Nat}

def Goal (P e a i X : Nat) :=
  ∃ j Y, 8 ≤ j ∧ 5*j ≤ P ∧ P+j ≤ Y ∧ Trail P e a i X j Y

theorem viaTrail {P : Nat} (p : Trail P e a i X j Y) (g : Goal P e a j Y) :
    Goal P e a i X := by
  obtain ⟨k,Z,low,time,top,q⟩ := g
  exact ⟨k,Z,low,time,top,p.trans q⟩

theorem viaPath (lo : 8 ≤ i) (p : Path (a+1) i x j y)
    (g : Goal (10^h) e a j (10^h+y)) : Goal (10^h) e a i (10^h+x) := by
  induction p with
  | refl => exact g
  | @step i x v j w eq rest ih =>
    by_cases hit : 10^h ≤ x
    · obtain ⟨k,Z,low,time,top,q⟩ := g
      have := rest.order
      have := q.order
      exact ⟨i,_,lo,by omega,by omega,.refl _ _⟩
    have d := pref (Nat.dvd_refl (10^h)) (by omega : x < 10^h)
    rw [show D.s (10^h) = 1 from D.powSum _] at d
    have jump : Jump (10^h) e a i (10^h+x) (10^h+v) := by
      rw [Jump,extra,if_neg (by omega),Nat.add_zero i,d]
      omega
    exact viaTrail (.step jump (.refl _ _)) (ih (by omega) g)

private theorem shiftClock (p : Path a i X j Y) (time : j ≤ 10^h) :
    Path (a+1) (10^h+i) X (10^h+j) Y := by
  induction p with
  | refl => exact .refl _ _
  | @step i X V j W eq rest ih =>
    have := rest.order
    have d := pref (Nat.dvd_refl (10^h)) (by omega : i < 10^h)
    rw [show D.s (10^h) = 1 from D.powSum _] at d
    exact .step (y:=V) (by omega) (ih time)

theorem unshift (tag : Tag a 6 i (10^h+x)) : Tag (a+1) 6 i x := by
  have := power h
  unfold Tag at tag ⊢
  split at tag <;> split <;> omega

private theorem clockTag (hm : 2 ≤ m) (ha : a ≤ 1)
    (tag : Tag (a+1) 6 ((a+1)*10^m+i) x) : Tag 0 6 i x := by
  have ev : 100 ∣ (a+1)*10^m := Nat.dvd_mul_left_of_dvd (multiple hm) _
  have res : ((a+1)*10^m)%9 = a+1 := by
    rw [Nat.mul_mod,power m,Nat.mul_one,Nat.mod_mod]
    omega
  unfold Tag at tag ⊢
  split at tag <;> split <;> omega

private theorem shiftTag (hm : 2 ≤ m)
    (tag : Tag (a+1) 6 (10^m+i) X) : Tag a 6 i X := by
  have := multiple hm
  have := power m
  unfold Tag at tag ⊢
  split at tag <;> split <;> omega

private theorem advanceLate {t : Nat} (hm : 2 ≤ m) (ha : a ≤ 1)
    (ih : ∀ n, n < m → ∀ {e i X : Nat}, 2 ≤ n → e ≤ 1 →
      i ≤ (a+1)*10^n → 10^(n+2) ≤ X → Tag a 6 i X → Goal (10^(n+2)) e a i X)
    (time : t ≤ delay m) (high : (9-a)*10^m ≤ x)
    (tag : Tag (a+1) 6 (10^(m+1)+t) x) :
    Goal (10^(m+2)) e a (10^(m+1)+t) (10^(m+2)+x) := by
  by_cases base : m=2
  · subst m
    obtain ⟨j,y,lim,hit,p⟩ := lastPart (x:=x) (t:=t) ha time high tag
    have := p.order
    refine viaPath (by omega) p ?_
    exact ⟨j,_,by omega,by omega,by omega,.refl _ _⟩
  have up : 3 ≤ m := by omega
  have big := bigPower hm
  have ten := ten_eq m
  have hundred := hundred_eq m
  obtain ⟨u,Y,lim,hit,p⟩ := fastPart up ha time high tag
  have new := shiftTag (by omega : 2 ≤ m+1) (plainTag p tag)
  have eq : m-1+2=m+1 := by omega
  have newTop : 10^(m-1+2) ≤ Y := by rw [eq];exact hit
  have recGoal := ih (m-1) (by omega) (e:=0) (by omega) (by decide) lim newTop new
  rw [eq] at recGoal
  obtain ⟨j,Z,lo,early,top,path⟩ := recGoal
  have q := shiftClock path.plain (by omega : j ≤ 10^(m+1))
  refine viaPath (by omega) (p.trans q) ?_
  exact ⟨10^(m+1)+j,_,by omega,by omega,by omega,.refl _ _⟩

/-- Return to the diagonal after an early phase-six restart. Both coefficients
    share the same induction, with a uniform clock bound one fifth of the period. -/
theorem restart (hm : 2 ≤ m) (ha : a ≤ 1) (he : e ≤ 1)
    (early : i ≤ (a+1)*10^m) (high : 10^(m+2) ≤ X) (tag : Tag a 6 i X) :
    Goal (10^(m+2)) e a i X := by
  induction m using Nat.strongRecOn generalizing e i X with
  | ind m ih =>
    obtain ⟨t,w,time,ph,p⟩ := firstPart hm ha early high tag e
    obtain ⟨j,y,lim,top,q⟩ := firstHundred hm ha he time ph
    have tr := p.trans q
    have tag1 := unshift (tr.tag tag)
    have tag0 := clockTag hm ha tag1
    obtain ⟨k,z,small,large,r⟩ := across hm ha lim top tag0
    obtain ⟨l,u,bound,ht,cond,s⟩ := middlePart hm ha small large (plainTag r tag1)
    have path := r.trans s
    have hi := bigPower hm
    have := Nat.le_mul_of_pos_left (10^m) (by omega : 0 < a+1)
    have lo : 8 ≤ (a+1)*10^m+j := by omega
    have := path.order
    have late := plainTag path tag1
    refine viaTrail tr (viaPath lo path ?_)
    by_cases done : l < 10^(m+1)
    · have := ten_eq m
      have := hundred_eq m
      exact ⟨l,_,by omega,by omega,by omega,.refl _ _⟩
    let v := l-10^(m+1)
    have eq : l=10^(m+1)+v := by unfold v;omega
    rw [eq] at late ⊢
    refine advanceLate hm ha ?_ (by omega : v ≤ delay m) ht late
    intro n lt e' i' X' base he' ie' xe' te'
    exact ih n lt base he' ie' xe' te'

end Classification.Decimal.PairLaunch

-- PairRestartApply
namespace Classification.Decimal.PairLaunch
open Ascend (Path)
open PairCycle (Tag)
open Envelope (Tagged Track)
variable {h i j X Y a m w : Nat}

namespace Physical

def Limit (h a : Nat) :=
  ∀ k z j y, z ≤ 9*h+3 → Tagged (a+1) 0 k z → Track (a+1) 0 k z j y →
    5*j ≤ 10^h → y < 10^h

def Segment (h a i x : Nat) :=
  ∃ k z, z ≤ 9*h+3 ∧ Tagged (a+1) 0 k z ∧ Track (a+1) 0 k z i x

def Live (h a i X : Nat) :=
  Tag a 6 i X ∧ (10^h ≤ X → Segment h a i (X-10^h))

theorem tagged {x : Nat} (tag : Tag (a+1) 6 i x) : Tagged (a+1) 0 i x := by
  unfold Tagged Envelope.phase
  unfold Tag at tag
  split at tag <;> omega

theorem nonnegative (top : 10^h ≤ X) (tag : Tag a 6 i X) :
    Tag (a+1) 6 i (X-10^h) := by
  apply unshift (h:=h)
  rw [Nat.add_sub_of_le top]
  exact tag

theorem Live.size (g : Live h a i X) (limit : Limit h a) (time : 5*i ≤ 10^h) :
    X < 2*10^h := by
  by_cases top : 10^h ≤ X
  · obtain ⟨k,z,small,ph,path⟩ := g.2 top
    have := limit _ _ _ _ small ph path time
    omega
  omega

theorem offsetSum (top : 10^h ≤ X) (small : X < 2*10^h) :
    D.s X=1+D.s (X-10^h) := by
  have s := pref (Nat.dvd_refl (10^h)) (by omega : X-10^h < 10^h)
  rw [Nat.add_sub_of_le top,show D.s (10^h)=1 from D.powSum _] at s
  exact s

theorem Live.next (g : Live h a i X) (ha : a ≤ 1)
    (small : X < 2*10^h) (move : Jump (10^h) 1 a i X Y) : Live h a (i+1) Y := by
  have ph := move.tag g.1
  refine ⟨ph,fun high => ?_⟩
  by_cases top : 10^h ≤ X
  · obtain ⟨k,z,init,tag,tr⟩ := g.2 top
    have d := offsetSum top small
    rw [Jump,extra,if_neg (by omega),Nat.add_zero i] at move
    have p : Path (a+1) i (X-10^h) (i+1) (Y-10^h) :=
      .step (y:=Y-10^h) (by omega) (.refl _ _)
    exact ⟨k,z,init,tag,tr.append (Envelope.fromPath p)⟩
  have d : D.s X ≤ 9*h := D.lowDigits h _ (by change X < 10^h;omega)
  rw [Jump,extra,if_pos (by omega)] at move
  exact ⟨i+1,Y-10^h,by omega,tagged (nonnegative high ph),.start⟩

def offset (h X : Nat) : Int := (X:Int)-(10^h:Nat)

theorem trial_step (small : X < 2*10^h) (move : Jump (10^h) 1 a i X Y) :
    Clock.trial D h (a+1) i (offset h X) = offset h Y := by
  unfold Clock.trial offset
  by_cases top : 10^h ≤ X
  · rw [if_pos (by omega),
      show ((X:Int)-(10^h:Nat)).toNat = X-10^h by omega]
    have := offsetSum top small
    rw [Jump,extra,if_neg (by omega),Nat.add_zero i] at move
    omega
  rw [if_neg (by omega),
    show (-1-((X:Int)-(10^h:Nat))).toNat=10^h-1-X by omega]
  have d : D.s (10^h-1-X)+D.s X=9*h :=
    D.complement h X (by change X < 10^h;omega)
  have constant : D.D*h=9*h := rfl
  rw [Jump,extra,if_pos (by omega)] at move
  rw [constant]
  omega

theorem follow (ha : a ≤ 1) (fit : 9*h+(a+1) ≤ 10^h)
    (limit : Limit h a) (live : Live h a i X)
    (p : Trail (10^h) 1 a i X j Y) (time : 5*j ≤ 10^h) :
    Live h a j Y ∧ D.Reaches (Clock.drift D h (a+1))
      (Clock.pos D h i (offset h X)) (Clock.pos D h j (offset h Y)) := by
  induction p with
  | refl => exact ⟨live,D.reachRefl _ _⟩
  | @step i j X Y Z move rest ih =>
    have := rest.order
    have small := live.size limit (by omega)
    have ok : Clock.Valid D h (offset h X) := by
      change -((10^h:Nat):Int) ≤ offset h X ∧ offset h X < ((10^h:Nat):Int)
      unfold offset;omega
    have step := Clock.step D (h:=h) (a:=a+1) fit ok i
    rw [trial_step small move] at step
    obtain ⟨fresh,reach⟩ := ih (live.next ha small move) time
    exact ⟨fresh,D.reachTrans ⟨1,step⟩ reach⟩

theorem fits (m : Nat) : 9*(m+2)+3 ≤ 10^(m+2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show m.succ+2=(m+2)+1 by omega,ten_eq]
    omega


end Physical
open Physical

/-- At a phase-six restart with small height, the upper estimate on the
    nonnegative segments suffices to reach a diagonal point. The last such
    segment remains available for subsequent upper estimates. -/
theorem returnPath (hm : 2 ≤ m) (ha : a ≤ 1) (early : i ≤ (a+1)*10^m)
    (small : w ≤ 9*(m+2)+3) (tag : Tag (a+1) 6 i w)
    (upper : ∀ k z j y, z ≤ 9*(m+2)+3 → Tagged (a+1) 0 k z →
      Track (a+1) 0 k z j y → 5*j ≤ 10^(m+2) → y < 10^(m+2)) :
    ∃ j v, 8 ≤ j ∧ 5*j ≤ 10^(m+2) ∧ j ≤ v ∧ v < 10^(m+2) ∧ Tag (a+1) 6 j v ∧
      D.Reaches (Clock.drift D (m+2) (a+1)) (Clock.pos D (m+2) i w) (Clock.pos D (m+2) j v) ∧
      ∃ k z, z ≤ 9*(m+2)+3 ∧ Tagged (a+1) 0 k z ∧ Track (a+1) 0 k z j v := by
  have fit := fits m
  have ph : Tag a 6 i (10^(m+2)+w) := by
    have := power (m+2)
    unfold Tag at tag ⊢
    split at tag <;> split <;> omega
  have live : Live (m+2) a i (10^(m+2)+w) := by
    refine ⟨ph,fun _ => ?_⟩
    rw [Nat.add_sub_cancel_left]
    exact ⟨i,w,small,tagged tag,.start⟩
  obtain ⟨j,Y,lo,time,top,p⟩ :=
    restart hm ha (e:=1) (by decide) early (by omega) ph
  obtain ⟨fresh,reach⟩ := follow ha (by omega) upper live p time
  have high : 10^(m+2) ≤ Y := by omega
  have endSize := fresh.size upper time
  have first : offset (m+2) (10^(m+2)+w)=(w:Int) := by unfold offset;omega
  have last : offset (m+2) Y=((Y-10^(m+2):Nat):Int) := by unfold offset;omega
  rw [first,last] at reach
  exact ⟨j,Y-10^(m+2),lo,time,by omega,by omega,nonnegative high fresh.1,reach,fresh.2 high⟩

end Classification.Decimal.PairLaunch

-- PairStretch
namespace Classification.Decimal.PairLaunch
open PairCycle (Tag)
open PairCycle.Sort (Stretch)
open Envelope (Tagged Track)
open Physical
variable {h i j X Y a m w : Nat}

private theorem through (ha : a ≤ 1) (limit : Physical.Limit h a)
    (live : Live h a i X) (p : Trail (10^h) 1 a i X j Y) (time : 5*j ≤ 10^h) :
    Live h a j Y ∧ Stretch h (a+1) i (offset h X) j (offset h Y) := by
  induction p with
  | refl => exact ⟨live,.done _ _⟩
  | @step i j X Y Z move rest ih =>
    have := rest.order
    have small := live.size limit (by omega)
    have fresh := live.next ha small move
    have nextSize := fresh.size limit (by omega)
    obtain ⟨last,path⟩ := ih fresh time
    refine ⟨last,.next ?_ ?_⟩
    · rw [trial_step small move]
      unfold offset
      omega
    rw [trial_step small move]
    exact path

/-- At coefficient two one can keep every intermediate trial, including
    a possible negative excursion, in the no-repeat stretch. -/
theorem returnStretch (hm : 2 ≤ m) (early : i ≤ 2*10^m) (small : w ≤ 9*(m+2)+3)
    (tag : Tag 2 6 i w) (upper : ∀ k z j y, z ≤ 9*(m+2)+3 → Tagged 2 0 k z →
      Track 2 0 k z j y → 5*j ≤ 10^(m+2) → y < 10^(m+2)) :
    ∃ j v : Nat, 8 ≤ j ∧ 5*j ≤ 10^(m+2) ∧ j ≤ v ∧ v < 10^(m+2) ∧ Tag 2 6 j v ∧
      Stretch (m+2) 2 i w j v := by
  have ph : Tag 1 6 i (10^(m+2)+w) := by
    have := power (m+2)
    unfold Tag at tag ⊢
    split at tag <;> split <;> omega
  have live : Live (m+2) 1 i (10^(m+2)+w) := by
    refine ⟨ph,fun _ => ?_⟩
    rw [Nat.add_sub_cancel_left]
    exact ⟨i,w,small,tagged (a:=1) tag,.start⟩
  obtain ⟨j,Y,lo,time,top,p⟩ :=
    restart hm (a:=1) (by decide) (e:=1) (by decide) early (by omega) ph
  obtain ⟨fresh,path⟩ := through (a:=1) (by decide) upper live p time
  have high : 10^(m+2) ≤ Y := by omega
  have endSize := fresh.size upper time
  have first : offset (m+2) (10^(m+2)+w)=(w:Int) := by unfold offset;omega
  have last : offset (m+2) Y=((Y-10^(m+2):Nat):Int) := by unfold offset;omega
  rw [first,last] at path
  exact ⟨j,Y-10^(m+2),lo,time,by omega,by omega,nonnegative high fresh.1,path⟩

end Classification.Decimal.PairLaunch

-- PairTwoExit
/-! Coefficient two and type six. Adapted from the MIT-licensed pair comparisons
by Woohyuk Cho, distributed with PairExit. The short test stops at 19 steps
since the local rule is false without this tighter restoration estimate. -/
section
namespace Classification.Decimal.PairTwo
variable {h x z : Nat}
private theorem localPrefix {n J u : Nat} (div : 10^n ∣ J) (lt : u<10^n) :
    D.s (J+u)= D.s J+D.s u := by
  obtain ⟨q,h⟩ := div
  have g : D.s (q*10^n+0)= D.s q+D.s 0 := D.prefixSum q n 0 (D.pow_pos _)
  rw [D.s_zero,Nat.add_zero,Nat.add_zero] at g
  rw [h,Nat.mul_comm _ q,g];exact D.prefixSum q n _ lt
private theorem localShort (hh : 64≤ h) (small : x≤81*h) : D.s x≤ h := by
  let p := h/9-1
  have g : 300*p+600<10^p := Reverse.growth D p (by unfold p;omega)
  have bound : x<10^(p+1) := by rw [Nat.pow_succ];unfold p at *;omega
  have low : D.s x≤9*(p+1) := D.lowDigits (p+1) x bound
  unfold p at *;omega
private theorem localBlock (le : x≤ z) (same : x%9= z%9) (hi : x/1000= z/1000) :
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
end Classification.Decimal.PairTwo
end

-- Classification.Decimal.PairTwo.Defs
section
namespace Classification.Decimal.PairTwo
open Ascend

/-- Phase six with a two-unit coefficient. -/
def Mode (c p : Nat) := c=2 ∧ p=6

def Tag (c p i x : Nat) :=
  (x+c+8*(i+1))%9= if i%2=0 then p else 9-p

/-- At clock C-j, the height is C-1-x, with C divisible by 100. -/
def Deficit (c p j x : Nat) :=
  (j+c+8*(x+2))%9= if j%2=0 then p else 9-p

def Ready (c p i x : Nat) :=
  i≤ x ∧ (c=0 → i%10≤2) ∧ (c=1 → p=6 → i≤2 ∨ 8≤ i)

def Limit (m : Nat) := if m≤13 then 10 else 19
def Cap (m : Nat) := if m=2 then 36 else if m=3 then 90 else if m≤13 then 180
  else if m≤111 then 1839 else 12*(9*m)

/-- Dips below an aligned boundary are measured in the previous
    suffix. The first positive return may be delayed. -/
def Boundary (C m : Nat) :=
  2≤ m ∧ 10^m ∣ C ∧ 0< C ∧ D.s (C-1)+1= D.s C+9*m

variable {c p i x j y C m : Nat}

theorem Tag.shift (align : 100 ∣ C) (h : Tag c p (C+i) (C+x)) :
    Tag c p i x := by
  unfold Tag at *
  split at h <;> split <;> omega

theorem Tag.step (a : Mode c p) (h : Tag c p i x) (step : y+D.s i= x+D.s x+c) :
    Tag c p (i+1) y := by
  have := residue i
  have := residue x
  unfold Tag at *
  unfold Mode at a
  split at h <;> split <;> omega

theorem Tag.path (a : Mode c p) (h : Tag c p i x) (q : Path c i x j y) : Tag c p j y := by
  induction q with
  | refl => exact h
  | step e _ ih => exact ih (h.step a e)

end Classification.Decimal.PairTwo
end

-- Classification.Decimal.PairTwo.Short
section
namespace Classification.Decimal.PairTwo

/-- A bound before each row in decreasing order. A new deficit
    can be injected at any row. -/
structure Ceiling (c p m : Nat) (f : Nat → Nat) : Prop where
  bound : ∀ i, f i≤ Cap m
  fall : ∀ i, 9*m≤ f i+2+c+D.s i
  stay : ∀ i x, x≤ f (i+1) → Deficit c p (i+1) x → x+D.s x≤ f i+c+D.s i

namespace Short

def round (c p d i v : Nat) :=
  v-(v+1+8*(i+d+c)+(if i%2=0 then 9-p else p))%9

def next (c p H d i v : Nat) :=
  let z := round c p d i v
  max (H-2) (z+dig z)-(c+d+dig i)

def scan (c p H V d : Nat) : Nat → Nat → Bool
  | 0,v => decide (v≤ V)
  | i+1,v => decide (v≤ V) && scan c p H V d i (next c p H d i v)

def test (H V : Nat) := (List.range 9).all fun d =>
  scan 2 6 H V d 100 V

set_option maxHeartbeats 3000000 in
theorem checks : test 18 36= true ∧ test 27 90= true ∧ test 117 180= true := by
  decide +kernel

variable {c p H V d i j v x n : Nat}

theorem sound (ok : scan c p H V d n v= true) :
    ∃ f : Nat → Nat, f n= v ∧ (∀ i≤ n, f i≤ V) ∧
      ∀ i< n, f i= next c p H d i (f (i+1)) := by
  induction n generalizing v with
  | zero =>
    rw [scan,decide_eq_true_eq] at ok
    exact ⟨fun _ => v,rfl,fun _ _ => ok,by intro;omega⟩
  | succ n ih =>
    rw [scan,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨f,last,bd,step⟩ := ih ok.2
    let g := fun i => if i≤ n then f i else v
    refine ⟨g,by unfold g;rw [if_neg (by omega)],?_,?_⟩
    · intro i _
      unfold g;split
      next a => exact bd _ a
      exact ok.1
    intro i hi
    rw [show g i= f i by unfold g;rw [if_pos (by omega)]]
    by_cases eq : i= n
    · subst i;rw [last,show g (n+1)= v by unfold g;rw [if_neg (by omega)]]
    rw [show g (i+1)= f (i+1) by unfold g;rw [if_pos (by omega)]]
    exact step _ (by omega)

theorem rounded (small : v<1000) (le : x≤ v)
    (tag : Deficit c p (j+1) x) :
    let z := round c p (j/100%9) (j%100) v
    x+D.s x≤ z+dig z := by
  intro z
  have g : x≤ z ∧ x%9= z%9 := by
    unfold z round
    unfold Deficit at tag
    split at tag <;> split <;> omega
  have low : z≤ v := Nat.sub_le _ _
  rw [← digEq _ (by omega)]
  exact localBlock g.1 g.2 (by omega)

theorem ceiling {m : Nat} (mode : Mode c p) (ok : test H (Cap m)= true)
    (hi : Cap m<1000) (le : 9*m≤ H) : ∃ f, Ceiling c p m f := by
  have words (d : Nat) : ∃ f : Nat → Nat, f 100= Cap m ∧ (∀ i≤100, f i≤ Cap m) ∧
      ∀ i<100, f i= next c p H (d%9) i (f (i+1)) := by
    apply sound
    have check := List.all_eq_true.mp ok (d%9) (List.mem_range.mpr (by omega))
    rcases mode with ⟨rfl,rfl⟩
    exact check
  let f := fun d => Classical.choose (words d)
  have spec (d : Nat) : f d 100= Cap m ∧ (∀ i≤100, f d i≤ Cap m) ∧
      ∀ i<100, f d i= next c p H (d%9) i (f d (i+1)) := Classical.choose_spec (words d)
  let b := fun j => f (j/100) (j%100)
  have bd (j : Nat) : b j≤ Cap m := (spec _).2.1 _ (by omega)
  have digit (j : Nat) : j/100%9+dig (j%100)≤ D.s j := by
    have a : D.s j= D.s (j/100)+D.s (j%100) := D.splitDigit j 2
    rw [a,← digEq _ (by omega),residue (j/100)]
    exact Nat.add_le_add_right (Nat.mod_le _ _) _
  refine ⟨b,bd,?_,?_⟩
  · intro j
    have eq : b j=_ := (spec (j/100)).2.2 (j%100) (by omega)
    have := digit j
    dsimp only [next] at eq;omega
  intro j x hx phase
  have same : b (j+1)≤ f (j/100) (j%100+1) := by
    by_cases last : j%100+1=100
    · rw [last,(spec _).1];exact bd _
    unfold b
    rw [show (j+1)/100= j/100 by omega,show (j+1)%100= j%100+1 by omega]
  have eq : b j=_ := (spec (j/100)).2.2 (j%100) (by omega)
  have g := rounded (Nat.lt_of_le_of_lt ((spec (j/100)).2.1 (j%100+1) (by omega)) hi)
    (Nat.le_trans hx same) phase
  have := digit j
  dsimp only [next] at eq;dsimp only at g;omega

theorem small {m : Nat} (mode : Mode c p) (hm : 2≤ m) (small : m≤13) :
    Cap m<10^m ∧ ∃ f, Ceiling c p m f := by
  obtain ⟨a,b,g⟩ := checks
  by_cases two : m=2
  · subst m;exact ⟨by decide,ceiling mode a (by decide) (by decide)⟩
  by_cases three : m=3
  · subst m;exact ⟨by decide,ceiling mode b (by decide) (by decide)⟩
  have lim : 10000≤10^m := D.pow_mono (by omega : 4≤ m)
  have eq : Cap m=180 := by rw [Cap,if_neg two,if_neg three,if_pos small]
  exact ⟨by omega,ceiling (H:=117) mode (by rw [eq];exact g) (by omega) (by omega)⟩

end Short
end Classification.Decimal.PairTwo
end

-- Classification.Decimal.PairTwo.After
section
namespace Classification.Decimal.PairTwo
open Ascend

variable {C c m x n t H v : Nat}

/-- Below ten the completed tens row in Ascend.cap is absent. -/
private def upper (v : Nat) := if v<10 then 2*v else Ascend.cap v

private theorem upperBound {r : Nat} (le : r≤ v) (small : v<2000) :
    r+D.s r≤ upper v := by
  unfold upper
  split
  · rw [D.small r (by change _<10;omega)]
    omega
  exact capBound le small

/-- H is a lower bound on the carry weight. Stop at a strictly
    negative deficit, and require all intermediate bounds to decrease. -/
private def clear (H : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | n+1,t,v =>
    let r := upper v+1+dig t
    decide (v<2000) && (decide (r< H) ||
      (decide (r-H≤ v) && clear H n (t+1) (r-H)))

private theorem smallChecks :
    clear 18 5 0 36= true ∧ clear 27 10 0 90= true ∧
    clear 36 10 0 180= true ∧ clear 126 19 0 1839= true := by
  decide +kernel

private theorem next (bd : PairTwo.Boundary C m) (time : t<21)
    (neg : x< C) (room : C-1-x+12≤10^m) (c : Nat) :
    ∃ y, y+D.s (C+t)= x+D.s x+c ∧
      (y< C → C-1-y+9*m+c= C-1-x+D.s (C-1-x)+1+D.s t) := by
  obtain ⟨order,div,pos,drop⟩ := bd
  have below := leftDigits div pos (by omega : C-1-x<10^m)
  rw [show C-1-(C-1-x)= x by omega] at below
  have high : 100≤10^m := D.pow_mono order
  have above := localPrefix div (by omega : t<10^m)
  have dx : D.s (C-1-x)≤9*m := D.lowDigits m _ (by change _<10^m;omega)
  have dt : D.s t≤10 := by rw [digit (by omega),sum];omega
  have := Nat.le_of_dvd pos div
  have enough : D.s (C+t)≤ x+D.s x+c := by omega
  refine ⟨x+D.s x+c-D.s (C+t),by omega,?_⟩
  intro h
  omega

private def ReturnBy (C c x t n : Nat) :=
  ∃ j y, j≤ t+n ∧ C≤ y ∧ Path c (C+t) x (C+j) y

private theorem checkedReturn (bd : PairTwo.Boundary C m) (time : t+n≤21)
    (weight : H≤9*m) (size : v+12≤10^m) (low : C≤ x+1+v)
    (test : clear H n t v= true) : ReturnBy C c x t n := by
  induction n generalizing x t v with
  | zero => rw [clear] at test;contradiction
  | succ n ih =>
    by_cases hit : C≤ x
    · exact ⟨t,x,by omega,hit,.refl _ _⟩
    simp only [clear,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at test
    obtain ⟨y,step,nextDef⟩ := next bd (by omega : t<21) (by omega : x< C) (by omega) c
    by_cases enough : C≤ y
    · exact ⟨t+1,y,by omega,enough,.step step (.refl _ _)⟩
    have eq := nextDef (by omega)
    have := upperBound (by omega : C-1-x≤ v) test.1
    have := digEq t (by omega)
    obtain ⟨smaller,more⟩ := test.2.resolve_left (by omega)
    obtain ⟨j,z,lim,top,p⟩ := ih (x:= y) (by omega) (by omega) (by omega) more
    exact ⟨j,z,by omega,top,.step step p⟩

/-- At large orders the deficit decreases by at least 6m every step. -/
private theorem largeReturn (bd : PairTwo.Boundary C m) (big : 112≤ m)
    (time : t+n≤21) (low : C≤ x+n*(6*m)) : ReturnBy C c x t n := by
  induction n generalizing x t with
  | zero =>
    rw [Nat.zero_mul] at low
    by_cases high : C≤ x
    · exact ⟨t,x,by omega,high,.refl _ _⟩
    omega
  | succ n ih =>
    by_cases high : C≤ x
    · exact ⟨t,x,by omega,high,.refl _ _⟩
    have room : 300*m+600<10^m := Reverse.growth D _ (by omega)
    have bound := Nat.mul_le_mul_right (6*m) (by omega : n+1≤21)
    rw [Nat.succ_mul] at low bound
    obtain ⟨y,step,nextDef⟩ := next bd (by omega : t<21) (by omega : x< C) (by omega) c
    by_cases done : C≤ y
    · exact ⟨t+1,y,by omega,done,.step step (.refl _ _)⟩
    have := nextDef (by omega)
    have := localShort (by omega : 64≤2*m) (by omega : C-1-x≤81*(2*m))
    have : D.s t≤10 := by rw [digit (by omega),sum];omega
    obtain ⟨j,z,lim,top,p⟩ := ih (x:= y) (t:= t+1) (by omega) (by omega)
    exact ⟨j,z,by omega,top,.step step p⟩

theorem after {C c m x : Nat} (bd : PairTwo.Boundary C m) (cap : Cap m<10^m)
    (low : C≤ x+1+Cap m) (neg : x< C) :
    ∃ t y, t≤ Limit m ∧ C≤ y ∧ Path c C x (C+t) y := by
  have order := bd.1
  have enough : C-1-x≤ Cap m ∧ C-1-x<10^m := by omega
  obtain ⟨two,three,four,more⟩ := smallChecks
  suffices endAt : ∃ n≤ Limit m, ReturnBy C c x 0 n by
    obtain ⟨n,le,t,y,lim,high,p⟩ := endAt
    rw [Nat.add_zero] at p
    exact ⟨t,y,by omega,high,p⟩
  unfold Cap at enough
  unfold Limit
  by_cases m2 : m=2
  · subst m
    rw [if_pos rfl] at enough
    exact ⟨5,by decide,checkedReturn bd (by decide) (by decide) (by decide) (by omega) two⟩
  rw [if_neg m2] at enough
  by_cases m3 : m=3
  · subst m
    rw [if_pos rfl] at enough
    exact ⟨10,by decide,checkedReturn bd (by decide) (by decide) (by decide) (by omega) three⟩
  rw [if_neg m3] at enough
  by_cases m13 : m≤13
  · rw [if_pos m13] at enough ⊢
    have : 10000≤10^m := D.pow_mono (by omega : 4≤ m)
    exact ⟨10,by decide,checkedReturn bd (by decide) (by omega) (by omega) (by omega) four⟩
  rw [if_neg m13] at enough ⊢
  by_cases m111 : m≤111
  · rw [if_pos m111] at enough
    have : 10000≤10^m := D.pow_mono (by omega : 4≤ m)
    exact ⟨19,by decide,checkedReturn bd (by decide) (by omega) (by omega) (by omega) more⟩
  rw [if_neg m111] at enough
  exact ⟨19,by decide,largeReturn bd (by omega) (by decide) (by omega)⟩

end Classification.Decimal.PairTwo
end


-- Classification.Decimal.PairTwo.Before
section
namespace Classification.Decimal.PairTwo
open Ascend (Path Return leftDigits)

variable {m c p i j x y v C : Nat} {f : Nat → Nat}

theorem Boundary.aligned (g : Boundary C m) : 100 ∣ C :=
  Nat.dvd_trans (Nat.pow_dvd_pow 10 g.1) g.2.1

theorem Deficit.ofTag (bd : Boundary C m) (time : i+j= C) (low : x< C)
    (tag : Tag c p i x) : Deficit c p j (C-1-x) := by
  have := bd.aligned
  unfold Tag at tag
  unfold Deficit
  split at tag <;> split <;> omega

theorem control (mode : Mode c p) (hm : 2≤ m) : Cap m<10^m ∧ ∃ f, Ceiling c p m f := by
  by_cases sm : m≤13
  · exact Short.small mode hm sm
  obtain ⟨rev,room⟩ := PairCycle.large (by omega : 14≤ m)
  obtain ⟨f,g⟩ := rev 0 (by decide)
  refine ⟨room,f,fun i => (g i).2.1,fun i => ?_,?_⟩
  · have := (g i).1;omega
  intro i x hx _
  have h := (g i).2.2 x hx (by intro a;cases a)
  unfold ZeroCycle.Short.Radix.F at h;omega

theorem before (mode : Mode c p) (bd : Boundary C m) (small : Cap m<10^m)
    (rev : Ceiling c p m f) (time : i+j= C) (room : j≤10^m)
    (tag : Tag c p i x) (low : x< C) (bound : C-1-x≤ f j) :
    Return C c (Limit m) i x := by
  induction j generalizing i x with
  | zero =>
    rw [Nat.add_zero] at time
    subst i
    have := rev.bound 0
    obtain ⟨t,y,b,h,g⟩ := after (c:= c) bd small (by omega : C≤ x+1+Cap m) low
    exact ⟨C+t,y,g.strict (by omega),by omega,h,g⟩
  | succ j ih =>
    have cap := rev.bound (j+1)
    have cur := rev.bound j
    have prev := rev.stay j _ bound (Deficit.ofTag bd time low tag)
    obtain ⟨_,div,pos,eq⟩ := bd
    have large := Nat.le_of_dvd pos div
    have d := leftDigits div pos (by omega : C-1-x<10^m)
    rw [show C-1-(C-1-x)= x by omega] at d
    have cost := leftDigits div pos (by omega : j<10^m)
    rw [show C-1-j= i by omega] at cost
    let z := x+D.s x+c-D.s i
    have step : z+D.s i= x+D.s x+c := by unfold z;omega
    by_cases done : C≤ z
    · exact ⟨i+1,z,by omega,by omega,done,.step step (.refl _ _)⟩
    obtain ⟨t,y,g,l,b,pth⟩ := ih (i:= i+1) (by omega) (by omega)
      (tag.step mode step) (by omega) (by omega)
    exact ⟨t,y,by omega,l,b,.step step pth⟩

theorem returnAt (mode : Mode c p) (bd : Boundary C m) (tag : Tag c p i x)
    (time : i+1+j= C) (room : j<10^m) (high : C≤ x) (digit : D.s C≤ D.s x) :
    Return C c (Limit m) i x := by
  obtain ⟨small,f,rev⟩ := control mode bd.1
  have pos := bd.2.2.1
  have div := bd.2.1
  have eq := bd.2.2.2
  have size := Nat.le_of_dvd pos div
  have := rev.bound j
  have fall := rev.fall j
  have cost := leftDigits div pos room
  rw [show C-1-j= i by omega] at cost
  let z := x+D.s x+c-D.s i
  have step : z+D.s i= x+D.s x+c := by unfold z;omega
  by_cases done : C≤ z
  · exact ⟨i+1,z,by omega,by omega,done,.step step (.refl _ _)⟩
  obtain ⟨t,y,g,l,b,pth⟩ := before mode bd small rev time (Nat.le_of_lt room)
    (tag.step mode step) (by omega) (by omega)
  exact ⟨t,y,by omega,l,b,.step step pth⟩

end Classification.Decimal.PairTwo
end

-- Classification.Decimal.PairTwo.Local
section
namespace Classification.Decimal.PairTwo
open Ascend


/-- Each recursive call advances one step, or two if a dip occurs.
    At m=0 dips are forbidden. At m=14 each dip must clear the target
    in its next step, so the same test works for all larger m. -/
private def trial (c m : Nat) : Nat → Nat → Nat → Bool
  | 0,_,x => decide (100≤ x)
  | n+1,i,x =>
    if 100≤ x then true
    else decide (i<100) &&
      (if sum i≤ x+sum x+c then trial c m n (i+1) (x+sum x+c-sum i)
       else
         let r := sum i-(x+sum x+c)-1
         let cost := r+sum r+sum (i+1)+2
         decide (2≤ m) && decide (i+2≤100) && decide (r<100) &&
         decide (cost≤9*m+c) &&
         (if m=14 then decide (100+cost≤9*m+c)
          else trial c m n (i+2) (9*m+c-cost)))

private def first (c p i : Nat) :=
  (i+1+9+(if i%2=0 then p else 9-p)-c)%9

private instance {c p i x : Nat} : Decidable (PairTwo.Ready c p i x) := by
  unfold PairTwo.Ready
  infer_instance

/-- Exactly one residue modulo nine must be tested at each clock.
    Twelve consecutive candidates cover its representatives below 100. -/
private def rows (c p m : Nat) :=
  (List.range (if m=0 then 100 else Limit m+1)).all fun i =>
    (List.range 12).all fun k =>
      let x := first c p i+9*k
      (m==0 && !decide (PairTwo.Ready c p i x)) || trial c m 100 i x

private def tests (c p : Nat) :=
  rows c p 0 && (List.range' 2 13).all (fun m => rows c p m)

section



set_option maxHeartbeats 14000000 in
set_option maxRecDepth 4096 in
private theorem test26 : tests 2 6= true := by decide +kernel

end

variable {c p C i x m n : Nat}

private theorem tested (mode : Mode c p) (ord : m=0 ∨ (2≤ m ∧ m≤14))
    (tag : Tag c p i x) (time : i<(if m=0 then 100 else Limit m+1))
    (small : x<100) (ok : m=0 → PairTwo.Ready c p i x) :
    trial c m 100 i x= true := by
  have suite : tests c p= true := by
    rcases mode with ⟨rfl,rfl⟩
    exact test26
  rw [tests,Bool.and_eq_true,List.all_eq_true] at suite
  have h : rows c p m= true := by
    rcases ord with rfl|bounds
    · exact suite.1
    exact suite.2 m (List.mem_range'_1.mpr (by omega))
  have shift : first c p i+9*(x/9)= x := by
    unfold first
    unfold Tag at tag
    unfold Mode at mode
    split at tag <;> split <;> omega
  simp only [rows,List.all_eq_true,List.mem_range] at h
  have g := h i time (x/9) (by omega)
  rw [shift,Bool.or_eq_true] at g
  apply g.resolve_left
  intro bad
  rw [Bool.and_eq_true,beq_iff_eq] at bad
  have e := bad.2
  rw [decide_eq_true (ok bad.1)] at e
  contradiction

private theorem sound (align : 100 ∣ C)
    (bd : 2≤ m → ∃ M, PairTwo.Boundary C M ∧ (M= m ∨ m=14 ∧ 14≤ M))
    (time : i≤100) (g : trial c m n i x= true) : Reaches100 c C i x := by
  induction n generalizing i x with
  | zero =>
    rw [trial,decide_eq_true_eq] at g
    exact finish time g
  | succ n ih =>
    by_cases top : 100≤ x
    · exact finish time top
    rw [trial,if_neg top,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨ht,check⟩ := g
    have hx : x<100 := by omega
    have clock := localPrefix (n:=2) align ht
    have value := localPrefix (n:=2) align hx
    rw [digit ht] at clock
    rw [digit hx] at value
    split at check
    next pos =>
      obtain ⟨j,y,h,b,path⟩ := ih (by omega) check
      exact ⟨j,y,h,b,.step (by omega) path⟩
    next neg =>
      let r := sum i-(x+sum x+c)-1
      let cost := r+sum r+sum (i+1)+2
      change (decide (2≤ m) && decide (i+2≤100) && decide (r<100) &&
        decide (cost≤9*m+c) && (if m=14 then decide (100+cost≤9*m+c)
          else trial c m n (i+2) (9*m+c-cost)))= true at check
      simp only [Bool.and_eq_true,decide_eq_true_eq] at check
      obtain ⟨⟨⟨⟨hm,t⟩,hr⟩,pay⟩,later⟩ := check
      obtain ⟨M,⟨_,_,pos,drop⟩,matchM⟩ := bd hm
      have a := Ascend.boundary align pos drop
      have room := a.room (by omega)
      have below := a.below (by omega) r hr
      rw [digit hr] at below
      have clk := a.above (i+1) (by omega)
      rw [digit (by omega : i+1<100)] at clk
      have tail : Reaches100 c C (i+2) (9*M+c-cost) := by
        split at later
        next last =>
          rw [decide_eq_true_eq] at later
          exact finish t (by omega)
        next small =>
          rw [show M= m by omega]
          exact ih t later
      obtain ⟨j,y,h,b,path⟩ := tail
      refine ⟨j,y,h,b,.step (y:= C-1-r) ?_ (.step ?_ path)⟩
      · unfold r;omega
      rw [Nat.add_assoc C i 1]
      unfold cost at *;omega

theorem start100 {C c p i x : Nat} (mode : Mode c p) (align : 100 ∣ C)
    (tag : Tag c p i x) (lim : i<100) (good : PairTwo.Ready c p i x) :
    Reaches100 c C i x := by
  by_cases top : 100≤ x
  · exact finish (by omega) top
  exact sound align (by intro;omega) (by omega)
    (tested mode (m:=0) (.inl rfl) tag lim (by omega) (fun _ => good))

theorem return100 {C c p i x m : Nat} (mode : Mode c p) (bd : PairTwo.Boundary C m)
    (tag : Tag c p i x) (lim : i≤ Limit m) : Reaches100 c C i x := by
  have hm := bd.1
  have align : 100 ∣ C := Nat.dvd_trans (Nat.pow_dvd_pow 10 hm) bd.2.1
  have hi : i≤100 := by unfold Limit at lim;split at lim <;> omega
  by_cases top : 100≤ x
  · exact finish hi top
  have time : i<(if min m 14=0 then 100 else Limit (min m 14)+1) := by
    rw [if_neg (by omega : min m 14≠0)]
    unfold Limit at *
    split at lim <;> split <;> omega
  have g := tested mode (m:= min m 14) (by omega) tag time (by omega) (by intro;omega)
  exact sound align (fun _ => ⟨m,bd,by omega⟩) hi g

end Classification.Decimal.PairTwo
end

-- Classification.Decimal.PairTwo.Exit
section
namespace Classification.Decimal.PairTwo
open Ascend (Path Reaches100 chooseBoundary)

variable {m c p i j x y C E : Nat}

def Reached (C i x : Nat) := 100 ∣ C ∧ C≤ x ∧
  (i≤ C ∨ ∃ m, Boundary C m ∧ i≤ C+Limit m)

/-- If the position is ahead by a whole aligned block, use the highest
    differing digit to find a boundary whose next return we control. -/
theorem wait (mode : Mode c p) (tag : Tag c p i x) (align : 100 ∣ C) (early : i< C)
    (top : C≤ x) : ∃ B j y, B≤ x ∧ i< j ∧ Path c i x j y ∧ Reached B j y := by
  obtain ⟨m,hm,B,t,div,drop,eq,lt,high,dig⟩ := chooseBoundary align early top
  have bd : Boundary B m := ⟨hm,div,by omega,drop⟩
  obtain ⟨j,y,prog,lim,up,path⟩ := returnAt mode bd tag eq lt high dig
  exact ⟨B,j,y,high,prog,path,bd.aligned,up,.inr ⟨m,bd,lim⟩⟩

theorem nextBlock (mode : Mode c p) (tag : Tag c p i x)
    (reached : Reached C i x) (now : C≤ i) :
    ∃ j y, j≤ C+100 ∧ C+100≤ y ∧ Path c i x j y := by
  obtain ⟨align,high,delay⟩ := reached
  have ti := Nat.add_sub_of_le now
  have vx := Nat.add_sub_of_le high
  have localTag := Tag.shift (c:= c) (p:= p) (i:= i-C) (x:= x-C) align (by rw [ti,vx];exact tag)
  have hit : Reaches100 c C (i-C) (x-C) := by
    rcases delay with a|⟨m,bd,late⟩
    · apply start100 mode align localTag (by omega)
      have e : i-C=0 := by omega
      rw [e] at localTag ⊢
      unfold Tag at localTag
      rw [if_pos (by decide)] at localTag
      unfold Mode at mode
      unfold Ready;omega
    exact return100 mode bd localTag (by omega)
  unfold Reaches100 at hit
  rwa [ti,vx] at hit

theorem reach {i x C : Nat} (mode : Mode c p) (tag : Tag c p i x) (align : 100 ∣ E)
    (time : i≤ E) (r : Reached C i x) : ∃ j y, j≤ E ∧ E≤ y ∧ Path c i x j y := by
  by_cases done : E≤ x
  · exact ⟨i,x,time,done,.refl _ _⟩
  have bound {B : Nat} (b : 100 ∣ B) (low : B≤ x) : B+100≤ E := by omega
  have prog : ∃ B j y, i< j ∧ j≤ E ∧ Path c i x j y ∧ Reached B j y := by
    by_cases early : i< C
    · obtain ⟨B,j,y,lo,lt,q,g⟩ := wait mode tag r.1 early r.2.1
      have := bound g.1 lo
      refine ⟨B,j,y,lt,?_,q,g⟩
      rcases g.2.2 with t|⟨m,_,t⟩
      · omega
      unfold Limit at t;split at t <;> omega
    have le := bound r.1 r.2.1
    by_cases front : C+100≤ x
    · have g : i< C+100 := by
        rcases r.2.2 with t|⟨m,_,t⟩
        · omega
        unfold Limit at t;split at t <;> omega
      obtain ⟨B,j,y,lo,lt,q,h⟩ := wait mode tag
        (Nat.dvd_add r.1 (Nat.dvd_refl _)) g front
      have := bound h.1 lo
      refine ⟨B,j,y,lt,?_,q,h⟩
      rcases h.2.2 with t|⟨m,_,t⟩
      · omega
      unfold Limit at t;split at t <;> omega
    obtain ⟨j,y,t,top,q⟩ := nextBlock mode tag r (by omega)
    exact ⟨C+100,j,y,q.strict (by omega),by omega,q,Nat.dvd_add r.1 (Nat.dvd_refl _),top,.inl t⟩
  obtain ⟨B,j,y,lt,hi,path,next⟩ := prog
  obtain ⟨k,z,lim,up,last⟩ := reach (i:= j) (x:= y) (C:= B) mode (tag.path mode path) align hi next
  exact ⟨k,z,lim,up,path.trans last⟩
termination_by E-i
decreasing_by omega

theorem existsBoundary (align : 100 ∣ C) (pos : 0< C) : ∃ m, Boundary C m := by
  obtain ⟨m,hm,B,t,div,drop,eq,_,high,_⟩ :=
    chooseBoundary (x:= C) align (by omega : C-1< C) (Nat.le_refl _)
  rw [show B= C by omega] at div drop
  exact ⟨m,hm,div,pos,drop⟩

/-- This includes every starting clock in the two exit criteria.
    The target may be any positive multiple of one hundred. -/
theorem exit (mode : Mode c p) (tag : Tag c p i x) (align : 100 ∣ E)
    (time : i≤ E) (good : Ready c p i x) :
    ∃ j y, j≤ E ∧ E≤ y ∧ Path c i x j y := by
  have ge : i≤ x := good.1
  by_cases done : E≤ x
  · exact ⟨i,x,time,done,.refl _ _⟩
  let C := 100*(i/100)
  have div : 100 ∣ C := Nat.dvd_mul_right _ _
  have t : C≤ i ∧ i< C+100 := by unfold C;omega
  have top : C+100≤ E := by omega
  have ti := Nat.add_sub_of_le t.1
  have vx := Nat.add_sub_of_le (Nat.le_trans t.1 ge)
  have ph := Tag.shift (c:= c) (p:= p) (i:= i-C) (x:= x-C) div (by rw [ti,vx];exact tag)
  have block : Reaches100 c C (i-C) (x-C) := by
    by_cases late : 0< C ∧ i-C≤10
    · obtain ⟨m,bd⟩ := existsBoundary div late.1
      exact return100 mode bd ph (by unfold Limit;split <;> omega)
    apply start100 mode div ph (by omega)
    unfold Ready at *;omega
  unfold Reaches100 at block
  rw [ti,vx] at block
  obtain ⟨j,y,lim,high,q⟩ := block
  have next : Reached (C+100) j y := ⟨Nat.dvd_add div (Nat.dvd_refl _),high,.inl lim⟩
  obtain ⟨k,z,stop,up,r⟩ := reach mode (tag.path mode q) align (by omega) next
  exact ⟨k,z,stop,up,q.trans r⟩

end Classification.Decimal.PairTwo
end

-- PairCap
-- Classification.Decimal.Scan
section
namespace Classification.Decimal.Envelope
/-- Check each input and the raw output at the final clock. -/
def run (c H V W : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,y => decide (y≤ W)
  | n+1,i,q,y => decide (y≤ V) && run c H V W n (i+1) (2*q%9) (boundStep c H i q y)

def test (c H V W : Nat) : Bool :=
  [3,6].all fun q => run c H V W 10000 0 q H

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem short3 : run 1 240 19999 10000 10000 0 3 240= true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem short6 : run 1 240 19999 10000 10000 0 6 240= true := by decide +kernel

theorem fast : test 1 240 19999 10000= true := by
  simp only [test,List.all_cons,List.all_nil,short3,short6,Bool.and_true]

variable {i v q c H d j k x y V W : Nat}

theorem suffix (checked : test c H V W= true)
    (tag : q=3 ∨ q=6) (lim : q<9) (time : i≤10000) :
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

theorem terminal : Bound 1 0 10000 240 19999 10000 := by
  intro i j x y time hx tag path
  have b := sound fast (by decide) (by decide) (by decide) time hx tag path
  refine ⟨b.1,?_⟩
  intro e
  by_cases u : i< j
  · exact b.2 e u
  have := path.time
  rw [path.same (by omega)];omega

end Classification.Decimal.Envelope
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
theorem highWord (word : Bound 1 0 10000 240 19999 10000) (align : 10000 ∣ G)
    (low : 10^h≤ G+10^8) (high : G<10^h) :
    Block 1 0 G 10000 G 240 19999 10000 := by
  obtain ⟨q,e⟩ := align
  have g : D.s (q*10000+0)= D.s q+D.s 0 := D.prefixSum q 4 0 (by decide)
  rw [Nat.add_zero,D.s_zero,Nat.add_zero,Nat.mul_comm q,e.symm] at g
  have b := rightWeight low high
  have eq : G= q*10^4 := by change G= q*10000;omega
  rw [eq]
  apply translate (c':=1) (d':=0) _ _ word
  · rw [← eq,g];omega
  intro z hz
  rw [← eq] at hz ⊢
  have : D.s z≤9*h := D.lowDigits h z (by change _<10^h;omega)
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2800000 in
theorem highStrip (word : Bound 1 0 10000 240 19999 10000) (align : 10000 ∣ G)
    (low : 10^h≤ G+10^8) (high : G+n*10000<10^h) :
    Block 1 0 G ((n+1)*10000) G 240 (n*10000+19999) (n*10000+10000) := by
  apply concat (R:=10000) (by decide)
  intro t ht
  apply highWord (h:= h) word
  · exact Nat.dvd_add align (Nat.dvd_mul_left _ _)
  · exact Nat.le_trans low (Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_refl _))
  exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right 10000 ht)) high

def PrefixBound (h i x : Nat) :=
  ∀ ⦃j y⦄, Track 1 0 i x j y → j≤10^h-10^8 → y<10^h ∧ (j=10^h-10^8 → y≤10^h-10^8+240)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2800000 in
theorem endgame (word : Bound 1 0 10000 240 19999 10000) (hh : 9≤ h) (start : 5*i≤10^h)
    (initial : Tagged 1 0 i x) (b : PrefixBound h i x) : ∀ j y, Track 1 0 i x j y → j≤10^h-10000 → y<10^h ∧ (j=10^h-10000 → y≤10^h-10000) := by
  have big : 10^9≤10^h := Nat.pow_le_pow_right (by decide : 0<10) hh
  let G := 10^h-10^8
  have align : 10000 ∣ G := Nat.dvd_sub
    (Nat.pow_dvd_pow 10 (by omega : 4≤ h)) (by decide : 10000 ∣ 10^8)
  intro j y path time
  have p := path
  by_cases early : j≤ G
  · refine ⟨(b p early).1, fun e => ?_⟩
    have gap : ∀ N : Nat, 10^9≤ N → N-10^8< N-10000 := by intro N hN;omega
    exact False.elim ((Nat.not_lt_of_ge early) ((gap _ big).trans_eq e.symm))
  have lo : 10^h≤ G+10^8 := by unfold G;omega
  obtain ⟨z,t,v⟩ := p.cutAt (by unfold G;omega : i≤ G) (by omega)
  have sz := (b t (Nat.le_refl _)).2 rfl
  have tag : Tagged 1 0 G z := t.tagged initial
  have last := highStrip (n:=9998) word align lo (by unfold G;omega)
    (Nat.le_refl _) (by unfold G;omega) sz tag v
  have arith : ∀ N : Nat, 10^9≤ N → N-10^8+(9998*10000+19999)< N ∧ N-10^8+(9998*10000+10000)≤ N-10000 := by intro N hN;omega
  refine ⟨Nat.lt_of_le_of_lt last.1 (arith _ big).1,fun e => ?_⟩
  have := last.2 (by unfold G;omega)
  exact Nat.le_trans this (arith _ big).2

end Classification.Decimal.Envelope
end

-- Classification.Decimal.WordBound
section
namespace Classification.Decimal.Envelope

variable {k i x : Nat}

def margin (k : Nat) := if k=8 then 240 else 10^(k-5)-1

theorem prefixCost {t : Nat} (lo : 2001≤ t) (hi : t<10000) : 3≤ D.s t := by
  have e : D.s t= D.s (t/1000)+D.s (t%1000) := D.splitDigit t 3
  rw [D.small (t/1000) (by change _<10;omega)] at e
  by_cases h : t/1000=2
  · have := D.s_pos (t%1000) (by omega);omega
  omega

theorem coupled {c d i x : Nat} (tag : Tagged c d i x) :
    ∃ p, PairCycle.Stamp p c d i x := by
  unfold Tagged at tag
  by_cases e : phase c d i x=3
  · by_cases t : i%2=0
    · exact ⟨6,Or.inr rfl,by rw [if_pos t,e]⟩
    exact ⟨3,Or.inl rfl,by rw [if_neg t];exact e⟩
  have v := tag.resolve_left e
  by_cases t : i%2=0
  · exact ⟨3,Or.inl rfl,by rw [if_pos t,v]⟩
  exact ⟨6,Or.inr rfl,by rw [if_neg t];exact v⟩

theorem obtainFloor (hk : 8≤ k) :
    ∃ W V, 9*k≤ W ∧ W≤ margin k ∧ V<10^k ∧
      ∀ d, 1≤ d → Bound 0 d (10^(k-4)) W V W := by
  by_cases small : k≤26
  · have : 1000≤10^(k-5) := D.pow_mono (by omega : 3≤ k-5)
    have : 10000≤10^k := D.pow_mono (by omega : 4≤ k)
    refine ⟨240,1330,by omega,by unfold margin;split <;> omega,by omega,?_⟩
    intro d hd i j x y time low tag path
    obtain ⟨p,lab⟩ := coupled tag
    have ph := lab.1
    exact PairCycle.extendPower (n:=4) (by decide) (by omega : 4≤ k-4)
      (fun b => PairCycle.weak (by unfold PairCycle.Weak;omega)) time low lab path
  let u := (k-14)/2
  have h : 3≤ u ∧ 2*u+10≤ k-4 ∧ k≤2*u+15 := by unfold u;omega
  have : 300*u+600<10^u := Reverse.growth D u (by unfold u;omega)
  refine ⟨10^u,2*10^(u+4),by omega,?_,D.double (by omega : u+4< k),?_⟩
  · rw [margin,if_neg (by omega)]
    have : 10^u<10^(k-5) := D.powStrict (by omega : u< k-5)
    omega
  intro d hd i j x y time low tag path
  obtain ⟨p,lab⟩ := coupled tag
  have ph := lab.1
  exact PairCycle.longFloor h.1 h.2.1 (by unfold PairCycle.Weak;omega) time low lab path

theorem upperWord (data : Cell.DataOK) (hk : 8≤ k) :
    Bound 1 0 (10^k) (10^(k-4)-1) (2*10^k-1) (10^k+margin k) := by
  obtain ⟨W,V,base,ret,lim,b⟩ := obtainFloor hk
  let L := 10^(k-4)
  have wide : 10^k=10000*L := by
    unfold L
    rw [show (10000:Nat)=10^4 by decide,← Nat.pow_add,Nat.add_sub_of_le (by omega : 4≤ k)]
  have pos : 0< L := D.pow_pos _
  have family (t : Nat) (ht : t≤7998) :
      Block 1 0 (2001*L+t*L) L (10^k+t*0) W V W := by
    rw [Nat.mul_zero,Nat.add_zero,← Nat.add_mul]
    have ch := prefixCost (by omega : 2001≤2001+t) (by omega)
    apply translate (n:= k-4) (c':=0) (d':= D.s (2001+t)-2) _ _ (b _ (by omega))
    · rw [show D.s (10^k)=1 from D.powSum k];omega
    intro z hz
    have : D.s z≤9*k := D.lowDigits _ _ hz
    omega
  have r := concat (R:=0) (by omega) family
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at r
  have wait : Delay 1 0 (L-1) (10^k) (2001*L) := Cell.delay data hk
  intro i j x y time low tag path
  have last {t z : Nat} (late : 2001*L≤ t) (small : z≤10^k+W) (lab : Tagged 1 0 t z)
      (p : Track 1 0 t z j y) : y≤2*10^k-1 ∧ (j=10^k → y≤10^k+margin k) := by
    have v := r late (by omega) small lab p
    exact ⟨by omega,fun e => by have := v.2 (by omega);omega⟩
  change x≤ L-1 at low
  by_cases late : 2001*L≤ i
  · exact last late (by omega) tag path
  by_cases early : j≤2001*L
  · have := wait early low tag path
    omega
  obtain ⟨v,l,t⟩ := path.cutAt (by omega : i≤2001*L) (by omega)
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
    Block 1 0 J (9*10^k) J (10^(k-4)-1) (8*10^k+(2*10^k-1)) (8*10^k+(10^k+margin k)) := by
  intro J
  have large : 300*(k-4)+600<10^(k-4) := by
    by_cases base : k=8
    · subst k;decide
    exact Reverse.growth D _ (by omega)
  have cap : margin k≤10^(k-4)-1 := by
    have : 10^(k-5)≤10^(k-4) := D.pow_mono (by omega : k-5≤ k-4)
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
  apply translate (c':=1) (d':=0) (H:=10^(k-4)-1) _ _ (upperWord data hk)
  · have e : D.s (Q*10^k+0)= D.s Q+D.s 0 := D.prefixSum Q k 0 (D.pow_pos k)
    rw [Nat.add_zero,D.s_zero,Nat.add_zero] at e
    rw [e];omega
  intro z hz
  have := crossing low high hz
  omega

theorem cascade {k : Nat} (data : Cell.DataOK)
    (hk : 8≤ k) (kh : k< h) (clock : 5*i≤10^h)
    (small : x<10^(h-5)) (tag : Tagged 1 0 i x) :
    ∀ ⦃j y⦄, Track 1 0 i x j y → j≤10^h-10^k →
      y<10^h ∧ (j=10^h-10^k → y≤10^h-10^k+margin k) := by
  intro j y path time
  let J := 10^h-10^(k+1)
  have span : J+9*10^k=10^h-10^k := by
    have sz : 10^(k+1)≤10^h := D.pow_mono kh
    unfold J;rw [Nat.pow_succ] at sz ⊢;omega
  have big : 10^5≤10^k := D.pow_mono (by omega : 5≤ k)
  have applyWord (t : Nat) (z : Nat) (lo : J≤ t) (hx : z≤ J+(10^(k-4)-1))
      (tr : Tagged 1 0 t z) (u : Track 1 0 t z j y) :
      y<10^h ∧ (j=10^h-10^k → y≤10^h-10^k+margin k) := by
    have g : 10^k≤10^h := D.pow_mono (by omega : k≤ h)
    have peak := nine data hk kh lo (by omega) hx tr u
    refine ⟨by omega,fun e => ?_⟩
    have := peak.2 (by omega)
    omega
  by_cases first : k+1= h
  · have sm : h-5= k-4 := by omega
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
  rw [margin,if_neg (by omega),show k+1-5= k-4 by omega] at vb
  exact applyWord J v (Nat.le_refl _) (by omega) (l.tagged tag) u
termination_by h-k
decreasing_by all_goals omega


theorem terminalCap (data : Cell.DataOK) (hh : 9≤ h)
    (clock : 5*i≤10^h) (small : x<10^(h-5)) (tag : Tagged 1 0 i x) :
    ∀ j y, Track 1 0 i x j y → j≤10^h-10000 →
        y<10^h ∧ (j=10^h-10000 → y≤10^h-10000) := by
  apply endgame terminal hh clock tag
  intro j y path time
  have t := cascade data (by decide : 8≤8) hh clock small tag path time
  exact ⟨t.1,fun e => t.2 e⟩

end Classification.Decimal.Envelope
end

-- PairSix
/-!
The second block cannot finish in phase six without a further repeat
from either a first-row start or an early phase-six reset.
-/
namespace Classification.Decimal.PairCycle.Sort
open Clock Envelope

variable {h i j x : Nat} {w z : Int} {f : Nat → Nat}

private theorem underGain (s : Scale h f) (g : State h f 2 6 i w)
    (early : i≤1) (neg : w<0) :
    w+7*h≤trial D h 2 i w ∧ trial D h 2 i w<((10^h:Nat):Int) := by
  have low := g.floor
  have hi := s.high (10^h-1-i)
  have hh := s.big
  have cap := shortDigits (by omega : 64≤h) (by omega : (-1-w).toNat≤81*h)
  have top : 300*h+600<10^h := Reverse.growth D _ (by omega)
  rw [trial,if_neg (by omega),D.small (i+1) (by change i+1<10;omega)]
  change w+7*h≤w+(9*h:Nat)+2-D.s (-1-w).toNat-((i+1:Nat):Int) ∧
    w+(9*h:Nat)+2-D.s (-1-w).toNat-((i+1:Nat):Int)<((10^h:Nat):Int)
  omega

private theorem underStart (s : Scale h f) (g : State h f 2 6 0 w) :
    ∃ j v, j≤2 ∧ 0≤v ∧ State h f 2 6 j v ∧ Stretch h 2 0 w j v := by
  by_cases pos : 0≤w
  · exact ⟨0,w,by decide,pos,g,.done _ _⟩
  have low := g.floor
  have hi := s.high (10^h-1-0)
  have hh := s.big
  have fit := s.fit g.coeff
  obtain ⟨q1,t1⟩ := underGain s g (by decide) (by omega)
  have g1 := (advancing s g (by omega) t1).1
  by_cases pos1 : 0≤trial D h 2 0 w
  · exact ⟨1,_,by decide,pos1,g1,.next t1 (.done _ _)⟩
  obtain ⟨q2,t2⟩ := underGain s g1 (by decide) (by omega)
  have g2 := (advancing s g1 (by omega) t2).1
  exact ⟨2,_,by decide,by omega,g2,.next t1 (.next t2 (.done _ _))⟩

private theorem diagonalSix (s : Scale h f)
    (g : State h f 2 6 i w) (h0 : i=0 ∨ (i≤2*10^(h-2) ∧ 0≤w ∧ w.toNat≤9*h+3)) :
    ∃ j v : Nat, j≤10^h ∧ j≤v ∧ v<10^h ∧ Tag 2 6 j v ∧ Stretch h 2 i w j v := by
  rcases h0 with e|⟨hi,pos,sm⟩
  · subst i
    obtain ⟨k,v,hk,p,b,t⟩ := underStart s g
    have tag := b.tag.tag p
    have top := b.top
    refine ⟨k,v.toNat,b.time,?_,by omega,tag,by rw [Int.toNat_of_nonneg p];exact t⟩
    unfold Tag at tag
    split at tag <;> omega
  obtain ⟨m,rfl⟩ : ∃ m, h=m+2 := ⟨h-2,by have := s.big;omega⟩
  have upper : ∀ k z j y, z≤9*(m+2)+3 → Tagged 2 0 k z →
      Track 2 0 k z j y → 5*j≤10^(m+2) → y<10^(m+2) := by
    intro k z j y small lab t time
    obtain ⟨p,b⟩ := coupled lab
    exact quiet Cell.certified s.big small b t (by omega)
  obtain ⟨j,v,_,time,up,top,lab,t⟩ := PairLaunch.returnStretch
    (by have := s.big;omega : 2≤ m) (by simpa only [Nat.add_sub_cancel] using hi)
    sm (g.tag.tag pos) upper
  rw [Int.toNat_of_nonneg pos] at t
  exact ⟨j,v,by omega,up,top,lab,t⟩

theorem sixCrash (s : Scale h f) (g : State h f 2 6 i w)
    (h0 : i=0 ∨ (i≤2*10^(h-2) ∧ 0≤w ∧ w.toNat≤9*h+3)) :
    ∃ j, j<10^h ∧ Crash h 2 i w j := by
  obtain ⟨j,v,time,up,top,tag,t⟩ := diagonalSix s g h0
  have align : 100 ∣ 10^h := Nat.pow_dvd_pow 10 (by have := s.big;omega : 2≤h)
  obtain ⟨k,y,le,large,path⟩ := PairTwo.exit (c:=2) (p:=6) ⟨rfl,rfl⟩ tag align
    time ⟨up,by omega,by omega⟩
  rcases firstPart (h:=h) (c:=2) (w:=(v:Int)) time with ⟨z,rem⟩|⟨k,_,lt,u,r,hit⟩
  · have cmp := followTranslated (A:=0) (a:=0) (c:=2)
      (fun x _ => by simp only [Nat.zero_add]) path (by rw [Nat.zero_add];exact rem)
      (by omega) le
    omega
  exact ⟨k,lt,u,t.trans r,hit⟩

end Classification.Decimal.PairCycle.Sort

-- PairSecond
namespace Classification.Decimal.PairCycle.Sort
open Clock
open Envelope (Track)
variable {h c p i j k x y a B T : Nat} {w z v : Int} {f : Nat → Nat}

theorem two (s : Scale h f) (g : State h f 2 p 0 w) (margin : Margin h p w) :
    ∃ q u, State h f 1 q 0 u ∧ Walk h 2 0 w (10^h) u ∧
      ((q=3 ∧ (9*10^(h-1):Nat)≤ u+10*h+1) ∨ (q=6 ∧ (10^h:Nat)≤ u+10*h+1)) :=
  twoWith s (fun g a => highSix s g a) (fun g a => highThree s g a)
    (fun g a => sixCrash s g a) g margin

theorem threeTwo (s : Scale h f) (g : State h f 3 p 0 w) :
    ∃ q u r v, State h f 2 q 0 u ∧ Walk h 3 0 w (10^h) u ∧
      State h f 1 r 0 v ∧ Walk h 2 0 u (10^h) v ∧
      ((r=3 ∧ (9*10^(h-1):Nat)≤ v+10*h+1) ∨ (r=6 ∧ (10^h:Nat)≤ v+10*h+1)) := by
  obtain ⟨q,u,st,walk,margin⟩ := three s g
  have st' : State h f 2 q 0 u := switch s st
  obtain ⟨r,v,new,path,bounds⟩ := two s st' margin
  exact ⟨q,u,r,v,st',walk,new,path,bounds⟩

end Classification.Decimal.PairCycle.Sort

-- PairTail
namespace Classification.Decimal.PairCycle
open Ascend (Path)
variable {h p i x j y C : Nat}

def Upper (h i x : Nat) := ∀ j y, Path 1 i x j y → j ≤ 10^h-10000 →
  y < 10^h ∧ (j = 10^h-10000 → y ≤ 10^h-10000)

/-- The first digit above the final thousand pays the extra unit in the
    old ceiling. This works on arbitrary earlier clocks. -/
private theorem backward :
    ∃ f : Nat → Nat, ∀ i, 100 ≤ f i ∧ f i ≤ 224 ∧
      (10000 ≤ i → ∀ r ≤ f (i+1), r+D.s r ≤ f i+D.s i) := by
  obtain ⟨f,e,hg,g⟩ := Ascend.revSound (by decide) (by decide)
    (Nat.le_refl _) Ascend.mediumWord
  refine ⟨fun i => f (i%1000),?_⟩
  intro k
  have li : k%1000 < 1000 := by omega
  refine ⟨(hg _ li.le).1,(hg _ li.le).2,?_⟩
  intro high r hr
  have input : r ≤ f (k%1000+1) := by
    by_cases last : k%1000+1=1000
    · rw [last,e]
      exact Nat.le_trans hr (hg ((k+1)%1000) (by omega)).2
    rw [show k%1000+1=(k+1)%1000 by omega]
    exact hr
  have t := g _ li r input
  have sp : D.s k = D.s (k/1000)+D.s (k%1000) := D.splitDigit k 3
  have := D.s_pos (k/1000) (by omega)
  change _ ≤ f (k%1000)+D.s k
  omega

/-- Complement time against the full power, including hits more than
    one short word before the selected clock. -/
theorem retained (room : 20000≤10^h) (target : C=10^h-10000)
    (up : Upper h i x) (p : Path 1 i x j y) (time : j≤ C) (start : C≤ y) :
    ∃ z, Path 1 i x C z ∧ C≤ z+225 ∧ z≤ C := by
  obtain ⟨f,g⟩ := backward
  have size : 10000≤ C := by omega
  have above {k v : Nat} (hk : k< C) (fit : v<10^h)
      (low : C≤ v+1+f (10^h-k)) :
      ∃ w, w+D.s k= v+D.s v+1 ∧ C≤ w+1+f (10^h-(k+1)) := by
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
    suffices C+D.s k≤ v+D.s v+1+1+f n by
      exact ⟨v+D.s v+1-D.s k,by omega,by change C≤_+1+f n;omega⟩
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
    have b := (g n).2.2 (by unfold n;omega) r le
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
  suffices run : ∀ n k v, k+n= C → Path 1 i x k v → C≤ v+1+f (10^h-k) →
      ∃ z, Path 1 i x C z ∧ C≤ z+225 ∧ z≤ C from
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

/-- A certificate for a row sequence. Its index decreases as the physical
    clock increases. All allowed paths stay in the same square until their
    final crossing. -/
private def through (k : Nat) (A : List Nat) : Nat → Nat → Bool
  | 0,r => decide (r ∈ A)
  | n+1,r =>
    let s := r + dig r
    let d := 1 + dig (k+n+1)
    decide (r < 20000) && decide (d ≤ s) && through k A n (s-d)

private def earlyRows : List Nat := [9819,9849,9864,9876,9900,9894,9939]
private def middleRows : List Nat := [9726,9813,9816,9921]
private def lateRows : List Nat := [9038,9023]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem firstRows :
    (List.range 226).all (fun a =>
      let r := 9999+a
      if r%9=3 ∨ r%9=6 then through 9969 earlyRows 30 r else true) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem secondRows :
    earlyRows.all (through 9900 middleRows 69) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem thirdRows :
    middleRows.all (through 8999 lateRows 901) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem lastThree : through 733 [1] 8266 9023 = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem lastSix : through 726 [12] 8273 9038 = true := by
  decide +kernel

private theorem moveRows {k n r : Nat} {A : List Nat} (fit : 9*h+1 ≤ 10^h)
    (room : 20000 ≤ 10^h) (small : k+n < 20000) (test : through k A n r = true) :
    ∃ z ∈ A, D.Reaches (Clock.drift D h 1)
      (Terminal.row D h (k+n+1) r) (Terminal.row D h (k+1) z) := by
  induction n generalizing r with
  | zero =>
    rw [through,decide_eq_true_eq] at test
    exact ⟨r,test,D.reachRefl _ _⟩
  | succ n ih =>
    rw [through] at test
    simp only [Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨⟨sm,le⟩,rest⟩ := test
    obtain ⟨z,hz,hz'⟩ := ih (by omega) rest
    refine ⟨z,hz,D.reachTrans ?_ hz'⟩
    rw [show k+n.succ+1=k+n+1+1 by omega]
    refine ⟨1,Terminal.rowStep D fit (by change k+n+1+1 ≤ 10^h;omega)
      (by change r < 10^h;omega) ?_⟩
    rw [digEq r (by omega),digEq (k+n+1) (by omega)]
    omega

/-- The first negative remainder is written without truncated subtraction
    until the final physical position has been computed. -/
private theorem finalStep {t w r : Nat} (fit : 9*h+1 ≤ 10^h) (room : 20000 ≤ 10^h)
    (hs : t < 10000) (hr : r < 10000) (pay : r+D.s r+w = D.s t) :
    D.Reaches (Clock.drift D h 1) (Terminal.row D h (t+1) r)
      (10^h*10^h-t*10^h-(w+1)) := by
  have top : t < D.b^h := by change t < 10^h;omega
  have low : r < D.b^h := by change r < 10^h;omega
  have comp := D.complement h t top
  have fit' : D.D*h+1 ≤ D.b^h := fit
  refine ⟨1,?_⟩
  change D.T (Clock.drift D h 1) (Terminal.row D h (t+1) r) = _
  unfold Terminal.row ZeroCycle.Short.Radix.T ZeroCycle.Short.Radix.F Clock.drift
  rw [D.prefixSum _ _ _ low,show D.b^h-(t+1)=D.b^h-1-t by omega]
  have eq : D.b^h*D.b^h-t*D.b^h = (D.b^h-1-t)*D.b^h+D.b^h := by
    rw [← Nat.sub_mul,show D.b^h-t = D.b^h-1-t+1 by omega,Nat.succ_mul]
  change _ = D.b^h*D.b^h-t*D.b^h-(w+1)
  rw [eq]
  omega

private theorem table {r : Nat} (fit : 9*h+1 ≤ 10^h) (room : 20000 ≤ 10^h)
    (lo : 9999 ≤ r) (hi : r ≤ 10224) (phase : r%9=3 ∨ r%9=6) :
    D.Reaches (Clock.drift D h 1) (Terminal.row D h 10000 r)
      (10^h*10^h-733*10^h-12) ∨
    D.Reaches (Clock.drift D h 1) (Terminal.row D h 10000 r)
      (10^h*10^h-726*10^h-1) := by
  have h0 := List.all_eq_true.mp firstRows (r-9999) (List.mem_range.mpr (by omega))
  dsimp only at h0
  rw [show 9999+(r-9999)=r by omega,if_pos phase] at h0
  obtain ⟨a,ha,ma⟩ := moveRows fit room (by decide : 9969+30 < 20000) h0
  obtain ⟨b,hb,mb⟩ := moveRows fit room (by decide : 9900+69 < 20000)
    (List.all_eq_true.mp secondRows a ha)
  obtain ⟨c,hc,mc⟩ := moveRows fit room (by decide : 8999+901 < 20000)
    (List.all_eq_true.mp thirdRows b hb)
  have reached := D.reachTrans ma (D.reachTrans mb mc)
  simp only [lateRows,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl
  · right
    obtain ⟨d,hd,md⟩ := moveRows fit room (by decide : 726+8273 < 20000) lastSix
    rw [List.mem_singleton] at hd
    subst d
    exact D.reachTrans reached (D.reachTrans md (finalStep (w:=0) fit room (by decide)
      (by decide) (by rw [digEq _ (by decide),digEq _ (by decide)];decide)))
  left
  obtain ⟨d,hd,md⟩ := moveRows fit room (by decide : 733+8266 < 20000) lastThree
  rw [List.mem_singleton] at hd
  subst d
  exact D.reachTrans reached (D.reachTrans md (finalStep (w:=11) fit room (by decide)
    (by decide) (by rw [digEq _ (by decide),digEq _ (by decide)];decide)))

private theorem progress (fit : 9*h+1 ≤ 10^h) (up : Upper h i x)
    (path : Path 1 i x j y) (time : j ≤ 10^h-10000) :
    D.Reaches (Clock.drift D h 1) (Clock.pos D h i x) (Clock.pos D h j y) := by
  induction path with
  | refl => exact D.reachRefl _ _
  | @step i x y j z eq rest ih =>
    have start := (up i x (.refl i x) ((Nat.le_succ i).trans (rest.order.trans time))).1
    have ok : Clock.Valid D h (x:Int) := by
      change -((10^h:Nat):Int) ≤ (x:Int) ∧ (x:Int) < ((10^h:Nat):Int)
      omega
    have e : Clock.trial D h 1 i (x:Int) = (y:Int) := by
      rw [Clock.trial,if_pos (by omega),Int.toNat_natCast]
      omega
    have move := Clock.step D (h:=h) (a:=1) fit ok i
    rw [e] at move
    have upper : Upper h (i+1) y :=
      fun k v r => up k v (.step eq r)
    exact D.reachTrans ⟨1,move⟩ (ih upper time)

/-- For a type 3 or type 6 exact track, the early upper estimate suffices
    to force one of the two concrete marks. -/
theorem tail (fit : 9*h+1 ≤ 10^h) (room : 20000 ≤ 10^h) (typ : p=3 ∨ p=6)
    (tag : Tag 1 p i x) (early : i ≤ 10^h-10000) (good : Ready 1 p i x)
    (up : Upper h i x) :
    D.Reaches (Clock.drift D h 1) (Clock.pos D h i x) (10^h*10^h-733*10^h-12) ∨
    D.Reaches (Clock.drift D h 1) (Clock.pos D h i x) (10^h*10^h-726*10^h-1) := by
  let C := 10^h-10000
  have hbig : 2 ≤ h := by
    by_contra! bad
    have : 10^h ≤ 10^1 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have div : 100 ∣ C := Nat.dvd_sub (Nat.pow_dvd_pow 10 hbig) (by decide)
  have mode : Mode 1 p := Or.inr ⟨rfl,typ⟩
  obtain ⟨j,y,hj,hy,path⟩ := exit mode tag div early good
  obtain ⟨z,q,lo,hi⟩ := retained room (C:=C) rfl up path hj hy
  let r := 10^h-1-z
  have phase : r%9=3 ∨ r%9=6 := by
    have ph := tag.path mode q
    have := power h
    unfold Tag at ph
    unfold r C at *
    split at ph <;> omega
  have pos : Clock.pos D h C z = Terminal.row D h 10000 r := by
    have ok : (z:Int) < (D.b^h:Nat) := by
      change (z:Int) < ((10^h:Nat):Int)
      unfold C at *
      omega
    have e := Clock.posEq D C ok
    rw [Nat.succ_mul] at e
    change Clock.pos D h C z = C*D.b^h+r
    have er : r = D.b^h-1-z := rfl
    omega
  have reach := progress fit up q le_rfl
  rw [pos] at reach
  exact (table (r:=r) fit room (by unfold r C at *;omega) (by unfold r C at *;omega)
    phase).imp (D.reachTrans reach) (D.reachTrans reach)

end Classification.Decimal.PairCycle

-- PairLast
/-!
The last block. Either entrance type recovers one of two specified totals.
-/
namespace Classification.Decimal.PairCycle.Sort
open Clock Envelope

variable {h i j k x y u z p : Nat} {w : Int} {f : Nat → Nat}

def Marks (h u : Nat) : Prop :=
  D.Reaches (drift D h 1) u (10^h*10^h-733*10^h-12) ∨
  D.Reaches (drift D h 1) u (10^h*10^h-726*10^h-1)

theorem Marks.prepend {v : Nat} (r : D.Reaches (drift D h 1) u v) (hits : Marks h v) :
    Marks h u := hits.imp (D.reachTrans r) (D.reachTrans r)

private theorem finalRoom (hh : 96≤h) : 20000≤10^h ∧ 9*h+3<10^(h-5) := by
  have large : 100000≤10^h := D.pow_mono (by omega : 5≤h)
  have g : 300*(h-5)+600<10^(h-5) := Reverse.growth D _ (by omega)
  omega

private theorem extendCap (hh : 96≤h) (bound : z≤9*h+3) (lab : Tagged 1 0 k z)
    (t : Track 1 0 k z i x) (early : 5*i≤10^h) : Upper h i x := by
  have := (finalRoom hh).2
  have ti := t.time
  intro j y path time
  exact terminalCap Cell.certified (by omega) (by omega) (by omega) lab
    j y (t.append (fromPath path)) time

private theorem smallPaths (hh : 96≤h) (k z j y : Nat) (small : z≤9*h+3)
    (lab : Tagged 1 0 k z) (t : Track 1 0 k z j y) (early : 5*j≤10^h) : y<10^h := by
  have := (finalRoom hh).1
  exact (extendCap hh small lab t early j y (.refl _ _) (by omega)).1

private theorem phaseSixLast (s : Scale h f) (clockBound : i≤1*10^(h-2))
    (small : x≤9*h+3) (tag : Tag 1 6 i x) : Marks h (pos D h i x) := by
  obtain ⟨m,rfl⟩ : ∃ m, h=m+2 := ⟨h-2,by have := s.big;omega⟩
  have hh := s.big
  have hm : 2≤ m := by omega
  rw [Nat.add_sub_cancel] at clockBound
  obtain ⟨j,y,lo,time,ge,_,p,t,k,z,sm,lab,b⟩ :=
    PairLaunch.returnPath (a:=0) hm (by decide) clockBound small tag (smallPaths hh)
  have room := (finalRoom hh).1
  have ready : Ready 1 6 j y := ⟨by omega,by omega,by omega⟩
  have up := extendCap hh sm lab b time
  exact Marks.prepend t (tail (s.fit (by decide : 1≤3)) room
    (Or.inr rfl) p (by omega) ready up)

private theorem phaseThreeLast (s : Scale h f) (clockBound : i≤1)
    (small : x≤9*h+3) (tag : Tag 1 3 i x) : Marks h (pos D h i x) := by
  have room := (finalRoom s.big).1
  have ready : Ready 1 3 i x := by
    refine ⟨?_,by omega,by omega⟩
    unfold Tag at tag
    split at tag <;> omega
  have lab : Tagged 1 0 i x := by
    obtain ⟨_,g⟩ := ofTag (Or.inl rfl) tag
    unfold Tagged
    split at g <;> omega
  have up := extendCap s.big small lab (.start : Track 1 0 i x i x) (by omega)
  exact tail (s.fit (by decide : 1≤3)) room (Or.inl rfl) tag (by omega) ready up

theorem lastBlock (s : Scale h f) (g : State h f 1 p 0 w)
    (near : (p=3 ∧ (9*10^(h-1):Nat)≤w+10*h+1) ∨ (p=6 ∧ (10^h:Nat)≤w+10*h+1)) :
    Marks h (pos D h 0 w) := by
  have hh := s.big
  have pow : 10^h=100*10^(h-2) := by
    change 10^h=10^2*10^(h-2)
    rw [← Nat.pow_add,show 2+(h-2)=h by omega]
  have room := (finalRoom hh).1
  rcases near with ⟨rfl,large⟩|⟨rfl,large⟩
  · obtain ⟨j,lim,b⟩ := highFinal s g large
    obtain ⟨x,sm,_,state,reach⟩ := b.fresh s g (by omega)
    have tag : Tag 1 6 j x := state.tag.tag (by omega)
    exact Marks.prepend reach (phaseSixLast s lim sm tag)
  obtain ⟨j,lim,b⟩ := highClose s g large
  obtain ⟨x,sm,_,state,reach⟩ := b.fresh s g (by omega)
  have tag : Tag 1 3 j x := state.tag.tag (by omega)
  exact Marks.prepend reach (phaseThreeLast s lim sm tag)

end Classification.Decimal.PairCycle.Sort

-- PairBridge
/-!
Lift the signed rows to the orbit of three. If the last physical row
has a negative height, the local path may already have passed the end
of the block. The prefix argument below is valid on both sides of this
boundary as the next prefix increases the digit sum by one.
-/
namespace Classification.Decimal.PairEndgame
open PairCycle.Sort Clock
open ZeroCycle.Short

variable {h c p b u v t J d : Nat} {f : Nat → Nat} {w z : Int}

theorem addReach (r : D.Reaches d u v) (law : ∀ x≤v, D.s (J+x)=d+D.s x) :
    D.Reaches 0 (J+u) (J+v) := by
  obtain ⟨n,eq⟩ := r
  refine ⟨n,?_⟩
  induction n generalizing u with
  | zero =>
    change u=v at eq
    rw [eq]
    rfl
  | succ n ih =>
    have le := D.iterLower d u (n+1)
    rw [eq] at le
    have step : D.T 0 (J+u)=J+D.T d u := by
      unfold Radix.T Radix.F
      rw [law u le]
      omega
    rw [Radix.iter,step]
    exact ih eq

theorem doublePrefix (r : D.Reaches d u v) (bound : v<2*10^h)
    (first : D.s b=d) (second : D.s (b+1)=d+1) :
    D.Reaches 0 (b*10^h+u) (b*10^h+v) := by
  apply addReach r
  intro x hx
  by_cases early : x<10^h
  · rw [show D.s (b*10^h+x)=D.s b+D.s x from D.prefixSum b h _ early,first]
  let y := x-10^h
  have small : y<10^h := by unfold y;omega
  have pair : b*10^h+x=(b+1)*10^h+y := by rw [Nat.succ_mul];unfold y;omega
  have one : D.s x=1+D.s y := by
    have e : x=1*10^h+y := by unfold y;omega
    calc
      D.s x = D.s (1*10^h+y) := congrArg D.s e
      _ = D.s 1+D.s y := D.prefixSum 1 h y small
      _ = 1+D.s y := by rw [D.small 1 (by decide)]
  rw [pair,show D.s ((b+1)*10^h+y)=D.s (b+1)+D.s y from D.prefixSum (b+1) h _ small,
    second,one,Nat.add_assoc]

theorem nextBlock (s : Scale h f) (g : State h f c p 0 z)
    (r : Walk h (c+1) 0 w (10^h) z)
    (first : D.s b=drift D h (c+1)) (second : D.s (b+1)=drift D h (c+1)+1) :
    D.Reaches 0 (b*10^(h+h)+pos D h 0 w) ((b+1)*10^(h+h)+pos D h 0 z) := by
  have top := g.top
  have low := g.floor
  have hi := s.high (10^h-1-0)
  have hh := s.big
  have fit := s.fit (by decide : 3≤3)
  have left : (pos D h 0 z:Int)=((10^h:Nat):Int)-1-z := by
    have e : (pos D h 0 z:Int)=(((0+1)*10^h:Nat):Int)-1-z := posEq D 0 top
    simpa only [zero_add,one_mul] using e
  have right : (pos D h (10^h) z:Int)=(((10^h+1)*10^h:Nat):Int)-1-z := posEq D _ top
  rw [Nat.succ_mul] at right
  have atEnd : pos D h (10^h) z=10^(h+h)+pos D h 0 z := by
    rw [Nat.pow_add];omega
  have room : pos D h (10^h) z<2*10^(h+h) := by
    have grow : 300*h+600<10^h := Reverse.growth D _ (by omega)
    have big := Nat.mul_le_mul_right (10^h) (by omega : 2≤10^h)
    rw [Nat.pow_add];omega
  rw [Nat.succ_mul,Nat.add_assoc,← atEnd]
  exact doublePrefix r room first second

theorem twoPhases (r : D.Reaches 0 3 u) : u%9=3 ∨ u%9=6 := by
  obtain ⟨n,rfl⟩ := r
  have general : ∀ n x : Nat, x%9=3 ∨ x%9=6 →
      Radix.iter (D.T 0) n x%9=3 ∨ Radix.iter (D.T 0) n x%9=6 := by
    intro n
    induction n with
    | zero => intro x p;exact p
    | succ n ih =>
      intro x p
      rw [Radix.iter]
      apply ih
      have := residue x
      unfold Radix.T Radix.F
      omega
  exact general n 3 (by decide)

theorem coeffs (size : 9*t+9*h+1=10^h) (large : 5≤10^t-1) (i : Nat) (small : i≤4) :
    D.s (10^t-1-i)+9*h+(1+i)=10^h := by
  have comp : D.s (10^t-1-i)+D.s i=9*t := D.complement t i (by change i<10^t;omega)
  rw [D.small i (by change i<10;omega)] at comp
  omega

theorem intoLast (s : Scale h f) (size : 9*t+9*h+1=10^h) (large : 5≤10^t-1) :
    ∃ u, D.Reaches 0 3 ((10^t-1)*10^(h+h)+u) ∧ Marks h u := by
  let M := 10^t-1
  let A := M-2
  let B := 10^(h+h)
  let J := A*B
  have hh := s.big
  have enough : 3≤J :=
    Nat.le_trans (show 3≤A by unfold A M;omega) (Nat.le_mul_of_pos_right _ (D.pow_pos (h+h)))
  have top : J<10^(t+(h+h)) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right (by unfold A M;omega : A<10^t) (D.pow_pos _)
  have bound : ∀ i<J, D.s i+0≤10^h+9*h+7+1 := by
    intro i hi
    have digits : D.s i≤9*(t+(h+h)) := D.lowDigits _ _ (Nat.lt_trans hi top)
    omega
  obtain ⟨u,hu,orbit⟩ := D.entry (d:=0) (Or.inr (by decide : 0<3)) enough bound
  have c2 := coeffs size large 2 (by decide)
  have c1 := coeffs size large 1 (by decide)
  have c0 := coeffs size large 0 (by decide)
  change 5≤M at large
  change D.s A+9*h+3=10^h at c2
  change D.s (M-1)+9*h+2=10^h at c1
  change D.s M+9*h+1=10^h at c0
  have first : D.s A=drift D h 3 := by change _=10^h-9*h-3;omega
  have second : D.s (M-1)=drift D h 2 := by change _=10^h-9*h-2;omega
  have dJ : D.s J=D.s A := by
    have e : D.s (A*10^(h+h)+0)=D.s A+D.s 0 := D.prefixSum _ _ _ (D.pow_pos _)
    rw [D.s_zero,Nat.add_zero,Nat.add_zero] at e
    exact e
  have lab : (u+drift D h 3)%9=3 ∨ (u+drift D h 3)%9=6 := by
    have r := twoPhases orbit
    have a := residue J
    rw [dJ,first] at a
    omega
  obtain ⟨p,st⟩ := entry s (by decide : 3≤3) hu lab
  have begin : pos D h 0 (((10^h:Nat):Int)-1-(u:Int))=u := by
    have e : (pos D h 0 (((10^h:Nat):Int)-1-(u:Int)):Int)=
        (((0+1)*10^h:Nat):Int)-1-(((10^h:Nat):Int)-1-(u:Int)) := posEq D 0 st.top
    simp only [zero_add,one_mul] at e
    omega
  obtain ⟨q,z,a,v,state2,walk2,state1,walk1,near⟩ := threeTwo s st
  have n2 : D.s (A+1)=drift D h 3+1 := by
    rw [show A+1=M-1 by unfold A;omega];omega
  have n1 : D.s (M-1+1)=drift D h 2+1 := by
    rw [show M-1+1=M by omega];omega
  have t2 := nextBlock s state2 walk2 first n2
  have t1 := nextBlock s state1 walk1 second n1
  rw [begin,show A+1=M-1 by unfold A;omega] at t2
  rw [show M-1+1=M by omega] at t1
  exact ⟨_,D.reachTrans (D.reachTrans orbit t2) t1,lastBlock s state1 near⟩

end Classification.Decimal.PairEndgame

-- PairTerminal
/-!
# The terminal carry for OEIS A084229

The two suffixes 1120 and 1135 meet at 1423. The common suffix path
to 100000 is certified once, independently of both decimal exponents.
-/
namespace Classification.Decimal.PairEndgame

variable {a h n u x z : Nat}

private def rise (goal : Nat) : Nat → Nat → Bool
  | 0,x => decide (x=goal)
  | n+1,x => decide (x < 100000) && rise goal n (x+dig x+2)

private def fall (goal : Nat) : Nat → Nat → Bool
  | 0,x => decide (x=goal)
  | n+1,x =>
    let v := x+dig x
    decide (x < 100000) && decide (dig n ≤ v) && fall goal n (v-dig n)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem landings : fall 1120 732 709 = true ∧ fall 1135 725 720 = true ∧
    rise 1423 21 1120 = true ∧ rise 1423 20 1135 = true ∧ rise 100000 4082 1423 = true := by
  decide +kernel

private theorem rise_ok (q : rise z n x = true) : D.Reaches 2 x z := by
  induction n generalizing x with
  | zero =>
    rw [rise,decide_eq_true_eq] at q
    subst x;exact D.reachRefl _ _
  | succ n ih =>
    rw [rise,Bool.and_eq_true,decide_eq_true_eq] at q
    have edge : D.T 2 x = x+dig x+2 := by
      change x+D.s x+2=_
      rw [digEq _ q.1]
    exact D.reachTrans ⟨1,edge⟩ (ih q.2)

private theorem fall_ok (ha : 6 ≤ a) (sep : a < h) (early : n < 100000)
    (q : fall z n x = true) (small : z < 100000) (r : D.Reaches 2 z 100000) :
    Terminal.Tail D h 1 1 (10^a+10^5) n (10^a+x) := by
  have big : 1000000 ≤ 10^a := D.pow_mono ha
  have high : 10*10^a ≤ 10^h := by
    rw [← Nat.pow_succ']
    exact D.pow_mono sep
  induction n generalizing x with
  | zero =>
    rw [fall,decide_eq_true_eq] at q
    subst x
    rw [Terminal.Tail]
    refine ⟨by change _ < 10^h;omega,?_,?_⟩
    · have d : D.s 1 = 1 := D.small 1 (by decide)
      have rr : D.Reaches (1+D.s 1) z 100000 := by rw [d];exact r
      have g := D.prefixReach (L:=a) rr (by change 100000 < 10^a;omega)
      rw [Nat.one_mul] at g
      exact g
    have hi : 10^h ≤ 10^(h+h) := D.pow_mono (by omega : h ≤ h+h)
    change 10^a+10^5 < 10^(h+h)
    omega
  | succ n ih =>
    rw [fall] at q
    simp only [Bool.and_eq_true,decide_eq_true_eq] at q
    obtain ⟨⟨low,pay⟩,rest⟩ := q
    rw [Terminal.Tail]
    refine ⟨by change _ < 10^h;omega,_,?_,ih (by omega) rest⟩
    have d := PairLaunch.pref (Nat.dvd_refl (10^a)) (show x < 10^a by omega)
    rw [show D.s (10^a) = 1 from D.powSum _,digEq _ low] at d
    rw [digEq n (by omega)]
    omega

private theorem mark_eq (h t w : Nat) :
    Terminal.mark D h t w = 10^h*10^h-t*10^h-(w+1) := by
  change (10^h-t)*10^h-1-w = _
  rw [Nat.sub_mul]
  omega

theorem close (_hh : 96 ≤ h) (ha : 6 ≤ a) (sep : a < h) (eq : 9*h=10^a+737)
    (marks : PairCycle.Sort.Marks h u) :
    Gate.Chain D h 1 1 1 u (10^a+10^5) := by
  have large : 1000000 ≤ 10^a := D.pow_mono ha
  have high : 10*10^a ≤ 10^h := by
    rw [← Nat.pow_succ']
    exact D.pow_mono sep
  have fit : D.D*h+1 ≤ D.b^h := by change 9*h+1 ≤ 10^h;omega
  obtain ⟨f,g,s,t,r⟩ := landings
  have shared := rise_ok r
  rcases marks with hit | hit
  · have rest := fall_ok ha sep (by decide : 732 < 100000) f (by decide)
      (D.reachTrans (rise_ok s) shared)
    refine Terminal.fromMark D (t:=733) (w:=11) fit
      (by change 733 < 10^h;omega) (by decide) (by change 11 < 10^h;omega) ?_ ?_ rest
    · change 10^a+709+1+1+11+D.s 11+D.s 733=9*h
      rw [digEq 11 (by decide),digEq 733 (by decide)]
      unfold dig
      omega
    rw [mark_eq]
    exact hit
  have rest := fall_ok ha sep (by decide : 725 < 100000) g (by decide)
    (D.reachTrans (rise_ok t) shared)
  refine Terminal.fromMark D (t:=726) (w:=0) fit
    (by change 726 < 10^h;omega) (by decide) (by change 0 < 10^h;omega) ?_ ?_ rest
  · change 10^a+720+1+1+0+D.s 0+D.s 726=9*h
    rw [D.s_zero,digEq 726 (by decide)]
    unfold dig
    omega
  rw [mark_eq]
  exact hit

end Classification.Decimal.PairEndgame

-- PairAnswer
namespace Classification.Decimal.PairEndgame
open PairCycle.Sort

/-- For each sufficiently large exponent a, the orbit of 3 contains
    a number with 1s at positions n, a, 5 and zeroes everywhere else. -/
theorem threePositions :
    ∃ A : Nat, ∀ a : Nat, A≤a → ∃ n : Nat, a<n ∧
      D.Reaches 0 3 (10^n+(10^a+10^5)) ∧ D.s (10^n+(10^a+10^5))=3 := by
  obtain ⟨L,sc⟩ := scales
  refine ⟨L+96,?_⟩
  intro a high
  have ha : 6≤a := by omega
  let h := (10^a+737)/9
  have height : 9*h=10^a+737 := by unfold h;have := power a;omega
  have ga : 300*a+600<10^a := Reverse.growth D _ (by omega)
  have sep : a<h := by omega
  obtain ⟨f,s⟩ := sc h (by omega)
  have hh := s.big
  have gh : 300*h+600<10^h := Reverse.growth D _ (by omega)
  let t := (10^h-9*h-1)/9
  have size : 9*t+9*h+1=10^h := by unfold t;have := power h;omega
  have big : 10≤10^t := D.pow_mono (by omega : 1≤t)
  have large : 5≤10^t-1 := by omega
  obtain ⟨u,enter,hits⟩ := intoLast s size large
  have finalPath := close hh ha sep height hits
  have post : 0+D.s (10^t-1+1)=1 := by
    rw [show 10^t-1+1=10^t by omega,zero_add]
    exact D.powSum t
  have coeff : ∀ i≤4, 0+D.s (10^t-1-i)+D.D*h+(1+i)=D.b^h := by
    intro i hi
    rw [zero_add]
    exact coeffs size large i hi
  have last := Gate.chainLift D large post coeff (by decide : 1≤4) finalPath
  rw [show 10^t-1+1-1=10^t-1 by omega,show 10^t-1+1=10^t by omega] at last
  let n := t+(h+h)
  have eq : 10^t*D.b^(h+h)=10^n := (Nat.pow_add 10 t (h+h)).symm
  rw [eq] at last
  have gap : 10^a+10^5<10^h := by
    have := D.double sep
    have smaller : 10^5≤10^a := D.pow_mono (by omega : 5≤a)
    change 2*10^a<10^h at this
    omega
  have gap2 : 10^a+10^5<10^n := Nat.lt_of_lt_of_le gap (D.pow_mono (by unfold n;omega : h≤n))
  refine ⟨n,by unfold n;omega,D.reachTrans enter last,?_⟩
  have single : D.s 1=1 := D.small 1 (by decide)
  have sum (m x : Nat) (hx : x<10^m) : D.s (10^m+x)=1+D.s x := by
    have e : D.s (1*10^m+x)=D.s 1+D.s x := D.prefixSum 1 m x hx
    rw [Nat.one_mul,single] at e
    exact e
  rw [sum n _ gap2,sum a (10^5) (D.powStrict (by omega : 5<a)),show D.s (10^5)=1 from D.powSum 5]

theorem unboundedVisits : ∀ N : Nat, ∃ x : Nat, N≤x ∧ D.Reaches 0 3 x ∧ D.s x=3 := by
  obtain ⟨A,hit⟩ := threePositions
  intro N
  obtain ⟨n,lt,reach,s⟩ := hit (A+N) (by omega)
  have grow : n<10^n := D.grows n
  have atLeast : N≤10^n := Nat.le_trans (Nat.le_add_left N A) (Nat.le_trans (Nat.le_of_lt lt) (Nat.le_of_lt grow))
  exact ⟨_,Nat.le_trans atLeast (Nat.le_add_right _ _),reach,s⟩

end Classification.Decimal.PairEndgame

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a084229.main) :=
  Classification.Decimal.PairEndgame.disprove Classification.Decimal.PairEndgame.unboundedVisits
