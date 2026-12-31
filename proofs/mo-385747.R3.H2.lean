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

/- 十进制数位和与迭代。参数 d 表示固定前缀贡献的数位和。 -/

namespace Classification

def digits (b n : Nat) : Nat :=
  if _h : 2 ≤ b ∧ 0 < n then digits b (n/b) + n%b else 0
decreasing_by exact Nat.div_lt_self _h.2 _h.1

def step (b d x : Nat) := x+digits b x+d

def term (b d x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => step b d (term b d x n)

def Permitted (d x : Nat) := 0 < d ∨ 0 < x
def Meet (b d x y : Nat) := ∃ i j, term b d x i = term b d y j

end Classification

namespace Classification

set_option maxHeartbeats 2400000 in
theorem digits_zero (b : Nat) : digits b 0 = 0 := by rw [digits,dif_neg (by omega)]

set_option maxHeartbeats 2400000 in
theorem digits_eq {b : Nat} (hb : 2 ≤ b) (x : Nat) :
    digits b x = digits b (x/b)+x%b := by
  by_cases e : x = 0
  · simp [e,digits_zero]
  rw [digits,dif_pos (by omega)]

set_option maxHeartbeats 2400000 in
theorem digits_unique {b : Nat} (hb : 2 ≤ b) {s : Nat → Nat}
    (zero : s 0 = 0) (div : ∀ x, s x = s (x/b)+x%b) : digits b = s := by
  funext x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : x = 0
    · rw [e,digits_zero,zero]
    rw [digits_eq hb,ih (x/b) (Nat.div_lt_self (by omega) hb),← div]

set_option maxHeartbeats 2400000 in
theorem term_eq {b : Nat} (hb : 2 ≤ b) {s : Nat → Nat} {d : Nat}
    (zero : s 0 = 0) (div : ∀ x, s x = s (x/b)+x%b)
    {f : Nat → Nat} (fn : ∀ x, f x = x+s x+d)
    {it : Nat → Nat → Nat} (ini : ∀ x, it 0 x = x)
    (next : ∀ n x, it (n+1) x = f (it n x)) (x n : Nat) :
    term b d x n = it n x := by
  induction n with
  | zero => exact (ini x).symm
  | succ n ih => rw [term,step,ih,next,fn,digits_unique hb zero div]

set_option maxHeartbeats 2400000 in
theorem digits_mod {b : Nat} (hb : 2 ≤ b) (x : Nat) : digits b x%(b-1) = x%(b-1) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : x = 0
    · simp [e,digits_zero]
    rw [digits_eq hb,← Nat.mod_add_mod,ih _ (Nat.div_lt_self (by omega) hb),Nat.mod_add_mod]
    have h : x = (b-1)*(x/b)+(x/b+x%b) := by
      have := Nat.div_add_mod x b
      rw [← Nat.add_assoc,← Nat.succ_mul,show (b-1).succ = b by omega]
      exact this.symm
    conv => rhs; arg 1; rw [h]
    rw [Nat.add_mod ((b-1)*(x/b)),Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod]

set_option maxHeartbeats 2400000 in
theorem shifted {b : Nat} (hb : 2 ≤ b) (d x n : Nat) :
    (term b d x n+d)%(b-1) = (2^n*(x+d))%(b-1) := by
  induction n with
  | zero => simp [term]
  | succ n ih =>
    rw [term,step,Nat.pow_succ,Nat.mul_comm (2^n),Nat.mul_assoc,← Nat.mul_mod_mod,← ih,Nat.mul_mod_mod]
    let y := term b d x n
    have e : (y+digits b y)%(b-1) = (y+y)%(b-1) := by
      rw [← Nat.add_mod_mod,digits_mod hb,Nat.add_mod_mod]
    rw [show 2*(term b d x n+d) = y+y+d+d by unfold y;omega,
      Nat.add_assoc _ d d,Nat.add_assoc (y+y) d d,← Nat.mod_add_mod,e,Nat.mod_add_mod]

end Classification

/- 将递归定义的数位和与 Nat.digits 对齐，保留两条轨道各自的迭代次数。 -/

namespace Classification

theorem omaTerm (x i : ℕ) : term 10 0 x i = OMA.S_mo_385747.f^[i] x := by
  apply term_eq (s := fun n => (Nat.digits 10 n).sum) (by decide)
    (by simp) _ (f := OMA.S_mo_385747.f) (fun _ => rfl)
    (it := fun n => OMA.S_mo_385747.f^[n]) (fun _ => rfl)
    (fun n z => Function.iterate_succ_apply' _ n z)
  intro n
  by_cases hn : n = 0
  · simp [hn]
  rw [Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 10) (Nat.pos_of_ne_zero hn),
      List.sum_cons, Nat.add_comm]

theorem omaGcd (x : ℕ) : Nat.gcd x 9 ∈ ({1,3,9} : Finset ℕ) := by
  have h : ∀ z : Fin 9, Nat.gcd 9 z.val ∈ ({1,3,9} : Finset ℕ) := by decide
  rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
  exact h ⟨x % 9, Nat.mod_lt _ (by decide)⟩

end Classification

/- 模 9 为零的情形。只保留 D = 9 的有限验证。任意大尺度的相遇由 driftCover 给出。 -/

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

def EqD (x y : Int) := ∃ n : Int, x = y+(R.D:Int)*n

variable {R}
set_option maxHeartbeats 2400000 in
theorem EqD.refl (x : Int) : R.EqD x x := ⟨0,by simp⟩
set_option maxHeartbeats 2400000 in
theorem EqD.symm {x y : Int} (h : R.EqD x y) : R.EqD y x := by
  obtain ⟨n,rfl⟩ := h
  exact ⟨-n,by rw [Int.mul_neg];omega⟩
set_option maxHeartbeats 2400000 in
theorem EqD.trans {x y z : Int} (a : R.EqD x y) (c : R.EqD y z) : R.EqD x z := by
  obtain ⟨n,rfl⟩ := a
  obtain ⟨m,rfl⟩ := c
  exact ⟨m+n,by rw [Int.mul_add];omega⟩
set_option maxHeartbeats 2400000 in
theorem EqD.add {x y z w : Int} (a : R.EqD x y) (c : R.EqD z w) :
    R.EqD (x+z) (y+w) := by
  obtain ⟨n,rfl⟩ := a
  obtain ⟨m,rfl⟩ := c
  exact ⟨n+m,by rw [Int.mul_add];omega⟩
set_option maxHeartbeats 2400000 in
theorem EqD.sub {x y z w : Int} (a : R.EqD x y) (c : R.EqD z w) :
    R.EqD (x-z) (y-w) := by
  obtain ⟨n,rfl⟩ := a
  obtain ⟨m,rfl⟩ := c
  exact ⟨n-m,by rw [Int.mul_sub];omega⟩

set_option maxHeartbeats 2400000 in
theorem EqD.step {x y : Int} (a : R.EqD x y) (l : y < x) : y+(R.D:Int) ≤ x := by
  obtain ⟨n,rfl⟩ := a
  have p : 0 < (R.D:Int) := by have := R.dPos;omega
  have hn : 1 ≤ n := by
    by_cases h : n ≤ 0
    · have := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt p);rw [Int.mul_zero] at this;omega
    omega
  have := Int.mul_le_mul_of_nonneg_left hn (Int.le_of_lt p)
  rw [Int.mul_one] at this
  omega

set_option maxHeartbeats 2400000 in
theorem EqD.small {x y : Int} (a : R.EqD x y) (l : 0 ≤ x) (u : x < R.D)
    (l' : 0 ≤ y) (u' : y < R.D) : x = y := by
  by_cases h : y < x
  · have := a.step h;omega
  by_cases g : x < y
  · have := a.symm.step g;omega
  omega

variable (R)

set_option maxHeartbeats 2400000 in
theorem digitPhase (x : Nat) : R.EqD x (R.s x) := by
  obtain ⟨j,e⟩ := R.congrS x
  exact ⟨j,by omega⟩

set_option maxHeartbeats 2400000 in
theorem powPhase (m : Nat) : R.EqD (R.b^m:Nat) 1 := by
  have := R.digitPhase (R.b^m)
  rw [R.powSum] at this
  exact this

set_option maxHeartbeats 2400000 in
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
    have d : ((R.D*n.toNat:Nat):Int) = (R.D:Int)*n := by rw [Int.natCast_mul,hn]
    omega
  rw [z] at h ⊢
  exact R.monotoneMany _ _ h

end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

def k₀ := if R.D = 5 then 5 else 6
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

set_option maxHeartbeats 2400000 in
theorem runSplit (K e a n m : Nat) (y : Int) :
    R.run K e a (n+m) y = R.run K e a n (R.run K e (a+n) m y) := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc,run,ih,run,Nat.add_assoc]

set_option maxHeartbeats 2400000 in
theorem traceRun {K e T : Nat} {y : Nat → Int} (h : R.Trace K e T y)
    (a n : Nat) (hn : a+n ≤ T) : y a = R.run K e a n (y (a+n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,← Nat.add_assoc,h (a+n) (by omega) |>.symm]
    exact ih (by omega)

set_option maxHeartbeats 2400000 in
theorem sDiff (x : Nat) : ∃ m : Int, (R.s x:Int) = x+R.D*m := by
  obtain ⟨m,h⟩ := (R.digitPhase x).symm
  exact ⟨m,h⟩

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
theorem phaseStep {K e t : Nat} {x : Int} (hp : R.EqD ((K:Int)+1) e)
    (h : R.EqD x ((t+1:Nat)-2:Int)) : R.EqD (R.update K e t x) ((t:Int)-2) := by
  obtain ⟨n,l⟩ := R.updatePhase hp t x
  obtain ⟨m,q⟩ := h
  exact ⟨n+(m+m),by rw [Int.mul_add,Int.mul_add];omega⟩

set_option maxHeartbeats 2400000 in
theorem alignedTrace {K e T : Nat} {y : Nat → Int} (h : R.Trace K e T y)
    (hp : R.EqD ((K:Int)+1) e) (init : R.EqD (y T) ((T:Int)-2)) (t : Nat) (ht : t+R.startup ≤ T) :
    R.EqD (y t) ((t:Int)-2) := by
  have aux (n i : Nat) (hi : i+n = T) : R.EqD (y i) ((i:Int)-2) := by
    induction n generalizing i with
    | zero => rwa [show i = T by omega]
    | succ n ih => rw [h i (by omega)];exact R.phaseStep hp (ih (i+1) (by omega))
  exact aux (T-t) t (by omega)

set_option maxHeartbeats 2400000 in
theorem k₀_bounds : 5 ≤ R.k₀ ∧ R.k₀ ≤ 6 ∧ R.k₀ ≤ R.D ∧ R.D ≤ 4*R.k₀ := by
  have := R.low
  have := R.maxD
  unfold k₀;split <;> omega

set_option maxHeartbeats 2400000 in
theorem param_eq {k : Nat} (h : 0 < k) : R.param k+1 = R.D*k := by
  have := Nat.mul_pos R.dPos h
  unfold param
  omega

set_option maxHeartbeats 2400000 in
theorem paramPhase {k : Nat} (h : 0 < k) : R.EqD ((R.param k:Int)+1) 0 :=
  ⟨k,by have := R.param_eq h;omega⟩

end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

def M := R.b^2
def B := R.b^3

set_option maxHeartbeats 2400000 in
theorem square : R.M = R.D*R.D + 2*R.D+1 := by
  unfold M
  rw [Nat.pow_two,R.base]
  ring

set_option maxHeartbeats 2400000 in
theorem squareLarge : 7*R.D+1 ≤ R.M := by
  have := Nat.mul_le_mul_left R.D R.low
  rw [R.square]
  omega

def H := 28*R.D
def floor := R.H
def p₀ := if R.D = 5 then 6 else 9
def cutoff := if R.D = 5 then 40 else R.M+2*R.b
def Δ := if R.D = 5 then 930 else (R.D*(R.p₀-1)+1)*(R.M+2*R.b)
def P := R.b^R.p₀

set_option maxHeartbeats 2400000 in
theorem Bmul : R.B = R.b*R.M := by rw [B,M,Nat.pow_succ,Nat.mul_comm]
set_option maxHeartbeats 2400000 in
theorem Blarge : 6*R.M ≤ R.B := by rw [R.Bmul];exact Nat.mul_le_mul_right _ R.large
set_option maxHeartbeats 2400000 in
theorem Lmul : R.b^4 = R.b*R.B := by rw [B,Nat.pow_succ,Nat.mul_comm]
set_option maxHeartbeats 2400000 in
theorem Llarge : 6*R.B ≤ R.b^4 := by rw [R.Lmul];exact Nat.mul_le_mul_right _ R.large
set_option maxHeartbeats 2400000 in
theorem Bphase : R.EqD R.B 1 := R.powPhase 3

set_option maxHeartbeats 2400000 in
theorem Hbounds : R.D*28 ≤ R.H ∧ R.H+2*R.D < R.B := by
  have := R.Blarge
  have := R.squareLarge
  unfold H;omega
end ZeroCycle.Short.Radix

namespace ZeroCycle.Short

def ds (b x : Nat) := x%b+x/b%b+x/b/b%b+x/b/b/b
def fx (b x : Nat) := x+ds b x

namespace Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
theorem ds_eq (x : Nat) (h : x < R.b^4) : ds R.b x = R.s x := by
  have t : x/R.b/R.b/R.b < R.b := by
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,← Nat.mul_assoc]
    apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos (Nat.mul_pos R.pos R.pos) R.pos)).mpr
    rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_two] at h
    rwa [Nat.mul_comm R.b]
  rw [R.s_div x,R.s_div (x/R.b),R.s_div (x/R.b/R.b),R.small _ t]
  unfold ds
  omega

set_option maxHeartbeats 2400000 in
theorem fx_eq (x : Nat) (h : x < R.b^4) : fx R.b x = R.F x := by unfold fx F;rw [R.ds_eq _ h]

set_option maxHeartbeats 2400000 in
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
set_option maxHeartbeats 2400000 in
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
  have a : (x:Int) ≤ (y:Int)-(n%R.D:Nat) := by
    by_cases z : (y:Int)-(n%R.D:Nat) < x
    · have := w.step z;omega
    omega
  change x ≤ y-n%R.D ∧ R.EqD x (y-n%R.D:Nat)
  exact ⟨by omega,by rwa [show ((y-n%R.D:Nat):Int) = (y:Int)-(n%R.D:Nat) by omega]⟩

set_option maxHeartbeats 2400000 in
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
    by_cases q : m ≥ 4
    · have := Int.mul_le_mul_of_nonneg_left q (by omega : 0 ≤ (R.D:Int))
      omega
    by_cases l : m ≤ 0
    · have := Int.mul_le_mul_of_nonneg_left l (by omega : 0 ≤ (R.D:Int))
      rw [Int.mul_zero] at this;omega
    rcases (show m = 1 ∨ m = 2 ∨ m = 3 by omega) with a|a|a <;> rw [a] at z <;> omega
  rcases e with rfl|e|e|e|e
  · omega
  · rw [e];omega
  · rw [e];omega
  · rw [e];omega
  unfold F;omega

set_option maxHeartbeats 2400000 in
theorem upper_ok {x y t : Nat} (p : R.EqD x t) (u : x ≤ y) (h : y < R.b^4) :
    R.F x ≤ upper R.D R.b y t := by
  obtain ⟨l,w⟩ := R.round _ _ _ u p
  exact R.boundF_ok w l (by unfold top;omega)

end Radix
end ZeroCycle.Short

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

def length (d : Nat) := if d = 5 then 40 else (d+1)^2+2*(d+1)
def entry (d : Nat) := d*(if d = 5 then 6 else 9)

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

set_option maxHeartbeats 2400000 in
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

namespace ZeroCycle.Short
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem f9 : fcheck 9 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem r9 : rcheck 9 = true := by decide +kernel
end ZeroCycle.Short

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

set_option maxHeartbeats 2400000 in
theorem size : R.H < R.B ∧ R.B+1 ≤ R.ceiling ∧ R.ceiling ≤ 2*R.B ∧ 2*R.B < R.b^4 ∧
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

set_option maxHeartbeats 2400000 in
theorem compare {e c l t H U a X Y : Nat} {v : Nat → Nat} {lag : Bool}
    (tr : R.Part e c l t v) (le : l ≤ t) (endp : t ≤ R.B)
    (start : a ≤ l) (init : v l ≤ H) (low : H ≤ X) (he : e ≤ 1)
    (strict : lag = true → ∀ i, l ≤ i → i < t → v i+R.D ≤ i)
    (sm : U ≤ 2*R.B)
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
      rw [show (i:Int)+c+1-e = ((i+c+1-e:Nat):Int) by omega] at a
      have z := R.upper_ok a hx sy
      change v (i+1) ≤ f (i+1)
      rw [w i (by omega) (by omega)]
      dsimp only [fstep]
      rw [← R.base,R.ds_eq i (by have := R.size;omega)]
      unfold y at z
      omega
  have := aux t le (by omega)
  exact ⟨by have := r t (by omega) (by omega);omega,by intro h;subst t;omega⟩

set_option maxHeartbeats 2400000 in
theorem Part.shift {R : Radix} {e c l t j : Nat} {v : Nat → Nat}
    (tr : R.Part e (c+j) l t v) : R.Part e c (l+j) (t+j) (fun i => v (i-j)) := by
  constructor
  · intro i hi hu
    have p := tr.phase (i-j) (by omega) (by omega)
    rw [show ((i-j:Nat):Int)+(c+j:Nat)+1-e = (i:Int)+c+1-e by omega] at p
    exact p
  intro i hi hu
  have w := tr.step (i-j) (by omega) (by omega)
  have s := R.addSmall (i-j) j
  rw [Nat.sub_add_cancel (by omega)] at s
  rw [show i+1-j = i-j+1 by omega]
  omega

end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
theorem checked : fcheck R.D = true ∧ rcheck R.D = true := by
  rw [R.decimal]
  exact ⟨f9,r9⟩

structure Inputs : Prop where
  start : Walk (fstep R.D R.H 0 0 false) R.ceiling 0 R.B R.H (R.B+1)
  lag : Walk (fstep R.D R.H 1 0 true) R.ceiling 0 R.B R.H R.H
  late : Walk (fstep R.D (R.D*R.p₀) 1 0 false) R.ceiling R.cutoff R.B (R.D*R.p₀) R.H
  mid : Walk (middle R.D) R.ceiling 0 R.B (R.B+1) (R.B+1)
  end0 : Walk (fstep R.D R.H 0 R.D false) (2*R.B) 0 R.B R.ceiling R.H
  end1 : Walk (fstep R.D R.H 0 (R.D-1) false) (2*R.B) 0 R.B R.ceiling R.H

set_option maxHeartbeats 2400000 in
theorem inputs : R.Inputs := by
  have t := (R.checked).1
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

set_option maxHeartbeats 2400000 in
theorem middleWord {l t : Nat} {v : Nat → Nat}
    (tr : R.Part 0 1 l t v) (le : l ≤ t) (endp : t ≤ R.B)
    (init : v l ≤ R.H ∨ l ≤ R.D ∧ v l ≤ R.B+1) :
    v t ≤ R.ceiling ∧ (t = R.B → v t ≤ R.B+1) := by
  obtain ⟨f,p,q,r,w⟩ := R.inputs.mid
  have h := R.size
  have aux (i : Nat) (hi : l ≤ i) (hu : i ≤ t) : v i ≤ f i := by
    induction hi with
    | refl =>
      by_cases z : l = 0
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
      rw [show (i:Int)+(1:Nat)+1-(0:Nat) = ((i+1+1-0:Nat):Int) by omega] at a
      have z := R.upper_ok a (ih (by omega)) (by omega)
      change v (i+1) ≤ f (i+1)
      rw [w i (by omega) (by omega)]
      dsimp only [middle,fstep]
      rw [if_neg (by decide : ¬false = true),← R.base,R.ds_eq i (by omega)]
      omega
  have := aux t le (by omega)
  exact ⟨by have := r t (by omega) (by omega);omega,by intro e;subst t;omega⟩
end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
theorem partMiddle {l t j : Nat} {v : Nat → Nat} (hj : j ≤ R.D)
    (tr : R.Part 0 (1+j) l t v) (le : l ≤ t) (endp : t ≤ R.B)
    (init : v l ≤ R.H ∨ l = 0 ∧ v l ≤ R.B+1) :
    v t ≤ R.ceiling ∧ (t = R.B → v t ≤ R.B+1) := by
  have h := R.size
  have small (i : Nat) (hi : l ≤ i) (hu : i ≤ t) (short : i+j ≤ R.B) :
      v i ≤ R.ceiling ∧ (i+j = R.B → v i ≤ R.B+1) := by
    have w := R.middleWord (l:=l+j) (t:=i+j) (v:=fun u => v (u-j))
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
      change v (i+1) ≤ _
      by_cases win : R.B = i+1+j
      · exact (small (i+1) (by omega) u (by omega)).2 win.symm
      have p : v i ≤ R.B+1 := by
        exact ih (by omega) (by omega)
      have r := tr.step i hi u
      have c := R.complement 3 i (by change i < R.B;omega)
      change R.s (R.B-1-i)+_ = _ at c
      have := R.s_self (R.B-1-i)
      have m : R.s (v i) ≤ 3*R.D := by
        by_cases low : v i < R.B
        · have := R.lowDigits 3 _ low;omega
        have := R.Blarge
        have := R.squareLarge
        have z := R.prefixSum 1 3 (v i-R.B) (by change _ < R.B;omega)
        change R.s (1*R.B+_) = _ at z
        rw [Nat.one_mul,Nat.add_sub_of_le (by omega),R.small 1 R.nontriv] at z
        have := R.s_self (v i-R.B)
        have := R.low
        omega
      unfold F at r
      omega
  exact aux _ le (by omega) (by omega)

set_option maxHeartbeats 2400000 in
theorem partBlock {q e l t : Nat} {v : Nat → Nat} (he : e ≤ 1)
    (hq : e ≤ q) (high : q ≤ R.D)
    (tr : R.Part 0 (q-e) l t v) (le : l ≤ t) (endp : t ≤ R.B)
    (init : v l ≤ R.H ∨ l = 0 ∧ e < q ∧ v l ≤ R.B+1) :
    v t ≤ 2*R.B ∧ (t = R.B → v t ≤ R.B+1 ∧ (q = R.D → v t ≤ R.H)) := by
  have := R.size
  have d := R.low
  by_cases last : q = R.D
  · have h : Walk (fstep R.D R.H 0 (q-e) false) (2*R.B) 0 R.B R.ceiling R.H := by
      rcases (show e = 0 ∨ e = 1 by omega) with a|a
      · rw [last,a,Nat.sub_zero];exact R.inputs.end0
      rw [last,a];exact R.inputs.end1
    by_cases fresh : v l ≤ R.H
    · have := R.compare tr le endp (by omega) fresh (by omega) (by omega)
        (by simp) (by omega) h
      omega
    have z : l = 0 := by omega
    obtain ⟨f,p,u,r,w⟩ := h
    have aux (i : Nat) (hi : l ≤ i) (hu : i ≤ t) : v i ≤ f i := by
      induction hi with
      | refl => subst l;omega
      | @step i hi ih =>
        change l ≤ i at hi
        have a := tr.phase i hi hu
        have st := tr.step i hi hu
        have lim := r i (by omega) (by omega)
        rw [show (i:Int)+(q-e:Nat)+1-(0:Nat) = ((i+(q-e)+1-0:Nat):Int) by omega] at a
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
  rw [show q-e = 1+(q-e-1) by omega] at tr
  have := R.partMiddle (by omega) tr le endp (by omega)
  omega
end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
theorem blocks {e l t : Nat} {v : Nat → Nat} (he : e ≤ 1) (tr : R.Part e 0 l t v)
    (init : v l ≤ R.H)
    (first : ∀ j, l ≤ j → j ≤ t → j ≤ R.B → v j ≤ 2*R.B ∧
      (j = R.B → v j ≤ R.B+1 ∧ (e = 1 → v j ≤ R.H)))
    (le : l ≤ t) (endp : t ≤ R.b^4) :
    v t ≤ 2*R.B ∧ (t = R.b^4 → v t ≤ R.H) := by
  have size := R.size
  have d := R.low
  have base := R.base
  have aux (q j : Nat) (hq : q ≤ R.D) (lj : l ≤ j) (jt : j ≤ t) (uj : j ≤ (q+1)*R.B) :
      v j ≤ 2*R.B ∧ (j = (q+1)*R.B → v j ≤ R.B+1 ∧ (q = R.D ∨ q = 0 ∧ e = 1 → v j ≤ R.H)) := by
    induction q generalizing j with
    | zero =>
      rw [Nat.zero_add,Nat.one_mul] at uj ⊢
      have := first j lj jt uj
      omega
    | succ q ih =>
      let m := q+1
      change m ≤ R.D at hq
      change j ≤ (m+1)*R.B at uj
      change _ ∧ (j = (m+1)*R.B → v j ≤ R.B+1 ∧ (m = R.D ∨ m = 0 ∧ e = 1 → v j ≤ R.H))
      have mi : m = q+1 := rfl
      let a := m*R.B
      have lim : (m+1)*R.B = a+R.B := Nat.succ_mul _ _
      by_cases low : j < a
      · have z := ih j (by omega) lj jt (Nat.le_of_lt low)
        omega
      let w := fun i => v (a+i)
      have len : j-a ≤ R.B := by omega
      have start : w (l-a) ≤ R.H ∨ l-a = 0 ∧ e < m ∧ w (l-a) ≤ R.B+1 := by
        unfold w
        by_cases ll : a ≤ l
        · rw [Nat.add_sub_of_le ll];omega
        rw [show l-a = 0 by omega,Nat.add_zero]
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
      have z := R.partBlock (by omega : e ≤ 1) (by omega : e ≤ m) hq s (by omega) len start
      unfold w at z
      rw [Nat.add_sub_of_le (by omega : a ≤ j)] at z
      omega
  have p := R.Lmul
  have h : R.b^4 = (R.D+1)*R.B := by rw [← base];exact p
  have := aux R.D t (by omega) le (by omega) (by omega)
  omega

set_option maxHeartbeats 2400000 in
theorem lagWord {l t : Nat} {v : Nat → Nat} (tr : R.Diagonal l t v)
    (al : R.InPhase l t v) (init : v l ≤ R.H)
    (kind : (∀ i, l ≤ i → i ≤ t → v i < i) ∨ (R.cutoff ≤ l ∧ v l ≤ R.D*R.p₀))
    (le : l ≤ t) (endp : t ≤ R.b^4) :
    v t ≤ 2*R.B ∧ (t = R.b^4 → v t ≤ R.H) := by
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

set_option maxHeartbeats 2400000 in
theorem smallWord : R.Word R.H (2*R.B) (R.b^4) true := by
  intro c l t v le endp init flow phase
  have p : R.Part 0 (0+c) l t v := by
    constructor
    · intro i a g;simpa using phase rfl i a (Nat.le_of_lt g)
    intro i a g;have := flow _ a g;omega
  have shift := p.shift
  have sz := R.size
  have small (j : Nat) (lo : l ≤ j) (hi : j ≤ t) (short : j+c ≤ R.b^4) :
      v j ≤ 2*R.B ∧ (j+c = R.b^4 → v j ≤ R.H) := by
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
      change v (i+1) ≤ _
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

set_option maxHeartbeats 2400000 in
theorem nextPhase {i x y c : Nat} (p : R.EqD x ((i:Int)+c+1))
    (h : y+R.s i+c = R.F x) : R.EqD y (((i+1:Nat):Int)+c+1) := by
  obtain ⟨m,e⟩ := p
  obtain ⟨r,f⟩ := R.sDiff x
  obtain ⟨q,g⟩ := R.sDiff i
  unfold F at h
  exact ⟨m+m+r-q,by rw [Int.mul_sub,Int.mul_add,Int.mul_add];omega⟩

set_option maxHeartbeats 2400000 in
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

namespace ZeroCycle.Short.Radix
variable (R : Radix)

def Periodic (H U e c a p : Nat) (flag : Bool) :=
  ∃ f : Nat → Nat → Prop, ∀ i, a ≤ i →
    (∀ x ≤ H, f i x) ∧ (∀ x, f i x → x ≤ U) ∧ R.Advance f flag e c i ∧
      (i%R.b^p = 0 → ∀ x, f i x → x ≤ H)

set_option maxHeartbeats 2400000 in
theorem periodic {H U p : Nat} {flag : Bool} (cy : R.Cycle H U (R.b^p) flag) (e c a : Nat)
    (ha : ∀ i, a ≤ i → e ≤ R.s (i/R.b^p)) : R.Periodic H U e c a p flag := by
  let N := R.b^p
  let f (i : Nat) := Classical.choose (cy (c+R.s (i/N)-e))
  have spec (i : Nat) := Classical.choose_spec (cy (c+R.s (i/N)-e))
  have np : 0 < N := R.pow_pos p
  refine ⟨fun i x => f i (i%N) x ∧ (i%N = 0 → x ≤ H),?_⟩
  intro i hi
  have h := spec i
  have m := Nat.mod_lt i np
  refine ⟨fun x l => ⟨h.1 _ (Nat.le_of_lt m) _ l,fun _ => l⟩,
    fun x l => h.2.1 _ (Nat.le_of_lt m) _ l.1,?_,fun e x l => l.2 e⟩
  intro x hx el y eq
  have d := R.prefixSum (i/N) p (i%N) m
  change R.s (i/N*N+i%N) = _ at d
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

set_option maxHeartbeats 2400000 in
theorem cycleOrbit {H U p : Nat} {flag : Bool} (cy : R.Cycle H U (R.b^p) flag) (e c a : Nat)
    (ha : ∀ i, a ≤ i → e ≤ R.s (i/R.b^p)) : R.Orbit H U e c a flag := by
  obtain ⟨f,hf⟩ := R.periodic cy e c a ha
  exact ⟨f,fun i h => ⟨(hf i h).1,(hf i h).2.1,(hf i h).2.2.1⟩⟩

set_option maxHeartbeats 2400000 in
theorem lateCycle {H U p : Nat} {flag : Bool} (cy : R.Cycle H U (R.b^p) flag) (c : Nat) :
    R.Orbit H U 1 c (R.b^p) flag := by
  apply R.cycleOrbit cy
  intro i hi
  exact R.s_pos _ ((Nat.le_div_iff_mul_le (R.pow_pos p)).mpr (by simpa using hi))

set_option maxHeartbeats 2400000 in
theorem starCycle : R.Cycle R.floor (2*R.B) (R.b^4) true := by
  exact R.cycleOfWord (by unfold floor;have := R.Hbounds;omega) R.smallWord

set_option maxHeartbeats 2400000 in
theorem Hcycle : R.Cycle R.H (2*R.B) (R.b^4) true := R.starCycle

set_option maxHeartbeats 2400000 in
theorem Hlate : R.LateAligned R.H (2*R.B) (R.b^4) := R.lateCycle R.Hcycle 0

set_option maxHeartbeats 2400000 in
theorem Hforward (c : Nat) : R.Orbit R.H (2*R.B) 0 c 0 true :=
  R.cycleOrbit R.Hcycle 0 c 0 (fun _ _ => Nat.zero_le _)

end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
theorem lowInclusive {x u : Nat} (hu : 1 ≤ u) (hx : x ≤ R.b^u) : R.s x ≤ R.D*u := by
  by_cases h : x = R.b^u
  · rw [h,R.powSum]
    exact Nat.mul_pos R.dPos hu
  exact R.lowDigits _ _ (by omega)

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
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

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
theorem fwdMono {H U A C : Nat} (f : R.Fwd H U) (l : A ≤ H) (u : U ≤ C) :
    R.Fwd A C := by
  intro c
  obtain ⟨g,h⟩ := f c
  refine ⟨g,fun i hi => ?_⟩
  obtain ⟨p,q,d⟩ := h i hi
  exact ⟨fun x hx => p x (by omega), fun x hx => Nat.le_trans (q x hx) u, d⟩

set_option maxHeartbeats 2400000 in
theorem powStrict {i j : Nat} (h : i < j) : R.b^i < R.b^j := by
  have p := R.pow_mono h
  have t := Nat.mul_le_mul_left (R.b^i) R.large
  have := R.pow_pos i
  rw [Nat.pow_succ] at p
  omega

set_option maxHeartbeats 2400000 in
theorem double {i j : Nat} (h : i < j) : 2*R.b^i < R.b^j := by
  have p := R.pow_mono h
  have t := Nat.mul_le_mul_left (R.b^i) R.large
  have := R.pow_pos i
  rw [Nat.pow_succ] at p
  omega

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
theorem midFwd : R.Fwd (R.b^7) (R.b^9) := by
  have a : 2*R.B < R.b^8 := R.double (by decide : 3 < 8)
  have r := R.liftFwd _ _ _ _ _ R.baseGrowth' (by unfold floor H;have := R.base;omega)
    a R.starCycle
  exact R.fwdMono r (Nat.le_refl _) (by have := R.double (by decide : 8 < 9);omega)

set_option maxHeartbeats 2400000 in
theorem linearGrowth (n : Nat) (hn : 3 ≤ n) : 16*n+16 < R.b^n := by
  induction hn with
  | refl => change _ < R.B;have := R.Blarge;have := R.squareLarge;have := R.low;omega
  | @step n _ ih =>
    have := Nat.mul_le_mul_left (R.b^n) R.large
    rw [Nat.pow_succ];omega

set_option maxHeartbeats 2400000 in
theorem forward (p : Nat) (hp : 3 ≤ p) : R.Fwd (R.b^p) (R.b^(4*p)) := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases sm : p ≤ 7
    · exact R.fwdMono R.midFwd (R.pow_mono sm) (R.pow_mono (by omega))
    let q := (p+4)/4
    let j := 3*p+1
    let a := 4*p-1
    have l : 1+R.D*a ≤ R.b^q := by
      by_cases e : q = 3
      · rw [e]
        change _ ≤ R.B
        have := Nat.mul_le_mul_left R.D (by unfold a q at *;omega : a ≤ 43)
        have := R.squareLarge
        have := R.Blarge
        by_cases low : R.D ≤ 5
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
    exact R.fwdMono r (Nat.le_refl _) (by have := R.double (by unfold a;omega : a < 4*p);omega)

set_option maxHeartbeats 2400000 in
theorem latePower (p : Nat) (hp : 3 ≤ p) :
    R.Late (R.b^p) (R.b^(4*p)) (R.b^(8*p+1)) :=
  R.lateCycle (R.closeCycle (R.forward p hp) (by omega) (by omega)) 0

end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

def Rev (C : Int) (H U : Nat) (aligned : Bool) :=
  ∀ c : Int, c ≤ C → ∃ f : Nat → Nat, ∀ i,
    H ≤ f i ∧ f i ≤ U ∧ ∀ x ≤ f (i+1),
      (aligned = true → R.EqD x ((i:Int)-c-1)) →
      (R.F x:Int)+c ≤ (f i:Int)+R.s i

set_option maxHeartbeats 2400000 in
theorem revMono {C C' : Int} {H H' U U' : Nat} {flag : Bool} (r : R.Rev C H U flag)
    (c : C'≤ C) (l : H'≤ H) (u : U ≤ U') : R.Rev C' H' U' flag := by
  intro j hj
  obtain ⟨f,hf⟩ := r j (by omega)
  exact ⟨f,fun i => ⟨Nat.le_trans l (hf i).1,Nat.le_trans (hf i).2.1 u,(hf i).2.2⟩⟩

end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
theorem splitDigit (i p : Nat) : R.s i = R.s (i/R.b^p)+R.s (i%R.b^p) := by
  have t := R.prefixSum (i/R.b^p) p (i%R.b^p) (Nat.mod_lt _ (R.pow_pos p))
  rw [Nat.mul_comm,Nat.div_add_mod] at t
  exact t

set_option maxHeartbeats 2400000 in
theorem splitPhase (i p : Nat) : R.EqD i ((R.s (i/R.b^p):Int)+↑(i%R.b^p)) := by
  have a := R.digitPhase i
  rw [R.splitDigit i p, Int.natCast_add] at a
  exact a.trans ((EqD.refl _).add (R.digitPhase _).symm)

set_option maxHeartbeats 2400000 in
theorem costMod {p i : Nat} (hi : R.b^p ≤ i) : 1+R.s (i%R.b^p) ≤ R.s i := by
  have a := R.s_pos (i/R.b^p) ((Nat.le_div_iff_mul_le (R.pow_pos p)).mpr (by simpa using hi))
  rw [R.splitDigit i p]
  omega

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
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
    have a := R.resetCost (c:=C) hu h xq (by omega : R.b^j ≤ i)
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
      change (i:Int) = (R.s (i/N):Int)+((i%N:Nat):Int)+R.D*a at z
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

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
theorem divProduct {K m : Nat} (h : 0 < m) :
    m*(K/m) ≤ K ∧ K < m*(K/m)+m := by
  have := Nat.div_add_mod K m
  have := Nat.mod_lt K h
  omega

set_option maxHeartbeats 2400000 in
theorem wordLength {K : Nat} (hk : 100*R.D ≤ K+1) :
    K+1 < R.W K ∧ R.b*R.W K ≤ R.U K ∧ R.startup ≤ R.W K := by
  have d := R.low
  have l := R.base
  have a := divProduct (K:=K) (by omega : 0 < 5*R.D)
  have g := divProduct (K:=K) (by omega : 0 < 2*R.D)
  let n := K/(5*R.D)
  have h : 19 ≤ n := (Nat.le_div_iff_mul_le (by omega : 0 < 5*R.D)).mpr (by omega)
  have eq : n+1 ≤ K/(2*R.D) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*R.D)).mpr
    change 5*R.D*n ≤ _ ∧ _ at a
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
  change 5*R.D*n ≤ K ∧ K < 5*R.D*n+5*R.D at a
  rw [Nat.mul_assoc 5 R.D] at a
  rw [Nat.mul_add,Nat.mul_left_comm R.D 5,Nat.mul_succ] at q
  have e : K+1 < R.W K := by change _ < R.b^n;omega
  rw [Nat.mul_comm] at pow
  have := R.exponentBound
  exact ⟨e,pow,by omega⟩

set_option maxHeartbeats 2400000 in
theorem initialStep {K e : Nat} (hk : 100*R.D ≤ K+1) (he : e ≤ 1) (i n : Nat)
    (hi : R.U K-R.W K ≤ i) (hu : i < R.U K) (hn : n < R.W K)
    (y : Int) (hl : -(K/2:Nat)-(n:Int)-1 ≤ y) (hy : y ≤ (K:Int)+n+1) :
    -(K/2:Nat)-(n:Int) ≤ R.update K e i y ∧ R.update K e i y ≤ (K:Int)+n := by
  have w := R.wordLength hk
  have d := R.low
  have l := R.large
  have a := divProduct (K:=K) (by omega : 0 < 5*R.D)
  have g := divProduct (K:=K) (by omega : 0 < 2*R.D)
  rw [Nat.mul_assoc 5 R.D] at a
  rw [Nat.mul_assoc 2 R.D] at g
  have z := Nat.mul_le_mul_left (R.W K) l

  have x := R.lowDigits (K/(5*R.D)) (R.U K-1-i) (by change _ < R.W K;omega)
  have c := R.complement (K/(2*R.D)) i hu
  change R.s (R.U K-1-i)+_ = _ at c
  have ci := R.lowInclusive (by apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*R.D)).mpr;omega :
      1 ≤ K/(2*R.D)) (x:=i+e) (by change _ ≤ R.U K;omega)
  have y1 := R.lowDigits (K/(5*R.D)+1) y.toNat (by
    rw [Nat.pow_succ];change _ < R.W K*R.b;omega)
  have y2 := R.lowDigits (K/(5*R.D)+1) (-1-y).toNat (by
    rw [Nat.pow_succ];change _ < R.W K*R.b;omega)
  rw [Nat.mul_succ] at y1 y2
  unfold update
  split <;> omega

set_option maxHeartbeats 2400000 in
theorem initial {K e : Nat} (hk : 100*R.D ≤ K+1) (he : e ≤ 1) {y : Nat → Int}
    (tr : R.Trace K e (R.U K) y) (hy : R.Within K (y (R.U K))) :
    -((K/2:Nat):Int) ≤ y (R.U K-R.W K) ∧ y (R.U K-R.W K) ≤ K := by
  have w := R.wordLength hk
  have l := Nat.le_mul_of_pos_left (R.W K) R.pos
  let t := R.U K-R.W K
  have aux (n : Nat) (hn : n ≤ R.W K)
      (hl : -((K/2:Nat):Int)-n ≤ y (t+n)) (hu : y (t+n) ≤ (K:Int)+n) :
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

namespace ZeroCycle.Short

def bias (d : Nat) := 2*B d+1
def gapLen (d : Nat) := (if d = 5 then 2 else 4)*B d
def gapTarget (d : Nat) := if d = 5 then 930 else (d*8+1)*((d+1)^2+2*(d+1))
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
  let neg := 2*B d+d*((if d = 5 then 6 else 9)+1)-2-
    upper d b (2*B d-n) (d-1-i%d)
  (if W ≤ n then pos else min pos neg)-ds b i

def descend (d a : Nat) : Nat → Nat → Nat
  | 0,x => x
  | i+1,x => descend d a i (nextGap d (a+i) x)

def gapOK (d : Nat) := decide (bias d+gapTarget d ≤ descend d 0 (gapLen d) 0)
inductive Slice (d a n x y : Nat) : Prop where
  | check : descend d a n x = y → Slice d a n x y

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
theorem gapFinish {d n z : Nat} (s : Slice d 0 n 0 z)
    (h : gapLen d = n) (q : bias d+gapTarget d ≤ z) : gapOK d = true := by
  obtain ⟨e⟩ := s
  unfold gapOK
  rw [h,e]
  exact decide_eq_true q

end ZeroCycle.Short

namespace ZeroCycle.Short

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gap9_3872 : Slice 9 3872 128 0 1993 := .check (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gap9_3744 : Slice 9 3744 128 1993 1991 := .check (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gap9_3616 : Slice 9 3616 128 1991 2007 := .check (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gap9_3488 : Slice 9 3488 128 2007 1996 := .check (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gap9_3360 : Slice 9 3360 128 1996 2003 := .check (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gap9_3232 : Slice 9 3232 128 2003 2118 := .check (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gap9_3104 : Slice 9 3104 128 2118 3070 := .check (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gap9_2976 : Slice 9 2976 128 3070 3806 := .check (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gap9_2848 : Slice 9 2848 128 3806 3993 := .check (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gap9_2720 : Slice 9 2720 128 3993 4000 := .check (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gap9_2592 : Slice 9 2592 128 4000 4088 := .check (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gap9_2464 : Slice 9 2464 128 4088 4446 := .check (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gap9_2336 : Slice 9 2336 128 4446 5281 := .check (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gap9_2208 : Slice 9 2208 128 5281 6692 := .check (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gap9_2080 : Slice 9 2080 128 6692 8274 := .check (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gap9_1952 : Slice 9 1952 128 8274 10000 := .check (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gap9_1824 : Slice 9 1824 128 10000 11213 := .check (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gap9_1696 : Slice 9 1696 128 11213 11994 := .check (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gap9_1568 : Slice 9 1568 128 11994 12091 := .check (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gap9_1440 : Slice 9 1440 128 12091 12647 := .check (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gap9_1312 : Slice 9 1312 128 12647 13563 := .check (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gap9_1184 : Slice 9 1184 128 13563 15001 := .check (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gap9_1056 : Slice 9 1056 128 15001 16583 := .check (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gap9_928 : Slice 9 928 128 16583 18165 := .check (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gap9_800 : Slice 9 800 128 18165 19558 := .check (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gap9_672 : Slice 9 672 128 19558 21212 := .check (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gap9_544 : Slice 9 544 128 21212 22317 := .check (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gap9_416 : Slice 9 416 128 22317 23413 := .check (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gap9_288 : Slice 9 288 128 23413 25022 := .check (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gap9_160 : Slice 9 160 128 25022 26874 := .check (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gap9_32 : Slice 9 32 128 26874 29248 := .check (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gap9_0 : Slice 9 0 32 29248 30071 := .check (by decide +kernel)
set_option maxHeartbeats 2400000 in
theorem gap9 : gapOK 9 = true :=
  gapFinish (gapConcat (gapConcat (gapConcat (gapConcat (gapConcat gap9_0 gap9_32) (gapConcat gap9_160 gap9_288)) (gapConcat (gapConcat gap9_416 gap9_544) (gapConcat gap9_672 gap9_800))) (gapConcat (gapConcat (gapConcat gap9_928 gap9_1056) (gapConcat gap9_1184 gap9_1312)) (gapConcat (gapConcat gap9_1440 gap9_1568) (gapConcat gap9_1696 gap9_1824)))) (gapConcat (gapConcat (gapConcat (gapConcat gap9_1952 gap9_2080) (gapConcat gap9_2208 gap9_2336)) (gapConcat (gapConcat gap9_2464 gap9_2592) (gapConcat gap9_2720 gap9_2848))) (gapConcat (gapConcat (gapConcat gap9_2976 gap9_3104) (gapConcat gap9_3232 gap9_3360)) (gapConcat (gapConcat gap9_3488 gap9_3616) (gapConcat gap9_3744 gap9_3872))))) (by decide) (by decide)

end ZeroCycle.Short

namespace ZeroCycle.Short

def seedK (d : Nat) := d*(if d = 5 then 5 else 6)-1

def tick (d i x : Nat) :=
  let A := 2*B d+2*d
  let p := if A ≤ x then x+ds (d+1) (x-A) else x+seedK d-ds (d+1) (A-1-x)
  if x ≤ 3*B d ∧ ds (d+1) i ≤ p then p-ds (d+1) i else 4*B d

def walk (d t : Nat) : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => walk d t n (tick d (t+n) x)

def member (d mask t x : Nat) : Bool :=
  if mask = 0 then decide (2*d ≤ x ∧ x ≤ 2*B d+2*(d+1)^2+4*d)
  else decide (x%d = t%d) && (mask >>> (x/d))%2 == 1

def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && every p n

set_option maxHeartbeats 2400000 in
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
    !member d src (t+n) x || (decide (y ≤ 3*B d) && member d dst t y))
    (3*B d/d+1)

namespace Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
theorem B_eq : ZeroCycle.Short.B R.D = R.B := by unfold B ZeroCycle.Short.B;rw [R.base]

set_option maxHeartbeats 2400000 in
theorem tickOk (i x : Nat) (hi : i < R.B) (l : tick R.D i x ≤ 3*R.B) :
    x ≤ 3*R.B ∧ (tick R.D i x:Int)-(2*R.B+2*R.D) = R.update (R.param R.k₀) 0 i ((x:Int)-(2*R.B+2*R.D)) := by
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
      rw [if_pos p,if_pos (by omega : 0 ≤ (x:Int)-(2*R.B+2*R.D)),
        show ((x:Int)-(2*R.B+2*R.D)).toNat = x-(2*R.B+2*R.D) by omega]
      rw [R.ds_eq (x-(2*R.B+2*R.D)) (by omega)] at p ⊢
      omega
    omega
  rw [if_neg h] at l ⊢
  split at l
  next p =>
    rw [if_pos p,if_neg (by omega : ¬0 ≤ (x:Int)-(2*R.B+2*R.D)),show (-1-((x:Int)-(2*R.B+2*R.D))).toNat = (2*R.B+2*R.D)-1-x by omega]
    rw [R.ds_eq ((2*R.B+2*R.D)-1-x) (by omega)] at p ⊢
    have e : seedK R.D = R.param R.k₀ := rfl
    have := R.lowDigits 4 ((2*R.B+2*R.D)-1-x) (by omega)
    have := Nat.mul_le_mul_left R.D R.k₀_bounds.1
    have := R.param_eq (by have := R.k₀_bounds;omega : 0 < R.k₀)
    omega
  omega

def SeedCert (v : Int) (t mask : Nat) := ∀ x ≤ 3*R.B, x%R.D = t%R.D →
  member R.D mask t x = true → R.run (R.param R.k₀) 0 0 t ((x:Int)-(2*R.B+2*R.D)) = v

set_option maxHeartbeats 2400000 in
theorem walkOk {t n x : Nat} (h : t+n ≤ R.B) (l : walk R.D t n x ≤ 3*R.B) :
    x ≤ 3*R.B ∧ R.run (R.param R.k₀) 0 0 (t+n) ((x:Int)-(2*R.B+2*R.D))=
      R.run (R.param R.k₀) 0 0 t ((walk R.D t n x:Int)-(2*R.B+2*R.D)) := by
  induction n generalizing x with
  | zero => exact ⟨l,rfl⟩
  | succ n ih =>
    rw [walk] at l ⊢
    obtain ⟨g,s⟩ := ih (by omega) l
    obtain ⟨u,e⟩ := R.tickOk _ _ (by omega) g
    refine ⟨u,?_⟩
    rw [← Nat.add_assoc,run,Nat.zero_add,← e,s]

set_option maxHeartbeats 2400000 in
theorem seedStep (d t n src dst : Nat) (eq : R.D = d) (ok : seedCheck d t n src dst = true)
    (nz : dst ≠ 0) (len : t+n ≤ R.B) {v : Int} (c : R.SeedCert v t dst) : R.SeedCert v (t+n) src := by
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

set_option maxHeartbeats 2400000 in
theorem seedFinal (d t src z : Nat) (eq : R.D = d)
    (ok : every (fun i => let x := d*i+t%d; !member d src t x || x==z) (3*ZeroCycle.Short.B d/d+1) = true) :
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

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
theorem fx5_eq (x : Nat) (h : x < R.b^5) : fx5 R.b x = R.F x := by
  have t := R.ds_eq (x/R.b) ((Nat.div_lt_iff_lt_mul R.pos).mpr (by rwa [Nat.pow_succ] at h))
  unfold fx5 F
  rw [R.s_div x,t]
  omega

set_option maxHeartbeats 2400000 in
theorem lowerF_ok {x y i : Nat} (p : R.EqD x i) (l : y ≤ x) (u : y ≤ R.b^5-8*R.D) :
    lowerF R.D R.b (upRound R.D y i) ≤ R.F x := by
  let m := i+R.D*(y+1)-y
  let z := upRound R.D y i
  have e : z = y+m%R.D := rfl
  have t := Nat.mod_lt m R.dPos
  have sz := R.squareLarge
  have := R.Blarge
  have := R.Llarge
  have := R.pow_mono (by decide : 4 ≤ 5)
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
  change lowerF R.D R.b z ≤ _
  unfold lowerF
  rw [R.fx5_eq _ (by omega),R.fx5_eq _ (by omega),R.fx5_eq _ (by omega),
      R.fx5_eq _ (by omega),R.fx5_eq _ (by omega)]
  have d : x = z ∨ x = z+R.D ∨ x = z+2*R.D ∨ x = z+3*R.D ∨ x = z+4*R.D ∨ z+5*R.D ≤ x := by
    obtain ⟨n,g⟩ := f
    have := R.dPos
    by_cases sm : n ≤ 0
    · have := Int.mul_le_mul_of_nonneg_left sm (by omega : 0 ≤ (R.D:Int));rw [Int.mul_zero] at this;omega
    by_cases big : 5 ≤ n
    · have := Int.mul_le_mul_of_nonneg_left big (by omega : 0 ≤ (R.D:Int));omega
    rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with q|q|q|q <;> rw [q] at g <;> omega
  rcases d with q|q|q|q|q|q
  · rw [q];omega
  · rw [q];omega
  · rw [q];omega
  · rw [q];omega
  · rw [q];omega
  have := R.lowDigits 5 z (by omega)
  unfold F
  omega

def span := (if R.D = 5 then 2 else 4)*R.B

structure Rising (y : Nat → Int) : Prop where
  low : ∀ i ≤ R.span, -2*(R.B:Int)-1 ≤ y i
  phase : ∀ i < R.span, R.EqD (y (i+1)) i
  negative : ∀ i < R.span, y (i+1) < 0 →
    y (i+1)+(R.D*(R.p₀+1):Nat)-2-R.s (-1-y (i+1)).toNat ≤ y i+R.s i
  positive : ∀ i < R.span, 0 ≤ y (i+1) →
    y (i+1)+R.D-1+R.s (y (i+1)).toNat ≤ y i+R.s i

set_option maxHeartbeats 2400000 in
theorem limitPos {W D' t r i n a : Nat} {y z : Int} (w : 0 < W) (p : 0 ≤ y)
    (f : r ≤ y.toNat+t) (l : y+D'-1+t ≤ z+i) (h : 0 ≤ z+W) :
    (↑((if W ≤ n then W+D'-1+r else min (W+D'-1+r) a)-i):Int) ≤ z+W := by
  split <;> omega

set_option maxHeartbeats 2400000 in
theorem limitNeg {W B' K t r i n a : Nat} {y z : Int} (p : y < 0)
    (f : (-1-y).toNat+t ≤ r) (l : y+K-2-t ≤ z+i) (h : 0 ≤ z+W) (w : W = B'+1)
    (s : n < W) :
    (↑((if W ≤ n then a else min a (B'+K-2-r))-i):Int) ≤ z+W := by
  rw [if_neg (by omega : ¬W ≤ n)]
  omega

set_option maxHeartbeats 2400000 in
theorem nextGap_ok {v : Nat → Int} (r : R.Rising v) {i n : Nat}
    (hi : i < R.span) (hn : (n:Int) ≤ v (i+1)+bias R.D) :
    (nextGap R.D i n:Int) ≤ v i+bias R.D := by
  have ph := r.phase _ hi
  have := R.low
  have := R.Blarge
  have := R.Llarge
  have := R.squareLarge
  have w : bias R.D = 2*R.B+1 := by rw [bias,R.B_eq]
  have span : R.span ≤ 4*R.B := by unfold span;split <;> omega
  have l := r.low i (by omega)
  unfold nextGap
  dsimp only
  rw [← R.base,R.ds_eq _ (by omega),R.B_eq]
  by_cases pos : 0 ≤ v (i+1)
  · have g := r.positive _ hi pos
    rw [show v (i+1) = ((v (i+1)).toNat:Int) by omega] at ph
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
  have e := R.upper_ok p (by omega : (-1-v (i+1)).toNat ≤ 2*R.B-n) (by omega)
  unfold F at e
  exact limitNeg (by omega : v (i+1) < 0) e t (by omega) w (by omega)
end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
theorem gapChecked : gapOK R.D = true := by rw [R.decimal];exact gap9

set_option maxHeartbeats 2400000 in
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

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
theorem lateWeaken {H U N : Nat} (h : R.Late H U N) : R.LateAligned H U N := by
  exact h

set_option maxHeartbeats 2400000 in
theorem delayBound (k p j : Nat) (h : R.D*(k+1)+1 ≤ R.b^p)
    (e : p+1+j ≤ k-1) : 2*(R.D*(k+1)+1)*R.b^j ≤ R.b^(k-1) := by
  have a := Nat.mul_le_mul_left 2 h
  have d := R.double (by omega : p < p+1)
  have t := Nat.mul_le_mul_right (R.b^j) (show 2*(R.D*(k+1)+1) ≤ R.b^(p+1) by omega)
  rw [← Nat.pow_add] at t
  exact Nat.le_trans t (R.pow_mono e)

set_option maxHeartbeats 2400000 in
theorem capLate (k : Nat) (hk : 28 ≤ k) :
    ∃ H U J, R.LateAligned H U J ∧ R.D*(k+1) ≤ H ∧ 2*U ≤ R.b^k ∧
      2*(R.D*(k+1)+1)*J ≤ R.b^(k-1) ∧ J < R.b^k := by
  by_cases mid : k ≤ 45
  · have z := R.closeCycle R.midFwd (by decide) (by decide : 2*9+1 ≤ 19)
    have v := R.lateCycle z 0
    have a : R.D*(k+1)+1 ≤ R.b^7 := by
      have l := Nat.mul_le_mul_left R.D (by omega : k+1 ≤ 46)
      have := R.pow_mono (by decide : 4 ≤ 7)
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

namespace ZeroCycle.Short.Radix
variable (R : Radix)

structure Lag (k : Nat) (y : Nat → Int) : Prop where
  below : ∀ i ≤ R.b^k, y i < i
  inside : ∀ i < R.b^k, 0 ≤ y i → y (i+1)+R.s i = (R.F (y i).toNat:Int)+1
  enter : ∀ i < R.b^k, y i < 0 → y (i+1)+R.s i ≤ ((R.D*k:Nat):Int)-1
  aligned : ∀ i ≤ R.b^k, 0 ≤ y i → R.EqD (y i) i

set_option maxHeartbeats 2400000 in
theorem lagUpper {k : Nat} {y : Nat → Int} (h : R.Lag k y) (i : Nat) (hi : i < R.b^k) :
    y (i+1)+R.s i ≤ max (((R.D*k:Nat):Int)-1) ((R.F (y i).toNat:Int)+1) := by
  by_cases p : 0 ≤ y i
  · have := h.inside i hi p;omega
  have := h.enter i hi (by omega);omega

set_option maxHeartbeats 2400000 in
theorem digitUnder {k d x : Nat} (hd : d ≤ R.b) (hx : x < d*R.b^k) :
    R.s x ≤ R.D*k+d-1 := by
  have a := R.splitDigit x k
  have q : x/R.b^k < d := (Nat.div_lt_iff_lt_mul (R.pow_pos _)).mpr hx
  have c := R.lowDigits k (x%R.b^k) (Nat.mod_lt _ (R.pow_pos _))
  rw [R.small (x/R.b^k) (by omega)] at a
  omega

set_option maxHeartbeats 2400000 in
theorem lagBase {k : Nat} {y : Nat → Int} (l : 5 ≤ k) (u : k ≤ 28) (h : R.Lag k y) : y (R.b^k) ≤ 2*R.B := by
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
      by_cases neg : y i < 0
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
      by_cases neg : y i < 0
      · have := h.enter i hu neg
        apply (hf _ (by omega)).1
        unfold v;omega
      by_cases ex : y (i+1) < 0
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

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
theorem prefixPower (k : Nat) :
    R.b^(k+1) = R.D*R.b^k+R.b^k := by
  rw [Nat.pow_succ,Nat.mul_comm]
  conv => lhs;arg 1;rw [R.base]
  rw [Nat.succ_mul]

set_option maxHeartbeats 2400000 in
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
    rw [show P+x = (y (P+i)).toNat by unfold x;omega] at q
    rw [cost _ hi] at t
    rw [← Nat.add_assoc]
    unfold F x at *
    omega
  · intro i hi lo
    rw [← Nat.add_assoc]
    have t := R.lagUpper h (P+i) (by omega)
    have q := R.digitUnder (d:=d) (k:=k) (x:=(y (P+i)).toNat) (by omega)
      (by change _ < P;omega)
    rw [cost _ hi,Nat.mul_succ] at t
    unfold F at t
    omega
  intro i hi lo
  obtain ⟨n,t⟩ := h.aligned (P+i) (by omega) (by omega)
  exact ⟨n,by omega⟩

end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
theorem lagHigh {k : Nat} (hk : 28 ≤ k) {y : Nat → Int} (h : R.Lag k y) :
    2*y (R.b^k)+((R.b^(k-1):Nat):Int) ≤ 2*((R.b^k:Nat):Int) := by
  induction hk generalizing y with
  | refl =>
    have t := R.lagBase (by decide) (by decide) h
    have e : 2*R.B < R.b^27 := R.double (by decide : 3 < 27)
    have := R.double (by decide : 27 < 28)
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
      have sub := R.subLag (d:=R.D-1) (by omega) (by omega) (by omega) h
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
        change R.s (C+z i) = _ at q
        rw [show C+z i = (y (C+i)).toNat by unfold z;omega,R.small R.D (by omega)] at q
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
    change 2*y (C+N)+(N:Int) ≤ _
    omega

set_option maxHeartbeats 2400000 in
theorem lagCap {k : Nat} (hk : 5 ≤ k) {y : Nat → Int} (h : R.Lag k y) :
    2*y (R.b^k)+((R.b^(k-1):Nat):Int) ≤ 2*((R.b^k:Nat):Int) := by
  by_cases u : k ≤ 28
  · have := R.lagBase hk u h
    have := R.double (by omega : 3 < k-1)
    have := R.double (by omega : k-1 < k)
    unfold B at *
    omega
  exact R.lagHigh (by omega) h

end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
theorem exactMod {i j : Nat} (h : i ≤ j) : R.b^j%R.b^i = 0 := by
  have e : R.b^j = R.b^i*R.b^(j-i) := by rw [← Nat.pow_add,Nat.add_sub_of_le h]
  rw [e,Nat.mul_mod_right]

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
theorem longLag {n l t : Nat} {v : Nat → Nat}
    (h : R.Diagonal l t v) (al : R.InPhase l t v)
    (init : v l ≤ R.H) (kind : (∀ i, l ≤ i → i ≤ t → v i < i) ∨ (R.cutoff ≤ l ∧ v l ≤ R.D*R.p₀))
    (lt : l ≤ t) (hn : 4 ≤ n) :
    v t ≤ 2*R.B ∧ (t = R.b^n → v t ≤ R.H) := by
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
    exact (R.lagWord (l:=l) (t:=R.b^4) (v:=v) (fun i h1 h2 => h i h1 (by omega))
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

set_option maxHeartbeats 2400000 in
theorem latest (P : Nat → Prop) {l t : Nat} (lt : l ≤ t) (e : P t) :
    ∃ i, l ≤ i ∧ i ≤ t ∧ (i = l ∨ ¬P (i-1)) ∧ ∀ j, i ≤ j → j ≤ t → P j := by
  classical
  induction lt with
  | refl =>
    exact ⟨_,Nat.le_refl _,Nat.le_refl _,Or.inl rfl,fun j l u => by rw [show j = _ by exact Nat.le_antisymm u l]; exact e⟩
  | @step t h ih =>
    by_cases a : P t
    · obtain ⟨i,u,v,g,f⟩ := ih a
      refine ⟨i,u,by omega,g,?_⟩
      intro j hj u
      by_cases q : j = t+1
      · subst j; exact e
      exact f j hj (by omega)
    exact ⟨t+1,by change l ≤ t at h;omega,Nat.le_refl _,Or.inr (by simpa),fun j l u => by
      rw [show j = _ by exact Nat.le_antisymm u l];exact e⟩

end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

def trapH := 3*(R.b^R.k₀-1)

set_option maxHeartbeats 2400000 in
theorem pBound : 6 ≤ R.p₀ ∧ R.p₀ ≤ 9 ∧ R.k₀+1 ≤ R.p₀ := by
  unfold p₀ k₀;split <;> omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem gapSize :
    R.trapH+R.b^5 < R.P ∧ R.Δ+2*R.B ≤ R.b^5 ∧ R.trapH+(R.D*R.p₀+1)*R.span+R.Δ < R.P := by
  have l := R.low
  have u := R.maxD
  unfold trapH P Δ span M B k₀ p₀
  rw [R.base]
  rcases (show R.D = 5 ∨ R.D = 6 ∨ R.D = 7 ∨ R.D = 8 ∨ R.D = 9 ∨ R.D = 10 ∨ R.D = 11 ∨ R.D = 12 ∨ R.D = 13 ∨ R.D = 14 ∨ R.D = 15 by omega) with
    e|e|e|e|e|e|e|e|e|e|e <;> rw [e] <;> decide +kernel

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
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

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
theorem Hentry : R.D*R.p₀ ≤ R.H := by
  exact R.size.2.2.2.2.2

set_option maxHeartbeats 2400000 in
theorem Psize : 2*R.B < R.P := R.double (by have := R.pBound;omega : 3 < R.p₀)

def expense (i : Nat) :=
  if R.D = 5 then 26-5*(ds 6 i/5) else R.D*(R.p₀-1)+1

def spent : Nat → Nat
  | 0 => 0
  | i+1 => spent i+R.expense i

def sixSum : Nat → Nat
  | 0 => 0
  | i+1 => sixSum i+(26-5*(ds 6 i/5))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem smallSpend (i : Nat) (hi : i < R.cutoff) : R.spent i < R.Δ := by
  by_cases s : R.D = 5
  · have eq : R.spent i = sixSum i := by
      clear hi
      induction i with
      | zero => rfl
      | succ i ih => rw [spent,sixSum,expense,if_pos s,ih]
    rw [eq,Δ,if_pos s]
    rw [cutoff,if_pos s] at hi
    have check : every (fun n => decide (sixSum n < 930)) 40 = true := by decide +kernel
    exact of_decide_eq_true (everyOk check _ hi)
  have eq : R.spent i = (R.D*(R.p₀-1)+1)*i := by
    clear hi
    induction i with
    | zero => rw [spent,Nat.mul_zero]
    | succ i ih => rw [spent,expense,if_neg s,ih,Nat.mul_succ]
  rw [eq,Δ,if_neg s]
  rw [cutoff,if_neg s] at hi
  exact Nat.mul_lt_mul_of_pos_left hi (by omega)

set_option maxHeartbeats 2400000 in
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
    have bs : R.b = 6 := by rw [R.base,e]
    have eq := R.ds_eq i (by rw [bs];omega)
    rw [bs] at eq
    rw [eq]
    obtain ⟨m,h⟩ := a
    rw [e] at h c
    rw [p₀,if_pos e] at c
    omega
  rw [Nat.mul_sub,Nat.mul_one]
  omega

set_option maxHeartbeats 2400000 in
theorem delayed {l t Q : Nat} {v : Nat → Nat}
    (hq : R.EqD Q 1) (cost : ∀ j < Q, R.s (Q+j) = 1+R.s j)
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

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
theorem blockPhase {d j : Nat} (hd : d < R.b) :
    R.EqD ((d*R.b^j:Nat):Int) d := by
  have h := R.prefixSum d j 0 (R.pow_pos j)
  rw [Nat.add_zero,R.s_zero,Nat.add_zero,R.small _ hd] at h
  have t := R.digitPhase (d*R.b^j)
  rwa [h] at t

set_option maxHeartbeats 2400000 in
theorem trapBlock {l t n : Nat} {v : Nat → Nat} (hn : R.p₀ ≤ n)
    (flow : R.Diagonal l t v) (ph : R.InPhase l t v) (init : v l ≤ R.trapH)
    (d : Nat) (hd : 1 ≤ d) (hu : d ≤ R.D)
    (prior : l ≤ d*R.b^n → if d = 1 then v (d*R.b^n)+R.Δ ≤ R.P else v (d*R.b^n) ≤ R.P+R.H) :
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
    change v (A+i) ≤ _ ∧ (i = Q → v (A+i) ≤ _)
    by_cases low : v (A+i) < R.P
    · omega
    obtain ⟨j,hj,ji,e,high⟩ := latest (fun r => R.P ≤ v (A+r))
      (l:=l-A) (t:=i) (by change l ≤ A+i at lo;omega) (by omega)
    change l ≤ A+i at lo
    change A+i ≤ t at up
    have hja : l ≤ A+j := by omega
    have entry : v (A+j) ≤ R.P+R.H ∧ (d = 1 → v (A+j) ≤ R.P+R.D*R.p₀) := by
      by_cases z : j = 0
      · rw [z,Nat.add_zero] at hja ⊢
        have := prior hja
        change (if d = 1 then v A+R.Δ ≤ R.P else v A ≤ R.P+R.H) at this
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
      have t := (ih r k (by omega) (by change l ≤ A+r;omega) (by change A+r ≤ _;omega)).1
      change v (A+r) ≤ _ at t
      unfold x
      omega
    have align (r : Nat) (a : j ≤ r) (k : r ≤ i) : R.EqD (x r) ((r:Int)+d-1) := by
      have h := high r a k
      obtain ⟨m,u⟩ := ph (A+r) (by omega) (by omega)
      obtain ⟨q,y⟩ := R.blockPhase (j:=n) dlt
      obtain ⟨s,z⟩ := R.powPhase R.p₀
      change (A:Int) = _ at y
      change (R.P:Int) = _ at z
      exact ⟨q+m-s,by rw [Int.mul_sub,Int.mul_add];unfold x;omega⟩
    have step (r : Nat) (a : j ≤ r) (k : r < i) :
        x (r+1)+R.s r+d = R.F (x r)+2 := by
      have u := flow (A+r) (by omega) (by omega)
      rw [clock r (by change _ < R.b^n;omega)] at u
      have s := R.prefixSum 1 R.p₀ _ (small r a k)
      rw [Nat.one_mul,R.small 1 R.nontriv] at s
      change R.s (R.P+x r) = _ at s
      have h := high r a (by omega)
      have h' := high (r+1) (by omega) (by omega)
      rw [show R.P+x r = v (A+r) by unfold x;omega] at s
      unfold F x at *
      rw [← Nat.add_assoc A r 1] at h' ⊢
      omega
    have done : x i ≤ 2*R.B ∧ (i = R.b^n → x i ≤ R.H) := by
      by_cases first : d = 1
      · have eq : A = Q := by unfold A;rw [first,Nat.one_mul]
        have late : R.cutoff ≤ j := by
          apply R.delayed (Q:=A) _ _ flow ph init _ j _ hja (by omega) (high j (by omega) ji)
          · have r := R.blockPhase (j:=n) dlt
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
      apply R.longFlow (c:=d-2) R.Hcycle _ _ x0 ji (by omega)
      · intro r a k;have := step r a k;omega
      intro _ r a k
      have u := align r a k
      rwa [show (r:Int)+d-1 = (r:Int)+(d-2:Nat)+1 by omega] at u
    unfold x Q at *
    omega

end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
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
  have sm : R.span ≤ 4*R.B := by unfold span;split <;> omega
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
      change (R.P:Int) = _ at c
      change (T:Int) = _ at h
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
      change (R.P:Int)-1-v r < 0 at neg
      let w := v r-R.P
      have low : w < R.P ∧ w < R.b^4 := by unfold w;omega
      have z := R.prefixSum 1 R.p₀ w low.1
      change R.s (1*R.P+w) = _ at z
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
    change 0 ≤ (R.P:Int)-1-v r at pos
    have e := flow r hr.1 hr.2
    have c := R.complement (j+1) i (by omega)
    rw [show R.b^(j+1)-1-i = r by unfold r T;omega] at c
    have z := R.complement R.p₀ (v r) (by change _ < R.P;omega)
    change R.s (R.P-1-v r)+_ = _ at z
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

set_option maxHeartbeats 2400000 in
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
    have endEq : R.b^(n+1) = (R.D+1)*Q := by rw [← R.base,Nat.pow_succ,Nat.mul_comm]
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
        rw [if_neg (by omega : d+1 ≠ 1)]
        change v ((d+1)*Q) ≤ _
        rw [Nat.succ_mul]
        rw [Nat.succ_mul] at h
        exact (prev (by omega) Q (by omega) h).2 rfl
    by_cases late : R.b^(n+1) < l+R.span
    · exact R.shortGrowth (t:=R.b^(n+1)) lt flow init (by have := R.gapSize;omega)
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

namespace ZeroCycle.Short.Radix

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem seed9 (R : Radix) (eq : R.D = 9) : R.Seed := by
  have h : R.B = 1000 := by rw [B,R.base,eq]; decide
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

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
theorem seed : R.Seed := R.seed9 R.decimal

set_option maxHeartbeats 2400000 in
theorem seedRun : ∃ v, ∀ x : Int, -2*(R.B:Int) ≤ x ∧ x ≤ 2*(R.M:Int)+2*R.D ∧ R.EqD x (-1) →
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

namespace ZeroCycle.Short.Radix
variable (R : Radix)

structure Setup (k N c M K e U : Nat) : Prop where
  hk : 5 ≤ k
  hn : N = R.b^k
  hc : c = 1 ∨ c = R.D
  hm : M = c*N
  he : e ≤ 1
  kl : M ≤ K+2
  ku : K ≤ M
  phase : R.EqD ((K:Int)+1) e
  rev : R.Rev c (R.D*k+R.D) U true
  small : U < N

variable {R} {k N c M K e U : Nat}
set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
theorem Setup.time (s : R.Setup k N c M K e U) :
    (2*R.D+1)*N+R.startup+2 ≤ R.U K-R.W K := by
  have u := s.bounds
  have w := R.wordLength u.2.2.1
  have l := s.hk
  have d := R.low
  have q := R.base
  have p : R.b^(k+2) ≤ R.W K := R.pow_mono
    ((Nat.le_div_iff_mul_le (by omega : 0 < 5*R.D)).mpr (by
      have := s.kl
      rw [Nat.mul_comm (k+2),Nat.mul_assoc]
      omega))
  have a : (2*R.D+1)*N ≤ R.W K := by
    rw [Nat.add_comm,Nat.pow_add,← s.hn] at p
    have z : 2*R.D+1 ≤ R.b^2 := by change _ ≤ R.M;have := R.squareLarge;omega
    exact Nat.le_trans (Nat.mul_le_mul_right N z) p
  have := Nat.mul_le_mul_right (R.W K) R.large
  omega

set_option maxHeartbeats 2400000 in
theorem Setup.cost (s : R.Setup k N c M K e U) (i : Nat) (hi : i ≤ (2*R.D+1)*N+1) :
    R.s i ≤ R.D*(k+2) := by
  have a := s.bounds
  have d := R.low
  have v := Nat.mul_le_mul_right N (show 2*R.D+2 ≤ R.b^2 by change _ ≤ R.M;have := R.squareLarge;omega)
  rw [show 2*R.D+2 = 2*R.D+1+1 by omega,Nat.succ_mul] at v
  apply R.lowDigits
  rw [Nat.add_comm,Nat.pow_add,← s.hn]
  omega

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
theorem Setup.pc (s : R.Setup k N c M K e U) : R.s M = c := by
  have := R.base
  have := s.hc
  have := R.low
  have t := R.prefixSum c k 0 (R.pow_pos _)
  rw [← s.hn,Nat.add_zero,R.small c (by omega),R.s_zero,Nat.add_zero,← s.hm] at t
  exact t

set_option maxHeartbeats 2400000 in
theorem Setup.raw (s : R.Setup k N c M K e U) {y : Nat → Int}
    (tr : R.Trace K e (R.U K) y) (hy : R.Within K (y (R.U K)))
    (aligned : R.EqD (y (R.U K)) ((R.U K:Int)-2)) :
    ∀ i ≤ R.U K-R.W K, -((K/2:Nat):Int) ≤ y i ∧ y i ≤ (M:Int)+U ∧ R.EqD (y i) ((i:Int)-2) := by
  have a := s.bounds
  have w := R.wordLength a.2.2.1
  have d := R.low
  have p := R.base
  have hK := s.ku
  have g := divProduct (K:=K) (by omega : 0 < 2*R.D)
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
      have ci := R.lowInclusive (by apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*R.D)).mpr;omega :
        1 ≤ K/(2*R.D)) (x:=i+e) (by change _ ≤ R.U K;omega)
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
        have eq : M+z = (y (i+1)).toNat := by unfold z;omega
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

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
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
  rw [← hn,show (d-r)*N+(N-1-u) = (d+1)*N-1-i by rw [Nat.sub_mul,Nat.succ_mul];omega] at z
  have t := R.complement k u (by omega)
  rw [← hn] at t
  omega

set_option maxHeartbeats 2400000 in
theorem pairedState {k N c : Nat} (hn : N = R.b^k) (hc : 1 ≤ c) (hu : c ≤ R.D)
    (i : Nat) (hi : i < c*N) :
    R.s (c*N-1-i)+R.s i = R.D*k+c-1 := by
  have h := R.pairedDigits (k:=k) (d:=c-1) (a:=c-1) hn (c:=c) (by
    intro r l
    have := R.base
    rw [R.small (c-1-r) (by omega)]
    omega) i hi
  rw [Nat.sub_add_cancel hc] at h
  omega

set_option maxHeartbeats 2400000 in
theorem pairedClock {k N c : Nat} (hn : N = R.b^k) (hu : c ≤ R.D)
    (i : Nat) (hi : i < c*N) : R.s ((c+1)*N-1-i)+R.s i = R.D*k+c := by
  apply R.pairedDigits hn _ i hi
  intro r l
  have := R.base
  rw [R.small (c-r) (by omega)]
  omega

set_option maxHeartbeats 2400000 in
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
  phase : ∀ i ≤ (2*R.D+1)*N, R.EqD (y i) ((i:Int)-2)
  high : ∀ i ≤ (2*R.D+1)*N, y i ≤ (M:Int)+U
  low : ∀ i ≤ (2*R.D+1)*N, -(R.s i:Int) ≤ y i

set_option maxHeartbeats 2400000 in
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

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
theorem costReset {k N : Nat} (hk : 5 ≤ k) (hn : N = R.b^k) (i : Nat) (hi : i ≤ 2*N) :
    R.s i ≤ R.D*k+1 := by
  have d := R.low
  have a := R.base
  by_cases h : i < 2*N
  · have := R.digitUnder (d:=2) (k:=k) (x:=i) (by omega) (by omega)
    omega
  have p := R.prefixSum 2 k 0 (R.pow_pos k)
  rw [← hn,Nat.add_zero,R.small 2 (by omega),R.s_zero,show 2*N = i by omega] at p
  have := Nat.mul_le_mul_left R.D hk
  omega

set_option maxHeartbeats 2400000 in
theorem costInterior {k N : Nat} (hn : N = R.b^k) (hk : 5 ≤ k) (i : Nat) (l : i ≤ (2*R.D+1)*N) :
    R.s i ≤ R.D*k+R.D := by
  have p : 0 < N := hn.symm ▸ R.pow_pos _
  have d := R.low
  have z := R.base
  by_cases g : i = (2*R.D+1)*N
  · have r := R.prefixSum (2*R.D+1) k 0 (R.pow_pos _)
    rw [← hn,Nat.add_zero,← g,R.s_zero] at r
    have f := R.digit 1 R.D (by omega)
    rw [Nat.mul_one,show R.b+R.D = 2*R.D+1 by omega,R.small 1 (by omega)] at f
    have := Nat.mul_le_mul_left R.D hk;omega
  have u : i/N < 2*R.D+1 := (Nat.div_lt_iff_lt_mul p).mpr (by omega)
  have w := R.splitDigit i k
  have m := R.lowDigits k (i%N) (by rw [← hn];exact Nat.mod_lt _ p)
  rw [← hn] at w
  by_cases small : i/N < R.b
  · rw [R.small _ small] at w;omega
  have e := R.digit 1 (i/N-R.b) (by omega)
  rw [Nat.mul_one,Nat.add_sub_of_le (by omega),R.small 1 (by omega)] at e
  omega

set_option maxHeartbeats 2400000 in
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
  diag : ∀ i < M, 0 ≤ v i → v i < M → v (i+1)+R.s i = (R.F (v i).toNat:Int)+1
  phase : ∀ i ≤ M, R.EqD (v i) i
  above : ∀ i < M, v i < 0 → v (i+1)+R.s i+R.F (-1-v i).toNat = ((R.D*k:Nat):Int)-1
  reset : ∀ i < M, (M:Int) ≤ v i → 1 ≤ v (i+1) ∧ v (i+1) ≤ ((3*(R.D*k):Nat):Int)
  tiny : ∀ i < M, (M:Int) ≤ v i → k = R.k₀ → M = R.b^k → v (i+1) ≤ R.H
  lower : ∀ i ≤ M, -1-(U:Int) ≤ v i
  last : v M ≤ M

set_option maxHeartbeats 2400000 in
theorem Track.restart {R : Radix} {k M U : Nat} {v : Nat → Int} (h : R.Track k M U v)
    (i : Nat) (hi : i < M) (outside : v i < 0 ∨ (M:Int) ≤ v i) :
    v (i+1) ≤ ((3*(R.D*k):Nat):Int) ∧ (k = R.k₀ → M = R.b^k → v (i+1) ≤ R.H) := by
  rcases outside with a|a
  · have t := h.above i hi a
    have p := Nat.mul_le_mul_left R.D R.k₀_bounds.2.1
    unfold H
    refine ⟨by omega,?_⟩
    intro hk _
    subst k;omega
  exact ⟨(h.reset i hi a).2,h.tiny i hi a⟩
end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

variable {R} {k N c M K e U : Nat}

set_option maxHeartbeats 2400000 in
theorem makeTrack {s : R.Setup k N c M K e U} {y : Nat → Int} (tr : TraceBounds s y)
    (d : Nat) (hd : M+N ≤ d) (limit : d ≤ (2*R.D+1)*N)
    (ph : R.EqD d ((c:Int)+1))
    (cost : ∀ i < M, R.s (d-1-i)+R.s i = R.D*k+c)
    (endpt : R.s (d-M) = 1)
    (tiny : M = N → d = 2*N) :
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

    have t := R.pairedState (c:=c) hq c1.1 c1.2 (i:=((M:Int)-1-v i).toNat) (by omega)
    rw [← a,show M-1-((M:Int)-1-v i).toNat = (v i).toNat by omega] at t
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
    rw [← hq,← a,show M+t = (v i).toNat by unfold t;omega,R.small c (by omega)] at f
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
    rw [Nat.mul_sub,show R.D*3 = 3*R.D by omega] at small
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
    have := Nat.mul_le_mul_left R.D (by rw [base];exact R.k₀_bounds.2.1 : k ≤ 6)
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

namespace ZeroCycle.Short.Radix
variable (R : Radix)

structure Back (H U N A c : Nat) (g : Nat → Nat) : Prop where
  last : g N = A
  low : ∀ i ≤ N, H ≤ g i
  high : ∀ i ≤ N, g i ≤ U
  step : ∀ i < N, ∀ x ≤ g (i+1), R.EqD x ((i:Int)-c-1) → R.F x+c ≤ g i+R.s i

set_option maxHeartbeats 2400000 in
theorem back {H U N A c : Nat} (l : H ≤ A) (sm : U < R.b^4) (hn : N < R.b^4) (hc : c ≤ 1)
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

set_option maxHeartbeats 2400000 in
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
  have limits (i : Nat) : H ≤ f i ∧ f i ≤ U ∧ (c ≤ (R.s (i/N):Int) → f i ≤ A) := by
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
  change (i:Int) = ((R.s (i/N):Int)+(i%N:Nat))+_ at q
  have wrap (h : i%N+1 = N) : x ≤ A := by
    have pp : 1 ≤ (i+1)/N := (Nat.le_div_iff_mul_le pos).mpr (by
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
  have nn : c ≤ (R.s (i/N):Int) := by omega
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
  change R.s (N-1-i%N)+_ = _ at k
  have := sm x lim
  unfold F
  omega
set_option maxHeartbeats 2400000 in
theorem revOne : R.Rev 1 R.M (2*R.M+2*R.D) true ∧ R.Rev 1 (2*R.M) (2*R.B) true := by
  have t := (R.checked).2
  simp only [rcheck,Bool.and_eq_true,decide_eq_true_eq] at t
  unfold ZeroCycle.Short.B at t
  rw [← R.base] at t
  obtain ⟨⟨⟨a,c⟩,e⟩,g⟩ := t
  have l := R.squareLarge
  have s := R.Blarge
  have u := R.Llarge
  have := R.low
  constructor
  · refine R.makeRev (n:=2) (A:=R.M+4*R.D-3) (by omega) ?_ (by omega) (by omega)
      (by change R.M < _;omega) ?_ ?_
    · intro x hx
      by_cases low : x < R.M
      · exact R.lowDigits 2 x low
      have f := R.prefixSum 1 2 (x-R.M) (by change _ < R.M;omega)
      change R.s (1*R.M+_) = _ at f
      rw [Nat.one_mul,Nat.add_sub_of_le (by omega),R.small 1 R.nontriv] at f
      have g := R.s_div (x-R.M)
      have := R.base
      have := Nat.mod_lt (x-R.M) R.pos
      have t := (Nat.div_lt_iff_lt_mul R.pos).mpr (by omega : x-R.M < 4*R.b)
      rw [R.small ((x-R.M)/R.b) (by omega)] at g
      omega
    · exact scan_ok a (by omega) (Nat.zero_add _)
    exact scan_ok c (by omega) (Nat.zero_add _)
  apply R.makeRev (n:=3) (A:=4*R.M) (by omega) (by intro x hx;exact R.lowDigits 3 x (by change _ < R.B;omega))
    (by omega) (by omega) (by change R.B < _;omega)
  · exact scan_ok e (by omega) (Nat.zero_add _)
  exact scan_ok g (by omega) (Nat.zero_add _)

end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
theorem powPivot {C : Int} {flag : Bool} {H L U : Nat} (a : Nat)
    (start : H ≤ R.b^a+L) (cap : ((R.D*a:Nat):Int)+C ≤ L)
    (r : R.Rev (C+1) L U flag) : R.Rev C H (R.b^a+U) flag := by
  apply R.pivotRev start _ (by rw [R.powSum];exact r)
  intro x hx
  have := R.lowDigits a x hx
  unfold F
  omega

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
theorem levelEq (n : Nat) : level n+n+10 = 16*2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [level,Nat.pow_succ];omega

set_option maxHeartbeats 2400000 in
theorem alignedLarge (n : Nat) (hn : n ≤ R.D+1) :
    R.Rev ((n:Int)+1) R.M (R.b^(level n)) true := by
  induction n with
  | zero =>
    have a := R.double (by decide : 3 < 6)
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
    apply R.boost (u:=level n) (j:=j) l (by unfold j;omega) (by unfold j;rw [level];omega)
    · unfold j
      rw [Nat.mul_add R.D,Nat.mul_left_comm R.D 2]
      omega
    · have t := R.scaledGrowth (by omega : 0 < n+2) size
      have q := R.pow_mono (by unfold j;rw [level];omega : n+2+1 ≤ level (n+1)-j)
      omega
    · rw [show (n.succ:Int)+1-1 = (n:Int)+1 by omega]
      exact ih (by omega)

set_option maxHeartbeats 2400000 in
theorem bigAligned : R.Rev ((R.D:Int)+2) R.M (R.b^(2^(R.D+5))) true := by
  have h := R.alignedLarge (R.D+1) (by omega)
  apply R.revMono h (by omega) (by omega)
  apply R.pow_mono
  have e := levelEq (R.D+1)
  rw [show R.D+5 = R.D+1+4 by omega,Nat.pow_add]
  omega

end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
theorem narrow (p : Nat) (l : 3 ≤ p) (u : p < 18) :
    R.Rev 1 (R.D*(p+1)) (R.b^p) true := by
  have a := R.low
  have d := R.squareLarge
  have s := R.Blarge
  have g := R.Llarge
  have t : R.B ≤ R.b^p := R.pow_mono l
  by_cases small : R.D*(p+1) ≤ R.M
  · exact R.revMono R.revOne.1 (by omega) small (by omega)
  have strict : 3 < p := by
    by_cases z : p = 3
    · subst p;omega
    omega
  have := R.double strict
  unfold B at s
  by_cases medium : R.D*(p+1) ≤ 2*R.M
  · exact R.revMono R.revOne.2 (by omega) medium (by unfold B;omega)
  change 6*R.M ≤ R.B at s
  have e := Nat.mul_le_mul_left R.D (by omega : p+1 ≤ 18)
  have hi : 14 ≤ p := by
    by_cases z : p+1 ≤ 14
    · have := Nat.mul_le_mul_left R.D z;omega
    omega
  have two : R.Rev 2 R.M (R.b^11) true := by
    apply R.boost (u:=3) (j:=7) (by decide) (by decide) (by decide)
    · omega
    · change R.D*11+2+2 < R.b^4;omega
    exact R.revMono R.revOne.1 (by omega) (by omega) (by change _ ≤ R.B;omega)
  have q := R.powPivot (C:=1) (H:=R.D*(p+1)) 3 (by change _ ≤ R.B+R.M;omega) (by omega) two
  exact R.revMono q (by omega) (by omega) (by have := R.double (by omega : 11 < p);have := R.pow_mono (by decide : 3 ≤ 11);omega)

set_option maxHeartbeats 2400000 in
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
  apply R.boost (u:=p+1) (j:=j) (by omega) (by unfold j;omega) (by unfold j;omega)
  · unfold j
    rw [Nat.mul_succ R.D (2*(p+1)),Nat.mul_left_comm R.D 2]
    omega
  · have e := R.linearGrowth p (by omega)
    have q := R.scaledGrowth (by omega : 0 < p) (by omega : 6*p < R.b^p)
    have := R.pow_mono (by unfold j;omega : p+1 ≤ 6*p-j)
    omega
  exact s

set_option maxHeartbeats 2400000 in
theorem alignedPower (p : Nat) (hp : 2 ≤ p) : R.Rev 1 (R.b^p) (R.b^(6*p)) true := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    have d := R.squareLarge
    by_cases e : p = 2
    · subst p
      have w : 2*R.B < R.b^(6*2) := R.double (by decide : 3 < 6*2)
      have := R.Blarge
      exact R.revMono R.revOne.1 (by omega) (Nat.le_refl _) (by omega)
    apply R.smallRevStep _ (by omega)
    have := Nat.mul_le_mul_left R.D (by omega : p ≤ p+1)
    by_cases short : p < 18
    · exact R.revMono (R.narrow p (by omega) short) (by omega) (by omega) (by omega)
    apply R.revMono (ih (p/6) (by omega) (by omega)) (by omega)
    · have := R.logBudget p (by omega);omega
    have := R.pow_mono (by omega : 6*(p/6) ≤ p)
    omega

set_option maxHeartbeats 2400000 in
theorem carryAligned (p : Nat) (hp : 3 ≤ p) :
    R.Rev 1 (R.D*(p+1)) (R.b^p) true := by
  by_cases h : p < 18
  · exact R.narrow p hp h
  apply R.revMono (R.alignedPower (p/6) (by omega)) (by omega) (R.logBudget p (by omega))
  have := R.pow_mono (by omega : 6*(p/6) ≤ p)
  omega
end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
theorem boostFour {H u : Nat} {c : Int} (hu : 4 ≤ u) (hc : c ≤ 2*R.D+1)
    (h : R.Rev (c-1) H (R.b^u) false) : R.Rev c H (R.b^(4*u)) false := by
  have d := R.low
  apply R.boost (u:=u) (j:=2*u+3) (by omega) (by omega) (by omega) _ _ h
  · rw [Nat.mul_add R.D,Nat.mul_left_comm R.D 2]
    omega
  have a := R.linearGrowth u (by omega)
  have p := R.scaledGrowth (by omega : 0 < u) (by omega : 4*u+3 < R.b^u)
  have q := R.pow_mono (by omega : u+1 ≤ 4*u-(2*u+3))
  rw [Nat.mul_add R.D] at p
  omega

set_option maxHeartbeats 2400000 in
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
    have w := Nat.le_mul_of_pos_left n (Nat.pow_pos (by decide : 0 < 4) (n := j))
    rw [Nat.pow_succ 4,Nat.mul_comm (4^j),Nat.mul_assoc]
    apply R.boostFour (by omega) (by omega)
    rw [show (j.succ:Int)-(R.D*n:Nat)-1 = (j:Int)-(R.D*n:Nat) by omega]
    exact ih (by omega)

set_option maxHeartbeats 2400000 in
theorem largeLength {m : Nat} (hm : R.B ≤ m) :
    let n := m/(4*R.D)
    4 ≤ n ∧ R.D*(m+3) ≤ R.b^n ∧ R.D*n+2*R.D+1+n+4 ≤ m ∧ 8 ≤ m := by
  let n := m/(4*R.D)
  have d := R.low
  have l := R.base
  have big := R.Blarge
  have sm := R.squareLarge
  have p : 0 < 4*R.D := by omega
  have h : 5 ≤ n := (Nat.le_div_iff_mul_le p).mpr (by omega)
  have a : m < (n+1)*(4*R.D) := (Nat.div_lt_iff_lt_mul p).mp
    (by change n < n+1;omega)
  have c := Nat.mul_le_mul_left n d
  have e : n*(4*R.D) ≤ m := (Nat.le_div_iff_mul_le p).mp (Nat.le_refl _)
  have f : m+3 ≤ R.b*(4*n+7) := by
    rw [l]
    linarith only [a,d,Nat.zero_le n]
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

set_option maxHeartbeats 2400000 in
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
  have w := R.coarse (n:=n) hn g j (Nat.le_refl _)
  change R.Rev ((j:Int)-(R.D*n:Nat)) _ _ false at w
  rw [show (j:Int)-(R.D*n:Nat) = 2*R.D+1 by unfold j;omega] at w
  have r := R.powPivot (C:=2*R.D) (H:=X) (m+1)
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

namespace ZeroCycle.Short

def carryTick (d K i r : Nat) :=
  let j := K-1-i
  max (K-2) (upper d (d+1) (r-1) j) - ds (d+1) j

def carryLimit (d l u : Nat) :=
  min ((d-1)*(d*(l-u))) (if u = 2 then (d+1)^2+2*d else (d+1)^u-1)

def carryTest (d l h u : Nat) :=
  let L := carryLimit d l u
  decide (L < (d+1)^4) && decide (scan (carryTick d (d*h)) L (d*h) 0 0 ≤ L)

def shortTests (d : Nat) :=
  carryTest d 4 4 2 && carryTest d 5 9 2 && carryTest d 10 17 3 &&
  carryTest d 18 26 4 && carryTest d 27 32 4 &&
  decide ((d+1)^3+2*(d+1)^2+2*d+1 ≤ (d-1)*(d*28))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem carryTests (d : Nat) (hd : 5 ≤ d) (hu : d ≤ 15) : shortTests d = true := by
  rcases (show d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 by omega) with
    h|h|h|h|h|h|h|h|h|h|h <;> subst d <;> decide +kernel

namespace Radix
variable (R : Radix)

def Guard (k : Nat) :=
  ∃ (U u : Nat) (f : Nat → Nat), U+1 ≤ R.b^k ∧ (∀ x < U, R.s x ≤ R.D*u) ∧
    U ≤ (R.D-1)*(R.D*(k-u)) ∧ u ≤ k ∧
    (∀ i < R.D*k, f i ≤ U ∧ R.D*k ≤ f i+2+R.s i) ∧
    ∀ i, i+1 < R.D*k → ∀ x < f (i+1), R.EqD x i → R.F x ≤ f i+R.s i

set_option maxHeartbeats 2400000 in
theorem finiteGuard {l h u k : Nat} (lo : l ≤ k) (hi : k ≤ h) (hk : 4 ≤ k) (hu : u ≤ 4)
    (test : carryTest R.D l h u = true) (r : h ≤ 32) : R.Guard k := by
  let U := carryLimit R.D l u
  simp only [carryTest,Bool.and_eq_true,decide_eq_true_eq] at test
  have p := R.pow_mono hk
  have d := R.low
  have a := R.base
  have g := R.Blarge
  have m := R.squareLarge
  have bnd := R.Llarge
  have fits : U < R.b^4 := by rw [a];exact test.1
  have e : U ≤ (R.D-1)*(R.D*(k-u)) := Nat.le_trans (Nat.min_le_left _ _)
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
    have h : x < (if u = 2 then R.b^2+2*R.D else R.b^u-1) := by
      unfold U carryLimit at hx
      rw [← R.base] at hx
      omega
    by_cases t : u = 2
    · rw [if_pos t] at h
      subst u
      by_cases sm : x < R.b^2
      · exact R.lowDigits _ _ sm
      have v := R.prefixSum 1 2 (x-R.b^2) (by change _ < R.M;unfold M at *;omega)
      rw [Nat.one_mul,Nat.add_sub_of_le (by omega),R.small 1 R.nontriv] at v
      have j := R.s_div (x-R.b^2)
      have q := (Nat.div_lt_iff_lt_mul R.pos).mpr (by omega : x-R.b^2 < 2*R.b)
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

set_option maxHeartbeats 2400000 in
theorem smallGuard {k : Nat} (hk : 4 ≤ k) (le : k ≤ 32) : R.Guard k := by
  have p := carryTests R.D R.low R.maxD
  simp only [shortTests,Bool.and_eq_true] at p
  obtain ⟨⟨⟨⟨⟨a,c⟩,e⟩,g⟩,h⟩,_⟩ := p
  by_cases z : k ≤ 4
  · exact R.finiteGuard hk z hk (by decide) a (by decide)
  by_cases w : k ≤ 9
  · exact R.finiteGuard (by omega) w hk (by decide) c (by decide)
  by_cases v : k ≤ 17
  · exact R.finiteGuard (by omega) v hk (by decide) e (by decide)
  by_cases s : k ≤ 26
  · exact R.finiteGuard (by omega) s hk (by decide) g (by decide)
  exact R.finiteGuard (by omega) le hk (by decide) h (by decide)
end Radix
end ZeroCycle.Short

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
theorem guardOfRev {U u k : Nat} (h : R.Rev (-1) (R.D*k) U true)
    (room : U+2 ≤ R.b^k) (digits : U+1 ≤ R.b^u)
    (gap : U+1 ≤ (R.D-1)*(R.D*(k-u))) (short : u ≤ k) : R.Guard k := by
  obtain ⟨f,g⟩ := h (-1) (by decide)
  refine ⟨U+1,u,fun i => f i+1,by omega,fun x hx => R.lowDigits _ _ (by omega),
    gap,short,?_,?_⟩
  · intro i _;have := g i;dsimp only;omega
  intro i _ x hx ph
  dsimp only at hx ⊢
  have := (g i).2.2 x (by omega) (fun _ => by rw [show (i:Int)-(-1)-1 = i by omega];exact ph)
  omega

set_option maxHeartbeats 2400000 in
theorem moderate {k : Nat} (hk : 33 ≤ k) (e : R.D*k ≤ R.B) : R.Guard k := by
  have g := carryTests R.D R.low R.maxD
  simp only [shortTests,Bool.and_eq_true,decide_eq_true_eq] at g
  have gap := g.2
  rw [← R.base] at gap
  have a := R.powPivot (C:=-1) (H:=R.D*k) 3 (by change R.D*k ≤ R.B+_;omega)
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

set_option maxHeartbeats 2400000 in
theorem carryLength (k p : Nat) (low : 3 ≤ p) (h : R.b^p ≤ R.D*k) : 8*(p+2)+2 ≤ k := by
  by_cases small : p = 3
  · subst p
    change R.B ≤ _ at h
    have g := R.Blarge
    have m := R.squareLarge
    exact Nat.le_of_mul_le_mul_left (by omega : R.D*42 ≤ R.D*k) R.dPos
  have d := R.base
  have e := R.pow_pos (p-1)
  have t : R.b*R.b^(p-1) = R.b^p := by
    rw [Nat.mul_comm,← Nat.pow_succ,show (p-1).succ = p by omega]
  have m : k > R.b^(p-1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=R.D)
    have q := congrArg (fun x => x*R.b^(p-1)) d

    rw [Nat.succ_mul] at q
    omega
  have := R.linearGrowth (p-1) (by omega)
  omega

set_option maxHeartbeats 2400000 in
theorem gapArithmetic (k p : Nat) (l : 8*(p+2)+2 ≤ k) :
    (R.b+1)*(R.D*k)+2 ≤ 2*((R.D-1)*(R.D*(k-(p+2)))) := by
  have d := R.low
  have q := R.base
  have a := Nat.mul_le_mul_left R.D l
  have b1 := Nat.mul_le_mul_left (R.D-4) a
  have b2 := Nat.mul_le_mul_right (R.D*(p+2)) (by omega : 2*(R.D-1) ≤ 8*(R.D-4))
  have t := Nat.le_mul_of_pos_left (R.D*2) (by omega : 0 < R.D-4)
  rw [Nat.mul_add R.D, Nat.mul_left_comm R.D 8,Nat.mul_add (R.D-4),
    Nat.mul_left_comm (R.D-4) 8] at b1
  rw [Nat.mul_assoc 2,Nat.mul_assoc 8] at b2
  rw [Nat.mul_sub R.D k (p+2),Nat.mul_sub (R.D-1) (R.D*k) (R.D*(p+2))]
  rw [Nat.sub_mul R.D 4 (R.D*k)] at b1
  rw [Nat.sub_mul R.D 1 (R.D*k),Nat.one_mul,q,Nat.add_mul,Nat.add_mul]
  omega

set_option maxHeartbeats 2400000 in
theorem guards (k : Nat) (hk : 4 ≤ k) : R.Guard k := by
  by_cases tiny : k ≤ 32
  · exact R.smallGuard hk tiny
  by_cases sm : R.D*k ≤ R.B
  · exact R.moderate (by omega) sm
  obtain ⟨p,l,r⟩ := R.ilog (R.D*k) (Nat.mul_pos R.dPos (by omega))
  have low : 3 ≤ p := by
    by_cases t : p+1 ≤ 3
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
  have aux {P : Nat} (small : R.D*k ≤ P) (hi : P ≤ R.b^(p+1)) (s : R.s P ≤ 2)
      (slope : 2*(P+R.b^p) ≤ (R.b+1)*(R.D*k)) : R.Guard k := by
    apply R.guardOfRev (k:=k) (U:=P+R.b^p) (u:=p+2) _ (by omega) (by omega) (by omega) (by omega)
    apply R.pivotRev (by omega : R.D*k ≤ P+R.D*(p+1))
    · intro x hx
      have := R.lowDigits (p+1) x (by omega)
      unfold F;omega
    exact R.revMono g (by omega) (Nat.le_refl _) (Nat.le_refl _)
  by_cases lt : R.D*k ≤ 2*R.b^p
  · have u := R.prefixSum 2 p 0 w
    rw [Nat.add_zero,R.small 2 (by omega),R.s_zero,Nat.add_zero] at u
    have m := Nat.mul_le_mul (by omega : 6 ≤ R.b+1) l
    exact aux lt (by omega) (by omega) (by omega)
  have m := Nat.mul_le_mul_left (R.b+1) (by omega : 2*R.b^p ≤ R.D*k)
  rw [Nat.mul_left_comm (R.b+1) 2,Nat.add_mul] at m
  have pwr : R.b*R.b^p = R.b^(p+1) := by rw [Nat.mul_comm,← Nat.pow_succ]
  exact aux (Nat.le_of_lt r) (Nat.le_refl _) (by rw [R.powSum];omega) (by omega)
end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
theorem leftDigits {p k t : Nat} (ht : p*R.b^k ≤ t) (hc : t < (p+1)*R.b^k) :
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

set_option maxHeartbeats 2400000 in
theorem nextAligned {v : Nat → Nat} {l i : Nat} (h : R.Follows v l) (hl : l ≤ i)
    (al : R.EqD (v i) i) (ok : R.s i ≤ R.F (v i)+1) : R.EqD (v (i+1)) (i+1:Nat) := by
  have g := h i hl
  obtain ⟨m,e⟩ := al
  obtain ⟨q,t⟩ := R.sDiff i
  obtain ⟨r,u⟩ := R.sDiff (v i)
  unfold F at *
  exact ⟨m+m+r-q,by rw [Int.mul_sub,Int.mul_add,Int.mul_add];omega⟩

set_option maxHeartbeats 2400000 in
theorem along {v : Nat → Nat} {l t i : Nat} (h : R.Follows v l) (hl : l ≤ t)
    (al : R.EqD (v t) t) (hi : t ≤ i) (safe : R.Safe v t i) : R.EqD (v i) i := by
  induction hi with
  | refl => exact al
  | @step j hj ih =>
    change t ≤ j at hj
    exact R.nextAligned h (by omega) (ih (fun s a u => safe s a (by omega))) (safe _ hj (by omega))

set_option maxHeartbeats 2400000 in
theorem prepend {v : Nat → Nat} {t i : Nat} (h : R.s t ≤ R.F (v t)+1) (q : R.Safe v (t+1) i) :
    R.Safe v t i := by
  intro j l u
  by_cases e : j = t
  · exact e.symm ▸ h
  exact q j (by omega) u

end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

def Recovered (v : Nat → Nat) (l n : Nat) :=
  ∃ t, l ≤ t ∧ t ≤ n ∧ t ≤ v t ∧ R.Safe v l t

set_option maxHeartbeats 2400000 in
theorem backStep {v : Nat → Nat} {t n : Nat} (h : R.s t ≤ R.F (v t)+1)
    (g : R.Recovered v (t+1) n) : R.Recovered v t n := by
  obtain ⟨i,l,u,a,s⟩ := g
  exact ⟨i,by omega,u,a,R.prepend h s⟩

set_option maxHeartbeats 2400000 in
theorem finishAt {v : Nat → Nat} {t n : Nat} (l : t ≤ n) (a : t ≤ v t) :
    R.Recovered v t n := ⟨t,by omega,l,a,fun i h h' => by omega⟩

set_option maxHeartbeats 2400000 in
theorem carryEnd {k p C l U u : Nat} {v : Nat → Nat}
    (hp : R.s (p+1) = R.s p+1) (hc : C = (p+1)*R.b^k)
    (hs : R.Follows v l) (hl : l ≤ C) (hbound : C ≤ v C+U) (ha : R.EqD (v C) C)
    (room : U+1 ≤ R.b^k) (digits : ∀ x < U, R.s x ≤ R.D*u)
    (gap : U ≤ (R.D-1)*(R.D*(k-u))) (short : u ≤ k) (len : R.D ≤ R.b^k) :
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
      have d := R.leftDigits (p:=p) (k:=k) (t:=v (C+j)) (by omega) (by omega)
      rw [← hc] at d
      change R.s (v (C+j))+R.s x = _ at d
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

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
theorem beforeCarry {k p C l U t j u : Nat} {v : Nat → Nat} {f : Nat → Nat}
    (hp : R.s (p+1) = R.s p+1) (hc : C = (p+1)*R.b^k)
    (hs : R.Follows v l) (hl : l ≤ t) (ht : t+j = C) (bound : C ≤ v t+f j)
    (al : R.EqD (v t) t) (size : ∀ i ≤ j, f i ≤ U)
    (step : ∀ i < j, ∀ x < f (i+1), R.EqD x i → R.F x ≤ f i+R.s i)
    (room : U+1 ≤ R.b^k) (digits : ∀ x < U, R.s x ≤ R.D*u)
    (gap : U ≤ (R.D-1)*(R.D*(k-u))) (short : u ≤ k) (len : R.D ≤ R.b^k) :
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
    have a := R.leftDigits (p:=p) (k:=k) (t:=v t) (by omega) (by omega)
    have d := R.leftDigits (p:=p) (k:=k) (t:=t) (by omega) (by omega)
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
    exact R.backStep safe (ih (t:=t+1) (by omega) (by omega) (by rw [hs t hl];omega)
      (R.nextAligned hs hl al safe) (fun i a => size i (by omega)) (fun i a => step i (by omega)))

set_option maxHeartbeats 2400000 in
theorem largeLoss {k p C l t j : Nat} {v : Nat → Nat} (hk : 4 ≤ k)
    (hp : R.s (p+1) = R.s p+1) (hc : C = (p+1)*R.b^k)
    (hs : R.Follows v l) (hl : l ≤ t) (ht : t+j = C) (bound : C+R.s j+2 ≤ v t+R.D*k) (hj : j < R.D*k)
    (al : R.EqD (v t) t) : R.Recovered v t (C+R.b^k) := by
  obtain ⟨U,u,f,room,digits,gap,short,size,step⟩ := R.guards k hk
  have len : R.D ≤ R.b^k := by
    have := R.pow_mono (by omega : 1 ≤ k)
    rw [Nat.pow_one] at this
    have := R.base
    omega
  have := size j hj
  exact R.beforeCarry (f:=f) hp hc hs hl ht (by omega) al
    (fun i hi => (size i (by omega)).1)
    (fun i hi => step i (by omega)) room digits gap short len

set_option maxHeartbeats 2400000 in
theorem smallLoss {p C l t j : Nat} {v : Nat → Nat} (hp : R.s (p+1) = R.s p+1)
    (hc : C = (p+1)*R.b^3) (hs : R.Follows v l) (hl : l ≤ t) (ht : t+j = C)
    (bound : t ≤ v t+R.D) (al : R.EqD (v t) t) (hj : j < R.D) :
    R.Recovered v t (C+R.b^3) := by
  let f := fun i : Nat => if i = 0 then 2*R.D else R.D+i
  have d := R.low
  have q := R.base
  have m := R.squareLarge
  have g := R.Blarge
  change 6*R.M ≤ R.b^3 at g
  apply R.beforeCarry (U:=2*R.D) (u:=2) (f:=f) hp hc hs hl ht _ al _ _ (by omega) _ _ (by omega) (by omega)
  · unfold f; split <;> omega
  · intro i hi;unfold f;split <;> omega
  · intro i hi x hx a
    unfold f at *
    rw [if_neg (by omega : i+1 ≠ 0)] at hx
    have p : R.EqD x ((R.D+i:Nat):Int) := by
      obtain ⟨n,e⟩ := a
      exact ⟨n-1,by rw [Int.mul_sub,Int.mul_one];omega⟩
    have l := R.monotone p (by omega) (by omega)
    rw [R.small i (by omega)]
    by_cases z : i = 0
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
  rw [show 3-2 = 1 by decide,Nat.mul_one]
  omega

end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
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
  change R.s t+R.s j = _ at a
  have e := hs t hl
  unfold F at e
  have size := R.low
  have hk : 3 ≤ k := by
    by_cases l : k ≤ 2
    · have := Nat.mul_le_mul_left R.D l;omega
    omega
  have g : R.Recovered v (t+1) (C+R.b^k) := by
    by_cases small : k = 3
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
      exact R.smallLoss hp (C:=C) rfl hs (by omega) (j:=j) (by unfold j C;omega)
        p' next (by unfold j C;omega)
    exact R.largeLoss (by omega : 4 ≤ k) hp (C:=C) rfl hs (by omega : start ≤ t+1)
      (j:=j) (by unfold j C;omega) (by unfold C;omega) (by unfold j C;omega) next
  obtain ⟨i,l,u,q,s⟩ := g
  unfold C at u
  exact ⟨i,l,by omega,q,R.prepend hsafe s⟩

set_option maxHeartbeats 2400000 in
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

namespace ZeroCycle.Short.Radix
variable (R : Radix)

variable {R} {k N c M K e U : Nat} {y : Nat → Int}

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
theorem outerTrack {s : R.Setup k N R.D M K e U} (tr : TraceBounds s y) :
    R.Track k M U (fun i => (M:Int)-1-y ((2*R.D+1)*N-i)) := by
  have p := R.low
  have d := R.base
  have l := s.bounds
  have eq := s.hm
  have q : (2*R.D+1)*N = 2*M+N := by rw [Nat.succ_mul,Nat.mul_assoc,← eq]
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

set_option maxHeartbeats 2400000 in
theorem pathStart (l x : Nat) : R.path l x l = x := by
  cases l with
  | zero => rfl
  | succ l => rw [path,if_pos (by omega)]

def Inside (v : Nat → Int) (M : Nat) (i : Nat) := 0 ≤ v i ∧ v i < M

set_option maxHeartbeats 2400000 in
theorem force {d m l M : Nat} {v : Nat → Int} (eq : M = d*R.b^m) (hd : d ≤ R.D)
    (h : ∀ i, l ≤ i → i < M → Inside v M i → v (i+1)+R.s i = (R.F (v i).toNat:Int)+1)
    (ready : R.EqD (v l) l) (hl : l ≤ M) (hc : (l:Int) ≤ v l) :
    ∃ i, l ≤ i ∧ i ≤ M ∧ (M:Int) ≤ v i := by
  let w := R.path l (v l).toNat
  have f : R.Follows w l := by
    intro i hi
    unfold w
    rw [path,if_neg (by omega)]
  have p : w l = (v l).toNat := R.pathStart _ _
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

namespace ZeroCycle.Short.Radix
variable (R : Radix)

variable {R} {k M U c l : Nat} {v : Nat → Int}

set_option maxHeartbeats 2400000 in
theorem Track.forced (h : R.Track k M U v) (eq : M = c*R.b^k)
    (hc : c ≤ R.D) (hl : l ≤ M) (p : (l:Int) ≤ v l) :
    ∃ i, l ≤ i ∧ i ≤ M ∧ (M:Int) ≤ v i :=
  R.force eq hc (fun i _ hi a => h.diag i hi a.1 a.2) (h.phase _ hl) hl p

set_option maxHeartbeats 2400000 in
theorem Track.suffix (h : R.Track k M U v) (eq : M = c*R.b^k)
    (hc : c ≤ R.D) (final : Inside v M M) :
    ∃ j, 1 ≤ j ∧ j ≤ M ∧ (∀ i, j ≤ i → i ≤ M → Inside v M i) ∧
      v j ≤ ((3*(R.D*k):Nat):Int) ∧ (k = R.k₀ → M = R.b^k → v j ≤ R.H) ∧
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

set_option maxHeartbeats 2400000 in
theorem Track.single (h : R.Track k M U v) (eq : M = R.b^k) (hk : 5 ≤ k)
    (small : k = R.k₀) : v M = M ∨ v M ≤ R.H := by
  by_cases inside : Inside v M M
  · obtain ⟨j,_,a,_,_,f,g,p,t⟩ := h.suffix (c:=1) (by rw [Nat.one_mul,eq])
      R.dPos inside
    have bnd := R.longLag (n:=k) g p (by have := f small eq;omega) (.inl t) a (by omega)
    have := bnd.2 eq
    omega
  unfold Inside at inside
  have := h.last
  omega

set_option maxHeartbeats 2400000 in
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

namespace ZeroCycle.Short.Radix
variable (R : Radix)

variable {R} {k N c M K e U : Nat}

set_option maxHeartbeats 2400000 in
theorem Setup.tailTime (s : R.Setup k N c M K e U) : N ≤ (2*R.D+1)*N ∧ N < R.U K := by
  have p := Nat.le_mul_of_pos_left N (show 0 < 2*R.D+1 by omega)
  have := s.time
  omega

set_option maxHeartbeats 2400000 in
theorem Setup.lastDigit (s : R.Setup k N c M K e U) : R.s N = 1 := by rw [s.hn,R.powSum]

set_option maxHeartbeats 2400000 in
theorem tailUpdate {s : R.Setup k N c M K e U} {y : Nat → Int} (tr : TraceBounds s y)
    (i j : Nat) (eq : i+j+1 = N) (_neg : y (i+1) < M)
    (w : Nat) (hw : (w:Int) = M-1-y (i+1)) (small : w < N) :
    (M:Int)-1-y i = (R.F w:Int)-(R.s j+(c-1):Nat) := by
  have mn := s.bounds
  have c' := s.hc
  have cl := R.dPos
  have h := s.hn
  have g := R.complement k j (by omega)
  rw [show R.b^k-1-j = i by omega] at g
  have u := R.pairedState (c:=c) s.hn (by omega) (by omega) w (by rw [← s.hm];omega)
  rw [← s.hm,show M-1-w = (y (i+1)).toNat by omega] at u
  have := s.tailTime
  rw [tr.steps i (by omega)]
  unfold update F
  rw [if_pos (by omega : 0 ≤ y (i+1))]
  omega

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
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
  have aux (j : Nat) (hj : j ≤ N) : f j (w j) ∨ j = 0 ∧ y N = -1 := by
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
      have l := R.lowInclusive (x:=i+e) (by have := s.hk;omega : 1 ≤ k) (by omega)
      change f (j+1) ((M:Int)-1-y i).toNat
      rcases ih (by omega) with r|⟨e',u⟩
      · have bnd := a.2.1 _ r
        have t : w j = ((M:Int)-1-y (i+1)).toNat := by unfold w;rw [hi]
        by_cases low : y (i+1) < M
        · have eqw : (w j:Int) = M-1-y (i+1) := by omega
          have he := tailUpdate tr i j eq low _ eqw (by omega)
          by_cases z : (M:Int)-1-y i < 0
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
      rw [if_neg (by decide),show (-1-(-1:Int)).toNat = 0 by decide,R.s_zero]
      apply g.1;omega
  have r := (aux (N-t) (by omega)).resolve_right (by omega)
  have u := (hf _ (Nat.zero_le _)).2.1 _ r
  unfold w at u
  rw [show N-(N-t) = t by omega] at u
  omega
end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

def offset (c k : Nat) := c*R.b^(k-1)

variable {R} {k N c M K e U : Nat}

set_option maxHeartbeats 2400000 in
theorem Setup.offsetTime (s : R.Setup k N c M K e U) :
    R.offset c k + R.b^(k-1) ≤ N := by
  have h := s.hk
  have d := R.low
  have := s.hc
  have m := Nat.mul_le_mul_right (R.b^(k-1)) (by have := R.base;omega : c+1 ≤ R.b)
  rw [Nat.succ_mul,Nat.mul_comm R.b,← Nat.pow_succ,show (k-1).succ = k by omega,← s.hn] at m
  exact m

set_option maxHeartbeats 2400000 in
theorem Setup.offsetDigits (s : R.Setup k N c M K e U) (i : Nat) (hi : i < R.b^(k-1)) :
    R.s (R.offset c k+i) = c+R.s i := by
  have := s.hc
  have := R.low
  have := R.base
  unfold offset
  rw [R.prefixSum _ _ _ hi,R.small c (by omega)]

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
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
    rw [← s.hn,← s.hm,show M+z.toNat = (y (t+1)).toNat by omega,R.small c (by omega)] at g
    omega
  next neg =>
    have f := R.pairedState (c:=c) s.hn (by omega) (by omega) (i:=(-1-z).toNat)
      (by rw [← s.hm];omega)
    rw [← s.hm,show M-1-(-1-z).toNat = (y (t+1)).toNat by omega] at f
    rw [Nat.add_zero i]
    omega

set_option maxHeartbeats 2400000 in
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
    rw [show R.U K-i = 1+(R.U K-(i+1)) by omega,R.runSplit,run,run,Nat.add_zero]
  have bnd := s.boundsFor tr (by unfold y;rw [Nat.sub_self,run];exact hx)
    (by unfold y;rw [Nat.sub_self,run];exact aligned)
  obtain ⟨l,z⟩ := window y bnd
  have small := copy bnd hn l
  have hz := R.traceRun small 0 n (by omega)
  rw [Nat.zero_add,Nat.add_zero,hv _ z (copyPhase bnd n hn)] at hz
  have finish := R.traceRun tr 0 a (by unfold a;omega)
  rw [Nat.zero_add,show y a = (M:Int)+v by unfold a;omega] at finish
  exact finish

end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

def nextScale (k : Nat) := (R.b^k-1)/R.D
def k₁ := R.nextScale R.k₀
def k₂ := R.nextScale R.k₁

set_option maxHeartbeats 2400000 in
theorem scaleEq (k : Nat) : R.D*R.nextScale k+1 = R.b^k := by
  obtain ⟨n,h⟩ := R.congrS (R.b^k)
  rw [R.powSum] at h
  unfold nextScale
  rw [h,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ R.dPos,Nat.add_comm]

set_option maxHeartbeats 2400000 in
theorem scaleGrowth (k : Nat) (h : 1 ≤ k) : R.b^(k-1) ≤ R.nextScale k := by
  have e := R.prefixPower (k-1)
  rw [Nat.sub_add_cancel h] at e
  have a := R.scaleEq k
  have p := R.pow_pos (k-1)
  exact Nat.le_of_mul_le_mul_left (by omega : R.D*R.b^(k-1) ≤ R.D*R.nextScale k) R.dPos

set_option maxHeartbeats 2400000 in
theorem singleSetup {k V : Nat} (hk : 5 ≤ k) (r : R.Rev 1 (R.D*k+R.D) V true)
    (sm : V < R.b^k) : R.Setup k (R.b^k) 1 (R.b^k) (R.param (R.nextScale k)) 0 V := by
  have a := R.scaleGrowth k (by omega)
  have p := R.pow_pos (k-1)
  have t := R.param_eq (by omega : 0 < R.nextScale k)
  have s := R.scaleEq k
  exact ⟨hk,rfl,Or.inl rfl,(Nat.one_mul _).symm,by decide,by omega,by omega,
    R.paramPhase (by omega),r,sm⟩

set_option maxHeartbeats 2400000 in
theorem seedSetup :
    R.Setup R.k₀ (R.b^R.k₀) 1 (R.b^R.k₀) (R.param R.k₁) 0 (2*R.M+2*R.D) := by
  have l := R.k₀_bounds
  have p := Nat.mul_le_mul_left R.D l.2.1
  have := R.squareLarge
  have := R.Blarge
  have g : R.B ≤ R.b^R.k₀ := R.pow_mono (by omega : 3 ≤ R.k₀)
  exact R.singleSetup (by omega) (R.revMono R.revOne.1 (by omega) (by omega) (by omega)) (by omega)
end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
theorem first : R.Collapse (R.param R.k₁) 0 := by
  have l := R.k₀_bounds
  have d := R.low
  have g := R.Hbounds
  have q : R.B < R.b^(R.k₀-1) := R.powStrict (by omega : 3 < R.k₀-1)
  have h : 2*R.B < R.b^R.k₀ := R.double (by omega : 3 < R.k₀)
  let input := fun x : Int => -2*(R.B:Int) ≤ x ∧ x ≤ 2*(R.M:Int)+2*R.D ∧ R.EqD x (-1)
  obtain ⟨value,sync⟩ := R.seedRun
  apply collapseVia (s:=R.seedSetup) q input
    ⟨value,fun x hx _ => sync x hx⟩
  intro y tr
  have u := (mainTrack tr).single rfl l.1 rfl
  rw [show R.b^R.k₀+R.b^R.k₀-R.b^R.k₀ = R.b^R.k₀ by omega] at u
  have v := tailBound (flag:=true) tr (R.Hforward 0)
    (by have := Nat.mul_le_mul_left R.D l.2.1;unfold H;omega) h u
  have a := copyPhase tr R.B q
  obtain ⟨r,e⟩ := R.Bphase
  obtain ⟨m,t⟩ := a
  have top := tr.high (R.offset 1 R.k₀ + R.B)
    (by have := R.seedSetup.offsetTime;have := R.seedSetup.tailTime;omega)
  have f := v (R.offset 1 R.k₀ + R.B) (by have := R.seedSetup.offsetTime;omega)
  have lo : -2*(R.B:Int) ≤ y (R.offset 1 R.k₀+R.B)-(R.b^R.k₀:Nat) := by
    by_cases low : y (R.offset 1 R.k₀+R.B)-(R.b^R.k₀:Nat) < -2*(R.B:Int)
    · have gap : R.EqD (-2*(R.B:Int)+1) (y (R.offset 1 R.k₀+R.B)-(R.b^R.k₀:Nat)) :=
        ⟨-r-r-r-m,by rw [Int.mul_sub,Int.mul_sub,Int.mul_sub,Int.mul_neg];omega⟩
      have := gap.step (by omega);omega
    omega
  exact ⟨fun i hi => Int.lt_of_le_of_lt (v _ hi) (by omega),
    lo,by omega,⟨r+m,by rw [Int.mul_add];omega⟩⟩

set_option maxHeartbeats 2400000 in
theorem k₁big : 64*(R.k₀+4) ≤ R.k₁ := by
  have l := R.k₀_bounds
  have t := Nat.pow_le_pow_left R.large 4
  have := R.pow_mono (by omega : 4 ≤ R.k₀-1)
  have e : R.b^(R.k₀-1) ≤ R.k₁ := R.scaleGrowth _ (by omega)
  omega

set_option maxHeartbeats 2400000 in
theorem clockSmall {k : Nat} (l : 5 ≤ k) : R.U (R.param k) < R.b^(k-1) := by
  apply R.powStrict
  have p := R.low
  have z := R.param_eq (by omega : 0 < k)
  have a := Nat.mul_le_mul_left R.D (show 2*2 ≤ k by omega)
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*R.D)).mpr
  rw [Nat.mul_comm (k-1),Nat.mul_assoc,Nat.mul_sub,Nat.mul_one]
  omega

set_option maxHeartbeats 2400000 in
theorem clockLarge {k n : Nat} (h : 5*(n+1) ≤ k) :
    R.b^n ≤ R.W (R.param k) := by
  have p := R.low
  have e := R.param_eq (by omega : 0 < k)
  have t := Nat.mul_le_mul_left R.D h
  rw [Nat.mul_left_comm R.D 5,Nat.mul_succ R.D n] at t
  apply R.pow_mono
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 5*R.D)).mpr
  rw [Nat.mul_comm n,Nat.mul_assoc]
  omega

set_option maxHeartbeats 2400000 in
theorem copyCollapse {k N c M K e U : Nat} (s : R.Setup k N c M K e U)
    (prior : R.Collapse (R.param k) 0) (ub : U ≤ R.W (R.param k))
    (lower : ∀ y, TraceBounds s y → ∀ i < N,
      (M:Int)-1-y i < N ∧ (M:Int)-y i ≤ R.W (R.param k)) :
    R.Collapse K e := by
  have q := R.clockSmall s.hk
  apply collapseVia (s:=s) q (R.Within (R.param k)) prior
  intro y tr
  have l := lower _ tr
  have t := s.offsetTime
  have a := s.tailTime
  have g := (l (R.offset c k + R.U (R.param k)) (by omega)).2
  have w := tr.high (R.offset c k + R.U (R.param k)) (by omega)
  exact ⟨fun i hi => (l i hi).1,by unfold Within;omega⟩

set_option maxHeartbeats 2400000 in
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
  have setup := R.singleSetup (k:=R.k₁) (by omega)
    (R.revMono (R.alignedPower R.p₀ (by omega)) (by omega) (by omega) (Nat.le_refl _)) small
  have size := R.clockLarge (by omega : 5*(6*R.p₀+1) ≤ R.k₁)
  apply R.copyCollapse setup R.first size
  intro y tr
  have a := (mainTrack tr).intermediate rfl (by omega) (by unfold trapH;omega)
  rw [show R.b^R.k₁+R.b^R.k₁-R.b^R.k₁ = R.b^R.k₁ by omega] at a
  have bnd := R.powStrict (by omega : 4*R.p₀ < 6*R.p₀)
  have v := tailBound tr (R.forward R.p₀ (by omega) 0)
    (by omega) (by omega) a
  intro i hi
  have := v i hi
  omega
end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

def scale : Nat → Nat
  | 0 => R.k₂
  | r+1 => R.b^(scale r)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem wide : R.B < R.k₁-1 ∧ 2^(R.D+5)+4 ≤ R.k₁ := by
  have a := R.k₀_bounds
  have e : R.b^(R.k₀-1) ≤ R.k₁ := R.scaleGrowth _ (by omega)
  have t : 2*R.B < R.b^(R.k₀-1) := R.double (by omega : 3 < R.k₀-1)

  have l := R.low
  have u := R.maxD
  have g : 2^(R.D+5)+4 ≤ R.k₁ := by
    unfold k₁ nextScale k₀
    rw [R.base]
    rcases (show R.D = 5 ∨ R.D = 6 ∨ R.D = 7 ∨ R.D = 8 ∨ R.D = 9 ∨ R.D = 10 ∨ R.D = 11 ∨ R.D = 12 ∨ R.D = 13 ∨ R.D = 14 ∨ R.D = 15 by omega) with
      h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide +kernel
  have := R.Blarge
  have := R.squareLarge
  omega

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
theorem exitExp (a : Nat) (ha : R.b^R.B ≤ a) :
    ∃ V, 2*V ≤ R.b^a ∧ R.Rev (2*R.D) (R.D*a+2*R.D) V true := by
  obtain ⟨v,u,g⟩ := R.unphasedExp a ha
  refine ⟨v,u,?_⟩
  intro c hc
  obtain ⟨f,hf⟩ := g c hc
  exact ⟨f,fun i => ⟨(hf i).1,(hf i).2.1,
    fun x hx _ => (hf i).2.2 _ hx (by intro; contradiction)⟩⟩

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
theorem bottomBound :
    ∃ V, 2*V ≤ 2*(R.D*R.k₂)+R.k₂ ∧ R.Rev R.D (R.D*R.k₂+R.D) V true := by
  have a := R.k₀_bounds
  have d := R.low
  have e := R.square
  have m := Nat.mul_le_mul_left R.D a.2.1
  have := Nat.mul_le_mul_left R.D a.2.2.1
  have t : R.D*R.k₁+1 = R.b^R.k₀ := R.scaleEq _
  have u : R.D*R.k₂+1 = R.b^R.k₁ := R.scaleEq _
  have p := R.powPivot (C:=(R.D:Int)+1) (H:=R.D*R.k₁+R.D) R.k₀
    (by omega : R.D*R.k₁+R.D ≤ R.b^R.k₀+R.M) (by omega)
    (R.revMono R.bigAligned (by omega) (Nat.le_refl _) (Nat.le_refl _))
  have q := R.powPivot (C:=(R.D:Int)) (H:=R.D*R.k₂+R.D) R.k₁
    (by omega : R.D*R.k₂+R.D ≤ R.b^R.k₁+(R.D*R.k₁+R.D)) (by omega) p
  exact ⟨_,by have := R.bottomSize;omega,q⟩

set_option maxHeartbeats 2400000 in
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
    have t := R.pivotRev (C:=(R.D:Int)) (P:=R.D*R.b^a) (H:=R.D*R.b^a+R.D)
      (by omega : R.D*R.b^a+R.D ≤ R.D*R.b^a+(R.D*a+2*R.D)) (by
        intro x hx
        have := R.digitUnder (by omega : R.D ≤ R.b) hx
        unfold F
        omega) (by rw [e];exact R.revMono g (by omega) (Nat.le_refl _) (Nat.le_refl _))
    exact ⟨_,by unfold a at *;omega,t⟩

end ZeroCycle.Short.Radix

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

set_option maxHeartbeats 2400000 in
theorem huge (n : Nat) (hn : 5 ≤ n) : 1024*n+1024 ≤ R.b^n := by
  induction hn with
  | refl =>
    have u := Nat.pow_le_pow_left R.large 5
    omega
  | @step k _ ih =>
    have := Nat.mul_le_mul_left (R.b^k) R.large
    rw [Nat.pow_succ];omega

set_option maxHeartbeats 2400000 in
theorem veryBig (k : Nat) (hk : R.b^R.B ≤ k) : 10000 ≤ k ∧ 100*R.D ≤ k := by
  have a := R.Blarge
  have := R.squareLarge
  have := R.low
  have := R.huge R.B (by omega)
  omega

set_option maxHeartbeats 2400000 in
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
  have cyc := R.closeCycle (R.forward p (by omega)) (by omega) (by omega : 2*(4*p)+1 ≤ 8*p+1)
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
  have r := R.powStrict (by omega : 20*p < 20*p+1)
  have f : R.W (R.param k) ≤ R.W (R.D*k) := R.pow_mono ((Nat.le_div_iff_mul_le
    (show 0 < 5*R.D by omega)).mpr (by
      rw [Nat.mul_comm]
      exact Nat.le_trans (divProduct (by omega : 0 < 5*R.D)).1 (Nat.sub_le _ _)))
  have v : R.W (R.D*k) < R.b^k := by
    apply R.powStrict
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 5*R.D)).mpr
    rw [Nat.mul_comm k,Nat.mul_assoc]
    have := Nat.mul_pos R.dPos (by omega : 0 < k)
    omega
  have aux : U*R.b ≤ R.b^(5*p) := by
    unfold U;rw [← Nat.pow_succ]; apply R.pow_mono;omega
  have := Nat.mul_le_mul_left U R.large
  have w := R.forward (5*p) (by omega)
  rw [show 4*(5*p) = 20*p by omega] at w
  exact ⟨_,_,w,by omega,R.pow_mono (by omega),by omega,by omega,by omega⟩
end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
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
      have p := R.digitUnder (k:=k) (d:=q) (by omega) (by unfold y A at *;omega : v (A+i) < q*R.b^k)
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

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
theorem Track.lateEnd (h : R.Track k M U v) (z : R.Size k H V J)
    (i : Nat) (hi : J ≤ i) (hu : i ≤ M) (outside : v i < 0 ∨ (M:Int) ≤ v i) :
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
      by_cases o : v j < 0 ∨ (M:Int) ≤ v j
      · have := (h.restart j u o).1
        exact (hf _ (by omega)).1 _ (by omega)
      by_cases neg : v (j+1) < 0
      · exact (hf _ (by omega)).1 _ (by omega)
      have t := h.diag j u (by omega) (by omega)
      apply (hf j (by omega)).2.2 _ (ih (by omega)) (by
        intro _
        rw [show ((v j).toNat:Int) = v j by omega]
        simpa using h.phase j (by omega))
      omega
  have := (hf M (by omega)).2.1 _ (aux _ (by omega) (by omega))
  omega

set_option maxHeartbeats 2400000 in
theorem Track.firstEnd (h : R.Track k M U v) (z : R.Size k H V J)
    (hk : 10 ≤ k) (hm : M = R.D*R.b^k) :
    v M = M ∨ 2*v M+(R.b^(k-1):Nat) ≤ 2*(M:Int) := by
  have l := R.low
  have d := R.base
  have m := R.pow_mono (by omega : k-1 ≤ k)
  have w := z.bounds hk
  let A := (R.D-1)*R.b^k
  have e : A+R.b^k = M := by unfold A;rw [← Nat.succ_mul,show (R.D-1).succ = R.D by omega,hm]
  have p : R.b^k ≤ A := Nat.le_mul_of_pos_left _ (by omega : 0 < R.D-1)
  by_cases ex : ∃ i, A ≤ i ∧ i ≤ M ∧ (v i < 0 ∨ (M:Int) ≤ v i)
  · obtain ⟨i,a,u,o⟩ := ex
    have := h.lateEnd z i (by omega) u o
    omega
  have inside (i : Nat) (a : A ≤ i) (u : i ≤ M) : Inside v M i := by
    by_cases bnd : v i < 0 ∨ (M:Int) ≤ v i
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
  have cap := R.segmentCap (k:=k) (q:=R.D-1) (by omega) (by omega) (by omega) x
    (by rw [e];exact flow) (by rw [e];exact al) (by rw [e];exact lag)
  rw [e] at cap
  have := gx M (by omega) (by omega)
  omega
end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
theorem digitScale {k x : Nat} (hk : 10000 ≤ k) (hx : x ≤ 2*(R.D*k)) :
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

set_option maxHeartbeats 2400000 in
theorem Track.watch (h : R.Track k M U v) (hk : 10000 ≤ k) (hm : M = R.D*R.b^k)
    (u : 2*U ≤ 2*(R.D*k)+k)
    (init : v 0 = M ∨ 2*v 0+(R.b^(k-1):Nat) ≤ 2*(M:Int)) :
    ∃ i ≤ M, (i:Int) ≤ v i ∧ 2*v i+(R.b^(k-1):Nat) ≤ 2*(M:Int) := by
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
    by_cases z : v 1 < 1
    · have := ph.symm.step (by omega)
      omega
    exact ⟨1,by omega,by omega,by omega⟩
  have s := h.above 1 (by omega) (by omega)
  rw [R.small 1 R.nontriv,show 1+1 = 2 by rfl] at s
  have := h.lower 0 (by omega)
  have t := R.digitScale hk (x:=(-1-v 0).toNat) (by omega)
  unfold F at step
  have t' := R.digitScale hk (x:=(-1-v 1).toNat) (by omega)
  unfold F at s
  exact ⟨2,by omega,by omega,by omega⟩

set_option maxHeartbeats 2400000 in
theorem Track.secondEnd (h : R.Track k M U v) (z : R.Size k H V J)
    (hk : 10000 ≤ k) (hm : M = R.D*R.b^k)
    (u : 2*U ≤ 2*(R.D*k)+k)
    (init : v 0 = M ∨ 2*v 0+(R.b^(k-1):Nat) ≤ 2*(M:Int)) : v M = M ∨ v M ≤ V := by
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
      2*v t+(R.b^(k-1):Nat) ≤ 2*(M:Int)+2*((L*t:Nat):Int) := by
    induction ht with
    | refl => omega
    | @step t ht ih =>
      have f := ih (by omega)
      rw [Nat.mul_succ,Nat.succ_eq_add_one]
      by_cases out : v t < 0 ∨ (M:Int) ≤ v t
      · have := (h.restart t hu out).1
        omega
      have e := h.diag t hu (by omega) (by omega)
      have s := R.digitUnder (d:=R.D) (k:=k) (x:=(v t).toNat) (by rw [R.base];omega) (by omega)
      unfold F L at *
      omega
  have late : J ≤ j := by
    by_cases early : j < J
    · have bound := grow j hj r
      have e := Nat.mul_le_mul_left L (show j ≤ J+R.startup+5 by omega)
      have t := z.delay
      change 4*(J+R.startup+5)*L ≤ _ at t
      rw [Nat.mul_assoc,Nat.mul_comm (J+R.startup+5) L] at t
      have f := R.powStrict (by omega : k-3 < k-1)
      omega
    omega
  exact h.lateEnd z j late r (.inr g)

end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
theorem ascent {r K e : Nat} (he : e ≤ 1) (eq : K+1 = R.D*R.b^(R.scale r)+e)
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
  change 2*U ≤ 2*(R.D*k)+k at ub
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

set_option maxHeartbeats 2400000 in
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

namespace ZeroCycle.Short.Radix
variable (R : Radix)

structure Neutral (A : Nat) (v : Nat → Nat) : Prop where
  below : ∀ i ≤ A, v i < A
  flow : ∀ i < A, v (i+1)+(R.D-2)+R.s i = R.F (v i)
  phase : ∀ i ≤ A, R.EqD (v i) ((i:Int)-1)

set_option maxHeartbeats 2400000 in
theorem twoBlocks {h x : Nat} (hx : x < 2*R.b^h) :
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

set_option maxHeartbeats 2400000 in
theorem translateStep {h A Q L : Nat} (hq : Q = R.b^(h-1)) (ha : A = R.D*Q+Q) (hl : L = (R.D-1)*Q)
    {v : Nat → Nat} (n : R.Neutral A v)
    (i : Nat) (hi : i < A) (l : L ≤ v i) :
    (v (i+1):Int)-L+R.s i = (R.F (v i-L):Int)+1 := by
  have d := R.low
  have u := n.1 i (by omega)
  have q : L+Q = R.D*Q := by rw [hl,← Nat.succ_mul,show (R.D-1).succ = R.D by omega]
  have g := R.twoBlocks (h:=h-1) (x:=v i-L) (by omega)
  rw [← hq,← hl,Nat.add_sub_of_le l] at g
  have := n.2 i hi
  unfold F at *
  omega

set_option maxHeartbeats 2400000 in
theorem translateAlign {h A Q L : Nat} (hq : Q = R.b^(h-1)) (hl : L = (R.D-1)*Q)
    {v : Nat → Nat} (n : R.Neutral A v)
    (i : Nat) (hi : i ≤ A) (_l : R.startup ≤ i) :
    R.EqD ((v i:Int)-L) i := by
  have d := R.low
  have p := R.blockPhase (j:=h-1) (by have := R.base;omega : R.D-1 < R.b)
  rw [← hq,← hl] at p
  obtain ⟨u,t⟩ := p
  obtain ⟨a,e⟩ := n.phase i hi
  exact ⟨a-u-1,by rw [Int.mul_sub,Int.mul_sub,Int.mul_one];omega⟩

set_option maxHeartbeats 2400000 in
theorem belowTranslate {h A Q L : Nat} (hq : Q = R.b^(h-1)) (ha : A = R.D*Q+Q)
    (hl : L = (R.D-1)*Q) (size : R.startup < Q) {v : Nat → Nat} (n : R.Neutral A v)
    (i : Nat) (hi : i ≤ Q) : v i < L+i := by
  have d := R.low
  have q := R.base
  have t : L+Q = R.D*Q := by rw [hl,← Nat.succ_mul,show (R.D-1).succ = R.D by omega]
  have large : 2*Q < A := by have := Nat.mul_le_mul_right Q d;omega
  let x := fun r => (v r:Int)-L
  by_cases early : L+i ≤ v i
  · have r := R.translateAlign hq hl n i (by omega) (by unfold startup;omega)
    obtain ⟨w,l,g,z⟩ := R.force (v:=x) (M:=2*Q) (d:=2) (m:=h-1) (by rw [hq])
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

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
theorem translatedGap {h A Q : Nat} (hh : 10000 ≤ h) (hq : Q = R.b^(h-1)) (ha : A = R.D*Q+Q)
    {v : Nat → Nat} (n : R.Neutral A v) :
    2*v Q+R.b^(h-3) ≤ 2*(R.D*Q) := by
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
      have t := R.translateStep hq ha (L:=L) rfl n (C+i) (by omega) (by unfold x at *;omega)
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
      · have m := R.digitUnder (d:=R.D-1) (k:=h-1) (x:=v (C+i)) (by omega) (by rw [← hq];exact low)
        rw [show h-1 = h-2+1 by omega,Nat.mul_succ] at m
        omega
      have c := R.translateStep hq ha (L:=L) rfl n (C+i) (by omega) (by omega)
      have m := R.digitUnder (d:=R.D) (k:=h-2) (x:=v (C+i)-L) (by omega)
        (by change _ < C;omega)
      rw [cost _ hi] at c
      unfold F at c
      omega
    intro i hi _
    change i ≤ N at hi
    obtain ⟨m,t⟩ := R.translateAlign hq (L:=L) rfl n (C+i) (by omega) (by omega)
    exact ⟨m,by unfold x;omega⟩
  have z := R.lagCap (by omega) lag
  change 2*((v (C+N):Int)-L-C)+_ ≤ 2*(N:Int) at z
  rw [e,show h-2-1 = h-3 by omega] at z
  omega

end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
theorem neutralBlock {h H U J Q : Nat} (hh : 10000 ≤ h) (s : R.Size h H U J)
    (hq : Q = R.b^(h-1)) (eq : R.b^h = R.D*Q+Q) {v : Nat → Nat} (tr : R.Neutral (R.b^h) v)
    (d : Nat) (hd : 1 ≤ d) (hu : d ≤ R.D)
    (prior : if d = 1 then 2*v (d*Q)+R.b^(h-3) ≤ 2*(R.D*Q) else v (d*Q) ≤ R.D*Q+H) :
    v ((d+1)*Q) ≤ R.D*Q+H := by
  let L := R.D*Q
  let a := if d = 1 then J else 0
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
      have m' := Nat.mul_le_mul (show 2*J ≤ 4*(J+R.startup+5) by omega)
        (show R.D*h ≤ R.D*h+2*R.D+1 by omega)
      rw [Nat.mul_assoc 2,Nat.mul_comm J] at m'
      unfold L;omega
    next other =>
      rw [if_neg other,Nat.add_zero]
      unfold L;omega
  have support : ∃ f : Nat → Nat → Prop, ∀ i, a ≤ i →
      (∀ x ≤ H,f i x) ∧ (∀ x, f i x → x ≤ U) ∧
      (∀ x, f i x → R.EqD x ((i:Int)+d-1) → ∀ y, y+R.s i+d = R.F x+2 → f (i+1) y) ∧
      (i%R.b^p = 0 → ∀ x,f i x → x ≤ H) := by
    by_cases one : d = 1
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
        have t1 := R.blockPhase (j:=h-1) (by omega : d < R.b)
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

set_option maxHeartbeats 2400000 in
theorem neutral {h H U J : Nat} (hh : 10000 ≤ h) (s : R.Size h H U J)
    {v : Nat → Nat} (tr : R.Neutral (R.b^h) v) : v (R.b^h) ≤ R.D*R.b^(h-1)+H := by
  let Q := R.b^(h-1)
  have eq : R.b^h = R.D*Q+Q := by
    have := R.prefixPower (h-1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ h)] at this
  have g := R.translatedGap hh (Q:=Q) rfl eq tr
  have blocks (d : Nat) (l : 1 ≤ d) (u : d ≤ R.D) : v ((d+1)*Q) ≤ R.D*Q+H := by
    induction l with
    | refl => exact R.neutralBlock hh s rfl eq tr _ (by omega) u (by simpa using g)
    | @step d l ih =>
      change 1 ≤ d at l
      exact R.neutralBlock hh s rfl eq tr (d+1) (by omega) u (by rw [if_neg (by omega : d+1 ≠ 1)];exact ih (by omega))
  have t := blocks R.D R.dPos (by omega)
  rw [Nat.succ_mul,← eq] at t
  exact t
end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
theorem iter_add (f : Nat → Nat) (m n x : Nat) :
    iter f (m+n) x = iter f n (iter f m x) := by
  induction m generalizing x with
  | zero => simp [iter]
  | succ m ih =>
    rw [Nat.add_right_comm m 1 n]
    simp only [iter]
    exact ih _

def Reaches (d x v : Nat) := ∃ i, iter (R.T d) i x = v

set_option maxHeartbeats 2400000 in
theorem reachRefl (d x : Nat) : R.Reaches d x x := ⟨0,rfl⟩
set_option maxHeartbeats 2400000 in
theorem reachStep (d x : Nat) : R.Reaches d x (R.T d x) := ⟨1,rfl⟩

set_option maxHeartbeats 2400000 in
theorem reachTrans {d x y z : Nat} (a : R.Reaches d x y) (g : R.Reaches d y z) :
    R.Reaches d x z := by
  obtain ⟨i,e⟩ := a
  obtain ⟨j,l⟩ := g
  exact ⟨i+j,by rw [iter_add,e,l]⟩

set_option maxHeartbeats 2400000 in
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
  · obtain ⟨y,l,e⟩ := entry (x:=R.T d x) (by omega) hs hb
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

set_option maxHeartbeats 2400000 in
theorem shiftRow (h p q : Nat) (y : Int) :
    R.row h p q ((R.b^h:Nat)+y) = R.row h p (q+1) y := by
  unfold row
  rw [← Nat.add_assoc,Nat.succ_mul]
  omega

set_option maxHeartbeats 2400000 in
theorem shiftBlock (h p : Nat) (y : Int) :
    R.row h p (R.b^h) y = R.row h (p+1) 0 y := by
  unfold row
  rw [Nat.succ_mul,Nat.add_zero]

set_option maxHeartbeats 2400000 in
theorem rowPositive {h p q : Nat} {a : Int} (hh : R.D*h+2 ≤ R.b^h) (hp : (R.s p:Int)+a = 2)
    (hq : q < R.b^h) {y : Int} (hl : 0 ≤ y) (hu : y < (R.b^h:Nat)) :
    R.T (R.drift h) (R.row h p q y) =
      R.row h p (q+1) ((R.F y.toNat:Int)+R.s q-(R.D*h:Nat)-a) := by
  unfold T row F drift
  rw [show (((p*R.b^h+q)*R.b^h:Nat)+y).toNat = (p*R.b^h+q)*R.b^h+y.toNat by omega,
    R.prefixSum _ h _ (by omega),R.prefixSum _ h q hq,
    ← Nat.add_assoc (p*R.b^h) q 1,Nat.succ_mul (p*R.b^h+q)]
  omega

set_option maxHeartbeats 2400000 in
theorem rowMirror {h p q : Nat} {a : Int} (hh : R.D*h+2 ≤ R.b^h) (hp : (R.s p:Int)+a = 2)
    (hq : q < R.b^h) {v : Int} (hl : 0 ≤ v) (hu : v < (R.b^h:Nat)) :
    R.T (R.drift h) (R.row h p q (R.mirror h v)) =
      R.row h p (q+1) (R.mirror h ((R.F v.toNat:Int)+a-R.s q)) := by
  rw [R.rowPositive hh hp hq (by unfold mirror;omega) (by unfold mirror;omega)]
  have c := R.complement h v.toNat (by omega)
  congr 1
  unfold F mirror
  rw [show (((R.b^h:Nat):Int)-1-v).toNat = R.b^h-1-v.toNat by omega]
  omega

set_option maxHeartbeats 2400000 in
theorem negRow {h p q : Nat} {a : Int} (hh : R.D*h+2 ≤ R.b^h) (hp : (R.s p:Int)+a = 2)
    (hq : q < R.b^h) {y : Int} (hl : -(R.b^h:Nat) ≤ y) (hu : y < 0) :
    R.T (R.drift h) (R.row h p (q+1) y) =
      R.row h p (q+1+1) (-1-((R.F (-1-y).toNat:Int)+a-R.s q)) := by
  rw [← R.shiftRow,← R.shiftRow h p (q+1)]
  rw [show ((R.b^h:Nat):Int)+y = R.mirror h (-1-y) by unfold mirror;omega,
    R.rowMirror hh hp hq (by omega) (by omega)]
  unfold mirror;congr 1;omega

set_option maxHeartbeats 2400000 in
theorem neutralPrefix : (R.s R.D:Int)+(2-(R.D:Int)) = 2 := by rw [R.small R.D (by rw [R.base];omega)];omega
set_option maxHeartbeats 2400000 in
theorem activePrefix : (R.s R.b:Int)+1 = 2 := by
  have t : R.s R.b = 1 := by simpa using R.powSum 1
  omega
set_option maxHeartbeats 2400000 in
theorem finalPrefix : (R.s (R.b+1):Int)+(0:Int) = 2 := by
  have t := R.digit 1 1 R.nontriv
  rw [Nat.mul_one,R.small 1 R.nontriv] at t
  omega

set_option maxHeartbeats 2400000 in
theorem driftPhase {h : Nat} (hh : R.D*h+2 ≤ R.b^h) : R.EqD (R.drift h) (-1) := by
  obtain ⟨m,g⟩ := R.powPhase h
  exact ⟨m-h,by rw [Int.mul_sub];unfold drift;omega⟩

set_option maxHeartbeats 2400000 in
theorem zeroStep {d x : Nat} (e : R.EqD ((x:Int)+d) 0) :
    R.EqD ((R.T d x:Int)+d) 0 := by
  obtain ⟨m,w⟩ := e
  obtain ⟨n,r⟩ := R.sDiff x
  unfold T F
  exact ⟨m+m+n,by rw [Int.mul_add,Int.mul_add];omega⟩

set_option maxHeartbeats 2400000 in
theorem zeroReach {d x y : Nat} (r : R.Reaches d x y) (e : R.EqD ((x:Int)+d) 0) :
    R.EqD ((y:Int)+d) 0 := by
  obtain ⟨i,rfl⟩ := r
  induction i generalizing x with
  | zero => exact e
  | succ i ih => exact ih (R.zeroStep e)

set_option maxHeartbeats 2400000 in
theorem localPhase {d x : Nat} (r : R.EqD d (-1)) (e : R.EqD ((x:Int)+d) 0) :
    R.EqD x 1 := by
  have t := e.sub r
  rwa [show (x:Int)+d-d = x by omega,show (0:Int)- -1 = 1 by omega] at t

set_option maxHeartbeats 2400000 in
theorem reachPhase {h x y : Nat} (hh : R.D*h+2 ≤ R.b^h) (r : R.Reaches (R.drift h) x y)
    (e : R.EqD x 1) : R.EqD y 1 :=
  R.localPhase (R.driftPhase hh) (R.zeroReach r (by
    have := e.add (R.driftPhase hh);simpa using this))

set_option maxHeartbeats 2400000 in
theorem byPower (x h : Nat) : R.EqD (x*R.b^h:Nat) x := by
  obtain ⟨m,e⟩ := R.powPhase h
  have := congrArg (fun y : Int => (x:Int)*y) e
  refine ⟨(x:Int)*m,?_⟩

  rw [Int.mul_add,Int.mul_one,Int.mul_left_comm (x:Int) R.D] at this
  rw [Int.natCast_mul]
  exact this

set_option maxHeartbeats 2400000 in
theorem rowPhase {h p q : Nat} {x : Int} (e : R.EqD (R.row h p q x) 1) :
    R.EqD x (1-(R.s p:Int)-q) := by
  have d := R.low
  have nz : 0 < R.row h p q x := by
    by_cases z : R.row h p q x = 0
    · have := e.small (by omega) (by omega) (by omega) (by omega)
      omega
    omega
  obtain ⟨w,l⟩ := e
  obtain ⟨u,g⟩ := R.byPower (p*R.b^h+q) h
  obtain ⟨v,t⟩ := (R.byPower p h).trans (R.digitPhase p)
  unfold row at *
  exact ⟨w-u-v,by rw [Int.mul_sub,Int.mul_sub];omega⟩

set_option maxHeartbeats 2400000 in
theorem activePhase {h q x : Nat} (e : R.EqD (R.row h R.b q (R.mirror h x)) 1) :
    R.EqD x q := by
  obtain ⟨m,p⟩ := R.rowPhase e
  obtain ⟨u,t⟩ := R.powPhase h
  have := R.activePrefix
  unfold mirror at p
  exact ⟨u-m,by rw [Int.mul_sub];omega⟩

end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

structure Scene (k h H U J : Nat) : Prop where
  hk : R.b^R.B ≤ k
  eq : h = R.b^k
  size : R.Size h H U J

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
theorem Scene.growth (c : R.Scene k h H U J) (g : Nat → Nat)
    (hg : ∀ t, R.D*k+2*R.D ≤ g t ∧ 2*g t ≤ h ∧
      ∀ x ≤ g (t+1), R.F x+2*R.D ≤ g t+R.s t)
    (t x : Nat) (hx : x ≤ R.D*h+g (t+1)) : R.F x+R.D ≤ R.D*h+g t+R.s t := by
  have a := c.large
  have d := R.base
  have l := hg t
  by_cases low : x < R.D*h
  · have bnd := R.digitUnder (d:=R.D) (k:=k) (by omega) (x:=x) (by rw [← c.eq];omega)
    unfold F;omega
  have p := R.prefixSum R.D k 0 (R.pow_pos _)
  rw [← c.eq,Nat.add_zero,R.small R.D (by omega),R.s_zero,Nat.add_zero] at p
  have eq := R.subadd (R.D*h) (x-R.D*h)
  rw [Nat.add_sub_of_le (by omega : R.D*h ≤ x),p] at eq
  have := l.2.2 (x-R.D*h) (by omega)
  unfold F at *
  omega

set_option maxHeartbeats 2400000 in
theorem Scene.close (c : R.Scene k h H U J) :
    H ≤ U ∧ 8*(U+1) ≤ R.b^(h-1) ∧ J < R.b^h ∧ 4*(J+R.startup+5)*(R.D*h+2*R.D+1) ≤ R.b^(h-3) := by
  have := c.large
  have u := c.size.bounds (by omega)
  exact ⟨u.2.2,u.1,u.2.1,c.size.delay⟩

end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

def shift (h i : Nat) (a y : Int) :=
  if 0 ≤ y then (R.F y.toNat:Int)+R.s (i+1)-(R.D*h:Nat)-a
  else -1-((R.F (-1-y).toNat:Int)+a-R.s i)

def Rolling (i A V : Nat) (a : Int) (f : Nat → Nat → Prop) :=
  ∀ j, i ≤ j → (∀ x ≤ A, f j x) ∧ (∀ x, f j x → x ≤ V) ∧
    ∀ x, f j x → R.EqD x ((j:Int)+1-a) → f (j+1) ((R.F x:Int)+a-R.s j).toNat

variable {R} {k h H U J : Nat} {f : Nat → Nat → Prop} {g : Nat → Nat}

set_option maxHeartbeats 2400000 in
theorem Scene.step (c : R.Scene k h H U J)
    (hg : ∀ t, R.D*k+2*R.D ≤ g t ∧ 2*g t ≤ h ∧
      ∀ x ≤ g (t+1), R.F x+2*R.D ≤ g t+R.s t)
    {a : Int} (ha : 2-(R.D:Int) ≤ a) (hb : a ≤ 1)
    {i A V : Nat} (hf : R.Rolling i A V a f)
    (floor : R.D*h+1 ≤ A) (j : Nat) (hj : i ≤ j) (hu : j+1 < R.b^h)
    (x : Int) (l : f j (-1-x).toNat) (u : x ≤ (R.D*h:Nat)+(g (R.b^h-(j+1)):Int))
    (phase : R.EqD x (a-2-j)) :
    let y := R.shift h j a x
    f (j+1) (-1-y).toNat ∧ y ≤ (R.D*h:Nat)+(g (R.b^h-(j+1+1)):Int) := by
  have big := c.large
  let t := R.b^h-1-(j+1)
  have e := R.complement h (j+1) hu
  change R.s t + R.s (j+1) = _ at e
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

set_option maxHeartbeats 2400000 in
theorem Scene.physical (c : R.Scene k h H U J)
    {p : Nat} {a : Int} (hp : (R.s p:Int)+a = 2) {j : Nat} (hj : j+1 < R.b^h)
    {x : Int} (l : -(R.b^h:Nat) ≤ x) (u : x < (R.b^h:Nat)) :
    R.T (R.drift h) (R.row h p (j+1) x) = R.row h p (j+1+1) (R.shift h j a x) := by
  have := c.large
  unfold shift
  split
  · exact R.rowPositive (by omega) hp hj (by omega) u
  exact R.negRow (by omega) hp (by omega) l (by omega)

set_option maxHeartbeats 2400000 in
theorem Scene.rolling (c : R.Scene k h H U J) (i : Nat) {a : Int}
    (ha : a = 2-(R.D:Int) ∨ a = 1) (late : a = 1 → J ≤ i) :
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

set_option maxHeartbeats 2400000 in
theorem Scene.control (c : R.Scene k h H U J)
    {p : Nat} {a : Int} (hp : (R.s p:Int)+a = 2)
    (ha : a = 2-(R.D:Int) ∨ a = 1) (i : Nat) (hi : i < R.b^h) (late : a = 1 → J ≤ i)
    (y : Int) (hl : -1-(R.D*h:Nat) ≤ y) (hu : y ≤ (R.D*h:Nat)+(R.D:Int))
    (ph : R.EqD (R.row h p (i+1) y) 1) :
    ∃ w, -1-(U:Int) ≤ w ∧ 2*w ≤ 2*((R.D*h:Nat):Int)+h ∧
      R.Reaches (R.drift h) (R.row h p (i+1) y) (R.row h p (R.b^h) w) := by
  have big := c.large
  have small := c.close
  have floor := c.size.floor
  have le := R.pow_mono (by omega : h-1 ≤ h)
  obtain ⟨f,hf⟩ := c.rolling i ha late
  obtain ⟨g,hg⟩ := c.bound
  have aux (n j : Nat) (hj : i ≤ j) (e : j+1+n = R.b^h)
      (x : Int) (l : f j (-1-x).toNat) (u : x ≤ (R.D*h:Nat)+(g (R.b^h-(j+1)):Int))
      (phase : R.EqD (R.row h p (j+1) x) 1) :
      ∃ w, -1-(U:Int) ≤ w ∧ 2*w ≤ 2*((R.D*h:Nat):Int)+h ∧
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

namespace ZeroCycle.Short.Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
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

namespace ZeroCycle.Short.Radix
variable (R : Radix)

def Band (h U : Nat) (y : Int) :=
  -1-(U:Int) ≤ y ∧ 2*y ≤ 2*((R.D*h:Nat):Int)+h

def Landed (h U x : Nat) :=
  ∃ y, R.Band h U y ∧ R.Reaches (R.drift h) x (R.row h (R.b+1) 0 y)

set_option maxHeartbeats 2400000 in
theorem land {h U x y : Nat} (r : R.Reaches (R.drift h) x y) (g : R.Landed h U y) :
    R.Landed h U x := by
  obtain ⟨w,h,s⟩ := g
  exact ⟨w,h,R.reachTrans r s⟩

variable {R} {k h H U J : Nat}

set_option maxHeartbeats 2400000 in
theorem Scene.landExit (c : R.Scene k h H U J) {q x : Nat}
    (ph : R.EqD (R.row h R.b q (R.mirror h x)) 1) (hl : q ≤ x) (hx : x < R.b^h) (u : 2*x+R.b^(h-1) ≤ 2*R.b^h) :
    R.Landed h U (R.row h R.b q (R.mirror h x)) := by
  have hh := c.large
  obtain ⟨t,w,lt,ht,a,r,d,e⟩ := R.activeExit (h:=h) (by omega) (R.activePhase ph) hl hx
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

set_option maxHeartbeats 2400000 in
theorem Scene.activeSmall (c : R.Scene k h H U J) (q : Nat) (hq : q ≤ 1)
    (y : Int) (hl : 0 ≤ y) (hu : 2*y ≤ 2*((R.D*h:Nat):Int)+h) (ph : R.EqD (R.row h R.b q y) 1) :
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
  by_cases neg : z < 0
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
  have up : 2*z ≤ (h:Int)+2*((R.D*k:Nat):Int)+2*R.D := by unfold z F;omega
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

set_option maxHeartbeats 2400000 in
theorem Scene.activeLarge (c : R.Scene k h H U J) (y : Int)
    (hl : (R.b^(h-1):Nat) ≤ 2*(y+1)) (hy : 0 ≤ y) (hu : y < (R.b^h:Nat)) (ph : R.EqD (R.row h R.b 0 y) 1) :
    R.Landed h U (R.row h R.b 0 y) := by
  let v := (R.mirror h y).toNat
  have e : y = R.mirror h v := by unfold v mirror;omega
  rw [e] at ph ⊢
  exact c.landExit ph (by omega) (by unfold v mirror;omega) (by unfold v mirror;omega)
end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

variable {h k H U J : Nat}
set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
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
    have hp : 0 < t := by by_cases q : t = 0; subst t; unfold A at *; omega; omega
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

namespace ZeroCycle.Short.Radix
variable (R : Radix)

variable {R} {k h H U J : Nat}

set_option maxHeartbeats 2400000 in
theorem Scene.through (c : R.Scene k h H U J) (x : Nat) (hx : x ≤ R.D*(R.b^h*R.b^h)) (ph : R.EqD x 1) :
    R.Landed h U x := by
  have a := c.large
  have entryBound (i : Nat) (l : i < R.D*(R.b^h*R.b^h)) : R.s i + R.drift h ≤ R.b^h+R.D*h+R.D+1 := by
    have p := R.digitUnder (d:=R.D) (k:=h+h) (x:=i) (by rw [R.base];omega) (by rwa [Nat.pow_add])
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
  have eq : (u:Int) = ((R.b^h:Nat):Int)+(u-R.b^h:Nat) := by omega
  rw [eq,R.shiftRow] at clean ⊢
  exact R.neutralBound c 0 (R.pow_pos _) _ (by omega) (by omega) clean

set_option maxHeartbeats 2400000 in
theorem Scene.lastEntry (c : R.Scene k h H U J) {y : Int} (hy : R.Band h U y) :
    ∃ z : Int, -1-(U:Int)-(R.D*h:Nat)-1 ≤ z ∧ z ≤ (R.D*h:Nat) ∧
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

set_option maxHeartbeats 2400000 in
theorem Scene.finalShift (_c : R.Scene k h H U J) (i t : Nat) (e : i+1+t+1 = R.b^h) (x : Int) :
    R.shift h i 0 x = R.update (R.D*h) 1 t x := by
  have a := R.complement h i (by omega)
  have g := R.complement h (i+1) (by omega)
  rw [show R.b^h-1-i = t+1 by omega] at a
  rw [show R.b^h-1-(i+1) = t by omega] at g
  unfold shift update F
  split <;> omega

end ZeroCycle.Short.Radix

namespace ZeroCycle.Short.Radix
variable (R : Radix)

variable {R} {k h H U J : Nat}

set_option maxHeartbeats 2400000 in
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
    rw [show R.b^h-1-i = 1+(R.b^h-1-(i+1)) by omega,R.runSplit,run,run,Nat.add_zero]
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
      f n (-1-x t).toNat ∧ x t ≤ (R.D*h:Nat)+(g t:Int) ∧
      R.Reaches (R.drift h) start (R.row h (R.b+1) (n+1) (x t)) := by
    induction n generalizing t with
    | zero =>
      have hz : x t = z := by unfold x;rw [show R.b^h-1-t = 0 by omega,run]
      rw [hz]
      exact ⟨(hf 0 (by omega)).1 _ (by omega),by omega,1,init⟩
    | succ n ih =>
      obtain ⟨a,u,r⟩ := ih (t+1) (by omega)
      have t1 := (hf n (by omega)).2.1 _ a
      have t2 := hg (t+1)
      have eq := c.finalShift n t (by omega) (x (t+1))
      rw [← tr t (by omega)] at eq
      have bnd := c.step hg (by omega : 2-(R.D:Int) ≤ 0) (by omega) roll
        (by omega) n (by omega) (by omega) (x (t+1)) a (by rw [show R.b^h-(n+1) = t+1 by omega];exact u)
        (by
          have q := R.rowPhase (R.reachPhase (by omega) r ph)
          have := R.finalPrefix
          rwa [show 1-(R.s (R.b+1):Int)-(n+1:Nat) = 0-2-n by omega] at q)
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

set_option maxHeartbeats 2400000 in
theorem Scene.common (c : R.Scene k h H U J)
    (hc : R.Collapse (R.D*h) 1) :
    ∃ Z < R.b^(2*h+2), ∀ x ≤ R.D*(R.b^h*R.b^h), R.EqD x 1 → R.Reaches (R.drift h) x Z := by
  have big := c.large
  have d := R.base
  have len : R.U (R.D*h) ≤ R.b^h-1 := by
    have l : R.D*h/(2*R.D) < h := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*R.D)).mpr (by
      rw [Nat.mul_comm h,Nat.mul_assoc];omega)
    have : R.U (R.D*h) < R.b^h := R.powStrict l
    omega
  obtain ⟨v,hv⟩ := hc
  let Z := R.row h (R.b+1) (R.b^h) v
  have ready (x : Nat) (hx : x ≤ R.D*(R.b^h*R.b^h)) (px : R.EqD x 1) :
      R.Reaches (R.drift h) x Z ∧ v < (R.b^h:Nat) := by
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
      ((Nat.div_lt_iff_lt_mul (by omega : 0 < 5*R.D)).mpr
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

namespace ZeroCycle.Short.Radix
variable (R : Radix)

def ones : Nat → Nat
  | 0 => 0
  | n+1 => R.b*ones n+1

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
theorem iterLower (e x n : Nat) : x ≤ iter (R.T e) n x := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [iter]
    exact Nat.le_trans (by unfold T F;omega : x ≤ R.T e x) (ih _)

set_option maxHeartbeats 2400000 in
theorem prefixStep (e P L x : Nat) (hx : x < R.b^L) :
    R.T e (P*R.b^L+x) = P*R.b^L+R.T (e+R.s P) x := by
  unfold T F
  rw [R.prefixSum _ _ _ hx]
  omega

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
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
    apply R.localPhase (R.driftPhase (h:=h) (by omega))
    obtain ⟨i,m⟩ := R.zeroReach t ph
    obtain ⟨j,q⟩ := (R.byPower P L).trans (R.digitPhase P)
    have eq : R.s P+e = R.drift h := by unfold P;rw [weight];unfold d;omega
    change (↑(P*R.b^L+y:Nat):Int)+e = _ at m
    exact ⟨i-j,by rw [Int.mul_sub];omega⟩
  exact R.reachTrans t (R.prefixReach loc hv)

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
theorem claim (e x y : Nat) (hx : 0 < e ∨ 0 < x) (hy : 0 < e ∨ 0 < y)
    (px : R.EqD ((x:Int)+e) 0) (py : R.EqD ((y:Int)+e) 0) : R.Meet e x y := by
  obtain ⟨v,h⟩ := R.driftCover (x+y) e
  obtain ⟨i,l⟩ := h x (by omega) hx px
  obtain ⟨j,r⟩ := h y (by omega) hy py
  exact ⟨i,j,l.trans r.symm⟩

end ZeroCycle.Short.Radix

namespace ZeroCycle.Short
namespace Radix
variable (R : Radix)

set_option maxHeartbeats 2400000 in
theorem doublePhase (e x i : Nat) :
    R.EqD ((iter (R.T e) i x:Int)+e) ((2^i*(x+e):Nat):Int) := by
  induction i with
  | zero => simp only [iter,Nat.pow_zero,Nat.one_mul,Int.natCast_add];exact .refl _
  | succ i ih =>
    rw [iter_add _ i 1,Nat.pow_succ,Nat.mul_comm (2^i),Nat.mul_assoc]
    let y := iter (R.T e) i x
    obtain ⟨m,f⟩ := ih
    obtain ⟨n,g⟩ := R.sDiff y
    change (y:Int)+e = _ at f
    change R.EqD ((R.T e y:Int)+e) _
    unfold T F
    exact ⟨m+m+n,by rw [Int.mul_add,Int.mul_add];omega⟩

set_option maxHeartbeats 2400000 in
theorem eventual (e x i : Nat) (p : R.D ∣ 2^i*(x+e)) :
    R.EqD ((iter (R.T e) i x:Int)+e) 0 := by
  apply (R.doublePhase e x i).trans
  obtain ⟨m,f⟩ := p
  exact ⟨m,by rw [f,Int.natCast_mul,Int.zero_add]⟩

set_option maxHeartbeats 2400000 in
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

def radix : Radix := ⟨10, 9, by decide, by decide, rfl, rfl⟩

end ZeroCycle.Short
namespace Classification

structure CycleTable (m : Nat) (label : Nat → Nat) (period : Nat) : Prop where
  stable : ∀ u : Fin m, label ((2*u.val)%m) = label u.val
  covers : ∀ u v : Fin m, label u.val = label v.val →
    ¬ ∀ i : Fin period, (2^i.val*u.val)%m ≠ v.val

variable {m p b d x y : Nat} {l : Nat → Nat}

set_option maxHeartbeats 2400000 in
theorem CycleTable.power (t : CycleTable m l p) (hm : 0 < m) (x i : Nat) :
    l ((2^i*x)%m) = l (x%m) := by
  induction i with
  | zero => rw [Nat.pow_zero,Nat.one_mul]
  | succ i ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^i),Nat.mul_assoc,← Nat.mul_mod_mod]
    exact (t.stable ⟨_,Nat.mod_lt _ hm⟩).trans ih

set_option maxHeartbeats 2400000 in
theorem CycleTable.invariant (t : CycleTable m l p) (hb : 2 ≤ b) (hm : 0 < m)
    (dvd : m ∣ b-1) (d x i : Nat) :
    l ((term b d x i+d)%m) = l ((x+d)%m) := by
  rw [← Nat.mod_mod_of_dvd _ dvd,shifted hb,Nat.mod_mod_of_dvd _ dvd,t.power hm]

def decLabel (r : Nat) := Nat.gcd 9 r

set_option maxHeartbeats 2400000 in
theorem table10 : CycleTable 9 decLabel 6 := by constructor <;> decide

set_option maxHeartbeats 2400000 in
theorem decimalLabel (v : Nat) : decLabel (v%9) = Nat.gcd v 9 := by
  unfold decLabel
  rw [Nat.gcd_comm v 9,Nat.gcd_rec 9 v,Nat.gcd_comm]

end Classification

/- 固定高位前缀会给低位迭代增加常数。记录首次越过分块边界时的余量。 -/

namespace Classification

def OneLabel (b d m : Nat) (l : Nat → Nat) (c : Nat) : Prop :=
  ∀ x y, Permitted d x → Permitted d y →
    l ((x+d)%m) = c → l ((y+d)%m) = c → Meet b d x y

namespace Gate
open ZeroCycle.Short
variable (R : Radix)

variable {e x y n q k w m p c : Nat} {l : Nat → Nat}

set_option maxHeartbeats 2400000 in
theorem termIter (d x n : Nat) :
    term R.b d x n = Radix.iter (R.T d) n x := by
  apply term_eq R.nontriv R.s_zero R.s_div (f:=R.T d)
    (fun _ => rfl) (fun _ => rfl)
  intro i z
  rw [Radix.iter_add _ i 1]
  rfl

set_option maxHeartbeats 2400000 in
theorem labelPrefix (hm : m ∣ R.b-1) (e q k u : Nat) :
    (q*R.b^k+u+e)%m = (u+(e+R.s q))%m := by
  have a := digits_mod R.nontriv (q*R.b^k)
  rw [digits_unique R.nontriv R.s_zero R.s_div] at a
  have g : R.s (q*R.b^k) = R.s q := by
    simpa only [Nat.add_zero,R.s_zero] using R.prefixSum q k 0 (R.pow_pos _)
  rw [g] at a
  have h : R.s q%m = (q*R.b^k)%m := by
    rw [← Nat.mod_mod_of_dvd _ hm,a,Nat.mod_mod_of_dvd _ hm]
  rw [Nat.add_assoc,← Nat.mod_add_mod,← h,Nat.mod_add_mod,
    show R.s q+(u+e) = u+(e+R.s q) by omega]

set_option maxHeartbeats 2400000 in
theorem exitLift (e q k u v : Nat) (hu : u < R.b^k)
    (hit : R.Reaches (e+R.s q) u v) (hv : R.b^k ≤ v) :
    ∃ z, R.b^k ≤ z ∧ z ≤ v ∧ R.Reaches e (q*R.b^k+u) (q*R.b^k+z) ∧
      R.Reaches (e+R.s q) z v := by
  obtain ⟨i,h⟩ := hit
  induction i generalizing u with
  | zero => change u = v at h; omega
  | succ i ih =>
    rw [Radix.iter] at h
    let t := R.T (e+R.s q) u
    have s : R.Reaches e (q*R.b^k+u) (q*R.b^k+t) := ⟨1,R.prefixStep e q k u hu⟩
    by_cases ht : t < R.b^k
    · obtain ⟨z,a,f,g,r⟩ := ih t ht h
      exact ⟨z,a,f,R.reachTrans s g,r⟩
    have a := R.iterLower (e+R.s q) t i
    change Radix.iter _ i t = v at h
    rw [h] at a
    exact ⟨t,by omega,a,s,i,h⟩

set_option maxHeartbeats 2400000 in
theorem arrival (hx : Permitted e x) (hcut : x < q*R.b^k)
    (outer : ∀ i < q*R.b^k, R.s i+e ≤ R.b^k)
    (inner : e+R.s q+R.D*k ≤ w+1) :
    ∃ u ≤ w, R.Reaches e x ((q+1)*R.b^k+u) := by
  have pos := R.pow_pos k
  obtain ⟨v,hv,g⟩ := R.entry (B:=R.b^k-1) hx (Nat.le_of_lt hcut)
    (fun i hi => by have := outer i hi;omega)
  have a : 0 < e+R.s q ∨ 0 < v := by
    have hq : 0 < q := by
      by_cases z : q = 0
      · rw [z,Nat.zero_mul] at hcut;omega
      omega
    have := R.s_pos _ hq
    omega
  obtain ⟨u,hu,t⟩ := R.entry (d:=e+R.s q) (N:=R.b^k) (B:=w) a (by omega)
    (fun i hi => by have := R.lowDigits _ _ hi;omega)
  obtain ⟨z,hz,zu,reach,_⟩ := exitLift R _ q k v _ (by omega) t (by omega)
  refine ⟨z-R.b^k,by omega,?_⟩
  rw [Nat.succ_mul,Nat.add_assoc,Nat.add_sub_of_le hz]
  exact R.reachTrans g reach

structure Band (e n q k w : Nat) : Prop where
  cutoff : n < q*R.b^k
  outer : ∀ i < q*R.b^k, R.s i+e ≤ R.b^k
  inner : e+R.s q+R.D*k ≤ w+1

set_option maxHeartbeats 2400000 in
theorem enter (table : CycleTable m l p) (hm : 0 < m) (dvd : m ∣ R.b-1)
    (h : Band R e n q k w) (hx : Permitted e x) (hxn : x ≤ n)
    (lab : l ((x+e)%m) = c) :
    ∃ u ≤ w, R.Reaches e x ((q+1)*R.b^k+u) ∧ l ((u+(e+R.s (q+1)))%m) = c ∧
      ∃ i : Nat, 0 < i ∧ ((q+1)*R.b^k+u+e)%(R.b-1) = (2^i*(x+e))%(R.b-1) := by
  obtain ⟨u,hu,i,r⟩ := arrival R hx (Nat.lt_of_le_of_lt hxn h.cutoff) h.outer h.inner
  refine ⟨u,hu,⟨i,r⟩,?_,i,?_,?_⟩
  · rw [← labelPrefix R dvd,← r,← termIter,table.invariant R.nontriv hm dvd,lab]
  · by_cases hi : i = 0
    · subst i
      change x = (q+1)*R.b^k+u at r
      rw [Nat.succ_mul] at r
      have := h.cutoff
      omega
    omega
  rw [← r,← termIter,shifted R.nontriv]

def Doubled (base u : Nat) := ∃ z : Nat, u%(base-1) = 2*z%(base-1)

set_option maxHeartbeats 2400000 in
theorem fromBands (table : CycleTable m l p) (hm : 0 < m) (dvd : m ∣ R.b-1)
    (bands : ∀ n : Nat, ∃ q k w J, Band R e n q k w ∧
      ∀ u ≤ w, l ((u+(e+R.s (q+1)))%m) = c → Doubled R.b (u+(e+R.s (q+1))) →
        R.Reaches e ((q+1)*R.b^k+u) J) :
    OneLabel R.b e m l c := by
  intro x y hx hy lx ly
  obtain ⟨q,k,w,J,h,hit⟩ := bands (x+y)
  have both (z : Nat) (hz : Permitted e z) (zn : z ≤ x+y) (lz : l ((z+e)%m) = c) :
      ∃ i, term R.b e z i = J := by
    obtain ⟨u,hu,r,a,i,hi,g⟩ := enter R table hm dvd h hz zn lz
    have even : Doubled R.b (u+(e+R.s (q+1))) := by
      refine ⟨2^(i-1)*(z+e),?_⟩
      rw [← labelPrefix R (Nat.dvd_refl (R.b-1)),g,← Nat.mul_assoc,← Nat.pow_succ',
        show (i-1).succ = i by omega]
    obtain ⟨i,g⟩ := R.reachTrans r (hit u hu a even)
    exact ⟨i,(termIter R _ _ _).trans g⟩
  obtain ⟨i,a⟩ := both x hx (by omega) lx
  obtain ⟨j,g⟩ := both y hy (by omega) ly
  exact ⟨i,j,a.trans g.symm⟩

end Gate
end Classification

namespace Classification.Gate

open ZeroCycle.Short
variable (R : Radix)

structure Placement (e h a d τ : Nat) : Prop where
  large : 61 ≤ R.b^h
  lower : e < d
  tail : 0 < τ
  balance : d+R.D*τ+R.D*h+a = R.b^h+1

set_option maxHeartbeats 2400000 in
theorem before (r τ j : Nat) (ht : 0 < τ) (hj : j ≤ 4) :
    R.s (R.ones (r+1)*R.b^τ-1-j)+j = r+R.D*τ := by
  have small : j < R.b := by have := R.large;omega
  have big : j < R.b^τ := Nat.lt_of_lt_of_le small (by
    simpa only [Nat.pow_one] using R.pow_mono (show 1 ≤ τ from ht))
  have id : R.ones (r+1)*R.b^τ-1-j = (R.b*R.ones r)*R.b^τ+(R.b^τ-1-j) := by
    rw [Radix.ones,Nat.succ_mul];omega
  have w := R.complement τ j big
  rw [R.small j small] at w
  have f : R.s (R.b*R.ones r) = r := by
    simpa only [Nat.add_zero,(R.onesSpec r).1] using R.digit (R.ones r) 0 R.pos
  rw [id,R.prefixSum _ _ _ (by omega),f]
  omega

set_option maxHeartbeats 2400000 in
theorem place {n e h a d τ : Nat} (hn : n ≤ h) (spec : Placement R e h a d τ) :
    ∃ M, 5 ≤ M ∧ Band R e n (M-4) (h+h) (R.b^h+R.D*h) ∧
      e+R.s (M+1) = d ∧
      ∀ j ≤ 4, e+R.s (M-j)+R.D*h+(a+j) = R.b^h := by
  obtain ⟨large,lower,tail,bal⟩ := spec
  let r := d-e-1
  let N := R.ones (r+1)
  let M := N*R.b^τ-1
  obtain ⟨weight,sm,lo⟩ := R.onesSpec (r+1)
  have nb : 0 < N := by unfold N;omega
  have bt : R.b ≤ R.b^τ := by simpa only [Nat.pow_one] using R.pow_mono (show 1 ≤ τ from tail)
  have one := Nat.le_mul_of_pos_left (R.b^τ) nb
  have mb : 5 ≤ M := by have := R.large;unfold M;omega
  have coeff (j : Nat) (hj : j ≤ 4) : e+R.s (M-j)+R.D*h+(a+j) = R.b^h := by
    have eq : R.s (M-j)+j = r+R.D*τ := before R r τ j tail hj
    unfold r at *;omega
  refine ⟨M,mb,⟨?_,?_,?_⟩,?_,coeff⟩
  · have := R.grows (h+h)
    have := Nat.le_mul_of_pos_left (R.b^(h+h)) (show 0 < M-4 by omega)
    omega
  · intro i hi
    have lim : M-4 ≤ R.b^(r+1+τ) := by
      rw [Nat.pow_add]
      have := Nat.mul_le_mul_right (R.b^τ) (show N ≤ R.b^(r+1) from Nat.le_of_lt sm)
      unfold M;omega
    have small := Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right _ lim)
    rw [← Nat.pow_add] at small
    have u := R.lowDigits _ i small
    have bound : r+1+τ+(h+h) ≤ 4*R.b^h := by
      have := Nat.le_mul_of_pos_left τ R.dPos
      have := R.grows h
      unfold r;omega
    have t := Nat.mul_le_mul R.maxD bound
    have sq := Nat.mul_le_mul_right (R.b^h) large
    rw [Nat.pow_add]
    omega
  · have := coeff 4 (by decide)
    rw [Nat.mul_add];omega
  · rw [show M+1 = N*R.b^τ by unfold M;omega]
    have dig : R.s (N*R.b^τ) = R.s N := by
      simpa only [Nat.add_zero,R.s_zero] using R.prefixSum N τ 0 (R.pow_pos _)
    rw [dig,show R.s N = r+1 from weight];unfold r;omega

end Classification.Gate

namespace Classification.Gate

open ZeroCycle.Short
variable (R : Radix)

def Cross (k d u v : Nat) : Prop :=
  ∃ t, R.Reaches d u t ∧ t < R.b^k ∧ R.T d t = R.b^k+v

set_option maxHeartbeats 2400000 in
theorem crossLift {k e q u v : Nat} (h : Cross R k (e+R.s q) u v) :
    R.Reaches e (q*R.b^k+u) ((q+1)*R.b^k+v) := by
  obtain ⟨t,r,lt,eq⟩ := h
  apply R.reachTrans (R.prefixReach r lt)
  refine ⟨1,?_⟩
  change R.T e _ = _
  rw [R.prefixStep _ _ _ _ lt,eq,Nat.succ_mul,Nat.add_assoc]

def Chain (h a d : Nat) : Nat → Nat → Nat → Prop
  | 0,u,J => R.Reaches d u J ∧ J < R.b^(h+h)
  | j+1,u,J => ∃ v, Cross R (h+h) (R.b^h-R.D*h-(a+j)) u v ∧ Chain h a d j v J

set_option maxHeartbeats 2400000 in
theorem chainLift {e M h a d j u J : Nat}
    (large : 5 ≤ M) (post : e+R.s (M+1) = d)
    (coeff : ∀ i ≤ 4, e+R.s (M-i)+R.D*h+(a+i) = R.b^h)
    (hj : j ≤ 4) (path : Chain R h a d j u J) :
    R.Reaches e ((M+1-j)*R.b^(h+h)+u) ((M+1)*R.b^(h+h)+J) := by
  induction j generalizing u with
  | zero =>
    rw [Chain,← post] at path
    exact R.prefixReach path.1 path.2
  | succ j ih =>
    rw [Chain] at path
    obtain ⟨v,t,r⟩ := path
    have loc : R.b^h-R.D*h-(a+j) = e+R.s (M-j) := by have := coeff j (by omega);omega
    rw [loc] at t
    rw [show M+1-(j+1) = M-j by omega]
    apply R.reachTrans (crossLift R t)
    rw [show M-j+1 = M+1-j by omega]
    exact ih (by omega) r

def FourBlocks (e a m : Nat) (l : Nat → Nat) (c : Nat) : Prop :=
  ∀ n : Nat, ∃ h d τ J, n ≤ h ∧ Placement R e h a d τ ∧
    ∀ u ≤ R.b^h+R.D*h, l ((u+(R.b^h-R.D*h-(a+3)))%m) = c →
      Doubled R.b (u+(R.b^h-R.D*h-(a+3))) → Chain R h a d 4 u J

set_option maxHeartbeats 2400000 in
theorem fromChains {m p e a c : Nat} {l : Nat → Nat} (t : CycleTable m l p)
    (hm : 0 < m) (dvd : m ∣ R.b-1) (run : FourBlocks R e a m l c) :
    OneLabel R.b e m l c := by
  apply fromBands R t hm dvd
  intro n
  obtain ⟨h,d,τ,J,hn,spec,localRun⟩ := run n
  obtain ⟨M,large,band,post,coeff⟩ := place R hn spec
  refine ⟨M-4,h+h,R.b^h+R.D*h,(M+1)*R.b^(h+h)+J,band,?_⟩
  have init : e+R.s (M-4+1) = R.b^h-R.D*h-(a+3) := by
    rw [show M-4+1 = M-3 by omega]
    have := coeff 3 (by decide)
    omega
  intro u hu label db
  rw [init] at label db
  rw [show M-4+1 = M+1-4 by omega]
  exact chainLift R large post coeff (by decide : 4 ≤ 4) (localRun u hu label db)

end Classification.Gate

namespace Classification.Clock

open ZeroCycle.Short
variable (R : Radix)

def pos (h i : Nat) (w : Int) : Nat := (((i+1)*R.b^h:Nat)-1-w : Int).toNat

def Valid (h : Nat) (w : Int) : Prop := -(R.b^h:Nat) ≤ w ∧ w < (R.b^h:Nat)

def drift (h a : Nat) := R.b^h-R.D*h-a

def trial (h a i : Nat) (w : Int) : Int :=
  if 0 ≤ w then w+R.s w.toNat+a-R.s i
  else w+(R.D*h:Nat)+a-R.s (-1-w).toNat-R.s (i+1)

variable {h a i j : Nat} {w z : Int}

set_option maxHeartbeats 2400000 in
theorem posEq (i : Nat) (hw : w < (R.b^h:Nat)) :
    (pos R h i w : Int) = ((i+1)*R.b^h:Nat)-1-w := by
  have := Nat.le_mul_of_pos_left (R.b^h) (by omega : 0 < i+1)
  unfold pos;omega

set_option maxHeartbeats 2400000 in
theorem reset (h i : Nat) (z : Int) :
    pos R h i (z-(R.b^h:Nat)) = pos R h (i+1) z := by
  unfold pos
  rw [Nat.succ_mul (i+1)]
  congr 1;omega

set_option maxHeartbeats 2400000 in
theorem start (h u : Nat) : pos R h 0 ((R.b^h:Nat)-1-(u:Int)) = u := by
  unfold pos
  rw [Nat.one_mul]
  omega

set_option maxHeartbeats 2400000 in
theorem step (fit : R.D*h+a ≤ R.b^h) (ok : Valid R h w) (i : Nat) :
    R.T (drift R h a) (pos R h i w) = pos R h (i+1) (trial R h a i w) := by
  obtain ⟨low,high⟩ := ok
  have eq := posEq R i high
  unfold Radix.T Radix.F drift trial
  split
  · have hu : w.toNat < R.b^h := by omega
    have t := R.complement h w.toNat hu
    have id : pos R h i w = i*R.b^h+(R.b^h-1-w.toNat) := by
      rw [Nat.succ_mul] at eq
      omega
    rw [id,R.prefixSum _ _ _ (by omega)]
    unfold pos
    rw [Nat.succ_mul (i+1),Nat.succ_mul i]
    omega
  · have hu : (-1-w).toNat < R.b^h := by omega
    have id : pos R h i w = (i+1)*R.b^h+(-1-w).toNat := by omega
    rw [id,R.prefixSum _ _ _ hu]
    unfold pos
    rw [Nat.succ_mul (i+1)]
    omega

set_option maxHeartbeats 2400000 in
theorem repeatSmall (fit : R.D*h+a ≤ R.b^h) (ok : Valid R h w)
    (big : (R.b^h:Nat) ≤ trial R h a i w) :
    0 ≤ w ∧ 0 ≤ trial R h a i w-(R.b^h:Nat) ∧
    trial R h a i w-(R.b^h:Nat) < (R.D*h+a:Nat) ∧
    Valid R h (trial R h a i w-(R.b^h:Nat)) := by
  obtain ⟨low,high⟩ := ok
  have := R.lowDigits h w.toNat (by omega)
  unfold Valid trial at *
  split at big <;> rename_i g
  · rw [if_pos g];omega
  omega

inductive Move (h a i : Nat) (w : Int) : Nat → Int → Prop
  | advance (ok : Valid R h w) (small : trial R h a i w < (R.b^h:Nat)) :
      Move h a i w (i+1) (trial R h a i w)
  | repeatRow (ok : Valid R h w) (big : (R.b^h:Nat) ≤ trial R h a i w) :
      Move h a i w i (trial R h a i w-(R.b^h:Nat))

set_option maxHeartbeats 2400000 in
theorem moveStep (fit : R.D*h+a ≤ R.b^h) (u : Move R h a i w j z) :
    R.T (drift R h a) (pos R h i w) = pos R h j z := by
  cases u with
  | advance ok _ => exact step R fit ok _
  | repeatRow ok _ => rw [step R fit ok,reset]

end Classification.Clock

namespace Classification.Clock
open ZeroCycle.Short
variable (R : Radix)

inductive Run (h a u : Nat) : Nat → Nat → Int → Prop
  | init : Run h a u 0 0 ((R.b^h:Nat)-1-(u:Int))
  | advance {i r w} (past : Run h a u i r w) (ok : Valid R h w)
      (small : trial R h a i w < (R.b^h:Nat)) :
      Run h a u (i+1) r (trial R h a i w)
  | repeatRow {i r w} (past : Run h a u i r w) (ok : Valid R h w)
      (big : (R.b^h:Nat) ≤ trial R h a i w) :
      Run h a u i (r+1) (trial R h a i w-(R.b^h:Nat))

variable {h a i r u : Nat} {w : Int}

set_option maxHeartbeats 2400000 in
theorem runTime (fit : R.D*h+a ≤ R.b^h) (p : Run R h a u i r w) :
    Radix.iter (R.T (drift R h a)) (i+r) u = pos R h i w := by
  induction p with
  | init => exact (start R _ _).symm
  | @advance i r w _ ok _ ih =>
    rw [Nat.add_right_comm,Radix.iter_add _ (i+r) 1,ih]
    exact step R fit ok _
  | @repeatRow i r w _ ok _ ih =>
    rw [← Nat.add_assoc,Radix.iter_add _ (i+r) 1,ih,reset]
    exact step R fit ok _

set_option maxHeartbeats 2400000 in
theorem runHigh (fit : R.D*h+a ≤ R.b^h) (p : Run R h a u i r w) :
    w < (R.b^h:Nat) := by
  cases p with
  | init => omega
  | advance _ _ small => exact small
  | repeatRow _ ok big => exact (repeatSmall R fit ok big).2.2.2.2

set_option maxHeartbeats 2400000 in
theorem phase (fit : R.D*h+a ≤ R.b^h) (p : Run R h a u i r w) :
    R.EqD (w-i+a-1) (-((2^(i+r)*(u+drift R h a):Nat):Int)) := by
  have doubled := R.doublePhase (drift R h a) u (i+r)
  rw [runTime R fit p] at doubled
  obtain ⟨j,e⟩ := doubled
  obtain ⟨k,f⟩ := R.byPower (i+1) h
  obtain ⟨l,g⟩ := R.powPhase h
  have z := posEq R i (runHigh R fit p)
  have d : drift R h a+R.D*h+a = R.b^h := by unfold drift;omega
  refine ⟨k+l-h-j,?_⟩
  rw [Int.mul_sub,Int.mul_sub,Int.mul_add]
  omega

set_option maxHeartbeats 2400000 in
theorem cross (fit : R.D*h+a ≤ R.b^h) (p : Run R h a u i r w)
    (ok : Valid R h w) (lt : pos R h i w < R.b^(h+h))
    {v : Nat} (out : pos R h (i+1) (trial R h a i w) = R.b^(h+h)+v) :
    Gate.Cross R (h+h) (drift R h a) u v :=
  ⟨_,⟨i+r,runTime R fit p⟩,lt,(step R fit ok i).trans out⟩

set_option maxHeartbeats 2400000 in
theorem earlyCross (fit : R.D*h+a ≤ R.b^h) (p : Run R h a u i r w)
    (ok : Valid R h w) (last : i+2 = R.b^h) (out : trial R h a i w < 0) :
    Gate.Cross R (h+h) (drift R h a) u (-1-trial R h a i w).toNat := by
  apply cross R fit p ok
  · have t := posEq R i ok.2
    have eq := Nat.succ_mul (i+1) (R.b^h)
    rw [show (i+1).succ = R.b^h from last] at eq
    rw [Nat.pow_add]
    have := ok.1
    omega
  unfold pos
  rw [show i+1+1 = R.b^h from last,Nat.pow_add]
  omega

set_option maxHeartbeats 2400000 in
theorem lateCross (fit : R.D*h+a ≤ R.b^h) (p : Run R h a u i r w)
    (ok : Valid R h w) (last : i+1 = R.b^h) (nonneg : 0 ≤ w)
    (out : trial R h a i w < (R.b^h:Nat)) :
    Gate.Cross R (h+h) (drift R h a) u ((R.b^h:Nat)-1-trial R h a i w).toNat := by
  apply cross R fit p ok
  · have t := posEq R i ok.2
    rw [last] at t
    rw [Nat.pow_add];omega
  unfold pos
  rw [Nat.succ_mul (i+1),last,Nat.pow_add]
  omega

end Classification.Clock

namespace Classification.Clock
open ZeroCycle.Short
variable (R : Radix)

variable {h a u i r V : Nat} {w : Int}

set_option maxHeartbeats 2400000 in
theorem below (fit : R.D*h+a ≤ R.b^h) (init : u ≤ R.b^h+R.D*h)
    (bound : R.Rev (2*R.D) (R.D*h) V false)
    (p : Run R h a u i r w) (hi : i < R.b^h) : -1-w ≤ (V:Int) := by
  obtain ⟨f,hf⟩ := bound (-(a:Int)) (by omega)
  suffices t : -1-w ≤ (f (R.b^h-1-i):Int) by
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
    have eq : R.b^h-1-i = t+1 := by unfold t;omega
    rw [eq] at past
    have dig := R.complement h (i+1) hi
    change R.s t+_ = R.D*h at dig
    change -1-trial R h a i w ≤ (f t:Int)
    unfold trial
    split
    · have := R.lowDigits h i (by omega)
      have := (hf t).1
      omega
    have g := (hf t).2.2 (-1-w).toNat (by omega) (by intro e;contradiction)
    unfold Radix.F at g
    omega

set_option maxHeartbeats 2400000 in
theorem safe (large : R.b^R.B ≤ h) (fit : R.D*h+a ≤ R.b^h) (init : u ≤ R.b^h+R.D*h)
    (p : Run R h a u i r w) (hi : i < R.b^h) :
    Valid R h w ∧ 2*(-1-w) ≤ (R.b^h:Nat) := by
  obtain ⟨V,lim,t⟩ := R.unphasedExp h large
  have := below R fit init (R.revMono t (by omega) (by omega) (Nat.le_refl _)) p hi
  have := runHigh R fit p
  have := R.pow_pos h
  unfold Valid;omega

end Classification.Clock

namespace Classification.Clock
open ZeroCycle.Short
variable (R : Radix)

variable {h a u i r : Nat} {w : Int}

structure Setup (h a u : Nat) : Prop where
  large : R.b^R.B ≤ h
  coeff : a ≤ 2*R.D
  init : u ≤ R.b^h+R.D*h

set_option maxHeartbeats 2400000 in
theorem twice (s : Setup R h a u) : 2*(R.D*h+a) ≤ R.b^h := by
  obtain ⟨V,lim,t⟩ := R.unphasedExp h s.large
  obtain ⟨f,g⟩ := t 0 (by omega)
  have := g 0
  have := s.coeff
  omega

set_option maxHeartbeats 2400000 in
theorem fits (s : Setup R h a u) : R.D*h+a ≤ R.b^h := by have := twice R s;omega

set_option maxHeartbeats 2400000 in
theorem ready (s : Setup R h a u) (hi : i < R.b^h) (p : Run R h a u i r w) :
    ∃ r' z, r ≤ r' ∧ r'≤ r+1 ∧ Run R h a u i r' z ∧
      trial R h a i z < (R.b^h:Nat) := by
  by_cases small : trial R h a i w < (R.b^h:Nat)
  · exact ⟨r,w,Nat.le_refl _,by omega,p,small⟩
  have ok := (safe R s.large (fits R s) s.init p hi).1
  have big := Int.le_of_not_gt small
  let z := trial R h a i w-(R.b^h:Nat)
  refine ⟨r+1,z,by omega,Nat.le_refl _,.repeatRow p ok big,?_⟩
  obtain ⟨_,low,ub,val⟩ := repeatSmall R (fits R s) ok big
  change 0 ≤ z at low
  change z < (R.D*h+a:Nat) at ub
  have g : z < (R.b^h:Nat) := val.2
  have := R.lowDigits h z.toNat (by omega)
  have := twice R s
  rw [trial,if_pos low]
  omega

set_option maxHeartbeats 2400000 in
theorem visit (s : Setup R h a u) (hi : i < R.b^h) :
    ∃ r ≤ i, ∃ w, Run R h a u i r w := by
  induction i with
  | zero => exact ⟨0,Nat.le_refl _,_,.init⟩
  | succ i ih =>
    obtain ⟨r,hr,w,p⟩ := ih (by omega)
    obtain ⟨r',z,_,lim,t,small⟩ := ready R s (by omega) p
    have ok := (safe R s.large (fits R s) s.init t (by omega)).1
    exact ⟨r',by omega,_,.advance t ok small⟩

def Exit (h a u n v : Nat) :=
  Gate.Cross R (h+h) (drift R h a) u v ∧
  Radix.iter (R.T (drift R h a)) n u = R.b^(h+h)+v

set_option maxHeartbeats 2400000 in
theorem lastNegative (s : Setup R h a u) (last : i+1 = R.b^h)
    (p : Run R h a u i r w) (neg : w < 0) :
    Exit R h a u (i+r) (-1-w).toNat := by
  constructor
  · cases p with
    | init => have := R.pow_pos R.B; have := s.large;have := R.grows h;omega
    | advance past ok _ => exact earlyCross R (fits R s) past ok last neg
    | repeatRow _ ok big => have := (repeatSmall R (fits R s) ok big).2.1;omega
  rw [runTime R (fits R s) p,pos,last,Nat.pow_add];omega

set_option maxHeartbeats 2400000 in
theorem lastPositive (s : Setup R h a u) (last : i+1 = R.b^h)
    (p : Run R h a u i r w) (posw : 0 ≤ w) (small : trial R h a i w < (R.b^h:Nat)) :
    Exit R h a u (i+r+1) ((R.b^h:Nat)-1-trial R h a i w).toNat := by
  have ok := (safe R s.large (fits R s) s.init p (by omega)).1
  refine ⟨lateCross R (fits R s) p ok last posw small,?_⟩
  rw [Radix.iter_add _ (i+r) 1,runTime R (fits R s) p]
  change R.T _ _ = _
  rw [step R (fits R s) ok,pos,Nat.succ_mul (i+1),last,Nat.pow_add]
  omega

set_option maxHeartbeats 2400000 in
theorem passage (s : Setup R h a u) :
    ∃ n v, R.b^h-1 ≤ n ∧ n ≤ 2*R.b^h ∧ v ≤ R.b^h+R.D*h ∧ Exit R h a u n v := by
  let i := R.b^h-1
  have hi : i < R.b^h := by have := R.pow_pos h;unfold i;omega
  have last : i+1 = R.b^h := by unfold i at *;omega
  obtain ⟨r,hr,w,p⟩ := visit R s hi
  obtain ⟨k,z,_,hk,t,small⟩ := ready R s hi p
  by_cases neg : z < 0
  · have := (safe R s.large (fits R s) s.init t hi).2
    exact ⟨_,_,by omega,by omega,by omega,lastNegative R s last t neg⟩
  have nonneg : 0 ≤ z := by omega
  refine ⟨i+k+1,_,by omega,by omega,?_,lastPositive R s last t nonneg small⟩
  have := R.lowDigits h i hi
  rw [trial,if_pos nonneg]
  omega

end Classification.Clock

namespace Classification.Clock
open ZeroCycle.Short
variable (R : Radix)

variable {h a u v n m p c j d τ e J : Nat} {l : Nat → Nat}

set_option maxHeartbeats 2400000 in
theorem blockResidue (k v d : Nat) :
    (R.b^k+v+d)%(R.b-1) = (v+(d+1))%(R.b-1) := by
  have eq := digits_mod R.nontriv (R.b^k)
  rw [digits_unique R.nontriv R.s_zero R.s_div,R.powSum] at eq
  rw [Nat.add_assoc,← Nat.mod_add_mod,← eq,Nat.mod_add_mod,
      show 1+(v+d) = v+(d+1) by omega]

def Admits (m : Nat) (l : Nat → Nat) (c h a u : Nat) : Prop :=
  u ≤ R.b^h+R.D*h ∧ l ((u+drift R h a)%m) = c ∧ Gate.Doubled R.b (u+drift R h a)

set_option maxHeartbeats 2400000 in
theorem transport (t : CycleTable m l p) (hm : 0 < m) (dvd : m ∣ R.b-1)
    (s : Setup R h (a+1) u) (input : Admits R m l c h (a+1) u)
    (hn : 0 < n) (hv : v ≤ R.b^h+R.D*h) (out : Exit R h (a+1) u n v) :
    Admits R m l c h a v := by
  have inc : drift R h a = drift R h (a+1)+1 := by
    have := fits R s
    unfold drift;omega
  have eq : term R.b (drift R h (a+1)) u n = R.b^(h+h)+v :=
    (Gate.termIter R _ _ _).trans out.2
  refine ⟨hv,?_,?_⟩
  · rw [inc,← Nat.mod_mod_of_dvd _ dvd,← blockResidue R (h+h),Nat.mod_mod_of_dvd _ dvd,
      ← eq,t.invariant R.nontriv hm dvd,input.2.1]
  refine ⟨2^(n-1)*(u+drift R h (a+1)),?_⟩
  rw [inc,← blockResidue R (h+h),← eq,shifted R.nontriv,
    ← Nat.mul_assoc,← Nat.pow_succ',show (n-1).succ = n by omega]

def Passes (h a u n v : Nat) : Prop :=
  R.b^h-1 ≤ n ∧ n ≤ 2*R.b^h ∧ v ≤ R.b^h+R.D*h ∧ Exit R h a u n v

set_option maxHeartbeats 2400000 in
theorem next (t : CycleTable m l p) (hm : 0 < m) (dvd : m ∣ R.b-1)
    (large : R.b^R.B ≤ h) (coeff : a+1 ≤ 2*R.D)
    (input : Admits R m l c h (a+1) u) :
    ∃ n v, Passes R h (a+1) u n v ∧ Admits R m l c h a v := by
  have s : Setup R h (a+1) u := ⟨large,coeff,input.1⟩
  obtain ⟨n,v,hn,lim,hv,g⟩ := passage R s
  have := R.pow_pos R.B
  have := R.grows h
  exact ⟨n,v,⟨hn,lim,hv,g⟩,transport R t hm dvd s input (by omega) hv g⟩

end Classification.Clock

namespace Classification.Clock
open ZeroCycle.Short
variable (R : Radix)

variable {k d u x y h a i r n : Nat} {w : Int}

set_option maxHeartbeats 2400000 in
theorem crossUnique (g : Gate.Cross R k d u x) (f : Gate.Cross R k d u y) : x = y := by
  obtain ⟨t,⟨i,rfl⟩,ht,et⟩ := g
  obtain ⟨s,⟨j,rfl⟩,hs,es⟩ := f
  have bound (m n v : Nat)
      (out : R.T d (Radix.iter (R.T d) m u) = R.b^k+v)
      (lt : Radix.iter (R.T d) n u < R.b^k) : n ≤ m := by
    by_cases le : n ≤ m
    · exact le
    have eq : n = m+1+(n-(m+1)) := by omega
    have low := R.iterLower d (R.b^k+v) (n-(m+1))
    rw [eq,Radix.iter_add,Radix.iter_add _ m 1] at lt
    change Radix.iter (R.T d) (n-(m+1)) (R.T d (Radix.iter (R.T d) m u)) < R.b^k at lt
    rw [out] at lt
    omega
  have := bound i j x et hs
  have := bound j i y es ht
  rw [show i = j by omega] at et
  omega

def output (h a : Nat) (w : Int) : Nat :=
  if w < 0 then (-1-w).toNat else ((R.b^h:Nat)-1-w-R.s w.toNat-a+(R.D*h:Nat) : Int).toNat

set_option maxHeartbeats 2400000 in
theorem endFormula (s : Setup R h a u) (last : i+1 = R.b^h)
    (p : Run R h a u i r w) (small : trial R h a i w < (R.b^h:Nat)) :
    Gate.Cross R (h+h) (drift R h a) u (output R h a w) := by
  unfold output
  split
  next neg => exact (lastNegative R s last p neg).1
  next nonneg =>
    have g : 0 ≤ w := by omega
    have dig := R.complement h 0 (R.pow_pos _)
    rw [R.s_zero,Nat.add_zero,Nat.sub_zero,show R.b^h-1 = i by omega] at dig
    have t := (lastPositive R s last p g small).1
    rw [trial,if_pos g,dig] at t
    rw [show ((R.b^h:Nat)-1-w-R.s w.toNat-a+(R.D*h:Nat) : Int)=
      (R.b^h:Nat)-1-(w+R.s w.toNat+a-(R.D*h:Nat)) by omega]
    exact t

set_option maxHeartbeats 2400000 in
theorem identify (s : Setup R h a u) (last : i+1 = R.b^h)
    (p : Run R h a u i r w) (small : trial R h a i w < (R.b^h:Nat))
    (hit : Passes R h a u n x) : x = output R h a w :=
  crossUnique R hit.2.2.2.1 (endFormula R s last p small)

end Classification.Clock

namespace Classification.Reverse
open ZeroCycle.Short
variable (R : Radix)

set_option maxHeartbeats 2400000 in
theorem growth (t : Nat) (ht : 5 ≤ t) : 300*t+600 < R.b^t := by
  have g := R.linearGrowth (t-2) (by omega)
  have m := Nat.mul_le_mul (show 6 ≤ R.b from R.large) R.large
  rw [← Nat.pow_two R.b] at m
  have w := Nat.mul_le_mul m (Nat.le_of_lt g)
  rw [← Nat.pow_add,show 2+(t-2) = t by omega] at w
  omega

set_option maxHeartbeats 2400000 in
theorem raise {u H C : Nat} (hu : 5 ≤ u) (hc : C+2 ≤ u)
    (r : R.Rev C H (R.b^u) false) : R.Rev (C+1:Nat) H (R.b^(4*u)) false := by
  apply R.boost (u:=u) (j:=3*u) (by omega) (by omega) (by omega)
  · rw [Nat.mul_left_comm R.D 3]
    have := Nat.le_mul_of_pos_left u R.dPos
    omega
  · rw [show 4*u-3*u = u by omega]
    have := growth R u hu
    have := Nat.mul_le_mul_right (4*u) R.maxD
    omega
  rw [show ((C+1:Nat):Int)-1 = (C:Int) by omega]
  exact r

set_option maxHeartbeats 2400000 in
theorem powerBound (C : Nat) : ∃ T, ∀ t ≥ T, R.Rev C (R.b^t) (R.b^(t+1)) false := by
  induction C with
  | zero =>
    refine ⟨R.b^R.B,?_⟩
    intro t ht
    obtain ⟨V,lim,g⟩ := R.unphasedExp t ht
    have := R.low
    have := R.double (by omega : t < t+1)
    have pivot := R.powPivot (C:=0) (H:=R.b^t) (L:=R.D*t+2*R.D) (U:=V) t
      (by omega) (by omega) (R.revMono g (by omega) (by omega) (by omega))
    exact R.revMono pivot (by omega) (by omega) (by omega)
  | succ C ih =>
    obtain ⟨T,hT⟩ := ih
    refine ⟨16*(T+C+8),?_⟩
    intro t ht
    let s := t/16-1
    have l : T+C+7 ≤ s := by unfold s;omega
    have u : 16*(s+1) ≤ t ∧ t < 16*(s+2) := by unfold s;omega
    have small : R.D*t+(C+1) ≤ R.b^s := by
      have := growth R s (by omega)
      have := Nat.mul_le_mul_right t R.maxD
      omega
    have r := raise R (by omega) (by omega) (hT s (by omega))
    have rr := raise R (by omega) (by omega) r
    have lim : R.b^(4*(4*(s+1))) ≤ R.b^t := R.pow_mono (by omega)
    have cap : R.Rev (((C+1:Nat):Int)+1) (R.b^s) (R.b^t) false :=
      R.revMono rr (by omega) (by omega) lim
    have pivot := R.powPivot (C:=(C+1:Nat)) (H:=R.b^t) t (by omega) (by omega) cap
    have := R.double (by omega : t < t+1)
    exact R.revMono pivot (by omega) (by omega) (by omega)

end Classification.Reverse

namespace Classification.Reverse
open ZeroCycle.Short
variable (R : Radix)

set_option maxHeartbeats 2400000 in
theorem truncate {H C t r : Nat} (size : H < R.b^(t+r))
    (room : R.D*(t+r)+C ≤ R.b^t) (bound : R.Rev ((C+R.D*r:Nat):Int) (R.b^t) (R.b^(t+1)) false) :
    R.Rev C H (H+R.b^(t+1)) false := by
  let q := H/R.b^t
  let K := q*R.b^t
  have qsmall : q < R.b^r := by
    apply (Nat.div_lt_iff_lt_mul (R.pow_pos _)).mpr
    rw [← Nat.pow_add,Nat.add_comm r];exact size
  have g : R.s K ≤ R.D*r := by
    have e : R.s K = R.s q := by
      simpa only [Nat.add_zero,R.s_zero] using R.prefixSum q t 0 (R.pow_pos _)
    rw [e];exact R.lowDigits _ _ qsmall
  have sum : K+H%R.b^t = H := by
    unfold K q
    rw [Nat.mul_comm,Nat.div_add_mod]
  have below : K ≤ H := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq sum)
  have := Nat.mod_lt H (R.pow_pos t)
  have cap : R.Rev ((C:Int)+R.s K) (R.b^t) (R.b^(t+1)) false :=
    R.revMono bound (by omega) (by omega) (by omega)
  have cover : ∀ x < K, (R.F x:Int)+C ≤ (K:Int)+(R.b^t:Nat) := by
    intro x hx
    have := R.lowDigits (t+r) x (by omega)
    unfold Radix.F;omega
  have pivot := R.pivotRev (H:=H) (by omega) cover cap
  exact R.revMono pivot (by omega) (by omega) (by omega)

set_option maxHeartbeats 2400000 in
theorem sharp (C q : Nat) :
    ∃ H₀, ∀ H ≥ H₀, ∃ E, R.b^q*E ≤ H ∧ R.Rev C H (H+E) false := by
  let r := q+2
  obtain ⟨T,power⟩ := powerBound R (C+R.D*r)
  refine ⟨R.b^(T+C+2*r+6),?_⟩
  intro H hH
  obtain ⟨m,lo,hi⟩ := R.ilog H (Nat.lt_of_lt_of_le (R.pow_pos _) hH)
  have long : T+C+2*r+6 ≤ m := by
    by_cases small : m < T+C+2*r+6
    · have := R.pow_mono (show m+1 ≤ T+C+2*r+6 from small);omega
    omega
  let t := m+1-r
  have big : T+C+r+6 ≤ t := by unfold t;omega
  have eq : t+r = m+1 := by unfold t;omega
  have room : R.D*(t+r)+C ≤ R.b^t := by
    have := growth R t (by omega)
    have := Nat.mul_le_mul_right (t+r) R.maxD
    omega
  refine ⟨R.b^(t+1),?_,truncate R (r:=r) (by rw [eq];exact hi) room (power t (by omega))⟩
  rw [← Nat.pow_add,show q+(t+1) = m by unfold r at eq;omega]
  exact lo

set_option maxHeartbeats 2400000 in
theorem signed (q : Nat) : ∃ h₀, ∀ h ≥ h₀, ∃ E, R.b^q*E ≤ R.D*h ∧
    ∀ a u i r w, R.D*h+a ≤ R.b^h → u ≤ R.b^h+R.D*h → i < R.b^h →
    Clock.Run R h a u i r w → -1-w ≤ (R.D*h+E:Nat) := by
  obtain ⟨T,g⟩ := sharp R (2*R.D) q
  refine ⟨T,?_⟩
  intro h ht
  obtain ⟨E,lim,rev⟩ := g (R.D*h) (Nat.le_trans ht (Nat.le_mul_of_pos_left _ R.dPos))
  exact ⟨E,lim,fun _ _ _ _ _ fit init hi p =>
    Clock.below R fit init (R.revMono rev (by omega) (by omega) (Nat.le_refl _)) p hi⟩

end Classification.Reverse

namespace Classification.Clock
open ZeroCycle.Short
variable (R : Radix)

set_option maxHeartbeats 2400000 in
theorem smallDigits (h y : Nat) (hh : 40 ≤ h) (hy : y ≤ 2*(R.D*h)) :
    8*R.s y ≤ R.D*h := by
  have g := Reverse.growth R (h/8) (by omega)
  have := Nat.mul_le_mul_right h R.maxD
  have e := Nat.mul_le_mul_left 8 (R.lowDigits (h/8) y (by omega))
  rw [Nat.mul_left_comm 8 R.D] at e
  exact Nat.le_trans e (Nat.mul_le_mul_left R.D (by omega))

set_option maxHeartbeats 2400000 in
theorem negAdvance {h a u i r : Nat} {w : Int}
    (s : Setup R h a u) (hi : i < R.b^h) (p : Run R h a u i r w) (neg : w < 0) :
    Run R h a u (i+1) r (trial R h a i w) := by
  apply Run.advance p (safe R s.large (fits R s) s.init p hi).1
  have := fits R s
  rw [trial,if_neg (by omega)]
  omega

set_option maxHeartbeats 2400000 in
theorem recoverTwo : ∃ T, ∀ h ≥ T, ∀ a u i r w, Setup R h a u → i+1 < R.b^h →
    Run R h a u i r w → w < 0 →
    8*(R.s (i+1)+R.s (i+2)+2) ≤ R.D*h →
    (∃ z, Run R h a u (i+1) r z ∧ 0 ≤ z) ∨
    (∃ z, Run R h a u (i+2) r z ∧ (R.D*h:Nat) ≤ 4*z) := by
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
  by_cases pos : 0 ≤ z
  · exact .inl ⟨z,zrun,pos⟩
  have eq : z = w+(R.D*h:Nat)+a-R.s (-1-w).toNat-R.s (i+1) := by
    unfold z;rw [trial,if_neg (by omega)]
  have t' := smallDigits R h (-1-z).toNat (by omega) (by omega)
  refine .inr ⟨_,negAdvance R s hi zrun (by omega),?_⟩
  rw [trial,if_neg pos,show i+1+1 = i+2 from rfl]
  omega

end Classification.Clock

namespace Classification.Terminal
open ZeroCycle.Short
variable (R : Radix)

def Tail (h a d J : Nat) : Nat → Nat → Prop
  | 0,y => y < R.b^h ∧ R.Reaches d y J ∧ J < R.b^(h+h)
  | m+1,y => y < R.b^h ∧ ∃ z, y+R.s y = z+a+R.s m ∧ Tail h a d J m z

def row (h m y : Nat) := (R.b^h-m)*R.b^h+y

def mark (h t w : Nat) := (R.b^h-t)*R.b^h-1-w

variable {h a d u J m y z t w : Nat}

set_option maxHeartbeats 2400000 in
theorem before (left : m+1 ≤ R.b^h) (small : y < R.b^h) :
    row R h (m+1) y < R.b^(h+h) := by
  have g := Nat.mul_le_mul_right (R.b^h) (show R.b^h-(m+1)+1 ≤ R.b^h by omega)
  rw [Nat.succ_mul] at g
  rw [row,Nat.pow_add];omega

set_option maxHeartbeats 2400000 in
theorem rowStep (fit : R.D*h+a ≤ R.b^h) (left : m+1 ≤ R.b^h) (small : y < R.b^h)
    (eq : y+R.s y = z+a+R.s m) :
    R.T (Clock.drift R h a) (row R h (m+1) y) = row R h m z := by
  have comp := R.complement h m left
  unfold row Radix.T Radix.F Clock.drift
  rw [R.prefixSum _ _ _ small,show R.b^h-(m+1) = R.b^h-1-m by omega,
    show R.b^h-m = R.b^h-1-m+1 by omega,Nat.succ_mul]
  omega

set_option maxHeartbeats 2400000 in
theorem lift (fit : R.D*h+a ≤ R.b^h) (left : m+1 ≤ R.b^h)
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
      rw [show row R h 0 z = R.b^(h+h)+z by rw [row,Nat.sub_zero,← Nat.pow_add]] at g
      exact g
    rw [Gate.Chain];exact t.2
  | succ m ih =>
    rw [Tail] at p
    obtain ⟨small,z,eq,t⟩ := p
    apply ih (by omega) (y:=z) _ t
    exact R.reachTrans reach ⟨1,rowStep R fit left small eq⟩

set_option maxHeartbeats 2400000 in
theorem resetStep (fit : R.D*h+a ≤ R.b^h) (early : t < R.b^h) (small : w < R.b^h)
    (eq : y+a+1+w+R.s w+R.s t = R.D*h) (pos : 1 ≤ t) :
    R.T (Clock.drift R h a) (mark R h t w) = row R h (t-1) y := by
  have c := R.complement h t early
  have f := R.complement h w small
  have g : R.b^h-t = R.b^h-1-t+1 := by omega
  have id : mark R h t w = (R.b^h-1-t)*R.b^h+(R.b^h-1-w) := by
    rw [mark,g,Nat.succ_mul];omega
  unfold Radix.T Radix.F Clock.drift row
  rw [id,R.prefixSum _ _ _ (by omega),show R.b^h-(t-1) = R.b^h-t+1 by omega,
    Nat.succ_mul,g,Nat.succ_mul]
  omega

set_option maxHeartbeats 2400000 in
theorem fromMark (fit : R.D*h+a ≤ R.b^h) (early : t < R.b^h) (remaining : 2 ≤ t)
    (small : w < R.b^h) (eq : y+a+1+w+R.s w+R.s t = R.D*h)
    (hit : R.Reaches (Clock.drift R h a) u (mark R h t w))
    (tail : Tail R h a d J (t-1) y) : Gate.Chain R h a d 1 u J := by
  have step : R.Reaches (Clock.drift R h a) u (row R h (t-1) y) :=
    R.reachTrans hit ⟨1,resetStep R fit early small eq (by omega)⟩
  rw [show t-1 = t-2+1 by omega] at step tail
  exact lift R fit (by omega) step tail

end Classification.Terminal

/- 与 9 互素的情形。构造任意大的十进制分块，控制连续进位后可能到达的位置。 -/

namespace Classification.Decimal

abbrev D := ZeroCycle.Short.radix

def dig (x : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.mod x 10)
    (Nat.mod (Nat.div x 10) 10)) (Nat.mod (Nat.div x 100) 10))
    (Nat.mod (Nat.div x 1000) 10)) (Nat.mod (Nat.div x 10000) 10)

theorem digFormula (x : Nat) :
    dig x = x%10+x/10%10+x/100%10+x/1000%10+x/10000%10 := rfl

set_option maxHeartbeats 2400000 in
theorem digEq (y : Nat) (hy : y < 100000) : D.s y = dig y := by
  have f (x : Nat) : D.s x = D.s (x/10)+x%10 := D.s_div x
  rw [f y,f (y/10),f (y/10/10),f (y/10/10/10),f (y/10/10/10/10)]
  rw [show y/10/10/10/10/10 = 0 by omega,D.s_zero]
  rw [digFormula];omega

structure Scale where
  l : Nat
  n : Nat
  b : Nat
  a : Nat
  h : Nat
  W : Nat
  d : Nat
  C : Nat
  wide : W = 9*10^l
  height : 9*h = 10^a+206
  first : 9*a = 2*10^b+160
  second : 9*b = 4*10^n+68
  third : 9*n = C*10^(l+5)+378
  cost : D.s C+9 = W
  change : d+45 = 2*W
  low : 5 ≤ l
  room : C*10^(l+5)+2000*W+100000 < 10^n
  gap : n+1 < b
  gap' : b+1 < a
  fit : a+1 < h
  large : 9*h+2 ≤ 10^h

namespace Scale

def X (s : Scale) := 10^s.a
def Y (s : Scale) := s.X+2*10^s.b
def Z (s : Scale) := s.Y+4*10^s.n
def A (s : Scale) := s.Z+s.C*10^(s.l+5)
def val (s : Scale) (i z : Nat) := s.A+i*s.W+z
def target (s : Scale) := s.val 1559 8893

end Scale
end Classification.Decimal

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

set_option maxHeartbeats 2400000 in
theorem Track.same (p : Track c d i x j y) (e : j = i) : y = x := by
  cases p with
  | start => rfl
  | step t _ _ => have := t.time;omega

set_option maxHeartbeats 2400000 in
theorem Track.append (p : Track c d i x j y) (q : Track c d j y k z) :
    Track c d i x k z := by
  induction q with
  | start => exact p
  | step _ le e ih => exact .step ih le e

set_option maxHeartbeats 2400000 in
theorem Track.cutAt (p : Track c d i x j y) (lo : i ≤ k) (hi : k ≤ j) :
    ∃ v, Track c d i x k v ∧ Track c d k v j y := by
  induction p with
  | start =>
    rw [show k = i by omega];exact ⟨_,.start,.start⟩
  | @step t v w past le e ih =>
    by_cases g : k ≤ t
    · obtain ⟨z,q,r⟩ := ih g
      exact ⟨z,q,.step r le e⟩
    rw [show k = t+1 by omega];exact ⟨_,.step past le e,.start⟩

set_option maxHeartbeats 2400000 in
theorem fromPath (p : Ascend.Path c i x j y) : Track c 0 i x j y := by
  induction p with
  | refl => exact .start
  | @step i x y j z e _ ih =>
    apply Track.append (j:=i+1) (y:=y) _ ih
    apply Track.step .start (by omega)
    have := residue x
    have := residue i
    unfold phase;omega

def Bound (c d N H V W : Nat) :=
  ∀ {i j x y}, j ≤ N → x ≤ H → Tagged c d i x → Track c d i x j y →
    y ≤ V ∧ (j = N → y ≤ W)

set_option maxHeartbeats 2400000 in
theorem previous {n : Nat} (p : Track c d i x n y) (eq : n = j+1) (lt : i < n) :
    ∃ z, Track c d i x j z ∧ y+D.s j+d ≤ z+D.s z+c ∧
      phase c d (j+1) y = 2*phase c d j z%9 := by
  cases p with
  | start => omega
  | step t h q =>
    cases Nat.succ.inj eq
    exact ⟨_,t,h,q⟩

set_option maxHeartbeats 2400000 in
theorem originPhase (Q n d c i x : Nat) :
    phase c d (Q*10^n+i) x = phase c (d+D.s Q) i x := by
  have r := Nat.mul_mod Q (10^n) 9
  rw [power n,Nat.mul_one,Nat.mod_mod] at r
  have := residue Q
  unfold phase;omega

set_option maxHeartbeats 2400000 in
theorem removeClock {Q n : Nat}
    (p : Track c d (Q*10^n+i) x (Q*10^n+j) y) (lim : j ≤ 10^n) :
    Track c (d+D.s Q) i x j y := by
  induction j generalizing y with
  | zero =>
    have := p.time
    have t : i = 0 := by omega
    subst i
    rw [p.same rfl]
    exact .start
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i;rw [p.same rfl];exact .start
    rw [← Nat.add_assoc] at p
    have := p.time
    obtain ⟨v,past,le,e⟩ := previous p rfl (by omega)
    have g : D.s (Q*10^n+j) = D.s Q+D.s j := D.prefixSum Q n j lim
    rw [g] at le
    rw [Nat.add_assoc (Q*10^n) j 1,originPhase,originPhase] at e
    exact .step (ih past (by omega)) (by omega) e

variable {c' d' B H V W n Q J L R : Nat}

def Block (c d J L B H V W : Nat) :=
  ∀ ⦃i j x y⦄, J ≤ i → j ≤ J+L → x ≤ B+H → Tagged c d i x → Track c d i x j y →
    y ≤ B+V ∧ (j = J+L → y ≤ B+W)

set_option maxHeartbeats 2400000 in
theorem excessPhase (balance : c'+d = c+D.s B+d') (le : B ≤ x) :
    phase c d i x = phase c' d' i (x-B) := by
  have := residue B
  unfold phase;omega

set_option maxHeartbeats 2400000 in
theorem excess (balance : c'+d = c+D.s B+d')
    (inject : ∀ z < B, z+D.s z+c ≤ B+H+d)
    (small : x ≤ B+H) (tag : Tagged c d i x)
    (p : Track c d i x j y) (top : B ≤ y) :
    ∃ k v, v ≤ H ∧ Tagged c' d' k v ∧ Track c' d' k v j (y-B) := by
  induction p with
  | start =>
    unfold Tagged at tag
    rw [excessPhase balance top] at tag
    exact ⟨i,x-B,by omega,tag,.start⟩
  | @step t v w past step e ih =>
    by_cases before : v < B
    · have b := inject v before
      have g := (Track.step past step e).tagged tag
      unfold Tagged at g
      rw [excessPhase balance top] at g
      exact ⟨t+1,w-B,by omega,g,.start⟩
    have low : B ≤ v := by omega
    obtain ⟨k,z,sz,h,r⟩ := ih low
    have b := D.subadd B (v-B)
    rw [Nat.add_sub_of_le low] at b
    rw [excessPhase balance top,excessPhase balance low] at e
    exact ⟨k,z,sz,h,.step r (by omega) e⟩

set_option maxHeartbeats 2400000 in
theorem translate (balance : c'+(d+D.s Q) = c+D.s B+d')
    (inject : ∀ z < B, z+D.s z+c ≤ B+H+(d+D.s Q))
    (g : Bound c' d' (10^n) H V W) :
    Block c d (Q*10^n) (10^n) B H V W := by
  intro i j x y hi hj small tag p
  by_cases top : B ≤ y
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

set_option maxHeartbeats 2400000 in
theorem concat (step : W ≤ R+H)
    (blocks : ∀ t ≤ n, Block c d (J+t*L) L (B+t*R) H V W) :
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
    by_cases late : J+(n+1)*L ≤ i
    · have u := right late hj (by omega) tag p
      rw [Nat.add_assoc B,Nat.add_assoc B] at u
      exact u
    by_cases early : j < J+(n+1)*L
    · have b := left hi (by omega) hx tag p
      rw [Nat.succ_mul n R]
      omega
    obtain ⟨z,l,r⟩ := p.cutAt (by omega : i ≤ J+(n+1)*L) (by omega)
    have lim := (left hi (Nat.le_refl _) hx tag l).2 rfl
    have u := right (Nat.le_refl _) hj (by rw [Nat.succ_mul n R];omega) (l.tagged tag) r
    rw [Nat.add_assoc B,Nat.add_assoc B] at u
    exact u

set_option maxHeartbeats 2400000 in
theorem extendPower {m : Nat} (hm : n ≤ m)
    (localRule : ∀ b, Bound c b (10^n) H V H) :
    Bound c d (10^m) H V H := by
  let t := 10^(m-n)-1
  have size : (t+1)*10^n = 10^m := by
    unfold t
    rw [Nat.sub_add_cancel (Nat.pow_pos (by decide : 0 < 10)),← Nat.pow_add,
      Nat.sub_add_cancel hm]
  have blocks (q : Nat) (_ : q ≤ t) :
      Block c d (0+q*10^n) (10^n) (0+q*0) H V H := by
    rw [Nat.zero_add,Nat.mul_zero,Nat.zero_add]
    apply translate (c':=c) (d':=d+D.s q) _ _ (localRule _)
    · rw [D.s_zero];omega
    intro;omega
  have g := concat (R:=0) (by omega) blocks
  rw [size,Nat.mul_zero,Nat.zero_add,Nat.zero_add] at g
  intro i j x y time hx tag path
  have e := g (Nat.zero_le i) (by omega) (by omega) tag path
  simpa only [Nat.zero_add] using e

end Classification.Decimal.Envelope

namespace Classification.Decimal.Cell

def price (h s : Nat) := 7^s*8^(9*h-s)
def wt (h x : Nat) := price h (D.s x)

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

def goal : Nat := 2108000
abbrev DataOK := OMA.R_mo_385747_R3.H1
end Classification.Decimal.Cell
namespace Classification.Octal.Cell

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n+f n

variable {h i j x y n k a M : Nat} {f g : Nat → Nat}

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

set_option maxHeartbeats 2400000 in
theorem most (hx : x < 10^k) : wt k x ≤ den^k := by
  have g := smaller (Nat.zero_le _) (show D.s x ≤ 9*k from D.lowDigits k x hx)
  simpa only [wt,price,Nat.pow_zero,Nat.one_mul,Nat.sub_zero,den,Nat.pow_mul] using g

set_option maxHeartbeats 2400000 in
theorem weightSplit (hj : j < 10) (hx : x < 10^k) :
    wt (k+1) (j*10^k+x) = factor j*wt k x := by
  have s : D.s (j*10^k+x) = D.s j+D.s x := D.prefixSum j k _ hx
  have h : D.s x ≤ 9*k := D.lowDigits k _ hx
  unfold wt price factor
  rw [s,D.small j hj,show 9*(k+1)-(j+D.s x) = 9-j+(9*k-D.s x) by omega,
    Nat.pow_add,Nat.pow_add]
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

set_option maxHeartbeats 2400000 in
theorem weightLong (n : Nat) (hx : x < 10^k) :
    wt (n+k) x = den^n*wt k x := by
  have h : D.s x ≤ 9*k := D.lowDigits k _ hx
  unfold wt price den
  rw [show 9*(n+k)-D.s x = 9*n+(9*k-D.s x) by rw [Nat.mul_add];omega,
    Nat.pow_add,← Nat.pow_mul]
  simp only [Nat.mul_comm,Nat.mul_left_comm]

set_option maxHeartbeats 2400000 in
theorem massLong (n : Nat) (hx : x < 10^k) :
    mass (n+k) x = den^n*mass k x := by
  unfold mass
  split
  · exact weightLong n hx
  rw [Nat.mul_zero]

set_option maxHeartbeats 2400000 in
theorem totalSplit (hj : j < 10) (hn : n ≤ 10^k) :
    total (wt (k+1)) (j*10^k+n) = total (wt (k+1)) (j*10^k)+factor j*total (wt k) n := by
  induction n with
  | zero => simp only [total,Nat.mul_zero,Nat.add_zero]
  | succ n ih =>
    rw [← Nat.add_assoc,total,ih (by omega),weightSplit hj hn,total, Nat.mul_add,Nat.add_assoc]

set_option maxHeartbeats 2400000 in
theorem whole (k : Nat) : total (wt k) (10^k) = radixSum^k := by
  induction k with
  | zero =>
    change total (wt 0) 1 = _
    rw [total,total,wt,D.s_zero];decide
  | succ k ih =>
    have g (j : Nat) (hj : j < 10) :
        total (wt (k+1)) ((j+1)*10^k) = total (wt (k+1)) (j*10^k)+factor j*radixSum^k := by
      rw [Nat.succ_mul,totalSplit hj (Nat.le_refl _),ih]
    rw [Nat.pow_succ',g 9 (by decide),g 8 (by decide),g 7 (by decide),g 6 (by decide),g 5 (by decide),
      g 4 (by decide),g 3 (by decide),g 2 (by decide),g 1 (by decide),g 0 (by decide),
      Nat.zero_mul,total,Nat.zero_add]
    simp only [← Nat.add_mul]
    exact Nat.pow_succ'.symm

set_option maxHeartbeats 2400000 in
theorem shortTotal (n k : Nat) : total (wt (n+k)) (10^k) = den^n*radixSum^k := by
  rw [← whole k]
  exact constantScale (fun _ h => weightLong n h)

set_option maxHeartbeats 2400000 in
theorem goodTotal (n k : Nat) :
    total (mass (n+k)) (10^k) = den^n*total (mass k) (10^k) :=
  constantScale (fun _ h => massLong n h)

set_option maxHeartbeats 2400000 in
theorem splitPrice (hp : p < 10^n) (hx : x < 10^k) :
    wt (n+k) (p*10^k+x) = wt n p*wt k x := by
  have e : D.s (p*10^k+x) = D.s p+D.s x := D.prefixSum _ _ _ hx
  have a : D.s p ≤ 9*n := D.lowDigits n _ hp
  have b : D.s x ≤ 9*k := D.lowDigits k _ hx
  unfold wt price
  rw [e,show 9*(n+k)-(D.s p+D.s x) = 9*n-D.s p+(9*k-D.s x) by rw [Nat.mul_add];omega,
    Nat.pow_add,Nat.pow_add]
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

set_option maxHeartbeats 2400000 in
theorem weightWord (hp : p < 10^n) (hx : x ≤ 10^k) :
    span (wt (n+k)) (p*10^k) (p*10^k+x) = wt n p*total (wt k) x := by
  have e := shift (wt (n+k)) (p*10^k) 0 x
  simp only [Nat.add_zero,span,total,Nat.sub_zero] at e
  unfold span
  rw [e]
  exact constantScale (fun _ t => splitPrice hp (Nat.lt_of_lt_of_le t hx))

set_option maxHeartbeats 2400000 in
theorem weightScale (k : Nat) (hi : i ≤ 10^n) :
    total (wt (n+k)) (i*10^k) = total (wt n) i*radixSum^k := by
  induction i with
  | zero => simp [total]
  | succ i ih =>
    have t := weightWord (k:=k) (show i < 10^n from hi) (Nat.le_refl _)
    rw [whole,span] at t
    have := extendTotal (wt (n+k)) (Nat.le_add_right (i*10^k) (10^k))
    rw [Nat.succ_mul,total,Nat.add_mul,← ih (by omega)]
    omega

set_option maxHeartbeats 2400000 in
theorem spanScale (k : Nat) (l : i ≤ j) (hi : j ≤ 10^n) :
    span (wt (n+k)) (i*10^k) (j*10^k) = span (wt n) i j*radixSum^k := by
  rw [span,weightScale k (Nat.le_trans l hi),weightScale k hi,← Nat.sub_mul,span]

set_option maxHeartbeats 2400000 in
private theorem prefixGood (hx : x < 10^k) (old : Good x)
    (earlier : ∀ z < p*10^(4+k), D.s z ≤ 10000*x+D.s p+72) :
    Good (p*10^k+x) := by
  intro z lt
  have e : D.s (p*10^k+x) = D.s p+D.s x := D.prefixSum p k _ hx
  have origin : 10000*(p*10^k+x) = p*10^(4+k)+10000*x := by
    rw [Nat.mul_add,Nat.pow_add,Nat.mul_left_comm 10000 p]
  rw [e,origin]
  rw [origin] at lt
  by_cases before : z < p*10^(4+k)
  · have := earlier z before
    omega
  let u := z-p*10^(4+k)
  have a : u < 10000*x := by unfold u;omega
  have h : u < 10^(4+k) := by rw [Nat.pow_add];change u < 10000*10^k;omega
  have t : D.s (p*10^(4+k)+u) = D.s p+D.s u := D.prefixSum p (4+k) u h
  have := old _ a
  rw [show z = p*10^(4+k)+u by unfold u;omega,t]
  omega

set_option maxHeartbeats 2400000 in
theorem preserve (hj : j < 10) (hx : x < 10^k) (safe : k-4 ≤ x) (old : Good x) :
    Good (j*10^k+x) := by
  apply prefixGood hx old
  intro z hz
  let q := z/10^(4+k)
  let r := z%10^(4+k)
  have pos : 0 < 10^(4+k) := D.pow_pos _
  have hq : q < j := (Nat.div_lt_iff_lt_mul pos).mpr hz
  have hr : r < 10^(4+k) := Nat.mod_lt _ pos
  have eq : q*10^(4+k)+r = z := by unfold q r;rw [Nat.mul_comm,Nat.div_add_mod]
  have d : D.s (q*10^(4+k)+r) = D.s q+D.s r := D.prefixSum q _ _ hr
  have b : D.s r ≤ 9*(4+k) := D.lowDigits _ _ hr
  rw [← eq,d,D.small q (by change q < 10;omega),D.small j hj]
  omega

set_option maxHeartbeats 2400000 in
theorem copyGood (hk : 40 ≤ k) (hp : p < 10^8) (safe : 10^(k-12) ≤ x) (lt : x < 10^k)
    (g : Good x) : Good (p*10^k+x) := by
  apply prefixGood lt g
  intro z hz
  have b := Nat.mul_le_mul_right (10^(4+k)) (Nat.le_of_lt hp)
  rw [← Nat.pow_add,show 8+(4+k) = k+12 by omega] at b
  have : k-12 < 10^(k-12) := D.grows _
  have : D.s z ≤ 9*(k+12) := D.lowDigits (k+12) z (by change z < 10^(k+12);omega)
  omega

set_option maxHeartbeats 2400000 in
theorem massCopy (hj : j < 10) (hx : x < 10^k) (safe : k-4 ≤ x) :
    factor j*mass k x ≤ mass (k+1) (j*10^k+x) := by
  by_cases g : Good x
  · rw [goodMass g,goodMass (preserve hj hx safe g),weightSplit hj hx]
  rw [mass,if_neg g,Nat.mul_zero];omega

set_option maxHeartbeats 2400000 in
theorem piece (hj : j < 10) (hn : n ≤ 10^k) :
    total (mass (k+1)) (j*10^k)+factor j*total (mass k) n ≤
      total (mass (k+1)) (j*10^k+n)+factor j*(den^k*min n (k-4)) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have past := ih (by omega)
    rw [← Nat.add_assoc (j*10^k) n 1,total,total,Nat.mul_add]
    by_cases safe : k-4 ≤ n
    · have := massCopy hj (show n < 10^k from hn) safe
      rw [Nat.min_eq_right (by omega : k-4 ≤ n+1)]
      rw [Nat.min_eq_right safe] at past
      omega
    have h : mass k n ≤ den^k := by
      unfold mass;split
      · exact most hn
      omega
    have := Nat.mul_le_mul_left (factor j) h
    rw [Nat.min_eq_left (by omega : n+1 ≤ k-4),Nat.mul_succ,Nat.mul_add]
    rw [Nat.min_eq_left (by omega : n ≤ k-4)] at past
    omega

def loss (k : Nat) := den^k*(k-4)

set_option maxHeartbeats 2400000 in
theorem copies (k : Nat) :
    radixSum*total (mass k) (10^k) ≤ total (mass (k+1)) (10^(k+1))+radixSum*loss k := by
  have one (j : Nat) (hj : j < 10) :
      total (mass (k+1)) (j*10^k)+factor j*total (mass k) (10^k)≤
        total (mass (k+1)) ((j+1)*10^k)+factor j*loss k := by
    have g := piece hj (Nat.le_refl (10^k))
    have grow : k < 10^k := D.grows k
    rw [Nat.min_eq_right (by omega : k-4 ≤ 10^k)] at g
    rw [Nat.succ_mul];exact g
  have first := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (one 0 (by decide)) (one 1 (by decide)))
    (Nat.add_le_add (one 2 (by decide)) (one 3 (by decide))))
    (Nat.add_le_add (Nat.add_le_add (one 4 (by decide)) (one 5 (by decide)))
      (Nat.add_le_add (one 6 (by decide)) (one 7 (by decide))))
  have sum := Nat.add_le_add first (Nat.add_le_add (one 8 (by decide)) (one 9 (by decide)))
  simp only [Nat.zero_mul,total,Nat.reduceAdd] at sum
  rw [show 10^(k+1) = 10*10^k from Nat.pow_succ']
  unfold radixSum
  simp only [Nat.add_mul]
  omega

def margin (k : Nat) := den^k*(2*k-7)

set_option maxHeartbeats 2400000 in
theorem baseMass : radixSum^4 ≤ total (mass 4) (10^4) := by
  rw [← whole 4]
  apply Octal.Cell.mono
  intro x lt
  have g : Good x := by
    intro z hz
    have : D.s z ≤ 72 := D.lowDigits 8 z (by change z < 10^8;omega)
    omega
  rw [goodMass g]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem marginStep {k : Nat} (hk : 4 ≤ k) :
    margin (k+1)+radixSum*loss k ≤ radixSum*margin k := by
  unfold margin loss
  rw [Nat.pow_succ, Nat.mul_assoc (den^k),Nat.mul_left_comm radixSum,
    Nat.mul_left_comm radixSum]
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  have grow : 4*den ≤ radixSum := by decide +kernel
  have g := Nat.mul_le_mul_right (k-3) grow
  rw [Nat.mul_assoc 4] at g
  have h := Nat.mul_le_mul_left den (show 2*(k+1)-7 ≤ 4*(k-3) by omega)
  rw [Nat.mul_left_comm den 4] at h
  have top := Nat.le_trans h g
  rw [show 2*k-7 = k-3+(k-4) by omega,Nat.mul_add radixSum]
  exact Nat.add_le_add_right top _

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem initialStep {k : Nat} (eq : k = 4) :
    999*radixSum^k+1000*margin k ≤ 1000*total (mass k) (10^k) := by
  rw [eq]
  have numeric : 999*radixSum^4+1000*margin 4 ≤ 1000*radixSum^4 := by decide +kernel
  exact Nat.le_trans numeric (Nat.mul_le_mul_left 1000 baseMass)

set_option maxHeartbeats 2400000 in
theorem withMargin {k : Nat} (hk : 4 ≤ k) :
    999*radixSum^k+1000*margin k ≤ 1000*total (mass k) (10^k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : k = 3
    · exact initialStep (by omega : k.succ = 4)
    have h := Nat.mul_le_mul_left radixSum (ih (by omega))
    rw [Nat.mul_add,Nat.mul_left_comm radixSum 999,Nat.mul_left_comm radixSum 1000,
      Nat.mul_left_comm radixSum 1000 (total _ _)] at h
    have := marginStep (by omega : 4 ≤ k)
    have := copies k
    rw [show radixSum^k.succ = radixSum*radixSum^k from Nat.pow_succ']
    omega

set_option maxHeartbeats 2400000 in
theorem lower {k : Nat} (hk : 4 ≤ k) :
    999*radixSum^k ≤ 1000*total (mass k) (10^k) :=
  Nat.le_trans (Nat.le_add_right _ _) (withMargin hk)

set_option maxHeartbeats 2400000 in
theorem goodBound {k : Nat} (hk : 4 ≤ k) (n : Nat) :
    999*(den^n*radixSum^k) ≤ 1000*total (mass (n+k)) (10^k) := by
  have g := Nat.mul_le_mul_left (den^n) (lower hk)
  rw [goodTotal,Nat.mul_left_comm 999,Nat.mul_left_comm 1000]
  exact g

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem keep (hk : 40 ≤ k) :
    998*radixSum^k ≤ 1000*span (mass k) (10^(k-12)) (10^k) := by
  have base := lower (show 4 ≤ k by omega)
  have lim : total (mass k) (10^(k-12)) ≤ total (wt k) (10^(k-12)) := by
    apply Octal.Cell.mono
    intro t _
    unfold mass;split <;> omega
  have e := shortTotal 12 (k-12)
  rw [Nat.add_sub_of_le (show 12 ≤ k by omega)] at e
  have extra := Nat.mul_le_mul_right (radixSum^(k-12))
    (show 1000*den^12 ≤ radixSum^12 by decide +kernel)
  rw [Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le (show 12 ≤ k by omega)] at extra
  unfold span;omega

set_option maxHeartbeats 2400000 in
theorem each (hk : 40 ≤ k) (hn : n ≤ 8) (hp : p < 10^n) :
    998*radixSum^k*wt n p ≤ 1000*span (mass (n+k)) (p*10^k+10^(k-12)) ((p+1)*10^k) := by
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

set_option maxHeartbeats 2400000 in
theorem range (hk : 40 ≤ k) (hn : n ≤ 8) (lt : x < y) (lim : y ≤ 10^n) :
    998*radixSum^k*span (wt n) x y≤
      1000*span (mass (n+k)) (x*10^k+10^(k-12)) (y*10^k) := by
  induction y with
  | zero => omega
  | succ y ih =>
    have step := each hk hn (show y < 10^n from lim)
    have e : span (wt n) y (y+1) = wt n y := by rw [span,total];omega
    by_cases last : x = y
    · subst x;rw [e];exact step
    have t := ih (by omega) (by omega)
    have a := Nat.mul_le_mul_right (10^k) (show x+1 ≤ y by omega)
    rw [Nat.succ_mul x] at a
    have s : 10^(k-12) ≤ 10^k := D.pow_mono (Nat.sub_le _ _)
    have u : y*10^k ≤ (y+1)*10^k := Nat.mul_le_mul_right _ (Nat.le_succ _)
    rw [join _ (show x ≤ y by omega) (Nat.le_succ _),e,Nat.mul_add,
      join (mass (n+k)) (show x*10^k+10^(k-12) ≤ y*10^k by omega) u,Nat.mul_add]
    exact Nat.add_le_add t (Nat.le_trans step (Nat.mul_le_mul_left _
      (contained _ (Nat.le_add_right _ _) (Nat.le_refl _))))

def quick : Nat → Nat → Nat
  | 0,n => if n = 0 then 0 else 1
  | k+1,n =>
    let d := n/10^k
    total factor d*radixSum^k + factor d*quick k (n%10^k)

set_option maxHeartbeats 2400000 in
theorem quickCorrect (hi : x ≤ 10^k) : quick k x = total (wt k) x := by
  induction k generalizing x with
  | zero =>
    rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl
    · rfl
    exact (whole 0).symm
  | succ k ih =>
    let d := x/10^k
    let r := x%10^k
    have pos : 0 < 10^k := D.pow_pos _
    have lim : r < 10^k := Nat.mod_lt _ pos
    have e : d*10^k+r = x := by unfold d r;rw [Nat.mul_comm,Nat.div_add_mod]
    have small : d ≤ 10 := by
      by_cases lt : d ≤ 10
      · exact lt
      have b := Nat.mul_le_mul_right (10^k) (show 11 ≤ d by omega)
      rw [Nat.pow_succ] at hi
      omega
    have part (t : Nat) (h : t ≤ 10) :
        total (wt (k+1)) (t*10^k) = total factor t*radixSum^k := by
      induction t with
      | zero => simp [total]
      | succ t it =>
        rw [Nat.succ_mul,totalSplit h (Nat.le_refl _),it (by omega),whole,
          total,Nat.add_mul]
    rw [quick]
    change total factor d*_+factor d*quick k r = _
    rw [ih (Nat.le_of_lt lim)]
    by_cases lt : d < 10
    · conv => rhs;arg 2;rw [← e]
      rw [totalSplit lt (Nat.le_of_lt lim),part d small]
    have z : r = 0 := by
      have := (show x ≤ 10*10^k by rw [← Nat.pow_succ'];exact hi)
      rw [show d = 10 by omega] at e;omega
    rw [z,Nat.add_zero] at e
    rw [z,total,Nat.mul_zero,Nat.add_zero,← part d small,e]

end Classification.Decimal.Cell

namespace Classification.Decimal.Cell
open Octal.Grid Envelope
open Octal.Cell (total)
variable {c h i j k x y M N n : Nat}
set_option maxHeartbeats 2400000 in
theorem passage (data : DataOK) (hc : c ≤ 5) (lim : N ≤ 10^h)
    (small : x < 10000*M) (time : j ≤ 10^h) (top : 10000*N ≤ y)
    (tag : Tagged c 0 i x) (path : Track c 0 i x j y) :
    goal*8^(5-c)*span (mass h) M N ≤ 10004*7^(5-c)*span (wt h) i j := by
  apply data D.s D.s_zero D.s_div total (fun _ => rfl) (fun _ _ => rfl)
    c h M N i j x y hc lim small time top tag
  intro P p step
  clear time top
  induction path with
  | start => exact p
  | step _ a b ih => exact step _ _ _ ih a b
end Classification.Decimal.Cell

namespace Classification.Decimal.Cell
open Octal.Grid
open Octal.Cell (total)

set_option maxHeartbeats 2400000 in
private theorem budgetCore {k a b : Nat} (hk : 4 ≤ k)
    (test : 1000*(10004*a*(quick 4 1010*radixSum^2))+goal*b*(1000*den^6) <
      goal*b*(999*(den^4*radixSum^2))) :
    10004*a*total (wt (4+k)) (101*10^(k+1)) <
      goal*b*span (mass (4+k)) (10^(k-2)) (10^k) := by
  have clock : total (wt (4+k)) (101*10^(k+1)) = quick 4 1010*radixSum^k := by
    rw [Nat.pow_succ',← Nat.mul_assoc,weightScale k (by decide),quickCorrect (by decide)]
  have lost : total (mass (4+k)) (10^(k-2)) ≤ den^6*radixSum^(k-2) := by
    rw [← shortTotal,show 6+(k-2) = 4+k by omega]
    apply Octal.Cell.mono
    intro i _
    unfold mass
    split <;> omega
  have scale := Nat.mul_lt_mul_of_pos_right test
    (show 0 < radixSum^(k-2) from Nat.pow_pos (by decide))
  rw [Nat.add_mul] at scale
  simp only [Nat.mul_assoc _ _ (radixSum^(k-2)),← Nat.pow_add,
    Nat.add_sub_of_le (show 2 ≤ k by omega)] at scale
  have upper := Nat.mul_le_mul_left (goal*b) (Nat.mul_le_mul_left 1000 lost)
  have lower := Nat.mul_le_mul_left (goal*b) (goodBound hk 4)
  rw [Nat.mul_left_comm (goal*b) 1000] at lower
  rw [Nat.mul_left_comm (goal*b) 1000 (total _ _)] at upper
  rw [clock,span,Nat.mul_sub]
  omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem budget {k : Nat} (hk : 4 ≤ k) :
    10004*7^3*total (wt (4+k)) (101*10^(k+1)) <
      goal*8^3*span (mass (4+k)) (10^(k-2)) (10^k) :=
  budgetCore hk (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem budget3 {k : Nat} (hk : 4 ≤ k) :
    10004*7^2*total (wt (4+k)) (101*10^(k+1)) <
      goal*8^2*span (mass (4+k)) (10^(k-2)) (10^k) :=
  budgetCore hk (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem budget4 {k : Nat} (hk : 4 ≤ k) :
    10004*7*total (wt (4+k)) (101*10^(k+1)) <
      goal*8*span (mass (4+k)) (10^(k-2)) (10^k) :=
  budgetCore hk (by decide +kernel)

end Classification.Decimal.Cell

namespace Classification.Decimal.Envelope

variable {c d i j x y H V W n m k q : Nat}

def Delay (c d H P T : Nat) :=
  ∀ ⦃i j x y⦄, j ≤ T → x ≤ H → Tagged c d i x → Track c d i x j y → y < P

set_option maxHeartbeats 2400000 in
theorem basicDelay (room : H+(9*k+c)*q < 10^k) : Delay c d H (10^k) q := by
  intro i j x y early hx _ path
  suffices y ≤ H+(9*k+c)*j by
    have := Nat.mul_le_mul_left (9*k+c) early
    omega
  induction path with
  | start => omega
  | @step t v w past le _ ih =>
    have b := ih (by omega)
    have := Nat.mul_le_mul_left (9*k+c) (show t ≤ q by omega)
    have : D.s v ≤ 9*k := D.lowDigits k v (by change v < 10^k;omega)
    rw [Nat.mul_succ]
    omega

set_option maxHeartbeats 2400000 in
theorem peak (_hc : c ≤ 2)
    (len : n ≤ m) (later : q < 10^(m-n)) (initial : H ≤ 10^k)
    (floor : 9*k ≤ W)
    (wait : Delay c d H (10^k) (q*10^n))
    (charge : ∀ t, q ≤ t → t < 10^(m-n) → c+1 ≤ 1+d+D.s t)
    (bound : ∀ b, Bound 1 b (10^n) W V W)
    (time : j ≤ 10^m) (small : x ≤ H) (tag : Tagged c d i x) (p : Track c d i x j y) :
    y ≤ 10^k+V := by
  let z := 10^(m-n)-q-1
  have span : q*10^n+(z+1)*10^n = 10^m := by
    rw [← Nat.add_mul,show q+(z+1) = 10^(m-n) by unfold z;omega,← Nat.pow_add,Nat.sub_add_cancel len]
  have family (t : Nat) (ht : t ≤ z) :
      Block c d (q*10^n+t*10^n) (10^n) (10^k+t*0) W V W := by
    rw [Nat.mul_zero,Nat.add_zero,← Nat.add_mul]
    have ch := charge (q+t) (by omega) (by unfold z at ht;omega)
    let cost := 1+d+D.s (q+t)-(c+1)
    apply translate (c':=1) (d':=cost) _ _ (bound cost)
    · rw [show D.s (10^k) = 1 from D.powSum k];unfold cost;omega
    intro v hv
    have : D.s v ≤ 9*k := D.lowDigits k v hv
    omega
  have r := concat (R:=0) (by omega) family
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at r
  by_cases late : q*10^n ≤ i
  · exact (r late (by omega) (by omega) tag p).1
  by_cases early : j ≤ q*10^n
  · have := wait early small tag p;omega
  obtain ⟨v,l,u⟩ := p.cutAt (by omega : i ≤ q*10^n) (by omega)
  have lim := wait (Nat.le_refl _) small tag l
  exact (r (Nat.le_refl _) (by omega) (by omega) (l.tagged tag) u).1

set_option maxHeartbeats 2400000 in
theorem drain {B N : Nat}
    (initial : H ≤ B+W)
    (cap : ∀ ⦃i j x y⦄, j ≤ N → x ≤ H → Tagged c d i x → Track c d i x j y → y ≤ B+V)
    (fall : ∀ t v z, t < N → N ≤ t+V → v ≤ B+V → B+W < z →
      z+D.s t+d ≤ v+D.s v+c → z < v)
    (small : x ≤ H) (tag : Tagged c d i x) (p : Track c d i x N y) :
    y ≤ B+W := by
  suffices g : ∀ k z, k ≤ N → Track c d i x k z → B+W < z →
      z+k ≤ B+N from by
    by_cases e : B+W < y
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
    by_cases eq : k+1 = i
    · have := path.same eq;omega
    obtain ⟨v,t,le,_⟩ := previous path rfl (by omega)
    have top := cap (by omega) small tag t
    by_cases endPart : N ≤ k+V
    · have less := fall k v z time endPart top high le
      have := ih v (by omega) t (by omega)
      omega
    have := cap time small tag path
    omega

end Classification.Decimal.Envelope

namespace Classification.Decimal.Cell
open Envelope Octal.Grid
open Octal.Cell (total extendTotal)

set_option maxHeartbeats 2400000 in
theorem delayCore {k c : Nat} (data : DataOK) (hk : 4 ≤ k) (hc : c ≤ 5)
    (test : 10004*7^(5-c)*total (wt (4+k)) (101*10^(k+1)) <
      goal*8^(5-c)*span (mass (4+k)) (10^(k-2)) (10^k)) :
    Delay c 0 (10^(k+1)) (10^(4+k)) (101*10^(k+1)) := by
  intro i j x y time low tag path
  have size : 10^k ≤ 10^(4+k) := D.pow_mono (by omega : k ≤ 4+k)
  have big : 10000*10^k = 10^(4+k) := by rw [Nat.pow_add]
  have gap : 10^(k+1) < 10000*10^(k-2) := by
    change _ < 10^4*10^(k-2)
    rw [← Nat.pow_add]
    exact D.powStrict (by omega : k+1 < 4+(k-2))
  have lim : j ≤ 10^(4+k) := by rw [Nat.pow_succ'] at time;omega
  by_cases top : 10^(4+k) ≤ y
  · have g := passage data hc size (Nat.lt_of_le_of_lt low gap) lim
      (by rw [big];exact top : 10000*10^k ≤ y) tag path
    have cost := Nat.le_trans (spanTotal (wt (4+k)) i j) (extendTotal _ time)
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans g (Nat.mul_le_mul_left _ cost)) test)
  omega

set_option maxHeartbeats 2400000 in
theorem delay {m c : Nat} (data : DataOK) (hm : 8 ≤ m) (hc : 2 ≤ c ∧ c ≤ 4) :
    Delay c 0 (10^(m-3)) (10^m) (101*10^(m-3)) := by
  have t : 4 ≤ m-4 := by omega
  have g : Delay c 0 (10^(m-4+1)) (10^(4+(m-4))) (101*10^(m-4+1)) := by
    apply delayCore data t (by omega)
    rcases (show c = 2 ∨ c = 3 ∨ c = 4 by omega) with rfl|rfl|rfl
    · exact budget t
    · exact budget3 t
    · exact budget4 t
  rw [Nat.add_sub_of_le (by omega : 4 ≤ m),show m-4+1 = m-3 by omega] at g
  exact g

end Classification.Decimal.Cell

namespace Classification.Decimal.Envelope
variable {d p n H V : Nat}

set_option maxHeartbeats 2400000 in
private theorem lastDigits {t m k : Nat} (time : t < 10^m) (late : 10^m ≤ t+10^k) :
    9*m ≤ D.s t+9*k := by
  have e : D.s (10^m-1-t)+D.s t = 9*m := D.complement m t time
  have : D.s (10^m-1-t) ≤ 9*k := D.lowDigits k _ (by change _ < 10^k;omega)
  omega

set_option maxHeartbeats 2400000 in
theorem growth (p : Nat) (g : 3 ≤ p) : 27*p+130 ≤ 10^p := by
  induction p with
  | zero => omega
  | succ p ih =>
    by_cases h : 3 ≤ p
    · have := ih h
      rw [Nat.pow_succ];omega
    rw [show p = 2 by omega];decide

set_option maxHeartbeats 2400000 in
theorem floorStep
    (size : n ≤ 2*p+9) (low : 9*(p+4) ≤ H) (peakSize : V ≤ 10^(p+4))
    (early : 10^p+(9*(p+4)+1)*10^n < 10^(p+4))
    (b : ∀ cost, Bound 1 cost (10^n) H V H) :
    Bound 1 d (10^(2*p+10)) (10^p) (2*10^(p+4)) (10^p) := by
  have cap : ∀ ⦃i j x y⦄, j ≤ 10^(2*p+10) → x ≤ 10^p → Tagged 1 d i x →
      Track 1 d i x j y → y ≤ 0+2*10^(p+4) := by
    intro i j x y time hx tag path
    have quick : Delay 1 d (10^p) (10^(p+4)) (1*10^n) := by
      apply basicDelay
      rw [Nat.one_mul]
      exact early
    have charge (t : Nat) (ht : 1 ≤ t) (_ : t < 10^(2*p+10-n)) :
        1+1 ≤ 1+d+D.s t := by
      have := D.s_pos t ht;omega
    have enough : 1 < 10^(2*p+10-n) := by
      have : 10^1 ≤ 10^(2*p+10-n) :=
        Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 1 ≤ 2*p+10-n)
      omega
    have := peak (by decide : 1 ≤ 2) (by omega) enough (by omega) low
      quick charge b time hx tag path
    omega
  intro i j x y time hx tag path
  refine ⟨by have := cap time hx tag path;omega,?_⟩
  intro endTime
  subst j
  rw [← Nat.zero_add (10^p)]
  apply drain (B:=0) (W:=10^p) (by omega) cap _ hx tag path
  intro t v z lt late hv _ step
  have g : 2*10^(p+4) < 10^(p+5) := D.double (by omega : p+4 < p+5)
  have lo := lastDigits lt (by omega : 10^(2*p+10) ≤ t+10^(p+5))
  have q : v/10^(p+4) ≤ 2 := by
    have e : v/10^(p+4) < 3 := (Nat.div_lt_iff_lt_mul
      (show 0 < 10^(p+4) from D.pow_pos _)).mpr (by have : 0 < 10^(p+4) := D.pow_pos _;omega)
    omega
  have split : D.s v = D.s (v/10^(p+4))+D.s (v%10^(p+4)) := D.splitDigit v (p+4)
  rw [D.small (v/10^(p+4)) (by change _ < 10;omega)] at split
  have : D.s (v%10^(p+4)) ≤ 9*(p+4) := D.lowDigits _ _ (Nat.mod_lt _ (D.pow_pos _))
  omega

set_option maxHeartbeats 2400000 in
theorem floors (weakWord : ∀ d, Bound 1 d 10000 240 1330 240) (hp : 3 ≤ p) (d : Nat) :
    Bound 1 d (10^(2*p+10)) (10^p) (2*10^(p+4)) (10^p) := by
  induction p using Nat.strongRecOn generalizing d with
  | ind p ih =>
    by_cases small : p ≤ 15
    · apply floorStep (n:=4) (H:=240) (V:=1330) (by omega) (by omega) _ _ weakWord
      · have : 10^7 ≤ 10^(p+4) := D.pow_mono (by omega : 7 ≤ p+4)
        omega
      rw [Nat.pow_add]
      have big : 10^3 ≤ 10^p := D.pow_mono hp
      omega
    let t := (p-7)/3
    have ht : 3 ≤ t ∧ t < p ∧ p ≤ 3*t+9 ∧ 3*t+10 ≤ p+3 := by unfold t;omega
    have budget : 9*(p+4)+1 ≤ 10^t := by have := growth t ht.1;omega
    apply floorStep (n:=2*t+10) (H:=10^t) (V:=2*10^(t+4)) (by omega) (by omega)
      (Nat.le_of_lt (D.double (by omega : t+4 < p+4))) _ (ih t ht.2.1 ht.1)
    have u := Nat.mul_le_mul_right (10^(2*t+10)) budget
    rw [← Nat.pow_add] at u
    have : 10^(t+(2*t+10)) ≤ 10^(p+3) := D.pow_mono (by omega : t+(2*t+10) ≤ p+3)
    have : 10^p ≤ 10^(p+3) := D.pow_mono (by omega : p ≤ p+3)
    have : 2*10^(p+3) < 10^(p+4) := D.double (by omega : p+3 < p+4)
    omega

set_option maxHeartbeats 2400000 in
theorem longFloor (weakWord : ∀ d, Bound 1 d 10000 240 1330 240) (hp : 3 ≤ p) (hn : 2*p+10 ≤ n) (d : Nat) :
    Bound 1 d (10^n) (10^p) (2*10^(p+4)) (10^p) :=
  extendPower hn (floors weakWord hp)

end Classification.Decimal.Envelope

namespace Classification.Decimal

def valid (i z : Nat) : Bool := decide (i ≤ 2000) && decide (z < 100000)

def after : Nat → Nat → Nat → Bool
  | 0,i,z => valid i z && i==1559 && z==8893
  | k+1,i,z =>
    let v := z+dig (9*i)+dig z
    valid i z && decide (47 ≤ v) && after k (i+3) (v-47)

def before (k : Nat) : Nat → Nat → Nat → Bool
  | 0,i,z => after k i z
  | m+1,i,z =>
    let v := z+dig (9*i)+dig z
    valid i z && decide (4+dig m ≤ v) && before k m (i+1) (v-(4+dig m))

def weight (r : Nat) := if r = 0 then 1 else if r = 1 then 3 else 7
def bump (r : Nat) := if r = 0 then 160 else if r = 1 then 68 else 378
def region (r x : Nat) := if x < 100 then r+1 else r
def gain (r x : Nat) :=
  if x < 100 then x+bump r+weight r-1 else x+weight r+dig (x-100)
def loss (m x : Nat) := 2+dig m+(if x < 100 then dig (99-x) else 0)

def initial (k : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | m+1,r,x =>
    let y := gain r x-loss m x
    decide (r < 3) && decide (x < 100000) && decide (loss m x ≤ gain r x) &&
      (if region r x = 3 then decide (100 ≤ y) && before k m 0 (y-100)
       else initial k m (region r x) y)

def test (t w z k : Nat) : Bool :=
  decide (2 ≤ t) && decide (t < 100000) && decide (w < 100000) &&
  (z+3+w+dig w+dig t==206) && initial k (t-1) 0 (z+100)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem checks : test 672 0 188 326 = true ∧
    test 742 3 184 299 = true ∧
    test 744 10 177 297 = true ∧
    test 746 16 163 294 = true ∧
    test 747 3 179 295 = true ∧
    test 762 6 176 292 = true := by
  decide +kernel

end Classification.Decimal

namespace Classification.Decimal.Scale

variable (s : Scale) {i z : Nat}

set_option maxHeartbeats 2400000 in
private theorem between {t u : Nat} (lt : t+1 < u) : 10*10^t ≤ 10^u := by
  rw [← Nat.pow_succ']
  exact D.pow_mono (Nat.le_of_lt lt)

set_option maxHeartbeats 2400000 in
theorem xRoom : s.X+10^s.a ≤ 10^s.h := by
  have := between s.fit
  unfold X;omega

set_option maxHeartbeats 2400000 in
theorem yRoom : s.Y+10^s.b ≤ 10^s.h := by
  have := s.xRoom
  have := between s.gap'
  unfold Y;omega

set_option maxHeartbeats 2400000 in
theorem zRoom : s.Z+10^s.n ≤ 10^s.h := by
  have := s.yRoom
  have := between s.gap
  unfold Z;omega

set_option maxHeartbeats 2400000 in
private theorem fieldRoom (hi : i ≤ 2000) (hz : z < 100000) :
    s.C*10^(s.l+5)+i*s.W+z < 10^s.n := by
  have := Nat.mul_le_mul_right s.W hi
  have := s.room
  omega

set_option maxHeartbeats 2400000 in
theorem valSmall (hi : i ≤ 2000) (hz : z < 100000) : s.val i z < 10^s.h := by
  have := s.fieldRoom hi hz
  have := s.zRoom
  unfold val A;omega

set_option maxHeartbeats 2400000 in
theorem valDigits (hi : i ≤ 2000) (hz : z < 100000) :
    D.s (s.val i z)+2 = s.W+dig (9*i)+dig z := by
  have join (q n y : Nat) (hy : y < 10^n) :
      D.s (q*10^n+y) = D.s q+D.s y := D.prefixSum _ _ _ hy
  have small : z < 10^s.l :=
    Nat.lt_of_lt_of_le hz (show 100000 ≤ 10^s.l from D.pow_mono s.low)
  have sum : i*s.W = 9*i*10^s.l := by
    rw [s.wide,Nat.mul_comm 9 i,Nat.mul_assoc]
  have tiny : i*s.W+z < 10^(s.l+5) := by
    have bound := Nat.mul_le_mul_right (10^s.l) (show 9*i ≤ 18000 by omega)
    have := (show 0 < 10^s.l from D.pow_pos _)
    rw [sum,Nat.pow_add];omega
  have tail : s.C*10^(s.l+5)+(i*s.W+z) < 10^s.n := by
    rw [← Nat.add_assoc];exact s.fieldRoom hi hz
  have b : 4*10^s.n+(s.C*10^(s.l+5)+(i*s.W+z)) < 10^s.b := by
    have := between s.gap
    omega
  have a : 2*10^s.b+(4*10^s.n+(s.C*10^(s.l+5)+(i*s.W+z))) < 10^s.a := by
    have := between s.gap'
    omega
  have id : s.val i z = 1*10^s.a+(2*10^s.b+(4*10^s.n+(s.C*10^(s.l+5)+(i*s.W+z)))) := by
    unfold val A Z Y X;omega
  rw [id,join _ _ _ a,join _ _ _ b,join _ _ _ tail,join _ _ _ tiny,
      sum,join _ _ _ small,D.small 1 (by decide),D.small 2 (by decide),D.small 4 (by decide),
      digEq (9*i) (by omega),digEq z hz]
  have := s.cost
  omega

end Classification.Decimal.Scale

namespace Classification.Decimal.Scale

variable (s : Scale) {k m i z : Nat}

set_option maxHeartbeats 2400000 in
theorem afterSpec (g : after k i z = true) :
    s.val i z < 10^s.h ∧ D.Reaches s.d (s.val i z) s.target ∧ s.target < 10^(s.h+s.h) := by
  induction k generalizing i z with
  | zero =>
    simp only [after,valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at g
    obtain ⟨⟨⟨a,b⟩,rfl⟩,rfl⟩ := g
    have v := s.valSmall a b
    exact ⟨v,D.reachRefl _ _,Nat.lt_of_lt_of_le v (D.pow_mono (by omega : s.h ≤ s.h+s.h))⟩
  | succ k ih =>
    simp only [after,valid,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨⟨a,b⟩,low⟩,next⟩ := g
    have t := ih next
    refine ⟨s.valSmall a b,D.reachTrans ?_ t.2.1,t.2.2⟩
    refine ⟨1,?_⟩
    change s.val i z+D.s (s.val i z)+s.d = _
    have := s.valDigits a b
    have := s.change
    unfold val at *
    rw [Nat.add_mul]
    omega

set_option maxHeartbeats 2400000 in
theorem beforeSpec (lim : m < 100000) (g : before k m i z = true) :
    Terminal.Tail D s.h 2 s.d s.target m (s.val i z) := by
  induction m generalizing i z with
  | zero => rw [Terminal.Tail];exact s.afterSpec g
  | succ m ih =>
    simp only [before,valid,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨⟨a,b⟩,low⟩,next⟩ := g
    rw [Terminal.Tail]
    refine ⟨s.valSmall a b,_,?_,ih (by omega) next⟩
    have := s.valDigits a b
    rw [digEq m (by omega)]
    unfold val at *
    rw [Nat.succ_mul]
    omega

end Classification.Decimal.Scale

namespace Classification.Decimal.Scale

variable (s : Scale) {z : Nat}

set_option maxHeartbeats 2400000 in
theorem nLow : 100000 ≤ 10^s.n := by
  have := s.room
  omega

set_option maxHeartbeats 2400000 in
theorem bLow : 100000 ≤ 10^s.b :=
  Nat.le_trans s.nLow (D.pow_mono (by have := s.gap;omega : s.n ≤ s.b))

set_option maxHeartbeats 2400000 in
theorem aLow : 100000 ≤ 10^s.a :=
  Nat.le_trans s.bLow (D.pow_mono (by have := s.gap';omega : s.b ≤ s.a))

set_option maxHeartbeats 2400000 in
private theorem lead {m q t : Nat} (hq : q < 10) (ht : t < 10^m) :
    D.s (q*10^m+t) = q+D.s t := by
  have e : D.s (q*10^m+t) = D.s q+D.s t := D.prefixSum q m t ht
  rw [e,D.small _ hq]

set_option maxHeartbeats 2400000 in
private theorem xTail {t : Nat} (ht : t < 10^s.a) : D.s (s.X+t) = 1+D.s t := by
  simpa only [Nat.one_mul,X] using (lead (by decide : 1 < 10) ht)

set_option maxHeartbeats 2400000 in
private theorem yTail {t : Nat} (ht : t < 10^s.b) : D.s (s.Y+t) = 3+D.s t := by
  have l : 10^(s.b+1) ≤ 10^s.a := D.pow_mono (Nat.le_of_lt s.gap')
  rw [Nat.pow_succ] at l
  rw [Y,Nat.add_assoc,s.xTail (by omega),lead (by decide : 2 < 10) ht]
  omega

set_option maxHeartbeats 2400000 in
theorem xPlus (hz : z < 100000) : D.s (s.X+z) = 1+dig z := by
  rw [s.xTail (Nat.lt_of_lt_of_le hz s.aLow),digEq z hz]

set_option maxHeartbeats 2400000 in
theorem yPlus (hz : z < 100000) : D.s (s.Y+z) = 3+dig z := by
  rw [s.yTail (Nat.lt_of_lt_of_le hz s.bLow),digEq z hz]

set_option maxHeartbeats 2400000 in
theorem zPlus (hz : z < 100000) : D.s (s.Z+z) = 7+dig z := by
  have l : 10^(s.n+1) ≤ 10^s.b := D.pow_mono (Nat.le_of_lt s.gap)
  rw [Nat.pow_succ] at l
  have h := Nat.lt_of_lt_of_le hz s.nLow
  rw [Z,Nat.add_assoc,s.yTail (by omega),lead (by decide : 4 < 10) h,digEq z hz]
  omega

set_option maxHeartbeats 2400000 in
private theorem borrow {m q : Nat} (hq : q < 10) (h : z < 10^m) :
    D.s ((q+1)*10^m-1-z)+D.s z = 9*m+q := by
  have e : D.s (10^m-1-z)+D.s z = 9*m := D.complement m z h
  rw [Nat.succ_mul q,show q*10^m+10^m-1-z = q*10^m+(10^m-1-z) by omega,
    lead hq (by omega : 10^m-1-z < 10^m)]
  omega

set_option maxHeartbeats 2400000 in
theorem xMinus (hz : z < 100000) : D.s (s.X-1-z)+dig z = 9*s.a := by
  rw [← digEq z hz]
  exact D.complement s.a z (Nat.lt_of_lt_of_le hz s.aLow)

set_option maxHeartbeats 2400000 in
theorem yMinus (hz : z < 100000) : D.s (s.Y-1-z)+dig z = 9*s.b+2 := by
  have l : 10^(s.b+1) ≤ 10^s.a := D.pow_mono (Nat.le_of_lt s.gap')
  rw [Nat.pow_succ] at l
  have h := Nat.lt_of_lt_of_le hz s.bLow
  have e : D.s (2*10^s.b-1-z)+D.s z = 9*s.b+1 := borrow (by decide : 1 < 10) h
  rw [Y,show s.X+2*10^s.b-1-z = s.X+(2*10^s.b-1-z) by omega,
    s.xTail (by omega),← digEq z hz]
  omega

set_option maxHeartbeats 2400000 in
theorem zMinus (hz : z < 100000) : D.s (s.Z-1-z)+dig z = 9*s.n+6 := by
  have l : 10^(s.n+1) ≤ 10^s.b := D.pow_mono (Nat.le_of_lt s.gap)
  rw [Nat.pow_succ] at l
  have h := Nat.lt_of_lt_of_le hz s.nLow
  have e : D.s (4*10^s.n-1-z)+D.s z = 9*s.n+3 := borrow (by decide : 3 < 10) h
  rw [Z,show s.Y+4*10^s.n-1-z = s.Y+(4*10^s.n-1-z) by omega,
    s.yTail (by omega),← digEq z hz]
  omega

end Classification.Decimal.Scale

namespace Classification.Decimal.Scale
variable (s : Scale) {r m x : Nat}

def origin (r : Nat) := if r = 0 then s.X else if r = 1 then s.Y else if r = 2 then s.Z else s.A

def pos (r x : Nat) := s.origin r+x-100

set_option maxHeartbeats 2400000 in
theorem high (r : Nat) : 100 ≤ s.origin r := by
  have := s.aLow
  unfold origin A Z Y X
  split <;> first | omega | (split <;> first | omega | (split <;> omega))

set_option maxHeartbeats 2400000 in
theorem fits (hr : r < 3) (low : x < 100000) : s.pos r x < 10^s.h := by
  have := s.xRoom
  have := s.yRoom
  have := s.zRoom
  have := s.aLow
  have := s.bLow
  have := s.nLow
  unfold pos origin
  split <;> first | omega | (split <;> first | omega | (split <;> omega))

set_option maxHeartbeats 2400000 in
theorem up (hr : r < 3) (low : x < 100000) (nonneg : 100 ≤ x) :
    D.s (s.pos r x) = weight r+dig (x-100) := by
  rw [pos,Nat.add_sub_assoc nonneg]
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl|rfl|rfl
  · exact s.xPlus (by omega)
  · exact s.yPlus (by omega)
  · exact s.zPlus (by omega)

set_option maxHeartbeats 2400000 in
theorem down (hr : r < 3) (neg : x < 100) :
    s.origin r+D.s (s.pos r x)+dig (99-x)+1 = s.origin (r+1)+bump r+weight r := by
  have := s.high r
  rw [pos,show s.origin r+x-100 = s.origin r-1-(99-x) by omega]
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl|rfl|rfl
  · have := s.xMinus (by omega : 99-x < 100000)
    have := s.first
    change s.X+D.s (s.X-1-(99-x))+_+1 = s.Y+160+1
    unfold Y;omega
  · have := s.yMinus (by omega : 99-x < 100000)
    have := s.second
    change s.Y+D.s (s.Y-1-(99-x))+_+1 = s.Z+68+3
    unfold Z;omega
  have := s.zMinus (by omega : 99-x < 100000)
  have := s.third
  change s.Z+D.s (s.Z-1-(99-x))+_+1 = s.A+378+7
  unfold A;omega

set_option maxHeartbeats 2400000 in
theorem step (lim : m < 100000) (hr : r < 3) (low : x < 100000) (ok : loss m x ≤ gain r x) :
    s.pos r x+D.s (s.pos r x) = s.pos (region r x) (gain r x-loss m x)+2+D.s m := by
  have := s.high r
  have := s.high (region r x)
  rw [digEq m lim]
  by_cases neg : x < 100
  · have := s.down hr neg
    have : 1 ≤ weight r := by unfold weight;split <;> first | omega | (split <;> omega)
    simp only [pos,region,gain,loss,if_pos neg] at *
    omega
  have := s.up hr low (by omega)
  simp only [pos,region,gain,loss,if_neg neg] at *
  omega

set_option maxHeartbeats 2400000 in
theorem initialSpec {k : Nat} (lim : m < 100000) (g : initial k m r x = true) :
    Terminal.Tail D s.h 2 s.d s.target m (s.pos r x) := by
  induction m generalizing r x with
  | zero => simp [initial] at g
  | succ m ih =>
    simp only [initial,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨⟨hr,low⟩,ok⟩,next⟩ := g
    rw [Terminal.Tail]
    refine ⟨s.fits hr low,_,s.step (by omega) hr low ok,?_⟩
    split at next
    next e =>
      rw [Bool.and_eq_true,decide_eq_true_eq] at next
      rw [e,pos,Nat.add_sub_assoc next.1]
      have a := s.beforeSpec (by omega : m < 100000) next.2
      rw [val,Nat.zero_mul,Nat.add_zero] at a
      exact a
    exact ih (by omega) next

end Classification.Decimal.Scale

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

set_option maxHeartbeats 2400000 in
theorem Scale.terminal (s : Scale) {t w z k u : Nat} (g : test t w z k = true)
    (hit : Hit s u t w) : Gate.Chain D s.h 2 s.d 1 u s.target := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at g
  obtain ⟨⟨⟨⟨ht,early⟩,small⟩,eq⟩,next⟩ := g
  have room := s.xRoom
  have := s.aLow
  apply Terminal.fromMark D s.large (by change t < 10^s.h;omega) ht
    (by change w < 10^s.h;omega) _ hit (s.initialSpec (by omega) next)
  rw [digEq w small,digEq t early,pos,show s.origin 0 = s.X from rfl]
  have e : 9*s.h = s.X+206 := s.height
  change _ = 9*s.h
  omega

set_option maxHeartbeats 2400000 in
theorem merge (s : Scale) {u : Nat} (hit : Marks s u) : Gate.Chain D s.h 2 s.d 1 u s.target := by
  obtain ⟨a,b,c,d,e,f⟩ := checks
  rcases hit with h|h|h|h|h|h
  · exact s.terminal a h
  · exact s.terminal b h
  · exact s.terminal c h
  · exact s.terminal d h
  · exact s.terminal e h
  · exact s.terminal f h

end Classification.Decimal

namespace Classification.Decimal

set_option maxHeartbeats 2400000 in
private theorem decimalPower (t : Nat) : 10^t%9 = 1 := by
  obtain ⟨k,g⟩ := D.congrS (10^t)
  rw [show D.s (10^t) = 1 from D.powSum t] at g
  change 10^t = 1+9*k at g
  omega

set_option maxHeartbeats 2400000 in
private theorem nines (v : Nat) (pos : 1 ≤ v) :
    D.s (10^(v-1)-1)+9 = 9*v := by
  have g : D.s (10^(v-1)-1-0)+D.s 0 = 9*(v-1) := D.complement (v-1) 0 (D.pow_pos _)
  rw [Nat.sub_zero,D.s_zero] at g
  omega

set_option maxHeartbeats 2400000 in
theorem scales (e l : Nat) (hl : 5 ≤ l) (he : e ≤ l) :
    ∃ s : Scale, s.l = l ∧ l ≤ s.h ∧ ∃ τ, Gate.Placement D e s.h 2 s.d τ := by
  let W := 9*10^l
  let d := 2*W-45
  let C := 10^(10^l-1)-1
  have wide : W = 9*10^l := rfl
  have big : 100000 ≤ 10^l := D.pow_mono hl
  have grow : l < 10^l := D.grows l
  have change : d+45 = 2*W := by unfold d;omega
  have cost : D.s C+9 = W := nines _ (by omega)
  have cpos : 0 < C := by
    have : 10^l-1 < 10^(10^l-1) := D.grows _
    unfold C;omega
  have modC : C%9 = 0 := by
    have := decimalPower (10^l-1)
    unfold C;omega
  have modProd : (C*10^(l+5))%9 = 0 := by
    rw [Nat.mul_mod,modC,Nat.zero_mul,Nat.zero_mod]
  have bound : 100000*10^l ≤ C*10^(l+5) := by
    apply Nat.le_trans _ (Nat.le_mul_of_pos_left (10^(l+5)) cpos)
    rw [Nat.pow_add];omega
  let n := (C*10^(l+5)+378)/9
  have third : 9*n = C*10^(l+5)+378 := by unfold n;omega
  have hn : 5 ≤ n := by omega
  have gn : 300*n+600 < 10^n := Reverse.growth D n hn
  have room : C*10^(l+5)+2000*W+100000 < 10^n := by omega
  let b := (4*10^n+68)/9
  have second : 9*b = 4*10^n+68 := by
    have := decimalPower n
    unfold b;omega
  have gap : n+1 < b := by omega
  have gb : 300*b+600 < 10^b := Reverse.growth D b (by omega)
  let a := (2*10^b+160)/9
  have first : 9*a = 2*10^b+160 := by
    have := decimalPower b
    unfold a;omega
  have gap' : b+1 < a := by omega
  have ga : 300*a+600 < 10^a := Reverse.growth D a (by omega)
  let h := (10^a+206)/9
  have height : 9*h = 10^a+206 := by
    have := decimalPower a
    unfold h;omega
  have fit : a+1 < h := by omega
  have gh : 300*h+600 < 10^h := Reverse.growth D h (by omega)
  have large : 9*h+2 ≤ 10^h := by omega
  let s : Scale := ⟨l,n,b,a,h,W,d,C,wide,height,first,second,third,cost,
    change,hl,room,gap,gap',fit,large⟩
  refine ⟨s,rfl,show l ≤ h by omega,?_⟩
  let τ := (10^h+1-(d+9*h+2))/9
  have := decimalPower h
  change ∃ t, Gate.Placement D e h 2 d t
  refine ⟨τ,?_,?_,?_,?_⟩
  · change 61 ≤ 10^h;omega
  · omega
  · unfold τ;omega
  change d+9*τ+9*h+2 = 10^h+1
  unfold τ;omega

end Classification.Decimal

namespace Classification.Decimal

def Entry (s : Scale) (j u : Nat) :=
  Clock.Admits D 9 decLabel 1 s.h (2+j) u

def Transfer (s : Scale) (j u v : Nat) :=
  (∃ n, Clock.Passes D s.h (2+(j+1)) u n v) ∧ Entry s j v

def ToMarks :=
  ∃ L, ∀ s : Scale, L ≤ s.l → ∀ u v w z,
    Entry s 3 u → Transfer s 2 u v → Transfer s 1 v w →
    Transfer s 0 w z → Marks s z

set_option maxHeartbeats 2400000 in
theorem carry {s : Scale} {j u : Nat} (big : D.b^D.B ≤ s.h)
    (hj : j < 3) (input : Entry s (j+1) u) :
    ∃ v, Transfer s j u v ∧
      Gate.Cross D (s.h+s.h) (Clock.drift D s.h (2+j+1)) u v := by
  have cap : 2+j+1 ≤ 2*D.D := by change 2+j+1 ≤ 2*9;omega
  obtain ⟨n,v,path,entry⟩ := Clock.next D (a:=2+j) table10 (by decide) (by decide)
    big cap input
  exact ⟨v,⟨⟨n,path⟩,entry⟩,path.2.2.2.1⟩

set_option maxHeartbeats 2400000 in
theorem blocksFromMarks (g : ToMarks) (e : Nat) :
    Gate.FourBlocks D e 2 9 decLabel 1 := by
  obtain ⟨L,run⟩ := g
  intro n
  let l := L+n+e+D.b^D.B+5
  obtain ⟨s,eq,bound,τ,place⟩ := scales e l (by unfold l;omega) (by unfold l;omega)
  have big : D.b^D.B ≤ s.h := by unfold l at *;omega
  refine ⟨s.h,s.d,τ,s.target,by unfold l at *;omega,place,?_⟩
  intro u small label db
  have a : Entry s 3 u := ⟨small,label,db⟩
  obtain ⟨v,b,hb⟩ := carry (j:=2) big (by decide) a
  obtain ⟨w,d,hd⟩ := carry (j:=1) big (by decide) b.2
  obtain ⟨z,f,hf⟩ := carry (j:=0) big (by decide) d.2
  have hit := run s (by unfold l at *;omega) u v w z a b d f
  rw [Gate.Chain]
  refine ⟨v,hb,?_⟩
  rw [Gate.Chain]
  refine ⟨w,hd,?_⟩
  rw [Gate.Chain]
  exact ⟨z,hf,merge s hit⟩

set_option maxHeartbeats 2400000 in
theorem units (g : ToMarks) (e : Nat) : OneLabel 10 e 9 decLabel 1 :=
  Gate.fromChains D table10 (by decide) (by decide) (blocksFromMarks g e)

end Classification.Decimal

namespace Classification.Decimal

def Near (h M u : Nat) := 8*u ≤ 9*(9*h) ∨ 10^h ≤ u+M

def Early (M i x : Nat) := i ≤ 2 ∧ (i = 2 → 10 ≤ x) ∧ x ≤ M

variable {s : Scale} {u M i x h : Nat}

set_option maxHeartbeats 2400000 in
theorem prepareSigned {w : Int}
    (hh : 40 ≤ h) (wide : 2*(9*h) ≤ M) (fit : M < 10^h)
    (low : -(9*h:Nat)-1 ≤ w) (high : w ≤ M)
    (g : D.Reaches (Clock.drift D h 2) u (Clock.pos D h 0 w)) :
    ∃ i x, Early M i x ∧ D.Reaches (Clock.drift D h 2) u (Clock.pos D h i x) := by
  by_cases hz : 0 ≤ w
  · exact ⟨0,w.toNat,⟨by decide,by omega,by omega⟩,by rw [Int.toNat_of_nonneg hz];exact g⟩
  have room : D.D*h+2 ≤ D.b^h := by change 9*h+2 ≤ 10^h;omega
  have v : Clock.Valid D h w := by
    change -((10^h:Nat):Int) ≤ w ∧ w < ((10^h:Nat):Int);omega
  let z := Clock.trial D h 2 0 w
  have r : D.Reaches (Clock.drift D h 2) u (Clock.pos D h 1 z) :=
    D.reachTrans g ⟨1,Clock.step D room v 0⟩
  have eq : z = w+(9*h:Nat)+2-D.s (-1-w).toNat-1 := by
    unfold z
    rw [Clock.trial,if_neg hz,show D.s (0+1) = 1 from D.small 1 D.nontriv]
    rfl
  have sm : 8*D.s (-1-w).toNat ≤ 9*h :=
    Clock.smallDigits D h _ hh (by change _ ≤ 2*(9*h);omega)
  by_cases pos : 0 ≤ z
  · exact ⟨1,z.toNat,⟨by decide,by omega,by omega⟩,by rw [Int.toNat_of_nonneg pos];exact r⟩
  have vz : Clock.Valid D h z := by
    change -((10^h:Nat):Int) ≤ z ∧ z < ((10^h:Nat):Int);omega
  let y := Clock.trial D h 2 1 z
  have e : y = z+(9*h:Nat)+2-D.s (-1-z).toNat-2 := by
    unfold y
    rw [Clock.trial,if_neg pos,show D.s (1+1) = 2 from D.small 2 (by decide)]
    rfl
  have sz : 8*D.s (-1-z).toNat ≤ 9*h :=
    Clock.smallDigits D h _ hh (by change _ ≤ 2*(9*h);omega)
  have large : 10 ≤ y := by omega
  refine ⟨2,y.toNat,⟨by decide,by omega,by omega⟩,?_⟩
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ y)]
  exact D.reachTrans r ⟨1,Clock.step D room vz 1⟩

set_option maxHeartbeats 2400000 in
theorem prepare (hh : 40 ≤ h) (wide : 2*(9*h) ≤ M) (fit : M < 10^h)
    (upper : u ≤ 10^h+9*h) (near : Near h M u) :
    ∃ i x, Early M i x ∧ D.Reaches (Clock.drift D h 2) u (Clock.pos D h i x) := by
  rcases near with left|right
  · let y := D.T (Clock.drift D h 2) u
    have eq : y = u+D.s u+(10^h-9*h-2) := rfl
    have dig : 8*D.s u ≤ 9*h := Clock.smallDigits D h u hh (by change u ≤ 2*(9*h);omega)
    apply prepareSigned (w:=((10^h:Nat):Int)-1-y) hh wide fit (by omega) (by omega)
    rw [show Clock.pos D h 0 (((10^h:Nat):Int)-1-y) = y from Clock.start D h y]
    exact D.reachStep _ _
  apply prepareSigned (w:=((10^h:Nat):Int)-1-u) hh wide fit (by omega) (by omega)
  rw [show Clock.pos D h 0 (((10^h:Nat):Int)-1-u) = u from Clock.start D h u]
  exact D.reachRefl _ _

set_option maxHeartbeats 2400000 in
theorem preparedLabel (entry : Entry s 0 u) (hx : x < 10^s.h)
    (g : D.Reaches (Clock.drift D s.h 2) u (Clock.pos D s.h i x)) :
    Ascend.allowed 2 i x = true := by
  have label : decLabel ((Clock.pos D s.h i x+Clock.drift D s.h 2)%9) = 1 := by
    obtain ⟨k,eq⟩ := g
    rw [← eq,← Gate.termIter,table10.invariant (by decide : 2 ≤ D.b) (by decide)
        (by decide : 9 ∣ D.b-1)]
    exact entry.2.1
  rw [decimalLabel] at label
  have pos := Clock.posEq D i (h:=s.h) (w:=x) (by change (x:Int) < ((10^s.h:Nat):Int);omega)
  change (Clock.pos D s.h i x:Int) = (((i+1)*10^s.h:Nat):Int)-1-x at pos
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

namespace Classification.Decimal.Window

def credit (x : Nat) := x+2+(if x < 10000 then 35 else dig (x-10000))
def cost (i x : Nat) := dig i+(if x < 10000 then dig (9999-x) else 0)

def endpoint (i x : Nat) : Bool :=
  (i+672==10000 && x==20000) ||
  (i+742==10000 && x==20003) ||
  (i+744==10000 && x==20010) ||
  (i+746==10000 && x==20016) ||
  (i+747==10000 && x==20003) ||
  (i+762==10000 && x==20006)

noncomputable def run (f : Nat → Nat → Bool) : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) f
    (fun _ rest i x =>
      bif Nat.ble 20000 x then f i x
      else Nat.ble (cost i x) (credit x) && rest (Nat.succ i) (Nat.sub (credit x) (cost i x)))

theorem runStep (f : Nat → Nat → Bool) (n i x : Nat) :
    run f (n+1) i x =
      (if 20000 ≤ x then f i x
       else Nat.ble (cost i x) (credit x) && run f n (i+1) (credit x-cost i x)) := by
  change (bif Nat.ble 20000 x then f i x
      else Nat.ble (cost i x) (credit x) && run f n (i+1) (credit x-cost i x)) = _
  simp only [Bool.cond_eq_ite, Nat.ble_eq]

def arrives (t : Nat) (v : List Nat) (i x : Nat) : Bool :=
  i==t && decide (x∈v)

end Classification.Decimal.Window

namespace Classification.Decimal.Window

def point (h i x : Nat) :=
  Clock.pos D h (10^h-10000+i) ((10^h-20000+x:Nat):Int)

variable {h i x : Nat}

set_option maxHeartbeats 2400000 in
private theorem clockSum (room : 20000 ≤ 10^h) (hi : i < 10000) :
    D.s (10^h-10000+i)+36 = 9*h+dig i := by
  have whole : D.s (10^h-1-(9999-i))+D.s (9999-i) = 9*h :=
    D.complement h _ (by change _ < 10^h;omega)
  have low : D.s (9999-i)+D.s i = 36 := D.complement 4 i hi
  rw [show 10^h-1-(9999-i) = 10^h-10000+i by omega] at whole
  rw [← digEq i (by omega)]
  omega

set_option maxHeartbeats 2400000 in
private theorem below (room : 20000 ≤ 10^h) (hx : x < 10000) :
    D.s (10^h-20000+x)+1+dig (9999-x) = 9*h := by
  let y := 10000+(9999-x)
  have whole : D.s (10^h-1-y)+D.s y = 9*h :=
    D.complement h _ (by change y < 10^h;unfold y;omega)
  have part : D.s y = D.s 1+D.s (9999-x) :=
    D.prefixSum 1 4 _ (by change _ < 10000;omega)
  rw [part,D.small 1 D.nontriv,digEq (9999-x) (by omega),
    show 10^h-1-y = 10^h-20000+x by unfold y;omega] at whole
  omega

set_option maxHeartbeats 2400000 in
theorem localStep (room : 20000 ≤ 10^h) (fit : 9*h+2 ≤ 10^h)
    (hi : i < 10000) (hx : x < 20000) (ok : cost i x ≤ credit x) :
    D.T (Clock.drift D h 2) (point h i x) = point h (i+1) (credit x-cost i x) := by
  have v : Clock.Valid D h ((10^h-20000+x:Nat):Int) := by
    change -((10^h:Nat):Int) ≤ _ ∧ _ < ((10^h:Nat):Int)
    omega
  have time := clockSum room hi
  rw [point,Clock.step D fit v,point,← Nat.add_assoc (10^h-10000)]
  congr 1
  rw [Clock.trial,if_pos (by omega),Int.toNat_natCast]
  unfold credit cost at *
  by_cases small : x < 10000
  · have b := below room small
    simp only [if_pos small] at *
    omega
  have b := clockSum (i:=x-10000) room (by omega)
  rw [show 10^h-10000+(x-10000) = 10^h-20000+x by omega] at b
  simp only [if_neg small] at *
  omega

set_option maxHeartbeats 2400000 in
theorem endEq {t w : Nat} (room : 20000 ≤ 10^h) (hi : i+t = 10000)
    (hx : x = 20000+w) : point h i x = Terminal.mark D h t w := by
  unfold point Clock.pos Terminal.mark
  change (((((10^h-10000+i+1)*10^h:Nat):Int)-1-((10^h-20000+x:Nat):Int)).toNat)=
    (10^h-t)*10^h-1-w
  rw [Nat.succ_mul (10^h-10000+i),show 10^h-10000+i = 10^h-t by omega]
  omega

end Classification.Decimal.Window

namespace Classification.Decimal.Window
variable {s : Scale} {i x u : Nat}

set_option maxHeartbeats 2400000 in
theorem runSound {n : Nat} {f : Nat → Nat → Bool} (room : 20000 ≤ 10^s.h)
    (lim : i+n ≤ 10000) (g : run f n i x = true)
    (hit : D.Reaches (Clock.drift D s.h 2) u (point s.h i x)) :
    ∃ j y, f j y = true ∧ D.Reaches (Clock.drift D s.h 2) u (point s.h j y) := by
  induction n generalizing i x with
  | zero => exact ⟨i,x,g,hit⟩
  | succ n ih =>
    rw [runStep] at g
    split at g
    · exact ⟨i,x,g,hit⟩
    obtain ⟨costOk,rest⟩ := (Bool.and_eq_true _ _).mp g
    have eq := localStep room s.large (by omega : i < 10000) (by omega : x < 20000)
      (Nat.le_of_ble_eq_true costOk)
    exact ih (i:=i+1) (by omega) rest (D.reachTrans hit ⟨1,eq⟩)

set_option maxHeartbeats 2400000 in
theorem endpointSound (room : 20000 ≤ 10^s.h)
    (g : endpoint i x = true)
    (hit : D.Reaches (Clock.drift D s.h 2) u (point s.h i x)) : Marks s u := by
  have h (t w : Nat) (time : i+t = 10000) (out : x = 20000+w) : Hit s u t w := by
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

set_option maxHeartbeats 2400000 in
theorem segment {n j : Nat} {L : List Nat} (room : 20000 ≤ 10^s.h)
    (lim : i+n ≤ 10000) (g : run (arrives j L) n i x = true)
    (hit : D.Reaches (Clock.drift D s.h 2) u (point s.h i x)) :
    ∃ y∈L, D.Reaches (Clock.drift D s.h 2) u (point s.h j y) := by
  obtain ⟨k,y,check,reach⟩ := runSound room lim g hit
  simp only [arrives,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at check
  rw [check.1] at reach
  exact ⟨y,check.2,reach⟩

end Classification.Decimal.Window

namespace Classification.Decimal.Window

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

noncomputable def batch : Bool :=
  ((List.range' 9675 370).all fun x => x%3==0 || run (arrives 32 at32) 32 0 x) &&
  (at32.all fun x => run (arrives 256 at256) 224 32 x) &&
  (at256.all fun x => run (arrives 1000 at1000) 744 256 x) &&
  (at1000.all fun x => run (arrives 5000 at5000) 4000 1000 x) &&
  (at5000.all fun x => run endpoint 5000 5000 x)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem stage1 :
    ((List.range' 9675 370).all fun x => x%3==0 || run (arrives 32 at32) 32 0 x) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem stage2 :
    (at32.all fun x => run (arrives 256 at256) 224 32 x) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem stage3 :
    (at256.all fun x => run (arrives 1000 at1000) 744 256 x) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem stage4 :
    (at1000.all fun x => run (arrives 5000 at5000) 4000 1000 x) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem stage5 :
    (at5000.all fun x => run endpoint 5000 5000 x) = true := by
  decide +kernel

set_option maxHeartbeats 2400000 in
theorem checked : batch = true := by
  rw [batch,stage1,stage2,stage3,stage4,stage5]
  rfl

end Classification.Decimal.Window

namespace Classification.Decimal.Window

variable {x u : Nat} {s : Scale}

set_option maxHeartbeats 2400000 in
theorem checkedMarks (lo : 9675 ≤ x) (hi : x ≤ 10044) (unit : x%3 ≠ 0)
    (hit : D.Reaches (Clock.drift D s.h 2) u (point s.h 0 x)) : Marks s u := by
  have room : 20000 ≤ 10^s.h := by have := s.aLow;have := s.xRoom;omega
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

set_option maxHeartbeats 2400000 in
private theorem physical (P i w y : Nat) (e : w+1+y = P) :
    ((((i+1)*P:Nat):Int)-1-(w:Int)).toNat = i*P+y := by
  rw [Nat.succ_mul i];omega

set_option maxHeartbeats 2400000 in
private theorem geom (h U V N x : Nat) (cap : x ≤ N) (balance : N+1 = V) (room : V ≤ 10^h) :
    Clock.pos D h (10^h-U+0) ((10^h-V+x:Nat):Int) = (10^h-U)*10^h+(N-x) :=
  physical (10^h) (10^h-U) (10^h-V+x) (N-x) (by omega)

set_option maxHeartbeats 2400000 in
theorem pointEq (s : Scale) (hi : x ≤ 10044) :
    point s.h 0 x = (10^s.h-10000)*10^s.h+(19999-x) := by
  have := s.xRoom
  have := s.aLow
  exact geom s.h 10000 20000 19999 x (by omega) (by decide) (by omega)

set_option maxHeartbeats 2400000 in
theorem eligibleAt (s : Scale) (hi : x ≤ 10044) (unit : ¬3 ∣ point s.h 0 x+Clock.drift D s.h 2) :
    x%3 ≠ 0 := by
  have pow : 10^s.h%3 = 1 := by
    obtain ⟨k,t⟩ := D.congrS (10^s.h)
    rw [show D.s (10^s.h) = 1 from D.powSum _] at t
    change 10^s.h = 1+9*k at t
    omega
  have g := Nat.mul_mod (10^s.h-10000) (10^s.h) 3
  rw [pow,Nat.mul_one,Nat.mod_mod] at g
  have := s.xRoom
  have := s.aLow
  have := s.large
  rw [pointEq s hi,Nat.dvd_iff_mod_eq_zero] at unit
  change ¬((10^s.h-10000)*10^s.h+(19999-x)+(10^s.h-9*s.h-2))%3 = 0 at unit
  omega

set_option maxHeartbeats 2400000 in
theorem fromWindow (lo : 9675 ≤ x) (hi : x ≤ 10044)
    (unit : decLabel ((u+Clock.drift D s.h 2)%9) = 1)
    (hit : D.Reaches (Clock.drift D s.h 2) u (point s.h 0 x)) : Marks s u := by
  refine checkedMarks lo hi (eligibleAt s hi ?_) hit
  obtain ⟨j,eq⟩ := hit
  have h : decLabel ((point s.h 0 x+Clock.drift D s.h 2)%9) = 1 := by
    rw [← eq,← Gate.termIter,table10.invariant (by decide : 2 ≤ D.b) (by decide)
        (by decide : 9 ∣ D.b-1)]
    exact unit
  rw [decimalLabel] at h
  intro e
  have := Nat.dvd_gcd e (by decide : 3 ∣ 9)
  rw [h] at this
  omega

end Classification.Decimal.Window

namespace Classification.Decimal
open Window

end Classification.Decimal

namespace Classification.Decimal.Ascend

variable {C i x : Nat}

set_option maxHeartbeats 2400000 in
private theorem divMono {u v : Nat} (g : u ≤ v) (m : Nat) : u/10^m ≤ v/10^m := by
  apply (Nat.le_div_iff_mul_le (by exact D.pow_pos m : 0 < 10^m)).mpr
  exact Nat.le_trans (Nat.div_mul_le_self _ _) g

set_option maxHeartbeats 2400000 in
theorem highest {i x k : Nat} (gap : i/10^k < x/10^k) :
    ∃ m ≥ k, i/10^m < x/10^m ∧ i/10^(m+1) = x/10^(m+1) := by
  have pos : 0 < 10^k := D.pow_pos _
  have small : 10^k ≤ x := by
    have := (Nat.le_div_iff_mul_le pos).mp (Nat.lt_of_le_of_lt (Nat.zero_le _) gap)
    rwa [Nat.one_mul] at this
  have less : i < x := by
    by_cases h : x ≤ i
    · have := divMono h k;omega
    omega
  by_cases e : i/10^(k+1) = x/10^(k+1)
  · exact ⟨k,Nat.le_refl _,gap,e⟩
  have g := divMono (Nat.le_of_lt less) (k+1)
  obtain ⟨m,h,l,r⟩ := highest (k:=k+1) (i:=i) (x:=x) (by omega)
  exact ⟨m,by omega,l,r⟩
termination_by x-k
decreasing_by
  have : k < 10^k := D.grows k
  omega

set_option maxHeartbeats 2400000 in
theorem digitBetween {p q : Nat} (lt : p < q) (same : p/10 = q/10) :
    D.s (p+1) = D.s p+1 ∧ D.s (p+1) ≤ D.s q := by
  have step : p%10+1 < 10 := by omega
  have f : D.s (p+1) = D.s (p/10)+(p%10+1) := by
    rw [show p+1 = 10*(p/10)+(p%10+1) by omega]
    exact D.digit _ _ step
  have g : D.s p = D.s (p/10)+p%10 := D.s_div _
  have l : D.s q = D.s (q/10)+q%10 := D.s_div _
  rw [same] at f g
  omega

set_option maxHeartbeats 2400000 in
theorem chooseBoundary (align : 100 ∣ C) (early : i < C) (top : C ≤ x) :
    ∃ m ≥ 2, ∃ B j, 10^m ∣ B ∧ D.s (B-1)+1 = D.s B+9*m ∧
      i+1+j = B ∧ j < 10^m ∧ B ≤ x ∧ D.s B ≤ D.s x := by
  have gap : i/10^2 < x/10^2 := by
    obtain ⟨q,eq⟩ := align
    change i/100 < x/100
    omega
  obtain ⟨m,hm,lt,same⟩ := highest gap
  rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at same
  let Q := 10^m
  let p := i/Q
  have pos : 0 < Q := D.pow_pos m
  obtain ⟨add,upper⟩ := digitBetween lt same
  have d : i = p*Q+i%Q := by unfold p;rw [Nat.mul_comm,Nat.div_add_mod]
  have lo := Nat.mod_lt i pos
  have e : (p+1)*Q ≤ x := (Nat.le_div_iff_mul_le pos).mp lt
  have f : D.s ((p+1)*Q) = D.s (p+1) := by
    have g : D.s ((p+1)*Q+0) = D.s (p+1)+D.s 0 := D.prefixSum _ m _ pos
    simpa only [Nat.add_zero,D.s_zero] using g
  refine ⟨m,hm,(p+1)*Q,Q-1-i%Q,⟨p+1,Nat.mul_comm _ _⟩,?_,?_,?_,e,?_⟩
  · have g : D.s (p*Q+(Q-1)) = D.s p+D.s (Q-1) :=
      D.prefixSum _ m _ (by change Q-1 < Q;omega)
    have h : D.s (Q-1-0)+D.s 0 = 9*m := D.complement m 0 pos
    rw [Nat.sub_zero,D.s_zero] at h
    rw [f,Nat.succ_mul,show p*Q+Q-1 = p*Q+(Q-1) by omega,g]
    change D.s (p+1) = D.s p+1 at add
    omega
  · rw [Nat.succ_mul];omega
  · change Q-1-i%Q < Q;omega
  rw [f]
  have h : D.s x = D.s (x/Q)+D.s (x%Q) := D.splitDigit x m
  change D.s (p+1) ≤ D.s (x/Q) at upper
  omega

end Classification.Decimal.Ascend

namespace Classification.Decimal.Ascend
variable {c C K i x y r : Nat}

structure Boundary (C K : Nat) : Prop where
  above : ∀ x < 100, D.s (C+x) = D.s C+D.s x
  room : 18 ≤ K → 100 ≤ C
  below : 18 ≤ K → ∀ r < 100, D.s (C-1-r)+D.s r+1 = D.s C+K
  multiple : K%9 = 0

set_option maxHeartbeats 2400000 in
theorem zero : Boundary 0 0 := by
  refine ⟨?_,by omega,by intro;omega,by decide⟩
  intro x _
  rw [Nat.zero_add,D.s_zero,Nat.zero_add]

set_option maxHeartbeats 2400000 in
theorem boundary (align : 100 ∣ C) (pos : 0 < C) (drop : D.s (C-1)+1 = D.s C+K) :
    Boundary C K := by
  obtain ⟨q,eq⟩ := align
  have high : 100 ≤ C := by omega
  refine ⟨?_,fun _ => high,?_,?_⟩
  · intro x hx
    have g : D.s (q*100+x) = D.s q+D.s x := D.prefixSum q 2 _ hx
    have h : D.s (q*100+0) = D.s q+D.s 0 := D.prefixSum q 2 _ (by decide)
    rw [Nat.add_zero,D.s_zero,Nat.add_zero] at h
    rw [show C = q*100 by omega,h,g]
  · intro _ r hr
    have h (z : Nat) (hz : z < 100) : D.s (C-1-z)+D.s z = D.s (q-1)+18 := by
      have g : D.s (99-z)+D.s z = 18 := D.complement 2 _ hz
      have f : D.s ((q-1)*100+(99-z)) = D.s (q-1)+D.s (99-z) :=
        D.prefixSum (q-1) 2 _ (by change _ < 100;omega)
      rw [show C-1-z = (q-1)*100+(99-z) by omega,f,Nat.add_assoc,g]
    have e := h 0 (by decide)
    rw [Nat.sub_zero,D.s_zero] at e
    have := h r hr
    omega
  have := residue C
  have := residue (C-1)
  omega

set_option maxHeartbeats 2400000 in
theorem repairPhase (ph : allowed c i x = true)
    (eq : x+D.s x+c+1+r = D.s i) (carry : K%9 = 0)
    (e : y+r+D.s r+D.s (i+1)+2 = K+c) : allowed c (i+2) y = true := by
  have := residue x
  have := residue i
  have := residue r
  have := residue (i+1)
  simp only [allowed,decide_eq_true_eq] at *
  omega

end Classification.Decimal.Ascend

namespace Classification.Decimal.Ascend

def threshold (i : Nat) := if i ≤ 11 then 5 else 18

def canReturn (K c t r : Nat) : Bool :=
  decide (18 ≤ K) && decide (t+1 ≤ 23) && decide (r < 100) &&
  decide (r+sum r+sum t+2+threshold (t+1) ≤ K+c)

def inspect (c K : Nat) : Nat → Nat → Nat → Bool
  | 0,_,x => decide (100 ≤ x)
  | n+1,i,x =>
    if 100 ≤ x then true
    else if sum i ≤ x+sum x+c then inspect c K n (i+1) (x+sum x+c-sum i)
    else canReturn K c (i+1) (sum i-(x+sum x+c)-1)

def weight (c i x : Nat) :=
  if threshold i ≤ x ∨ i ≤ 1 ∨ (i = 2 ∧ 3 ≤ c) then 0
  else if i ≤ 3 then 18 else if i ≤ 4 then 27 else 36

def table (c : Nat) : Bool :=
  (List.range 24).all fun i => (List.range 27).all fun x =>
    !(allowed c i x && decide (i ≤ 11 ∨ threshold i ≤ x)) ||
      inspect c (weight c i x) (100-i) i x

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem tables : table 2 = true ∧ table 3 = true ∧ table 4 = true ∧ table 5 = true := by
  decide +kernel

variable {c K i x y : Nat}

inductive Trial (c K : Nat) : Nat → Nat → Prop
  | top {i x : Nat} (time : i ≤ 100) (high : 100 ≤ x) : Trial c K i x
  | step {i x y : Nat} (time : i < 100) (size : x < 100) (eq : y+D.s i = x+D.s x+c)
      (later : Trial c K (i+1) y) : Trial c K i x
  | dip {i x r : Nat} (size : x < 100) (eq : x+D.s x+c+1+r = D.s i)
      (positive : 18 ≤ K) (time : i+2 ≤ 23) (low : r < 100)
      (budget : r+D.s r+D.s (i+1)+2+threshold (i+2) ≤ K+c) : Trial c K i x

set_option maxHeartbeats 2400000 in
theorem sound {n : Nat} (time : i+n = 100) (check : inspect c K n i x = true) :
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
      have t : i < 100 := by omega
      have u : x < 100 := by omega
      split at check
      next le =>
        refine .step t u ?_ (ih (by omega) check)
        rw [digit t,digit u];omega
      next neg =>
        let r := sum i-(x+sum x+c)-1
        change canReturn K c (i+1) r = true at check
        simp only [canReturn,Bool.and_eq_true,decide_eq_true_eq] at check
        obtain ⟨⟨⟨hk,hi⟩,hr⟩,budget⟩ := check
        refine .dip u ?_ hk hi hr ?_
        · rw [digit t,digit u];unfold r;omega
        rw [digit hr,digit (show i+1 < 100 by omega)]
        exact budget

set_option maxHeartbeats 2400000 in
theorem checked (hc : 2 ≤ c ∧ c ≤ 5) (hi : i ≤ 23) (hx : x < 27)
    (ph : allowed c i x = true) (ok : i ≤ 11 ∨ threshold i ≤ x) :
    Trial c (weight c i x) i x := by
  have g : table c = true := by
    rcases (show c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 by omega) with rfl|rfl|rfl|rfl
    · exact tables.1
    · exact tables.2.1
    · exact tables.2.2.1
    exact tables.2.2.2
  simp only [table,List.all_eq_true,List.mem_range] at g
  have test := g i (by omega) x hx
  rw [ph,decide_eq_true ok] at test
  apply sound (n:=100-i) (by omega)
  exact test

set_option maxHeartbeats 2400000 in
theorem raise (path : Trial c 0 i x) (le : x ≤ y) (eq : x%9 = y%9) :
    Trial c 0 i y := by
  induction path generalizing y with
  | top ht hx => exact .top ht (by omega)
  | @step i x z ht hx e _ ih =>
    by_cases big : 100 ≤ y
    · exact .top (by omega) big
    have phase : D.EqD x y := by
      refine ⟨((x/9:Nat):Int)-((y/9:Nat):Int),?_⟩
      change (x:Int) = y+9*_
      omega
    have f : x+D.s x ≤ y+D.s y := D.monotone phase le (by change y < 1000;omega)
    let w := y+D.s y+c-D.s i
    apply Trial.step (y:=w) ht (by omega) (by unfold w;omega)
    have := residue x
    have := residue y
    apply ih (by unfold w;omega)
    unfold w;omega
  | dip _ _ hk _ _ _ => omega

set_option maxHeartbeats 2400000 in
theorem direct (hc : 2 ≤ c ∧ c ≤ 5) (hi : i ≤ 23)
    (ph : allowed c i x = true) (le : threshold i ≤ x) :
    Trial c 0 i x := by
  let y := threshold i+(x-threshold i)%9
  have ty : threshold i ≤ y := by unfold y;omega
  have small : y < 27 := by unfold y threshold;split <;> omega
  have same : y%9 = x%9 := by unfold y;omega
  have phase : allowed c i y = true := by
    simp only [allowed,decide_eq_true_eq] at ph ⊢
    omega
  have path := checked hc hi small phase (.inr ty)
  rw [weight,if_pos (.inl ty)] at path
  exact raise path (by unfold y;omega) same

set_option maxHeartbeats 2400000 in
theorem entry (hc : 2 ≤ c ∧ c ≤ 5) (hi : i ≤ 11) (ph : allowed c i x = true) :
    Trial c (weight c i x) i x := by
  by_cases big : threshold i ≤ x
  · rw [weight,if_pos (.inl big)]
    exact direct hc (by omega) ph big
  apply checked hc (by omega) _ ph (.inl hi)
  unfold threshold at big;split at big <;> omega

end Classification.Decimal.Ascend

namespace Classification.Decimal.Ascend
variable {a c C K k i x y : Nat}

set_option maxHeartbeats 2400000 in
theorem prepend (bd : Boundary C K) (ht : i < 100) (hx : x < 100)
    (eq : y+D.s i = x+D.s x+c) (later : Reaches100 c C (i+1) y) :
    Reaches100 c C i x := by
  obtain ⟨j,v,time,high,path⟩ := later
  refine ⟨j,v,time,high,.step (y:=C+y) ?_ path⟩
  rw [bd.above i ht,bd.above x hx];omega

set_option maxHeartbeats 2400000 in
theorem finish (time : i ≤ 100) (high : 100 ≤ x) : Reaches100 c C i x :=
  ⟨C+i,C+x,by omega,by omega,.refl _ _⟩

set_option maxHeartbeats 2400000 in
theorem directExit (bd : Boundary C K) (t : Trial c 0 i x) : Reaches100 c C i x := by
  induction t with
  | top time high => exact finish time high
  | step time size eq _ ih => exact prepend bd time size eq ih
  | dip _ _ hk _ _ _ => omega

set_option maxHeartbeats 2400000 in
theorem lift (base : 2 ≤ c ∧ c ≤ 5) (bd : Boundary C K)
    (budget : k ≤ K) (t : Trial c k i x) (ph : allowed c i x = true) :
    Reaches100 c C i x := by
  induction t with
  | top time high => exact finish time high
  | step time size eq _ ih =>
    exact prepend bd time size eq (ih (nextPhase ph eq))
  | @dip i x r size eq pos time low cost =>
    have big : 18 ≤ K := by omega
    have room := bd.room big
    let y := K+c-(r+D.s r+D.s (i+1)+2)
    have good : threshold (i+2) ≤ y := by unfold y;omega
    have e : y+r+D.s r+D.s (i+1)+2 = K+c := by unfold y;omega
    have py := repairPhase ph eq bd.multiple e
    have next := direct base time py good
    obtain ⟨j,v,final,high,tail⟩ := directExit bd next
    refine ⟨j,v,final,high,.step (y:=C-1-r) ?_ (.step (y:=C+y) ?_ tail)⟩
    · rw [bd.above i (by omega),bd.above x size];omega
    rw [show C+i+1 = C+(i+1) by omega,bd.above (i+1) (by omega)]
    have := bd.below big r low
    omega

set_option maxHeartbeats 2400000 in
theorem initial (base : 2 ≤ c ∧ c ≤ 5) (hi : i ≤ 2) (ph : allowed c i x = true)
    (start : i = 2 → 3 ≤ c ∨ 10 ≤ x) : Reaches100 c 0 i x := by
  have test := entry base (by omega) ph
  have hk : weight c i x = 0 := by
    unfold weight threshold
    rw [if_pos (show i ≤ 11 by omega)]
    split <;> omega
  rw [hk] at test
  exact directExit zero test

set_option maxHeartbeats 2400000 in
theorem aligned (base : 2 ≤ c ∧ c ≤ 5) (bd : Boundary C K)
    (hk : 18 ≤ K) (hi : i ≤ 11) (early : K < 27 → i ≤ 3) (middle : K < 36 → i ≤ 4)
    (ph : allowed c i x = true) : Reaches100 c C i x := by
  refine lift base bd ?_ (entry base hi ph) ph
  unfold weight
  split <;> first | omega | (split <;> first | omega | (split <;> omega))

end Classification.Decimal.Ascend

namespace Classification.Decimal.Ascend

def roof (v : Nat) := 11*(v/10)+max (if v < 10 then 0 else 7) (2*(v%10))

set_option maxHeartbeats 2400000 in
theorem roofBound {x v : Nat} (le : x ≤ v) (small : v < 100) :
    x+D.s x ≤ roof v := by
  rw [digit (by omega : x < 100)]
  unfold roof sum
  by_cases h : x/10 = v/10 <;> split <;> omega

def scan (K V : Nat) : Nat → Nat → Bool
  | 0,y => decide (y ≤ V)
  | j+1,y =>
    decide (y ≤ V) && scan K V j (max (K-2) (roof y) - (2+dig j))

structure Ceiling (K N V : Nat) (f : Nat → Nat) : Prop where
  bound : ∀ i ≤ N, f i ≤ V
  fall : ∀ i < N, K ≤ f i+4+D.s i
  stay : ∀ i < N, ∀ r ≤ f (i+1), r+D.s r ≤ f i+2+D.s i

set_option maxHeartbeats 2400000 in
theorem scanSound {K N V y : Nat} (small : V < 100) (len : N ≤ 1000)
    (g : scan K V N y = true) : ∃ f, Ceiling K N V f ∧ f N = y := by
  induction N generalizing y with
  | zero =>
    rw [scan] at g
    exact ⟨fun _ => y,⟨fun _ _ => of_decide_eq_true g,by intro;omega,by intro;omega⟩,rfl⟩
  | succ j ih =>
    rw [scan,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨f,h,e⟩ := ih (by omega) g.2
    let F := fun i => if i ≤ j then f i else y
    refine ⟨F,⟨?_,?_,?_⟩,by unfold F;rw [if_neg (by omega)]⟩
    · intro i hi
      unfold F;split
      next a => exact h.bound i a
      exact g.1
    · intro i hi
      rw [show F i = f i by unfold F;rw [if_pos (by omega)]]
      by_cases eq : i = j
      · subst i
        rw [digEq j (by omega)]
        omega
      exact h.fall i (by omega)
    intro i hi r hr
    rw [show F i = f i by unfold F;rw [if_pos (by omega)]]
    by_cases eq : i = j
    · subst i
      rw [show F (j+1) = y by unfold F;rw [if_neg (by omega)]] at hr
      have := roofBound hr (by omega)
      rw [digEq j (by omega)]
      omega
    rw [show F (i+1) = f (i+1) by unfold F;rw [if_pos (by omega)]] at hr
    exact h.stay i (by omega) r hr

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem smallOrders : (∃ f, Ceiling 18 100 21 f) ∧ (∃ f, Ceiling 27 1000 58 f) := by
  obtain ⟨f,h,_⟩ := scanSound (by decide : 21 < 100) (by decide : 100 ≤ 1000)
    (by decide +kernel : scan 18 21 100 0 = true)
  obtain ⟨g,t,_⟩ := scanSound (by decide : 58 < 100) (by decide : 1000 ≤ 1000)
    (by decide +kernel : scan 27 58 1000 0 = true)
  exact ⟨⟨f,h⟩,⟨g,t⟩⟩

inductive PostSteps (K : Nat) : Nat → Nat → Nat → Prop
  | done {i v} (small : v < 100) (drop : roof v+D.s i < K+1) : PostSteps K i v 1
  | step {i v w n} (small : v < 100) (drop : roof v+D.s i ≤ K+1+w)
      (rest : PostSteps K (i+1) w n) : PostSteps K i v (n+1)

set_option maxHeartbeats 2400000 in
private theorem clear18 : PostSteps 18 0 21 3 := by
  refine .step (w:=10) (by decide) ?_ (.step (w:=0) (by decide) ?_ (.done (by decide) ?_))
  all_goals rw [digit (by decide)]; decide

set_option maxHeartbeats 2400000 in
private theorem clear27 : PostSteps 27 0 58 4 := by
  refine .step (w:=43) (by decide) ?_ (.step (w:=24) (by decide) ?_
    (.step (w:=4) (by decide) ?_ (.done (by decide) ?_)))
  all_goals rw [digit (by decide)]; decide

variable {C K c i x y j n m V N : Nat} {f : Nat → Nat}

set_option maxHeartbeats 2400000 in
theorem leftDigits (align : 10^m ∣ C) (pos : 0 < C) (small : x < 10^m) :
    D.s (C-1-x)+D.s x = D.s (C-1) := by
  obtain ⟨q,eq⟩ := align
  have qp : 0 < q := by
    by_cases z : q = 0
    · rw [z,Nat.mul_zero] at eq;omega
    omega
  have b : C = (q-1)*10^m+10^m := by
    rw [← Nat.succ_mul,show (q-1).succ = q by omega,Nat.mul_comm];exact eq
  have g (r : Nat) (hr : r < 10^m) : D.s (C-1-r)+D.s r = D.s (q-1)+9*m := by
    have t : D.s (10^m-1-r)+D.s r = 9*m := D.complement m r hr
    have f : D.s ((q-1)*10^m+(10^m-1-r)) = D.s (q-1)+D.s (10^m-1-r) :=
      D.prefixSum (q-1) m _ (by change _ < 10^m;omega)
    rw [show C-1-r = (q-1)*10^m+(10^m-1-r) by omega,f,Nat.add_assoc,t]
  have e := g 0 (Nat.pow_pos (by decide))
  rw [Nat.sub_zero,D.s_zero,Nat.add_zero] at e
  exact (g x small).trans e.symm

set_option maxHeartbeats 2400000 in
private theorem smallPost {t : Nat} (align : 10^m ∣ C) (pos : 0 < C)
    (bd : D.s (C-1)+1 = D.s C+K) (size : 100 ≤ 10^m) (hc : 2 ≤ c)
    (g : PostSteps K t V n) (time : t+n ≤ 100) (le : x ≤ V) :
    Return C c (t+n) (C+t) (C-1-x) := by
  have room := Nat.le_of_dvd pos align
  have above (r : Nat) (hr : r < 100) : D.s (C+r) = D.s C+D.s r := by
    obtain ⟨q,eq⟩ := align
    rw [eq,Nat.mul_comm]
    have u : D.s (q*10^m+r) = D.s q+D.s r := D.prefixSum q m _ (by change r < 10^m;omega)
    have v : D.s (q*10^m+0) = D.s q+D.s 0 := D.prefixSum q m _ (by change 0 < 10^m;omega)
    rw [Nat.add_zero,D.s_zero,Nat.add_zero] at v
    rw [u,v]
  induction g generalizing x with
  | @done t v small drop =>
    have := roofBound le small
    have := leftDigits align pos (x:=x) (by omega)
    let z := C-1-x+D.s (C-1-x)+c-D.s (C+t)
    have up := above t (by omega)
    refine ⟨C+t+1,z,by omega,by omega,by unfold z;omega,.step ?_ (.refl _ _)⟩
    unfold z;omega
  | @step t v w n small drop rest ih =>
    have low : w < 100 := by cases rest <;> assumption
    have := roofBound le small
    have := leftDigits align pos (x:=x) (by omega)
    let z := C-1-x+D.s (C-1-x)+c-D.s (C+t)
    have up := above t (by omega)
    have eq : z+D.s (C+t) = C-1-x+D.s (C-1-x)+c := by unfold z;omega
    by_cases high : C ≤ z
    · exact ⟨C+t+1,z,by omega,by omega,high,.step eq (.refl _ _)⟩
    obtain ⟨j,y,prog,lim,ok,path⟩ := ih (x:=C-1-z) (by omega) (by omega)
    rw [show C-1-(C-1-z) = z by omega] at path
    exact ⟨j,y,by omega,by omega,ok,.step eq path⟩

set_option maxHeartbeats 2400000 in
theorem waitBelow (hc : 2 ≤ c) (room : V < C) (fit : V < N)
    (left : ∀ r < N, D.s (C-1-r)+D.s r = D.s (C-1))
    (cap : Ceiling K N V f) (post : ∀ r ≤ V, Return C c n C (C-1-r))
    (time : i+j = C) (small : j ≤ N) (le : x ≤ f j) :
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
    rw [show C-1-j = i by omega] at e
    let z := C-1-x+D.s (C-1-x)+c-D.s i
    have eq : z+D.s i = C-1-x+D.s (C-1-x)+c := by unfold z;omega
    by_cases high : C ≤ z
    · exact ⟨i+1,z,by omega,by omega,high,.step eq (.refl _ _)⟩
    obtain ⟨k,y,prog,lim,ok,path⟩ := ih (i:=i+1) (x:=C-1-z) (by omega) (by omega) (by omega)
    rw [show C-1-(C-1-z) = z by omega] at path
    exact ⟨k,y,by omega,lim,ok,.step eq path⟩

set_option maxHeartbeats 2400000 in
theorem fall (hc : 2 ≤ c) (room : V < C) (fit : V < N)
    (left : ∀ r < N, D.s (C-1-r)+D.s r = D.s (C-1))
    (cap : Ceiling K N V f) (post : ∀ r ≤ V, Return C c n C (C-1-r))
    (drop : D.s (C-1)+1 = D.s C+K)
    (time : i+1+j = C) (small : j < N) (high : C ≤ x) (digitBound : D.s C ≤ D.s x) :
    Return C c n i x := by
  have e := left j small
  rw [show C-1-j = i by omega] at e
  have := cap.fall j small
  have := cap.bound j (by omega)
  let z := x+D.s x+c-D.s i
  have eq : z+D.s i = x+D.s x+c := by unfold z;omega
  by_cases ok : C ≤ z
  · exact ⟨i+1,z,by omega,by omega,ok,.step eq (.refl _ _)⟩
  obtain ⟨k,y,prog,lim,top,path⟩ := waitBelow hc room fit left cap post time
    (Nat.le_of_lt small) (x:=C-1-z) (by omega)
  rw [show C-1-(C-1-z) = z by omega] at path
  exact ⟨k,y,by omega,lim,top,.step eq path⟩

set_option maxHeartbeats 2400000 in
theorem smallFall (hc : 2 ≤ c) (order : m = 2 ∨ m = 3)
    (align : 10^m ∣ C) (drop : D.s (C-1)+1 = D.s C+9*m)
    (time : i+1+j = C) (small : j < 10^m) (high : C ≤ x) (digitBound : D.s C ≤ D.s x) :
    Return C c (if m = 2 then 3 else 4) i x := by
  have pos : 0 < C := by omega
  have sz := Nat.le_of_dvd pos align
  rcases order with rfl|rfl
  · obtain ⟨f,g⟩ := smallOrders.1
    change 100 ≤ C at sz
    exact fall hc (by omega : 21 < C) (by decide) (fun _ h => leftDigits align pos h)
      g (fun _ h => smallPost align pos drop (by decide) hc clear18 (by decide) h)
      drop time small high digitBound
  obtain ⟨f,g⟩ := smallOrders.2
  change 1000 ≤ C at sz
  exact fall hc (by omega : 58 < C) (by decide) (fun _ h => leftDigits align pos h)
    g (fun _ h => smallPost align pos drop (by decide) hc clear27 (by decide) h)
    drop time small high digitBound

end Classification.Decimal.Ascend

namespace Classification.Decimal.Ascend
variable {c C i x y E : Nat}

set_option maxHeartbeats 2400000 in
theorem shift {t v : Nat} (ph : allowed c (C+t) (C+v) = true) : allowed c t v = true := by
  have g : (C+t+1+8*(C+v+c))%3 = (t+1+8*(v+c))%3 := by omega
  unfold allowed at *
  rw [g] at ph
  exact ph

def LargeFall (c : Nat) :=
  ∀ {m C i x j : Nat}, 4 ≤ m → 10^m ∣ C → D.s (C-1)+1 = D.s C+9*m →
    i+1+j = C → j < 10^m → C ≤ x → D.s C ≤ D.s x → Return C c 11 i x

def Ready (C i x : Nat) := 100 ∣ C ∧ C ≤ x ∧
  (i ≤ C ∨ ∃ K, Boundary C K ∧ 18 ≤ K ∧ i ≤ C+11 ∧ (K < 27 → i ≤ C+3) ∧ (K < 36 → i ≤ C+4))

set_option maxHeartbeats 2400000 in
theorem waitStep (large : LargeFall c) (hc : 2 ≤ c)
    (align : 100 ∣ C) (early : i < C) (high : C ≤ x) :
    ∃ B j y, B ≤ x ∧ i < j ∧ Path c i x j y ∧ Ready B j y := by
  obtain ⟨m,hm,B,t,dvd,loss,eq,lt,top,dig⟩ := chooseBoundary align early high
  have a : 100 ∣ B := Nat.dvd_trans (Nat.pow_dvd_pow 10 hm) dvd
  have bd := boundary a (by omega) loss
  have wait : Return B c (if m = 2 then 3 else if m = 3 then 4 else 11) i x := by
    by_cases big : 4 ≤ m
    · rw [if_neg (by omega),if_neg (by omega)]
      exact large big dvd loss eq lt top dig
    rw [show (if m = 2 then 3 else if m = 3 then 4 else 11) = (if m = 2 then 3 else 4) by split <;> simp_all; omega]
    exact smallFall hc (by omega) dvd loss eq lt top dig
  obtain ⟨j,y,p,lim,high,path⟩ := wait
  refine ⟨B,j,y,top,p,path,a,high,.inr ⟨9*m,bd,by omega,?_,?_,?_⟩⟩ <;>
    (split at lim <;> first | omega | (split at lim <;> omega))

set_option maxHeartbeats 2400000 in
theorem atBoundary (base : 2 ≤ c ∧ c ≤ 5) (r : Ready C i x) (now : C ≤ i)
    (ph : allowed c i x = true) :
    ∃ j y, j ≤ C+100 ∧ C+100 ≤ y ∧ Path c i x j y := by
  obtain ⟨align,high,time⟩ := r
  let t := i-C
  let v := x-C
  have ti : C+t = i := Nat.add_sub_of_le now
  have vx : C+v = x := Nat.add_sub_of_le high
  have loc : allowed c t v = true := shift (C:=C) (by rw [ti,vx];exact ph)
  have hit : Reaches100 c C t v := by
    rcases time with ontime|⟨K,bd,hk,lim,prompt,mid⟩
    · have bd : ∃ K, Boundary C K := by
        by_cases z : C = 0
        · exact ⟨0,by rw [z];exact zero⟩
        have g := D.nextDigit (C-1)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ C)] at g
        exact ⟨D.s (C-1)+1-D.s C,boundary align (by omega) (by omega)⟩
      obtain ⟨K,b⟩ := bd
      apply lift base b _ (entry base (by omega) loc) loc
      rw [weight,if_pos (by omega)]
      omega
    exact aligned base bd hk (by omega) (by omega) (by omega) loc
  unfold Reaches100 at hit
  rw [ti,vx] at hit
  exact hit

set_option maxHeartbeats 2400000 in
theorem advance (base : 2 ≤ c ∧ c ≤ 5) (large : LargeFall c)
    (align : 100 ∣ E) (small : x < E) (r : Ready C i x) (ph : allowed c i x = true) :
    ∃ B j y, i < j ∧ j ≤ E ∧ Path c i x j y ∧ Ready B j y := by
  have hc := base.1
  have jump {B : Nat} (d : 100 ∣ B) (l : B < E) : B+100 ≤ E := by
    obtain ⟨u,h⟩ := d
    obtain ⟨v,g⟩ := align
    omega
  have wait {B : Nat} (d : 100 ∣ B) (before : i < B) (hit : B ≤ x) :
      ∃ B j y, i < j ∧ j ≤ E ∧ Path c i x j y ∧ Ready B j y := by
    obtain ⟨Y,j,y,lim,p,g,h⟩ := waitStep large hc d before hit
    have := jump h.1 (by omega)
    refine ⟨Y,j,y,p,?_,g,h⟩
    rcases h.2.2 with lt|⟨_,_,_,lt,_⟩ <;> omega
  by_cases early : i < C
  · exact wait r.1 early r.2.1
  have d := Nat.dvd_add r.1 (Nat.dvd_refl 100)
  by_cases ahead : C+100 ≤ x
  · apply wait d _ ahead
    rcases r.2.2 with lt|⟨_,_,_,lt,_⟩ <;> omega
  obtain ⟨j,y,t,high,path⟩ := atBoundary base r (by omega) ph
  have := r.2.1
  exact ⟨C+100,j,y,path.strict (by omega),Nat.le_trans t (jump r.1 (by omega)),path,
    d,high,.inl t⟩

set_option maxHeartbeats 2400000 in
theorem attain {C i x : Nat} (base : 2 ≤ c ∧ c ≤ 5) (large : LargeFall c)
    (align : 100 ∣ E) (time : i ≤ E) (r : Ready C i x) (ph : allowed c i x = true) :
    ∃ j y, j ≤ E ∧ E ≤ y ∧ Path c i x j y := by
  by_cases high : E ≤ x
  · exact ⟨i,x,time,high,.refl _ _⟩
  obtain ⟨B,j,y,prog,lim,p,next⟩ := advance base large align (by omega) r ph
  obtain ⟨k,z,b,g,t⟩ := attain base large align lim next (p.phase ph)
  exact ⟨k,z,b,g,p.trans t⟩
termination_by E-i
decreasing_by omega

set_option maxHeartbeats 2400000 in
theorem lower (base : 2 ≤ c ∧ c ≤ 5) (large : LargeFall c) (align : 100 ∣ E)
    (positive : 0 < E) (hi : i ≤ 2) (ph : allowed c i x = true)
    (start : i = 2 → 3 ≤ c ∨ 10 ≤ x) :
    ∃ j y, j ≤ E ∧ E ≤ y ∧ Path c i x j y := by
  obtain ⟨j,y,t,top,path⟩ := initial base hi ph start
  rw [Nat.zero_add,Nat.zero_add] at path
  have first : Ready 100 j y := ⟨Nat.dvd_refl _,by omega,.inl (by omega)⟩
  have e := Nat.le_of_dvd positive align
  obtain ⟨k,z,b,g,p⟩ := attain base large align (by omega : j ≤ E) first (path.phase ph)
  exact ⟨k,z,b,g,path.trans p⟩

end Classification.Decimal.Ascend

namespace Classification.Decimal.Ascend

def fullRow (q : Nat) := 10*q+dig q+18

def cap (x : Nat) :=
  max (x+dig x) (max (fullRow (x/10-1)) (max (fullRow (x/10-2)) (fullRow (x/10-3))))

def revCheck (H V loss : Nat) : Nat → Nat → Bool
  | 0,y => decide (y ≤ V)
  | i+1,y => decide (y ≤ V) && revCheck H V loss i (max H (cap y-(dig i+loss)))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem words :
    revCheck 100 148 2 1000 148 = true ∧
    revCheck 100 224 1 1000 224 = true ∧
    revCheck 1000 1287 1 1000 1287 = true := by decide +kernel

variable {x v H V L N y : Nat}

set_option maxHeartbeats 2400000 in
theorem capBound (le : x ≤ v) (lim : v < 2000) : x+D.s x ≤ cap v := by
  have h : D.s x = D.s (x/10)+x%10 := D.s_div _
  have k : D.s v = D.s (v/10)+v%10 := D.s_div _
  have full : x+D.s x ≤ fullRow (x/10) := by
    unfold fullRow
    rw [← digEq (x/10) (by omega)]
    omega
  have g : D.s x ≤ 28 := by
    have e : D.s x = D.s (x/1000)+D.s (x%1000) := D.splitDigit x 3
    rw [D.small (x/1000) (by change _ < 10;omega)] at e
    have : D.s (x%1000) ≤ 27 := D.lowDigits 3 _ (by change _ < 1000;omega)
    omega
  unfold cap
  rw [← digEq v (by omega)]
  by_cases small : x+D.s x ≤ v+D.s v
  · exact Nat.le_trans small (Nat.le_max_left _ _)
  have sep : x/10 = v/10-1 ∨ x/10 = v/10-2 ∨ x/10 = v/10-3 := by
    by_cases eq : x/10 = v/10
    · rw [eq] at h;omega
    omega
  rcases sep with e|e|e <;> rw [e] at full <;> omega

set_option maxHeartbeats 2400000 in
theorem revSound (small : V < 2000) (floor : H ≤ y) (len : N ≤ 1000)
    (check : revCheck H V L N y = true) :
    ∃ f : Nat → Nat, f N = y ∧ (∀ i ≤ N, H ≤ f i ∧ f i ≤ V) ∧
      ∀ i < N, ∀ x ≤ f (i+1), x+D.s x ≤ f i+D.s i+L := by
  induction N generalizing y with
  | zero =>
    rw [revCheck] at check
    exact ⟨fun _ => y,rfl,fun _ _ => ⟨floor,of_decide_eq_true check⟩,by intro;omega⟩
  | succ j ih =>
    rw [revCheck,Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨f,e,h,g⟩ := ih (Nat.le_max_left _ _) (by omega) check.2
    let F := fun i => if i ≤ j then f i else y
    refine ⟨F,by unfold F;rw [if_neg (by omega)],?_,?_⟩
    · intro i _
      unfold F;split
      next l => exact h i l
      exact ⟨floor,check.1⟩
    intro i hi x hx
    rw [show F i = f i by unfold F;rw [if_pos (by omega)]]
    by_cases eq : i = j
    · subst i
      rw [show F (j+1) = y by unfold F;rw [if_neg (by omega)]] at hx
      have := capBound hx (by omega)
      rw [digEq j (by omega)]
      omega
    rw [show F (i+1) = f (i+1) by unfold F;rw [if_pos (by omega)]] at hx
    exact g i (by omega) x hx

set_option maxHeartbeats 2400000 in
theorem cyclic (small : V < 2000) (floor : H ≤ V)
    (check : revCheck H V L 1000 V = true) : D.Rev (-(L:Int)) H V false := by
  obtain ⟨f,e,h,g⟩ := revSound small floor (Nat.le_refl _) check
  intro c hc
  refine ⟨fun i => f (i%1000),?_⟩
  intro i
  have li : i%1000 < 1000 := by omega
  refine ⟨(h _ (Nat.le_of_lt li)).1,(h _ (Nat.le_of_lt li)).2,?_⟩
  intro x hx _
  have upper : x ≤ f (i%1000+1) := by
    by_cases last : i%1000+1 = 1000
    · rw [last,e];exact Nat.le_trans hx (h ((i+1)%1000) (by omega)).2
    rw [show i%1000+1 = (i+1)%1000 by omega];exact hx
  have t := g _ li x upper
  have digitEq : D.s i = D.s (i/1000)+D.s (i%1000) := D.splitDigit i 3
  change ((x+D.s x:Nat):Int)+c ≤ (f (i%1000):Int)+D.s i
  omega

set_option maxHeartbeats 2400000 in
theorem low : D.Rev (-2) 100 148 false :=
  cyclic (by decide) (by decide) words.1

set_option maxHeartbeats 2400000 in
theorem medium : D.Rev (-1) 100 224 false :=
  cyclic (by decide) (by decide) words.2.1

set_option maxHeartbeats 2400000 in
theorem upper : D.Rev (-1) 1000 1287 false :=
  cyclic (by decide) (by decide) words.2.2

end Classification.Decimal.Ascend

namespace Classification.Decimal.Ascend

set_option maxHeartbeats 2400000 in
private theorem carryWeight (p : Nat) (hp : 12 ≤ p) :
    D.Rev (-1) (9*p) (10^(p-2)) false := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases small : p ≤ 111
    · have : 10000 ≤ 10^(p-2) := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 4 ≤ p-2)
      exact D.revMono upper (by omega) (by omega) (by omega)
    let t := p/8
    have ht : 12 ≤ t := by unfold t;omega
    have sizes : t < p ∧ 4*t < p-2 ∧ p < 8*(t+1) := by unfold t;omega
    have start : 9*p ≤ 10^t := by
      have g : 300*t+600 < 10^t := Reverse.growth D t (by omega)
      omega
    have base : D.Rev (-1) (9*t) (10^t) false :=
      D.revMono (ih t sizes.1 ht) (by omega) (by omega) (D.pow_mono (by omega : t-2 ≤ t))
    have raised : D.Rev 0 (9*t) (10^(4*t)) false :=
      D.boostFour (u:=t) (c:=0) (by omega) (by decide) base
    have pivot : D.Rev (-1) (9*p) (10^t+10^(4*t)) false :=
      D.powPivot (C:=-1) (L:=9*t) t (by change 9*p ≤ 10^t+9*t;omega)
        (by change ((9*t:Nat):Int)+(-1) ≤ (9*t:Nat);omega) raised
    have d : 2*10^(4*t) < 10^(p-2) := D.double sizes.2.1
    have u : 10^t ≤ 10^(4*t) := D.pow_mono (by omega : t ≤ 4*t)
    exact D.revMono pivot (by omega) (by omega) (by omega)

set_option maxHeartbeats 2400000 in
theorem longCeiling (K : Nat) (big : 1000 ≤ K) :
    ∃ p V, D.Rev (-2) K V false ∧ V < 2*10^p ∧ V+11*(9*p+10) < 11*K := by
  obtain ⟨q,lo,hi⟩ := D.ilog K (by omega)
  change 10^q ≤ K at lo
  change K < 10^(q+1) at hi
  let p := q+1
  have hp : 4 ≤ p := by
    by_cases small : q ≤ 2
    · have : 10^(q+1) ≤ 1000 := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : q+1 ≤ 3)
      omega
    unfold p;omega
  have lower : 10^(p-1) ≤ K := lo
  have top : 10^p ≤ 10*K := by
    unfold p
    rw [Nat.pow_succ]
    omega
  have extra : ∃ W, D.Rev (-1) (9*p) W false ∧ W+11*(9*p+10) < K := by
    by_cases small : p ≤ 11
    · refine ⟨224,D.revMono medium (by omega) (by omega) (by omega),?_⟩
      by_cases b : p = 4
      · omega
      have : 10000 ≤ 10^(p-1) := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 4 ≤ p-1)
      omega
    refine ⟨_,carryWeight p (by omega),?_⟩
    have g : 300*(p-2)+600 < 10^(p-2) := Reverse.growth D _ (by omega)
    rw [show p-1 = p-2+1 by omega,Nat.pow_succ] at lower
    omega
  obtain ⟨W,rev,lim⟩ := extra
  change K < 10^p at hi
  refine ⟨p,10^p+W,?_,by omega,by omega⟩
  apply D.powPivot (C:=-2) (L:=9*p) p
  · change K ≤ 10^p+9*p;omega
  · change ((9*p:Nat):Int)+(-2) ≤ (9*p:Nat);omega
  exact rev

end Classification.Decimal.Ascend

namespace Classification.Decimal.Ascend

variable {C K c i x j n m V r lo hi : Nat}

set_option maxHeartbeats 2400000 in
theorem ceilingOfRev (N : Nat) (g : D.Rev (-2) K V false) :
    ∃ f, Ceiling K N V f := by
  obtain ⟨f,b⟩ := g (-2) (by decide)
  refine ⟨f,⟨fun t _ => (b t).2.1,fun t _ => ?_,?_⟩⟩
  · have := (b t).1;omega
  intro t _ y hy
  have := (b t).2.2 y hy (by intro;contradiction)
  unfold ZeroCycle.Short.Radix.F at this
  omega

set_option maxHeartbeats 2400000 in
theorem fallFromRev (hc : 2 ≤ c)
    (align : 10^m ∣ C) (drop : D.s (C-1)+1 = D.s C+9*m)
    (time : i+1+j = C) (small : j < 10^m) (high : C ≤ x) (digitBound : D.s C ≤ D.s x)
    (lim : V < 10^m) (rev : D.Rev (-2) (9*m) V false)
    (post : ∀ r ≤ V, Return C c 11 C (C-1-r)) : Return C c 11 i x := by
  have pos : 0 < C := by omega
  have sz := Nat.le_of_dvd pos align
  obtain ⟨f,g⟩ := ceilingOfRev (10^m) rev
  exact fall hc (by omega) lim (fun _ h => leftDigits align pos h) g post drop time small high digitBound

variable {p E : Nat}

set_option maxHeartbeats 2400000 in
theorem shortSum (le : x < 2*10^p) : D.s x ≤ 9*p+1 := by
  have t : x/10^p < 2 := (Nat.div_lt_iff_lt_mul (by exact D.pow_pos p : 0 < 10^p)).mpr le
  have g : D.s x = D.s (x/10^p)+D.s (x%10^p) := D.splitDigit x p
  have u : D.s (x%10^p) ≤ 9*p := D.lowDigits _ _ (Nat.mod_lt _ (D.pow_pos p))
  rw [D.small (x/10^p) (by change x/10^p < 10;omega)] at g
  omega

private def cost : Nat → Nat
  | 0 => 0
  | n+1 => cost n+dig n

set_option maxHeartbeats 2400000 in
theorem elevenSteps (hc : 2 ≤ c) (order : 4 ≤ m)
    (align : 10^m ∣ C) (pos : 0 < C) (drop : D.s (C-1)+1 = D.s C+9*m)
    (lim : V < 10^m) (length : V < 2*10^p) (enough : 9*p+10 ≤ 9*m)
    (budget : V+46 < 11*(9*m-9*p)) (le : x ≤ V) : Return C c 11 C (C-1-x) := by
  have sz := Nat.le_of_dvd pos align
  have bd := boundary (Nat.dvd_trans (Nat.pow_dvd_pow 10 (by omega : 2 ≤ m)) align) pos drop
  let gain := 9*m-9*p
  have delta : 9*p+gain = 9*m ∧ 10 ≤ gain := by unfold gain;omega
  suffices g : ∀ n t r : Nat, t+n = 11 → r ≤ V → r+46 < cost t+n*gain →
      Return C c 11 (C+t) (C-1-r) from g 11 0 x rfl le (by rw [cost];unfold gain;omega)
  intro n
  induction n with
  | zero =>
    intro t r eq _ lt
    rw [show t = 11 by omega,Nat.zero_mul,show cost 11 = 46 by decide] at lt;omega
  | succ n ih =>
    intro t r eq small left
    rw [Nat.succ_mul] at left
    have h := shortSum (p:=p) (x:=r) (by omega)
    have d := leftDigits align pos (by omega : r < 10^m)
    have b := bd.above t (by omega)
    have low : D.s t ≤ 9 := D.lowInclusive (u:=1) (by decide) (by change t ≤ 10;omega)
    let y := C-1-r+D.s (C-1-r)+c-D.s (C+t)
    have step : y+D.s (C+t) = C-1-r+D.s (C-1-r)+c := by unfold y;omega
    by_cases top : C ≤ y
    · exact ⟨C+t+1,y,by omega,by omega,top,.step step (.refl _ _)⟩
    have dec : C-1-y+gain ≤ r+D.s t := by omega
    obtain ⟨j,z,prog,time,up,path⟩ := ih (t+1) (C-1-y) (by omega) (by omega)
      (by rw [cost,← digEq t (by omega)];omega)
    rw [show C-1-(C-1-y) = y by omega] at path
    exact ⟨j,z,by omega,time,up,.step step path⟩

set_option maxHeartbeats 2400000 in
theorem profile (hm : 4 ≤ m) :
    ∃ p V, D.Rev (-2) (9*m) V false ∧ V < 10^m ∧ V < 2*10^p ∧
      9*p+10 ≤ 9*m ∧ V+46 < 11*(9*m-9*p) := by
  have big : 10000 ≤ 10^m := D.pow_mono hm
  by_cases sm : m ≤ 11
  · exact ⟨2,148,D.revMono low (by omega) (by omega) (by omega),
      by omega,by decide,by omega,by omega⟩
  by_cases mid : m ≤ 22
  · have rev : D.Rev (-2) (9*m) (10^2+224) false := by
      apply D.powPivot (C:=-2) (L:=100) 2
      · change 9*m ≤ 10^2+100;omega
      · decide
      exact medium
    exact ⟨3,324,rev,by omega,by decide,by omega,by omega⟩
  by_cases high : 9*m ≤ 1000
  · exact ⟨3,1287,D.revMono upper (by omega) (by omega) (by omega),
      by omega,by decide,by omega,by omega⟩
  obtain ⟨p,V,rev,lim,budget⟩ := longCeiling (9*m) (by omega)
  have : 300*m+600 < 10^m := Reverse.growth D _ (by omega)
  exact ⟨p,V,rev,by omega,lim,by omega,by omega⟩

set_option maxHeartbeats 2400000 in
theorem largeFall (hc : 2 ≤ c) : LargeFall c := by
  intro m C i x j order align drop time small high digitBound
  obtain ⟨p,V,rev,room,lim,enough,budget⟩ := profile order
  exact fallFromRev hc align drop time small high digitBound room rev
    (fun _ le => elevenSteps hc order align (by omega) drop room lim enough budget le)

set_option maxHeartbeats 2400000 in
theorem alignedLower (base : 2 ≤ c ∧ c ≤ 5) (align : 100 ∣ E) (positive : 0 < E)
    (hi : i ≤ 2) (ph : allowed c i x = true) (start : i = 2 → 3 ≤ c ∨ 10 ≤ x) :
    ∃ j y, j ≤ E ∧ E ≤ y ∧ Path c i x j y :=
  lower base (largeFall base.1) align positive hi ph start

set_option maxHeartbeats 2400000 in
theorem fromReady (base : 2 ≤ c ∧ c ≤ 5) (align : 100 ∣ E) (time : i ≤ E)
    (r : Ready C i x) (ph : allowed c i x = true) :
    ∃ j y, j ≤ E ∧ E ≤ y ∧ Path c i x j y :=
  attain base (largeFall base.1) align time r ph

end Classification.Decimal.Ascend

namespace Classification.Decimal.Ascend

variable {h i x j y C c : Nat}

def Upper (h i x : Nat) := ∀ j y, Path 2 i x j y → j ≤ 10^h-10000 →
  y < 10^h ∧ (j = 10^h-10000 → y ≤ 10^h-10000+44)

set_option maxHeartbeats 2400000 in
theorem retained (room : 20000 ≤ 10^h) (target : C = 10^h-10000)
    (up : Upper h i x) (p : Path 2 i x j y) (time : j ≤ C) (start : C ≤ y) :
    ∃ z, Path 2 i x C z ∧ C ≤ z+225 ∧ z ≤ C+44 := by
  obtain ⟨f,g⟩ := medium (-1) (by decide)
  have size : 10000 ≤ C := by omega
  have above {k v : Nat} (hk : k < 10^h) (fit : v < 10^h)
      (low : C ≤ v+1+f (10^h-k)) :
      ∃ w, w+D.s k = v+D.s v+2 ∧ C ≤ w+1+f (10^h-(k+1)) := by
    let n := 10^h-(k+1)
    have clock : D.s k+D.s n = 9*h := by
      have t : D.s (10^h-1-n)+D.s n = 9*h :=
        D.complement h n (by change n < 10^h;unfold n;omega)
      rw [show 10^h-1-n = k by unfold n;omega] at t
      exact t
    rw [show 10^h-k = n+1 by unfold n;omega] at low
    have := (g n).1
    have := (g n).2.1
    have := (g (n+1)).2.1
    suffices C+D.s k ≤ v+D.s v+2+1+f n by
      exact ⟨v+D.s v+2-D.s k,by omega,by change C ≤ _+1+f n;omega⟩
    by_cases top : C ≤ v
    · have d : D.s v+D.s (10^h-1-v) = 9*h := by
        have w : D.s (10^h-1-(10^h-1-v))+D.s (10^h-1-v) = 9*h :=
          D.complement h _ (by change _ < 10^h;omega)
        rw [show 10^h-1-(10^h-1-v) = v by omega] at w
        exact w
      have : D.s (10^h-1-v) ≤ 36 := D.lowDigits 4 _ (by change _ < 10000;omega)
      omega
    let r := C-1-v
    have le : r ≤ f (n+1) := by unfold r;omega
    have b := (g n).2.2 r le (by intro;contradiction)
    unfold ZeroCycle.Short.Radix.F at b
    have d : 9*h ≤ D.s v+D.s r+1 := by
      let q := 10^h-C
      have lim : q = 10000 := by unfold q;omega
      have t : D.s (10^h-1-(q+r))+D.s (q+r) = 9*h :=
        D.complement h _ (by change q+r < 10^h;unfold r q;omega)
      rw [show 10^h-1-(q+r) = v by unfold r q;omega] at t
      have digit : D.s q ≤ 1 := by
        rw [lim,show D.s 10000 = 1 from D.powSum 4]
      have := D.subadd q r
      omega
    unfold r at *;omega
  suffices run : ∀ n k v, k+n = C → Path 2 i x k v → C ≤ v+1+f (10^h-k) →
      ∃ z, Path 2 i x C z ∧ C ≤ z+225 ∧ z ≤ C+44 from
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

namespace Classification.Decimal
open Ascend
variable {s : Scale} {h i x j y u M : Nat}

set_option maxHeartbeats 2400000 in
theorem along (fit : 9*h+2 ≤ 10^h) (up : Upper h i x)
    (path : Path 2 i x j y) (time : j ≤ 10^h-10000)
    (hit : D.Reaches (Clock.drift D h 2) u (Clock.pos D h i x)) :
    D.Reaches (Clock.drift D h 2) u (Clock.pos D h j y) := by
  induction path with
  | refl => exact hit
  | @step k v z t w eq rest ih =>
    have lt := rest.order
    have small := (up k v (.refl _ _) (by omega)).1
    have good : Clock.Valid D h v := by
      change -((10^h:Nat):Int) ≤ _ ∧ _ < ((10^h:Nat):Int);omega
    apply ih (fun a b p => up a b (.step eq p)) time
    refine D.reachTrans hit ⟨1,?_⟩
    change D.T _ _ = _
    rw [Clock.step D fit good,Clock.trial,if_pos (by omega),Int.toNat_natCast]
    congr 1;omega

set_option maxHeartbeats 2400000 in
theorem marksOfUpper (hh : 40 ≤ s.h) (entry : Entry s 0 u)
    (hi : i ≤ 2) (start : i = 2 → 10 ≤ x) (tag : allowed 2 i x = true)
    (hit : D.Reaches (Clock.drift D s.h 2) u (Clock.pos D s.h i x))
    (up : Upper s.h i x) : Marks s u := by
  let I := 10^s.h-10000
  have big : 100000 ≤ 10^s.h := D.pow_mono (by omega : 5 ≤ s.h)
  have align : 100 ∣ I := Nat.dvd_sub (Nat.pow_dvd_pow 10 (by omega : 2 ≤ s.h)) (by decide)
  have pos : 0 < I := by unfold I;omega
  obtain ⟨j,y,t,top,path⟩ := alignedLower (by decide : 2 ≤ 2 ∧ 2 ≤ 5) align pos hi tag
    (fun e => .inr (start e))
  obtain ⟨z,q,lo,lim⟩ := retained (by omega) (show I = 10^s.h-10000 from rfl) up path t top
  have last := along s.large up q (Nat.le_refl I) hit
  let v := z+10000-I
  apply Window.fromWindow (s:=s) (u:=u) (x:=v) (by unfold v;omega) (by unfold v;omega) entry.2.1
  have e : 10^s.h-20000+v = z := by unfold v I at *;omega
  rw [Window.point,e,Nat.add_zero]
  exact last

def UpperBound (h M : Nat) := ∀ i x, Early M i x → allowed 2 i x = true → Upper h i x

set_option maxHeartbeats 2400000 in
theorem fromNear (hh : 40 ≤ s.h) (wide : 2*(9*s.h) ≤ M) (fit : M < 10^s.h)
    (bound : UpperBound s.h M) (entry : Entry s 0 u) (near : Near s.h M u) : Marks s u := by
  obtain ⟨i,x,g,hit⟩ := prepare hh wide fit entry.1 near
  have tag := preparedLabel entry (Nat.lt_of_le_of_lt g.2.2 fit) hit
  exact marksOfUpper hh entry g.1 g.2.1 tag hit (bound i x g tag)

def Earlier (s : Scale) (M : Nat) :=
  ∀ u v w z, Entry s 3 u → Transfer s 2 u v → Transfer s 1 v w →
    Transfer s 0 w z → Near s.h M z

end Classification.Decimal

namespace Classification.Decimal.Envelope

variable {h G i n x : Nat}

set_option maxHeartbeats 2400000 in
theorem rightWeight {h k B : Nat} (low : 10^h ≤ B+10^k) (high : B < 10^h) :
    9*h ≤ D.s B+9*k := by
  have g : D.s (10^h-1-B)+D.s B = 9*h := D.complement h B high
  have : D.s (10^h-1-B) ≤ 9*k := D.lowDigits k _ (by change _ < 10^k;omega)
  omega

set_option maxHeartbeats 2400000 in
theorem crossing {h k Q : Nat}
    (low : 10^h ≤ Q*10^k+10^(k+1)) (high : Q*10^k < 10^h)
    {z : Nat} (hz : z < Q*10^k) : z+D.s z+2 ≤ Q*10^k+(9*k+10)+D.s Q := by
  have s := rightWeight low high
  have d : D.s (Q*10^k+0) = D.s Q+D.s 0 := D.prefixSum Q k 0 (D.pow_pos _)
  rw [Nat.add_zero,D.s_zero,Nat.add_zero] at d
  have : D.s z ≤ 9*h := D.lowDigits h z (by change _ < 10^h;omega)
  omega

set_option maxHeartbeats 2400000 in
theorem highWord (word : Bound 2 0 10000 240 19999 10000) (align : 10000 ∣ G)
    (low : 10^h ≤ G+10^8) (high : G < 10^h) :
    Block 2 0 G 10000 G 240 19999 10000 := by
  obtain ⟨q,e⟩ := align
  have g : D.s (q*10000+0) = D.s q+D.s 0 := D.prefixSum q 4 0 (by decide)
  rw [Nat.add_zero,D.s_zero,Nat.add_zero,Nat.mul_comm q,e.symm] at g
  have b := rightWeight low high
  have eq : G = q*10^4 := by change G = q*10000;omega
  rw [eq]
  apply translate (c':=2) (d':=0) _ _ word
  · rw [← eq,g];omega
  intro z hz
  rw [← eq] at hz ⊢
  have : D.s z ≤ 9*h := D.lowDigits h z (by change _ < 10^h;omega)
  omega

set_option maxHeartbeats 2400000 in
theorem highStrip (word : Bound 2 0 10000 240 19999 10000) (align : 10000 ∣ G)
    (low : 10^h ≤ G+10^8) (high : G+n*10000 < 10^h) :
    Block 2 0 G ((n+1)*10000) G 240 (n*10000+19999) (n*10000+10000) := by
  apply concat (R:=10000) (by decide)
  intro t ht
  apply highWord (h:=h) word
  · exact Nat.dvd_add align (Nat.dvd_mul_left _ _)
  · omega
  exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_refl G) (Nat.mul_le_mul_right 10000 ht)) high

def PrefixBound (h i x : Nat) :=
  ∀ ⦃j y⦄, Track 2 0 i x j y → j ≤ 10^h-10^8 → y < 10^h ∧ (j = 10^h-10^8 → y ≤ 10^h-10^8+240)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem endgame (word : Bound 2 0 10000 240 19999 10000) (hh : 9 ≤ h) (start : i ≤ 2)
    (initial : Tagged 2 0 i x) (b : PrefixBound h i x) : Ascend.Upper h i x := by
  have big : 10^9 ≤ 10^h := Nat.pow_le_pow_right (by decide : 0 < 10) hh
  let G := 10^h-10^8
  have align : 10000 ∣ G := Nat.dvd_sub
    (Nat.pow_dvd_pow 10 (by omega : 4 ≤ h)) (by decide : 10000 ∣ 10^8)
  intro j y path time
  have p := fromPath path
  by_cases early : j ≤ G
  · refine ⟨(b p early).1, fun e => ?_⟩
    clear align; unfold G at early; omega
  have lo : 10^h ≤ G+10^8 := by unfold G;omega
  obtain ⟨z,t,v⟩ := p.cutAt (by unfold G;omega : i ≤ G) (by omega)
  have sz := (b t (Nat.le_refl _)).2 rfl
  have tag : Tagged 2 0 G z := t.tagged initial
  have last := highStrip (n:=9998) word align lo (by unfold G;omega)
    (Nat.le_refl _) (by unfold G;omega) sz tag v
  refine ⟨by unfold G at *;omega,fun e => ?_⟩
  have := last.2 (by unfold G;omega)
  unfold G at *;omega

end Classification.Decimal.Envelope

namespace Classification.Decimal.Envelope

def prior (z : Nat) := z-9*((z%1000)/9+1)
def score (z : Nat) := max (z+dig z) (prior z+dig (prior z))

def cut (v c i q : Nat) := v-(v+c+q+8*(i+1))%9
def boundStep (c H i q y : Nat) := score (cut (max H y) c i q)+c-dig i

noncomputable def run (c H V W : Nat) : Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Bool)
    (fun _ _ y => Nat.ble y W)
    (fun _ rest i q y => Nat.ble y V &&
      rest (Nat.succ i) (Nat.mod (Nat.mul 2 q) 9) (boundStep c H i q y))

theorem runZero (c H V W i q y : Nat) : run c H V W 0 i q y = Nat.ble y W := rfl

theorem runStep (c H V W n i q y : Nat) : run c H V W (n+1) i q y =
    (Nat.ble y V && run c H V W n (i+1) (2*q%9) (boundStep c H i q y)) := rfl

noncomputable def test (c H V W : Nat) : Bool :=
  [1,2,4,5,7,8].all fun q => run c H V W 10000 0 q H

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem slow1 : run 1 240 1322 232 10000 0 1 240 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem slow2 : run 1 240 1322 232 10000 0 2 240 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem slow4 : run 1 240 1322 232 10000 0 4 240 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem slow5 : run 1 240 1322 232 10000 0 5 240 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem slow7 : run 1 240 1322 232 10000 0 7 240 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem slow8 : run 1 240 1322 232 10000 0 8 240 = true := by decide +kernel

set_option maxHeartbeats 2400000 in
theorem slow : test 1 240 1322 232 = true := by
  simp only [test,List.all_cons,List.all_nil,slow1,slow2,slow4,slow5,slow7,slow8,Bool.and_true]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem fast1 : run 2 240 19999 10000 10000 0 1 240 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem fast2 : run 2 240 19999 10000 10000 0 2 240 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem fast4 : run 2 240 19999 10000 10000 0 4 240 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem fast5 : run 2 240 19999 10000 10000 0 5 240 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem fast7 : run 2 240 19999 10000 10000 0 7 240 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem fast8 : run 2 240 19999 10000 10000 0 8 240 = true := by decide +kernel

set_option maxHeartbeats 2400000 in
theorem fast : test 2 240 19999 10000 = true := by
  simp only [test,List.all_cons,List.all_nil,fast1,fast2,fast4,fast5,fast7,fast8,Bool.and_true]

end Classification.Decimal.Envelope

namespace Classification.Decimal.Envelope

variable {x y z i v q c H d j k : Nat}

set_option maxHeartbeats 2400000 in
theorem sameBlock (le : x ≤ z) (same : x%9 = z%9) (hi : x/1000 = z/1000) :
    x+D.s x ≤ z+D.s z := by
  have ph : D.EqD (x%1000:Nat) (z%1000:Nat) := by
    refine ⟨((x/9:Nat):Int)-((z/9:Nat):Int),?_⟩
    change ((_ : Nat):Int) = _+9*_
    omega
  have localBound : x%1000+D.s (x%1000) ≤ z%1000+D.s (z%1000) :=
    D.monotone ph (by omega) (by change _ < 1000;omega)
  have eq (w : Nat) : D.s w = D.s (w/1000)+D.s (w%1000) := D.splitDigit w 3
  rw [eq x,eq z,hi]
  omega

set_option maxHeartbeats 2400000 in
theorem dominates (le : x ≤ z) (same : x%9 = z%9) (small : z < 20000) :
    x+D.s x ≤ score z := by
  have low : prior z ≤ z := Nat.sub_le _ _
  rw [score,← digEq z (by omega),← digEq (prior z) (by omega)]
  by_cases h : x/1000 = z/1000
  · exact Nat.le_trans (sameBlock le same h) (Nat.le_max_left _ _)
  by_cases t : x/1000+1 = z/1000
  · apply Nat.le_trans _ (Nat.le_max_right _ _)
    have prev : prior z = 1000*(z/1000)-9+(z%1000)%9 := by unfold prior;omega
    have endBlock : x/1000 = prior z/1000 := by rw [prev];omega
    have label : z%9 = prior z%9 := by unfold prior;omega
    exact sameBlock (by rw [prev];omega) (same.trans label) endBlock
  have := (show D.s x ≤ 45 from D.lowDigits 5 _ (by change _ < 100000;omega))
  omega

set_option maxHeartbeats 2400000 in
theorem boundStepSpec (small : max H v < 20000) (le : x ≤ max H v) (hi : i < 10000)
    (ph : phase c 0 i x = q) (step : y+D.s i ≤ x+D.s x+c) :
    y ≤ boundStep c H i q v := by
  let z := cut (max H v) c i q
  have h : z ≤ max H v := Nat.sub_le _ _
  have exactCut : x ≤ z ∧ x%9 = z%9 := by
    unfold z cut
    unfold phase at ph
    omega
  have up := dominates exactCut.1 exactCut.2 (by omega)
  unfold boundStep
  rw [← digEq i (by omega)]
  unfold z at up
  omega

set_option maxHeartbeats 2400000 in
theorem shiftPhase (le : d%9 ≤ x) :
    phase c (k+d) i x = phase c k i (x-d%9) := by
  unfold phase;omega

set_option maxHeartbeats 2400000 in
theorem shiftPath (hc : c ≤ 1) (p : Track c (k+d) i x j y) (last : d%9 ≤ y) :
    d%9 ≤ x ∧ Track c k i (x-d%9) j (y-d%9) := by
  induction p with
  | start => exact ⟨last,.start⟩
  | @step t v w prev le e ih =>
    have below : d%9 ≤ d := Nat.mod_le _ _
    have input : d%9 ≤ v := by have := D.s_self v;omega
    have digits := D.addSmall (v-d%9) (d%9)
    rw [Nat.sub_add_cancel input] at digits
    obtain ⟨bound,path⟩ := ih input
    rw [shiftPhase last,shiftPhase input] at e
    exact ⟨bound,.step path (by omega) e⟩

variable {V W : Nat}

set_option maxHeartbeats 2400000 in
theorem suffix (checked : test c H V W = true)
    (tag : q%3 ≠ 0) (lim : q < 9) (time : i ≤ 10000) :
    ∃ b, run c H V W (10000-i) i q b = true := by
  induction i generalizing q with
  | zero =>
    rw [test,List.all_eq_true] at checked
    refine ⟨H,checked q ?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  | succ i ih =>
    let prev := 5*q%9
    have e : 2*prev%9 = q := by unfold prev;omega
    obtain ⟨b,g⟩ := ih (q:=prev) (by unfold prev;omega) (by unfold prev;omega) (by omega)
    rw [show 10000-i = 10000-(i+1)+1 by omega,runStep,Bool.and_eq_true,e] at g
    exact ⟨_,g.2⟩

set_option maxHeartbeats 2400000 in
theorem follow (checked : test c H V W = true) (hV : H ≤ V) (lim : V < 20000)
    (time : j ≤ 10000) (hx : x ≤ H) (tag : Tagged c 0 i x)
    (path : Track c 0 i x j y) :
    ∃ b, run c H V W (10000-j) j (phase c 0 j y) b = true ∧
      y ≤ max H b ∧ (i < j → y ≤ b) := by
  induction path with
  | start =>
    obtain ⟨b,g⟩ := suffix checked tag (Nat.mod_lt _ (by decide)) time
    exact ⟨b,g,by omega,by omega⟩
  | @step k v w _ le upd ih =>
    obtain ⟨b,g,t,_⟩ := ih (by omega)
    rw [show 10000-k = 10000-(k+1)+1 by omega,runStep,Bool.and_eq_true,Nat.ble_eq] at g
    have top := boundStepSpec (H:=H) (v:=b) (by omega) t
      (by omega : k < 10000) (q:=phase c 0 k v) rfl (y:=w) le
    rw [upd]
    exact ⟨_,g.2,Nat.le_trans top (Nat.le_max_right _ _),fun _ => top⟩

set_option maxHeartbeats 2400000 in
theorem sound (checked : test c H V W = true) (hV : H ≤ V) (wV : W ≤ V) (lim : V < 20000)
    (time : j ≤ 10000) (hx : x ≤ H) (tag : Tagged c 0 i x)
    (path : Track c 0 i x j y) :
    y ≤ V ∧ (j = 10000 → i < j → y ≤ W) := by
  obtain ⟨b,g,top,last⟩ := follow checked hV lim time hx tag path
  by_cases e : j = 10000
  · rw [show 10000-j = 0 by omega,runZero,Nat.ble_eq] at g
    exact ⟨by omega,fun _ u => Nat.le_trans (last u) g⟩
  rw [show 10000-j = 10000-(j+1)+1 by omega,runStep,Bool.and_eq_true,Nat.ble_eq] at g
  exact ⟨by omega,by omega⟩

set_option maxHeartbeats 2400000 in
theorem terminal : Bound 2 0 10000 240 19999 10000 := by
  intro i j x y time hx tag path
  have b := sound fast (by decide) (by decide) (by decide) time hx tag path
  refine ⟨b.1,?_⟩
  intro e
  by_cases u : i < j
  · exact b.2 e u
  have := path.time
  rw [path.same (by omega)];omega

set_option maxHeartbeats 2400000 in
theorem weak (d : Nat) : Bound 1 d 10000 240 1330 240 := by
  intro i j x y time hx tag path
  by_cases small : y < d%9
  · omega
  have h := path.time
  by_cases same : i = j
  · rw [path.same same.symm];omega
  rw [← Nat.zero_add d] at path tag
  obtain ⟨le,p⟩ := shiftPath (by omega) path (by omega)
  unfold Tagged at tag
  rw [shiftPhase le] at tag
  have b := sound slow (by decide) (by decide) (by decide) time (by omega) tag p
  exact ⟨by omega,fun e => by have := b.2 e (by omega);omega⟩

end Classification.Decimal.Envelope

namespace Classification.Decimal.Envelope

variable {k i x : Nat}

def margin (k : Nat) := if k = 8 then 240 else 10^(k-4)

set_option maxHeartbeats 2400000 in
theorem prefixCost {t : Nat} (lo : 101 ≤ t) (hi : t < 1000) : 2 ≤ D.s t := by
  have e : D.s t = D.s (t/100)+D.s (t%100) := D.splitDigit t 2
  rw [D.small (t/100) (by change _ < 10;omega)] at e
  by_cases h : t/100 = 1
  · have := D.s_pos (t%100) (by omega);omega
  omega

set_option maxHeartbeats 2400000 in
theorem obtainFloor (hk : 8 ≤ k) :
    ∃ W V, 9*k ≤ W ∧ W ≤ margin k ∧ V < 10^k ∧
      ∀ d, Bound 1 d (10^(k-3)) W V W := by
  by_cases small : k ≤ 26
  · have : 10000 ≤ 10^(k-4) := D.pow_mono (by omega : 4 ≤ k-4)
    have : 10000 ≤ 10^k := D.pow_mono (by omega : 4 ≤ k)
    refine ⟨240,1330,by omega,by unfold margin;split <;> omega,by omega,?_⟩
    exact fun d => extendPower (by omega : 4 ≤ k-3) weak
  let u := (k-13)/2
  have h : 3 ≤ u ∧ 2*u+10 ≤ k-3 ∧ k ≤ 2*u+14 := by unfold u;omega
  have : 300*u+600 < 10^u := Reverse.growth D u (by unfold u;omega)
  refine ⟨10^u,2*10^(u+4),by omega,?_,D.double (by omega : u+4 < k),
    longFloor weak h.1 h.2.1⟩
  rw [margin,if_neg (by omega)]
  exact D.pow_mono (by omega : u ≤ k-4)

set_option maxHeartbeats 2400000 in
theorem upperWord (data : Cell.DataOK) (hk : 8 ≤ k) :
    Bound 2 0 (10^k) (10^(k-3)) (2*10^k-1) (10^k+margin k) := by
  obtain ⟨W,V,base,ret,lim,b⟩ := obtainFloor hk
  let L := 10^(k-3)
  have wide : 10^k = 1000*L := by
    unfold L
    rw [show (1000:Nat) = 10^3 by decide,← Nat.pow_add,Nat.add_sub_of_le (by omega : 3 ≤ k)]
  have pos : 0 < L := D.pow_pos _
  have family (t : Nat) (ht : t ≤ 898) :
      Block 2 0 (101*L+t*L) L (10^k+t*0) W V W := by
    rw [Nat.mul_zero,Nat.add_zero,← Nat.add_mul]
    have ch := prefixCost (by omega : 101 ≤ 101+t) (by omega)
    apply translate (n:=k-3) (c':=1) (d':=D.s (101+t)-2) _ _ (b _)
    · rw [show D.s (10^k) = 1 from D.powSum k];omega
    intro z hz
    have : D.s z ≤ 9*k := D.lowDigits _ _ hz
    omega
  have r := concat (R:=0) (by omega) family
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at r
  have wait : Delay 2 0 L (10^k) (101*L) := Cell.delay data hk (by decide)
  intro i j x y time low tag path
  have last {t z : Nat} (late : 101*L ≤ t) (small : z ≤ 10^k+W) (lab : Tagged 2 0 t z)
      (p : Track 2 0 t z j y) : y ≤ 2*10^k-1 ∧ (j = 10^k → y ≤ 10^k+margin k) := by
    have v := r late (by omega) small lab p
    exact ⟨by omega,fun e => by have := v.2 (by omega);omega⟩
  change x ≤ L at low
  by_cases late : 101*L ≤ i
  · exact last late (by omega) tag path
  by_cases early : j ≤ 101*L
  · have := wait early low tag path
    omega
  obtain ⟨v,l,t⟩ := path.cutAt (by omega : i ≤ 101*L) (by omega)
  have := wait (Nat.le_refl _) low tag l
  exact last (Nat.le_refl _) (by omega) (l.tagged tag) t

end Classification.Decimal.Envelope

namespace Classification.Decimal.Envelope

variable {h k i x M : Nat}

set_option maxHeartbeats 2400000 in
theorem nine (data : Cell.DataOK) (hk : 8 ≤ k) (kh : k < h) :
    let J := 10^h-10^(k+1)
    Block 2 0 J (9*10^k) J (10^(k-3)) (8*10^k+(2*10^k-1)) (8*10^k+(10^k+margin k)) := by
  intro J
  have large : 300*(k-3)+600 < 10^(k-3) := Reverse.growth D _ (by omega)
  have cap : margin k ≤ 10^(k-3) := by
    have : 10^(k-4) ≤ 10^(k-3) := D.pow_mono (by omega : k-4 ≤ k-3)
    unfold margin;split <;> omega
  have align : 10^k ∣ J := Nat.dvd_sub (Nat.pow_dvd_pow 10 (Nat.le_of_lt kh))
    (Nat.pow_dvd_pow 10 (by omega))
  have size : 10^(k+1) ≤ 10^h := D.pow_mono kh
  apply concat (n:=8) (R:=10^k) (by omega)
  intro t ht
  obtain ⟨Q,r⟩ := Nat.dvd_add align (Nat.dvd_mul_left (10^k) t)
  rw [Nat.mul_comm (10^k) Q] at r
  have high : Q*10^k < 10^h := by
    have := Nat.mul_le_mul_right (10^k) ht
    have : 0 < 10^k := D.pow_pos k
    unfold J at r
    rw [Nat.pow_succ] at r size;omega
  have low : 10^h ≤ Q*10^k+10^(k+1) := by unfold J at r;omega
  rw [r]
  apply translate (c':=2) (d':=0) (H:=10^(k-3)) _ _ (upperWord data hk)
  · have e : D.s (Q*10^k+0) = D.s Q+D.s 0 := D.prefixSum Q k 0 (D.pow_pos k)
    rw [Nat.add_zero,D.s_zero,Nat.add_zero] at e
    rw [e];omega
  intro z hz
  have := crossing low high hz
  omega

set_option maxHeartbeats 2400000 in
theorem cascade {k : Nat} (data : Cell.DataOK)
    (hk : 8 ≤ k) (kh : k < h) (clock : i ≤ 2)
    (small : x ≤ 10^(h-4)) (tag : Tagged 2 0 i x) :
    ∀ ⦃j y⦄, Track 2 0 i x j y → j ≤ 10^h-10^k →
      y < 10^h ∧ (j = 10^h-10^k → y ≤ 10^h-10^k+margin k) := by
  intro j y path time
  let J := 10^h-10^(k+1)
  have span : J+9*10^k = 10^h-10^k := by
    have sz : 10^(k+1) ≤ 10^h := D.pow_mono kh
    unfold J;rw [Nat.pow_succ] at sz ⊢;omega
  have big : 10^5 ≤ 10^k := D.pow_mono (by omega : 5 ≤ k)
  have applyWord (t : Nat) (z : Nat) (lo : J ≤ t) (hx : z ≤ J+10^(k-3))
      (tr : Tagged 2 0 t z) (u : Track 2 0 t z j y) :
      y < 10^h ∧ (j = 10^h-10^k → y ≤ 10^h-10^k+margin k) := by
    have g : 10^k ≤ 10^h := D.pow_mono (by omega : k ≤ h)
    have peak := nine data hk kh lo (by omega) hx tr u
    refine ⟨by omega,fun e => ?_⟩
    have := peak.2 (by omega)
    omega
  by_cases first : k+1 = h
  · have sm : h-4 = k-3 := by omega
    rw [sm] at small
    exact applyWord i x (by unfold J;rw [first];omega) (by omega) tag path
  have before : i ≤ J := by
    have := (show 2*10^(k+1) < 10^h from D.double (by omega : k+1 < h))
    unfold J;omega
  by_cases early : j < J
  · have r := cascade data (by omega : 8 ≤ k+1) (by omega) clock small tag path (Nat.le_of_lt early)
    exact ⟨r.1,by omega⟩
  obtain ⟨v,l,u⟩ := path.cutAt before (by omega)
  have past := cascade data (by omega : 8 ≤ k+1) (by omega) clock small tag l (Nat.le_refl _)
  have vb : v ≤ J+margin (k+1) := past.2 rfl
  rw [margin,if_neg (by omega),show k+1-4 = k-3 by omega] at vb
  exact applyWord J v (Nat.le_refl _) (by omega) (l.tagged tag) u
termination_by h-k
decreasing_by all_goals omega

set_option maxHeartbeats 2400000 in
theorem upper (data : Cell.DataOK) (hh : 9 ≤ h) (cap : M ≤ 10^(h-4)) : UpperBound h M := by
  intro i x start ph
  have tag : Tagged 2 0 i x := by
    rw [Ascend.allowed,decide_eq_true_eq] at ph
    unfold Tagged phase;omega
  have pre := cascade data (by decide : 8 ≤ 8) hh start.1
    (Nat.le_trans start.2.2 cap) tag
  apply endgame terminal hh start.1 tag
  intro j y p le
  have t := pre p le
  exact ⟨t.1,fun e => t.2 e⟩

end Classification.Decimal.Envelope

namespace Classification.Decimal

set_option maxHeartbeats 2400000 in
theorem arrival [weightedPassage : Fact OMA.R_mo_385747_R3.H1] {s : Scale} {u : Nat} (hh : 40 ≤ s.h)
    (entry : Entry s 0 u) (near : Near s.h (10^(s.h-4)) u) : Marks s u := by
  have g : 300*(s.h-4)+600 < 10^(s.h-4) := Reverse.growth D _ (by omega)
  have fit : 10^(s.h-4) < 10^s.h := D.powStrict (by omega : s.h-4 < s.h)
  exact fromNear hh (by omega) fit (Envelope.upper weightedPassage.out (by omega) (Nat.le_refl _)) entry near

def EntryLaw := ∃ L, ∀ s : Scale, L ≤ s.l → Earlier s (10^(s.h-4))

set_option maxHeartbeats 2400000 in
theorem marksOfEntries [Fact OMA.R_mo_385747_R3.H1] (law : EntryLaw) : ToMarks := by
  obtain ⟨L,f⟩ := law
  refine ⟨L+40,?_⟩
  intro s level u v w z input a b c
  have hh : 40 ≤ s.h := by
    have : s.l < 10^s.l := D.grows _
    have := s.wide
    have := s.room
    have := s.gap
    have := s.gap'
    have := s.fit
    have e : s.l < s.n := by
      by_cases lo : s.n ≤ s.l
      · have : 10^s.n ≤ 10^s.l := D.pow_mono lo;omega
      omega
    omega
  exact arrival hh c.2 (f s (by omega) u v w z input a b c)

end Classification.Decimal

namespace Classification.Decimal.Restart
open Ascend Envelope

def target (i : Nat) := 100*((i+99)/100)

def round (q i x : Nat) := x+(i+8*(x+2+q))%9

def least (z : Nat) : Nat → Nat
  | 0 => z+dig z
  | n+1 =>
    let v := z+9*(n+1)
    min (least z n) (v+dig v)

def check : Nat → Nat → Nat → Nat → Bool
  | 0,i,_,x => decide (target i ≤ x)
  | n+1,i,q,x =>
    let z := round q i x
    let gain := least z 5+3
    decide (target i ≤ x) ||
      (decide (dig i ≤ gain) && check n (i+1) (2*q%9) (gain-dig i))

def table :=
  [100,101].all fun i => [1,2,4,5,7,8].all fun q => check (339-i) i q 0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem checked : table = true := by decide +kernel

variable {i x y n z : Nat}

set_option maxHeartbeats 2400000 in
theorem leastBound (small : z ≤ 400) (le : z ≤ y) (same : z%9 = y%9) :
    least z 5 ≤ y+D.s y := by
  have f (n : Nat) (u : Nat) (h : u ≤ n) : least z n ≤ z+9*u+dig (z+9*u) := by
    induction n with
    | zero => rw [show u = 0 by omega,least,Nat.mul_zero,Nat.add_zero]
    | succ n ih =>
      rw [least]
      by_cases e : u = n+1
      · subst u;exact Nat.min_le_right _ _
      exact Nat.le_trans (Nat.min_le_left _ _) (ih (by omega))
  by_cases near : y ≤ z+45
  · have g := f 5 ((y-z)/9) (by omega)
    rw [show z+9*((y-z)/9) = y by omega,← digEq y (by omega)] at g
    exact g
  have g := f 5 0 (by decide)
  rw [Nat.mul_zero,Nat.add_zero,← digEq z (by omega)] at g
  have : D.s z ≤ 45 := D.lowDigits 5 z (by change z < 100000;omega)
  omega

set_option maxHeartbeats 2400000 in
theorem ready (hi : i ≤ 339) (top : target i ≤ x) (ph : Tagged 3 0 i x) :
    ∃ j y, j ≤ 10000 ∧ 10000 ≤ y ∧ Path 3 i x j y := by
  have g : Ready (target i) i x :=
    ⟨Nat.dvd_mul_right _ _,top,.inl (by unfold target;omega)⟩
  apply fromReady (by decide) (by decide) (by omega) g
  unfold Tagged phase at ph
  rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] at ph
  exact decide_eq_true ph

set_option maxHeartbeats 2400000 in
theorem sound (time : i+n ≤ 339)
    (le : z ≤ x) (ph : Tagged 3 0 i x)
    (g : check n i (phase 3 0 i x) z = true) :
    ∃ j y, j ≤ 10000 ∧ 10000 ≤ y ∧ Path 3 i x j y := by
  induction n generalizing i x z with
  | zero =>
    rw [check,decide_eq_true_eq] at g
    exact ready (by omega) (by omega) ph
  | succ n ih =>
    by_cases hit : target i ≤ x
    · exact ready (by omega) hit ph
    simp only [check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨safe,more⟩ := g.resolve_left (by omega)
    let v := round (phase 3 0 i x) i z
    have rounded : v ≤ x ∧ v%9 = x%9 := by unfold v round phase;omega
    have small : v ≤ 400 := by unfold target at hit;omega
    have bound := leastBound small rounded.1 rounded.2
    have digitValue := digEq i (by omega)
    let y := x+D.s x+3-D.s i
    have step : y+D.s i = x+D.s x+3 := by unfold y;unfold v at bound;omega
    have eq : phase 3 0 (i+1) y = 2*phase 3 0 i x%9 := by
      have := residue x
      have := residue i
      unfold phase;omega
    have py : Tagged 3 0 (i+1) y :=
      (Track.step (Track.start (c:=3) (d:=0) (i:=i) (x:=x)) (Nat.le_of_eq step) eq).tagged ph
    rw [← eq] at more
    obtain ⟨j,w,lim,top,p⟩ := ih (by omega) (by unfold v at bound;omega) py more
    exact ⟨j,w,lim,top,.step step p⟩

set_option maxHeartbeats 2400000 in
theorem base (time : i = 100 ∨ i = 101) (ph : Tagged 3 0 i x) :
    ∃ j y, j ≤ 10000 ∧ 10000 ≤ y ∧ Path 3 i x j y := by
  have g := checked
  simp only [table,List.all_eq_true] at g
  apply sound (n:=339-i) (by omega) (Nat.zero_le x) ph
  exact g i (by simp only [List.mem_cons,List.not_mem_nil,or_false];exact time)
    _ (phases ph)

end Classification.Decimal.Restart

namespace Classification.Decimal.Speed
open Ascend

structure Control (m V S : Nat) (f : Nat → Nat) : Prop where
  cap : Ceiling (9*m) (10^m) V f
  room : V < 10^m
  digits : ∀ r ≤ V, D.s r ≤ S
  eleven : V+11*S < 11*(9*m)
  two : m = 2 → V+S < 36
  three : m = 3 → V ≤ 58
  wide : 3 ≤ m → ∃ g, Ceiling (9*m) (10^(m+1)) V g

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem repeat58 (N : Nat) : ∃ g, Ceiling 27 N 58 g := by
  obtain ⟨f,g,e⟩ := scanSound (by decide : 58 < 100) (by decide : 1000 ≤ 1000)
    (by decide +kernel : scan 27 58 1000 58 = true)
  refine ⟨fun t => f (t%1000),?_,?_,?_⟩
  · intro i _;exact g.bound (i%1000) (by omega)
  · intro i _
    have := g.fall (i%1000) (by omega)
    have : D.s i = D.s (i/1000)+D.s (i%1000) := D.splitDigit i 3
    omega
  intro i _ r hr
  have le : r ≤ f (i%1000+1) := by
    by_cases last : i%1000+1 = 1000
    · rw [last,e];exact Nat.le_trans hr (g.bound ((i+1)%1000) (by omega))
    rw [show i%1000+1 = (i+1)%1000 by omega];exact hr
  have := g.stay (i%1000) (by omega) r le
  have : D.s i = D.s (i/1000)+D.s (i%1000) := D.splitDigit i 3
  omega

set_option maxHeartbeats 2400000 in
theorem control (m : Nat) (order : 2 ≤ m) :
    ∃ V S f, Control m V S f := by
  by_cases short : m ≤ 3
  · rcases (show m = 2 ∨ m = 3 by omega) with rfl|rfl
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
  obtain ⟨p,V,rev,room,lim,fit,budget⟩ := profile (by omega : 4 ≤ m)
  obtain ⟨f,h⟩ := ceilingOfRev (10^m) rev
  exact ⟨V,9*p+1,f,h,room,fun _ b => shortSum (by omega),by omega,by omega,by omega,
    fun _ => ceilingOfRev _ rev⟩

end Classification.Decimal.Speed

namespace Classification.Decimal.Speed
open Ascend

set_option maxHeartbeats 2400000 in
theorem prefixDigits {n J u : Nat} (div : 10^n ∣ J) (lt : u < 10^n) :
    D.s (J+u) = D.s J+D.s u := by
  obtain ⟨q,h⟩ := div
  have g : D.s (q*10^n+0) = D.s q+D.s 0 := D.prefixSum q n 0 (D.pow_pos _)
  rw [D.s_zero,Nat.add_zero,Nat.add_zero] at g
  rw [h,Nat.mul_comm _ q,g];exact D.prefixSum q n _ lt

def bottom (x : Nat) : Nat → Nat
  | 0 => x+dig x
  | n+1 => min (bottom x n) (x+(n+1)+dig (x+(n+1)))

set_option maxHeartbeats 2400000 in
theorem bottomAt {x n y : Nat} (lo : x ≤ y) (hi : y ≤ x+n) :
    bottom x n ≤ y+dig y := by
  induction n with
  | zero => rw [show y = x by omega,bottom]
  | succ n ih =>
    rw [bottom]
    by_cases e : y = x+(n+1)
    · rw [e];exact Nat.min_le_right _ _
    exact Nat.le_trans (Nat.min_le_left _ _) (ih (by omega))

set_option maxHeartbeats 2400000 in
theorem lowerBound {x y : Nat} (small : x < 1320) (le : x ≤ y) :
    bottom x 36 ≤ y+D.s y := by
  by_cases near : y ≤ x+36
  · rw [digEq _ (by omega)];exact bottomAt le near
  have u := bottomAt (Nat.le_refl x) (by omega : x ≤ x+36)
  rw [← digEq x (by omega)] at u
  have : D.s x ≤ 36 := D.lowDigits 4 x (by change x < 10000;omega)
  omega

def check : Nat → Nat → Nat → Bool
  | 0,i,x => decide (10*i ≤ x)
  | n+1,i,x =>
    decide (10*i ≤ x) || (decide (dig i ≤ bottom x 36+10) &&
      check n (i+1) (bottom x 36+10-dig i))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem checks : (List.range 5).all (fun i => check (42-i) i 0) = true ∧
    (List.range 12).all (fun i => check (132-i) i 0) = true := by decide +kernel

variable {i x c n C V : Nat}

set_option maxHeartbeats 2400000 in
theorem sound (hc : 10 ≤ c) (hi : i+n ≤ 132) (room : i+n ≤ 10^V) (div : 10^V ∣ C)
    {z : Nat} (lower : z ≤ x) (g : check n i z = true) :
    ∃ j y, j ≤ C+(i+n) ∧ 10*j ≤ y ∧ Path c (C+i) (10*C+x) j y := by
  induction n generalizing i x z with
  | zero =>
    rw [check,decide_eq_true_eq] at g
    exact ⟨C+i,10*C+x,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    by_cases high : 10*i ≤ x
    · exact ⟨C+i,10*C+x,by omega,by omega,.refl _ _⟩
    rw [check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at g
    obtain ⟨safe,next⟩ := g.resolve_left (by omega)
    have w := lowerBound (by omega : z < 1320) lower
    have d := digEq i (by omega)
    let y := x+D.s x+c-D.s i
    have b : bottom z 36+10-dig i ≤ y := by unfold y;omega
    obtain ⟨j,v,lim,top,path⟩ := ih (by omega) (by omega) b next
    refine ⟨j,v,by omega,top,.step (y:=10*C+y) ?_ path⟩
    have align : 10^(V+1) ∣ 10*C := by rw [Nat.pow_succ'];exact Nat.mul_dvd_mul_left 10 div
    have lt : x < 10^(V+1) := by rw [Nat.pow_succ];omega
    rw [prefixDigits div (show i < 10^V by omega),prefixDigits align lt,
      show D.s (10*C) = D.s C by
        have e : D.s (10*C+0) = D.s C+0 := D.digit _ _ D.pos
        simpa only [Nat.add_zero] using e]
    unfold y;omega

set_option maxHeartbeats 2400000 in
theorem catchLine (hc : 10 ≤ c) (div : 10^V ∣ C) (room : 132 ≤ 10^V) (hi : i ≤ 11) (x : Nat) :
    ∃ j y, j ≤ C+132 ∧ 10*j ≤ y ∧ Path c (C+i) (10*C+x) j y := by
  have g := checks.2
  simp only [List.all_eq_true,List.mem_range] at g
  have h := sound hc (by omega) (by omega) div (Nat.zero_le x) (g i (by omega))
  rw [Nat.add_sub_of_le (by omega : i ≤ 132)] at h
  exact h

set_option maxHeartbeats 2400000 in
theorem catchShort (hc : 10 ≤ c) (div : 100 ∣ C) (hi : i ≤ 4) (x : Nat) :
    ∃ j y, j ≤ C+42 ∧ 10*j ≤ y ∧ Path c (C+i) (10*C+x) j y := by
  have g := checks.1
  simp only [List.all_eq_true,List.mem_range] at g
  have h := sound (V:=2) hc (by omega) (by omega) div (Nat.zero_le x) (g i (by omega))
  rw [Nat.add_sub_of_le (by omega : i ≤ 42)] at h
  exact h

end Classification.Decimal.Speed

namespace Classification.Decimal.Speed
open Ascend

structure Pair (m c C B : Nat) : Prop where
  order : 2 ≤ m
  clock : 10^m ∣ C
  position : 10^m ∣ B
  pos : 0 < B
  pre : D.s (C-1)+2 ≤ D.s (B-1)+c
  post : D.s C+9*m+9 ≤ D.s (B-1)+c
  tiny : m = 2 → D.s C+36 ≤ D.s (B-1)+c

def Back (m c C B i x : Nat) :=
  ∃ j y, i < j ∧ j ≤ C+11 ∧ (m = 2 → j ≤ C+1) ∧ B ≤ y ∧ Path c i x j y

variable {m c C B V S i j x r : Nat} {f : Nat → Nat}

set_option maxHeartbeats 2400000 in
theorem after (p : Pair m c C B) (s : Control m V S f) (le : r ≤ V) :
    Back m c C B C (B-1-r) := by
  have room := Nat.le_of_dvd p.pos p.position
  have size := s.room
  have order := p.order
  have big : 100 ≤ 10^m := D.pow_mono order
  by_cases tiny : m = 2
  · have := s.two tiny
    have := p.tiny tiny
    have := s.digits r le
    have := leftDigits p.position p.pos (by omega : r < 10^m)
    let y := B-1-r+D.s (B-1-r)+c-D.s C
    exact ⟨C+1,y,by omega,by omega,by omega,by unfold y;omega,
      .step (by unfold y;omega) (.refl _ _)⟩
  have := s.eleven
  let gain := 9*m-S
  have dec : S+gain = 9*m ∧ V < 11*gain := by unfold gain;omega
  suffices run : ∀ n t v, t+n = 11 → v ≤ V → v < n*gain →
      Back m c C B (C+t) (B-1-v) from run 11 0 r rfl le (by omega)
  intro n
  induction n with
  | zero => intro t v _ _ low;rw [Nat.zero_mul] at low;omega
  | succ n ih =>
    intro t v time low budget
    rw [Nat.succ_mul] at budget
    have := p.post
    have := s.digits v low
    have := leftDigits p.position p.pos (by omega : v < 10^m)
    have := prefixDigits p.clock (by omega : t < 10^m)
    have : D.s t ≤ 9 := D.lowInclusive (u:=1) (by decide) (by change t ≤ 10;omega)
    let y := B-1-v+D.s (B-1-v)+c-D.s (C+t)
    have e : y+D.s (C+t) = B-1-v+D.s (B-1-v)+c := by unfold y;omega
    by_cases done : B ≤ y
    · exact ⟨C+t+1,y,by omega,by omega,by omega,done,.step e (.refl _ _)⟩
    have drop : B-1-y+gain ≤ v := by omega
    obtain ⟨k,z,prog,lim,short,top,path⟩ :=
      ih (t+1) (B-1-y) (by omega) (by omega) (by omega)
    rw [show B-1-(B-1-y) = y by omega] at path
    exact ⟨k,z,by omega,lim,short,top,.step e path⟩

set_option maxHeartbeats 2400000 in
theorem before (p : Pair m c C B) (s : Control m V S f) (pos : 0 < C)
    (time : i+j = C) (small : j ≤ 10^m) (bound : r ≤ f j) :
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
    have := leftDigits p.position p.pos (by omega : r < 10^m)
    have clk := leftDigits p.clock pos small
    rw [show C-1-j = i by omega] at clk
    let y := B-1-r+D.s (B-1-r)+c-D.s i
    have e : y+D.s i = B-1-r+D.s (B-1-r)+c := by unfold y;omega
    by_cases done : B ≤ y
    · exact ⟨i+1,y,by omega,by omega,by omega,done,.step e (.refl _ _)⟩
    obtain ⟨k,z,prog,lim,short,top,path⟩ :=
      ih (i:=i+1) (r:=B-1-y) (by omega) (by omega) (by omega)
    rw [show B-1-(B-1-y) = y by omega] at path
    exact ⟨k,z,by omega,lim,short,top,.step e path⟩

set_option maxHeartbeats 2400000 in
theorem returnPair (p : Pair m c C B) (time : i+1+j = C)
    (small : j < 10^m) (high : B ≤ x) (digits : D.s (C-1)+3 ≤ D.s x+c+9*m) :
    Back m c C B i x := by
  obtain ⟨V,S,f,s⟩ := control m p.order
  have := Nat.le_of_dvd p.pos p.position
  have := s.room
  have := s.cap.bound j (by omega)
  have := s.cap.fall j small
  have clk := leftDigits p.clock (by omega) small
  rw [show C-1-j = i by omega] at clk
  let y := x+D.s x+c-D.s i
  have e : y+D.s i = x+D.s x+c := by unfold y;omega
  by_cases done : B ≤ y
  · exact ⟨i+1,y,by omega,by omega,by omega,done,.step e (.refl _ _)⟩
  obtain ⟨k,z,prog,lim,short,top,path⟩ :=
    before p s (by omega) time (Nat.le_of_lt small) (r:=B-1-y) (by omega)
  rw [show B-1-(B-1-y) = y by omega] at path
  exact ⟨k,z,by omega,lim,short,top,.step e path⟩

end Classification.Decimal.Speed

namespace Classification.Decimal.Restart
open Ascend Envelope

def extra (P e X : Nat) := if X < P then e else 0

def Move (P a e i X Y : Nat) :=
  Y+D.s (i+extra P e X) = X+D.s X+a+extra P e X

inductive Win (P a e : Nat) : Nat → Nat → Prop
  | done {i X} (time : i ≤ P) (high : 2*P ≤ X) : Win P a e i X
  | step {i X Y} (eq : Move P a e i X Y) (next : Win P a e (i+1) Y) : Win P a e i X

variable {P a e h i j x y X Y : Nat}

set_option maxHeartbeats 2400000 in
theorem Win.time (p : Win P a e i X) : i ≤ P := by
  induction p with
  | done t _ => exact t
  | step => omega

set_option maxHeartbeats 2400000 in
theorem Win.plain (p : Win P a 0 i X) :
    ∃ j Y, j ≤ P ∧ 2*P ≤ Y ∧ Path a i X j Y := by
  induction p with
  | done t g => exact ⟨_,_,t,g,.refl _ _⟩
  | step m _ ih =>
    obtain ⟨j,Z,t,top,q⟩ := ih
    simp only [Move,extra,ite_self,Nat.add_zero] at m
    exact ⟨j,Z,t,top,.step m q⟩

set_option maxHeartbeats 2400000 in
theorem taggedStep (m : Move P a e i X Y) (tag : Tagged a 0 i X) :
    Tagged a 0 (i+1) Y := by
  have := residue (i+extra P e X)
  have := residue X
  unfold Move at m
  have g : phase a 0 (i+1) Y = 2*phase a 0 i X%9 := by unfold phase;omega
  unfold Tagged at *
  rw [g]
  have : phase a 0 i X < 9 := Nat.mod_lt _ (by decide)
  omega

set_option maxHeartbeats 2400000 in
theorem prefixTag (h a i x : Nat) :
    Tagged a 0 i (10^h+x) ↔ Tagged (a+1) 0 i x := by
  have := power h
  have g : phase a 0 i (10^h+x) = phase (a+1) 0 i x := by unfold phase;omega
  unfold Tagged;rw [g]

set_option maxHeartbeats 2400000 in
theorem aboveStep (small : x < 10^h) :
    Move (10^h) a e i (10^h+x) (10^h+y) ↔ y+D.s i = x+D.s x+(a+1) := by
  have g := Speed.prefixDigits (Nat.dvd_refl (10^h)) small
  rw [show D.s (10^h) = 1 from D.powSum h] at g
  rw [Move,extra,if_neg (by omega),g,Nat.add_zero i];omega

set_option maxHeartbeats 2400000 in
theorem prepend (p : Path (a+1) i x j y) (next : Win (10^h) a e j (10^h+y)) :
    Win (10^h) a e i (10^h+x) := by
  induction p with
  | refl => exact next
  | @step i x v j z eq tail ih =>
    by_cases top : 10^h ≤ x
    · have := next.time
      have := tail.order
      exact .done (by omega) (by omega)
    exact .step ((aboveStep (by omega)).mpr eq) (ih next)

set_option maxHeartbeats 2400000 in
theorem finish (p : Path (a+1) i x j y) (time : j ≤ 10^h) (top : 10^h ≤ y) :
    Win (10^h) a e i (10^h+x) :=
  prepend p (.done time (by omega))

end Classification.Decimal.Restart

namespace Classification.Decimal.Restart
open Ascend Speed Envelope

variable {m V S a e i j X : Nat} {f : Nat → Nat}

set_option maxHeartbeats 2400000 in
theorem takeStep {P lo : Nat} (h : lo+D.s i ≤ X+D.s X+a) :
    ∃ Y, Move P a e i X Y ∧ lo ≤ Y := by
  have := D.addSmall i (extra P e X)
  unfold Move
  exact ⟨X+D.s X+a+extra P e X-D.s (i+extra P e X),by omega,by omega⟩

set_option maxHeartbeats 2400000 in
theorem earlyStep (ha : 2 ≤ a) (ctl : Control m V S f) (time : i+1+j = 10^m)
    (le : 10^(m+2) ≤ X+1+f (j+1)) :
    ∃ Y, Move (10^(m+2)) a e i X Y ∧ 10^(m+2) ≤ Y+1+f j := by
  have big : 10^m ≤ 10^(m+2) := D.pow_mono (by omega : m ≤ m+2)
  have room := ctl.room
  have bound := ctl.cap.bound j (by omega)
  have comp : D.s (10^m-1-j)+D.s j = 9*m :=
    D.complement m j (by change j < 10^m;omega)
  rw [show 10^m-1-j = i by omega] at comp
  suffices h : 10^(m+2)+D.s i ≤ X+D.s X+a+1+f j by
    obtain ⟨Y,g,lo⟩ := takeStep (P:=10^(m+2)) (e:=e)
      (lo:=10^(m+2)-1-f j) (by omega : 10^(m+2)-1-f j+D.s i ≤ X+D.s X+a)
    exact ⟨Y,g,by omega⟩
  by_cases pos : 10^(m+2) ≤ X
  · have := ctl.cap.fall j (by omega)
    have := D.s_pos X (by omega)
    omega
  let r := 10^(m+2)-1-X
  have g := ctl.cap.stay j (by omega) r (by unfold r;omega)
  have w : D.s (10^(m+2)-1-r)+D.s r = 9*(m+2) :=
    D.complement (m+2) r (by change r < 10^(m+2);unfold r;omega)
  rw [show 10^(m+2)-1-r = X by unfold r;omega] at w
  unfold r at *;omega

def Starts (m a e : Nat) :=
  ∀ t x, t ≤ 11 → (m = 2 → t ≤ 1) → Tagged (a+1) 0 (10^m+t) x →
    Win (10^(m+2)) a e (10^m+t) (10^(m+2)+x)

set_option maxHeartbeats 2400000 in
theorem atClock (ha : 2 ≤ a) (hm : 2 ≤ m) (ctl : Control m V S f)
    (later : Starts m a e) (le : 10^(m+2) ≤ X+1+V)
    (tag : Tagged a 0 (10^m) X) :
    Win (10^(m+2)) a e (10^m) X := by
  let gain := 9*m-S
  have nine := ctl.eleven
  have g : gain+S = 9*m ∧ V < 11*gain := by unfold gain;omega
  have big : 100 ≤ 10^m := D.pow_mono hm
  have pos : 10^m ≤ 10^(m+2) := D.pow_mono (by omega : m ≤ m+2)
  have room := ctl.room
  suffices run : ∀ n t z, n+t = 11 → Tagged a 0 (10^m+t) z →
      (m = 2 → t ≤ 1 ∧ (t = 1 → 10^(m+2) ≤ z)) →
      10^(m+2) ≤ z+1+V → 10^(m+2) ≤ z+n*gain →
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
    by_cases done : 10^(m+2) ≤ z
    · rw [← Nat.add_sub_of_le done] at phase ⊢
      exact later t _ (by omega) (by omega) ((prefixTag _ _ _ _).mp phase)
    let r := 10^(m+2)-1-z
    have hr : r ≤ V := by unfold r;omega
    have := ctl.digits r hr
    have d : D.s (10^(m+2)-1-r)+D.s r = 9*(m+2) :=
      D.complement _ _ (by change r < 10^(m+2);omega)
    rw [show 10^(m+2)-1-r = z by unfold r;omega] at d
    have clk := prefixDigits (Nat.dvd_refl (10^m)) (by omega : t < 10^m)
    rw [show D.s (10^m) = 1 from D.powSum m] at clk
    have : D.s t ≤ 9 := D.lowInclusive (u:=1) (by decide) (by change t ≤ 10;omega)
    obtain ⟨Y,step,lo⟩ := takeStep (P:=10^(m+2)) (e:=e)
      (show z+gain+D.s (10^m+t) ≤ z+D.s z+a by omega)
    rw [Nat.succ_mul n] at high
    apply Win.step step
    apply ih (t+1) Y (by omega) (taggedStep step phase) _ (by omega) (by omega)
    intro eq
    have := ctl.two eq
    have := tiny eq
    have cost : D.s t = 0 := by rw [show t = 0 by omega,D.s_zero]
    have := D.addSmall (10^m+t) (extra (10^(m+2)) e z)
    unfold Move at step
    unfold r at hr;omega

set_option maxHeartbeats 2400000 in
theorem approach (ha : 2 ≤ a) (hm : 2 ≤ m) (later : Starts m a e)
    (time : i ≤ 10^m) (pos : 10^(m+2) ≤ X) (tag : Tagged a 0 i X) :
    Win (10^(m+2)) a e i X := by
  obtain ⟨V,S,f,ctl⟩ := control m hm
  suffices run : ∀ j t z, t+j = 10^m → Tagged a 0 t z → 10^(m+2) ≤ z+1+f j →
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
    obtain ⟨Y,step,lo⟩ := earlyStep (e:=e) ha ctl (by omega : t+1+j = 10^m) le
    exact .step step (ih (t+1) Y (by omega) (taggedStep step g) lo)

end Classification.Decimal.Restart

namespace Classification.Decimal.Speed
open Ascend

variable {c T i x m C j : Nat}

set_option maxHeartbeats 2400000 in
theorem tenShift (C : Nat) : D.s (10*C) = D.s C := by
  have e : D.s (10*C+0) = D.s C+0 := D.digit _ _ D.pos
  simpa only [Nat.add_zero] using e

set_option maxHeartbeats 2400000 in
theorem tenPair (hc : 10 ≤ c) (order : 2 ≤ m) (align : 10^m ∣ C)
    (pos : 0 < C) (drop : D.s (C-1)+1 = D.s C+9*m) : Pair m c C (10*C) := by
  have g : D.s (10*C-1) = D.s (C-1)+9 := by
    rw [show 10*C-1 = 10*(C-1)+9 by omega]
    exact D.digit _ _ (by decide)
  exact ⟨order,align,Nat.dvd_mul_left_of_dvd align 10,by omega,by omega,by omega,
    by intro;omega⟩

set_option maxHeartbeats 2400000 in
theorem close (hc : 10 ≤ c) (track : 10*i ≤ x) (same : i/100 = x/10/100) :
    ∃ y, 10*(i+1) ≤ y ∧ y+D.s i = x+D.s x+c := by
  have g : D.s x = D.s (x/10)+x%10 := D.s_div x
  have e (v : Nat) : D.s v = D.s (v/100)+((v%100)%10+(v%100)/10) := by
    have t : D.s v = D.s (v/100)+D.s (v%100) := D.splitDigit v 2
    rw [t,digit (x:=v%100) (by omega),sum]
  have a := e i
  rw [same] at a
  have b := e (x/10)
  suffices h : 10*(i+1)+D.s i ≤ x+D.s x+c by
    exact ⟨x+D.s x+c-D.s i,by omega,by omega⟩
  by_cases eq : i = x/10
  · rw [eq];omega
  by_cases one : i+1 = x/10
  · have rel : x/10%100 = i%100+1 := by omega
    rw [rel] at b
    omega
  omega

set_option maxHeartbeats 2400000 in
theorem advance (hc : 10 ≤ c) (room : T = 100 ∨ 1000 ∣ T) (track : 10*i ≤ x) (small : x < 10*T) :
    ∃ t y, i < t ∧ t ≤ T ∧ 10*t ≤ y ∧ Path c i x t y := by
  by_cases same : i/100 = x/10/100
  · obtain ⟨v,high,eq⟩ := close hc track same
    exact ⟨i+1,v,by omega,by omega,high,.step eq (.refl _ _)⟩
  let N := 100*(i/100+1)
  obtain ⟨m,order,B,j,div,drop,eq,lt,high,dig⟩ :=
    chooseBoundary (i:=i) (C:=N) (x:=x/10) (Nat.dvd_mul_right _ _) (by unfold N;omega) (by unfold N;omega)
  have big : 0 < B := by omega
  have stop : B+100 ≤ T ∧ (3 ≤ m → B+1000 ≤ T) := by
    have bt : B < T := by omega
    have mul : 100 ∣ B := Nat.dvd_trans (Nat.pow_dvd_pow 10 order) div
    have mulT : 100 ∣ T := by rcases room with e|d <;> omega
    refine ⟨by omega,?_⟩
    intro m3
    have : 1000 ∣ B := Nat.dvd_trans (Nat.pow_dvd_pow 10 m3) div
    rcases room with e|d <;> omega
  have g : D.s x = D.s (x/10)+x%10 := D.s_div _
  obtain ⟨t,y,prog,lim,tiny,up,p⟩ := returnPair (tenPair hc order div big drop)
    eq lt (by omega : 10*B ≤ x) (by omega)
  by_cases front : 10*t ≤ y
  · have : 100 ≤ 10^m := D.pow_mono order
    exact ⟨t,y,prog,by omega,front,p⟩
  have t0 : B+(t-B) = t := by omega
  have y0 : 10*B+(y-10*B) = y := by omega
  have recov : ∃ j z, j ≤ T ∧ 10*j ≤ z ∧ Path c t y j z := by
    by_cases short : m = 2
    · subst m
      obtain ⟨j,z,h,r,a⟩ := catchShort hc div (by omega : t-B ≤ 4) (y-10*B)
      rw [t0,y0] at a
      exact ⟨j,z,by omega,r,a⟩
    have bound := stop.2 (by omega)
    have wide : 1000 ≤ 10^m := D.pow_mono (by omega : 3 ≤ m)
    obtain ⟨j,z,h,r,a⟩ := catchLine hc div (by omega) (by omega : t-B ≤ 11) (y-10*B)
    rw [t0,y0] at a
    exact ⟨j,z,by omega,r,a⟩
  obtain ⟨j,z,h,r,a⟩ := recov
  have := a.order
  exact ⟨j,z,by omega,by omega,r,p.trans a⟩

set_option maxHeartbeats 2400000 in
theorem onLine {i x : Nat} (hc : 10 ≤ c) (room : T = 100 ∨ 1000 ∣ T) (time : i ≤ T) (track : 10*i ≤ x) :
    ∃ j y, j ≤ T ∧ 10*T ≤ y ∧ Path c i x j y := by
  by_cases top : 10*T ≤ x
  · exact ⟨i,x,time,top,.refl _ _⟩
  obtain ⟨t,v,prog,lim,ok,p⟩ := advance hc room track (by omega : x < 10*T)
  obtain ⟨j,y,b,h,q⟩ := onLine hc room lim ok
  exact ⟨j,y,b,h,p.trans q⟩
termination_by T-i
decreasing_by omega

set_option maxHeartbeats 2400000 in
theorem ten (hc : 10 ≤ c) (align : 1000 ∣ T) (pos : 0 < T) (hi : i ≤ 11) (x : Nat) :
    ∃ j y, j ≤ T ∧ 10*T ≤ y ∧ Path c i x j y := by
  have big := Nat.le_of_dvd pos align
  obtain ⟨t,v,lim,ok,p⟩ := catchLine (C:=0) hc (Nat.dvd_zero (10^3)) (by decide) hi x
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at p
  obtain ⟨j,y,b,h,q⟩ := onLine hc (.inr align) (by omega : t ≤ T) ok
  exact ⟨j,y,b,h,p.trans q⟩

set_option maxHeartbeats 2400000 in
theorem speedTen {k : Nat} (hc : 10 ≤ c) (hk : 3 ≤ k) (hi : i ≤ 11) (x : Nat) :
    ∃ j y, j ≤ 10^k ∧ 10*10^k ≤ y ∧ Path c i x j y :=
  ten hc (Nat.pow_dvd_pow 10 hk) (D.pow_pos _) hi x

set_option maxHeartbeats 2400000 in
theorem speed100 (hc : 10 ≤ c) (hi : i ≤ 4) (x : Nat) :
    ∃ j y, j ≤ 100 ∧ 1000 ≤ y ∧ Path c i x j y := by
  obtain ⟨t,v,lim,ok,p⟩ := catchShort (C:=0) hc (Nat.dvd_zero _) hi x
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at p
  obtain ⟨j,y,b,h,q⟩ := onLine hc (.inl rfl) (by omega : t ≤ 100) ok
  exact ⟨j,y,b,h,p.trans q⟩

end Classification.Decimal.Speed

namespace Classification.Decimal.Speed
open Ascend

variable {C B c b i x j y k h T E : Nat}

set_option maxHeartbeats 2400000 in
theorem translate (price : b+D.s C = c+D.s B)
    (clock : ∀ t < T, D.s (C+t) = D.s C+D.s t)
    (position : ∀ z < E, D.s (B+z) = D.s B+D.s z)
    (p : Path b i x j y) (limit : j ≤ T) (high : E ≤ y) :
    ∃ l z, l ≤ C+T ∧ B+E ≤ z ∧ Path c (C+i) (B+x) l z := by
  induction p with
  | refl => exact ⟨_,_,Nat.add_le_add_left limit _,Nat.add_le_add_left high _,.refl _ _⟩
  | @step i x y j z eq tail ih =>
    have := tail.order
    by_cases done : E ≤ x
    · exact ⟨C+i,B+x,by omega,by omega,.refl _ _⟩
    obtain ⟨l,w,lim,top,r⟩ := ih limit high
    refine ⟨l,w,lim,top,.step (y:=B+y) ?_ r⟩
    rw [clock _ (by omega),position _ (by omega)]
    omega

set_option maxHeartbeats 2400000 in
theorem nineSum (p : Nat) : D.s (9*10^p) = 9 := by
  have g : D.s (9*10^p+0) = D.s 9+D.s 0 := D.prefixSum 9 p 0 (D.pow_pos p)
  simpa only [Nat.add_zero,D.s_zero,show D.s 9 = 9 from D.small 9 (by decide)] using g

set_option maxHeartbeats 2400000 in
theorem beforeNine (p : Nat) : D.s (9*10^p-1) = 9*p+8 := by
  have s : 0 < 10^p := D.pow_pos _
  have f : D.s (8*10^p+(10^p-1)) = D.s 8+D.s (10^p-1) :=
    D.prefixSum 8 p _ (by change _ < 10^p;omega)
  have g : D.s (10^p-1-0)+D.s 0 = 9*p := D.complement p 0 s
  rw [Nat.sub_zero,D.s_zero,Nat.add_zero] at g
  rw [show 9*10^p-1 = 8*10^p+(10^p-1) by omega,f,g,show D.s 8 = 8 from D.small 8 (by decide)]
  omega

set_option maxHeartbeats 2400000 in
theorem overNine (price : 10 ≤ c+9-D.s C) (big : 3 ≤ k)
    (div : 10^k ∣ C) (time : i ≤ 11) (top : 9*10^(k+1) ≤ x) :
    ∃ j y, j ≤ C+10^k ∧ 10^(k+2) ≤ y ∧ Path c (C+i) x j y := by
  obtain ⟨j,y,lim,large,p⟩ := speedTen price big time (x-9*10^(k+1))
  have h : 10*10^k = 10^(k+1) := Nat.pow_succ'.symm
  rw [h] at large
  have e : (c+9-D.s C)+D.s C = c+D.s (9*10^(k+1)) := by rw [nineSum];omega
  obtain ⟨l,z,hz,up,r⟩ := translate e (fun _ => prefixDigits div)
    (fun _ => prefixDigits (Nat.dvd_mul_left _ 9)) p lim large
  rw [Nat.add_sub_of_le top] at r
  rw [show 10^(k+2) = 10*10^(k+1) from Nat.pow_succ']
  exact ⟨l,z,hz,by omega,r⟩

set_option maxHeartbeats 2400000 in
theorem shortDigits (hh : 64 ≤ h) (small : x ≤ 81*h) : D.s x ≤ h := by
  let p := h/9-1
  have g : 300*p+600 < 10^p := Reverse.growth D p (by unfold p;omega)
  have bound : x < 10^(p+1) := by rw [Nat.pow_succ];unfold p at *;omega
  have low : D.s x ≤ 9*(p+1) := D.lowDigits (p+1) x bound
  unfold p at *;omega

set_option maxHeartbeats 2400000 in
theorem approachNine (hh : 64 ≤ h) (c : Nat) (near : 9*10^(h-1) ≤ x+81*h+1) :
    ∃ i z, i ≤ 11 ∧ 9*10^(h-1) ≤ z ∧ Path c 0 x i z := by
  let Q := 10^(h-1)
  have big : 300*(h-1)+600 < Q := Reverse.growth D _ (by omega)
  suffices go : ∀ n i z, i+n = 11 → 9*Q ≤ z+81*h+1 → 9*Q ≤ z+n*(8*h-10) →
      ∃ j y, j ≤ 11 ∧ 9*Q ≤ y ∧ Path c i z j y from go 11 0 x rfl near (by change 9*Q ≤ _ at near;omega)
  intro n
  induction n with
  | zero =>
    intro i z time _ enough
    rw [Nat.zero_mul] at enough
    exact ⟨i,z,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    intro i z time close enough
    rw [Nat.succ_mul n] at enough
    by_cases hit : 9*Q ≤ z
    · exact ⟨i,z,by omega,hit,.refl _ _⟩
    let r := 9*Q-1-z
    have hr : r ≤ 81*h := by unfold r;omega
    have d := shortDigits hh hr
    have e := leftDigits (m:=h-1) (Nat.dvd_mul_left Q 9)
      (by omega : 0 < 9*Q) (show r < Q by omega)
    rw [show 9*Q-1-r = z by unfold r;omega] at e
    have : D.s (9*Q-1) = 9*(h-1)+8 := beforeNine _
    have : D.s i ≤ 9 := D.lowInclusive (u:=1) (by decide) (by change i ≤ 10;omega)
    let w := z+D.s z+c-D.s i
    have eq : w+D.s i = z+D.s z+c := by unfold w;omega
    have : z+(8*h-10) ≤ w := by omega
    obtain ⟨j,y,lim,high,p⟩ := ih (i+1) w (by omega) (by omega) (by omega)
    exact ⟨j,y,lim,high,.step eq p⟩

set_option maxHeartbeats 2400000 in
theorem burst (hh : 64 ≤ h) (near : 9*10^(h-1) ≤ x+81*h+1) :
    ∃ j y, j ≤ 10^(h-2) ∧ 10^h ≤ y ∧ Path 3 0 x j y := by
  obtain ⟨i,z,time,high,p⟩ := approachNine hh 3 near
  rw [show h-1 = h-2+1 by omega] at high
  obtain ⟨j,y,hj,top,path⟩ := overNine (C:=0) (k:=h-2) (c:=3)
    (by rw [D.s_zero];omega) (by omega) (Nat.dvd_zero _) time high
  rw [Nat.zero_add] at path
  rw [Nat.zero_add] at hj
  rw [Nat.sub_add_cancel (by omega : 2 ≤ h)] at top
  exact ⟨j,y,hj,top,p.trans path⟩

end Classification.Decimal.Speed

namespace Classification.Decimal.Restart
open Ascend Envelope Speed

variable {m a e i x K : Nat}

set_option maxHeartbeats 2400000 in
theorem tagIff {c j y : Nat} : allowed c j y = true ↔ Tagged c 0 j y := by
  simp only [allowed,decide_eq_true_eq,Tagged,phase]
  omega

set_option maxHeartbeats 2400000 in
theorem shiftedTag (m a i x : Nat) :
    Tagged (a+1) 0 (10^m+i) x ↔ Tagged a 0 i x := by
  have := power m
  have g : phase (a+1) 0 (10^m+i) x = phase a 0 i x := by unfold phase;omega
  unfold Tagged;rw [g]

def Middle (m a : Nat) := ∀ i x, i ≤ 10^(m+1) → 9*10^m ≤ x → Tagged (a+1) 0 i x →
  ∃ j y, j ≤ 10^(m+2) ∧ 10^(m+2) ≤ y ∧ Path (a+1) i x j y

set_option maxHeartbeats 2400000 in
theorem middleEntry (ha : 2 ≤ a ∧ a ≤ 5) (hm : 3 ≤ m) (mid : Middle m a)
    (hi : i ≤ 100) (top : 100 ≤ x) (ph : Tagged a 0 i x) :
    Win (10^(m+2)) a e (10^m+i) (10^(m+2)+x) := by
  have b := ha
  have big : 1000 ≤ 10^m := D.pow_mono hm
  have first : Ready 100 i x := ⟨Nat.dvd_refl _,top,.inl hi⟩
  have div : 100 ∣ 9*10^m := Nat.dvd_mul_left_of_dvd
    (Nat.pow_dvd_pow 10 (by omega : 2 ≤ m)) 9
  obtain ⟨j,y,lim,high,path⟩ := fromReady b div (by omega) first (tagIff.mpr ph)
  have eq : a+D.s (10^m) = (a+1)+D.s 0 := by
    rw [show D.s (10^m) = 1 from D.powSum m,D.s_zero]
  have clk (t : Nat) (lt : t < 9*10^m) : D.s (10^m+t) = D.s (10^m)+D.s t := by
    have split : D.s t = D.s (t/10^m)+D.s (t%10^m) := D.splitDigit t m
    have q : t/10^m < 9 := (Nat.div_lt_iff_lt_mul (D.pow_pos m)).mpr lt
    have low := Nat.mod_lt t (D.pow_pos m)
    have f : D.s ((t/10^m+1)*10^m+t%10^m) = D.s (t/10^m+1)+D.s (t%10^m) :=
      D.prefixSum _ m _ low
    have id : (t/10^m+1)*10^m+t%10^m = 10^m+t := by
      rw [Nat.succ_mul,Nat.mul_comm (t/10^m),Nat.add_right_comm,Nat.div_add_mod,Nat.add_comm t]
    rw [id,D.small (t/10^m+1) (by change _ < 10;omega)] at f
    rw [split,f,D.small (t/10^m) (by change _ < 10;omega),show D.s (10^m) = 1 from D.powSum m]
    omega
  obtain ⟨k,z,hk,hz,t⟩ := translate eq clk (by intro v _;simp only [Nat.zero_add,D.s_zero]) path lim high
  rw [Nat.zero_add] at hz t
  have phase := t.phase (tagIff.mpr ((shiftedTag m a i x).mpr ph))
  obtain ⟨l,w,stop,g,f⟩ := mid k z (by rw [Nat.pow_succ];omega) hz (tagIff.mp phase)
  exact finish (t.trans f) stop g

set_option maxHeartbeats 2400000 in
theorem movePath {k z : Nat} (hm : 3 ≤ m) (path : Path a i x k z) (lim : k ≤ 100) :
    Path (a+1) (10^m+i) x (10^m+k) z := by
  have big : 1000 ≤ 10^m := D.pow_mono hm
  induction path with
  | refl => exact .refl _ _
  | @step l u v k z eq rest ih =>
    have := rest.order
    apply Path.step _ (ih lim)
    change v+D.s (10^m+l) = _
    rw [prefixDigits (Nat.dvd_refl (10^m)) (by omega),show D.s (10^m) = 1 from D.powSum m]
    omega

set_option maxHeartbeats 2400000 in
theorem localTrial (ha : 2 ≤ a ∧ a ≤ 5) (hm : 3 ≤ m) (mid : Middle m a)
    (test : Trial a K i x) (budget : K ≤ 36) (ph : Tagged a 0 i x) :
    Win (10^(m+2)) a e (10^m+i) (10^(m+2)+x) := by
  have big : 1000 ≤ 10^m := D.pow_mono hm
  have wide : 10^m ≤ 10^(m+2) := D.pow_mono (by omega : m ≤ m+2)
  have b := ha
  have clock (t : Nat) (ht : t < 100) : D.s (10^m+t) = 1+D.s t := by
    rw [prefixDigits (Nat.dvd_refl (10^m)) (by omega),show D.s (10^m) = 1 from D.powSum m]
  induction test with
  | top hi high => exact middleEntry ha hm mid hi high ph
  | @step i x y hi hx eq _ ih =>
    have g := nextPhase (tagIff.mpr ph) eq
    apply Win.step _ (ih (tagIff.mp g))
    rw [aboveStep (by omega)]
    change y+D.s (10^m+i) = _
    rw [clock i hi]
    omega
  | @dip i x r hx eq _ time small cost =>
    let P := 10^(m+2)
    let X := P-1-r
    have neg : X < P := by unfold X P;omega
    have comp : D.s X+D.s r = 9*(m+2) :=
      D.complement _ _ (by change r < 10^(m+2);omega)
    have up := clock i (by omega)
    have digit := prefixDigits (Nat.dvd_refl P) (show x < P by unfold P;omega)
    rw [show D.s P = 1 from D.powSum _] at digit
    have first : Move P a e (10^m+i) (P+x) X := by
      rw [Move,extra,if_neg (by omega),Nat.add_zero (10^m+i),digit,up]
      unfold X P at *;omega
    have clk := clock (i+1) (by omega)
    have low : P+threshold (i+2)+D.s (10^m+i+1) ≤ X+D.s X+a := by
      rw [Nat.add_assoc (10^m) i 1]
      unfold X P at *;omega
    obtain ⟨Y,next,le⟩ := takeStep (P:=P) (e:=e) low
    let y := Y-P
    have id : Y = P+y := by unfold y;omega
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

namespace Classification.Decimal.Restart
open Ascend Speed

variable {m V S i x : Nat} {f : Nat → Nat}

set_option maxHeartbeats 2400000 in
private theorem nineSum (p : Nat) : D.s (9*10^p) = 9 := by
  have g : D.s (9*10^p+0) = D.s 9+D.s 0 := D.prefixSum 9 p 0 (D.pow_pos p)
  simpa only [Nat.add_zero,D.s_zero,show D.s 9 = 9 from D.small 9 (by decide)] using g

set_option maxHeartbeats 2400000 in
private theorem beforeNine (p : Nat) : D.s (9*10^p-1) = 9*p+8 := by
  have s : 0 < 10^p := D.pow_pos _
  have f : D.s (8*10^p+(10^p-1)) = D.s 8+D.s (10^p-1) :=
    D.prefixSum 8 p _ (by change _ < 10^p;omega)
  have g : D.s (10^p-1-0)+D.s 0 = 9*p := D.complement p 0 s
  rw [Nat.sub_zero,D.s_zero,Nat.add_zero] at g
  rw [show 9*10^p-1 = 8*10^p+(10^p-1) by omega,f,g,show D.s 8 = 8 from D.small 8 (by decide)]
  omega

set_option maxHeartbeats 2400000 in
theorem pairNine (hm : 3 ≤ m) : Pair m 3 (10^(m+1)) (9*10^m) := by
  have d := beforeNine m
  have c : D.s (10^(m+1)-1)+D.s 0 = 9*(m+1) := D.complement (m+1) 0 (D.pow_pos _)
  have h : D.s (10^(m+1)) = 1 := D.powSum _
  have : 0 < 10^m := D.pow_pos _
  refine ⟨by omega,Nat.pow_dvd_pow 10 (by omega),Nat.dvd_mul_left _ _,by omega,?_,by omega,by omega⟩
  omega

set_option maxHeartbeats 2400000 in
theorem hold (hm : 3 ≤ m) (ctl : Control m V S f)
    (time : i ≤ 10^(m+1)) (height : 9*10^m ≤ x) :
    ∃ y, 9*10^m ≤ y+1+V ∧ Path 3 i x (10^(m+1)) y := by
  obtain ⟨g,b⟩ := ctl.wide hm
  have pre := (pairNine hm).pre
  have room := ctl.room
  have linear : 9*(m+1) ≤ 10^m := by have := Envelope.growth m hm;omega
  suffices go : ∀ n t z, t+n = 10^(m+1) → 9*10^m ≤ z+1+g n →
      ∃ y, 9*10^m ≤ y+1+V ∧ Path 3 t z (10^(m+1)) y from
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
    have small : n < 10^(m+1) := by omega
    have cap := b.bound n (by omega)
    have cost : D.s (10^(m+1)-1-n)+D.s n = 9*(m+1) := D.complement _ _ small
    rw [show 10^(m+1)-1-n = t by omega] at cost
    have goal : 9*10^m+D.s t ≤ z+D.s z+3+1+g n := by
      by_cases top : 9*10^m ≤ z
      · by_cases far : 10*10^m ≤ z
        · omega
        have d := prefixDigits (Nat.dvd_mul_left (10^m) 9) (show z-9*10^m < 10^m by omega)
        rw [Nat.add_sub_of_le top,nineSum] at d
        have := b.fall n small
        omega
      let r := 9*10^m-1-z
      have := b.bound (n+1) small
      have q := leftDigits (Nat.dvd_mul_left (10^m) 9) (by omega) (show r < 10^m by unfold r;omega)
      rw [show 9*10^m-1-r = z by unfold r;omega,beforeNine] at q
      have := b.stay n small r (by unfold r;omega)
      unfold r at *;omega
    let y := z+D.s z+3-D.s t
    have step : y+D.s t = z+D.s z+3 := by unfold y;omega
    obtain ⟨v,h,p⟩ := ih (t+1) y (by omega) (by omega)
    exact ⟨v,h,.step step p⟩

set_option maxHeartbeats 2400000 in
private theorem tinyReturn (le : 9*10^3 ≤ x+1+58) :
    ∃ i y, i ≤ 4 ∧ 9*10^3 ≤ y ∧ Path 3 (10^4) x (10^4+i) y := by
  let B := 9*10^3
  suffices go : ∀ n t z, t+n = 4 → B ≤ z+15*n →
      ∃ i y, i ≤ 4 ∧ B ≤ y ∧ Path 3 (10^4+t) z (10^4+i) y from
    go 4 0 x rfl (by unfold B;omega)
  intro n
  induction n with
  | zero =>
    intro t z time bound
    exact ⟨t,z,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    intro t z time bound
    by_cases high : B ≤ z
    · exact ⟨t,z,by omega,high,.refl _ _⟩
    let r := B-1-z
    have small : r < 60 := by unfold r;omega
    have d := leftDigits (Nat.dvd_mul_left (10^3) 9) (by decide) (show r < 10^3 by omega)
    rw [show 9*10^3-1-r = z by unfold r B at *;omega,beforeNine] at d
    have : D.s r ≤ 14 := by rw [digit (by omega)];unfold sum;omega
    have s := prefixDigits (Nat.dvd_refl (10^4)) (show t < 10^4 by omega)
    rw [show D.s (10^4) = 1 from D.powSum _,D.small t (by change t < 10;omega)] at s
    let y := z+D.s z+3-D.s (10^4+t)
    have eq : y+D.s (10^4+t) = z+D.s z+3 := by unfold y;omega
    obtain ⟨i,v,lim,hit,path⟩ := ih (t+1) y (by omega) (by omega)
    exact ⟨i,v,lim,hit,.step eq path⟩

set_option maxHeartbeats 2400000 in
theorem available (hm : 3 ≤ m) (time : i ≤ 10^(m+1)) (top : 9*10^m ≤ x) :
    ∃ t z, t ≤ 11 ∧ (m = 3 → t ≤ 4) ∧ 9*10^m ≤ z ∧ Path 3 i x (10^(m+1)+t) z := by
  obtain ⟨V,S,f,ctl⟩ := control m (by omega)
  obtain ⟨y,le,path⟩ := hold hm ctl time top
  by_cases tiny : m = 3
  · subst m
    have := ctl.three rfl
    obtain ⟨t,z,h,up,q⟩ := tinyReturn (by omega : 9*10^3 ≤ y+1+58)
    exact ⟨t,z,by omega,by omega,up,path.trans q⟩
  by_cases hit : 9*10^m ≤ y
  · exact ⟨0,y,by decide,by omega,hit,path⟩
  let r := 9*10^m-1-y
  have gr : 9*10^m-1-r = y := by unfold r;omega
  obtain ⟨j,z,prog,lim,_,up,q⟩ := Speed.after (pairNine hm) ctl (show r ≤ V by unfold r;omega)
  rw [gr] at q
  refine ⟨j-10^(m+1),z,by omega,by omega,up,?_⟩
  rw [Nat.add_sub_of_le (Nat.le_of_lt prog)]
  exact path.trans q

end Classification.Decimal.Restart

namespace Classification.Decimal.Restart
open Ascend Speed

variable {m i x : Nat}

set_option maxHeartbeats 2400000 in
theorem runUp (hm : 3 ≤ m) (time : i ≤ 10^(m+1)) (top : 9*10^m ≤ x) :
    ∃ t y, t ≤ 10^(m-1) ∧ 10^(m+1) ≤ y ∧ Path 3 i x (10^(m+1)+t) y := by
  obtain ⟨t,z,lim,tiny,high,p⟩ := available hm time top
  let U := 10^(m+1)
  let B := 9*10^m
  have s : D.s U = 1 := D.powSum _
  have q : D.s B = 9 := nineSum m
  have bound : ∃ j y, j ≤ 10^(m-1) ∧ 10^m ≤ y ∧ Path 11 t (z-B) j y := by
    by_cases eq : m = 3
    · have := speed100 (by omega : 10 ≤ 11) (tiny eq) (z-B)
      rw [eq]
      exact this
    obtain ⟨j,y,l,b,r⟩ := speedTen (by omega : 10 ≤ 11)
      (show 3 ≤ m-1 by omega) lim (z-B)
    rw [← Nat.pow_succ',show (m-1).succ = m by omega] at b
    exact ⟨j,y,l,b,r⟩
  obtain ⟨j,y,hj,hy,r⟩ := bound
  have price : 11+D.s U = 3+D.s B := by omega
  have cd : 10^(m-1) ∣ U := Nat.pow_dvd_pow 10 (by omega)
  have pd : 10^m ∣ B := Nat.dvd_mul_left _ _
  obtain ⟨k,w,hk,up,g⟩ := translate price (fun _ => prefixDigits cd)
    (fun _ => prefixDigits pd) r hj hy
  rw [Nat.add_sub_of_le (show B ≤ z from high)] at g
  have lo := g.order
  have goal : U ≤ w := by unfold B at up;unfold U;rw [Nat.pow_succ];omega
  refine ⟨k-U,w,by omega,goal,?_⟩
  change Path _ _ _ (U+(k-U)) _
  rw [Nat.add_sub_of_le (by omega : U ≤ k)]
  exact p.trans g

end Classification.Decimal.Restart

namespace Classification.Decimal.GateBound

open Envelope

def late (h d : Nat) := (d*10^7+1)*10^(h-8)

set_option maxHeartbeats 2400000 in
theorem heavy {q d : Nat} (lo : d*10^7+1 ≤ q) (hi : q < 10^8) : d+1 ≤ D.s q := by
  have split : D.s q = D.s (q/10^7)+D.s (q%10^7) := D.splitDigit q 7
  rw [D.small (q/10^7) (by change _ < 10;omega)] at split
  by_cases high : d+1 ≤ q/10^7
  · omega
  have := D.s_pos (q%10^7) (by omega)
  omega

set_option maxHeartbeats 2400000 in
theorem size (h : Nat) (hh : 64 ≤ h) :
    let p := (h-18)/2
    3 ≤ p ∧ 2*p+10 ≤ h-8 ∧ 9*h+5 ≤ 10^p ∧
      2*10^(p+4)+9*h+6 ≤ 10^(h/2) ∧ 10^(h/2) < 10^h := by
  intro p
  have hp : 3 ≤ p ∧ h ≤ 2*p+19 ∧ 2*p+10 ≤ h-8 ∧ p+5 ≤ h/2 := by unfold p;omega
  have g : 300*p+600 < 10^p := Reverse.growth D p (by omega)
  have e : 10^p ≤ 10^(p+4) := D.pow_mono (by omega : p ≤ p+4)
  have t : 10^(p+5) ≤ 10^(h/2) := D.pow_mono hp.2.2.2
  rw [show 10^(p+5) = 10^(p+4)*10 from Nat.pow_succ _ _] at t
  have : 10^(h/2) < 10^h := D.powStrict (by omega : h/2 < h)
  omega

set_option maxHeartbeats 2400000 in
theorem lateCap {d h i j x y : Nat} (hd : 1 ≤ d ∧ d ≤ 3) (hh : 64 ≤ h)
    (init : x ≤ 9*h+5) (lo : late h d ≤ i) (hi : j ≤ 10^h)
    (tag : Tagged (2+d) 0 i x) (path : Track (2+d) 0 i x j y) :
    y+9*h+6 ≤ 10^(h/2) := by
  let p := (h-18)/2
  let L := 10^(h-8)
  let u := d*10^7+1
  let t := 10^8-u-1
  have range : u < 10^8 := by unfold u;omega
  have span : late h d+(t+1)*L = 10^h := by
    change u*L+(t+1)*L = 10^h
    rw [← Nat.add_mul,show u+(t+1) = 10^8 by unfold t;omega]
    unfold L
    rw [← Nat.pow_add,Nat.add_sub_of_le (by omega : 8 ≤ h)]
  obtain ⟨hp,len,base,big,_⟩ := size h hh
  have inner (a r m : Nat) (lt : a < m) (le : r ≤ m-a-1) : a+r < m := by omega
  have blocks (s : Nat) (hs : s ≤ t) :
      Block (2+d) 0 (late h d+s*L) L (0+s*0) (10^p) (2*10^(p+4)) (10^p) := by
    change Block _ _ (u*L+s*L) _ _ _ _ _
    rw [← Nat.add_mul,Nat.mul_zero,Nat.add_zero]
    have q := heavy (show d*10^7+1 ≤ u+s by unfold u;omega)
      (inner u s (10^8) range hs)
    apply translate (n:=h-8) (c':=1) (d':=D.s (u+s)-(d+1))
      _ _ (longFloor weak hp len _)
    · rw [D.s_zero];omega
    intro;omega
  have g := concat (R:=0) (by omega) blocks
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at g
  have b := g lo (by omega) (by unfold p;omega) tag path
  unfold p at b;omega

end Classification.Decimal.GateBound

namespace Classification.Decimal.GateBound

open Envelope Clock

def Negative (h : Nat) := ∀ c u i r w, Setup D h c u → i < 10^h →
    Run D h c u i r w → 8*(-1-w) ≤ 9*(9*(h:Int))

set_option maxHeartbeats 2400000 in
theorem eventually : ∃ T, ∀ h ≥ T, Negative h := by
  obtain ⟨T,g⟩ := Reverse.signed D 1
  refine ⟨T,?_⟩
  intro h ht c u i r w s hi p
  obtain ⟨E,lim,b⟩ := g h ht
  change 10*E ≤ 9*h at lim
  have z : -1-w ≤ ((9*h+E:Nat):Int) := b c u i r w (fits D s) s.init hi p
  omega

structure Scene (h d u : Nat) : Prop where
  stage : 1 ≤ d ∧ d ≤ 3
  height : 64 ≤ h
  setup : Setup D h (2+d) u
  input : Admits D 9 decLabel 1 h (2+d) u
  negative : Negative h

variable {h d u i j r n v : Nat} {w : Int}

set_option maxHeartbeats 2400000 in
theorem runTag (s : Scene h d u) (path : Run D h (2+d) u i r w)
    (nonneg : 0 ≤ w) : Tagged (2+d) 0 i w.toNat := by
  obtain ⟨m,e⟩ := Clock.phase D (fits D s.setup) path
  change w-i+(2+d:Nat)-1 = -((2^(i+r)*(u+drift D h (2+d)):Nat):Int)+9*m at e
  have eq : Envelope.phase (2+d) 0 i w.toNat = (2^(i+r)*(u+drift D h (2+d)))%9 := by
    unfold Envelope.phase;omega
  have label : decLabel (Envelope.phase (2+d) 0 i w.toNat) = 1 := by
    rw [eq,table10.power (by decide)]
    exact s.input.2.1
  have units : ∀ r : Fin 9, decLabel r.val = 1 → r.val%3 ≠ 0 := by decide
  exact units ⟨Envelope.phase (2+d) 0 i w.toNat,Nat.mod_lt _ (by decide)⟩ label

def Fresh (h d i : Nat) (w : Int) :=
  0 ≤ w → ∃ k x, late h d ≤ k ∧ x ≤ 9*h+5 ∧ Tagged (2+d) 0 k x ∧
    Track (2+d) 0 k x i w.toNat

set_option maxHeartbeats 2400000 in
theorem freshStart (s : Scene h d u) (path : Run D h (2+d) u i r w)
    (lo : late h d ≤ i) (low : w ≤ ((9*h+5:Nat):Int)) : Fresh h d i w := by
  intro nonneg
  exact ⟨i,w.toNat,lo,by omega,runTag s path nonneg,.start⟩

set_option maxHeartbeats 2400000 in
theorem freshCap (s : Scene h d u) (hi : i < 10^h)
    (small : Fresh h d i w) (nonneg : 0 ≤ w) : w.toNat+9*h+6 ≤ 10^(h/2) := by
  obtain ⟨_,_,lo,x,ph,p⟩ := small nonneg
  exact lateCap s.stage s.height x lo (Nat.le_of_lt hi) ph p

set_option maxHeartbeats 2400000 in
theorem freshStep (s : Scene h d u) (p : Run D h (2+d) u i r w)
    (lo : late h d ≤ i) (hi : i < 10^h) (small : Fresh h d i w) :
    trial D h (2+d) i w < ((10^h:Nat):Int) ∧
    Run D h (2+d) u (i+1) r (trial D h (2+d) i w) ∧
    Fresh h d (i+1) (trial D h (2+d) i w) := by
  have ok := (safe D s.setup.large (fits D s.setup) s.setup.init p hi).1
  have fit : 9*h+(2+d) ≤ 10^h := fits D s.setup
  have coeff : 2+d ≤ 5 := by have := s.stage;omega
  by_cases nonneg : 0 ≤ w
  · have cap := freshCap s hi small nonneg
    have g := (size h s.height).2.2.2.2
    have digits : D.s w.toNat ≤ 9*h := D.lowDigits h _ (by change _ < 10^h;omega)
    let y := trial D h (2+d) i w
    have eq : y = w+D.s w.toNat+(2+d:Nat)-D.s i := by unfold y;rw [trial,if_pos nonneg]
    have top : y < ((10^h:Nat):Int) := by omega
    refine ⟨top,.advance p ok top,?_⟩
    intro good
    change 0 ≤ y at good
    obtain ⟨k,x,hk,l,t,path⟩ := small nonneg
    refine ⟨k,x,hk,l,t,.step path ?_ ?_⟩
    · change y.toNat+D.s i+0 ≤ _;omega
    change Envelope.phase (2+d) 0 (i+1) y.toNat = _
    have := residue w.toNat
    have := residue i
    unfold Envelope.phase;omega
  have eq : trial D h (2+d) i w = w+(9*h:Nat)+(2+d:Nat)-D.s (-1-w).toNat-D.s (i+1) := by
    rw [trial,if_neg nonneg];rfl
  have top : trial D h (2+d) i w < ((10^h:Nat):Int) := by omega
  have next : Run D h (2+d) u (i+1) r (trial D h (2+d) i w) := .advance p ok top
  exact ⟨top,next,freshStart s next (by omega) (by omega)⟩

end Classification.Decimal.GateBound

namespace Classification.Decimal.GateBound
open Clock

variable {h d u i j r n v : Nat} {w : Int}

set_option maxHeartbeats 2400000 in
theorem finishRows (s : Scene h d u) (p : Run D h (2+d) u i r w)
    (lo : late h d ≤ i) (small : Fresh h d i w) (start : i ≤ j) (time : j < 10^h) :
    ∃ z, Run D h (2+d) u j r z ∧ Fresh h d j z ∧
      trial D h (2+d) j z < ((10^h:Nat):Int) := by
  induction j with
  | zero =>
    have g := freshStep s p lo (by omega) small
    rw [show i = 0 by omega] at g p small
    exact ⟨w,p,small,g.1⟩
  | succ j ih =>
    by_cases eq : i = j+1
    · have g := freshStep s p lo (by omega) small
      rw [eq] at g p small
      exact ⟨w,p,small,g.1⟩
    obtain ⟨z,t,v,_⟩ := ih (by omega) (by omega)
    obtain ⟨_,m,b⟩ := freshStep s t (by omega) (by omega) v
    exact ⟨_,m,b,(freshStep s m (by omega) time b).1⟩

set_option maxHeartbeats 2400000 in
theorem lateResult (s : Scene h d u) (p : Run D h (2+d) u i r w)
    (lo : late h d ≤ i) (hi : i < 10^h) (small : Fresh h d i w)
    (hit : Passes D h (2+d) u n v) : Near h (10^(h/2)) v := by
  have pos : 0 < 10^h := D.pow_pos _
  have t : 10^h-1 < 10^h := by omega
  obtain ⟨z,path,b,no⟩ := finishRows s p lo small (by omega : i ≤ 10^h-1) t
  rw [identify D s.setup (by omega : 10^h-1+1 = 10^h) path no hit]
  unfold Near output
  split
  next neg =>
    have := s.negative _ _ _ _ _ s.setup t path
    left;omega
  next ge =>
    have e := freshCap s t b (by omega)
    have cap := (size h s.height).2.2.2.2
    have co : 2+d ≤ 5 := by have := s.stage;omega
    have : D.s z.toNat ≤ 9*h := D.lowDigits h _ (by change _ < 10^h;omega)
    right
    change 10^h ≤ (((10^h:Nat):Int)-1-z-D.s z.toNat-(2+d:Nat)+(9*h:Nat)).toNat+10^(h/2)
    omega

def RepeatAt (h c u i : Nat) := ∃ r w, Run D h c u i r w ∧
  (10^h:Nat) ≤ trial D h c i w

set_option maxHeartbeats 2400000 in
theorem reset (s : Scene h d u) (p : RepeatAt h (2+d) u i)
    (hi : i < 10^h) :
    ∃ r x, x ≤ 9*h+5 ∧ Run D h (2+d) u i (r+1) (x:Nat) := by
  obtain ⟨r,w,t,big⟩ := p
  have ok := (safe D s.setup.large (fits D s.setup) s.setup.init t hi).1
  have g := repeatSmall D (fits D s.setup) ok big
  let z : Int := trial D h (2+d) i w-(10^h:Nat)
  have hz : 0 ≤ z := g.2.1
  have ub : z < ((9*h+(2+d):Nat):Int) := g.2.2.1
  have := s.stage
  refine ⟨r,z.toNat,by omega,?_⟩
  rw [Int.toNat_of_nonneg hz]
  exact .repeatRow t ok big

set_option maxHeartbeats 2400000 in
theorem lateRepeat (s : Scene h d u) (p : RepeatAt h (2+d) u i)
    (lo : late h d ≤ i) (hi : i < 10^h) (hit : Passes D h (2+d) u n v) :
    Near h (10^(h/2)) v := by
  obtain ⟨r,x,ub,t⟩ := reset s p hi
  exact lateResult s t lo hi (freshStart s t lo (by omega)) hit

end Classification.Decimal.GateBound

namespace Classification.Decimal.GateBound
open Clock Envelope

variable {h d u i j r x y n v : Nat}

set_option maxHeartbeats 2400000 in
theorem truncate (s : Scene h d u) (run : Run D h (2+d) u i r x)
    (path : Ascend.Path (2+d) i x j y) (hi : j ≤ 10^h) (top : 10^h ≤ y) :
    ∃ k z, k < j ∧ 10^h ≤ z ∧ Ascend.Path (2+d) i x (k+1) z ∧
      RepeatAt h (2+d) u k := by
  induction path with
  | refl i x =>
    have g : (x:Int) < ((10^h:Nat):Int) := runHigh D (fits D s.setup) run
    omega
  | @step t b w k z eq rest ih =>
    have lt := rest.order
    have small : t < 10^h := by omega
    have rule : trial D h (2+d) t b = (w:Int) := by
      rw [trial,if_pos (by omega),Int.toNat_natCast];omega
    by_cases hit : 10^h ≤ w
    · exact ⟨t,w,by omega,hit,.step eq (.refl _ _),r,b,run,by rw [rule];omega⟩
    have ok := (safe D s.setup.large (fits D s.setup) s.setup.init run small).1
    have next : Run D h (2+d) u (t+1) r w := by
      rw [← rule]
      exact .advance run ok (by change _ < ((10^h:Nat):Int);rw [rule];omega)
    obtain ⟨m,v,lim,big,p,rep⟩ := ih next hi top
    exact ⟨m,v,lim,big,.step eq p,rep⟩

set_option maxHeartbeats 2400000 in
theorem fromEarly (s : Scene h 1 u) (run : Run D h 3 u i r x) (clock : i ≤ 2) :
    ∃ k z, k < 10^h ∧ 10^h ≤ z ∧ Track 3 0 i x (k+1) z ∧ RepeatAt h 3 u k := by
  have base : 2 ≤ 3 ∧ 3 ≤ 5 := by decide
  have ph : Ascend.allowed 3 i x = true := by
    have g := runTag s run (by omega)
    rw [Int.toNat_natCast] at g
    unfold Tagged Envelope.phase at g
    unfold Ascend.allowed
    rw [decide_eq_true_eq];omega
  have hh := s.height
  have div : 100 ∣ 10^h := Nat.pow_dvd_pow 10 (by omega : 2 ≤ h)
  obtain ⟨j,y,hi,big,p⟩ := Ascend.alignedLower base div (D.pow_pos _) clock ph
    (fun _ => .inl (by decide))
  obtain ⟨k,z,t,top,q,r⟩ := truncate s run p hi big
  exact ⟨k,z,by omega,top,fromPath q,r⟩

set_option maxHeartbeats 2400000 in
theorem start (s : Scene h d u) :
    ∃ i x, i ≤ 2 ∧ (x ≤ 9*h+5 ∨ x+1+u = 10^h) ∧ Run D h (2+d) u i 0 x := by
  let w : Int := (10^h:Nat)-1-(u:Int)
  have p : Run D h (2+d) u 0 0 w := .init
  by_cases good : 0 ≤ w
  · refine ⟨0,w.toNat,by decide,.inr (by unfold w at *;omega),?_⟩
    rw [Int.toNat_of_nonneg good];exact p
  have hh := s.height
  have large : 10^2 ≤ 10^h := D.pow_mono (by omega : 2 ≤ h)
  have coeff : 2+d ≤ 5 := by have := s.stage;omega
  have cap : u ≤ 10^h+9*h := s.input.1
  have sm : 8*D.s (-1-w).toNat ≤ 9*h :=
    smallDigits D h _ (by omega) (by change _ ≤ 2*(9*h);unfold w;omega)
  let z := trial D h (2+d) 0 w
  have eq : z = w+(9*h:Nat)+(2+d:Nat)-D.s (-1-w).toNat-1 := by
    unfold z
    rw [trial,if_neg good,show D.s (0+1) = 1 from D.small 1 D.nontriv]
    rfl
  have rz : Run D h (2+d) u 1 0 z :=
    negAdvance D s.setup (by change 0 < 10^h;omega) p (by omega)
  by_cases pos : 0 ≤ z
  · refine ⟨1,z.toNat,by decide,.inl (by omega),?_⟩
    rw [Int.toNat_of_nonneg pos];exact rz
  have low : -(9*h:Nat)-1 ≤ w := by unfold w;omega
  have b : 8*D.s (-1-z).toNat ≤ 9*h :=
    smallDigits D h _ (by omega) (by change _ ≤ 2*(9*h);omega)
  let y := trial D h (2+d) 1 z
  have e : y = z+(9*h:Nat)+(2+d:Nat)-D.s (-1-z).toNat-2 := by
    unfold y
    rw [trial,if_neg pos,show D.s (1+1) = 2 from D.small 2 (by decide)]
    rfl
  refine ⟨2,y.toNat,by decide,.inl (by omega),?_⟩
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ y)]
  exact negAdvance D s.setup (by change 1 < 10^h;omega) rz (by omega)

def GateDelay (h : Nat) := Delay 3 0 (10^(h/2)) (10^h) (late h 1)

set_option maxHeartbeats 2400000 in
theorem fromRight (s : Scene h 1 u) (wait : GateDelay h)
    (right : 10^h ≤ u+10^(h/2)) (hit : Passes D h 3 u n v) :
    Near h (10^(h/2)) v := by
  obtain ⟨i,x,t,hx,run⟩ := start s
  have small : x ≤ 10^(h/2) := by have := (size h s.height).2.2.2.1;omega
  obtain ⟨k,z,hi,top,path,rep⟩ := fromEarly s run t
  have tag := runTag s run (by omega)
  rw [Int.toNat_natCast] at tag
  apply lateRepeat s rep _ hi hit
  by_cases early : k < late h 1
  · have := wait early small tag path;omega
  omega

variable {w : Int}

inductive UntilRepeat (h c : Nat) : Nat → Int → Prop
  | hit {i : Nat} {w : Int} (time : i < 10^h) (high : (10^h:Nat) ≤ trial D h c i w) : UntilRepeat h c i w
  | more {i : Nat} {w : Int} (time : i < 10^h) (small : trial D h c i w < ((10^h:Nat):Int))
      (later : UntilRepeat h c (i+1) (trial D h c i w)) : UntilRepeat h c i w

def Modest (h i : Nat) (w : Int) :=
  0 ≤ w → ∃ k x, x ≤ 10^(h/2) ∧ Tagged 3 0 k x ∧ Track 3 0 k x i w.toNat

set_option maxHeartbeats 2400000 in
theorem extendModest (s : Scene h 1 u)
    (path : Run D h 3 u i r w) (time : i < 10^h)
    (small : trial D h 3 i w < ((10^h:Nat):Int))
    (old : Modest h i w) :
    Modest h (i+1) (trial D h 3 i w) := by
  let z := trial D h 3 i w
  intro good
  change 0 ≤ z at good
  by_cases pos : 0 ≤ w
  · obtain ⟨k,x,hx,t,p⟩ := old pos
    have eq : z = w+D.s w.toNat+(3:Nat)-D.s i := by unfold z;rw [trial,if_pos pos]
    refine ⟨k,x,hx,t,.step p ?_ ?_⟩
    · change z.toNat+D.s i+0 ≤ _;omega
    change Envelope.phase 3 0 (i+1) z.toNat = _
    have := residue w.toNat
    have := residue i
    unfold Envelope.phase;omega
  have ok := (safe D s.setup.large (fits D s.setup) s.setup.init path time).1
  have next : Run D h 3 u (i+1) r z := .advance path ok small
  have eq : z = w+(9*h:Nat)+(3:Nat)-D.s (-1-w).toNat-D.s (i+1) := by
    unfold z;rw [trial,if_neg pos];rfl
  have := (size h s.height).2.2.2.1
  exact ⟨i+1,z.toNat,by omega,runTag s next good,.start⟩

set_option maxHeartbeats 2400000 in
theorem exitLate (s : Scene h 1 u) (wait : GateDelay h)
    (path : Run D h 3 u i r w) (old : Modest h i w) (exit : UntilRepeat h 3 i w) :
    ∃ t, late h 1 ≤ t ∧ t < 10^h ∧ RepeatAt h 3 u t := by
  induction exit with
  | @hit t z lt high =>
    have ok := (safe D s.setup.large (fits D s.setup) s.setup.init path lt).1
    have pos := (repeatSmall D (fits D s.setup) ok high).1
    refine ⟨t,?_,lt,r,z,path,high⟩
    obtain ⟨k,x,hx,tag,p⟩ := old pos
    let b := trial D h 3 t z
    have eq : b = z+D.s z.toNat+(3:Nat)-D.s t := by unfold b;rw [trial,if_pos pos]
    change ((10^h:Nat):Int) ≤ b at high
    have q : Track 3 0 k x (t+1) b.toNat := by
      apply Track.step p (by omega)
      have := residue z.toNat
      have := residue t
      unfold Envelope.phase;omega
    by_cases early : t < late h 1
    · have := wait early hx tag q;omega
    omega
  | more lt small _ ih =>
    have ok := (safe D s.setup.large (fits D s.setup) s.setup.init path lt).1
    exact ih (.advance path ok small) (extendModest s path lt small old)

def Relaunch (h : Nat) :=
  ∀ i x, i ≤ 10^(h-2) → x ≤ 9*h+5 → Tagged 3 0 i x → UntilRepeat h 3 i x

set_option maxHeartbeats 2400000 in
theorem earlyRepeat (s : Scene h 1 u)
    (burst : ∀ x, 9*10^(h-1) ≤ x+81*h+1 →
      ∃ j y, j ≤ 10^(h-2) ∧ 10^h ≤ y ∧ Ascend.Path 3 0 x j y)
    (left : u ≤ 10^(h-1)+81*h) :
    ∃ k, k ≤ 10^(h-2) ∧ k < 10^h ∧ RepeatAt h 3 u k := by
  have hh := s.height
  have g : 300*(h-1)+600 < 10^(h-1) := Reverse.growth D _ (by omega)
  have pow : 10^h = 10^(h-1)*10 := by rw [← Nat.pow_succ,show (h-1).succ = h by omega]
  have lim : 10^(h-2) < 10^h := D.powStrict (by omega : h-2 < h)
  let x := 10^h-1-u
  have p : Run D h 3 u 0 0 x := by
    rw [show (x:Int) = ((10^h:Nat):Int)-1-u by unfold x;omega]
    exact .init
  obtain ⟨j,y,time,top,path⟩ := burst x (by unfold x;omega)
  obtain ⟨k,z,t,_,_,rep⟩ := truncate s p path (by omega) top
  exact ⟨k,by omega,by omega,rep⟩

def InGate (h u : Nat) := u ≤ 10^(h-1)+81*h ∨ 10^h ≤ u+10^(h/2)

set_option maxHeartbeats 2400000 in
theorem transfer [weightedPassage : Fact OMA.R_mo_385747_R3.H1] (s : Scene h 1 u)
    (burst : ∀ x, 9*10^(h-1) ≤ x+81*h+1 →
      ∃ j y, j ≤ 10^(h-2) ∧ 10^h ≤ y ∧ Ascend.Path 3 0 x j y)
    (again : Relaunch h) (arrive : InGate h u) (hit : Passes D h 3 u n v) :
    Near h (10^(h/2)) v := by
  have hh := s.height
  have wait : GateDelay h := by
    intro i j x y time low tag path
    have cutoff : late h 1 ≤ 101*10^(h-3) := by
      unfold late
      rw [show h-3 = 5+(h-8) by omega,Nat.pow_add,← Nat.mul_assoc 101]
      exact Nat.mul_le_mul_right _ (by decide)
    have le : 10^(h/2) ≤ 10^(h-3) := D.pow_mono (by omega : h/2 ≤ h-3)
    exact Cell.delay weightedPassage.out (by omega : 8 ≤ h) (by decide : 2 ≤ 3 ∧ 3 ≤ 4)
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

namespace Classification.Decimal.Restart
open Ascend Envelope Speed GateBound
variable {m a h i X Y : Nat}

set_option maxHeartbeats 2400000 in
theorem moveTrial (m : Move (10^h) a 1 i X Y) (low : X < 2*10^h) :
    Clock.trial D h (a+1) i ((X:Int)-(10^h:Nat)) = (Y:Int)-(10^h:Nat) := by
  unfold Move extra at m
  rw [Clock.trial]
  by_cases pos : 10^h ≤ X
  · have g := Speed.prefixDigits (Nat.dvd_refl (10^h)) (show X-10^h < 10^h by omega)
    rw [Nat.add_sub_of_le pos,show D.s (10^h) = 1 from D.powSum h] at g
    rw [if_neg (by omega),Nat.add_zero i] at m
    rw [if_pos (by omega),show ((X:Int)-(10^h:Nat)).toNat = X-10^h by omega]
    omega
  have g : D.s (10^h-1-X)+D.s X = 9*h := D.complement h X (by change X < 10^h;omega)
  rw [if_pos (by omega)] at m
  rw [if_neg (by omega),show (-1-((X:Int)-(10^h:Nat))).toNat = 10^h-1-X by omega,
    show D.D = 9 from rfl]
  omega

set_option maxHeartbeats 2400000 in
theorem toRepeat (p : Win (10^h) a 1 i X) (small : X < 2*10^h) :
    UntilRepeat h (a+1) i ((X:Int)-(10^h:Nat)) := by
  induction p with
  | done _ top => omega
  | @step i X Y m next ih =>
    have time : i < 10^h := next.time
    have g := moveTrial m small
    by_cases hit : 2*10^h ≤ Y
    · exact .hit time (by rw [g];omega)
    apply UntilRepeat.more time (by rw [g];omega)
    rw [g];exact ih (by omega)

def Every (m a : Nat) := ∀ e i X, i ≤ 10^m → 10^(m+2) ≤ X →
  Tagged a 0 i X → Win (10^(m+2)) a e i X

set_option maxHeartbeats 2400000 in
theorem recurse (hm : 3 ≤ m) (old : Every (m-1) 2) :
    Middle m 2 := by
  intro i x time high ph
  have b : 2 ≤ 3 ∧ 3 ≤ 5 := by decide
  obtain ⟨t,z,lim,up,r⟩ := runUp hm time high
  have g := r.phase (tagIff.mpr ph)
  have tag := (shiftedTag (m+1) 2 t z).mp (tagIff.mp g)
  have smaller := old 0 t z lim (by rw [show m-1+2 = m+1 by omega];exact up) tag
  rw [show m-1+2 = m+1 by omega] at smaller
  obtain ⟨j,y,stop,hit,p⟩ := smaller.plain
  let U := 10^(m+1)
  have price : 2+D.s U = 3+D.s 0 := by rw [show D.s U = 1 from D.powSum _,D.s_zero]
  obtain ⟨k,w,endTime,top,q⟩ := translate price (fun _ => prefixDigits (Nat.dvd_refl U))
    (by intro v _;simp only [Nat.zero_add,D.s_zero]) p stop hit
  rw [Nat.zero_add] at q top
  have div : 100 ∣ U := Nat.pow_dvd_pow 10 (by omega : 2 ≤ m+1)
  have big : 10^(m+2) = 10*U := Nat.pow_succ'
  change k ≤ U+U at endTime
  change 2*U ≤ w at top
  have ready : Ready (2*U) k w := ⟨Nat.dvd_mul_left_of_dvd div 2,top,.inl (by omega)⟩
  have pos : 100 ∣ 10^(m+2) := Nat.pow_dvd_pow 10 (by omega : 2 ≤ m+2)
  obtain ⟨f,v,l,reach,last⟩ := fromReady b pos (by omega) ready (q.phase g)
  exact ⟨f,v,l,reach,r.trans (q.trans last)⟩

set_option maxHeartbeats 2400000 in
theorem every (hm : 2 ≤ m) : Every m 2 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro e i X time high tag
    apply approach (by omega) hm _ time high tag
    intro t x ht short ph
    by_cases eq : m = 2
    · subst m
      have := short rfl
      obtain ⟨j,y,hj,top,p⟩ := base (by omega : 10^2+t = 100 ∨ 10^2+t = 101) ph
      exact finish p hj top
    have large : 3 ≤ m := by omega
    have mid := recurse large (ih (m-1) (by omega) (by omega))
    have start := (shiftedTag m 2 t x).mp ph
    have cap : 2 ≤ 2 ∧ 2 ≤ 5 := by decide
    have check := Ascend.entry cap ht (tagIff.mpr start)
    apply localTrial cap large mid check _ start
    unfold Ascend.weight; split <;> first | omega | (split <;> first | omega | (split <;> omega))

set_option maxHeartbeats 2400000 in
theorem relaunch (hh : 64 ≤ h) : GateBound.Relaunch h := by
  intro i x time small tag
  have big : 300*h+600 < 10^h := Reverse.growth D h (by omega)
  have eq : h-2+2 = h := by omega
  have g := every (by omega : 2 ≤ h-2) 1 i (10^h+x) time
    (by rw [eq];omega) ((prefixTag _ _ _ _).mpr tag)
  rw [eq] at g
  have p := toRepeat g (by omega)
  rw [show ((10^h+x:Nat):Int)-(10^h:Nat) = (x:Int) by omega] at p
  exact p

end Classification.Decimal.Restart

namespace Classification.Decimal
open GateBound

set_option maxHeartbeats 2400000 in
theorem scaleSize (s : Scale) : s.l < s.h := by
  have := s.wide
  have := s.room
  have := s.gap
  have := s.gap'
  have := s.fit
  have e : s.l < s.n := by
    by_cases lo : s.n ≤ s.l
    · have : 10^s.n ≤ 10^s.l := D.pow_mono lo;omega
    omega
  omega

set_option maxHeartbeats 2400000 in
theorem context {s : Scale} {d u : Nat} (big : D.b^D.B ≤ s.h) (hh : 64 ≤ s.h)
    (neg : Negative s.h) (hd : 1 ≤ d ∧ d ≤ 3) (entry : Entry s d u) :
    Scene s.h d u :=
  ⟨hd,hh,⟨big,by change 2+d ≤ 2*9;omega,entry.1⟩,entry,neg⟩

set_option maxHeartbeats 2400000 in
theorem gatePass [Fact OMA.R_mo_385747_R3.H1] {h u n v : Nat} (s : Scene h 1 u)
    (arrive : InGate h u) (hit : Clock.Passes D h 3 u n v) :
    Near h (10^(h-4)) v := by
  have hh := s.height
  have g := transfer s (fun _ => Speed.burst hh) (Restart.relaunch hh) arrive hit
  have : 10^(h/2) ≤ 10^(h-4) := D.pow_mono (by omega : h/2 ≤ h-4)
  unfold Near at *;omega

def FirstTwo := ∃ L, ∀ s : Scale, L ≤ s.l → ∀ u v w,
    Entry s 3 u → Transfer s 2 u v → Transfer s 1 v w → InGate s.h w

set_option maxHeartbeats 2400000 in
theorem entryLaw [Fact OMA.R_mo_385747_R3.H1] (law : FirstTwo) : EntryLaw := by
  obtain ⟨L,g⟩ := law
  obtain ⟨T,neg⟩ := eventually
  refine ⟨L+T+D.b^D.B+64,?_⟩
  intro s level u v w z input a b c
  have := scaleSize s
  have ctx := context (by omega) (by omega) (neg _ (by omega)) (by decide : 1 ≤ 1 ∧ 1 ≤ 3) b.2
  obtain ⟨n,p⟩ := c.1
  exact gatePass ctx (g s (by omega) u v w input a b) p

end Classification.Decimal

namespace Classification.Decimal

end Classification.Decimal

namespace Classification.Decimal.Grid
open Cell

def space (k X : Nat) := X*10^(k+4)
def time (k T : Nat) := T*10^(k+3)
def slack (k : Nat) := 10^(k-9)

def pad (k c : Nat) := 10^(k-(4*c+1))

def budget (c X T Y Z : Nat) :=
  10004*7^(5-c)*((quick 5 Z-quick 5 T)*radixSum^12+den^17) <
    (2108*998*8^(5-c))*radixSum^9*(den^3*(quick 5 Y-quick 5 X))

set_option maxHeartbeats 2400000 in
theorem timeLimit {k Z : Nat} (_hk : 64 ≤ k) (u : Z < 10^5) :
    time k Z+slack k ≤ 10^(8+k) := by
  have h := Nat.mul_le_mul_right (10^(k+3)) u
  rw [Nat.succ_mul,← Nat.pow_add,show 5+(k+3) = 8+k by omega] at h
  have : 10^(k-9) ≤ 10^(k+3) := D.pow_mono (by omega : k-9 ≤ k+3)
  unfold time slack;omega

end Classification.Decimal.Grid

namespace Classification.Decimal.Grid

open Cell Envelope
open Octal.Grid (span join contained)
open Octal.Cell (total constantScale)

variable {p : Nat}

set_option maxHeartbeats 2400000 in
theorem extraWeight {k : Nat} (hk : 12 ≤ k) (hp : p < 10^5) :
    span (wt (5+k)) (p*10^k) (p*10^k+10^(k-12)) ≤ den^17*radixSum^(k-12) := by
  rw [weightWord hp (show 10^(k-12) ≤ 10^k from D.pow_mono (Nat.sub_le k 12))]
  have eq := shortTotal 12 (k-12)
  rw [Nat.add_sub_of_le hk] at eq
  rw [eq,show 17 = 5+12 from rfl,Nat.pow_add den, Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (most hp)

set_option maxHeartbeats 2400000 in
theorem priced {x y k : Nat} (hk : 40 ≤ k) (lt : x < y) (lim : y ≤ 10^5) :
    998*radixSum^k*(den^3*span (wt 5) x y)≤
      1000*span (mass (8+k)) (x*10^k+10^(k-12)) (y*10^k) := by
  have eq (p : Nat) (hp : p ≤ 10^5) : total (wt 8) p = den^3*total (wt 5) p :=
    constantScale (fun _ e => weightLong 3 (Nat.lt_of_lt_of_le e hp))
  have id : span (wt 8) x y = den^3*span (wt 5) x y := by
    rw [span,eq x (by omega),eq y lim,span,Nat.mul_sub]
  rw [← id]
  exact range hk (by decide) lt (by omega)

variable {X T Y Z k c i j x y : Nat}

set_option maxHeartbeats 2400000 in
theorem clockCap (hk : 64 ≤ k) (lt : T ≤ Z) (lim : Z < 10^5) :
    span (wt (8+k)) (time k T) (time k Z+slack k)≤
    (span (wt 5) T Z*radixSum^12+den^17)*radixSum^(k-9) := by
  have u : time k T ≤ time k Z := Nat.mul_le_mul_right _ lt
  rw [join _ u (Nat.le_add_right _ _)]
  have g := extraWeight (k:=k+3) (by omega) lim
  have e := spanScale (k+3) lt (Nat.le_of_lt lim)
  rw [show 5+(k+3) = 8+k by omega,show k+3-12 = k-9 by omega] at g
  rw [show 5+(k+3) = 8+k by omega] at e
  unfold time slack
  rw [e,Nat.add_mul, Nat.mul_assoc (span _ _ _),← Nat.pow_add,show 12+(k-9) = k+3 by omega]
  exact Nat.add_le_add_left g _

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem strict (hk : 64 ≤ k) (lt : X < Y) (lim : Y ≤ 10^5)
    (l : T ≤ Z) (u : Z < 10^5) (b : budget c X T Y Z) :
    10004*7^(5-c)*span (wt (8+k)) (time k T) (time k Z+slack k) <
    goal*8^(5-c)*span (mass (8+k)) (X*10^k+10^(k-12)) (Y*10^k) := by
  unfold budget at b
  rw [quickCorrect (Nat.le_of_lt u),quickCorrect (Nat.le_trans l (Nat.le_of_lt u)),
    quickCorrect lim,quickCorrect (Nat.le_trans (Nat.le_of_lt lt) lim)] at b
  have w := Nat.mul_lt_mul_of_pos_right b
    (Nat.pow_pos (by decide +kernel : 0 < radixSum) (n:=k-9))
  have h := Nat.mul_le_mul_left (2108*8^(5-c)) (priced (by omega : 40 ≤ k) lt lim)
  rw [← Nat.mul_assoc _ 1000,Nat.mul_right_comm 2108 _ 1000,show 2108*1000 = goal by decide] at h
  apply Nat.lt_of_lt_of_le _ h
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (10004*7^(5-c)) (clockCap hk l u))
  rw [Nat.mul_assoc (10004*7^(5-c)),Nat.mul_right_comm (2108*998*8^(5-c)*radixSum^9),
    Nat.mul_assoc (2108*998*8^(5-c)),← Nat.pow_add,show 9+(k-9) = k by omega] at w
  rw [← Nat.mul_assoc (2108*8^(5-c)),← Nat.mul_assoc (2108*8^(5-c)),Nat.mul_right_comm 2108 _ 998]
  exact w

set_option maxHeartbeats 2400000 in
theorem exclude [weightedPassage : Fact OMA.R_mo_385747_R3.H1] (hk : 64 ≤ k) (hc : c ≤ 5) (lt : X < Y) (lim : Y ≤ 10^5)
    (l : T ≤ Z) (u : Z < 10^5) (b : budget c X T Y Z)
    (start : time k T ≤ i) (stop : j ≤ time k Z+slack k)
    (low : x ≤ space k X+slack k) (tag : Tagged c 0 i x)
    (p : Track c 0 i x j y) : y < space k Y := by
  have edge (d : Nat) : space k d = 10000*(d*10^k) := by
    rw [space,show k+4 = 4+k by omega,Nat.pow_add 10 4,Nat.mul_left_comm d]
  have gap : slack k < 10000*10^(k-12) := by
    change 10^(k-9) < 10^4*10^(k-12)
    rw [← Nat.pow_add];exact D.powStrict (by omega)
  rw [edge] at low ⊢
  have room : Y*10^k ≤ 10^(8+k) := by
    rw [Nat.pow_add];exact Nat.mul_le_mul_right _ (by omega)
  by_cases top : 10000*(Y*10^k) ≤ y
  · have cross := Cell.passage weightedPassage.out hc room
      (show x < 10000*(X*10^k+10^(k-12)) by rw [Nat.mul_add];omega)
      (Nat.le_trans stop (Grid.timeLimit hk u)) top tag p
    have larger := Nat.mul_le_mul_left (10004*7^(5-c)) (contained (wt (8+k)) start stop)
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans cross larger) (strict hk lt lim l u b))
  omega

end Classification.Decimal.Grid

namespace Classification.Decimal.Grid
open Envelope

set_option maxHeartbeats 2400000 in
theorem spaceDigits (k X : Nat) : D.s (space k X) = D.s X := by
  have eq : D.s (X*10^(k+4)+0) = D.s X+D.s 0 := D.prefixSum _ _ _ (D.pow_pos _)
  rw [Nat.add_zero,D.s_zero,Nat.add_zero] at eq
  exact eq

set_option maxHeartbeats 2400000 in
theorem below {k X z : Nat} (lim : X ≤ 10^5) (hz : z < space k X) :
    D.s z ≤ 9*(k+9) := by
  have top : space k X ≤ 10^(k+9) := by
    have t := Nat.mul_le_mul_right (10^(k+4)) lim
    rw [← Nat.pow_add,show 5+(k+4) = k+9 by omega] at t
    exact t
  exact D.lowDigits (k+9) _ (Nat.lt_of_lt_of_le hz top)

set_option maxHeartbeats 2400000 in
theorem heavy {Y Z U q c : Nat}
    (cost : D.s Y+c ≤ D.s Z+2 ∧ ∀ t, Z < t → t < U → D.s Y+c ≤ D.s t+1)
    (lo : Z*10^12+1 ≤ q) (hi : q < U*10^12) : D.s Y+c ≤ D.s q+1 := by
  have e : D.s q = D.s (q/10^12)+D.s (q%10^12) := D.splitDigit q 12
  by_cases h : q/10^12 = Z
  · have := D.s_pos (q%10^12) (by omega)
    rw [h] at e;have := cost.1;omega
  have := cost.2 (q/10^12) (by omega) (by omega)
  omega

set_option maxHeartbeats 2400000 in
theorem wait {k Y Z U i j x y c : Nat} (hk : 80 ≤ k) (hc : 2 ≤ c ∧ c ≤ 5)
    (lim : Y ≤ 10^5) (gap : Z < U)
    (cost : D.s Y+c ≤ D.s Z+2 ∧ ∀ t, Z < t → t < U → D.s Y+c ≤ D.s t+1)
    (lo : time k Z+slack k ≤ i) (hi : j ≤ time k U)
    (small : x ≤ space k Y) (tag : Tagged c 0 i x) (p : Track c 0 i x j y) :
    y ≤ space k Y+pad k c := by
  let L := 10^(k-9)
  let B := Z*10^12+1
  let n := U*10^12-B-1
  let u := (k-20)/2
  have size : 3 ≤ u ∧ 2*u+10 ≤ k-9 ∧ k ≤ 2*u+21 := by unfold u;omega
  have big : 300*u+600 < 10^u := Reverse.growth D _ (by omega)
  have cap : 9*(k+9)+c ≤ 10^u := by omega
  have room : B < U*10^12 := by unfold B;omega
  have eq (t : Nat) : time k t = t*10^12*L := by
    unfold time L;rw [Nat.mul_assoc,← Nat.pow_add,show 12+(k-9) = k+3 by omega]
  have start : time k Z+slack k = B*L := by unfold B;rw [eq,Nat.succ_mul];rfl
  have stop : time k U = B*L+(n+1)*L := by
    rw [← Nat.add_mul,show B+(n+1) = U*10^12 by unfold n;omega,eq]
  have blocks (t : Nat) (ht : t ≤ n) :
      Block c 0 (B*L+t*L) L (space k Y+t*0) (10^u) (2*10^(u+4)) (10^u) := by
    rw [Nat.mul_zero,Nat.add_zero,← Nat.add_mul]
    have inner (a r m : Nat) (lt : a < m) (le : r ≤ m-a-1) : a+r < m := by omega
    have digits := heavy cost (Nat.le_add_right B t : Z*10^12+1 ≤ B+t) (inner B t _ room ht)
    apply translate (n:=k-9) (c':=1) (d':=D.s (B+t)+1-(D.s Y+c)) _ _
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
  have : 2*10^(u+4) < pad k c := D.double (by unfold u;omega : u+4 < k-(4*c+1))
  omega

end Classification.Decimal.Grid

namespace Classification.Decimal.Grid
open Cell

structure Arrow (c X T Y U Z : Nat) : Prop where
  grow : X < Y
  range : Y < 10^5
  begins : T ≤ Z
  cut : Z < 10^5
  price : budget c X T Y Z
  waits : U ≤ Z ∨ (D.s Y+c ≤ D.s Z+2 ∧ ∀ t, Z < t → t < U → D.s Y+c ≤ D.s t+1)

def inspect : Nat → Nat → Nat → Nat → Bool
  | 0,l,u,_ => decide (u < l)
  | n+1,l,u,w =>
    decide (u < l) || (decide (w ≤ dig l) && inspect n (l/10+1) (u/10) w)

set_option maxHeartbeats 2400000 in
theorem inspectSound {l u w t n : Nat} (hu : u < 100000)
    (g : inspect n l u w = true) (lo : l ≤ t) (hi : t ≤ u) : w ≤ D.s t := by
  induction n generalizing l u t with
  | zero => rw [inspect,decide_eq_true_eq] at g;omega
  | succ n ih =>
    rw [inspect,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at g
    obtain ⟨e,r⟩ := g.resolve_left (by omega)
    rw [← digEq l (by omega),show D.s l = D.s (l/10)+l%10 from D.s_div _] at e
    rw [show D.s t = D.s (t/10)+t%10 from D.s_div _]
    by_cases first : t/10 = l/10
    · rw [first];omega
    have := ih (by omega) r (by omega : l/10+1 ≤ t/10) (by omega)
    omega

instance {c X T Y Z : Nat} : Decidable (budget c X T Y Z) := by
  unfold budget
  infer_instance

def massTest (c X T Y U Z : Nat) : Bool :=
  decide (X < Y) && decide (Y < 10^5) && decide (T ≤ Z) && decide (Z < 10^5) &&
  decide (U ≤ 10^5) && decide (budget c X T Y Z) &&
  (decide (U ≤ Z) || (decide (dig Y+c ≤ dig Z+2) && inspect 6 (Z+1) (U-1) (dig Y+c-1)))

set_option maxHeartbeats 2400000 in
theorem checked {c X T Y U Z : Nat} (g : massTest c X T Y U Z = true) :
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

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem startFour : massTest 4 0 0 200 300 226 = true := by decide +kernel

end Classification.Decimal.Grid

namespace Classification.Decimal.Grid
open Envelope

variable {c X T Y U Z k i x j y : Nat}

def At (c k i x X T : Nat) :=
  x ≤ space k X+pad k c ∧ ∀ ⦃j y⦄, Track c 0 i x j y →
    j ≤ time k T → y ≤ space k X+pad k c

set_option maxHeartbeats 2400000 in
theorem move [Fact OMA.R_mo_385747_R3.H1] (hk : 80 ≤ k) (hc : 2 ≤ c ∧ c ≤ 5) (tag : Tagged c 0 i x)
    (start : At c k i x X T) (g : Arrow c X T Y U Z) : At c k i x Y U := by
  have lim := Nat.le_of_lt g.range
  have size : pad k c ≤ slack k := D.pow_mono (by omega : k-(4*c+1) ≤ k-9)
  have sx := start.1
  have gap : space k X+slack k < space k Y := by
    have t := Nat.mul_le_mul_right (10^(k+4)) g.grow
    rw [Nat.succ_mul X] at t
    have : 10^(k-9) < 10^(k+4) := D.powStrict (by omega : k-9 < k+4)
    unfold space slack;omega
  have first : ∀ ⦃j y⦄, Track c 0 i x j y → j ≤ time k Z+slack k → y < space k Y := by
    intro j y p hi
    by_cases early : j ≤ time k T
    · have := start.2 p early;omega
    by_cases late : time k T ≤ i
    · exact exclude (by omega : 64 ≤ k) hc.2 g.grow lim g.begins g.cut g.price late hi (by omega) tag p
    obtain ⟨v,b,a⟩ := p.cutAt (by omega : i ≤ time k T) (by omega)
    exact exclude (by omega : 64 ≤ k) hc.2 g.grow lim g.begins g.cut g.price (Nat.le_refl _) hi
      (Nat.le_trans (start.2 b (Nat.le_refl _)) (Nat.add_le_add_left size _)) (b.tagged tag) a
  refine ⟨by omega,?_⟩
  intro j y p hi
  by_cases early : j ≤ time k Z+slack k
  · exact Nat.le_trans (Nat.le_of_lt (first p early)) (Nat.le_add_right _ _)
  have lt : Z < U := by
    by_cases b : U ≤ Z
    · have : time k U ≤ time k Z := Nat.mul_le_mul_right _ b;omega
    omega
  have cost := g.waits.resolve_left (by omega)
  by_cases later : time k Z+slack k ≤ i
  · exact wait hk hc lim lt cost later hi (by omega) tag p
  obtain ⟨v,b,a⟩ := p.cutAt (by omega : i ≤ time k Z+slack k) (by omega)
  exact wait hk hc lim lt cost (Nat.le_refl _) hi
    (Nat.le_of_lt (first b (Nat.le_refl _))) (b.tagged tag) a

abbrev Rows := List (Nat × Nat × Nat)

def verify (c : Nat) : Nat → Nat → Nat → Nat → Rows → Bool
  | X,T,F,G,[] => X==F && T==G
  | X,T,F,G,(Y,U,Z)::rows => massTest c X T Y U Z && verify c Y U F G rows

set_option maxHeartbeats 2400000 in
theorem follow [Fact OMA.R_mo_385747_R3.H1] {F G : Nat} {rows : Rows} (hk : 80 ≤ k) (hc : 2 ≤ c ∧ c ≤ 5)
    (tag : Tagged c 0 i x) (start : At c k i x X T)
    (test : verify c X T F G rows = true) : At c k i x F G := by
  induction rows generalizing X T with
  | nil =>
    simp only [verify,Bool.and_eq_true,beq_iff_eq] at test
    rw [← test.1,← test.2];exact start
  | cons row rest ih =>
    obtain ⟨Y,U,Z⟩ := row
    rw [verify,Bool.and_eq_true] at test
    exact ih (move hk hc tag start (checked test.1)) test.2

set_option maxHeartbeats 2400000 in
theorem initial (small : x ≤ space k X+pad k c) : At c k i x X 0 := by
  refine ⟨small,?_⟩
  intro j y p hi
  rw [time,Nat.zero_mul] at hi
  have := p.time
  rw [p.same (by omega)]
  exact small

end Classification.Decimal.Grid

namespace Classification.Decimal.Grid
open Envelope

set_option maxHeartbeats 2400000 in
theorem slideBlock {k c X V n : Nat} (hk : 84 ≤ k) (hc : 4 ≤ c ∧ c ≤ 5)
    (lim : X+(n+1) ≤ 10000) (cost : ∀ t ≤ n, D.s (V+t) = D.s (X+t)+1)
    (lower : Bound (c-1) 0 (10^(k+4)) (pad k c)
      (10^(k+4)+pad k c) (10^(k+4)+pad k c)) :
    Block c 0 (space k V) ((n+1)*10^(k+4)) (space k X) (pad k c)
      (space k (n+1)+pad k c) (space k (n+1)+pad k c) := by
  have room : 9*(k+9)+c ≤ pad k c := by
    have g : 300*(k-(4*c+1))+600 < 10^(k-(4*c+1)) := Reverse.growth D _ (by omega)
    unfold pad;omega
  have blocks (t : Nat) (ht : t ≤ n) :
      Block c 0 (space k V+t*10^(k+4)) (10^(k+4)) (space k X+t*10^(k+4))
        (pad k c) (10^(k+4)+pad k c) (10^(k+4)+pad k c) := by
    have shift (A : Nat) : space k A+t*10^(k+4) = space k (A+t) := (Nat.add_mul _ _ _).symm
    rw [shift,shift]
    apply translate (Q:=V+t) (n:=k+4) _ _ lower
    · rw [spaceDigits,cost t ht];omega
    intro z hz
    have := below (by omega : X+t ≤ 10^5) hz
    omega
  have g := concat (R:=10^(k+4)) (Nat.le_refl _) blocks
  rw [show space k (n+1) = n*10^(k+4)+10^(k+4) from Nat.succ_mul _ _,Nat.add_assoc]
  exact g

end Classification.Decimal.Grid

namespace Classification.Decimal.Grid

private def compareDigits (X V : Nat) : Nat → Bool
  | 0 => true
  | n+1 => (dig (V+n)==dig (X+n)+1) && compareDigits X V n

set_option maxHeartbeats 2400000 in
private theorem compareDigitsSound {X V n : Nat} (g : compareDigits X V n = true) :
    ∀ t < n, dig (V+t) = dig (X+t)+1 := by
  induction n with
  | zero => intro t h;omega
  | succ n ih =>
    rw [compareDigits,Bool.and_eq_true,beq_iff_eq] at g
    intro t h
    by_cases last : t = n
    · rw [last];exact g.1
    exact ih g.2 t (by omega)

def valid (X T Y U : Nat) : Bool :=
  decide (X < Y) && decide (Y ≤ 10000) && decide (U ≤ 100000) &&
    (U==10*(T/10+(Y-X))) && compareDigits X (T/10) (Y-X)

set_option maxHeartbeats 2400000 in
theorem validSound {X T Y U : Nat} (g : valid X T Y U = true) :
    X < Y ∧ Y ≤ 10000 ∧ U = 10*(T/10+(Y-X)) ∧
      ∀ t < Y-X, D.s (T/10+t) = D.s (X+t)+1 := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at g
  obtain ⟨⟨⟨⟨lt,lim⟩,top⟩,eq⟩,digits⟩ := g
  refine ⟨lt,lim,eq,?_⟩
  intro t ht
  rw [digEq (T/10+t) (by omega),digEq (X+t) (by omega)]
  exact compareDigitsSound digits t ht

end Classification.Decimal.Grid

namespace Classification.Decimal.Grid
open Envelope

variable {c k X T Y U i x : Nat}

def UnitWord (c k : Nat) := Bound c 0 (10^(8+k)) (pad k c)
  (10^(8+k)+pad k c) (10^(8+k)+pad k c)

set_option maxHeartbeats 2400000 in
theorem slide (hk : 84 ≤ k) (hc : 4 ≤ c ∧ c ≤ 5) (tag : Tagged c 0 i x)
    (start : At c k i x X T) (g : valid X T Y U = true) (low : UnitWord (c-1) (k-4)) :
    At c k i x Y U := by
  obtain ⟨lt,lim,stop,cost⟩ := validSound g
  let n := Y-X-1
  have dif : Y-X = n+1 := by unfold n;omega
  have add : Y = X+(n+1) := by omega
  have eq : space k Y = space k X+space k (n+1) := by rw [add,space,Nat.add_mul];rfl
  have clock (v : Nat) : time k (10*v) = space k v := by
    rw [time,space,Nat.mul_comm 10 v,Nat.mul_assoc,← Nat.pow_succ']
  have beginAt : space k (T/10) ≤ time k T := by
    rw [← clock];exact Nat.mul_le_mul_right _ (by omega : 10*(T/10) ≤ T)
  have endAt : time k U = space k (T/10)+(n+1)*10^(k+4) := by
    rw [stop,dif,clock,space,Nat.add_mul];rfl
  unfold UnitWord at low
  have size : pad (k-4) (c-1) = pad k c := by unfold pad;congr 1;omega
  rw [size,show 8+(k-4) = k+4 by omega] at low
  have p := slideBlock hk hc (by omega : X+(n+1) ≤ 10000)
    (V:=T/10) (fun t b => cost t (by omega)) low
  have sx := start.1
  refine ⟨by rw [eq];omega,?_⟩
  intro j y r hi
  rw [endAt] at hi
  rw [eq,Nat.add_assoc]
  by_cases early : j ≤ time k T
  · have := start.2 r early;omega
  by_cases late : space k (T/10) ≤ i
  · exact (p late hi sx tag r).1
  obtain ⟨z,b,a⟩ := r.cutAt (by omega : i ≤ space k (T/10)) (by omega)
  exact (p (Nat.le_refl _) hi (start.2 b beginAt) (b.tagged tag) a).1

def test (c : Nat) : Nat → Nat → Nat → Nat → Rows → Bool
  | X,T,F,G,[] => X==F && T==G
  | X,T,F,G,(Y,U,Z)::rows =>
    (if Z = 0 then valid X T Y U else massTest c X T Y U Z) && test c Y U F G rows

set_option maxHeartbeats 2400000 in
theorem walk [Fact OMA.R_mo_385747_R3.H1] {F G : Nat} {rows : Rows} (hk : 84 ≤ k) (hc : 4 ≤ c ∧ c ≤ 5)
    (tag : Tagged c 0 i x) (start : At c k i x X T) (low : UnitWord (c-1) (k-4))
    (ok : test c X T F G rows = true) : At c k i x F G := by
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

set_option maxHeartbeats 2400000 in
theorem unitOfRoute (g : ∀ i x, x ≤ pad k c → Tagged c 0 i x → At c k i x 10000 100000) :
    UnitWord c k := by
  intro i j x y time' small tag path
  have endAt : time k 100000 = 10^(8+k) := by
    change 10^5*10^(k+3) = _
    rw [← Nat.pow_add,show 5+(k+3) = 8+k by omega]
  have level : space k 10000 = 10^(8+k) := by
    change 10^4*10^(k+4) = _
    rw [← Nat.pow_add,show 4+(k+4) = 8+k by omega]
  have b := (g i x small tag).2 path (by rwa [endAt])
  rw [level] at b
  exact ⟨b,fun _ => b⟩

end Classification.Decimal.Grid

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

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem threeOK : verify 3 0 0 10000 100000 three = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem fourOK : test 4 0 0 10000 100000 four = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem fiveOK : test 5 61 0 6404 20001 five = true := by decide +kernel

set_option maxHeartbeats 2400000 in
theorem unitThree [Fact OMA.R_mo_385747_R3.H1] {k : Nat} (hk : 80 ≤ k) : UnitWord 3 k := by
  apply unitOfRoute
  intro i x small tag
  have a : At 3 k i x 0 0 := initial (by rw [space,Nat.zero_mul,Nat.zero_add];exact small)
  exact follow hk (by decide) tag a threeOK

set_option maxHeartbeats 2400000 in
theorem unitFour [Fact OMA.R_mo_385747_R3.H1] {k : Nat} (hk : 84 ≤ k) : UnitWord 4 k := by
  apply unitOfRoute
  intro i x small tag
  have a : At 4 k i x 0 0 := initial (by rw [space,Nat.zero_mul,Nat.zero_add];exact small)
  exact walk hk (by decide) tag a (unitThree (by omega)) fourOK

set_option maxHeartbeats 2400000 in
theorem limitFive [Fact OMA.R_mo_385747_R3.H1] {k i x : Nat} (hk : 88 ≤ k) (small : x ≤ space k 61+pad k 5) (tag : Tagged 5 0 i x) :
    At 5 k i x 6404 20001 :=
  walk (by omega) (by decide) tag (initial small) (unitFour (by omega)) fiveOK

end Classification.Decimal.Grid

namespace Classification.Decimal.GateBound

open Clock Ascend

set_option maxHeartbeats 2400000 in
private theorem addPrefix {k m t : Nat} (hk : k < 10) (lt : t < (10-k)*10^m) :
    D.s (k*10^m+t) = k+D.s t := by
  have q : t/10^m < 10-k := (Nat.div_lt_iff_lt_mul (D.pow_pos m)).mpr lt
  have split : D.s t = D.s (t/10^m)+D.s (t%10^m) := D.splitDigit t m
  have f : D.s ((k+t/10^m)*10^m+t%10^m) = D.s (k+t/10^m)+D.s (t%10^m) :=
    D.prefixSum _ m _ (Nat.mod_lt _ (D.pow_pos m))
  rw [Nat.add_mul,Nat.add_assoc,Nat.mul_comm (t/10^m),Nat.div_add_mod,
    D.small (k+t/10^m) (by change _ < 10;omega)] at f
  rw [f,split,D.small (t/10^m) (by change _ < 10;omega),Nat.add_assoc]

set_option maxHeartbeats 2400000 in
private theorem noRepeatPath {h d u J i r x j y : Nat} (s : Scene h d u)
    (none : ∀ t, J ≤ t → t < 10^h → ¬RepeatAt h (2+d) u t)
    (hi : J ≤ i) (p : Run D h (2+d) u i r x)
    (path : Path (2+d) i x j y) (time : j ≤ 10^h) :
    Run D h (2+d) u j r y := by
  induction path with
  | refl => exact p
  | @step t v w k z eq rest ih =>
    have := rest.order
    have lt : t < 10^h := by omega
    have ok := (safe D s.setup.large (fits D s.setup) s.setup.init p lt).1
    have small : trial D h (2+d) t v < ((10^h:Nat):Int) := by
      apply Classical.byContradiction
      intro bad
      exact none t hi lt ⟨r,v,p,by omega⟩
    have next : Run D h (2+d) u (t+1) r w := by
      have rule : trial D h (2+d) t v = (w:Int) := by
        rw [trial,if_pos (by omega),Int.toNat_natCast];omega
      rw [← rule]
      exact .advance p ok small
    exact ih (by omega) next time

set_option maxHeartbeats 2400000 in
theorem reachHigh {h d u k : Nat} (s : Scene h d u)
    (casesK : (d = 2 ∧ k = 1) ∨ (d = 3 ∧ k = 3))
    (sparse : ∀ c u i r w, Clock.Setup D h c u → i+1 < 10^h →
      Clock.Run D h c u i r w → w < 0 → 8*(D.s (i+1)+D.s (i+2)+2) ≤ 9*h →
      (∃ z, Clock.Run D h c u (i+1) r z ∧ 0 ≤ z) ∨
      (∃ z, Clock.Run D h c u (i+2) r z ∧ (9*h:Nat) ≤ 4*z))
    (none : ∀ i, k*10^(h-1) ≤ i → i < 10^h → ¬RepeatAt h (2+d) u i) :
    ∃ i r x, k*10^(h-1) ≤ i ∧ i ≤ 10^h ∧ (10-k)*10^(h-1) ≤ x ∧ Clock.Run D h (2+d) u i r (x:Nat) := by
  let J := k*10^(h-1)
  let T := (10-k)*10^(h-1)
  let b := 2+d-k
  have hh := s.height
  have hk : k < 10 := by omega
  have hb : 2 ≤ b ∧ b ≤ 5 := by unfold b;omega
  have size : 100 ≤ 10^(h-1) := D.pow_mono (by omega : 2 ≤ h-1)
  have big : 100 ≤ T := Nat.le_trans size (Nat.le_mul_of_pos_left _ (by omega))
  have total : J+T = 10^h := by
    unfold J T
    rw [← Nat.add_mul,Nat.add_sub_of_le (by omega : k ≤ 10),← Nat.pow_succ',
      show (h-1).succ = h by omega]
  have digitJ : D.s J = k := by
    have g := addPrefix (m:=h-1) hk (t:=0) (by change 0 < T;omega)
    rw [Nat.add_zero,D.s_zero,Nat.add_zero] at g
    exact g
  have clk (t : Nat) (lt : t < T) : D.s (J+t) = D.s J+D.s t := by
    rw [digitJ];exact addPrefix hk lt
  obtain ⟨r,_,w,p⟩ := visit D s.setup (by omega : J < 10^h)
  have ready : ∃ i x : Nat, i ≤ 2 ∧ (i = 2 → 10 ≤ x) ∧ Run D h (2+d) u (J+i) r x := by
    by_cases neg : w < 0
    · have cheap : 8*(D.s (J+1)+D.s (J+2)+2) ≤ 9*h := by
        rw [clk 1 (by omega),clk 2 (by omega),digitJ,D.small 1 (by decide),D.small 2 (by decide)]
        omega
      rcases sparse _ _ _ _ _ s.setup (by omega) p neg cheap with ⟨z,q,sz⟩|⟨z,q,sz⟩
      · exact ⟨1,z.toNat,by decide,by omega,by rw [Int.toNat_of_nonneg sz];exact q⟩
      exact ⟨2,z.toNat,by decide,by omega,by rw [Int.toNat_of_nonneg (by omega : 0 ≤ z)];exact q⟩
    exact ⟨0,w.toNat,by decide,by omega,by rw [Int.toNat_of_nonneg (by omega : 0 ≤ w)];exact p⟩
  obtain ⟨i,x,hi,good,q⟩ := ready
  have ph : allowed b i x = true := by
    have tag := runTag s q (by omega)
    rw [Int.toNat_natCast] at tag
    have := residue J
    unfold Envelope.Tagged Envelope.phase at tag
    unfold allowed b
    rw [decide_eq_true_eq];omega
  have div : 100 ∣ T :=
    Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 10 (by omega : 2 ≤ h-1)) _
  obtain ⟨j,y,time,high,path⟩ := alignedLower hb div (by omega) hi ph (fun e => .inr (good e))
  have price : b+D.s J = 2+d+D.s 0 := by rw [D.s_zero];unfold b;omega
  obtain ⟨l,z,hz,up,t⟩ := Speed.translate price clk
    (by intro v _;simp only [Nat.zero_add,D.s_zero]) path time high
  rw [Nat.zero_add] at up t
  rw [total] at hz
  have := t.order
  exact ⟨l,r,z,by change J ≤ l;omega,hz,up,noRepeatPath s none (by change J ≤ J+i;omega) q t hz⟩

end Classification.Decimal.GateBound

namespace Classification.Decimal.GateBound
open Clock Envelope Ascend

variable {h c u i j k r x y : Nat} {w z : Int}

set_option maxHeartbeats 2400000 in
theorem runUnique (p : Run D h c u i r w) (q : Run D h c u j k z)
    (time : i+r = j+k) : i = j ∧ r = k ∧ w = z := by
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

set_option maxHeartbeats 2400000 in
theorem runOrder (p : Run D h c u i r w) (q : Run D h c u j k z)
    (time : i+r ≤ j+k) : i ≤ j ∧ r ≤ k := by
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

set_option maxHeartbeats 2400000 in
private theorem splitSix (m : Nat) (z : Nat) (lt : z < 4*10^m) :
    D.s (6*10^m+z) = 6+D.s z := by
  let q := z/10^m
  let r := z%10^m
  have pos : 0 < 10^m := D.pow_pos _
  have high : q < 4 := (Nat.div_lt_iff_lt_mul pos).mpr lt
  have lo : r < 10^m := Nat.mod_lt _ pos
  have eq : q*10^m+r = z := by unfold q r;rw [Nat.mul_comm,Nat.div_add_mod]
  have a : D.s ((6+q)*10^m+r) = D.s (6+q)+D.s r := D.prefixSum _ _ _ lo
  have b : D.s (q*10^m+r) = D.s q+D.s r := D.prefixSum _ _ _ lo
  rw [← eq,← Nat.add_assoc,← Nat.add_mul,a,b,D.small q (by change q < 10;omega),
    D.small (6+q) (by change 6+q < 10;omega),Nat.add_assoc]

set_option maxHeartbeats 2400000 in
theorem approachSix (hh : 64 ≤ h) (c : Nat) (near : 6*10^(h-1) ≤ x+81*h+1) :
    ∃ i z, i ≤ 11 ∧ 6*10^(h-1) ≤ z ∧ Path c 0 x i z := by
  let Q := 10^(h-1)
  have big : 300*(h-1)+600 < Q := Reverse.growth D _ (by omega)
  suffices go : ∀ n i z, i+n = 11 → 6*Q ≤ z+81*h+1 → 6*Q ≤ z+n*(8*h-13) →
      ∃ j y, j ≤ 11 ∧ 6*Q ≤ y ∧ Path c i z j y from go 11 0 x rfl near (by change 6*Q ≤ _ at near;omega)
  intro n
  induction n with
  | zero =>
    intro i z time _ enough
    rw [Nat.zero_mul] at enough
    exact ⟨i,z,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    intro i z time close enough
    rw [Nat.succ_mul n] at enough
    by_cases hit : 6*Q ≤ z
    · exact ⟨i,z,by omega,hit,.refl _ _⟩
    let r := 6*Q-1-z
    have hr : r ≤ 81*h := by unfold r;omega
    have d := Speed.shortDigits hh hr
    have e := Ascend.leftDigits (m:=h-1) (Nat.dvd_mul_left Q 6)
      (by omega : 0 < 6*Q) (show r < Q by omega)
    rw [show 6*Q-1-r = z by unfold r;omega] at e
    have : D.s (6*Q-1) = 9*(h-1)+5 := by
      have g : D.s (5*Q+(Q-1)) = D.s 5+D.s (Q-1) :=
        D.prefixSum 5 (h-1) _ (by change Q-1 < Q;omega)
      have f : D.s (Q-1-0)+D.s 0 = 9*(h-1) := D.complement _ _ (D.pow_pos _)
      rw [Nat.sub_zero,D.s_zero,Nat.add_zero] at f
      rw [show 6*Q-1 = 5*Q+(Q-1) by omega,g,f,D.small 5 (by decide),Nat.add_comm]
    have : D.s i ≤ 9 := D.lowInclusive (u:=1) (by decide) (by change i ≤ 10;omega)
    let w := z+D.s z+c-D.s i
    have eq : w+D.s i = z+D.s z+c := by unfold w;omega
    have : z+(8*h-13) ≤ w := by omega
    obtain ⟨j,y,lim,high,p⟩ := ih (i+1) w (by omega) (by omega) (by omega)
    exact ⟨j,y,lim,high,.step eq p⟩

set_option maxHeartbeats 2400000 in
theorem firstFour (s : Scene h 2 u) (input : u ≤ 4*10^(h-1)+81*h) :
    ∃ j, j < 10^(h-1) ∧ RepeatAt h 4 u j := by
  have hh := s.height
  let Q := 10^(h-1)
  have grow : 300*(h-1)+600 < Q := Reverse.growth D _ (by omega)
  let T := 4*10^(h-2)
  have pow : 10^h = 10*Q := by unfold Q;rw [← Nat.pow_succ',show (h-1).succ = h by omega]
  have q : Q = 10*10^(h-2) := by unfold Q;rw [← Nat.pow_succ',show (h-2).succ = h-1 by omega]
  have big : 0 < 10^(h-2) := D.pow_pos _
  have align : 1000 ∣ T := Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 10 (by omega : 3 ≤ h-2)) 4
  let x := 10^h-1-u
  have near : 6*Q ≤ x+81*h+1 := by change u ≤ 4*Q+81*h at input;unfold x;omega
  have run : Run D h 4 u 0 0 x := by
    change u ≤ 4*Q+81*h at input
    rw [show (x:Int) = ((10^h:Nat):Int)-1-u by unfold x;omega]
    exact .init
  obtain ⟨i,b,time,high,pre⟩ := approachSix hh 4 near
  obtain ⟨j,y,lim,top,p⟩ := Speed.ten (by decide : 10 ≤ 10) align
    (by unfold T;omega) time (b-6*Q)
  have charge : 10+D.s 0 = 4+D.s (6*Q) := by
    have e := splitSix (h-1) 0 (by have : 0 < Q := D.pow_pos _;change 0 < 4*Q;omega)
    rw [Nat.add_zero] at e
    unfold Q;omega
  have sep (z : Nat) (lt : z < 4*Q) : D.s (6*Q+z) = D.s (6*Q)+D.s z := by
    rw [splitSix (h-1) z lt]
    rw [D.s_zero] at charge
    omega
  obtain ⟨l,v,hlim,up,path⟩ := Speed.translate charge (by intro _ _;rw [Nat.zero_add,D.s_zero,Nat.zero_add])
    sep p lim (by unfold T at top;omega)
  rw [Nat.add_sub_of_le high,Nat.zero_add] at path
  have small : T < Q := by unfold T;omega
  obtain ⟨k,_,lt,_,_,rep⟩ := truncate s run (pre.trans path) (by omega) (by omega)
  exact ⟨k,by omega,rep⟩

set_option maxHeartbeats 2400000 in
private theorem modestFour (s : Scene h 2 u) (run : Run D h 4 u i r w)
    (small : 0 < r ∨ 10^h ≤ u+10^(h/2)) (pos : 0 ≤ w) :
    ∃ k x, x ≤ 10^(h/2) ∧ Tagged 4 0 k x ∧ Track 4 0 k x i w.toNat := by
  have room := (size h s.height).2.2.2.1
  induction run with
  | init =>
    have p : Run D h 4 u 0 0 ((10^h:Nat)-1-(u:Int)) := .init
    change 0 ≤ ((10^h:Nat)-1-(u:Int)) at pos
    refine ⟨_,_,?_,runTag s p pos,.start⟩
    omega
  | @repeatRow t r z past ok big _ =>
    have b : trial D h 4 t z-(10^h:Nat) < ((9*h+4:Nat):Int) :=
      (repeatSmall D (fits D s.setup) ok big).2.2.1
    refine ⟨_,_,?_,runTag s (.repeatRow past ok big) pos,.start⟩
    change (trial D h 4 t z-(10^h:Nat)).toNat ≤ _
    omega
  | @advance t r z past ok lt ih =>
    let y := trial D h 4 t z
    change 0 ≤ y at pos
    by_cases nonneg : 0 ≤ z
    · obtain ⟨k,x,hx,tag,p⟩ := ih small nonneg
      have eq : y = z+D.s z.toNat+(4:Nat)-D.s t := by unfold y;rw [trial,if_pos nonneg]
      refine ⟨k,x,hx,tag,.step p ?_ ?_⟩
      · change y.toNat+D.s t+0 ≤ _;omega
      change Envelope.phase 4 0 (t+1) y.toNat = _
      have := residue z.toNat
      have := residue t
      unfold Envelope.phase;omega
    have eq : y = z+(9*h:Nat)+(4:Nat)-D.s (-1-z).toNat-D.s (t+1) := by
      unfold y;rw [trial,if_neg nonneg];rfl
    exact ⟨t+1,y.toNat,by omega,runTag s (.advance past ok lt) pos,.start⟩

set_option maxHeartbeats 2400000 in
theorem quietFour {h u : Nat} (s : Scene h 2 u)
    (wait : Envelope.Delay 4 0 (10^(h/2)) (10^h) (late h 2))
    (input : u ≤ 4*10^(h-1)+81*h ∨ 10^h ≤ u+10^(h/2)) :
    ∀ i, 10^(h-1) ≤ i → i < late h 2 → ¬ RepeatAt h 4 u i := by
  intro i lo hi rep
  obtain ⟨r,z,run,high⟩ := rep
  have hh := s.height
  have lim : late h 2 ≤ 10^h := by
    have e : 10^8*10^(h-8) = 10^h := by rw [← Nat.pow_add,Nat.add_sub_of_le (by omega : 8 ≤ h)]
    unfold late
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 2*10^7+1 ≤ 10^8)) (Nat.le_of_eq e)
  have small : 0 < r ∨ 10^h ≤ u+10^(h/2) := by
    rcases input with early|right
    · obtain ⟨j,hj,hit⟩ := firstFour s early
      obtain ⟨n,x,_,p⟩ := reset s hit (by omega)
      rcases Nat.le_total (j+(n+1)) (i+r) with before|after
      · have := runOrder p run before
        omega
      have := runOrder run p after
      omega
    exact .inr right
  have ok := (safe D s.setup.large (fits D s.setup) s.setup.init run (by change i < 10^h;omega)).1
  have pos := (repeatSmall D (fits D s.setup) ok high).1
  obtain ⟨k,x,hx,tag,p⟩ := modestFour s run small pos
  let b := trial D h 4 i z
  have eq : b = z+D.s z.toNat+(4:Nat)-D.s i := by unfold b;rw [trial,if_pos pos]
  change ((10^h:Nat):Int) ≤ b at high
  have q : Track 4 0 k x (i+1) b.toNat := by
    apply Track.step p (by omega)
    have := residue z.toNat
    have := residue i
    unfold Envelope.phase;omega
  have := wait hi hx tag q
  omega

end Classification.Decimal.GateBound

namespace Classification.Decimal.GateBound
open Clock

set_option maxHeartbeats 2400000 in
theorem retainFixed : ∃ L, ∀ h ≥ L, ∀ {d u J i r x j : Nat},
    Scene h d u → 81*h ≤ J → J ≤ 10^h → D.s (10^h-J) ≤ 17 →
    i ≤ j → j ≤ 10^h → J ≤ x → Run D h (2+d) u i r (x:Nat) →
    (∀ t z, i ≤ t → t < j → Run D h (2+d) u t r z →
      trial D h (2+d) t z < ((10^h:Nat):Int)) →
    ∃ y : Nat, Run D h (2+d) u j r (y:Nat) ∧ J ≤ y+11*h := by
  obtain ⟨T,sharp⟩ := Reverse.sharp D 17 1
  refine ⟨T+64,?_⟩
  intro h hh d u J i r x j s large size digits order time high p quiet
  obtain ⟨E,lim,rev⟩ := sharp (9*h) (by omega)
  change 10*E ≤ 9*h at lim
  obtain ⟨f,b⟩ := rev 17 (by decide)
  suffices g : ∀ t, i ≤ t → t ≤ j → ∃ z : Nat, Run D h (2+d) u t r (z:Nat) ∧
      J ≤ z+1+f (10^h-t) by
    obtain ⟨y,path,bound⟩ := g j order (Nat.le_refl _)
    have := (b (10^h-j)).2.1
    exact ⟨y,path,by omega⟩
  intro t
  induction t with
  | zero =>
    intro lo _
    have e : i = 0 := by omega
    rw [e] at p
    exact ⟨x,p,by omega⟩
  | succ t ih =>
    intro lo hi
    by_cases e : i = t+1
    · rw [e] at p
      exact ⟨x,p,by omega⟩
    obtain ⟨z,path,low⟩ := ih (by omega) (by omega)
    let n := 10^h-(t+1)
    have clock : D.s t+D.s n = 9*h := by
      have w : D.s (10^h-1-n)+D.s n = 9*h :=
        D.complement h n (by change n < 10^h;unfold n;omega)
      rw [show 10^h-1-n = t by unfold n;omega] at w
      exact w
    rw [show 10^h-t = n+1 by unfold n;omega] at low
    have fit : z < 10^h := by
      have w : (z:Int) < ((10^h:Nat):Int) := runHigh D (fits D s.setup) path
      omega
    have keep : J+D.s t ≤ z+D.s z+(2+d)+1+f n := by
      by_cases reached : J ≤ z
      · have := (b n).1;omega
      let a := J-1-z
      have le : a ≤ f (n+1) := by unfold a;omega
      have next := (b n).2.2 a le (by intro bad;cases bad)
      unfold ZeroCycle.Short.Radix.F at next
      have comp : D.s (10^h-1-z)+D.s z = 9*h := D.complement h z fit
      rw [show 10^h-1-z = 10^h-J+a by unfold a;omega] at comp
      have := D.subadd (10^h-J) a
      unfold a at *;omega
    have fn := (b n).2.1
    let y := z+D.s z+(2+d)-D.s t
    have out : trial D h (2+d) t z = (y:Int) := by
      rw [trial,if_pos (by omega),Int.toNat_natCast]
      unfold y;omega
    have small : trial D h (2+d) t z < ((10^h:Nat):Int) := quiet t z (by omega) hi path
    refine ⟨y,?_,by change J ≤ y+1+f n;unfold y;omega⟩
    rw [← out]
    exact .advance path (by change -((10^h:Nat):Int) ≤ (z:Int) ∧ (z:Int) < ((10^h:Nat):Int);omega) small

set_option maxHeartbeats 2400000 in
private theorem endValue {h d u i r n v : Nat} {w : Int} (s : Scene h d u)
    (last : i = 10^h) (high : ((9*h+5:Nat):Int) ≤ w)
    (p : Run D h (2+d) u i r w) (pass : Passes D h (2+d) u n v) :
    (v:Int)+1+w = ((10^h:Nat):Int) := by
  have coeff : 2+d ≤ 5 := by have := s.stage;omega
  cases p with
  | init => have : 0 < 10^h := D.pow_pos _;omega
  | repeatRow _ ok big =>
    have small := (repeatSmall D (fits D s.setup) ok big).2.2.1
    change _ < ((9*h+(2+d):Nat):Int) at small
    omega
  | @advance t r z past _ small =>
    rw [identify D s.setup last past small pass]
    have good : 0 ≤ z := by
      by_cases neg : z < 0
      · rw [trial,if_neg (by omega : ¬0 ≤ z)] at high
        change _ ≤ z+(9*h:Nat)+(2+d:Nat)-D.s (-1-z).toNat-D.s (t+1) at high
        omega
      omega
    have cost : D.s t = 9*h := by
      have g : D.s (10^h-1-0)+D.s 0 = 9*h := D.complement h 0 (D.pow_pos _)
      rw [show 10^h-1-0 = t by omega,D.s_zero,Nat.add_zero] at g
      exact g
    change trial D h (2+d) t z < ((10^h:Nat):Int) at small
    rw [output,if_neg (by omega : ¬z < 0)]
    rw [trial,if_pos good,cost] at small ⊢
    change ((((10^h:Nat):Int)-1-z-D.s z.toNat-(2+d:Nat)+(9*h:Nat)).toNat:Int)+1+_ = _
    omega

set_option maxHeartbeats 2400000 in
theorem retainTo : ∃ L, ∀ h ≥ L, ∀ {d u J i r x j : Nat},
    Scene h d u → 81*h ≤ J → J ≤ 10^h → D.s (10^h-J) ≤ 17 →
    i ≤ j → j ≤ 10^h → J ≤ x → Run D h (2+d) u i r (x:Nat) →
    (∀ t, i ≤ t → t < j → ¬ RepeatAt h (2+d) u t) →
    ∃ y : Nat, Run D h (2+d) u j r (y:Nat) ∧ J ≤ y+81*h := by
  obtain ⟨L,keep⟩ := retainFixed
  refine ⟨L,?_⟩
  intro h hh d u J i r x j s large size digits order time high p quiet
  obtain ⟨y,q,lim⟩ := keep h hh s large size digits order time high p (fun t z lo hi run => by
    by_cases a : (10^h:Nat) ≤ trial D h (2+d) t z
    · exact False.elim (quiet t lo hi ⟨r,z,run,a⟩)
    omega)
  exact ⟨y,q,by omega⟩

set_option maxHeartbeats 2400000 in
theorem retainHigh : ∃ L, ∀ h ≥ L, ∀ {d u k i r x n v : Nat},
    Scene h d u → ((d = 2 ∧ k = 1) ∨ (d = 3 ∧ k = 3)) → i ≤ 10^h →
    (10-k)*10^(h-1) ≤ x → Run D h (2+d) u i r (x:Nat) →
    (∀ j, i ≤ j → j < 10^h → ¬ RepeatAt h (2+d) u j) →
    Passes D h (2+d) u n v → v ≤ k*10^(h-1)+81*h := by
  obtain ⟨L,keep⟩ := retainTo
  refine ⟨L,?_⟩
  intro h hl d u k i r x n v s choice time high p quiet pass
  have hh := s.height
  let Q := 10^(h-1)
  let J := (10-k)*Q
  have pow : 10^h = 10*Q := by unfold Q;rw [← Nat.pow_succ',show (h-1).succ = h by omega]
  have grow : 300*(h-1)+600 < Q := Reverse.growth D _ (by omega)
  have a : 7*Q ≤ J := Nat.mul_le_mul_right Q (by omega)
  have b : J+k*Q = 10^h := by
    unfold J
    rw [← Nat.add_mul,Nat.sub_add_cancel (by omega : k ≤ 10),pow]
  have digits : D.s (10^h-J) ≤ 17 := by
    have g : D.s (k*Q+0) = D.s k+D.s 0 := D.prefixSum k (h-1) 0 (D.pow_pos _)
    rw [Nat.add_zero,D.s_zero,Nat.add_zero,D.small k (by change k < 10;omega)] at g
    rw [show 10^h-J = k*Q by omega,g]
    omega
  obtain ⟨y,path,low⟩ := keep h hl s (by omega) (by omega) digits time (Nat.le_refl _)
    high p quiet
  have last := endValue s rfl (by omega) path pass
  change v ≤ k*Q+81*h
  omega

end Classification.Decimal.GateBound

namespace Classification.Decimal.GateBound
open Clock

def Quiet (h d k u : Nat) :=
  ∀ i, k*10^(h-1) ≤ i → i < late h d → ¬RepeatAt h (2+d) u i

def Band (h k v : Nat) := v ≤ k*10^(h-1)+81*h ∨ 10^h ≤ v+10^(h/2)

set_option maxHeartbeats 2400000 in
theorem quietResult : ∃ L, ∀ h ≥ L, ∀ {d k u n v : Nat}, Scene h d u →
    ((d = 2 ∧ k = 1) ∨ (d = 3 ∧ k = 3)) → Quiet h d k u →
    Passes D h (2+d) u n v → Band h k v := by
  obtain ⟨A,keep⟩ := retainHigh
  obtain ⟨B,recov⟩ := recoverTwo D
  refine ⟨A+B,?_⟩
  intro h hh d k u n v s casesK quiet hit
  by_cases some : ∃ i, late h d ≤ i ∧ i < 10^h ∧ RepeatAt h (2+d) u i
  · obtain ⟨i,t,lt,r⟩ := some
    have g := lateRepeat s r t lt hit
    unfold Near at g
    unfold Band;omega
  have none (i : Nat) (lo : k*10^(h-1) ≤ i) (lt : i < 10^h) : ¬RepeatAt h (2+d) u i := by
    by_cases early : i < late h d
    · exact quiet i lo early
    exact fun r => some ⟨i,by omega,lt,r⟩
  obtain ⟨i,r,x,lo,hi,top,p⟩ := reachHigh s casesK (recov h (by omega)) none
  exact .inl (keep h (by omega) s casesK hi top p (fun j t => none j (by omega)) hit)

def FourDelay (h : Nat) :=
  Envelope.Delay 4 0 (10^(h/2)) (10^h) (late h 2)

def FourInput (h u : Nat) := u ≤ 4*10^(h-1)+81*h ∨ 10^h ≤ u+10^(h/2)

set_option maxHeartbeats 2400000 in
theorem fromFiveBand {h v : Nat} (hh : 64 ≤ h) (g : Band h 3 v) : FourInput h v := by
  have : 300*(h-1)+600 < 10^(h-1) := Reverse.growth D _ (by omega)
  unfold Band at g
  unfold FourInput;omega

set_option maxHeartbeats 2400000 in
theorem fourResult : ∃ L, ∀ h ≥ L, FourDelay h → ∀ {u n v : Nat}, Scene h 2 u →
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

namespace Classification.Decimal.GateBound
open Clock Envelope

def SmallFive (h : Nat) :=
  Delay 5 0 (61*10^(h-4)) (9*10^(h-1)) (2*10^(h-1)+10^(h-8))

variable {h u i j k r : Nat} {w z : Int}

set_option maxHeartbeats 2400000 in
private theorem rowFive {m t : Nat} (lo : 10^m ≤ t) (hi : t < 10*10^m) :
    D.s t = D.s (t-10^m)+1 := by
  let q := t/10^m
  let v := t%10^m
  have pos : 0 < 10^m := D.pow_pos _
  have a : q < 10 := (Nat.div_lt_iff_lt_mul pos).mpr hi
  have b : v < 10^m := Nat.mod_lt _ pos
  have eq : q*10^m+v = t := by unfold q v;rw [Nat.mul_comm,Nat.div_add_mod]
  have nz : 0 < q := by
    apply Nat.pos_of_ne_zero
    intro e
    rw [e,Nat.zero_mul] at eq;omega
  have eq' : (q-1)*10^m+v = t-10^m := by
    rw [Nat.sub_mul,Nat.one_mul]
    have := Nat.le_mul_of_pos_left (10^m) nz
    omega
  have f : D.s (q*10^m+v) = D.s q+D.s v := D.prefixSum q m v b
  have g : D.s ((q-1)*10^m+v) = D.s (q-1)+D.s v := D.prefixSum _ m v b
  rw [eq,D.small q a] at f
  rw [eq',D.small (q-1) (by change _ < 10;omega)] at g
  omega

private def Segment (h j : Nat) (z : Int) :=
  ∃ t x, x ≤ 61*10^(h-4) ∧ Tagged 5 0 t x ∧
    Track 5 0 t x (j-10^(h-1)) (z.toNat-10^(h-1))

set_option maxHeartbeats 2400000 in
private theorem startSegment (s : Scene h 3 u) (p : Run D h 5 u j k z)
    (lo : 10^(h-1) ≤ j) (top : 10^(h-1) ≤ z.toNat)
    (small : z.toNat ≤ 10^(h-1)+61*10^(h-4)) : Segment h j z := by
  have : 0 < 10^(h-1) := D.pow_pos _
  have tag := runTag s p (by omega)
  refine ⟨j-10^(h-1),z.toNat-10^(h-1),by omega,?_,.start⟩
  unfold Tagged Envelope.phase at tag ⊢
  omega

set_option maxHeartbeats 2400000 in
private theorem nextSegment (lo : 10^(h-1) ≤ j) (hi : j < 10*10^(h-1))
    (top : 10^(h-1) ≤ z.toNat) (next : 10^(h-1) ≤ (trial D h 5 j z).toNat)
    (old : Segment h j z) : Segment h (j+1) (trial D h 5 j z) := by
  let Q := 10^(h-1)
  let y := trial D h 5 j z
  have pos : 0 < Q := D.pow_pos _
  change Q ≤ z.toNat at top
  change Q ≤ y.toNat at next
  have eq : y = z+D.s z.toNat+(5:Nat)-D.s j := by
    unfold y;rw [trial,if_pos (by omega)]
  have split := rowFive lo hi
  have b := D.subadd Q (z.toNat-Q)
  rw [Nat.add_sub_of_le top,show D.s Q = 1 from D.powSum _] at b
  obtain ⟨t,x,small,tag,p⟩ := old
  refine ⟨t,x,small,tag,?_⟩
  change Track 5 0 t x (j+1-Q) (y.toNat-Q)
  change Q ≤ j at lo
  rw [show j+1-Q = j-Q+1 by omega]
  change D.s j = D.s (j-Q)+1 at split
  apply Track.step p
  · change y.toNat-Q+D.s (j-Q)+0 ≤ z.toNat-Q+D.s (z.toNat-Q)+5
    omega
  have := residue z.toNat
  have := residue j
  change Envelope.phase 5 0 (j-Q+1) (y.toNat-Q) = 2*Envelope.phase 5 0 (j-Q) (z.toNat-Q)%9
  unfold Envelope.phase;omega

set_option maxHeartbeats 2400000 in
private theorem trialCap (s : Scene h 3 u) (p : Run D h 5 u j k z) :
    (trial D h 5 j z).toNat ≤ z.toNat+9*h+5 := by
  have big : 0 < 10^h := D.pow_pos _
  have b : z < ((10^h:Nat):Int) := runHigh D (fits D s.setup) p
  have : D.s z.toNat ≤ 9*h := D.lowDigits h _ (by change _ < 10^h;omega)
  unfold trial
  split
  · omega
  change (z+(9*h:Nat)+(5:Nat)-D.s (-1-z).toNat-D.s (j+1)).toNat ≤ _
  omega

set_option maxHeartbeats 2400000 in
private theorem segmentOf (s : Scene h 3 u) (path : Run D h 5 u i r w)
    (lo : 10^(h-1) ≤ i) (cap : w ≤ ((10^(h-1)+61*10^(h-4):Nat):Int))
    (p : Run D h 5 u j k z) (order : i+r ≤ j+k) (hi : j < 10*10^(h-1))
    (top : 10^(h-1) ≤ z.toNat) : Segment h j z := by
  have hh := s.height
  have fit : 300*(h-4)+600 < 10^(h-4) := Reverse.growth D _ (by omega)
  have big : 300*(h-1)+600 < 10^(h-1) := Reverse.growth D _ (by omega)
  induction p with
  | init => omega
  | @repeatRow t n y past ok high _ =>
    have b : trial D h 5 t y-(10^h:Nat) < ((9*h+5:Nat):Int) :=
      (repeatSmall D (fits D s.setup) ok high).2.2.1
    change 10^(h-1) ≤ (trial D h 5 t y-(10^h:Nat)).toNat at top
    omega
  | @advance t n y past ok small ih =>
    rcases Nat.eq_or_lt_of_le order with eq|lt
    · obtain ⟨e,_,f⟩ := runUnique path (.advance past ok small) eq
      exact startSegment s (.advance past ok small) (by omega) top (by omega)
    have le : i+r ≤ t+n := by omega
    have := runOrder path past le
    by_cases high : 10^(h-1) ≤ y.toNat
    · exact nextSegment (by omega) (by omega) high top (ih le (by omega) high)
    have := trialCap s past
    exact startSegment s (.advance past ok small) (by omega) top (by omega)

set_option maxHeartbeats 2400000 in
theorem afterSmall {h u i r : Nat} {w : Int} (s : Scene h 3 u) (wait : SmallFive h)
    (path : Run D h 5 u i r w) (lo : 10^(h-1) ≤ i) (hi : i < 3*10^(h-1))
    (cap : w ≤ ((10^(h-1)+61*10^(h-4):Nat):Int)) : Quiet h 3 3 u := by
  intro j start cut rep
  obtain ⟨k,z,p,high⟩ := rep
  have hh := s.height
  have pow : 10^h = 10*10^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ = h by omega]
  have big : 300*(h-1)+600 < 10^(h-1) := Reverse.growth D _ (by omega)
  have small : 10^(h-8) ≤ 10^(h-1) := D.pow_mono (by omega : h-8 ≤ h-1)
  have last : late h 3 = 3*10^(h-1)+10^(h-8) := by
    rw [late,Nat.succ_mul,Nat.mul_assoc,← Nat.pow_add,show 7+(h-8) = h-1 by omega]
  have order : i+r ≤ j+k := by
    by_cases b : j+k ≤ i+r
    · have := runOrder p path b
      omega
    omega
  have lim : j < 10*10^(h-1) := by omega
  change ((10^h:Nat):Int) ≤ trial D h 5 j z at high
  have := trialCap s p
  have top : 10^(h-1) ≤ z.toNat := by omega
  have next : 10^(h-1) ≤ (trial D h 5 j z).toNat := by omega
  have old := segmentOf s path lo cap p order lim top
  obtain ⟨t,x,sz,tag,q⟩ := nextSegment (by omega) lim top next old
  have := wait (by omega) sz tag q
  omega

end Classification.Decimal.GateBound

namespace Classification.Decimal.Grid
open Envelope

def first : Rows := [(500,1000,724),(1000,2000,1302),(1100,2200,2123),
  (1200,3000,2343),(2000,10000,4017)]

def last : Rows := [(4100,12200,12130),(6400,15000,14702),
  (7000,16000,15341),(9000,19000,18267),(9606,20001,20001)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem firstOK : verify 4 200 300 2000 10000 first = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem lastOK : verify 4 2000 10000 9606 20001 last = true := by decide +kernel

set_option maxHeartbeats 2400000 in
theorem limitFour [Fact OMA.R_mo_385747_R3.H1] {k i x : Nat} (hk : 80 ≤ k) (small : x ≤ pad k 4) (tag : Tagged 4 0 i x) :
    At 4 k i x 9606 20001 := by
  have s : At 4 k i x 0 0 := initial (by rw [space,Nat.zero_mul,Nat.zero_add];exact small)
  have coeff : 2 ≤ 4 ∧ 4 ≤ 5 := by decide
  have b := move hk coeff tag s (checked startFour)
  exact follow hk coeff tag (follow hk coeff tag b firstOK) lastOK

set_option maxHeartbeats 2400000 in
theorem delayFourCore [Fact OMA.R_mo_385747_R3.H1] {k : Nat} (hk : 80 ≤ k) : GateBound.FourDelay (8+k) := by
  intro i j x y timeBound low tag path
  have cap : 10^((8+k)/2) ≤ pad k 4 := D.pow_mono (by omega : (8+k)/2 ≤ k-(4*4+1))
  have cut : GateBound.late (8+k) 2 ≤ time k 20001 := by
    unfold GateBound.late time
    rw [Nat.add_sub_cancel_left,show k+3 = 3+k by omega,Nat.pow_add,← Nat.mul_assoc 20001]
    exact Nat.mul_le_mul_right _ (by decide)
  have g := (limitFour hk (Nat.le_trans low cap) tag).2 path (Nat.le_trans timeBound cut)
  have top : 10^(8+k) = 10000*10^(k+4) := by
    change _ = 10^4*10^(k+4)
    rw [← Nat.pow_add,show 4+(k+4) = 8+k by omega]
  have : pad k 4 < 10^(k+4) := D.powStrict (by omega : k-(4*4+1) < k+4)
  unfold space at g;omega

set_option maxHeartbeats 2400000 in
theorem delayFour [Fact OMA.R_mo_385747_R3.H1] {h : Nat} (hh : 88 ≤ h) : GateBound.FourDelay h := by
  have g := delayFourCore (by omega : 80 ≤ h-8)
  rw [Nat.add_sub_of_le (by omega : 8 ≤ h)] at g
  exact g

end Classification.Decimal.Grid

namespace Classification.Decimal
open GateBound

def FifthWindow := ∃ L, ∀ h ≥ L, ∀ u, Scene h 3 u → Quiet h 3 3 u

set_option maxHeartbeats 2400000 in
theorem firstTwoOfWindow [Fact OMA.R_mo_385747_R3.H1] (law : FifthWindow) : FirstTwo := by
  obtain ⟨A,g⟩ := law
  obtain ⟨B,neg⟩ := eventually
  obtain ⟨C,pass⟩ := fourResult
  obtain ⟨D',first⟩ := quietResult
  refine ⟨A+B+C+D'+D.b^D.B+88,?_⟩
  intro s level u v w input a b
  have := scaleSize s
  have big : D.b^D.B ≤ s.h := by omega
  have h := context big (by omega) (neg _ (by omega)) (by decide : 1 ≤ 3 ∧ 3 ≤ 3) input
  have h' := context big (by omega) (neg _ (by omega)) (by decide : 1 ≤ 2 ∧ 2 ≤ 3) a.2
  obtain ⟨n,p⟩ := a.1
  obtain ⟨m,q⟩ := b.1
  have band := first s.h (by omega) h (.inr ⟨rfl,rfl⟩) (g s.h (by omega) u h) p
  exact pass s.h (by omega) (Grid.delayFour (by omega)) h' (fromFiveBand (by omega) band) q

end Classification.Decimal

namespace Classification.Decimal.GateBound
open Clock Envelope

set_option maxHeartbeats 2400000 in
theorem smallCore [Fact OMA.R_mo_385747_R3.H1] {k : Nat} (hk : 88 ≤ k) : SmallFive (8+k) := by
  intro i j x y time low tag path
  have entry : x ≤ Grid.space k 61+Grid.pad k 5 := by
    rw [show 8+k-4 = k+4 by omega] at low
    exact Nat.le_trans low (Nat.le_add_right _ _)
  have cut : j ≤ Grid.time k 20001 := by
    have a : 10^(8+k-1) = 10^7*10^k := by rw [← Nat.pow_add,show 8+k-1 = 7+k by omega]
    have b : Grid.time k 20001 = 20001000*10^k := by
      rw [Grid.time,show k+3 = 3+k by omega,Nat.pow_add,← Nat.mul_assoc 20001]
    rw [a,Nat.add_sub_cancel_left] at time
    rw [b];omega
  have g := (Grid.limitFive hk entry tag).2 path cut
  have : Grid.pad k 5 < 10^(k+4) := D.powStrict (by omega : k-(4*5+1) < k+4)
  have a : 10^(8+k-1) = 1000*10^(k+4) := by
    change _ = 10^3*10^(k+4)
    rw [← Nat.pow_add,show 8+k-1 = 3+(k+4) by omega]
  unfold Grid.space at g
  rw [a];omega

set_option maxHeartbeats 2400000 in
theorem smallFive [Fact OMA.R_mo_385747_R3.H1] {h : Nat} (hh : 96 ≤ h) : SmallFive h := by
  have g := smallCore (by omega : 88 ≤ h-8)
  rw [Nat.add_sub_of_le (by omega : 8 ≤ h)] at g
  exact g

def Dip (h u : Nat) := ∃ i r w, Run D h 5 u i r w ∧ 10^(h-1) ≤ i ∧
  i < 3*10^(h-1) ∧ w ≤ ((10^(h-1)+61*10^(h-4):Nat):Int)

set_option maxHeartbeats 2400000 in
theorem dipOfRepeat {h u i : Nat} (s : Scene h 3 u)
    (lo : 10^(h-1) ≤ i) (hi : i < 3*10^(h-1)) (r : RepeatAt h 5 u i) : Dip h u := by
  have hh := s.height
  have big : 300*(h-1)+600 < 10^(h-1) := Reverse.growth D _ (by omega)
  have pow : 10^h = 10*10^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ = h by omega]
  obtain ⟨m,x,hx,p⟩ := reset s r (by omega)
  exact ⟨i,m+1,x,p,lo,hi,by omega⟩

set_option maxHeartbeats 2400000 in
theorem quietOfDip [Fact OMA.R_mo_385747_R3.H1] {h u : Nat} (hh : 96 ≤ h) (s : Scene h 3 u) (dip : Dip h u) :
    Quiet h 3 3 u := by
  obtain ⟨i,r,w,path,lo,hi,cap⟩ := dip
  exact afterSmall s (smallFive hh) path lo hi cap

end Classification.Decimal.GateBound

namespace Classification.Decimal
open GateBound

def FifthDip := ∃ L, ∀ h ≥ L, ∀ u, Scene h 3 u → Dip h u

set_option maxHeartbeats 2400000 in
theorem windowOfDip [Fact OMA.R_mo_385747_R3.H1] (law : FifthDip) : FifthWindow := by
  obtain ⟨L,f⟩ := law
  exact ⟨L+96,fun h hh u s => quietOfDip (by omega) s (f h (by omega) u s)⟩

end Classification.Decimal

namespace Classification.Decimal.Lag
open Envelope

inductive Trail : Nat → Nat → Nat → Nat → Prop
  | start {i x} (tag : Tagged 2 0 i x) : Trail i x i x
  | step {i x j y z} (past : Trail i x j y) (lag : y+2 ≤ j)
      (le : z+D.s j ≤ y+D.s y+2)
      (update : phase 2 0 (j+1) z = 2*phase 2 0 j y%9) : Trail i x (j+1) z

variable {i x j y : Nat}

set_option maxHeartbeats 2400000 in
theorem Trail.track (p : Trail i x j y) : Track 2 0 i x j y := by
  induction p with
  | start => exact .start
  | step _ _ le e ih => exact .step ih le e

set_option maxHeartbeats 2400000 in
theorem Trail.tag (p : Trail i x j y) : Tagged 2 0 i x := by
  induction p with
  | start t => exact t
  | step _ _ _ _ ih => exact ih

set_option maxHeartbeats 2400000 in
theorem Trail.last (p : Trail i x j y) : Tagged 2 0 j y := p.track.tagged p.tag

set_option maxHeartbeats 2400000 in
theorem Trail.cut {b : Nat} (p : Trail i x j y) (lo : i ≤ b) (hi : b < j) :
    ∃ z, Trail i x b z ∧ Trail b z j y ∧ z+2 ≤ b := by
  induction p with
  | start => omega
  | @step t v w past lag le e ih =>
    by_cases eq : b = t
    · subst b;exact ⟨v,past,.step (.start past.last) lag le e,lag⟩
    obtain ⟨z,l,r,a⟩ := ih (by omega)
    exact ⟨z,l,.step r lag le e,a⟩

end Classification.Decimal.Lag

namespace Classification.Decimal.Lag
open Envelope

private noncomputable def scan : Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Bool)
    (fun _ _ v => Nat.ble v 240)
    (fun _ rest i q v => Nat.ble v 19999 && rest (Nat.succ i) (Nat.mod (Nat.mul 2 q) 9)
      (boundStep 2 0 i q (min (i-2) (max 240 v))))

private theorem scanZero (i q v : Nat) : scan 0 i q v = Nat.ble v 240 := rfl

private theorem scanStep (n i q v : Nat) : scan (n+1) i q v =
    (Nat.ble v 19999 && scan n (i+1) (2*q%9) (boundStep 2 0 i q (min (i-2) (max 240 v)))) := rfl

section

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem scan1 : scan 10000 0 1 240 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem scan2 : scan 10000 0 2 240 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem scan4 : scan 10000 0 4 240 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem scan5 : scan 10000 0 5 240 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem scan7 : scan 10000 0 7 240 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem scan8 : scan 10000 0 8 240 = true := by decide +kernel
end

set_option maxHeartbeats 2400000 in
private theorem suffix {q i : Nat} (tag : q%3 ≠ 0) (lim : q < 9) (time : i ≤ 10000) :
    ∃ b, scan (10000-i) i q b = true := by
  induction i generalizing q with
  | zero =>
    refine ⟨240,?_⟩
    rcases (show q = 1 ∨ q = 2 ∨ q = 4 ∨ q = 5 ∨ q = 7 ∨ q = 8 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl
    · exact scan1
    · exact scan2
    · exact scan4
    · exact scan5
    · exact scan7
    exact scan8
  | succ i ih =>
    let prev := 5*q%9
    have e : 2*prev%9 = q := by unfold prev;omega
    obtain ⟨b,g⟩ := ih (q:=prev) (by unfold prev;omega) (by unfold prev;omega) (by omega)
    rw [show 10000-i = 10000-(i+1)+1 by omega,scanStep,Bool.and_eq_true,e] at g
    exact ⟨_,g.2⟩

set_option maxHeartbeats 2400000 in
private theorem follow {i x j y : Nat} (time : j ≤ 10000) (low : x ≤ 240)
    (p : Trail i x j y) :
    ∃ b, scan (10000-j) j (phase 2 0 j y) b = true ∧ y ≤ max 240 b := by
  induction p with
  | start tag =>
    obtain ⟨b,g⟩ := suffix tag (Nat.mod_lt _ (by decide)) time
    exact ⟨b,g,by omega⟩
  | @step k v w _ lag le update ih =>
    obtain ⟨b,g,h⟩ := ih (by omega)
    rw [show 10000-k = 10000-(k+1)+1 by omega,scanStep,Bool.and_eq_true] at g
    have top := boundStepSpec (H:=0) (v:=min (k-2) (max 240 b))
      (by omega) (by omega : v ≤ max 0 (min (k-2) (max 240 b)))
      (by omega : k < 10000) (q:=phase 2 0 k v) rfl (y:=w) le
    rw [update]
    exact ⟨_,g.2,Nat.le_trans top (Nat.le_max_right _ _)⟩

set_option maxHeartbeats 2400000 in
theorem short {i x y : Nat} (low : x ≤ 240) (p : Trail i x 10000 y) : y ≤ 240 := by
  obtain ⟨b,g,top⟩ := follow (Nat.le_refl _) low p
  rw [Nat.sub_self,scanZero,Nat.ble_eq] at g
  omega

end Classification.Decimal.Lag

namespace Classification.Decimal.Lag
open Envelope

variable {n i j x y : Nat}

set_option maxHeartbeats 2400000 in
theorem waitBelow (room : x+(9*n+2)*(j-i) < 10^n)
    (path : Track 2 0 i x j y) : y < 10^n := by
  suffices y ≤ x+(9*n+2)*(j-i) by omega
  induction path with
  | start => simp
  | @step t v w past le _ ih =>
    have := past.time
    rw [show t+1-i = t-i+1 by omega,Nat.mul_succ] at room ⊢
    have a := ih (by omega)
    have : D.s v ≤ 9*n := D.lowDigits n _ (by change v < 10^n;omega)
    omega

set_option maxHeartbeats 2400000 in
theorem charge {q m : Nat} (lo : 10^m < q) (hi : q < 10*10^m) : 2 ≤ D.s q := by
  have div : q/10^m < 10 := (Nat.div_lt_iff_lt_mul (D.pow_pos m)).mpr hi
  have split : D.s q = D.s (q/10^m)+D.s (q%10^m) := D.splitDigit q m
  rw [D.small _ div] at split
  have low : 1 ≤ q/10^m := (Nat.le_div_iff_mul_le (show 0 < 10^m from D.pow_pos m)).mpr (by rw [Nat.one_mul];omega)
  by_cases high : 2 ≤ q/10^m
  · omega
  have eq := Nat.div_add_mod q (10^m)
  rw [show q/10^m = 1 by omega,Nat.mul_one] at eq
  have := D.s_pos (q%10^m) (by omega);omega

set_option maxHeartbeats 2400000 in
theorem afterGap (hn : 22 ≤ n) (lo : 10^n ≤ i) (hi : j ≤ 10^(n+1))
    (gap : 40*x ≤ 37*10^n) (tag : Tagged 2 0 i x) (path : Track 2 0 i x j y) :
    y ≤ 10^n+10^(n-1) := by
  let p := (n-12)/3
  let b := 2*p+10
  let q := 10^(n-b)
  let L := 10^b
  let T := 10^n+L
  have sizes : 3 ≤ p ∧ p+5 ≤ n-1 ∧ p+b ≤ n-2 ∧ n ≤ 3*p+14 := by unfold b p;omega
  have room : 9*n+2 ≤ 10^p := by
    have := growth p sizes.1
    omega
  have early (t z : Nat) (p' : Track 2 0 i x t z) (ht : t ≤ T) : z < 10^n := by
    have pos : 0 < 10^b := D.pow_pos _
    have dt : t-i ≤ 10^b := by change t ≤ 10^n+10^b at ht;omega
    have bound := Nat.mul_le_mul room dt
    rw [← Nat.pow_add] at bound
    have : 10^(p+b) ≤ 10^(n-2) := D.pow_mono (by omega : p+b ≤ n-2)
    have positive : 0 < 10^(n-2) := D.pow_pos _
    have : 10^n = 100*10^(n-2) := by
      change _ = 10^2*10^(n-2)
      rw [← Nat.pow_add,Nat.add_sub_of_le (by omega : 2 ≤ n)]
    exact waitBelow (by omega) p'
  by_cases short : j ≤ T
  · exact Nat.le_trans (Nat.le_of_lt (early j y path short)) (Nat.le_add_right _ _)
  have power : q*L = 10^n := by unfold q L;rw [← Nat.pow_add,Nat.sub_add_cancel (by omega)]
  have pos : 0 < q := D.pow_pos _
  let a := 9*q-2
  have start : T = (q+1)*L := by rw [Nat.succ_mul,power]
  have span : T+(a+1)*L = 10^(n+1) := by
    rw [start,← Nat.add_mul,show q+1+(a+1) = 10*q by unfold a;omega,
      Nat.mul_assoc,power,Nat.pow_succ']
  have blocks (s : Nat) (hs : s ≤ a) :
      Block 2 0 (T+s*L) L (10^n+s*0) (10^p) (2*10^(p+4)) (10^p) := by
    simp only [start,← Nat.add_mul,Nat.mul_zero,Nat.add_zero]
    have e := charge (by change q < q+1+s;omega : 10^(n-b) < q+1+s)
      (by change _ < 10*q;unfold a at hs;omega)
    apply translate (n:=b) (c':=1) (d':=D.s (q+1+s)-2) _ _
      (longFloor weak sizes.1 (Nat.le_refl b) _)
    · rw [show D.s (10^n) = 1 from D.powSum n];omega
    intro v hv
    have : D.s v ≤ 9*n := D.lowDigits n v hv
    omega
  have g := concat (R:=0) (by omega) blocks
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at g
  have small : 2*10^(p+4) < 10^(n-1) := D.double (by omega : p+4 < n-1)
  by_cases late : T ≤ i
  · have := (g late (by omega) (by omega) tag path).1;omega
  obtain ⟨z,l,r⟩ := path.cutAt (by omega : i ≤ T) (by omega)
  have := early T z l (Nat.le_refl _)
  have := (g (Nat.le_refl _) (by omega) (by omega) (l.tagged tag) r).1
  omega

end Classification.Decimal.Lag

namespace Classification.Decimal.Lag
open Envelope

set_option maxHeartbeats 2400000 in
private theorem shiftPhase {B j y : Nat} (time : B ≤ j) (top : B ≤ y) :
    phase 2 0 j y = phase 2 0 (j-B) (y-B) := by
  unfold phase;omega

set_option maxHeartbeats 2400000 in
private theorem strip {m B i x j y : Nat} (align : 10^m ∣ B) (room : B ≤ 9*10^m)
    (start : B ≤ i) (small : x ≤ B+9*m+40)
    (path : Trail i x j y) (stop : j ≤ B+10^m) (top : B ≤ y) :
    ∃ a b, b ≤ 9*m+40 ∧ Trail a b (j-B) (y-B) := by
  induction path with
  | start tag =>
    unfold Tagged at tag
    rw [shiftPhase start top] at tag
    exact ⟨_,_,by omega,.start tag⟩
  | @step t v w past lag le update ih =>
    have time : B ≤ t := Nat.le_trans start past.track.time
    by_cases low : v < B
    · have bound : D.s v ≤ 9*(m+1) := by
        exact D.lowDigits (m+1) v (by change v < 10^(m+1);rw [Nat.pow_succ];omega)
      have tag := (Trail.step past lag le update).last
      unfold Tagged at tag
      rw [shiftPhase (by omega : B ≤ t+1) top] at tag
      exact ⟨_,_,by omega,.start tag⟩
    have above : B ≤ v := by omega
    obtain ⟨a,b,h,r⟩ := ih (by omega) above
    have digits := Speed.prefixDigits align (by omega : t-B < 10^m)
    rw [Nat.add_sub_of_le time] at digits
    have bound := D.subadd B (v-B)
    rw [Nat.add_sub_of_le above] at bound
    rw [shiftPhase (by omega : B ≤ t+1) top,shiftPhase time above,
      show t+1-B = t-B+1 by omega] at update
    rw [show t+1-B = t-B+1 by omega]
    exact ⟨a,b,h,.step r (by omega) (by omega) update⟩

set_option maxHeartbeats 2400000 in
theorem lastTenth {m i x y : Nat} (big : 4 ≤ m) (low : x ≤ 9*(m+2)+40)
    (path : Trail i x (10^(m+1)) y)
    (ih : ∀ {a b z}, b ≤ 9*m+40 → Trail a b (10^m) z → 4*z ≤ 10^m) :
    4*y ≤ 37*10^m := by
  let B := 9*10^m
  have size : 10000 ≤ 10^m := D.pow_mono big
  have eq : 10^(m+1) = B+10^m := by unfold B;rw [Nat.pow_succ];omega
  rw [eq] at path
  by_cases early : y < B
  · unfold B at early;omega
  have segment : ∃ t v, B ≤ t ∧ v ≤ B+9*m+40 ∧ Trail t v (B+10^m) y := by
    by_cases late : B ≤ i
    · exact ⟨i,x,late,by unfold B;omega,path⟩
    obtain ⟨z,_,r,h⟩ := path.cut (by omega : i ≤ B) (by omega)
    exact ⟨B,z,Nat.le_refl _,by omega,r⟩
  obtain ⟨t,v,time,small,q⟩ := segment
  obtain ⟨a,b,h,r⟩ := strip (m:=m) (B:=B) (Nat.dvd_mul_left _ _) (Nat.le_refl _) time small q
    (Nat.le_refl _) (by omega)
  rw [Nat.add_sub_cancel_left] at r
  have := ih h r
  unfold B at *;omega

end Classification.Decimal.Lag

namespace Classification.Decimal.Lag
open Envelope

variable {n i x y : Nat}

set_option maxHeartbeats 2400000 in
theorem smallEnd (hn : 4 ≤ n) (low : x ≤ 240) (p : Trail i x (10^n) y) : y ≤ 240 := by
  by_cases eq : n = 4
  · subst n;exact short low p
  let a := 10^(n-4)-2
  have g : 10 ≤ 10^(n-4) := D.pow_mono (by omega : 1 ≤ n-4)
  have span : 10000+(a+1)*10000 = 10^n := by
    rw [Nat.add_comm 10000,← Nat.succ_mul,show (a+1).succ = 10^(n-4) by unfold a;omega,
        show 10000 = 10^4 by decide,← Nat.pow_add,Nat.sub_add_cancel hn]
  have blocks (t : Nat) (ht : t ≤ a) :
      Block 2 0 (10000+t*10000) 10000 (0+t*0) 240 1330 240 := by
    rw [Nat.add_comm 10000,← Nat.succ_mul,Nat.mul_zero,Nat.zero_add]
    have dig : 0 < D.s (t+1) := D.s_pos (t+1) (by omega)
    apply translate (n:=4) (c':=1) (d':=D.s (t+1)-1) _ _ (weak _)
    · rw [D.s_zero,Nat.succ_eq_add_one];omega
    intro;omega
  have b := concat (R:=0) (by omega) blocks
  simp only [Nat.mul_zero,Nat.zero_add] at b
  by_cases late : 10000 ≤ i
  · exact (b late (by omega) low p.tag p.track).2 span.symm
  obtain ⟨z,l,r,_⟩ := p.cut (by omega : i ≤ 10000) (by omega)
  exact (b (Nat.le_refl _) (by omega) (short low l) r.tag r.track).2 span.symm

set_option maxHeartbeats 2400000 in
theorem quarter (hn : 4 ≤ n) (low : x ≤ 9*n+40) (p : Trail i x (10^n) y) :
    4*y ≤ 10^n := by
  induction n using Nat.strongRecOn generalizing i x y with
  | ind n ih =>
    by_cases small : n ≤ 22
    · have t := smallEnd hn (by omega) p
      have : 10000 ≤ 10^n := D.pow_mono hn
      omega
    let m := n-2
    have eq : n = m+2 := by unfold m;omega
    have big : 300*(m+1)+600 < 10^(m+1) := Reverse.growth D _ (by omega)
    have a : ∃ t v, 10^(m+1) ≤ t ∧ 40*v ≤ 37*10^(m+1) ∧ Trail t v (10^n) y := by
      by_cases late : 10^(m+1) ≤ i
      · exact ⟨i,x,late,by omega,p⟩
      have lt : 10^(m+1) < 10^n := D.powStrict (by omega : m+1 < n)
      obtain ⟨z,b,r,_⟩ := p.cut (by omega : i ≤ 10^(m+1)) lt
      have t := lastTenth (by omega : 4 ≤ m) (by omega) b
        (fun l q => ih m (by omega) (by omega) l q)
      refine ⟨_,z,Nat.le_refl _,?_,r⟩
      rw [Nat.pow_succ];omega
    obtain ⟨t,v,lo,gap,q⟩ := a
    have v := afterGap (by omega : 22 ≤ m+1) lo (by rw [eq]) gap q.tag q.track
    rw [eq,Nat.pow_succ',Nat.pow_succ']
    rw [Nat.add_sub_cancel,Nat.pow_succ'] at v
    omega

end Classification.Decimal.Lag

namespace Classification.Decimal.Ascend

set_option maxHeartbeats 2400000 in
private theorem regain {q i x : Nat} (hq : q < 9)
    (time : 10*q+8 ≤ i ∧ i ≤ 10*q+11) (small : x < 10*q+10)
    (floor : (i = 10*q+8 → 10*q+6 ≤ x) ∧ (i = 10*q+9 → 10*q+5 ≤ x) ∧
      (i = 10*q+10 → 10*q+3 ≤ x) ∧ (i = 10*q+11 → 10*q+7 ≤ x)) :
    ∃ j y, i < j ∧ j ≤ 100 ∧ j ≤ y ∧ Path 2 i x j y := by
  have si := digit (by omega : i < 100)
  have sx := digit (by omega : x < 100)
  unfold sum at si sx
  have dx : x/10 = q := by omega
  let v := x+D.s x+2-D.s i
  have e : v+D.s i = x+D.s x+2 := by unfold v;omega
  by_cases hit : i+1 ≤ v
  · exact ⟨i+1,v,by omega,by omega,hit,.step e (.refl _ _)⟩
  have next : i < 10*q+11 := by omega
  have top : v < 10*q+10 := by omega
  obtain ⟨j,y,prog,lim,high,p⟩ := regain hq (i:=i+1) (by omega) top (by omega)
  exact ⟨j,y,by omega,lim,high,.step e p⟩
termination_by 10*q+11-i
decreasing_by omega

set_option maxHeartbeats 2400000 in
private theorem forward {i x : Nat} (low : i ≤ x) (small : x < 100) :
    ∃ j y, i < j ∧ j ≤ 100 ∧ j ≤ y ∧ Path 2 i x j y := by
  have si := digit (by omega : i < 100)
  have sx := digit small
  unfold sum at si sx
  let v := x+D.s x+2-D.s i
  have e : v+D.s i = x+D.s x+2 := by unfold v;omega
  by_cases hit : i+1 ≤ v
  · exact ⟨i+1,v,by omega,by omega,hit,.step e (.refl _ _)⟩
  have carry : x/10 = i/10+1 ∧ x ≤ i+3 := by omega
  obtain ⟨j,y,prog,lim,high,p⟩ := regain (q:=i/10) (i:=i+1) (x:=v)
    (by omega) (by omega) (by omega) (by omega)
  exact ⟨j,y,by omega,lim,high,.step e p⟩

set_option maxHeartbeats 2400000 in
private theorem hundred {i x : Nat} (time : i ≤ 100) (low : i ≤ x) :
    ∃ j y, j ≤ 100 ∧ 100 ≤ y ∧ Path 2 i x j y := by
  by_cases top : 100 ≤ x
  · exact ⟨i,x,time,top,.refl _ _⟩
  obtain ⟨t,v,prog,lim,high,p⟩ := forward low (by omega)
  obtain ⟨j,y,big,up,r⟩ := hundred lim high
  exact ⟨j,y,big,up,p.trans r⟩
termination_by 100-i
decreasing_by omega

set_option maxHeartbeats 2400000 in
theorem checkpoint {i x E : Nat} (align : 100 ∣ E) (time : i ≤ E) (low : i ≤ x)
    (ph : allowed 2 i x = true) : ∃ j y, j ≤ E ∧ E ≤ y ∧ Path 2 i x j y := by
  by_cases done : E ≤ x
  · exact ⟨i,x,time,done,.refl _ _⟩
  let C := 100*(i/100)
  have div : 100 ∣ C := Nat.dvd_mul_right _ _
  have ci : C ≤ i := by unfold C;omega
  have room : C+100 ≤ E := by omega
  obtain ⟨t,v,lim,up,p⟩ := hundred (by unfold C;omega : i-C ≤ 100) (by omega : i-C ≤ x-C)
  have digits (a : Nat) (ha : a < 100) : D.s (C+a) = D.s C+D.s a :=
    Speed.prefixDigits (n:=2) div ha
  obtain ⟨l,z,clock,hit,q⟩ := Speed.translate (by rfl : 2+D.s C = 2+D.s C)
    digits digits p lim up
  rw [Nat.add_sub_of_le ci,Nat.add_sub_of_le (Nat.le_trans ci low)] at q
  have ready : Ready (C+100) l z := ⟨Nat.dvd_add div (Nat.dvd_refl _),hit,.inl clock⟩
  obtain ⟨j,y,final,top,r⟩ := fromReady (by decide) align (by omega) ready (q.phase ph)
  exact ⟨j,y,final,top,q.trans r⟩

end Classification.Decimal.Ascend

namespace Classification.Decimal.Lag
open Clock GateBound Ascend

def I (n : Nat) := 90*10^n
def B (n : Nat) := 105*10^n
def Q (n : Nat) := 100*10^n
def J (n : Nat) := 110*10^n

variable {n u i r j x y : Nat} {v w : Int}

set_option maxHeartbeats 2400000 in
theorem eqQ (n : Nat) : Q n = 10^(n+2) := by rw [Q,Nat.pow_add,Nat.mul_comm]
set_option maxHeartbeats 2400000 in
theorem eqP (n : Nat) : 10^(n+3) = 1000*10^n := by rw [Nat.pow_add,Nat.mul_comm]

set_option maxHeartbeats 2400000 in
theorem clockDigits {t : Nat} (ht : t < 10*10^n) : D.s (I n+t) = 9+D.s t := by
  have eq : I n = 9*10^(n+1) := by rw [I,Nat.pow_succ'];omega
  rw [eq,show D.s (9*10^(n+1)+t) = D.s 9+D.s t from
    D.prefixSum 9 _ _ (by change t < 10^(n+1);rw [Nat.pow_succ'];omega),D.small 9 (by decide)]

set_option maxHeartbeats 2400000 in
theorem pivotDigits {z : Nat} (hz : z < 5*10^n) : D.s (B n+z) = 6+D.s z := by
  have lt : z/10^n < 5 := (Nat.div_lt_iff_lt_mul (show 0 < 10^n from D.pow_pos _)).mpr hz
  have g : D.s ((105+z/10^n)*10^n+z%10^n) = D.s (105+z/10^n)+D.s (z%10^n) :=
    D.prefixSum _ _ _ (Nat.mod_lt _ (D.pow_pos _))
  rw [Nat.add_mul,Nat.add_assoc,Nat.mul_comm (z/10^n),Nat.div_add_mod] at g
  have h : D.s (105+z/10^n) = 6+D.s (z/10^n) := by
    rw [digEq _ (by omega),D.small _ (by change _ < 10;omega)]
    have := Nat.zero_le (z/10^n)
    rw [digFormula];omega
  rw [B,g,h,Nat.add_assoc]
  have : D.s z = D.s (z/10^n)+D.s (z%10^n) := D.splitDigit z n
  omega

set_option maxHeartbeats 2400000 in
theorem localTag (s : Scene (n+3) 3 u) (p : Run D (n+3) 5 u (I n+i) r ((B n+x:Nat):Int)) :
    allowed 2 i x = true := by
  have g := runTag s p (by omega)
  rw [Int.toNat_natCast] at g
  unfold Envelope.Tagged Envelope.phase I B at g
  unfold allowed
  rw [decide_eq_true_eq];omega

set_option maxHeartbeats 2400000 in
theorem noExtra (s : Scene (n+3) 3 u) (endAt : Run D (n+3) 5 u (Q n) r w)
    (lt : i < Q n) (p : Run D (n+3) 5 u i r v) :
    trial D (n+3) 5 i v < ((10^(n+3):Nat):Int) := by
  by_cases hit : (10^(n+3):Nat) ≤ trial D (n+3) 5 i v
  · have time : i < 10^(n+3) := by rw [eqP];unfold Q at lt;omega
    have ok := (safe D s.setup.large (fits D s.setup) s.setup.init p time).1
    have := runOrder (.repeatRow p ok hit) endAt (by omega)
    omega
  omega

set_option maxHeartbeats 2400000 in
theorem liftPath (s : Scene (n+3) 3 u) (endAt : Run D (n+3) 5 u (Q n) r w)
    (p : Run D (n+3) 5 u i r (x:Nat)) (path : Path 5 i x j y) (hi : j ≤ Q n) :
    Run D (n+3) 5 u j r (y:Nat) := by
  induction path with
  | refl => exact p
  | @step a b d t z eq tail ih =>
    have := tail.order
    have time : a < 10^(n+3) := by rw [eqP];unfold Q at hi;omega
    have ok := (safe D s.setup.large (fits D s.setup) s.setup.init p time).1
    have rule : trial D (n+3) 5 a b = (d:Int) := by
      rw [trial,if_pos (by omega),Int.toNat_natCast];omega
    apply ih _ hi
    rw [← rule]
    exact .advance p ok (noExtra s endAt (by omega) p)

def Behind (n u r : Nat) := ∀ i x, i < 10^n →
  Run D (n+3) 5 u (I n+i) r ((B n+x:Nat):Int) → x+2 ≤ i

set_option maxHeartbeats 2400000 in
theorem behind (s : Scene (n+3) 3 u) (endAt : Run D (n+3) 5 u (Q n) r w)
    (avoid : ∀ j y : Nat, j ≤ Q n → Run D (n+3) 5 u j r (y:Nat) → y < J n) :
    Behind n u r := by
  intro i x ti p
  have ph := localTag s p
  by_cases below : x < i
  · unfold allowed at ph;rw [decide_eq_true_eq] at ph;omega
  have := s.height
  have div : 100 ∣ 5*10^n := Nat.dvd_mul_left_of_dvd
    (Nat.pow_dvd_pow 10 (by omega : 2 ≤ n)) 5
  obtain ⟨t,z,lim,high,q⟩ := checkpoint div (by omega) (by omega : i ≤ x) ph
  have clock (v : Nat) (hv : v < 5*10^n) : D.s (I n+v) = D.s (I n)+D.s v := by
    have g := clockDigits (by omega : 0 < 10*10^n)
    rw [Nat.add_zero,D.s_zero,Nat.add_zero] at g
    rw [g,clockDigits (by omega)]
  have pos (v : Nat) (hv : v < 5*10^n) : D.s (B n+v) = D.s (B n)+D.s v := by
    have g := pivotDigits (by omega : 0 < 5*10^n)
    rw [Nat.add_zero,D.s_zero,Nat.add_zero] at g
    rw [g,pivotDigits hv]
  have price : 2+D.s (I n) = 5+D.s (B n) := by
    have g := clockDigits (by omega : 0 < 10*10^n)
    have f := pivotDigits (by omega : 0 < 5*10^n)
    rw [Nat.add_zero] at g f;omega
  obtain ⟨j,y,hj,top,path⟩ := Speed.translate price clock pos q lim high
  have le : j ≤ Q n := by unfold Q;unfold I at hj;omega
  have := avoid j y le (liftPath s endAt p path le)
  unfold J at this;unfold B at top;omega

end Classification.Decimal.Lag

namespace Classification.Decimal.Lag
open Clock GateBound Envelope

variable {n u r t x y i j : Nat} {w : Int}

def State (n t y : Nat) :=
  (t ≤ 10^n ∧ ∃ i x, x ≤ 9*n+40 ∧ Trail i x t y) ∨
  (∃ i x, 10^n ≤ i ∧ 40*x ≤ 37*10^n ∧ Tagged 2 0 i x ∧ Track 2 0 i x t y)

set_option maxHeartbeats 2400000 in
theorem State.start (big : 22 ≤ n) (hx : x ≤ 9*n+40) (tag : Tagged 2 0 i x) :
    State n i x := by
  by_cases early : i ≤ 10^n
  · exact .inl ⟨early,i,x,hx,.start tag⟩
  have : 300*n+600 < 10^n := Reverse.growth D _ (by omega)
  exact .inr ⟨i,x,by omega,by omega,tag,.start⟩

set_option maxHeartbeats 2400000 in
theorem State.step (big : 22 ≤ n) (v : State n i x) (lag : i < 10^n → x+2 ≤ i)
    (le : y+D.s i ≤ x+D.s x+2)
    (update : Envelope.phase 2 0 (i+1) y = 2*Envelope.phase 2 0 i x%9) :
    State n (i+1) y := by
  rcases v with ⟨hi,a,b,low,p⟩|⟨a,b,start,gap,tag,p⟩
  · by_cases eq : i = 10^n
    · subst i
      have := quarter (by omega) low p
      exact .inr ⟨10^n,x,Nat.le_refl _,by omega,p.last,.step .start le update⟩
    exact .inl ⟨by omega,a,b,low,.step p (lag (by omega)) le update⟩
  exact .inr ⟨a,b,start,gap,tag,.step p le update⟩

set_option maxHeartbeats 2400000 in
theorem State.bound (big : 22 ≤ n) (v : State n (10^(n+1)) y) : y ≤ 10^n+10^(n-1) := by
  rcases v with ⟨hi,_⟩|⟨a,b,start,gap,tag,p⟩
  · have : 10^n < 10^(n+1) := D.powStrict (by omega : n < n+1)
    omega
  exact afterGap big start (Nat.le_refl _) gap tag p

set_option maxHeartbeats 2400000 in
theorem update (s : Scene (n+3) 3 u) (lag : Behind n u r)
    (p : Run D (n+3) 5 u (I n+i) r ((B n+x:Nat):Int))
    (time : i < 10*10^n) (old : State n i x)
    (eq : trial D (n+3) 5 (I n+i) ((B n+x:Nat):Int) = ((B n+y:Nat):Int)) :
    State n (i+1) y := by
  have := s.height
  rw [trial,if_pos (by omega),Int.toNat_natCast,clockDigits time] at eq
  have sub := D.subadd (B n) x
  have dig := pivotDigits (by omega : 0 < 5*10^n)
  rw [Nat.add_zero,D.s_zero,Nat.add_zero] at dig
  apply old.step (by omega) (fun a => lag i x a p) (by omega)
  have := residue (B n+x)
  have := residue (B n)
  have := residue i
  unfold Envelope.phase;omega

set_option maxHeartbeats 2400000 in
theorem history (s : Scene (n+3) 3 u) (p : Run D (n+3) 5 u i r w)
    (lag : Behind n u r) (lo : I n ≤ i) (hi : i ≤ Q n) (top : B n ≤ w.toNat) :
    State n (i-I n) (w.toNat-B n) := by
  have hh := s.height
  have grow : 300*n+600 < 10^n := Reverse.growth D _ (by omega)
  have b : 9*(n+3)+5 < B n := by unfold B;omega
  have a : 0 < I n := by unfold I;omega
  induction p with
  | init => omega
  | @repeatRow t k v past ok high _ =>
    have cap : trial D (n+3) 5 t v-(10^(n+3):Nat) < ((9*(n+3)+5:Nat):Int) :=
      (repeatSmall D (fits D s.setup) ok high).2.2.1
    change B n ≤ (trial D (n+3) 5 t v-(10^(n+3):Nat)).toNat at top
    omega
  | @advance t k v past ok small ih =>
    let z := trial D (n+3) 5 t v
    change B n ≤ z.toNat at top
    let y := z.toNat-B n
    have eq : z = ((B n+y:Nat):Int) := by unfold y;omega
    have q : Run D (n+3) 5 u (I n+(t+1-I n)) k ((B n+y:Nat):Int) := by
      rw [Nat.add_sub_of_le lo,← eq]
      exact .advance past ok small
    have time : I n ≤ t := by
      by_cases e : t+1 = I n
      · rw [show t+1-I n = 0 by omega] at q
        have := lag 0 y (by omega) q;omega
      omega
    change State n (t+1-I n) y
    by_cases prior : B n ≤ v.toNat
    · have h := ih lag time (by omega) prior
      let x := v.toNat-B n
      have e : v = ((B n+x:Nat):Int) := by unfold x;omega
      have g : Run D (n+3) 5 u (I n+(t-I n)) k ((B n+x:Nat):Int) := by
        rw [Nat.add_sub_of_le time,← e];exact past
      rw [show t+1-I n = t-I n+1 by omega]
      exact update s lag g (by unfold Q at hi;unfold I;omega) h
        (by rw [Nat.add_sub_of_le time,← e];exact eq)
    have fit : v < ((10^(n+3):Nat):Int) := runHigh D (fits D s.setup) past
    have : D.s v.toNat ≤ 9*(n+3) := D.lowDigits _ _ (by change _ < 10^(n+3);rw [eqP] at *;omega)
    have cap : z ≤ (v.toNat:Int)+(9*(n+3):Nat)+5 := by
      unfold z;rw [trial];split
      · omega
      change v+(9*(n+3):Nat)+(5:Nat)-D.s (-1-v).toNat-D.s (t+1) ≤ _
      omega
    apply State.start (by omega) (by unfold y;omega)
    exact Restart.tagIff.mp (localTag s q)

end Classification.Decimal.Lag

namespace Classification.Decimal.Lag
open Clock GateBound

set_option maxHeartbeats 2400000 in
theorem splitAtQ : ∃ L, ∀ n ≥ L, ∀ {u r : Nat} {w : Int}, Scene (n+3) 3 u →
    Run D (n+3) 5 u (Q n) r w →
    w ≤ ((Q n+61*10^(n-1):Nat):Int) ∨ (J n:Int) ≤ w+((11*(n+3):Nat):Int) := by
  obtain ⟨L,keep⟩ := retainFixed
  refine ⟨L+64,?_⟩
  intro n hn u r w s endAt
  have big : 300*n+600 < 10^n := Reverse.growth D n (by omega)
  have pow : 10^n = 10*10^(n-1) := by rw [← Nat.pow_succ',show (n-1).succ = n by omega]
  by_cases high : ∃ j y : Nat, j ≤ Q n ∧ Run D (n+3) 5 u j r (y:Nat) ∧ J n ≤ y
  · obtain ⟨j,y,le,p,top⟩ := high
    have size : J n ≤ 10^(n+3) := by rw [eqP];unfold J;omega
    have digits : D.s (10^(n+3)-J n) ≤ 17 := by
      have e : D.s (890*10^n+0) = D.s 890+D.s 0 := D.prefixSum 890 n 0 (D.pow_pos n)
      rw [Nat.add_zero,D.s_zero,Nat.add_zero,digEq 890 (by decide)] at e
      rw [eqP,J,show 1000*10^n-110*10^n = 890*10^n by omega,e]
      decide
    obtain ⟨z,q,b⟩ := keep (n+3) (by omega) s (by unfold J;omega) size digits le
      (by rw [eqP];unfold Q;omega) top p (fun t v _ a f => noExtra s endAt a f)
    have := (runUnique endAt q rfl).2.2
    right;omega
  have low := behind s endAt (fun j y le p => by
    by_cases a : y < J n
    · exact a
    exact False.elim (high ⟨j,y,le,p,by omega⟩))
  left
  by_cases top : B n ≤ w.toNat
  · have g := history s endAt low (by unfold I Q;omega) (Nat.le_refl _) top
    rw [show Q n-I n = 10^(n+1) by rw [Nat.pow_succ'];unfold I Q;omega] at g
    have b := g.bound (by omega)
    unfold B at b top;unfold Q;omega
  unfold B at top;unfold Q;omega

end Classification.Decimal.Lag

namespace Classification.Decimal.Early
open Ascend
open Restart (least)

set_option maxHeartbeats 2400000 in
private theorem leastBound {z y : Nat} (small : z < 10000) (le : z ≤ y) (same : z%9 = y%9) :
    least z 3 ≤ y+D.s y := by
  have f (n : Nat) (u : Nat) (h : u ≤ n) : least z n ≤ z+9*u+dig (z+9*u) := by
    induction n with
    | zero => rw [show u = 0 by omega,least,Nat.mul_zero,Nat.add_zero]
    | succ n ih =>
      rw [least]
      by_cases e : u = n+1
      · subst u;exact Nat.min_le_right _ _
      exact Nat.le_trans (Nat.min_le_left _ _) (ih (by omega))
  by_cases near : y ≤ z+27
  · have g := f 3 ((y-z)/9) (by omega)
    rw [show z+9*((y-z)/9) = y by omega,← digEq y (by omega)] at g
    exact g
  have g := f 3 0 (by decide)
  rw [Nat.mul_zero,Nat.add_zero,← digEq z (by omega)] at g
  have : D.s z ≤ 36 := D.lowDigits 4 z small
  omega

private def check : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,x => decide (10000 ≤ x)
  | n+1,i,q,x =>
    let z := x+(i+8*(x+4+q))%9
    let gain := least z 3+5
    decide (10000 ≤ x) ||
      (decide (dig i ≤ gain) && check n (i+1) (2*q%9) (gain-dig i))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem baseChecked : [1,2,4,5,7,8].all (fun q => check 1350 2 q 0) = true := by
  decide +kernel

set_option maxHeartbeats 2400000 in
private theorem baseSound {n i x z : Nat} (time : i+n ≤ 3000) (le : z ≤ x)
    (g : check n i (Envelope.phase 5 0 i x) z = true) :
    ∃ j y, j ≤ 3000 ∧ 10000 ≤ y ∧ Path 5 i x j y := by
  induction n generalizing i x z with
  | zero =>
    rw [check,decide_eq_true_eq] at g
    exact ⟨i,x,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    by_cases hit : 10000 ≤ x
    · exact ⟨i,x,by omega,hit,.refl _ _⟩
    simp only [check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨safe,more⟩ := g.resolve_left (by omega)
    let v := z+(i+8*(z+4+Envelope.phase 5 0 i x))%9
    have rounded : v ≤ x ∧ v%9 = x%9 := by unfold v Envelope.phase;omega
    have bound := leastBound (by omega : v < 10000) rounded.1 rounded.2
    have digitValue := digEq i (by omega)
    let y := x+D.s x+5-D.s i
    have step : y+D.s i = x+D.s x+5 := by unfold y;unfold v at bound;omega
    have eq : Envelope.phase 5 0 (i+1) y = 2*Envelope.phase 5 0 i x%9 := by
      have := residue x
      have := residue i
      unfold Envelope.phase;omega
    rw [← eq] at more
    obtain ⟨j,w,lim,top,p⟩ := ih (by omega) (by unfold v at bound;omega) more
    exact ⟨j,w,lim,top,.step step p⟩

set_option maxHeartbeats 2400000 in
theorem base {i x : Nat} (time : i ≤ 2) (ph : allowed 5 i x = true) :
    ∃ j y, j ≤ 3000 ∧ 10000 ≤ y ∧ Path 5 i x j y := by
  have advance : ∃ z, Path 5 i x 2 z := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · let y := x+D.s x+5
      exact ⟨y+D.s y+4,.step (y:=y) (by rw [D.s_zero,Nat.add_zero])
        (.step (by rw [show D.s (0+1) = 1 from D.small 1 (by decide)]) (.refl _ _))⟩
    · exact ⟨x+D.s x+4,.step (by rw [show D.s 1 = 1 from D.small 1 (by decide)]) (.refl _ _)⟩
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

namespace Classification.Decimal.Early
open Ascend

def Controlled := ∀ m : Nat, 2 ≤ m → ∃ V S, D.Rev (-12) (9*m) V false ∧
  V < 10^m ∧ (∀ x ≤ V, D.s x ≤ S) ∧ V+2*S+1 < 2*(9*m+10)

set_option maxHeartbeats 2400000 in
theorem twoSteps {m c C B V S r : Nat}
    (db : 10^m ∣ B) (pos : 0 < B) (post : D.s C+9*m+10 ≤ D.s (B-1)+c)
    (size : V < 10^m) (dig : ∀ x ≤ V, D.s x ≤ S) (gain : V+2*S+1 < 2*(9*m+10))
    (le : r ≤ V) : ∃ j y, C < j ∧ j ≤ C+2 ∧ B ≤ y ∧ Path c C (B-1-r) j y := by
  have room := Nat.le_of_dvd pos db
  have := dig r le
  have := leftDigits db pos (by omega : r < 10^m)
  let z := B-1-r+D.s (B-1-r)+c-D.s C
  have e : z+D.s C = B-1-r+D.s (B-1-r)+c := by unfold z;omega
  by_cases done : B ≤ z
  · exact ⟨C+1,z,by omega,by omega,done,.step e (.refl _ _)⟩
  have := dig (B-1-z) (by omega)
  have split := leftDigits db pos (by omega : B-1-z < 10^m)
  rw [show B-1-(B-1-z) = z by omega] at split
  have clock := D.subadd C 1
  rw [D.small 1 D.nontriv] at clock
  let y := z+D.s z+c-D.s (C+1)
  exact ⟨C+2,y,by omega,by omega,by unfold y;omega,
    .step e (.step (by unfold y;omega) (.refl _ _))⟩

set_option maxHeartbeats 2400000 in
theorem recover {m c C B i x : Nat} (ctl : Controlled) (hm : 2 ≤ m)
    (dc : 10^m ∣ C) (db : 10^m ∣ B) (pos : 0 < B)
    (pre : D.s (C-1)+12 ≤ D.s (B-1)+c) (post : D.s C+9*m+10 ≤ D.s (B-1)+c)
    (lt : i < C) (near : C ≤ i+10^m) (high : B ≤ x) (digits : D.s (C-1) ≤ D.s x+c+9*m) :
    ∃ j y, i < j ∧ j ≤ C+2 ∧ B ≤ y ∧ Path c i x j y := by
  obtain ⟨V,S,rev,size,dig,gain⟩ := ctl m hm
  obtain ⟨f,cap⟩ := rev (-12) (by decide)
  have room := Nat.le_of_dvd pos db
  have cp : 0 < C := by omega
  have run : ∀ j t r, t+j = C → j ≤ 10^m → r ≤ f j →
      ∃ k y, t < k ∧ k ≤ C+2 ∧ B ≤ y ∧ Path c t (B-1-r) k y := by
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
      have := leftDigits db pos (by omega : r < 10^m)
      have clk := leftDigits dc cp small
      rw [show C-1-j = t by omega] at clk
      let y := B-1-r+D.s (B-1-r)+c-D.s t
      have e : y+D.s t = B-1-r+D.s (B-1-r)+c := by unfold y;omega
      by_cases done : B ≤ y
      · exact ⟨t+1,y,by omega,by omega,done,.step e (.refl _ _)⟩
      obtain ⟨k,z,prog,lim,top,path⟩ := ih (t+1) (B-1-y) (by omega) (by omega) (by omega)
      rw [show B-1-(B-1-y) = y by omega] at path
      exact ⟨k,z,by omega,lim,top,.step e path⟩
  let j := C-(i+1)
  have time : i+1+j = C := by unfold j;omega
  have small : j < 10^m := by omega
  have := (cap j).1
  have := (cap j).2.1
  have clk := leftDigits dc cp small
  rw [show C-1-j = i by omega] at clk
  let y := x+D.s x+c-D.s i
  have e : y+D.s i = x+D.s x+c := by unfold y;omega
  by_cases done : B ≤ y
  · exact ⟨i+1,y,by omega,by omega,done,.step e (.refl _ _)⟩
  obtain ⟨k,z,prog,lim,top,path⟩ := run j (i+1) (B-1-y) time (by omega) (by omega)
  rw [show B-1-(B-1-y) = y by omega] at path
  exact ⟨k,z,by omega,lim,top,.step e path⟩

end Classification.Decimal.Early

namespace Classification.Decimal.Early
open Ascend

private def stationary (V S : Nat) :=
  (List.range (V+1)).all fun x => decide (x+dig x ≤ V+12 ∧ dig x ≤ S)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem shortChecks :
    stationary 32 11 = true ∧ stationary 62 14 = true ∧ stationary 108 18 = true ∧
    stationary 214 19 = true ∧ stationary 408 21 = true ∧ stationary 714 24 = true ∧
    stationary 1344 27 = true := by decide +kernel

set_option maxHeartbeats 2400000 in
private theorem constantCeiling {m V S : Nat} (test : stationary V S = true)
    (small : V < 100000) (lo : 9*m ≤ V) (room : V < 10^m)
    (budget : V+2*S+1 < 2*(9*m+10)) :
    ∃ V S, D.Rev (-12) (9*m) V false ∧ V < 10^m ∧ (∀ x ≤ V, D.s x ≤ S) ∧
      V+2*S+1 < 2*(9*m+10) := by
  have atMost (x : Nat) (hx : x ≤ V) : x+D.s x ≤ V+12 ∧ D.s x ≤ S := by
    rw [digEq x (by omega)]
    exact of_decide_eq_true (List.all_eq_true.mp test x (List.mem_range.mpr (Nat.lt_succ_of_le hx)))
  refine ⟨V,S,?_,room,fun x hx => (atMost x hx).2,budget⟩
  intro c hc
  refine ⟨fun _ => V,fun i => ⟨lo,Nat.le_refl V,?_⟩⟩
  intro x hx _
  have := (atMost x hx).1
  change ((x+D.s x:Nat):Int)+c ≤ (V:Int)+D.s i
  omega

set_option maxHeartbeats 2400000 in
private theorem pivot {K p : Nat} (hp : 3 ≤ p)
    (lo : 10^p ≤ K) (hi : K < 10^(p+1)) :
    ∃ U, K ≤ U ∧ 2*U ≤ 3*K ∧ U ≤ 10^(p+1) ∧ D.s U ≤ 9 := by
  have shift (q n : Nat) : D.s (q*10^n) = D.s q := by
    have h : D.s (q*10^n+0) = D.s q+D.s 0 := D.prefixSum q n 0 (D.pow_pos n)
    simpa only [Nat.add_zero,D.s_zero] using h
  have sub : 10^p = 10*10^(p-1) := by
    rw [← Nat.pow_succ',show (p-1).succ = p by omega]
  rw [Nat.pow_succ] at hi ⊢
  by_cases a : K ≤ 15*10^(p-1)
  · exact ⟨15*10^(p-1),a,by omega,by omega,by rw [shift,digEq _ (by decide)];decide⟩
  have one (q : Nat) (b : K ≤ q*10^p) (c : 2*(q*10^p) ≤ 3*K) (d : q < 10) :
      ∃ U, K ≤ U ∧ 2*U ≤ 3*K ∧ U ≤ 10^p*10 ∧ D.s U ≤ 9 := by
    have e := Nat.mul_le_mul_right (10^p) (Nat.le_of_lt d)
    exact ⟨q*10^p,b,c,by omega,by rw [shift,D.small q d];omega⟩
  by_cases b : K ≤ 2*10^p
  · exact one 2 b (by omega) (by decide)
  by_cases c : K ≤ 3*10^p
  · exact one 3 c (by omega) (by decide)
  by_cases d : K ≤ 4*10^p
  · exact one 4 d (by omega) (by decide)
  by_cases e : K ≤ 6*10^p
  · exact one 6 e (by omega) (by decide)
  by_cases f : K ≤ 9*10^p
  · exact one 9 f (by omega) (by decide)
  exact ⟨10^p*10,by omega,by omega,Nat.le_refl _,
    by rw [← Nat.pow_succ,show D.s (10^(p+1)) = 1 from D.powSum _];decide⟩

set_option maxHeartbeats 2400000 in
private theorem excess {m p : Nat} (hp : 3 ≤ p) (lo : 10^p ≤ 9*m) :
    ∃ W, D.Rev (-2) (9*(p+1)) W false ∧ 2*W+4*(9*(p+1)+1)+2 < 9*m := by
  by_cases small : p ≤ 10
  · have : 1000 ≤ 10^p := D.pow_mono hp
    exact ⟨224,D.revMono medium (by omega) (by omega) (Nat.le_refl _),by omega⟩
  have grow : 300*p+600 < 10^p := Reverse.growth D p (by omega)
  by_cases mid : p ≤ 110
  · exact ⟨1287,D.revMono upper (by omega) (by omega) (Nat.le_refl _),by omega⟩
  obtain ⟨_,W,rev,_,budget⟩ := longCeiling (9*(p+1)) (by omega)
  exact ⟨W,rev,by omega⟩

set_option maxHeartbeats 2400000 in
theorem control (m : Nat) (hm : 2 ≤ m) :
    ∃ V S, D.Rev (-12) (9*m) V false ∧ V < 10^m ∧ (∀ x ≤ V, D.s x ≤ S) ∧
      V+2*S+1 < 2*(9*m+10) := by
  obtain ⟨a,b,c,d,e,f,g⟩ := shortChecks
  have two : 100 ≤ 10^m := D.pow_mono hm
  by_cases m3 : m ≤ 3
  · exact constantCeiling a (by decide) (by omega) (by omega) (by omega)
  have four : 10000 ≤ 10^m := D.pow_mono (by omega : 4 ≤ m)
  by_cases m6 : m ≤ 6
  · exact constantCeiling b (by decide) (by omega) (by omega) (by omega)
  by_cases m12 : m ≤ 12
  · exact constantCeiling c (by decide) (by omega) (by omega) (by omega)
  by_cases m23 : m ≤ 23
  · exact constantCeiling d (by decide) (by omega) (by omega) (by omega)
  by_cases m45 : m ≤ 45
  · exact constantCeiling e (by decide) (by omega) (by omega) (by omega)
  by_cases m79 : m ≤ 79
  · exact constantCeiling f (by decide) (by omega) (by omega) (by omega)
  by_cases m149 : m ≤ 149
  · exact constantCeiling g (by decide) (by omega) (by omega) (by omega)
  obtain ⟨p,lo,hi⟩ := D.ilog (9*m) (by omega)
  change 10^p ≤ 9*m at lo
  change 9*m < 10^(p+1) at hi
  have hp : 3 ≤ p := by
    by_cases h : 3 ≤ p
    · exact h
    have : 10^(p+1) ≤ 1000 := D.pow_mono (by omega : p+1 ≤ 3)
    omega
  obtain ⟨U,left,round,top,digit⟩ := pivot hp lo hi
  obtain ⟨W,rev,budget⟩ := excess hp lo
  have grow : 300*m+600 < 10^m := Reverse.growth D m (by omega)
  refine ⟨U+W,9*(p+1)+1,?_,by omega,fun x hx => shortSum (by omega),by omega⟩
  apply D.pivotRev (P:=U) (L:=9*(p+1)) (by omega)
  · intro x hx
    have : D.s x ≤ 9*(p+1) := D.lowDigits (p+1) _ (Nat.lt_of_lt_of_le hx top)
    unfold ZeroCycle.Short.Radix.F
    omega
  exact D.revMono rev (by omega) (Nat.le_refl _) (Nat.le_refl _)

end Classification.Decimal.Early

namespace Classification.Decimal.Early
open Ascend

set_option maxHeartbeats 2400000 in
private theorem predSum {a : Nat} (ha : 0 < a) (m : Nat) :
    D.s (a*10^m-1) = D.s (a-1)+9*m := by
  have pos : 0 < 10^m := D.pow_pos _
  have endp : D.s (10^m-1) = 9*m := by
    have g : D.s (10^m-1-0)+D.s 0 = 9*m := D.complement m 0 pos
    simpa only [Nat.sub_zero,D.s_zero,Nat.add_zero] using g
  have e : (a-1)*10^m+10^m = a*10^m := by rw [← Nat.succ_mul,show (a-1).succ = a by omega]
  have digits : D.s ((a-1)*10^m+(10^m-1)) = D.s (a-1)+D.s (10^m-1) :=
    D.prefixSum _ m _ (by change _ < 10^m;omega)
  rw [show a*10^m-1 = (a-1)*10^m+(10^m-1) by omega,digits,endp]

set_option maxHeartbeats 2400000 in
private theorem clockDigits {a m t j : Nat} (ha : 0 < a) (lt : a < 20)
    (lo : a/10*10*10^m ≤ t) (time : t+j+1 = a*10^m) :
    D.s t+D.s j = D.s (a*10^m-1) := by
  let q := t/10^m
  let u := t%10^m
  have pos : 0 < 10^m := D.pow_pos _
  have left : a/10*10 ≤ q := (Nat.le_div_iff_mul_le pos).mpr lo
  have right : q < a := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  have low : u < 10^m := Nat.mod_lt _ pos
  have mul : q*10^m+u = t := by unfold q u;rw [Nat.mul_comm,Nat.div_add_mod]
  have ext : (a-1-q)*10^m+q*10^m+10^m = a*10^m := by
    rw [← Nat.add_mul,← Nat.succ_mul,show (a-1-q+q).succ = a by omega]
  have split : j = (a-1-q)*10^m+(10^m-1-u) := by omega
  have d : D.s t = D.s q+D.s u := by
    rw [← mul];exact D.prefixSum q m u low
  have e : D.s j = D.s (a-1-q)+D.s (10^m-1-u) := by
    rw [split];exact D.prefixSum _ m _ (by change _ < 10^m;omega)
  have suffix : D.s (10^m-1-u)+D.s u = 9*m := D.complement m u low
  have leading : D.s q+D.s (a-1-q) = D.s (a-1) := by
    rw [digit (by omega : q < 100),digit (by omega : a-1-q < 100),
      digit (by omega : a-1 < 100)]
    unfold sum;omega
  rw [d,e,predSum ha];omega

set_option maxHeartbeats 2400000 in
theorem pair {m a b i x : Nat} (hm : 3 ≤ m)
    (row : (a = 3 ∧ b = 10) ∨ (a = 11 ∧ b = 20) ∨ (a = 14 ∧ b = 30) ∨
      (a = 1 ∧ b = 10) ∨ (a = 4 ∧ b = 20))
    (lo : a/10*10*10^m ≤ i) (hi : i ≤ a*10^m) (top : b*10^m ≤ x) :
    ∃ t y, t ≤ 2 ∧ b*10^m ≤ y ∧ Path 5 i x (a*10^m+t) y := by
  let C := a*10^m
  let B := b*10^m
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have pos : 0 < B := Nat.mul_pos hb (D.pow_pos _)
  have db : 10^m ∣ B := Nat.dvd_mul_left _ b
  have room := Nat.le_of_dvd pos db
  have cSum : D.s C = D.s a := by
    have e : D.s (C+0) = D.s a+D.s 0 := D.prefixSum a m 0 (D.pow_pos _)
    simpa only [Nat.add_zero,D.s_zero] using e
  have budgets : D.s (C-1) ≤ 9*m+4 ∧ D.s (C-1)+12 ≤ D.s (B-1)+5 ∧
      D.s C+9*m+10 ≤ D.s (B-1)+5 := by
    rw [cSum]
    unfold C B
    rw [predSum ha,predSum hb,digit (by omega : a-1 < 100),
      digit (by omega : b-1 < 100),digit (by omega : a < 100)]
    unfold sum;omega
  obtain ⟨V,S,rev,size,dig,gain⟩ := control m (by omega)
  obtain ⟨f,cap⟩ := rev (-12) (by decide)
  suffices run : ∀ j t z, t+j = C → i ≤ t → B ≤ z+1+f j →
      ∃ l y, l ≤ 2 ∧ B ≤ y ∧ Path 5 t z (C+l) y from
    run (C-i) i x (by unfold C;omega) (Nat.le_refl _) (by unfold B;omega)
  intro j
  induction j with
  | zero =>
    intro t z eq _ low
    rw [Nat.add_zero] at eq
    subst t
    by_cases hit : B ≤ z
    · exact ⟨0,z,by decide,hit,.refl _ _⟩
    have := (cap 0).2.1
    obtain ⟨k,y,hk,lim,high,path⟩ := twoSteps db pos budgets.2.2 size dig gain
      (by omega : B-1-z ≤ V)
    rw [show B-1-(B-1-z) = z by omega] at path
    exact ⟨k-C,y,by omega,high,by rw [Nat.add_sub_of_le (by omega : C ≤ k)];exact path⟩
  | succ j ih =>
    intro t z eq time low
    have clock : D.s t+D.s j = D.s (C-1) :=
      clockDigits ha (by omega) (Nat.le_trans lo time) (by unfold C at eq;omega)
    have next : B+D.s t ≤ z+D.s z+5+1+f j := by
      by_cases reached : B ≤ z
      · have := (cap j).1;omega
      let r := B-1-z
      have le : r ≤ f (j+1) := by unfold r;omega
      have := (cap (j+1)).2.1
      have step := (cap j).2.2 r le (by intro h;cases h)
      unfold ZeroCycle.Short.Radix.F at step
      have e := leftDigits db pos (by omega : r < 10^m)
      rw [show B-1-r = z by unfold r;omega] at e
      unfold r at *;omega
    have := (cap j).2.1
    let w := z+D.s z+5-D.s t
    have e : w+D.s t = z+D.s z+5 := by unfold w;omega
    obtain ⟨l,y,lim,high,path⟩ := ih (t+1) w (by omega) (by omega) (by omega)
    exact ⟨l,y,lim,high,.step e path⟩

end Classification.Decimal.Early

namespace Classification.Decimal.Early
open Ascend

set_option maxHeartbeats 2400000 in
private theorem boundaryDigits (t m : Nat) (ht : 0 < t) :
    D.s (t*10^m-1) = D.s (t-1)+9*m := by
  have pos : 0 < 10^m := D.pow_pos _
  have split : D.s ((t-1)*10^m+(10^m-1)) = D.s (t-1)+D.s (10^m-1) :=
    D.prefixSum (t-1) m _ (by change _ < 10^m;omega)
  have high : t*10^m = (t-1)*10^m+10^m := by
    rw [← Nat.succ_mul,show (t-1).succ = t by omega]
  have low : D.s (10^m-1-0)+D.s 0 = 9*m := D.complement m 0 pos
  rw [Nat.sub_zero,D.s_zero,Nat.add_zero] at low
  rw [show t*10^m-1 = (t-1)*10^m+(10^m-1) by omega,split,low]

set_option maxHeartbeats 2400000 in
theorem hold {m a b i x : Nat} (hm : 3 ≤ m)
    (row : (a = 10 ∧ b = 17) ∨ (a = 20 ∧ b = 36) ∨ (a = 10 ∧ b = 26))
    (lo : a*10^m ≤ i+7*10^m) (hi : i ≤ a*10^m) (top : b*10^m ≤ x) :
    ∃ y, (b-1)*10^m ≤ y ∧ Path 5 i x (a*10^m) y := by
  obtain ⟨p,V,rev,_,_,_,budget⟩ := profile (by omega : 4 ≤ m+2)
  have size : V < 10^m := by
    by_cases d : m = 3
    · subst m;omega
    by_cases e : m = 4
    · subst m;omega
    have g : 300*m+600 < 10^m := Reverse.growth D m (by omega)
    omega
  obtain ⟨f,ctl⟩ := ceilingOfRev (10^(m+1)) rev
  have pos : 0 < 10^m := D.pow_pos _
  have I : 0 < a*10^m := Nat.mul_pos (by omega) pos
  have J : 10^m ≤ b*10^m := Nat.le_mul_of_pos_left _ (by omega)
  have clockDiv : 10^(m+1) ∣ a*10^m := by
    rw [Nat.pow_succ',Nat.mul_comm 10,Nat.mul_comm a]
    exact Nat.mul_dvd_mul_left _ (by omega : 10 ∣ a)
  have weights : D.s (a-1) ≤ 10 ∧ D.s (a-1) = D.s (b-1)+2 := by
    rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rw [digEq _ (by decide),digEq _ (by decide)] <;> decide
  suffices go : ∀ n t z, t+n = a*10^m → n ≤ 10^(m+1) → b*10^m ≤ z+1+f n →
      ∃ y, (b-1)*10^m ≤ y ∧ Path 5 t z (a*10^m) y from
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
    have cost := leftDigits clockDiv I (show n < 10^(m+1) from small)
    rw [show a*10^m-1-n = t by omega,boundaryDigits a m (by omega)] at cost
    have goal : b*10^m+D.s t ≤ z+D.s z+5+1+f n := by
      by_cases reached : b*10^m ≤ z
      · have := ctl.fall n small
        omega
      let r := b*10^m-1-z
      have := ctl.bound (n+1) small
      have d := leftDigits (Nat.dvd_mul_left (10^m) b) (by omega)
        (show r < 10^m by unfold r;omega)
      rw [show b*10^m-1-r = z by unfold r;omega,boundaryDigits b m (by omega)] at d
      have := ctl.stay n small r (by unfold r;omega)
      unfold r at *;omega
    let y := z+D.s z+5-D.s t
    have step : y+D.s t = z+D.s z+5 := by unfold y;omega
    obtain ⟨v,h,g⟩ := ih (t+1) y (by omega) (by omega) (by omega)
    exact ⟨v,h,.step step g⟩

end Classification.Decimal.Early

namespace Classification.Decimal.Early
open Ascend

private def rounded (q i z : Nat) := z+(i+8*(z+5+q))%9

private def test : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,z => decide (1000 ≤ z)
  | n+1,i,q,z =>
    let v := rounded q i z
    decide (1000 ≤ z) || (decide (dig i ≤ v+dig v+6) &&
      test n (i+1) (2*q%9) (v+dig v+6-dig i))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem checked : ((List.range 3).all fun i =>
    [1,2,4,5,7,8].all fun q => test (102-i) i q 0) = true := by
  decide +kernel

set_option maxHeartbeats 2400000 in
private theorem sound {C n i x z : Nat} (align : 100 ∣ C) (time : i+n ≤ 102) (low : z ≤ x)
    (g : test n i (Envelope.phase 6 0 (C+i) (10*C+x)) z = true) :
    ∃ j y, j ≤ C+102 ∧ 10*C+1000 ≤ y ∧ Path 6 (C+i) (10*C+x) j y := by
  induction n generalizing i x z with
  | zero =>
    rw [test,decide_eq_true_eq] at g
    exact ⟨_,_,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    by_cases top : 1000 ≤ x
    · exact ⟨_,_,by omega,by omega,.refl _ _⟩
    simp only [test,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨safe,more⟩ := g.resolve_left (by omega)
    let v := rounded (Envelope.phase 6 0 (C+i) (10*C+x)) i z
    have candidate : v ≤ x ∧ v%9 = x%9 := by unfold v rounded Envelope.phase;omega
    have same : D.EqD v x := by
      refine ⟨((v/9:Nat):Int)-((x/9:Nat):Int),?_⟩
      change (v:Int) = x+9*_
      omega
    have lower : v+D.s v ≤ x+D.s x := D.monotone same candidate.1 (by change x < 1000;omega)
    rw [digEq v (by omega)] at lower
    have div : 10^3 ∣ 10*C := Nat.mul_dvd_mul_left 10 align
    have position := Speed.prefixDigits div (show x < 10^3 by omega)
    rw [Speed.tenShift] at position

    have clock := D.subadd C i
    rw [digEq i (by omega)] at clock
    let y := x+D.s (10*C+x)+6-D.s (C+i)
    change dig i ≤ v+dig v+6 at safe
    have eq : 10*C+y+D.s (C+i) = 10*C+x+D.s (10*C+x)+6 := by unfold y;omega
    have bound : v+dig v+6-dig i ≤ y := by unfold y;omega
    have next : Envelope.phase 6 0 (C+(i+1)) (10*C+y)=
        2*Envelope.phase 6 0 (C+i) (10*C+x)%9 := by
      have := residue (10*C+x)
      have := residue (C+i)
      unfold Envelope.phase;omega
    rw [← next] at more
    obtain ⟨j,w,lim,high,p⟩ := ih (by omega) bound more
    exact ⟨j,w,lim,high,.step eq p⟩

set_option maxHeartbeats 2400000 in
theorem localSix {C i x : Nat} (align : 100 ∣ C) (time : i ≤ 2)
    (ph : allowed 6 (C+i) (10*C+x) = true) :
    ∃ j y, j ≤ C+102 ∧ 10*C+1000 ≤ y ∧ Path 6 (C+i) (10*C+x) j y := by
  have g := checked
  simp only [List.all_eq_true,List.mem_range] at g
  have tag : Envelope.Tagged 6 0 (C+i) (10*C+x) := by
    unfold Envelope.Tagged Envelope.phase
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)]
    exact of_decide_eq_true ph
  exact sound align (by omega : i+(102-i) ≤ 102) (Nat.zero_le x)
    (g i (by omega) _ (Envelope.phases tag))

end Classification.Decimal.Early

namespace Classification.Decimal.Early
open Ascend

def Recover := ∀ {m c C B i x : Nat},
  2 ≤ m → 10^m ∣ C → 10^m ∣ B → 0 < B →
  D.s (C-1)+12 ≤ D.s (B-1)+c → D.s C+9*m+10 ≤ D.s (B-1)+c →
  i < C → C ≤ i+10^m → B ≤ x → D.s (C-1) ≤ D.s x+c+9*m →
  ∃ j y, i < j ∧ j ≤ C+2 ∧ B ≤ y ∧ Path c i x j y

variable {i x C T : Nat}

set_option maxHeartbeats 2400000 in
private theorem waitSix (recov : Recover) (align : 100 ∣ C)
    (early : i < C) (top : 10*C ≤ x) :
    ∃ B j y, 100 ∣ B ∧ 10*B ≤ x ∧ i < j ∧ j ≤ B+2 ∧ 10*B ≤ y ∧ Path 6 i x j y := by
  obtain ⟨m,hm,B,t,div,drop,eq,lt,high,digit⟩ :=
    chooseBoundary align early (by omega : C ≤ x/10)
  have bd : 100 ∣ B := Nat.dvd_trans (Nat.pow_dvd_pow 10 hm) div
  have b : D.s (10*B-1) = D.s (B-1)+9 := by
    rw [show 10*B-1 = 10*(B-1)+9 by omega]
    exact D.digit _ _ (by decide)
  have d : D.s x = D.s (x/10)+x%10 := D.s_div _
  obtain ⟨j,y,prog,lim,hit,p⟩ :=
    recov (c:=6) (i:=i) (x:=x) hm div (Nat.dvd_mul_left_of_dvd div 10)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨B,j,y,bd,by omega,prog,lim,hit,p⟩

set_option maxHeartbeats 2400000 in
private theorem stepSix (recov : Recover) (align : 100 ∣ C) (time : i ≤ C+2)
    (top : 10*C ≤ x) (ph : allowed 6 i x = true) :
    ∃ B j y, 100 ∣ B ∧ (10*B ≤ x ∨ B = C+100) ∧
      i < j ∧ j ≤ B+2 ∧ 10*B ≤ y ∧ Path 6 i x j y := by
  have wait {A : Nat} (div : 100 ∣ A) (early : i < A) (high : 10*A ≤ x) :
      ∃ B j y, 100 ∣ B ∧ (10*B ≤ x ∨ B = C+100) ∧
        i < j ∧ j ≤ B+2 ∧ 10*B ≤ y ∧ Path 6 i x j y := by
    obtain ⟨B,j,y,bd,low,g⟩ := waitSix recov div early high
    exact ⟨B,j,y,bd,.inl low,g⟩
  by_cases early : i < C
  · exact wait align early top
  have bd := Nat.dvd_add align (Nat.dvd_refl 100)
  by_cases high : 10*(C+100) ≤ x
  · exact wait bd (by omega) high
  have start : C+(i-C) = i := by omega
  have height : 10*C+(x-10*C) = x := Nat.add_sub_of_le top
  obtain ⟨j,y,lim,hit,p⟩ := localSix (x:=x-10*C) align (by omega : i-C ≤ 2)
    (by rw [start,height];exact ph)
  rw [start,height] at p
  exact ⟨C+100,j,y,bd,.inr rfl,p.strict (by omega),by omega,by omega,p⟩

set_option maxHeartbeats 2400000 in
private theorem reachSix {C i x : Nat} (recov : Recover) (tot : 100 ∣ T)
    (align : 100 ∣ C) (le : C ≤ T) (time : i ≤ C+2)
    (top : 10*C ≤ x) (ph : allowed 6 i x = true) :
    ∃ j y, j ≤ T+2 ∧ 10*T ≤ y ∧ Path 6 i x j y := by
  by_cases hit : 10*T ≤ x
  · exact ⟨i,x,by omega,hit,.refl _ _⟩
  obtain ⟨B,j,y,div,low,prog,lim,high,p⟩ := stepSix recov align time top ph
  have bound : B ≤ T := by
    obtain ⟨a,e⟩ := align
    obtain ⟨b,f⟩ := tot
    omega
  obtain ⟨k,z,t,h,q⟩ := reachSix recov tot div bound lim high (p.phase ph)
  exact ⟨k,z,t,h,p.trans q⟩
termination_by T+2-i
decreasing_by omega

set_option maxHeartbeats 2400000 in
theorem six {i x T : Nat} (recov : Recover) (align : 100 ∣ T) (pos : 0 < T)
    (time : i ≤ 2) (ph : allowed 6 i x = true) :
    ∃ j y, j ≤ T+2 ∧ 10*T ≤ y ∧ Path 6 i x j y :=
  reachSix recov align (Nat.dvd_zero _) (Nat.le_of_lt pos) time (Nat.zero_le _) ph

end Classification.Decimal.Early

namespace Classification.Decimal.Early
open Ascend

set_option maxHeartbeats 2400000 in
private theorem separate {m b N z : Nat}
    (prefixOK : ∀ q < N, D.s (b+q) = D.s b+D.s q) (lt : z < N*10^m) :
    D.s (b*10^m+z) = D.s (b*10^m)+D.s z := by
  let q := z/10^m
  let r := z%10^m
  have pos : 0 < 10^m := D.pow_pos _
  have hi : q < N := (Nat.div_lt_iff_lt_mul pos).mpr lt
  have low : r < 10^m := Nat.mod_lt _ pos
  have eq : q*10^m+r = z := by unfold q r;rw [Nat.mul_comm,Nat.div_add_mod]
  have a : D.s ((b+q)*10^m+r) = D.s (b+q)+D.s r := D.prefixSum _ m r low
  have d : D.s (q*10^m+r) = D.s q+D.s r := D.prefixSum _ m r low
  have f : D.s (b*10^m+0) = D.s b+D.s 0 := D.prefixSum _ m _ pos
  rw [Nat.add_zero,D.s_zero,Nat.add_zero] at f
  rw [Nat.add_mul,Nat.add_assoc,eq,prefixOK q hi] at a
  rw [eq] at d
  rw [a,f,d,Nat.add_assoc]

set_option maxHeartbeats 2400000 in
theorem sprint {m a b N t x : Nat} (hm : 3 ≤ m)
    (row : (a = 10 ∧ b = 11 ∧ N = 9) ∨ (a = 20 ∧ b = 30 ∧ N = 70) ∨
      (a = 10 ∧ b = 20 ∧ N = 80) ∨ (a = 0 ∧ b = 1 ∧ N = 9))
    (time : t ≤ 2) (top : b*10^m ≤ x) (ph : allowed 5 (a*10^m+t) x = true) :
    ∃ j y, j ≤ a*10^m+N*10^(m-1)+2 ∧ (b+N)*10^m ≤ y ∧ Path 5 (a*10^m+t) x j y := by
  have side : 0 < N ∧ N ≤ 80 ∧ a < 100 ∧ b < 100 ∧ b+N ≤ 100 := by omega
  have clock (q : Nat) (l : q < 10) : D.s (a+q) = D.s a+D.s q := by
    rw [digit (by omega),digit (by omega),digit (by omega)]
    unfold sum;omega
  have space (q : Nat) (l : q < N) : D.s (b+q) = D.s b+D.s q := by
    rw [digit (by omega),digit (by omega),digit (by omega)]
    unfold sum;omega
  have gap : D.s b = D.s a+1 := by
    rw [digit (by omega),digit (by omega)]
    unfold sum;omega
  have digitBlock (q : Nat) : D.s (q*10^m) = D.s q := by
    have eq : D.s (q*10^m+0) = D.s q+D.s 0 := D.prefixSum _ _ _ (D.pow_pos _)
    simpa only [Nat.add_zero,D.s_zero] using eq
  have price : 6+D.s (a*10^m) = 5+D.s (b*10^m) := by
    rw [digitBlock,digitBlock,gap];omega
  have tag : allowed 6 t (x-b*10^m) = true := by
    have := residue (a*10^m)
    have := residue (b*10^m)
    unfold allowed at ph ⊢
    rw [decide_eq_true_eq] at ph ⊢
    omega
  have div : 100 ∣ N*10^(m-1) :=
    Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 10 (by omega : 2 ≤ m-1)) N
  have big : 100 ≤ 10^(m-1) := D.pow_mono (by omega : 2 ≤ m-1)
  have pos : 0 < N*10^(m-1) := Nat.mul_pos side.1 (by omega)
  have recov : Recover := by intro m c C B i x;exact recover control
  obtain ⟨j,y,lim,topY,p⟩ := six recov div pos time tag
  have scale : 10^m = 10*10^(m-1) := by
    rw [← Nat.pow_succ',show (m-1).succ = m by omega]
  have upper := Nat.mul_le_mul_right (10^(m-1)) side.2.1
  have room : N*10^(m-1)+2 ≤ 10*10^m := by omega
  have high : N*10^m ≤ y := by rw [scale,Nat.mul_left_comm];exact topY
  obtain ⟨k,z,l,h,q⟩ := Speed.translate price
    (fun _ lt => separate clock (Nat.lt_of_lt_of_le lt room)) (fun _ => separate space)
    p lim high
  rw [Nat.add_sub_of_le top] at q
  rw [Nat.add_mul]
  exact ⟨k,z,by omega,h,q⟩

set_option maxHeartbeats 2400000 in
private theorem nearPower {m x : Nat} (hm : 64 ≤ m) (low : 10^m ≤ x+11*(m+2)) :
    ∃ t z, t ≤ 2 ∧ 10^m ≤ z ∧ Path 5 0 x t z := by
  have gain (v : Nat) (lo : 10^m ≤ v+11*(m+2)) (hi : v < 10^m) : 8*m ≤ D.s v := by
    let r := 10^m-1-v
    have small : r ≤ 81*m := by unfold r;omega
    have a : D.s (10^m-1-r)+D.s r = 9*m := D.complement m r (by change r < 10^m;unfold r;omega)
    rw [show 10^m-1-r = v by unfold r;omega] at a
    have := Speed.shortDigits hm small
    omega
  by_cases top : 10^m ≤ x
  · exact ⟨0,x,by decide,top,.refl _ _⟩
  have := gain x low (by omega)
  let v := x+D.s x+5
  have one : v+D.s 0 = x+D.s x+5 := by rw [D.s_zero,Nat.add_zero]
  by_cases hit : 10^m ≤ v
  · exact ⟨1,v,by decide,hit,.step one (.refl _ _)⟩
  have := gain v (by omega) (by omega)
  exact ⟨2,v+D.s v+4,by decide,by omega,.step one
    (.step (by rw [show D.s (0+1) = 1 from D.small 1 (by decide)]) (.refl _ _))⟩

set_option maxHeartbeats 2400000 in
theorem climb {m x : Nat} (hm : 64 ≤ m) (low : 10^m ≤ x+11*(m+2)) (ph : allowed 5 0 x = true) :
    ∃ j y, j ≤ 10^m ∧ 10*10^m ≤ y ∧ Path 5 0 x j y := by
  obtain ⟨t,z,time,top,p⟩ := nearPower hm low
  obtain ⟨j,y,lim,high,q⟩ := sprint (a:=0) (b:=1) (N:=9) (x:=z)
    (by omega : 3 ≤ m) (by decide) time (by rw [Nat.one_mul];exact top)
    (by rw [Nat.zero_mul,Nat.zero_add];exact p.phase ph)
  rw [Nat.zero_mul,Nat.zero_add] at lim q
  have big : 100 ≤ 10^(m-1) := D.pow_mono (by omega : 2 ≤ m-1)
  have scale : 10^m = 10*10^(m-1) := by
    rw [← Nat.pow_succ',show (m-1).succ = m by omega]
  exact ⟨j,y,by omega,high,p.trans q⟩

end Classification.Decimal.Early

namespace Classification.Decimal.Early
open Ascend

def Fast (m : Nat) := ∀ {i x : Nat}, i ≤ 2 → allowed 5 i x = true →
  ∃ j y, j ≤ 3*10^(m-1) ∧ 10^m ≤ y ∧ Path 5 i x j y

set_option maxHeartbeats 2400000 in
private theorem blockSum (a m : Nat) : D.s (a*10^m) = D.s a := by
  have h : D.s (a*10^m+0) = D.s a+D.s 0 := D.prefixSum a m _ (D.pow_pos _)
  simpa only [Nat.add_zero,D.s_zero] using h

set_option maxHeartbeats 2400000 in
private theorem appendDigits {a m n : Nat} (small : a < 90) (lim : a%10+n ≤ 10)
    (z : Nat) (lt : z < n*10^m) : D.s (a*10^m+z) = D.s (a*10^m)+D.s z := by
  let q := z/10^m
  have hi : q < n := (Nat.div_lt_iff_lt_mul (D.pow_pos m)).mpr lt
  have add (r : Nat) (hr : r < n) : D.s (a+r) = D.s a+D.s r := by
    rw [digit (by omega),digit (by omega),digit (by omega)]
    unfold sum;omega
  have g : D.s ((a+q)*10^m+z%10^m) = D.s (a+q)+D.s (z%10^m) :=
    D.prefixSum _ m _ (Nat.mod_lt _ (D.pow_pos m))
  rw [Nat.add_mul,Nat.add_assoc,Nat.mul_comm q,Nat.div_add_mod,add q hi] at g
  have h : D.s z = D.s q+D.s (z%10^m) := D.splitDigit z m
  rw [g,blockSum,h,Nat.add_assoc]

set_option maxHeartbeats 2400000 in
private theorem transfer {m a b i x c T E : Nat} (hm : 3 ≤ m)
    (row : (a = 3 ∧ b = 10) ∨ (a = 11 ∧ b = 20) ∨ (a = 14 ∧ b = 30) ∨
      (a = 1 ∧ b = 10) ∨ (a = 4 ∧ b = 20))
    (lo : a/10*10*10^m ≤ i) (hi : i ≤ a*10^m) (top : b*10^m ≤ x) (ph : allowed 5 i x = true)
    (clock : a%10+T ≤ 10) (space : b%10+E ≤ 10) (price : c+D.s a = 5+D.s b)
    (localPath : ∀ t v, t ≤ 2 → allowed c t v = true →
      ∃ j y, j ≤ T*10^m ∧ E*10^m ≤ y ∧ Path c t v j y) :
    ∃ j y, a*10^m ≤ j ∧ j ≤ (a+T)*10^m ∧ (b+E)*10^m ≤ y ∧ Path 5 i x j y := by
  obtain ⟨t,v,time,high,p⟩ := pair hm row lo hi top
  have eq : c+D.s (a*10^m) = 5+D.s (b*10^m) := by rw [blockSum,blockSum,price]
  have tag : allowed c t (v-b*10^m) = true := by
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

set_option maxHeartbeats 2400000 in
theorem goThree {m a b i x : Nat} (hm : 3 ≤ m)
    (row : (a = 3 ∧ b = 10) ∨ (a = 14 ∧ b = 30) ∨ (a = 4 ∧ b = 20))
    (lo : a/10*10*10^m ≤ i) (hi : i ≤ a*10^m) (top : b*10^m ≤ x) (ph : allowed 5 i x = true) :
    ∃ j y, a*10^m ≤ j ∧ j ≤ (a+(10-a%10))*10^m ∧ (b+(10-a%10))*10^m ≤ y ∧
      Path 5 i x j y := by
  apply transfer (c:=3) hm (by omega) lo hi top ph (by omega) (by omega)
  · rw [digit (by omega),digit (by omega)]
    unfold sum;omega
  intro t v time tag
  have div : 100 ∣ (10-a%10)*10^m :=
    Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 10 (by omega : 2 ≤ m)) _
  exact alignedLower (by decide) div (Nat.mul_pos (by omega) (D.pow_pos _)) time tag
    (fun _ => .inl (by decide))

set_option maxHeartbeats 2400000 in
theorem goFive {m a b i x : Nat} (hm : 3 ≤ m) (fast : Fast (m+1))
    (row : (a = 11 ∧ b = 20) ∨ (a = 1 ∧ b = 10))
    (lo : a/10*10*10^m ≤ i) (hi : i ≤ a*10^m) (top : b*10^m ≤ x) (ph : allowed 5 i x = true) :
    ∃ j y, a*10^m ≤ j ∧ j ≤ (a+3)*10^m ∧ (b+10)*10^m ≤ y ∧ Path 5 i x j y := by
  apply transfer (c:=5) hm (by omega) lo hi top ph (by omega) (by omega)
  · rw [digit (by omega),digit (by omega)]
    unfold sum;omega
  intro t v time tag
  rw [← Nat.pow_succ']
  exact fast time tag

end Classification.Decimal.Early

namespace Classification.Decimal.Early
open Ascend GateBound Clock

def Jump (m : Nat) := ∀ {x : Nat}, 10^m ≤ x+11*(m+2) → allowed 5 0 x = true →
  ∃ j y, j ≤ 20*10^m ∧ 90*10^m ≤ y ∧ Path 5 0 x j y

set_option maxHeartbeats 2400000 in
private theorem addPower {n v : Nat} (lt : v < 9*10^n) :
    D.s (10^n+v) = D.s (10^n)+D.s v := by
  have q : v/10^n < 9 := (Nat.div_lt_iff_lt_mul (D.pow_pos n)).mpr lt
  have split : D.s v = D.s (v/10^n)+D.s (v%10^n) := D.splitDigit v n
  have f : D.s ((1+v/10^n)*10^n+v%10^n) = D.s (1+v/10^n)+D.s (v%10^n) :=
    D.prefixSum _ n _ (Nat.mod_lt _ (D.pow_pos n))
  rw [Nat.add_mul,Nat.one_mul,Nat.add_assoc,Nat.mul_comm (v/10^n),Nat.div_add_mod,
    D.small (1+v/10^n) (by change _ < 10;omega)] at f
  rw [f,split,D.small (v/10^n) (by change _ < 10;omega),show D.s (10^n) = 1 from D.powSum n,
    Nat.add_assoc]

set_option maxHeartbeats 2400000 in
theorem highDip {m u r : Nat} {w : Int} (hm : 64 ≤ m) (s : Scene (m+2) 3 u)
    (jump : Jump m) (p : Run D (m+2) 5 u (10^(m+1)) r w)
    (high : ((10^(m+1)+10^m:Nat):Int) ≤ w+((11*(m+2):Nat):Int)) : Dip (m+2) u := by
  let Q := 10^(m+1)
  have scale : Q = 10*10^m := Nat.pow_succ'
  have endScale : 10^(m+2) = 10*Q := Nat.pow_succ'
  have grow : 300*m+600 < 10^m := Reverse.growth D _ (by omega)
  change ((Q+10^m:Nat):Int) ≤ w+((11*(m+2):Nat):Int) at high
  let x := w.toNat-Q
  have eq : Q+x = w.toNat := by unfold x;omega
  have tag := runTag s p (by omega)
  have ph : allowed 5 0 x = true := by
    change Envelope.Tagged 5 0 Q w.toNat at tag
    unfold Envelope.Tagged Envelope.phase at tag
    unfold allowed
    rw [decide_eq_true_eq];omega
  obtain ⟨j,y,lim,top,path⟩ := jump (by omega : 10^m ≤ x+11*(m+2)) ph
  have clock (t : Nat) (lt : t < 20*10^m) : D.s (Q+t) = D.s Q+D.s t :=
    addPower (by change t < 9*Q;omega)
  have pos (v : Nat) (lt : v < 90*10^m) : D.s (Q+v) = D.s Q+D.s v :=
    addPower (by change v < 9*Q;omega)
  obtain ⟨l,z,time,hit,q⟩ := Speed.translate (show 5+D.s Q = 5+D.s Q from rfl)
    clock pos path lim top
  rw [Nat.add_zero,eq] at q
  have run : Run D (m+2) 5 u Q r w.toNat := by
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ w)];exact p
  obtain ⟨k,v,lt,highV,prefixPath,repeatAt⟩ := GateBound.truncate s run q (by omega) (by omega)
  have b : w < ((10^(m+2):Nat):Int) := runHigh D (fits D s.setup) p
  have order := prefixPath.strict (by omega)
  exact dipOfRepeat s (by change Q ≤ k;omega) (by change k < 3*Q;omega) repeatAt

end Classification.Decimal.Early

namespace Classification.Decimal.Early
open Ascend

set_option maxHeartbeats 2400000 in
theorem promote {m : Nat} (hm : 3 ≤ m) (fast : Fast (m+1)) : Fast (m+2) := by
  intro i x hi ph
  have big : 100 ≤ 10^(m-1) := D.pow_mono (by omega : 2 ≤ m-1)
  have pow : 10^m = 10*10^(m-1) := by rw [← Nat.pow_succ',show (m-1).succ = m by omega]
  obtain ⟨t,z,hz,top,p⟩ := fast hi ph
  rw [Nat.add_sub_cancel] at hz
  rw [Nat.pow_succ'] at top
  obtain ⟨u,v,lo,lim,high,q⟩ := goThree (a:=3) (b:=10) hm (by decide)
    (by omega) hz top (p.phase ph)
  obtain ⟨w,hw,r⟩ := hold (a:=10) (b:=17) hm (by decide) (by omega) lim high
  have first := p.trans (q.trans r)
  obtain ⟨j,y,time,up,f⟩ := sprint (a:=10) (b:=11) (N:=9) (t:=0) (x:=w) hm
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
  obtain ⟨t',z',ht',hz',last⟩ := sprint (a:=20) (b:=30) (N:=70) (t:=0) (x:=d) hm
    (by decide) (by decide) (by omega) (finish.phase ph)
  rw [show m+2-1 = m+1 by omega,show 10^(m+2) = 100*10^m by rw [Nat.pow_add,Nat.mul_comm],Nat.pow_succ']
  exact ⟨t',z',by omega,by omega,finish.trans last⟩

set_option maxHeartbeats 2400000 in
theorem fast {h : Nat} (hh : 4 ≤ h) : Fast h := by
  induction h with
  | zero => omega
  | succ n ih =>
    by_cases eq : n = 3
    · subst n;exact fun t p => base t p
    have b := promote (by omega : 3 ≤ n-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n),show n-1+2 = n+1 by omega] at b
    exact b (ih (by omega))

set_option maxHeartbeats 2400000 in
theorem jump {m : Nat} (hm : 64 ≤ m) : Jump m := by
  intro x low ph
  have big : 100 ≤ 10^(m-1) := D.pow_mono (by omega : 2 ≤ m-1)
  have pow : 10^m = 10*10^(m-1) := by rw [← Nat.pow_succ',show (m-1).succ = m by omega]
  have large : 3 ≤ m := by omega
  obtain ⟨i,z,time,top,p⟩ := climb hm low ph
  obtain ⟨j,v,lo,hi,up,q⟩ := goFive (a:=1) (b:=10) large (fast (by omega))
    (by decide) (by omega) (by omega) top (p.phase ph)
  have path := p.trans q
  obtain ⟨k,w,start,stop,high,r⟩ := goThree (a:=4) (b:=20) large (by decide)
    (by omega) hi up (path.phase ph)
  obtain ⟨b,hb,g⟩ := hold (a:=10) (b:=26) large (by decide) (by omega) stop high
  have first := path.trans (r.trans g)
  obtain ⟨u,y,lim,hit,last⟩ := sprint (a:=10) (b:=20) (N:=80) (t:=0) (x:=b) large
    (by decide) (by decide) (by omega) (first.phase ph)
  exact ⟨u,y,by omega,by omega,first.trans last⟩

end Classification.Decimal.Early

namespace Classification.Decimal
open GateBound

set_option maxHeartbeats 2400000 in
theorem dip : FifthDip := by
  obtain ⟨L,b⟩ := Lag.splitAtQ
  refine ⟨L+100,?_⟩
  intro h hh u s
  obtain ⟨n,rfl⟩ : ∃ n, h = n+3 := ⟨h-3,by omega⟩
  have lt : Lag.Q n < 10^(n+3) := by
    rw [Lag.eqQ];exact D.powStrict (by omega : n+2 < n+3)
  obtain ⟨r,_,w,p⟩ := Clock.visit D s.setup lt
  have split := b n (by omega) s p
  rw [Lag.eqQ] at p
  rcases split with low|high
  · rw [Lag.eqQ] at low
    have pos : 0 < 10^(n+2) := D.pow_pos _
    refine ⟨10^(n+2),r,w,p,?_,?_,?_⟩
    all_goals rw [show n+3-1 = n+2 by omega]

    · omega
    rw [show n+3-4 = n-1 by omega];exact low
  apply Early.highDip (m:=n+1) (by omega) s (Early.jump (by omega)) p
  rw [show 10^(n+1+1)+10^(n+1) = Lag.J n by
    rw [Lag.J,Nat.pow_succ',Nat.pow_succ'];omega]
  exact high

set_option maxHeartbeats 2400000 in
theorem allMarks [Fact OMA.R_mo_385747_R3.H1] : ToMarks :=
  marksOfEntries (entryLaw (firstTwoOfWindow (windowOfDip dip)))

set_option maxHeartbeats 2400000 in
theorem allUnits [Fact OMA.R_mo_385747_R3.H1] (e : Nat) : OneLabel 10 e 9 decLabel 1 := units allMarks e

end Classification.Decimal

/- 余数 3 和 6 的情形。将两种相位归约到同一局部相遇点。 -/

namespace Classification.Decimal.PairCycle
open Ascend

def Mode (c p : Nat) := (c = 0 ∧ p = 6) ∨ (c = 1 ∧ (p = 3 ∨ p = 6))

def Tag (c p i x : Nat) :=
  (x+c+8*(i+1))%9 = if i%2 = 0 then p else 9-p

def Deficit (c p j x : Nat) :=
  (j+c+8*(x+2))%9 = if j%2 = 0 then p else 9-p

def Ready (c p i x : Nat) :=
  i+1 ≤ x+c ∧ (c = 0 → i%10 ≤ 2) ∧ (c = 1 → p = 6 → i ≤ 2 ∨ 8 ≤ i)

def Limit (m : Nat) := if m ≤ 13 then 10 else 21
def Cap (m : Nat) := if m = 2 then 36 else if m = 3 then 90 else if m ≤ 13 then 180
  else if m ≤ 111 then 1839 else 12*(9*m)

def Boundary (C m : Nat) :=
  2 ≤ m ∧ 10^m ∣ C ∧ 0 < C ∧ D.s (C-1)+1 = D.s C+9*m

variable {c p i x j y C m : Nat}

set_option maxHeartbeats 2400000 in
theorem Tag.shift (align : 100 ∣ C) (h : Tag c p (C+i) (C+x)) :
    Tag c p i x := by
  unfold Tag at *
  split at h <;> split <;> omega

set_option maxHeartbeats 2400000 in
theorem Tag.step (a : Mode c p) (h : Tag c p i x) (step : y+D.s i = x+D.s x+c) :
    Tag c p (i+1) y := by
  have := residue i
  have := residue x
  unfold Tag at *
  unfold Mode at a
  split at h <;> split <;> omega

set_option maxHeartbeats 2400000 in
theorem Tag.path (a : Mode c p) (h : Tag c p i x) (q : Path c i x j y) : Tag c p j y := by
  induction q with
  | refl => exact h
  | step e _ ih => exact ih (h.step a e)

end Classification.Decimal.PairCycle

namespace Classification.Decimal.PairCycle

structure Ceiling (c p m : Nat) (f : Nat → Nat) : Prop where
  bound : ∀ i, f i ≤ Cap m
  fall : ∀ i, 9*m ≤ f i+2+c+D.s i
  stay : ∀ i x, x ≤ f (i+1) → Deficit c p (i+1) x → x+D.s x ≤ f i+c+D.s i

namespace Short

def round (c p d i v : Nat) :=
  v-(v+1+8*(i+d+c)+(if i%2 = 0 then 9-p else p))%9

def next (c p H d i v : Nat) :=
  let z := round c p d i v
  max (H-2) (z+dig z)-(c+d+dig i)

def scan (c p H V d : Nat) : Nat → Nat → Bool
  | 0,v => decide (v ≤ V)
  | i+1,v => decide (v ≤ V) && scan c p H V d i (next c p H d i v)

def test (H V : Nat) := (List.range 9).all fun d =>
  scan 0 6 H V d 100 V && scan 1 3 H V d 100 V && scan 1 6 H V d 100 V

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem checks : test 18 36 = true ∧ test 27 90 = true ∧ test 117 180 = true := by
  decide +kernel

variable {c p H V d i j v x n : Nat}

set_option maxHeartbeats 2400000 in
theorem sound (ok : scan c p H V d n v = true) :
    ∃ f : Nat → Nat, f n = v ∧ (∀ i ≤ n, f i ≤ V) ∧
      ∀ i < n, f i = next c p H d i (f (i+1)) := by
  induction n generalizing v with
  | zero =>
    rw [scan,decide_eq_true_eq] at ok
    exact ⟨fun _ => v,rfl,fun _ _ => ok,by intro;omega⟩
  | succ n ih =>
    rw [scan,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨f,last,bd,step⟩ := ih ok.2
    let g := fun i => if i ≤ n then f i else v
    refine ⟨g,by unfold g;rw [if_neg (by omega)],?_,?_⟩
    · intro i _
      unfold g;split
      next a => exact bd _ a
      exact ok.1
    intro i hi
    rw [show g i = f i by unfold g;rw [if_pos (by omega)]]
    by_cases eq : i = n
    · subst i;rw [last,show g (n+1) = v by unfold g;rw [if_neg (by omega)]]
    rw [show g (i+1) = f (i+1) by unfold g;rw [if_pos (by omega)]]
    exact step _ (by omega)

set_option maxHeartbeats 2400000 in
theorem rounded (small : v < 1000) (le : x ≤ v)
    (tag : Deficit c p (j+1) x) :
    let z := round c p (j/100%9) (j%100) v
    x+D.s x ≤ z+dig z := by
  intro z
  have g : x ≤ z ∧ x%9 = z%9 := by
    unfold z round
    unfold Deficit at tag
    split at tag <;> split <;> omega
  have low : z ≤ v := Nat.sub_le _ _
  rw [← digEq _ (by omega)]
  exact Envelope.sameBlock g.1 g.2 (by omega)

set_option maxHeartbeats 2400000 in
theorem ceiling {m : Nat} (mode : Mode c p) (ok : test H (Cap m) = true)
    (hi : Cap m < 1000) (le : 9*m ≤ H) : ∃ f, Ceiling c p m f := by
  have words (d : Nat) : ∃ f : Nat → Nat, f 100 = Cap m ∧ (∀ i ≤ 100, f i ≤ Cap m) ∧
      ∀ i < 100, f i = next c p H (d%9) i (f (i+1)) := by
    apply sound
    have check := List.all_eq_true.mp ok (d%9) (List.mem_range.mpr (by omega))
    rw [Bool.and_eq_true,Bool.and_eq_true] at check
    rcases mode with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩
    · exact check.1.1
    · exact check.1.2
    exact check.2
  let f := fun d => Classical.choose (words d)
  have spec (d : Nat) : f d 100 = Cap m ∧ (∀ i ≤ 100, f d i ≤ Cap m) ∧
      ∀ i < 100, f d i = next c p H (d%9) i (f d (i+1)) := Classical.choose_spec (words d)
  let b := fun j => f (j/100) (j%100)
  have bd (j : Nat) : b j ≤ Cap m := (spec _).2.1 _ (by omega)
  have digit (j : Nat) : j/100%9+dig (j%100) ≤ D.s j := by
    have a : D.s j = D.s (j/100)+D.s (j%100) := D.splitDigit j 2
    rw [a,← digEq _ (by omega),residue (j/100)]
    exact Nat.add_le_add_right (Nat.mod_le _ _) _
  refine ⟨b,bd,?_,?_⟩
  · intro j
    have eq : b j = _ := (spec (j/100)).2.2 (j%100) (by omega)
    have := digit j
    dsimp only [next] at eq;omega
  intro j x hx phase
  have same : b (j+1) ≤ f (j/100) (j%100+1) := by
    by_cases last : j%100+1 = 100
    · rw [last,(spec _).1];exact bd _
    unfold b
    rw [show (j+1)/100 = j/100 by omega,show (j+1)%100 = j%100+1 by omega]

  have eq : b j = _ := (spec (j/100)).2.2 (j%100) (by omega)
  have g := rounded (Nat.lt_of_le_of_lt ((spec (j/100)).2.1 (j%100+1) (by omega)) hi)
    (Nat.le_trans hx same) phase
  have := digit j
  dsimp only [next] at eq;dsimp only at g;omega

set_option maxHeartbeats 2400000 in
theorem small {m : Nat} (mode : Mode c p) (hm : 2 ≤ m) (small : m ≤ 13) :
    Cap m < 10^m ∧ ∃ f, Ceiling c p m f := by
  obtain ⟨a,b,g⟩ := checks
  by_cases two : m = 2
  · subst m;exact ⟨by decide,ceiling mode a (by decide) (by decide)⟩
  by_cases three : m = 3
  · subst m;exact ⟨by decide,ceiling mode b (by decide) (by decide)⟩
  have lim : 10000 ≤ 10^m := D.pow_mono (by omega : 4 ≤ m)
  have eq : Cap m = 180 := by rw [Cap,if_neg two,if_neg three,if_pos small]
  exact ⟨by omega,ceiling (H:=117) mode (by rw [eq];exact g) (by omega) (by omega)⟩

end Short
end Classification.Decimal.PairCycle

namespace Classification.Decimal.PairCycle
open Ascend

variable {C c m x n t H v : Nat}

private def upper (v : Nat) := if v < 10 then 2*v else Ascend.cap v

set_option maxHeartbeats 2400000 in
private theorem upperBound {r : Nat} (le : r ≤ v) (small : v < 2000) :
    r+D.s r ≤ upper v := by
  unfold upper
  split
  · rw [D.small r (by change _ < 10;omega)]
    omega
  exact capBound le small

private def clear (H : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | n+1,t,v =>
    let r := upper v+1+dig t
    decide (v < 2000) && (decide (r < H) ||
      (decide (r-H ≤ v) && clear H n (t+1) (r-H)))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem smallChecks :
    clear 18 5 0 36 = true ∧ clear 27 10 0 90 = true ∧
    clear 36 10 0 180 = true ∧ clear 126 19 0 1839 = true := by
  decide +kernel

set_option maxHeartbeats 2400000 in
private theorem next (bd : PairCycle.Boundary C m) (time : t < 21)
    (neg : x < C) (room : C-1-x+12 ≤ 10^m) (c : Nat) :
    ∃ y, y+D.s (C+t) = x+D.s x+c ∧
      (y < C → C-1-y+9*m+c = C-1-x+D.s (C-1-x)+1+D.s t) := by
  obtain ⟨order,div,pos,drop⟩ := bd
  have below := leftDigits div pos (by omega : C-1-x < 10^m)
  rw [show C-1-(C-1-x) = x by omega] at below
  have high : 100 ≤ 10^m := D.pow_mono order
  have above := Speed.prefixDigits div (by omega : t < 10^m)
  have dx : D.s (C-1-x) ≤ 9*m := D.lowDigits m _ (by change _ < 10^m;omega)
  have dt : D.s t ≤ 10 := by rw [digit (by omega),sum];omega
  have := Nat.le_of_dvd pos div
  have enough : D.s (C+t) ≤ x+D.s x+c := by omega
  refine ⟨x+D.s x+c-D.s (C+t),by omega,?_⟩
  intro h
  omega

private def ReturnBy (C c x t n : Nat) :=
  ∃ j y, j ≤ t+n ∧ C ≤ y ∧ Path c (C+t) x (C+j) y

set_option maxHeartbeats 2400000 in
private theorem checkedReturn (bd : PairCycle.Boundary C m) (time : t+n ≤ 21)
    (weight : H ≤ 9*m) (size : v+12 ≤ 10^m) (low : C ≤ x+1+v)
    (test : clear H n t v = true) : ReturnBy C c x t n := by
  induction n generalizing x t v with
  | zero => rw [clear] at test;contradiction
  | succ n ih =>
    by_cases hit : C ≤ x
    · exact ⟨t,x,by omega,hit,.refl _ _⟩
    simp only [clear,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at test
    obtain ⟨y,step,nextDef⟩ := next bd (by omega : t < 21) (by omega : x < C) (by omega) c
    by_cases enough : C ≤ y
    · exact ⟨t+1,y,by omega,enough,.step step (.refl _ _)⟩
    have eq := nextDef (by omega)
    have := upperBound (by omega : C-1-x ≤ v) test.1
    have := digEq t (by omega)
    obtain ⟨smaller,more⟩ := test.2.resolve_left (by omega)
    obtain ⟨j,z,lim,top,p⟩ := ih (x:=y) (by omega) (by omega) (by omega) more
    exact ⟨j,z,by omega,top,.step step p⟩

set_option maxHeartbeats 2400000 in
private theorem largeReturn (bd : PairCycle.Boundary C m) (big : 112 ≤ m)
    (time : t+n ≤ 21) (low : C ≤ x+n*(6*m)) : ReturnBy C c x t n := by
  induction n generalizing x t with
  | zero =>
    rw [Nat.zero_mul] at low
    by_cases high : C ≤ x
    · exact ⟨t,x,by omega,high,.refl _ _⟩
    omega
  | succ n ih =>
    by_cases high : C ≤ x
    · exact ⟨t,x,by omega,high,.refl _ _⟩
    have room : 300*m+600 < 10^m := Reverse.growth D _ (by omega)
    have bound := Nat.mul_le_mul_right (6*m) (by omega : n+1 ≤ 21)
    rw [Nat.succ_mul] at low bound
    obtain ⟨y,step,nextDef⟩ := next bd (by omega : t < 21) (by omega : x < C) (by omega) c
    by_cases done : C ≤ y
    · exact ⟨t+1,y,by omega,done,.step step (.refl _ _)⟩
    have := nextDef (by omega)
    have := Speed.shortDigits (by omega : 64 ≤ 2*m) (by omega : C-1-x ≤ 81*(2*m))
    have : D.s t ≤ 10 := by rw [digit (by omega),sum];omega
    obtain ⟨j,z,lim,top,p⟩ := ih (x:=y) (t:=t+1) (by omega) (by omega)
    exact ⟨j,z,by omega,top,.step step p⟩

set_option maxHeartbeats 2400000 in
theorem after {C c m x : Nat} (bd : PairCycle.Boundary C m) (cap : Cap m < 10^m)
    (low : C ≤ x+1+Cap m) (neg : x < C) :
    ∃ t y, t ≤ Limit m ∧ C ≤ y ∧ Path c C x (C+t) y := by
  have order := bd.1
  have enough : C-1-x ≤ Cap m ∧ C-1-x < 10^m := by omega
  obtain ⟨two,three,four,more⟩ := smallChecks
  suffices endAt : ∃ n ≤ Limit m, ReturnBy C c x 0 n by
    obtain ⟨n,le,t,y,lim,high,p⟩ := endAt
    rw [Nat.add_zero] at p
    exact ⟨t,y,by omega,high,p⟩
  unfold Cap at enough
  unfold Limit
  by_cases m2 : m = 2
  · subst m
    rw [if_pos rfl] at enough
    exact ⟨5,by decide,checkedReturn bd (by decide) (by decide) (by decide) (by omega) two⟩
  rw [if_neg m2] at enough
  by_cases m3 : m = 3
  · subst m
    rw [if_pos rfl] at enough
    exact ⟨10,by decide,checkedReturn bd (by decide) (by decide) (by decide) (by omega) three⟩
  rw [if_neg m3] at enough
  by_cases m13 : m ≤ 13
  · rw [if_pos m13] at enough ⊢
    have : 10000 ≤ 10^m := D.pow_mono (by omega : 4 ≤ m)
    exact ⟨10,by decide,checkedReturn bd (by decide) (by omega) (by omega) (by omega) four⟩
  rw [if_neg m13] at enough ⊢
  by_cases m111 : m ≤ 111
  · rw [if_pos m111] at enough
    have : 10000 ≤ 10^m := D.pow_mono (by omega : 4 ≤ m)
    exact ⟨19,by decide,checkedReturn bd (by decide) (by omega) (by omega) (by omega) more⟩
  rw [if_neg m111] at enough
  exact ⟨21,by decide,largeReturn bd (by omega) (by decide) (by omega)⟩

end Classification.Decimal.PairCycle

namespace Classification.Decimal.PairCycle

open Ascend (cap capBound)

private def test (H V L : Nat) : Nat → Nat → Bool
  | 0,y => decide (y ≤ V)
  | i+1,y => decide (y ≤ V) && test H V L i (max H (cap y+L-dig i))

variable {H V L N y : Nat}

set_option maxHeartbeats 2400000 in
private theorem revSound (small : V < 2000) (floor : H ≤ y) (len : N ≤ 10000)
    (check : test H V L N y = true) :
    ∃ f : Nat → Nat, f N = y ∧ (∀ i ≤ N, H ≤ f i ∧ f i ≤ V) ∧
      ∀ i < N, ∀ x ≤ f (i+1), x+D.s x+L ≤ f i+D.s i := by
  induction N generalizing y with
  | zero =>
    rw [test] at check
    exact ⟨fun _ => y,rfl,fun _ _ => ⟨floor,of_decide_eq_true check⟩,by intro;omega⟩
  | succ j ih =>
    rw [test,Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨f,e,h,g⟩ := ih (Nat.le_max_left _ _) (by omega) check.2
    let F := fun i => if i ≤ j then f i else y
    refine ⟨F,by unfold F;rw [if_neg (by omega)],?_,?_⟩
    · intro i _
      unfold F;split
      next l => exact h i l
      exact ⟨floor,check.1⟩
    intro i hi x hx
    rw [show F i = f i by unfold F;rw [if_pos (by omega)]]
    by_cases eq : i = j
    · subst i
      rw [show F (j+1) = y by unfold F;rw [if_neg (by omega)]] at hx
      have := capBound hx (by omega)
      rw [digEq j (by omega)]
      omega
    rw [show F (i+1) = f (i+1) by unfold F;rw [if_pos (by omega)]] at hx
    exact g i (by omega) x hx

set_option maxHeartbeats 2400000 in
private theorem cyclic (small : V < 2000) (floor : H ≤ V)
    (check : test H V L 10000 V = true) : D.Rev (L:Int) H V false := by
  obtain ⟨f,e,h,g⟩ := revSound small floor (Nat.le_refl _) check
  intro c hc
  refine ⟨fun i => f (i%10000),?_⟩
  intro i
  have li : i%10000 < 10000 := by omega
  refine ⟨(h _ (Nat.le_of_lt li)).1,(h _ (Nat.le_of_lt li)).2,?_⟩
  intro x hx _
  have upper : x ≤ f (i%10000+1) := by
    by_cases last : i%10000+1 = 10000
    · rw [last,e];exact Nat.le_trans hx (h ((i+1)%10000) (by omega)).2
    rw [show i%10000+1 = (i+1)%10000 by omega];exact hx
  have t := g _ li x upper
  have digitEq : D.s i = D.s (i/10000)+D.s (i%10000) := D.splitDigit i 4
  change ((x+D.s x:Nat):Int)+c ≤ (f (i%10000):Int)+D.s i
  omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem zeroWord : D.Rev 0 1000 1839 false :=
  cyclic (L:=0) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem oneWord : D.Rev 1 108 1177 false :=
  cyclic (L:=1) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private theorem raised : D.Rev 1 1000 (10^12) false := by
  apply D.boost (C:=1) (u:=4) (j:=9) (v:=12)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact D.revMono zeroWord (by decide) (by decide) (by decide)

set_option maxHeartbeats 2400000 in
private theorem unbounded (m : Nat) (hm : 112 ≤ m) :
    D.Rev 0 (9*m) (12*(9*m)) false := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    obtain ⟨q,lo,hi⟩ := D.ilog (9*m) (by omega)
    change 10^q ≤ 9*m at lo
    change 9*m < 10^(q+1) at hi
    let p := q+1
    have top : 10^p ≤ 10*(9*m) := by unfold p;rw [Nat.pow_succ];omega
    have extra : D.Rev 1 (9*p) (2*(9*m)) false := by
      by_cases short : p ≤ 12
      · exact D.revMono oneWord (by omega) (by omega) (by omega)
      by_cases mid : p ≤ 111
      · have : 10^12 ≤ 10^q := D.pow_mono (by unfold p at short;omega : 12 ≤ q)
        exact D.revMono raised (by omega) (by omega) (by omega)
      have growth : 300*q+600 < 10^q := Reverse.growth D _ (by unfold p at mid;omega)
      have prev := ih p (by unfold p;omega) (by omega)
      let t := q/4
      have ht : 4 ≤ t ∧ 4*t ≤ q ∧ q < 4*(t+1) ∧ 5 ≤ t-1 := by
        unfold p at mid;unfold t;omega
      have size : 12*(9*p) ≤ 10^t := by
        have g : 300*(t-1)+600 < 10^(t-1) := Reverse.growth D _ ht.2.2.2
        have eq : 10^t = 10*10^(t-1) := by rw [← Nat.pow_succ',show (t-1).succ = t by omega]
        unfold p;omega
      have base : D.Rev 0 (9*p) (10^t) false :=
        D.revMono prev (by omega) (Nat.le_refl _) size
      have rise : D.Rev 1 (9*p) (10^(4*t)) false :=
        D.boostFour (u:=t) (c:=1) ht.1 (by decide) base
      have : 10^(4*t) ≤ 10^q := D.pow_mono ht.2.1
      exact D.revMono rise (by omega) (Nat.le_refl _) (by omega)
    have start : 9*m ≤ 10^p+9*p := by unfold p;omega
    have pivot : D.Rev 0 (9*m) (10^p+2*(9*m)) false :=
      D.powPivot (C:=0) (L:=9*p) p start (by change ((9*p:Nat):Int)+0 ≤ (9*p:Nat);omega) extra
    exact D.revMono pivot (by omega) (Nat.le_refl _) (by omega)

set_option maxHeartbeats 2400000 in
theorem large {m : Nat} (hm : 14 ≤ m) : D.Rev 0 (9*m) (Cap m) false ∧ Cap m < 10^m := by
  have size : 300*m+600 < 10^m := Reverse.growth D m (by omega)
  rw [Cap,if_neg (by omega : m ≠ 2),if_neg (by omega : m ≠ 3),if_neg (by omega : ¬m ≤ 13)]
  split
  · exact ⟨D.revMono zeroWord (by omega) (by omega) (Nat.le_refl _),by omega⟩
  exact ⟨unbounded m (by omega),by omega⟩

end Classification.Decimal.PairCycle

namespace Classification.Decimal.PairCycle
open Ascend (Path Return leftDigits)

variable {m c p i j x y v C : Nat} {f : Nat → Nat}

set_option maxHeartbeats 2400000 in
theorem Boundary.aligned (g : Boundary C m) : 100 ∣ C :=
  Nat.dvd_trans (Nat.pow_dvd_pow 10 g.1) g.2.1

set_option maxHeartbeats 2400000 in
theorem Deficit.ofTag (bd : Boundary C m) (time : i+j = C) (low : x < C)
    (tag : Tag c p i x) : Deficit c p j (C-1-x) := by
  have := bd.aligned
  unfold Tag at tag
  unfold Deficit
  split at tag <;> split <;> omega

set_option maxHeartbeats 2400000 in
theorem control (mode : Mode c p) (hm : 2 ≤ m) : Cap m < 10^m ∧ ∃ f, Ceiling c p m f := by
  by_cases sm : m ≤ 13
  · exact Short.small mode hm sm
  obtain ⟨rev,room⟩ := large (by omega : 14 ≤ m)
  obtain ⟨f,g⟩ := rev 0 (by decide)
  refine ⟨room,f,fun i => (g i).2.1,fun i => ?_,?_⟩
  · have := (g i).1;omega
  intro i x hx _
  have h := (g i).2.2 x hx (by intro a;cases a)
  unfold ZeroCycle.Short.Radix.F at h;omega

set_option maxHeartbeats 2400000 in
theorem before (mode : Mode c p) (bd : Boundary C m) (small : Cap m < 10^m)
    (rev : Ceiling c p m f) (time : i+j = C) (room : j ≤ 10^m)
    (tag : Tag c p i x) (low : x < C) (bound : C-1-x ≤ f j) :
    Return C c (Limit m) i x := by
  induction j generalizing i x with
  | zero =>
    rw [Nat.add_zero] at time
    subst i
    have := rev.bound 0
    obtain ⟨t,y,b,h,g⟩ := after (c:=c) bd small (by omega : C ≤ x+1+Cap m) low
    exact ⟨C+t,y,g.strict (by omega),by omega,h,g⟩
  | succ j ih =>
    have cap := rev.bound (j+1)
    have cur := rev.bound j
    have prev := rev.stay j _ bound (Deficit.ofTag bd time low tag)
    obtain ⟨_,div,pos,eq⟩ := bd
    have large := Nat.le_of_dvd pos div
    have d := leftDigits div pos (by omega : C-1-x < 10^m)
    rw [show C-1-(C-1-x) = x by omega] at d
    have cost := leftDigits div pos (by omega : j < 10^m)
    rw [show C-1-j = i by omega] at cost
    let z := x+D.s x+c-D.s i
    have step : z+D.s i = x+D.s x+c := by unfold z;omega
    by_cases done : C ≤ z
    · exact ⟨i+1,z,by omega,by omega,done,.step step (.refl _ _)⟩
    obtain ⟨t,y,g,l,b,pth⟩ := ih (i:=i+1) (by omega) (by omega)
      (tag.step mode step) (by omega) (by omega)
    exact ⟨t,y,by omega,l,b,.step step pth⟩

set_option maxHeartbeats 2400000 in
theorem returnAt (mode : Mode c p) (bd : Boundary C m) (tag : Tag c p i x)
    (time : i+1+j = C) (room : j < 10^m) (high : C ≤ x) (digit : D.s C ≤ D.s x) :
    Return C c (Limit m) i x := by
  obtain ⟨small,f,rev⟩ := control mode bd.1
  have pos := bd.2.2.1
  have div := bd.2.1
  have eq := bd.2.2.2
  have size := Nat.le_of_dvd pos div
  have := rev.bound j
  have fall := rev.fall j
  have cost := leftDigits div pos room
  rw [show C-1-j = i by omega] at cost
  let z := x+D.s x+c-D.s i
  have step : z+D.s i = x+D.s x+c := by unfold z;omega
  by_cases done : C ≤ z
  · exact ⟨i+1,z,by omega,by omega,done,.step step (.refl _ _)⟩
  obtain ⟨t,y,g,l,b,pth⟩ := before mode bd small rev time (Nat.le_of_lt room)
    (tag.step mode step) (by omega) (by omega)
  exact ⟨t,y,by omega,l,b,.step step pth⟩

end Classification.Decimal.PairCycle

namespace Classification.Decimal.PairCycle
open Ascend

private def phaseTrial (c m : Nat) : Nat → Nat → Nat → Bool
  | 0,_,x => decide (100 ≤ x)
  | n+1,i,x =>
    if 100 ≤ x then true
    else decide (i < 100) &&
      (if sum i ≤ x+sum x+c then phaseTrial c m n (i+1) (x+sum x+c-sum i)
       else
         let r := sum i-(x+sum x+c)-1
         let cost := r+sum r+sum (i+1)+2
         decide (2 ≤ m) && decide (i+2 ≤ 100) && decide (r < 100) &&
         decide (cost ≤ 9*m+c) &&
         (if m = 14 then decide (100+cost ≤ 9*m+c)
          else phaseTrial c m n (i+2) (9*m+c-cost)))

private def firstOffset (c p i : Nat) :=
  (i+1+9+(if i%2 = 0 then p else 9-p)-c)%9

private instance {c p i x : Nat} : Decidable (PairCycle.Ready c p i x) := by
  unfold PairCycle.Ready
  infer_instance

private def rows (c p m : Nat) :=
  (List.range (if m = 0 then 100 else Limit m+1)).all fun i =>
    (List.range 12).all fun k =>
      let x := firstOffset c p i+9*k
      (m==0 && !decide (PairCycle.Ready c p i x)) || phaseTrial c m 100 i x

private def tests (c p : Nat) :=
  rows c p 0 && (List.range' 2 13).all (fun m => rows c p m)

section

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test06 : tests 0 6 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test13 : tests 1 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test16 : tests 1 6 = true := by decide +kernel

end

variable {c p C i x m n : Nat}

set_option maxHeartbeats 2400000 in
private theorem tested (mode : Mode c p) (ord : m = 0 ∨ (2 ≤ m ∧ m ≤ 14))
    (tag : Tag c p i x) (time : i < (if m = 0 then 100 else Limit m+1))
    (small : x < 100) (ok : m = 0 → PairCycle.Ready c p i x) :
    phaseTrial c m 100 i x = true := by
  have suite : tests c p = true := by
    rcases mode with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩
    · exact test06
    · exact test13
    exact test16
  rw [tests,Bool.and_eq_true,List.all_eq_true] at suite
  have h : rows c p m = true := by
    rcases ord with rfl|bounds
    · exact suite.1
    exact suite.2 m (List.mem_range'_1.mpr (by omega))
  have shift : firstOffset c p i+9*(x/9) = x := by
    unfold firstOffset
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

set_option maxHeartbeats 2400000 in
private theorem sound (align : 100 ∣ C)
    (bd : 2 ≤ m → ∃ M, PairCycle.Boundary C M ∧ (M = m ∨ m = 14 ∧ 14 ≤ M))
    (time : i ≤ 100) (g : phaseTrial c m n i x = true) : Reaches100 c C i x := by
  induction n generalizing i x with
  | zero =>
    rw [phaseTrial,decide_eq_true_eq] at g
    exact finish time g
  | succ n ih =>
    by_cases top : 100 ≤ x
    · exact finish time top
    rw [phaseTrial,if_neg top,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨ht,check⟩ := g
    have hx : x < 100 := by omega
    have clock := Speed.prefixDigits (n:=2) align ht
    have value := Speed.prefixDigits (n:=2) align hx
    rw [digit ht] at clock
    rw [digit hx] at value
    split at check
    next pos =>
      obtain ⟨j,y,h,b,path⟩ := ih (by omega) check
      exact ⟨j,y,h,b,.step (by omega) path⟩
    next neg =>
      let r := sum i-(x+sum x+c)-1
      let cost := r+sum r+sum (i+1)+2
      change (decide (2 ≤ m) && decide (i+2 ≤ 100) && decide (r < 100) &&
        decide (cost ≤ 9*m+c) && (if m = 14 then decide (100+cost ≤ 9*m+c)
          else phaseTrial c m n (i+2) (9*m+c-cost))) = true at check
      simp only [Bool.and_eq_true,decide_eq_true_eq] at check
      obtain ⟨⟨⟨⟨hm,t⟩,hr⟩,pay⟩,later⟩ := check
      obtain ⟨M,⟨_,_,pos,drop⟩,matchM⟩ := bd hm
      have a := Ascend.boundary align pos drop
      have room := a.room (by omega)
      have below := a.below (by omega) r hr
      rw [digit hr] at below
      have clk := a.above (i+1) (by omega)
      rw [digit (by omega : i+1 < 100)] at clk
      have tail : Reaches100 c C (i+2) (9*M+c-cost) := by
        split at later
        next last =>
          rw [decide_eq_true_eq] at later
          exact finish t (by omega)
        next small =>
          rw [show M = m by omega]
          exact ih t later
      obtain ⟨j,y,h,b,path⟩ := tail
      refine ⟨j,y,h,b,.step (y:=C-1-r) ?_ (.step ?_ path)⟩
      · unfold r;omega
      rw [Nat.add_assoc C i 1]
      unfold cost at *;omega

set_option maxHeartbeats 2400000 in
theorem start100 {C c p i x : Nat} (mode : Mode c p) (align : 100 ∣ C)
    (tag : Tag c p i x) (lim : i < 100) (good : PairCycle.Ready c p i x) :
    Reaches100 c C i x := by
  by_cases top : 100 ≤ x
  · exact finish (by omega) top
  exact sound align (by intro;omega) (by omega)
    (tested mode (m:=0) (.inl rfl) tag lim (by omega) (fun _ => good))

set_option maxHeartbeats 2400000 in
theorem return100 {C c p i x m : Nat} (mode : Mode c p) (bd : PairCycle.Boundary C m)
    (tag : Tag c p i x) (lim : i ≤ Limit m) : Reaches100 c C i x := by
  have hm := bd.1
  have align : 100 ∣ C := Nat.dvd_trans (Nat.pow_dvd_pow 10 hm) bd.2.1
  have hi : i ≤ 100 := by unfold Limit at lim;split at lim <;> omega
  by_cases top : 100 ≤ x
  · exact finish hi top
  have time : i < (if min m 14 = 0 then 100 else Limit (min m 14)+1) := by
    rw [if_neg (by omega : min m 14 ≠ 0)]
    unfold Limit at *
    split at lim <;> split <;> omega
  have g := tested mode (m:=min m 14) (by omega) tag time (by omega) (by intro;omega)
  exact sound align (fun _ => ⟨m,bd,by omega⟩) hi g

end Classification.Decimal.PairCycle

namespace Classification.Decimal.PairCycle
open Ascend (Path Reaches100 chooseBoundary)

variable {m c p i j x y C E : Nat}

def Reached (C i x : Nat) := 100 ∣ C ∧ C ≤ x ∧
  (i ≤ C ∨ ∃ m, Boundary C m ∧ i ≤ C+Limit m)

set_option maxHeartbeats 2400000 in
theorem wait (mode : Mode c p) (tag : Tag c p i x) (align : 100 ∣ C) (early : i < C)
    (top : C ≤ x) : ∃ B j y, B ≤ x ∧ i < j ∧ Path c i x j y ∧ Reached B j y := by
  obtain ⟨m,hm,B,t,div,drop,eq,lt,high,dig⟩ := chooseBoundary align early top
  have bd : Boundary B m := ⟨hm,div,by omega,drop⟩
  obtain ⟨j,y,prog,lim,up,path⟩ := returnAt mode bd tag eq lt high dig
  exact ⟨B,j,y,high,prog,path,bd.aligned,up,.inr ⟨m,bd,lim⟩⟩

set_option maxHeartbeats 2400000 in
theorem nextBlock (mode : Mode c p) (tag : Tag c p i x)
    (reached : Reached C i x) (now : C ≤ i) :
    ∃ j y, j ≤ C+100 ∧ C+100 ≤ y ∧ Path c i x j y := by
  obtain ⟨align,high,delay⟩ := reached
  have ti := Nat.add_sub_of_le now
  have vx := Nat.add_sub_of_le high
  have localTag := Tag.shift (c:=c) (p:=p) (i:=i-C) (x:=x-C) align (by rw [ti,vx];exact tag)
  have hit : Reaches100 c C (i-C) (x-C) := by
    rcases delay with a|⟨m,bd,late⟩
    · apply start100 mode align localTag (by omega)
      have e : i-C = 0 := by omega
      rw [e] at localTag ⊢
      unfold Tag at localTag
      rw [if_pos (by decide)] at localTag
      unfold Mode at mode
      unfold Ready;omega
    exact return100 mode bd localTag (by omega)
  unfold Reaches100 at hit
  rwa [ti,vx] at hit

set_option maxHeartbeats 2400000 in
theorem reach {i x C : Nat} (mode : Mode c p) (tag : Tag c p i x) (align : 100 ∣ E)
    (time : i ≤ E) (r : Reached C i x) : ∃ j y, j ≤ E ∧ E ≤ y ∧ Path c i x j y := by
  by_cases done : E ≤ x
  · exact ⟨i,x,time,done,.refl _ _⟩
  have bound {B : Nat} (b : 100 ∣ B) (low : B ≤ x) : B+100 ≤ E := by omega
  have prog : ∃ B j y, i < j ∧ j ≤ E ∧ Path c i x j y ∧ Reached B j y := by
    by_cases early : i < C
    · obtain ⟨B,j,y,lo,lt,q,g⟩ := wait mode tag r.1 early r.2.1
      have := bound g.1 lo
      refine ⟨B,j,y,lt,?_,q,g⟩
      rcases g.2.2 with t|⟨m,_,t⟩
      · omega
      unfold Limit at t;split at t <;> omega
    have le := bound r.1 r.2.1
    by_cases front : C+100 ≤ x
    · have g : i < C+100 := by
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
  obtain ⟨k,z,lim,up,last⟩ := reach (i:=j) (x:=y) (C:=B) mode (tag.path mode path) align hi next
  exact ⟨k,z,lim,up,path.trans last⟩
termination_by E-i
decreasing_by omega

set_option maxHeartbeats 2400000 in
theorem existsBoundary (align : 100 ∣ C) (pos : 0 < C) : ∃ m, Boundary C m := by
  obtain ⟨m,hm,B,t,div,drop,eq,_,high,_⟩ :=
    chooseBoundary (x:=C) align (by omega : C-1 < C) (Nat.le_refl _)
  rw [show B = C by omega] at div drop
  exact ⟨m,hm,div,pos,drop⟩

set_option maxHeartbeats 2400000 in
theorem exit (mode : Mode c p) (tag : Tag c p i x) (align : 100 ∣ E)
    (time : i ≤ E) (good : Ready c p i x) :
    ∃ j y, j ≤ E ∧ E ≤ y ∧ Path c i x j y := by
  have ge : i ≤ x := by have := good.1;unfold Mode at mode;omega
  by_cases done : E ≤ x
  · exact ⟨i,x,time,done,.refl _ _⟩
  let C := 100*(i/100)
  have div : 100 ∣ C := Nat.dvd_mul_right _ _
  have t : C ≤ i ∧ i < C+100 := by unfold C;omega
  have top : C+100 ≤ E := by omega
  have ti := Nat.add_sub_of_le t.1
  have vx := Nat.add_sub_of_le (Nat.le_trans t.1 ge)
  have ph := Tag.shift (c:=c) (p:=p) (i:=i-C) (x:=x-C) div (by rw [ti,vx];exact tag)
  have block : Reaches100 c C (i-C) (x-C) := by
    by_cases late : 0 < C ∧ i-C ≤ 10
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

namespace Classification.Decimal.PairCycle
open Envelope

def Stamp (p c d i x : Nat) :=
  (p = 3 ∨ p = 6) ∧ phase c d i x = (if i%2 = 0 then 9-p else p)

def Weak (p d : Nat) := p = 3 ∨ (p = 6 ∧ 1 ≤ d)

def Bound (p c d N H V W : Nat) :=
  ∀ {i j x y}, j ≤ N → x ≤ H → Stamp p c d i x → Track c d i x j y →
    y ≤ V ∧ (j = N → y ≤ W)

def Block (p c d J L B H V W : Nat) :=
  ∀ ⦃i j x y⦄, J ≤ i → j ≤ J+L → x ≤ B+H → Stamp p c d i x → Track c d i x j y →
    y ≤ B+V ∧ (j = J+L → y ≤ B+W)

variable {p c d i j x y : Nat}

set_option maxHeartbeats 2400000 in
theorem Stamp.step (g : Stamp p c d i x)
    (eq : phase c d (i+1) y = 2*phase c d i x%9) : Stamp p c d (i+1) y := by
  obtain ⟨s,a⟩ := g
  refine ⟨s,?_⟩
  rw [eq,a]
  split <;> split <;> omega

set_option maxHeartbeats 2400000 in
theorem Stamp.last (g : Stamp p c d i x) (t : Track c d i x j y) : Stamp p c d j y := by
  induction t with
  | start => exact g
  | step _ _ eq ih => exact ih.step eq

set_option maxHeartbeats 2400000 in
theorem ofTag (a : p = 3 ∨ p = 6) (g : Tag c p i x) : Stamp p c 0 i x := by
  unfold Tag at g
  refine ⟨a,?_⟩
  unfold phase
  split at g <;> split <;> omega

end Classification.Decimal.PairCycle

namespace Classification.Decimal.PairCycle
open Envelope (Track excessPhase originPhase removeClock)

variable {p c d i j x y c' d' B H V W n Q J L R : Nat}

set_option maxHeartbeats 2400000 in
theorem Stamp.removeClock (tag : Stamp p c d (Q*10^n+i) x) (hn : 1 ≤ n) :
    Stamp p c (d+D.s Q) i x := by
  have even : 2 ∣ Q*10^n :=
    Nat.dvd_mul_left_of_dvd (Nat.dvd_trans (by decide : 2 ∣ 10^1)
      (Nat.pow_dvd_pow 10 hn)) Q
  unfold Stamp at tag
  rw [originPhase,show (Q*10^n+i)%2 = i%2 by omega] at tag
  exact tag

set_option maxHeartbeats 2400000 in
theorem Stamp.excess (tag : Stamp p c d i x) (balance : c'+d = c+D.s B+d')
    (top : B ≤ x) : Stamp p c' d' i (x-B) := by
  unfold Stamp at tag
  rw [excessPhase balance top] at tag
  exact tag

set_option maxHeartbeats 2400000 in
theorem excess (balance : c'+d = c+D.s B+d')
    (inject : ∀ z < B, z+D.s z+c ≤ B+H+d)
    (small : x ≤ B+H) (tag : Stamp p c d i x)
    (path : Track c d i x j y) (top : B ≤ y) :
    ∃ k v, v ≤ H ∧ Stamp p c' d' k v ∧ Track c' d' k v j (y-B) := by
  induction path with
  | start =>
    exact ⟨i,x-B,by omega,tag.excess balance top,.start⟩
  | @step t v w past step e ih =>
    by_cases before : v < B
    · have b := inject v before
      have g := tag.last (Track.step past step e)
      exact ⟨t+1,w-B,by omega,g.excess balance top,.start⟩
    have low : B ≤ v := by omega
    obtain ⟨k,z,sz,h,r⟩ := ih low
    have b := D.subadd B (v-B)
    rw [Nat.add_sub_of_le low] at b
    rw [excessPhase balance top,excessPhase balance low] at e
    exact ⟨k,z,sz,h,.step r (by omega) e⟩

set_option maxHeartbeats 2400000 in
theorem translate (hn : 1 ≤ n) (balance : c'+(d+D.s Q) = c+D.s B+d')
    (inject : ∀ z < B, z+D.s z+c ≤ B+H+(d+D.s Q))
    (g : Bound p c' d' (10^n) H V W) :
    Block p c d (Q*10^n) (10^n) B H V W := by
  intro i j x y hi hj small tag path
  by_cases top : B ≤ y
  · have lo := path.time
    have hp : Track c d (Q*10^n+(i-Q*10^n)) x (Q*10^n+(j-Q*10^n)) y := by
      rw [Nat.add_sub_of_le hi,Nat.add_sub_of_le (by omega)]
      exact path
    have tagged : Stamp p c (d+D.s Q) (i-Q*10^n) x := by
      apply Stamp.removeClock (Q:=Q) (n:=n) _ hn
      rw [Nat.add_sub_of_le hi];exact tag
    obtain ⟨k,z,sz,t,r⟩ := excess balance inject small tagged (removeClock hp (by omega)) top
    have b := g (by omega) sz t r
    exact ⟨by omega,fun e => by have := b.2 (by omega);omega⟩
  omega

set_option maxHeartbeats 2400000 in
theorem concat (step : W ≤ R+H)
    (blocks : ∀ t ≤ n, Block p c d (J+t*L) L (B+t*R) H V W) :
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
    by_cases late : J+(n+1)*L ≤ i
    · have u := right late hj (by omega) tag path
      rw [Nat.add_assoc B,Nat.add_assoc B] at u
      exact u
    by_cases early : j < J+(n+1)*L
    · have b := left hi (by omega) hx tag path
      rw [Nat.succ_mul n R]
      omega
    obtain ⟨z,l,r⟩ := path.cutAt (by omega : i ≤ J+(n+1)*L) (by omega)
    have lim := (left hi (Nat.le_refl _) hx tag l).2 rfl
    have u := right (Nat.le_refl _) hj (by rw [Nat.succ_mul n R];omega) (tag.last l) r
    rw [Nat.add_assoc B,Nat.add_assoc B] at u
    exact u

set_option maxHeartbeats 2400000 in
theorem extendPower {m : Nat} (pos : 1 ≤ n) (hm : n ≤ m)
    (localRule : ∀ b, Bound p c (d+b) (10^n) H V H) :
    Bound p c d (10^m) H V H := by
  let t := 10^(m-n)-1
  have size : (t+1)*10^n = 10^m := by
    unfold t
    rw [Nat.sub_add_cancel (Nat.pow_pos (by decide : 0 < 10)),← Nat.pow_add,
      Nat.sub_add_cancel hm]
  have blocks (q : Nat) (_ : q ≤ t) :
      Block p c d (0+q*10^n) (10^n) (0+q*0) H V H := by
    rw [Nat.zero_add,Nat.mul_zero,Nat.zero_add]
    apply translate (c':=c) (d':=d+D.s q) pos _ _ (localRule _)
    · rw [D.s_zero];omega
    intro;omega
  have g := concat (R:=0) (by omega) blocks
  rw [size,Nat.mul_zero,Nat.zero_add,Nat.zero_add] at g
  intro i j x y time hx tag path
  have e := g (Nat.zero_le i) (by omega) (by omega) tag path
  simpa only [Nat.zero_add] using e

end Classification.Decimal.PairCycle

namespace Classification.Decimal.PairCycle
open Envelope (Track previous)

variable {a c d i j x y H V W k q n m : Nat}

set_option maxHeartbeats 2400000 in
theorem Weak.add (w : Weak a d) (b : Nat) : Weak a (d+b) := by
  unfold Weak at *;omega

set_option maxHeartbeats 2400000 in
theorem suffix {B : Nat} (pos : 1 ≤ n) (len : n ≤ m) (later : q < 10^(m-n))
    (inject : ∀ u < B, u+D.s u+c ≤ B+H+d)
    (charge : ∀ t, q ≤ t → t < 10^(m-n) →
      ∃ b, b+(c+D.s B) = d+D.s t ∧ Weak a b)
    (bound : ∀ b, Weak a b → Bound a 0 b (10^n) H V H) :
    Block a c d (q*10^n) (10^m-q*10^n) B H V H := by
  let z := 10^(m-n)-q-1
  have span : q*10^n+(z+1)*10^n = 10^m := by
    rw [← Nat.add_mul,show q+(z+1) = 10^(m-n) by unfold z;omega,← Nat.pow_add,Nat.sub_add_cancel len]
  have family (t : Nat) (ht : t ≤ z) :
      Block a c d (q*10^n+t*10^n) (10^n) (B+t*0) H V H := by
    rw [Nat.mul_zero,Nat.add_zero,← Nat.add_mul]
    obtain ⟨b,e,w⟩ := charge (q+t) (by omega) (by unfold z at ht;omega)
    apply translate pos _ _ (bound b w)
    · omega
    intro u hu;have := inject u hu;omega
  have r := concat (R:=0) (by omega) family
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at r
  rw [show 10^m-q*10^n = (z+1)*10^n by omega]
  exact r

set_option maxHeartbeats 2400000 in
theorem peak {B : Nat} (pivot : x ≤ B) (time : j ≤ 10^m)
    (tag : Stamp a c d i x) (path : Track c d i x j y)
    (early : ∀ t v, Track c d i x t v → t ≤ q → v ≤ B)
    (tail : Block a c d (q) (10^m-(q)) B H V H) :
    y ≤ B+V := by
  by_cases late : q ≤ i
  · exact (tail late (by omega) (by omega) tag path).1
  by_cases stop : j ≤ q
  · have := early _ _ path stop;omega
  obtain ⟨v,l,r⟩ := path.cutAt (by omega : i ≤ q) (by omega)
  have := early _ _ l (Nat.le_refl _)
  exact (tail (Nat.le_refl _) (by omega) (by omega) (tag.last l) r).1

set_option maxHeartbeats 2400000 in
theorem drain {B N : Nat}
    (initial : H ≤ B+W)
    (cap : ∀ ⦃i j x y⦄, j ≤ N → x ≤ H → Stamp a c d i x → Track c d i x j y → y ≤ B+V)
    (fall : ∀ t v z, t < N → N ≤ t+V → v ≤ B+V → B+W < z →
      z+D.s t+d ≤ v+D.s v+c → z < v)
    (small : x ≤ H) (tag : Stamp a c d i x) (p : Track c d i x N y) :
    y ≤ B+W := by
  suffices g : ∀ k z, k ≤ N → Track c d i x k z → B+W < z →
      z+k ≤ B+N from by
    by_cases e : B+W < y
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
    by_cases eq : k+1 = i
    · have := path.same eq;omega
    obtain ⟨v,t,le,_⟩ := previous path rfl (by omega)
    have top := cap (by omega) small tag t
    by_cases endPart : N ≤ k+V
    · have less := fall k v z time endPart top high le
      have := ih v (by omega) t (by omega)
      omega
    have := cap time small tag path
    omega

end Classification.Decimal.PairCycle

namespace Classification.Decimal.PairCycle
open Envelope (Track growth)
variable {a d p n H V : Nat}

set_option maxHeartbeats 2400000 in
private theorem lastDigits {t m k : Nat} (time : t < 10^m) (late : 10^m ≤ t+10^k) :
    9*m ≤ D.s t+9*k := by
  have e : D.s (10^m-1-t)+D.s t = 9*m := D.complement m t time
  have : D.s (10^m-1-t) ≤ 9*k := D.lowDigits k _ (by change _ < 10^k;omega)
  omega

set_option maxHeartbeats 2400000 in
theorem floorStep (w : Weak a d) (pos : 1 ≤ n)
    (size : n ≤ 2*p+9) (low : 9*(p+4) ≤ H) (peakSize : V ≤ 10^(p+4))
    (early : 10^p+(9*(p+4)+1)*10^n < 10^(p+4))
    (b : ∀ cost, Weak a cost → Bound a 0 cost (10^n) H V H) :
    Bound a 0 d (10^(2*p+10)) (10^p) (2*10^(p+4)) (10^p) := by
  have cap : ∀ ⦃i j x y⦄, j ≤ 10^(2*p+10) → x ≤ 10^p → Stamp a 0 d i x →
      Track 0 d i x j y → y ≤ 0+2*10^(p+4) := by
    intro i j x y time hx tag path
    have enough : 1 < 10^(2*p+10-n) := by
      have : 10^1 ≤ 10^(2*p+10-n) := D.pow_mono (by omega : 1 ≤ 2*p+10-n)
      omega
    have g := suffix (q:=1) (B:=10^(p+4)) (c:=0) (d:=d) pos
      (by omega : n ≤ 2*p+10) enough (by
        intro u hu
        have : D.s u ≤ 9*(p+4) := D.lowDigits _ _ hu
        omega) (by
        intro t ht _
        have := D.s_pos t ht
        rw [show D.s (10^(p+4)) = 1 from D.powSum _]
        exact ⟨d+(D.s t-1),by omega,w.add _⟩) b
    have start : x ≤ 10^(p+4) := Nat.le_trans hx (D.pow_mono (by omega : p ≤ p+4))
    have t := peak start time tag path (by
      intro t z r hr
      rw [Nat.one_mul] at hr
      suffices z ≤ 10^p+(9*(p+4)+1)*t by
        have := Nat.mul_le_mul_left (9*(p+4)+1) hr
        omega
      induction r with
      | start => omega
      | @step i v v' past le _ ih =>
        have := ih (by omega)
        have := Nat.mul_le_mul_left (9*(p+4)+1) (by omega : i ≤ 10^n)
        have : D.s v ≤ 9*(p+4) := D.lowDigits _ _ (by change v < 10^(p+4);omega)
        rw [Nat.mul_succ];omega) g
    omega
  intro i j x y time hx tag path
  refine ⟨by have := cap time hx tag path;omega,?_⟩
  intro endTime
  subst j
  rw [← Nat.zero_add (10^p)]
  apply drain (B:=0) (W:=10^p) (by omega) cap _ hx tag path
  intro t v z lt late hv _ step
  have g : 2*10^(p+4) < 10^(p+5) := D.double (by omega : p+4 < p+5)
  have lo := lastDigits lt (by omega : 10^(2*p+10) ≤ t+10^(p+5))
  have q : v/10^(p+4) ≤ 2 := by
    have e : v/10^(p+4) < 3 := (Nat.div_lt_iff_lt_mul
      (show 0 < 10^(p+4) from D.pow_pos _)).mpr (by have : 0 < 10^(p+4) := D.pow_pos _;omega)
    omega
  have split : D.s v = D.s (v/10^(p+4))+D.s (v%10^(p+4)) := D.splitDigit v (p+4)
  rw [D.small (v/10^(p+4)) (by change _ < 10;omega)] at split
  have : D.s (v%10^(p+4)) ≤ 9*(p+4) := D.lowDigits _ _ (Nat.mod_lt _ (D.pow_pos _))
  omega

set_option maxHeartbeats 2400000 in
theorem floors (weakWord : ∀ d, Weak a d → Bound a 0 d 10000 240 1330 240)
    (hp : 3 ≤ p) (d : Nat) (w : Weak a d) :
    Bound a 0 d (10^(2*p+10)) (10^p) (2*10^(p+4)) (10^p) := by
  induction p using Nat.strongRecOn generalizing d with
  | ind p ih =>
    by_cases small : p ≤ 15
    · apply floorStep (n:=4) (H:=240) (V:=1330) w (by omega) (by omega) (by omega) _ _ weakWord
      · have : 10^7 ≤ 10^(p+4) := D.pow_mono (by omega : 7 ≤ p+4)
        omega
      rw [Nat.pow_add]
      have big : 10^3 ≤ 10^p := D.pow_mono hp
      omega
    let t := (p-7)/3
    have ht : 3 ≤ t ∧ t < p ∧ p ≤ 3*t+9 ∧ 3*t+10 ≤ p+3 := by unfold t;omega
    have budget : 9*(p+4)+1 ≤ 10^t := by have := growth t ht.1;omega
    apply floorStep (n:=2*t+10) (H:=10^t) (V:=2*10^(t+4)) w (by omega) (by omega) (by omega)
      (Nat.le_of_lt (D.double (by omega : t+4 < p+4))) _ (ih t ht.2.1 ht.1)
    have u := Nat.mul_le_mul_right (10^(2*t+10)) budget
    rw [← Nat.pow_add] at u
    have : 10^(t+(2*t+10)) ≤ 10^(p+3) := D.pow_mono (by omega : t+(2*t+10) ≤ p+3)
    have : 10^p ≤ 10^(p+3) := D.pow_mono (by omega : p ≤ p+3)
    have : 2*10^(p+3) < 10^(p+4) := D.double (by omega : p+3 < p+4)
    omega

set_option maxHeartbeats 2400000 in
theorem floorAt (weakWord : ∀ d, Weak a d → Bound a 0 d 10000 240 1330 240)
    (hp : 3 ≤ p) (hn : 2*p+10 ≤ n) (w : Weak a d) :
    Bound a 0 d (10^n) (10^p) (2*10^(p+4)) (10^p) :=
  extendPower (by omega) hn (fun b => floors weakWord hp _ (w.add b))

end Classification.Decimal.PairCycle

namespace Classification.Decimal.PairCycle

inductive Lag : Nat → Nat → Nat → Nat → Prop
  | start {i x} (tag : Stamp 3 1 0 i x) : Lag i x i x
  | step {i x j y z} (past : Lag i x j y) (lag : j%10 = 2 → y < j)
      (le : z+D.s j ≤ y+D.s y+1)
      (update : Envelope.phase 1 0 (j+1) z = 2*Envelope.phase 1 0 j y%9) :
      Lag i x (j+1) z

end Classification.Decimal.PairCycle

namespace Classification.Decimal.PairCycle
open Envelope

private def cap (c i v : Nat) :=
  if c = 1 ∧ i%10 = 2 then min (i-1) (max 240 v) else max 240 v

private def label (p d i : Nat) :=
  ((if i%2 = 0 then 9-p else p)+9-d)%9

private noncomputable def scan (p c d : Nat) : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool)
    (fun _ v => Nat.ble v 232)
    (fun _ rest i v => Nat.ble v 1322 && rest (Nat.succ i)
      (Nat.sub (boundStep c 0 i (label p d i) (cap c i v)) d))

private theorem scanZero (p c d i v : Nat) : scan p c d 0 i v = Nat.ble v 232 := rfl

private theorem scanStep (p c d n i v : Nat) : scan p c d (n+1) i v =
    (Nat.ble v 1322 && scan p c d n (i+1) (boundStep c 0 i (label p d i) (cap c i v)-d)) := rfl

section

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem first : scan 3 0 0 10000 0 240 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem second : scan 6 0 1 10000 0 240 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem third : scan 3 1 0 10000 0 240 = true := by decide +kernel

end

variable {p c d i j k x y : Nat}

private def Covered (p c d k i x : Nat) :=
  Stamp p c d i x ∧ ∃ v, scan p c d (10000-i) i v = true ∧ x ≤ max 240 v ∧ (k < i → x ≤ v)

set_option maxHeartbeats 2400000 in
private theorem seed (test : scan p c d 10000 0 240 = true)
    (tag : Stamp p c d i x) (time : i ≤ 10000) (low : x ≤ 240) : Covered p c d i i x := by
  suffices suffix : ∀ k ≤ 10000, ∃ v, scan p c d (10000-k) k v = true by
    obtain ⟨v,g⟩ := suffix i time
    exact ⟨tag,v,g,by omega,by omega⟩
  intro k
  induction k with
  | zero => intro _;exact ⟨240,test⟩
  | succ k ih =>
    intro lim
    obtain ⟨v,g⟩ := ih (by omega)
    rw [show 10000-k = 10000-(k+1)+1 by omega,scanStep,Bool.and_eq_true] at g
    exact ⟨_,g.2⟩

set_option maxHeartbeats 2400000 in
private theorem Covered.next (g : Covered p c d k i x) (time : i < 10000) (cost : d ≤ 1)
    (lag : c = 1 → i%10 = 2 → x < i) (le : y+D.s i+d ≤ x+D.s x+c)
    (update : phase c d (i+1) y = 2*phase c d i x%9) : Covered p c d k (i+1) y := by
  obtain ⟨tag,v,check,low,_⟩ := g
  rw [show 10000-i = 10000-(i+1)+1 by omega,scanStep,Bool.and_eq_true,Nat.ble_eq] at check
  have eq : phase c 0 i x = label p d i := by
    unfold label
    rw [← tag.2]
    unfold phase;omega
  have room : x ≤ cap c i v ∧ cap c i v ≤ 1322 := by
    unfold cap
    split
    next h => have := lag h.1 h.2;omega
    omega
  have top := boundStepSpec (H:=0) (v:=cap c i v) (by omega) (by omega) time eq
    (by omega : y+d+D.s i ≤ x+D.s x+c)
  have raw : y ≤ boundStep c 0 i (label p d i) (cap c i v)-d := by omega
  exact ⟨tag.step update,_,check.2,Nat.le_trans raw (Nat.le_max_right _ _),fun _ => raw⟩

set_option maxHeartbeats 2400000 in
private theorem Covered.bound (g : Covered p c d i j y) (time : j ≤ 10000) :
    y ≤ 1322 ∧ (j = 10000 → i < j → y ≤ 232) := by
  obtain ⟨_,v,check,low,last⟩ := g
  by_cases e : j = 10000
  · rw [show 10000-j = 0 by omega,scanZero,Nat.ble_eq] at check
    exact ⟨by omega,fun _ a => Nat.le_trans (last a) check⟩
  rw [show 10000-j = 10000-(j+1)+1 by omega,scanStep,Bool.and_eq_true,Nat.ble_eq] at check
  exact ⟨by omega,by omega⟩

set_option maxHeartbeats 2400000 in
private theorem basic (test : scan p 0 d 10000 0 240 = true) (cost : d ≤ 1)
    (time : j ≤ 10000) (low : x ≤ 240) (tag : Stamp p 0 d i x) (path : Track 0 d i x j y) :
    Covered p 0 d i j y := by
  induction path with
  | start => exact seed test tag time low
  | step _ le eq ih => exact (ih (by omega)).next time cost (by intro;omega) le eq

set_option maxHeartbeats 2400000 in
theorem weak {p d : Nat} (h : Weak p d) : PairCycle.Bound p 0 d 10000 240 1330 240 := by
  obtain ⟨k,e,hk,test⟩ : ∃ k e, d = k+e ∧ k ≤ 1 ∧ scan p 0 k 10000 0 240 = true := by
    rcases h with rfl|⟨rfl,hd⟩
    · exact ⟨0,d,by omega,by decide,first⟩
    exact ⟨1,d-1,by omega,by decide,second⟩
  obtain ⟨small,check⟩ := test
  subst d
  intro i j x y time low tag path
  by_cases tiny : y < e%9
  · omega
  have order := path.time
  by_cases same : j = i
  · rw [path.same same];omega
  obtain ⟨le,q⟩ := shiftPath (by decide : 0 ≤ 1) path (by omega)
  have st : Stamp p 0 k i (x-e%9) := by
    refine ⟨tag.1,?_⟩
    rw [← shiftPhase le]
    exact tag.2
  have b := (basic check small time (by omega) st q).bound time
  exact ⟨by omega,fun last => by have := b.2 last (by omega);omega⟩

set_option maxHeartbeats 2400000 in
theorem lagShort {i x y : Nat} (hx : x ≤ 240) (p : Lag i x 10000 y) : y ≤ 240 := by
  suffices follow : ∀ j z, j ≤ 10000 → Lag i x j z → Covered 3 1 0 i j z by
    have g := follow 10000 y (Nat.le_refl _) p
    obtain ⟨_,v,check,low,_⟩ := g
    rw [Nat.sub_self,scanZero,Nat.ble_eq] at check
    omega
  intro j z time path
  induction path with
  | start tag => exact seed third tag time hx
  | step _ lag le eq ih =>
    exact (ih (by omega)).next time (by decide) (fun _ => lag) le eq

end Classification.Decimal.PairCycle

namespace Classification.Decimal.PairCycle
open Envelope (Track growth)

variable {a c d n m i j x y p : Nat}

set_option maxHeartbeats 2400000 in
theorem longFloor (hp : 3 ≤ p) (hn : 2*p+10 ≤ n) (w : Weak a d) :
    Bound a 0 d (10^n) (10^p) (2*10^(p+4)) (10^p) :=
  floorAt (fun _ => weak) hp hn w

set_option maxHeartbeats 2400000 in
theorem late (hp : 3 ≤ p) (hn : 2*p+10 ≤ n) (hm : n < m)
    (cost : (a = 3 ∧ c ≤ 1+d) ∨ (a = 6 ∧ c ≤ d)) (lo : 10^n ≤ i) (hi : j ≤ 10^m)
    (small : x ≤ 10^p) (tag : Stamp a c d i x) (path : Track c d i x j y) :
    y ≤ 2*10^(p+4) ∧ (j = 10^m → y ≤ 10^p) := by
  have t : 10 ≤ 10^(m-n) := D.pow_mono (by omega : 1 ≤ m-n)
  have g := suffix (a:=a) (c:=c) (d:=d) (B:=0) (q:=1) (n:=n) (m:=m)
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

set_option maxHeartbeats 2400000 in
theorem waitBelow (room : x+(9*n+c)*(j-i) < 10^n)
    (path : Track c d i x j y) : y < 10^n := by
  suffices y ≤ x+(9*n+c)*(j-i) by omega
  induction path with
  | start => simp
  | @step t v w past le _ ih =>
    have := past.time
    rw [show t+1-i = t-i+1 by omega,Nat.mul_succ] at room ⊢
    have a := ih (by omega)
    have : D.s v ≤ 9*n := D.lowDigits n _ (by change v < 10^n;omega)
    omega

set_option maxHeartbeats 2400000 in
theorem afterGap (hn : 22 ≤ n) (lo : 10^n ≤ i) (hi : j ≤ 10^(n+1))
    (gap : 40*x ≤ 37*10^n) (cost : (a = 3 ∧ c = 1) ∨ (a = 6 ∧ c = 0))
    (tag : Stamp a c 0 i x) (path : Track c 0 i x j y) :
    y ≤ 10^n+10^(n-1) := by
  let p := (n-12)/3
  let b := 2*p+10
  let q := 10^(n-b)
  let L := 10^b
  let T := 10^n+L
  have sizes : 3 ≤ p ∧ p+5 ≤ n-1 ∧ p+b ≤ n-2 ∧ n ≤ 3*p+14 := by unfold b p;omega
  have room : 9*n+c ≤ 10^p := by
    have := growth p sizes.1
    omega
  have early (t z : Nat) (p' : Track c 0 i x t z) (ht : t ≤ T) : z < 10^n := by
    have pos : 0 < 10^b := D.pow_pos _
    have dt : t-i ≤ 10^b := by change t ≤ 10^n+10^b at ht;omega
    have bound := Nat.mul_le_mul room dt
    rw [← Nat.pow_add] at bound
    have : 10^(p+b) ≤ 10^(n-2) := D.pow_mono (by omega : p+b ≤ n-2)
    have positive : 0 < 10^(n-2) := D.pow_pos _
    have : 10^n = 100*10^(n-2) := by
      change _ = 10^2*10^(n-2)
      rw [← Nat.pow_add,Nat.add_sub_of_le (by omega : 2 ≤ n)]
    exact waitBelow (by omega) p'
  by_cases short : j ≤ T
  · exact Nat.le_trans (Nat.le_of_lt (early j y path short)) (Nat.le_add_right _ _)
  have power : q*L = 10^n := by unfold q L;rw [← Nat.pow_add,Nat.sub_add_cancel (by omega)]
  have pos : 0 < q := D.pow_pos _
  have endAt : 10^(n+1-b) = 10*q := by
    unfold q;rw [← Nat.pow_succ',show (n-b).succ = n+1-b by omega]
  have lim : q+1 < 10^(n+1-b) := by omega
  have g := suffix (B:=10^n) (c:=c) (a:=a) (d:=0) (by unfold b;omega : 1 ≤ b)
    (by omega : b ≤ n+1) lim (by
      intro v hv
      have : D.s v ≤ 9*n := D.lowDigits n v hv
      omega) (by
      intro t ht lt
      have := Decimal.Lag.charge (show 10^(n-b) < t from ht) (by change t < 10*q;omega)
      rw [show D.s (10^n) = 1 from D.powSum n]
      exact ⟨D.s t-(c+1),by omega,by unfold Weak;omega⟩)
    (fun _ h => longFloor sizes.1 (Nat.le_refl b) h)
  rw [show (q+1)*10^b = T by change (q+1)*L = 10^n+L;rw [Nat.succ_mul,power]] at g
  have t := peak (by omega) hi tag path (fun t z r b => Nat.le_of_lt (early t z r b)) g
  have : 2*10^(p+4) < 10^(n-1) := D.double (by omega : p+4 < n-1)
  omega

end Classification.Decimal.PairCycle

namespace Classification.Decimal.PairCycle
open Envelope

variable {i x j y : Nat}

set_option maxHeartbeats 2400000 in
theorem Lag.track (p : Lag i x j y) : Track 1 0 i x j y := by
  induction p with
  | start => exact .start
  | step _ _ le e ih => exact .step ih le e

set_option maxHeartbeats 2400000 in
theorem Lag.tag (p : Lag i x j y) : Stamp 3 1 0 i x := by
  induction p with
  | start t => exact t
  | step _ _ _ _ ih => exact ih

set_option maxHeartbeats 2400000 in
theorem Lag.last (p : Lag i x j y) : Stamp 3 1 0 j y := p.tag.last p.track

set_option maxHeartbeats 2400000 in
theorem Lag.cut {b : Nat} (p : Lag i x j y) (lo : i ≤ b) (hi : b < j) :
    ∃ z, Lag i x b z ∧ Lag b z j y ∧ (b%10 = 2 → z < b) := by
  induction p with
  | start => omega
  | @step t v w past lag le e ih =>
    by_cases eq : b = t
    · subst b;exact ⟨v,past,.step (.start past.last) lag le e,lag⟩
    obtain ⟨z,l,r,a⟩ := ih (by omega)
    exact ⟨z,l,.step r lag le e,a⟩

set_option maxHeartbeats 2400000 in
private theorem removePhase {B j y : Nat} (time : B ≤ j) (top : B ≤ y) :
    phase 1 0 j y = phase 1 0 (j-B) (y-B) := by
  unfold phase;omega

set_option maxHeartbeats 2400000 in
private theorem removeStamp {B j y : Nat} (ten : 10 ∣ B) (time : B ≤ j) (top : B ≤ y)
    (tag : Stamp 3 1 0 j y) : Stamp 3 1 0 (j-B) (y-B) := by
  unfold Stamp at tag ⊢
  rw [removePhase time top,show j%2 = (j-B)%2 by omega] at tag
  exact tag

set_option maxHeartbeats 2400000 in
private theorem strip {m B i x j y : Nat} (align : 10^m ∣ B) (ten : 10 ∣ B)
    (room : B ≤ 9*10^m) (start : B ≤ i) (small : x ≤ B+9*m+40)
    (path : Lag i x j y) (stop : j ≤ B+10^m) (top : B ≤ y) :
    ∃ a b, b ≤ 9*m+40 ∧ Lag a b (j-B) (y-B) := by
  induction path with
  | start tag =>
    exact ⟨_,_,by omega,.start (removeStamp ten start top tag)⟩
  | @step t v w past lag le update ih =>
    have time : B ≤ t := Nat.le_trans start past.track.time
    by_cases low : v < B
    · have bound : D.s v ≤ 9*(m+1) :=
        D.lowDigits (m+1) v (by change v < 10^(m+1);rw [Nat.pow_succ];omega)
      have tag := (Lag.step past lag le update).last
      exact ⟨_,_,by omega,.start (removeStamp ten (by omega) top tag)⟩
    have above : B ≤ v := by omega
    obtain ⟨a,b,h,r⟩ := ih (by omega) above
    have digits := Speed.prefixDigits align (by omega : t-B < 10^m)
    rw [Nat.add_sub_of_le time] at digits
    have bound := D.subadd B (v-B)
    rw [Nat.add_sub_of_le above] at bound
    rw [removePhase (by omega : B ≤ t+1) top,removePhase time above,
      show t+1-B = t-B+1 by omega] at update
    rw [show t+1-B = t-B+1 by omega]
    exact ⟨a,b,h,.step r (by omega) (by omega) update⟩

set_option maxHeartbeats 2400000 in
theorem lastTenth {m i x y : Nat} (big : 4 ≤ m) (low : x ≤ 9*(m+2)+40)
    (path : Lag i x (10^(m+1)) y)
    (ih : ∀ {a b z}, b ≤ 9*m+40 → Lag a b (10^m) z → 4*z ≤ 10^m) :
    4*y ≤ 37*10^m := by
  let B := 9*10^m
  have size : 10000 ≤ 10^m := D.pow_mono big
  have align : 10^m ∣ B := Nat.dvd_mul_left _ _
  have ten : 10 ∣ B := Nat.dvd_trans (Nat.pow_dvd_pow 10 (by omega : 1 ≤ m)) align
  have eq : 10^(m+1) = B+10^m := by unfold B;rw [Nat.pow_succ];omega
  rw [eq] at path
  by_cases early : y < B
  · unfold B at early;omega
  have segment : ∃ t v, B ≤ t ∧ v ≤ B+9*m+40 ∧ Lag t v (B+10^m) y := by
    by_cases late : B+2 ≤ i
    · exact ⟨i,x,by omega,by unfold B;omega,path⟩
    obtain ⟨z,l,r,h⟩ := path.cut (by omega : i ≤ B+2) (by omega)
    have below : z < B := by
      have lag := h (by omega)
      have label := l.last.2
      rw [if_pos (by omega : (B+2)%2 = 0)] at label
      unfold phase at label;omega
    exact ⟨B+2,z,by omega,by omega,r⟩
  obtain ⟨t,v,time,small,q⟩ := segment
  obtain ⟨a,b,h,r⟩ := strip align ten (Nat.le_refl _) time small q (Nat.le_refl _) (by omega)
  rw [Nat.add_sub_cancel_left] at r
  have := ih h r
  unfold B at *;omega

end Classification.Decimal.PairCycle

namespace Classification.Decimal.PairCycle

variable {n i x y : Nat}

set_option maxHeartbeats 2400000 in
theorem smallEnd (hn : 4 ≤ n) (low : x ≤ 240) (p : Lag i x (10^n) y) : y ≤ 240 := by
  by_cases eq : n = 4
  · subst n;exact lagShort low p
  let a := 10^(n-4)-2
  have g : 10 ≤ 10^(n-4) := D.pow_mono (by omega : 1 ≤ n-4)
  have span : 10000+(a+1)*10000 = 10^n := by
    rw [Nat.add_comm 10000,← Nat.succ_mul,show (a+1).succ = 10^(n-4) by unfold a;omega,
        show 10000 = 10^4 by decide,← Nat.pow_add,Nat.sub_add_cancel hn]
  have blocks (t : Nat) (ht : t ≤ a) :
      Block 3 1 0 (10000+t*10000) 10000 (0+t*0) 240 1330 240 := by
    rw [Nat.add_comm 10000,← Nat.succ_mul,Nat.mul_zero,Nat.zero_add]
    have dig : 0 < D.s (t+1) := D.s_pos (t+1) (by omega)
    apply translate (n:=4) (c':=0) (d':=D.s (t+1)-1) (by decide) _ _ (weak (.inl rfl))
    · rw [D.s_zero,Nat.succ_eq_add_one];omega
    intro;omega
  have b := concat (R:=0) (by omega) blocks
  simp only [Nat.mul_zero,Nat.zero_add] at b
  by_cases late : 10000 ≤ i
  · exact (b late (by omega) low p.tag p.track).2 span.symm
  obtain ⟨z,l,r,_⟩ := p.cut (by omega : i ≤ 10000) (by omega)
  exact (b (Nat.le_refl _) (by omega) (lagShort low l) r.tag r.track).2 span.symm

set_option maxHeartbeats 2400000 in
theorem quarter (hn : 4 ≤ n) (low : x ≤ 9*n+40) (p : Lag i x (10^n) y) :
    4*y ≤ 10^n := by
  induction n using Nat.strongRecOn generalizing i x y with
  | ind n ih =>
    by_cases small : n ≤ 22
    · have t := smallEnd hn (by omega) p
      have : 10000 ≤ 10^n := D.pow_mono hn
      omega
    let m := n-2
    have eq : n = m+2 := by unfold m;omega
    have big : 300*(m+1)+600 < 10^(m+1) := Reverse.growth D _ (by omega)
    have a : ∃ t v, 10^(m+1) ≤ t ∧ 40*v ≤ 37*10^(m+1) ∧ Lag t v (10^n) y := by
      by_cases late : 10^(m+1) ≤ i
      · exact ⟨i,x,late,by omega,p⟩
      have lt : 10^(m+1) < 10^n := D.powStrict (by omega : m+1 < n)
      obtain ⟨z,b,r,_⟩ := p.cut (by omega : i ≤ 10^(m+1)) lt
      have t := lastTenth (by omega : 4 ≤ m) (by omega) b
        (fun l q => ih m (by omega) (by omega) l q)
      refine ⟨_,z,Nat.le_refl _,?_,r⟩
      rw [Nat.pow_succ];omega
    obtain ⟨t,v,lo,gap,q⟩ := a
    have v := afterGap (by omega : 22 ≤ m+1) lo (by rw [eq]) gap (by decide) q.tag q.track
    rw [eq,Nat.pow_succ',Nat.pow_succ']
    rw [Nat.add_sub_cancel,Nat.pow_succ'] at v
    omega

end Classification.Decimal.PairCycle

namespace Classification.Decimal.PairCycle
open Ascend (Path)
open Envelope (Track phase)

variable {n i j k x y z : Nat}

inductive Strip (n : Nat) : Nat → Nat → Nat → Nat → Prop
  | start {i x : Nat} (small : x < 3*10^n) : Strip n i x i x
  | step {i x j y z : Nat} (past : Strip n i x j y) (eq : z+D.s j = y+D.s y)
      (small : z < 3*10^n) : Strip n i x (j+1) z

set_option maxHeartbeats 2400000 in
theorem Strip.path (g : Strip n i x j y) : Path 0 i x j y := by
  induction g with
  | start => exact .refl _ _
  | step _ eq _ ih => exact ih.trans (.step (by rw [Nat.add_zero];exact eq) (.refl _ _))

set_option maxHeartbeats 2400000 in
theorem Strip.top (g : Strip n i x j y) : y < 3*10^n := by
  cases g <;> assumption

set_option maxHeartbeats 2400000 in
theorem Strip.cut (g : Strip n i x j y) (lo : i ≤ k) (hi : k ≤ j) :
    ∃ z, Strip n i x k z ∧ Strip n k z j y := by
  induction g with
  | start h =>
    rw [show k = i by omega]
    exact ⟨x,.start h,.start h⟩
  | @step t v u past eq h ih =>
    by_cases e : k = t+1
    · subst k;exact ⟨u,.step past eq h,.start h⟩
    obtain ⟨z,b,r⟩ := ih (by omega)
    exact ⟨z,b,.step r eq h⟩

set_option maxHeartbeats 2400000 in
theorem Strip.unique (g : Strip n i x j y) (p : Path 0 i x j z) : y = z := by
  induction p generalizing y with
  | refl =>
    cases g with
    | start => rfl
    | step past _ _ => have := past.path.order;omega
  | @step t v w l u eq r ih =>
    have := r.order
    obtain ⟨a,b,d⟩ := g.cut (Nat.le_succ t) (by omega : t+1 ≤ l)
    have same : a = w := by
      cases b with
      | step past e _ =>
        have h := Envelope.fromPath past.path
        rw [h.same rfl] at e;omega
    subst a
    exact ih d

set_option maxHeartbeats 2400000 in
theorem Strip.noHit (g : Strip n i x j y) (tag : Tag 0 6 i x) (big : 2 ≤ n)
    (finish : 3*10^n ≤ j) (time : i ≤ 3*10^n) (good : i%10 ≤ 2) : x ≤ i := by
  by_cases low : x ≤ i
  · exact low
  have align : 100 ∣ 3*10^n := Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 10 big) _
  obtain ⟨t,v,lim,hit,p⟩ := exit (by unfold Mode;decide : Mode 0 6) tag align time
    (by unfold Ready;omega)
  obtain ⟨z,b,_⟩ := g.cut p.order (by omega)
  have := b.unique p
  have := b.top
  omega

set_option maxHeartbeats 2400000 in
theorem Strip.append (g : Strip n i x j y) (r : Strip n j y k z) : Strip n i x k z := by
  induction r with
  | start => exact g
  | step _ eq sm ih => exact .step ih eq sm

set_option maxHeartbeats 2400000 in
theorem Strip.lag (g : Strip n i x j y) (tag : Tag 0 6 i x) (big : 2 ≤ n)
    (time : j < 10^n) (tail : Strip n j y k z) (finish : 3*10^n ≤ k) :
    Lag (i+1) x (j+1) y := by
  induction g with
  | start =>
    apply Lag.start
    unfold Tag at tag
    unfold Stamp phase
    split at tag <;> split <;> omega
  | @step t v w past eq sm ih =>
    have full : Strip n t v k z := by
      have b : Strip n t v (t+1) w := .step (.start past.top) eq sm
      exact b.append tail
    have test := full.noHit (tag.path (by unfold Mode;decide) past.path) big finish (by omega)
    apply Lag.step (ih (by omega) full) (by intro a;have := test (by omega);omega)
    · have := D.nextDigit t;omega
    have := residue t
    have := residue v
    unfold phase;omega

set_option maxHeartbeats 2400000 in
theorem oneStep (p : Path 0 i x (i+1) y) : y+D.s i = x+D.s x := by
  cases p with
  | step e path =>
    rw [(Envelope.fromPath path).same rfl]
    exact e

set_option maxHeartbeats 2400000 in
theorem Strip.squeeze (big : 22 ≤ n) (g : Strip n i x (10^(n+1)) y)
    (tag : Tag 0 6 i x) (init : i = 0 ∨ x ≤ 9*n+40) :
    y ≤ 10^n+10^(n-1) := by
  have grow : 300*n+600 < 10^n := Reverse.growth D _ (by omega)
  have finish : 3*10^n ≤ 10^(n+1) := by rw [Nat.pow_succ'];omega
  have small : x ≤ 9*n+40 := by
    rcases init with e|e
    · subst i;have := g.noHit tag (by omega) finish (by omega) (by decide)
      omega
    exact e
  have close : ∃ t v, 10^n ≤ t ∧ 40*v ≤ 37*10^n ∧ Stamp 6 0 0 t v ∧
      Track 0 0 t v (10^(n+1)) y := by
    by_cases late : 10^n ≤ i
    · exact ⟨i,x,late,by omega,ofTag (.inr rfl) tag,Envelope.fromPath g.path⟩
    obtain ⟨z,b,r⟩ := g.cut (by omega : i ≤ 10^n-1) (by omega)
    have trail := b.lag tag (by omega) (by omega) r finish
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 10^n)] at trail
    have gap := quarter (by omega) small trail
    obtain ⟨v,l,a⟩ := r.cut (by omega : 10^n-1 ≤ 10^n) (by omega)
    have eq : v+D.s (10^n-1) = z+D.s z := by
      have p : Path 0 (10^n-1) z ((10^n-1)+1) v := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ 10^n)];exact l.path
      exact oneStep p
    have : D.s z ≤ 9*n := D.lowDigits _ _ (by change _ < 10^n;omega)
    have ph := tag.path (by unfold Mode;decide) (b.path.trans l.path)
    exact ⟨10^n,v,Nat.le_refl _,by omega,ofTag (.inr rfl) ph,Envelope.fromPath a.path⟩
  obtain ⟨t,v,lo,gap,ph,p⟩ := close
  exact afterGap big lo (Nat.le_refl _) gap (by decide) ph p

end Classification.Decimal.PairCycle

namespace Classification.Decimal.PairCycle
open ZeroCycle.Short

namespace Front

def drift (n : Nat) := 10^(n+1)-9*(n+1)+7

structure Roof (n : Nat) (f : Nat → Nat) : Prop where
  low : ∀ t, 9*(n+1)+7 ≤ f t
  high : ∀ t, f t ≤ 11*(n+1)
  next : ∀ t x, x ≤ f (t+1) → x+D.s x+7 ≤ f t+D.s t

set_option maxHeartbeats 2400000 in
theorem roofs : ∃ L, ∀ n ≥ L, ∃ f, Roof n f := by
  obtain ⟨T,est⟩ := Reverse.sharp D 7 1
  refine ⟨T+64,?_⟩
  intro n hn
  obtain ⟨E,lim,rev⟩ := est (9*(n+1)+7) (by omega)
  change 10*E ≤ 9*(n+1)+7 at lim
  obtain ⟨f,g⟩ := rev 7 (by decide)
  refine ⟨f,fun t => (g t).1,fun t => ?_,?_⟩
  · have := (g t).2.1;omega
  intro t x hx
  have b := (g t).2.2 x hx (by intro bad;cases bad)
  unfold Radix.F at b;omega

def History (n : Nat) (f : Nat → Nat) (i u : Nat) :=
  u ≤ f (10^(n+1)-i) ∨
    ∃ j z, (j = 0 ∨ z ≤ 9*n+40) ∧ Strip n j z i (3*10^n-1-u)

variable {n u v i j a b x y : Nat} {f : Nat → Nat}

set_option maxHeartbeats 2400000 in
theorem digits (low : u < 3*10^n) : D.s (3*10^n-1-u)+D.s u+7 = 9*(n+1) := by
  have h : D.s (10^(n+1)-1-u)+D.s u = 9*(n+1) :=
    D.complement _ _ (by change u < 10^(n+1);rw [Nat.pow_succ'];omega)
  let z := 3*10^n-1-u
  have lt : z < 3*10^n := by unfold z;omega
  have d : D.s (7*10^n+z) = 7+D.s z := by
    have cap : z/10^n < 3 := (Nat.div_lt_iff_lt_mul (show 0 < 10^n from D.pow_pos _)).mpr lt
    have split : D.s z = D.s (z/10^n)+D.s (z%10^n) := D.splitDigit z n
    have eq : D.s ((7+z/10^n)*10^n+z%10^n) = D.s (7+z/10^n)+D.s (z%10^n) :=
      D.prefixSum _ _ _ (Nat.mod_lt _ (D.pow_pos _))
    rw [Nat.add_mul,Nat.add_assoc,Nat.mul_comm (z/10^n),Nat.div_add_mod,
      D.small (7+z/10^n) (by change _ < 10;omega)] at eq
    rw [D.small (z/10^n) (by change _ < 10;omega)] at split
    omega
  rw [Nat.pow_succ',show 10*10^n-1-u = 7*10^n+z by unfold z;omega,d] at h
  change D.s z+D.s u+7 = _
  omega

set_option maxHeartbeats 2400000 in
theorem along (roof : Roof n f) (time : i < 10^(n+1))
    (old : u < 3*10^n → History n f i u) (low : v < 3*10^n)
    (rule : v+9*(n+1) = u+D.s u+7+D.s i) : History n f (i+1) v := by
  by_cases start : u < 3*10^n
  · rcases old start with h|⟨t,z,e,p⟩
    · let j := 10^(n+1)-(i+1)
      have g : D.s (10^(n+1)-1-i)+D.s i = 9*(n+1) := D.complement _ _ time
      rw [show 10^(n+1)-1-i = j by unfold j;omega] at g
      have b := roof.next j u (by rw [show j+1 = 10^(n+1)-i by unfold j;omega];exact h)
      left;change v ≤ f j;omega
    have d := digits start
    exact .inr ⟨t,z,e,.step p (by omega) (by omega)⟩
  exact .inr ⟨i+1,_,.inr (by omega),.start (by omega)⟩

set_option maxHeartbeats 2400000 in
theorem transfer (hn : 22 ≤ n) (roof : Roof n f) (time : i ≤ 10^(n+1))
    (low : v < 3*10^n) (start : b < 10^(n+1))
    (old : b < 3*10^n → History n f a b)
    (hit : D.T (drift n) (a*10^(n+1)+b) = i*10^(n+1)+v) : History n f i v := by
  have big : 300*n+600 < 10^n := Reverse.growth D _ (by omega)
  have pow : 10^(n+1) = 10*10^n := Nat.pow_succ'
  have step : a*10^(n+1)+b+D.s a+D.s b+drift n = i*10^(n+1)+v := by
    have d : D.s (a*10^(n+1)+b) = D.s a+D.s b := D.prefixSum a _ _ start
    unfold Radix.T Radix.F at hit
    rw [d,← Nat.add_assoc] at hit
    exact hit
  unfold drift at step
  have lt : a < i := by
    by_cases front : i ≤ a
    · have := Nat.mul_le_mul_right (10^(n+1)) front;omega
    omega
  by_cases next : i = a+1
  · subst i;rw [Nat.succ_mul a] at step
    exact along roof (by omega) old low (by omega)
  have mul := Nat.mul_le_mul_right (10^(n+1)) (show a+1+1 ≤ i by omega)
  rw [Nat.succ_mul,Nat.succ_mul] at mul
  have da : D.s a ≤ 9*(n+1) := D.lowDigits _ a (by change a < 10^(n+1);omega)
  have db : D.s b ≤ 9*(n+1) := D.lowDigits _ b start
  have := roof.low (10^(n+1)-i)
  left;omega

set_option maxHeartbeats 2400000 in
theorem follow (hn : 22 ≤ n) (roof : Roof n f) (start : u ≤ 10^(n+1)+9*(n+1)+7)
    (time : i ≤ 10^(n+1)) (low : v < 3*10^n)
    (hit : D.Reaches (drift n) u (i*10^(n+1)+v)) : History n f i v := by
  obtain ⟨k,g⟩ := hit
  induction k generalizing i v with
  | zero =>
    change u = i*10^(n+1)+v at g
    by_cases first : i = 0
    · exact .inr ⟨i,_,.inl first,.start (by omega)⟩
    have := Nat.le_mul_of_pos_left (10^(n+1)) (by omega : 0 < i)
    have := roof.low (10^(n+1)-i)
    left;omega
  | succ k ih =>
    rw [Radix.iter_add _ k 1] at g
    let z := Radix.iter (D.T (drift n)) k u
    let a := z/10^(n+1)
    let b := z%10^(n+1)
    have pos : 0 < 10^(n+1) := D.pow_pos _
    have e : z = a*10^(n+1)+b := by unfold a b;rw [Nat.mul_comm,Nat.div_add_mod]
    have cap : b < 10^(n+1) := Nat.mod_lt _ pos
    change D.T (drift n) z = _ at g
    rw [e] at g
    apply transfer hn roof time low cap _ g
    intro small
    have le : a ≤ i := by
      by_cases bad : i < a
      · have := Nat.mul_le_mul_right (10^(n+1)) bad
        rw [Nat.succ_mul] at this
        have pow : 10^(n+1) = 10*10^n := Nat.pow_succ'
        unfold Radix.T Radix.F at g;omega
      omega
    exact ih (by omega) small e

set_option maxHeartbeats 2400000 in
theorem backTag (p : Strip n i x j y) (tag : Tag 0 6 j y) : Tag 0 6 i x := by
  induction p with
  | start => exact tag
  | @step t v z past eq _ ih =>
    apply ih
    have := residue v
    have := residue t
    unfold Tag at *
    split at tag <;> split <;> omega

set_option maxHeartbeats 2400000 in
theorem separation : ∃ L, ∀ n ≥ L, ∀ u v, u ≤ 10^(n+1)+9*(n+1)+7 →
    D.Reaches (drift n) u (10^(n+1)*10^(n+1)+v) → v%9 = 3 →
    v ≤ 11*(n+1) ∨ 10^n ≤ v := by
  obtain ⟨L,g⟩ := roofs
  refine ⟨L+22,?_⟩
  intro n hn u v low path lab
  by_cases ok : 10^n ≤ v
  · exact .inr ok
  obtain ⟨f,roof⟩ := g n (by omega)
  rcases follow (by omega) roof low (Nat.le_refl _) (by omega) path with
    small|⟨j,z,init,p⟩
  · exact .inl (Nat.le_trans small (roof.high _))
  have tag : Tag 0 6 (10^(n+1)) (3*10^n-1-v) := by
    have := power n
    rw [Tag,Nat.pow_succ',if_pos (by omega : 10*10^n%2 = 0)];omega
  have b := p.squeeze (by omega) (backTag p tag) init
  have : 10^n = 10*10^(n-1) := by rw [← Nat.pow_succ',show (n-1).succ = n by omega]
  omega

end Front
end Classification.Decimal.PairCycle

namespace Classification.Decimal.PairCycle.Sort
open Clock

def Signed (c p i : Nat) (w : Int) :=
  (p = 3 ∨ p = 6) ∧ (w-(i:Int)+c-1)%9 = if i%2 = 0 then (p:Int) else 9-(p:Int)

structure Scale (h : Nat) (f : Nat → Nat) : Prop where
  big : 96 ≤ h
  low : ∀ t, 9*h+7 ≤ f t
  high : ∀ t, f t ≤ 11*h
  next : ∀ t x, x ≤ f (t+1) → x+D.s x+7 ≤ f t+D.s t

structure State (h : Nat) (f : Nat → Nat) (c p i : Nat) (w : Int) : Prop where
  coeff : c ≤ 1
  time : i ≤ 10^h
  top : w < ((10^h:Nat):Int)
  floor : -1-w ≤ (f (10^h-1-i):Int)
  endFloor : i = 10^h → -1-w ≤ ((9*h+7:Nat):Int)
  tag : Signed c p i w

def point (h c i : Nat) (w : Int) :=
  (11-c)*10^(h+h)+pos D h i w

def Walk (h c i : Nat) (w : Int) (j : Nat) (z : Int) :=
  D.Reaches (10^h-9*h-2) (point h c i w) (point h c j z)

variable {h c p i j k : Nat} {w z v : Int} {f : Nat → Nat}

set_option maxHeartbeats 2400000 in
theorem Walk.refl (h c i w) : Walk h c i w i w := D.reachRefl _ _

set_option maxHeartbeats 2400000 in
theorem Walk.trans (a : Walk h c i w j z) (b : Walk h c j z k v) :
    Walk h c i w k v := D.reachTrans a b

set_option maxHeartbeats 2400000 in
theorem State.valid (s : Scale h f) (g : State h f c p i w) : Valid D h w := by
  have := s.high (10^h-1-i)
  have := g.floor
  have : 300*h+600 < 10^h := Reverse.growth D _ (by have := s.big;omega)
  exact ⟨by change -((10^h:Nat):Int) ≤ w;omega,g.top⟩

set_option maxHeartbeats 2400000 in
theorem Signed.tag (a : Signed c p i w) (pos : 0 ≤ w) : Tag c p i w.toNat := by
  unfold Tag
  obtain ⟨_,t⟩ := a
  split at t <;> split <;> omega

set_option maxHeartbeats 2400000 in
theorem scales : ∃ L, ∀ h ≥ L, ∃ f, Scale h f := by
  obtain ⟨T,g⟩ := Front.roofs
  refine ⟨T+96,?_⟩
  intro h hh
  obtain ⟨n,rfl⟩ : ∃ n, h = n+1 := ⟨h-1,by omega⟩
  obtain ⟨f,b⟩ := g n (by omega)
  exact ⟨f,by omega,b.low,b.high,b.next⟩

end Classification.Decimal.PairCycle.Sort

namespace Classification.Decimal.PairCycle.Sort
open Clock

def Advance (h : Nat) (f : Nat → Nat) :=
  ∀ {c p i : Nat} {w : Int}, State h f c p i w → i < 10^h →
    trial D h c i w < ((10^h:Nat):Int) →
    State h f c p (i+1) (trial D h c i w) ∧ Walk h c i w (i+1) (trial D h c i w)

set_option maxHeartbeats 2400000 in
private theorem initialReady {c p i : Nat} {w : Int} (mode : Mode c p)
    (tag : Signed c p i w) (nonneg : 0 ≤ w) (time : i ≤ 1) :
    PairCycle.Ready c p i w.toNat := by
  have t := tag.tag nonneg
  unfold PairCycle.Ready
  unfold Tag at t
  unfold Mode at mode
  split at t <;> omega

set_option maxHeartbeats 2400000 in
theorem early {h c p : Nat} {w : Int} {f : Nat → Nat} (s : Scale h f)
    (adv : Advance h f) (g : State h f c p 0 w) (mode : Mode c p) :
    ∃ i x : Nat, i ≤ 2 ∧ x ≤ w.toNat+9*h+1 ∧ State h f c p i (x:Nat) ∧ Walk h c 0 w i (x:Nat) ∧
      PairCycle.Ready c p i x := by
  by_cases ok : 0 ≤ w
  · refine ⟨0,w.toNat,by decide,by omega,?_,?_,initialReady mode g.tag ok (by decide)⟩
    · rw [Int.toNat_of_nonneg ok];exact g
    rw [Int.toNat_of_nonneg ok];exact Walk.refl _ _ _ _
  have hh := s.big
  have big : 300*h+600 < 10^h := Reverse.growth D _ (by omega)
  have := g.floor
  have := s.high (10^h-1-0)
  have coeff := g.coeff
  have d := Speed.shortDigits (by omega : 64 ≤ h) (by omega : (-1-w).toNat ≤ 81*h)
  let z := trial D h c 0 w
  have eq : z = w+(9*h:Nat)+(c:Nat)-D.s (-1-w).toNat-1 := by
    unfold z
    rw [trial,if_neg ok,show D.s (0+1) = 1 from D.small 1 (by decide)]
    rfl
  obtain ⟨gs,path⟩ := adv g (by omega) (by change z < ((10^h:Nat):Int);omega)
  by_cases next : 0 ≤ z
  · refine ⟨1,z.toNat,by decide,by omega,?_,?_,initialReady mode gs.tag next (by decide)⟩
    · rw [Int.toNat_of_nonneg next];exact gs
    rw [Int.toNat_of_nonneg next];exact path
  have d' := Speed.shortDigits (by omega : 64 ≤ h) (by omega : (-1-z).toNat ≤ 81*h)
  let y := trial D h c 1 z
  have eq' : y = z+(9*h:Nat)+(c:Nat)-D.s (-1-z).toNat-2 := by
    unfold y
    rw [trial,if_neg next,show D.s (1+1) = 2 from D.small 2 (by decide)]
    rfl
  obtain ⟨last,past⟩ := adv gs (by omega) (by change y < ((10^h:Nat):Int);omega)
  refine ⟨2,y.toNat,by decide,by omega,?_,?_,by unfold PairCycle.Ready;omega⟩
  · rw [Int.toNat_of_nonneg (by omega : 0 ≤ y)];exact last
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ y)]
  exact path.trans past

set_option maxHeartbeats 2400000 in
theorem earlyHit {h v : Nat} {f : Nat → Nat} (s : Scale h f) (adv : Advance h f)
    (g : State h f 1 6 0 ((10^h:Nat)-1-(v:Int))) (small : v ≤ 11*h) :
    ∃ i w, i ≤ 1 ∧ State h f 1 6 i w ∧ Walk h 1 0 ((10^h:Nat)-1-(v:Int)) i w ∧
      (10^h:Nat) ≤ trial D h 1 i w := by
  have hh := s.big
  have big : 300*h+600 < 10^h := Reverse.growth D _ (by omega)
  have gain (x : Int) (top : x < ((10^h:Nat):Int))
      (near : ((10^h:Nat):Int) ≤ x+((12*h:Nat):Int)) : 8*h ≤ D.s x.toNat := by
    let r := 10^h-1-x.toNat
    have d := Speed.shortDigits (by omega : 64 ≤ h) (by unfold r;omega : r ≤ 81*h)
    have e : D.s (10^h-1-r)+D.s r = 9*h := D.complement h r (by change r < 10^h;unfold r;omega)
    rw [show 10^h-1-r = x.toNat by unfold r;omega] at e
    omega
  let w : Int := (10^h:Nat)-1-(v:Int)
  have d := gain w g.top (by unfold w;omega)
  let z := trial D h 1 0 w
  by_cases hit : ((10^h:Nat):Int) ≤ z
  · exact ⟨0,w,by decide,g,Walk.refl _ _ _ _,hit⟩
  obtain ⟨next,path⟩ := adv g (by omega) (by change z < ((10^h:Nat):Int);omega)
  have e : z = w+D.s w.toNat+1 := by
    unfold z
    rw [trial,if_pos (by unfold w;omega),D.s_zero]
    omega
  have upper : z < ((10^h:Nat):Int) := by omega
  have near : ((10^h:Nat):Int) ≤ z+((3*h:Nat):Int) := by unfold w at e d;omega
  have d' := gain z upper (by omega)
  refine ⟨1,z,by decide,next,path,?_⟩
  rw [trial,if_pos (by omega),show D.s 1 = 1 from D.small 1 (by decide)]
  omega

end Classification.Decimal.PairCycle.Sort

namespace Classification.Decimal.PairCycle.Sort
open Clock

set_option maxHeartbeats 2400000 in
private theorem prefixGain {c n x : Nat} (hc : c ≤ 1) (lim : x < 2*10^n) :
    D.s ((11-c)*10^n+x)+c = D.s x+2 := by
  by_cases small : x < 10^n
  · have digits : D.s ((11-c)*10^n+x) = D.s (11-c)+D.s x := D.prefixSum _ n _ small
    rw [digits,Ascend.digit (by omega : 11-c < 100)]
    unfold Ascend.sum;omega
  let r := x-10^n
  have rem : r < 10^n := by unfold r;omega
  have split : x = 1*10^n+r := by unfold r;omega
  have next : (11-c)*10^n+x = (11-c+1)*10^n+r := by rw [Nat.succ_mul];omega
  have digits : D.s ((11-c+1)*10^n+r) = D.s (11-c+1)+D.s r := D.prefixSum _ n _ rem
  have localSum : D.s (1*10^n+r) = D.s 1+D.s r := D.prefixSum _ n _ rem
  rw [next,digits,split,localSum,D.small 1 (by decide),Ascend.digit (by omega : 11-c+1 < 100)]
  unfold Ascend.sum;omega

set_option maxHeartbeats 2400000 in
theorem walkMove {h c p i j : Nat} {w z : Int} {f : Nat → Nat}
    (s : Scale h f) (g : State h f c p i w) (lt : i < 10^h)
    (a : Move D h c i w j z) : Walk h c i w j z := by
  have hc := g.coeff
  have big : 300*h+600 < 10^h := Reverse.growth D _ (by have := s.big;omega)
  have eq : (pos D h i w:Int) = ((i+1)*10^h:Nat)-1-w := posEq D i g.top
  have low : -((10^h:Nat):Int) ≤ w := (g.valid s).1
  have lim : pos D h i w < 2*10^(h+h) := by
    have bound : (i+1)*10^h ≤ 10^h*10^h := Nat.mul_le_mul_right (10^h) lt
    have := Nat.le_mul_of_pos_left (10^h) (by omega : 0 < 10^h)
    rw [Nat.pow_add];omega
  have gain := prefixGain hc lim
  have rule := moveStep D (by change 9*h+c ≤ 10^h;omega) a
  refine ⟨1,?_⟩
  change D.T _ (point h c i w) = point h c j z
  unfold point
  rw [← rule]
  unfold ZeroCycle.Short.Radix.T ZeroCycle.Short.Radix.F
  change _ = _+(pos D h i w+D.s (pos D h i w)+(10^h-9*h-c))
  omega

set_option maxHeartbeats 2400000 in
theorem boundaryPoint {h c : Nat} {w : Int} (pos : 1 ≤ c) (top : w < ((10^h:Nat):Int))
    (hc : c ≤ 1) : point h c (10^h) w = point h (c-1) 0 w := by
  have left : (Clock.pos D h (10^h) w:Int) = ((10^h+1)*10^h:Nat)-1-w := posEq D _ top
  have right : (Clock.pos D h 0 w:Int) = ((0+1)*10^h:Nat)-1-w := posEq D _ top
  rw [Nat.succ_mul] at left
  rw [show 0+1 = 1 from rfl,Nat.one_mul] at right
  unfold point
  rw [show 11-(c-1) = 11-c+1 by omega,Nat.succ_mul,Nat.pow_add]
  omega

end Classification.Decimal.PairCycle.Sort

namespace Classification.Decimal.PairCycle.Sort
open Clock

variable {h c p i : Nat} {w : Int} {f : Nat → Nat}

set_option maxHeartbeats 2400000 in
private theorem signedTrial (tag : Signed c p i w) :
    Signed c p (i+1) (trial D h c i w) := by
  have e : (trial D h c i w-((i+1:Nat):Int)+c-1)%9=
      2*((w-i+c-1)%9)%9 := by
    rw [trial]
    split
    · have := residue w.toNat
      have := residue i
      omega
    change (w+(9*h:Nat)+c-D.s (-1-w).toNat-D.s (i+1)-((i+1:Nat):Int)+c-1)%9 = _
    have := residue (-1-w).toNat
    have := residue (i+1)
    omega
  obtain ⟨mode,a⟩ := tag
  refine ⟨mode,?_⟩
  rw [e,a]
  split <;> split <;> omega

set_option maxHeartbeats 2400000 in
private theorem floorTrial (s : Scale h f) (g : State h f c p i w) (lt : i < 10^h) :
    -1-trial D h c i w ≤ (f (10^h-1-(i+1)):Int) ∧
    (i+1 = 10^h → -1-trial D h c i w ≤ ((9*h+7:Nat):Int)) := by
  have low := s.low (10^h-1-(i+1))
  by_cases pos : 0 ≤ w
  · rw [trial,if_pos pos]
    have : D.s i ≤ 9*h := D.lowDigits h _ lt
    omega
  have bound := g.floor
  let x := (-1-w).toNat
  have hx : x ≤ f (10^h-1-i) := by unfold x;omega
  have eq : -1-trial D h c i w = (x:Int)+D.s x+D.s (i+1)-(9*h:Nat)-c := by
    rw [trial,if_neg pos]
    change -1-(w+(9*h:Nat)+c-D.s x-D.s (i+1)) = _
    unfold x;omega
  rw [eq]
  by_cases last : i+1 = 10^h
  · have := s.high (10^h-1-i)
    have small := Speed.shortDigits (by have := s.big;omega : 64 ≤ h) (by omega : x ≤ 81*h)
    have cost : D.s (i+1) = 1 := by rw [last];exact D.powSum _
    omega
  let t := 10^h-1-(i+1)
  have clock : D.s t+D.s (i+1) = 9*h := D.complement h _ (by change i+1 < 10^h;omega)
  rw [show 10^h-1-i = t+1 by unfold t;omega] at hx
  have := s.next t x hx
  change _ ≤ (f t:Int) ∧ _
  omega

set_option maxHeartbeats 2400000 in
theorem advance (s : Scale h f) (g : State h f c p i w) (lt : i < 10^h)
    (small : trial D h c i w < ((10^h:Nat):Int)) :
    State h f c p (i+1) (trial D h c i w) := by
  have b := floorTrial s g lt
  exact ⟨g.coeff,lt,small,b.1,b.2,signedTrial g.tag⟩

set_option maxHeartbeats 2400000 in
theorem repeatRow (s : Scale h f) (g : State h f c p i w) (lt : i < 10^h)
    (hit : (10^h:Nat) ≤ trial D h c i w) :
    State h f c (9-p) i (trial D h c i w-(10^h:Nat)) := by
  have big : 300*h+600 < 10^h := Reverse.growth D _ (by have := s.big;omega)
  have fit : 9*h+c ≤ 10^h := by have := g.coeff;omega
  have small := (repeatSmall D fit (State.valid s g) hit).2.2.2.2
  refine ⟨g.coeff,g.time,small,by omega,by intro;omega,?_⟩
  obtain ⟨a,b⟩ := signedTrial (h:=h) g.tag
  have := power h
  refine ⟨by omega,?_⟩
  split at b <;> split <;> omega

set_option maxHeartbeats 2400000 in
theorem switch {h p : Nat} {w : Int} {f : Nat → Nat} (s : Scale h f)
    (g : State h f 1 p (10^h) w) : State h f 0 p 0 w := by
  have endp := g.endFloor rfl
  have := s.low (10^h-1-0)
  have pos : 0 < 10^h := D.pow_pos _
  refine ⟨by decide,Nat.zero_le _,g.top,by omega,by intro;omega,?_⟩
  have even : 10^h%2 = 0 := by
    rw [show 10^h = 10*10^(h-1) by rw [← Nat.pow_succ',show (h-1).succ = h by have := s.big;omega]]
    omega
  obtain ⟨a,b⟩ := g.tag
  rw [if_pos even] at b
  have := power h
  exact ⟨a,by rw [if_pos (by decide : 0%2 = 0)];omega⟩

end Classification.Decimal.PairCycle.Sort

namespace Classification.Decimal.PairCycle.Sort
open Clock
open Envelope (Track)

def floor (h : Nat) := 10^(h/10)
def cut (h : Nat) := 10^(2*(h/10)+10)
def peak (h : Nat) := 2*10^(h/10+4)

variable {h c p i j x y : Nat} {w : Int} {f : Nat → Nat}

set_option maxHeartbeats 2400000 in
theorem ample (s : Scale h f) :
    11*h+10 ≤ floor h ∧ floor h ≤ peak h ∧ peak h < 10^(h/5) ∧ 10^(h/5) < 10^h ∧
    2*floor h+(9*h+1)*cut h < 10^(h-1) := by
  have hh := s.big
  let b := h/10
  have fit : 9 ≤ b ∧ h ≤ 10*b+9 ∧ b+4 < h/5 ∧ 3*b+11 ≤ h-1 := by unfold b;omega
  have size : 300*b+600 < 10^b := Reverse.growth D _ (by omega)
  have bigger : 10^b ≤ 10^(b+4) := D.pow_mono (by omega : b ≤ b+4)
  have small : 2*10^(b+4) < 10^(h/5) := D.double (by omega : b+4 < h/5)
  have big : 10^(h/5) < 10^h := D.powStrict (by omega : h/5 < h)
  have count := Nat.mul_le_mul_right (cut h) (by omega : 9*h+1 ≤ 10^b)
  have e : 10^b*cut h = 10^(3*b+10) := by
    unfold cut;rw [← Nat.pow_add,show b+(2*(h/10)+10) = 3*b+10 by unfold b;omega]
  rw [e] at count
  have : 10^b ≤ 10^(3*b+10) := D.pow_mono (by omega : b ≤ 3*b+10)
  have lim : 10^(3*b+11) ≤ 10^(h-1) := D.pow_mono (by omega : 3*b+11 ≤ h-1)
  rw [show 10^(3*b+11) = 10*10^(3*b+10) from Nat.pow_succ'] at lim
  change 11*h+10 ≤ 10^b ∧ 10^b ≤ 2*10^(b+4) ∧ 2*10^(b+4) < 10^(h/5) ∧
    10^(h/5) < 10^h ∧ 2*10^b+(9*h+1)*cut h < 10^(h-1)
  omega

set_option maxHeartbeats 2400000 in
theorem gain (g : State h f c p i w) :
    (trial D h c i w).toNat ≤ w.toNat+(9*h+1) := by
  have top := g.top
  have := g.coeff
  have pos : 0 < 10^h := D.pow_pos _
  have : D.s w.toNat ≤ 9*h := D.lowDigits h _ (by change _ < 10^h;omega)
  rw [trial];split
  · omega
  change (w+(9*h:Nat)+c-D.s (-1-w).toNat-D.s (i+1)).toNat ≤ _
  omega

def OnTime (h c i : Nat) := c = 0 ∨ cut h ≤ i

set_option maxHeartbeats 2400000 in
theorem bounded (s : Scale h f) (hc : c ≤ 1) (t : OnTime h c i) (hi : j ≤ 10^h)
    (low : x ≤ floor h) (tag : Stamp 3 c 0 i x) (q : Track c 0 i x j y) :
    y ≤ peak h ∧ (j = 10^h → y ≤ floor h) := by
  have hh := s.big
  rcases t with e|e
  · subst c
    exact longFloor (by omega : 3 ≤ h/10) (by omega : 2*(h/10)+10 ≤ h) (.inl rfl) hi low tag q
  exact late (by omega : 3 ≤ h/10) (Nat.le_refl (2*(h/10)+10)) (by omega)
    (.inl ⟨rfl,by omega⟩) e hi low tag q

end Classification.Decimal.PairCycle.Sort

namespace Classification.Decimal.PairCycle.Sort
open Clock

variable {h c p i j k x y : Nat} {w z v : Int} {f : Nat → Nat}

set_option maxHeartbeats 2400000 in
theorem advancing (s : Scale h f) : Advance h f := by
  intro c p i w g lt small
  exact ⟨advance s g lt small,walkMove s g lt (.advance (g.valid s) small)⟩

def Reset (h : Nat) (f : Nat → Nat) (c p i : Nat) (w : Int) (j : Nat) :=
  j < 10^h ∧ ∃ x : Nat, x ≤ 9*h+1 ∧ State h f c (9-p) j (x:Nat) ∧ Walk h c i w j (x:Nat)

set_option maxHeartbeats 2400000 in
theorem reset (s : Scale h f) (g : State h f c p i w) (lt : i < 10^h)
    (hit : (10^h:Nat) ≤ trial D h c i w) : Reset h f c p i w i := by
  have co := g.coeff
  have := ample s
  have fit : 9*h+c ≤ 10^h := by omega
  have small := repeatSmall D fit (g.valid s) hit
  let v := trial D h c i w-(10^h:Nat)
  have low : 0 ≤ v := small.2.1
  have hi : v < ((9*h+c:Nat):Int) := small.2.2.1
  refine ⟨lt,v.toNat,by omega,?_⟩
  rw [Int.toNat_of_nonneg low]
  exact ⟨repeatRow s g lt hit,walkMove s g lt (.repeatRow (g.valid s) hit)⟩

set_option maxHeartbeats 2400000 in
theorem Reset.prepend (path : Walk h c i w j z) (a : Reset h f c p j z k) :
    Reset h f c p i w k := by
  obtain ⟨lt,x,sm,b,r⟩ := a
  exact ⟨lt,x,sm,b,path.trans r⟩

def Delayed (h i : Nat) (w : Int) := 10^h ≤ w.toNat+(9*h+1)+(i+1)*(9*h+1)

set_option maxHeartbeats 2400000 in
theorem slow (s : Scale h f) (room : w.toNat+10^(h-1) ≤ 10^h) (g : Delayed h i w) :
    cut h ≤ i := by
  by_cases early : i < cut h
  · have := Nat.mul_le_mul_left (9*h+1) early
    rw [Nat.mul_comm (9*h+1) (i+1)] at this
    have := ample s
    unfold Delayed at g
    omega
  omega

set_option maxHeartbeats 2400000 in
theorem force (s : Scale h f) (g : State h f c p i (x:Nat))
    (mode : Mode c p) (ready : PairCycle.Ready c p i x)
    (small : x ≤ w.toNat+(9*h+1)+i*(9*h+1)) :
    ∃ t, Reset h f c p i (x:Nat) t ∧ Delayed h t w := by
  have tag := g.tag.tag (by omega)
  rw [Int.toNat_natCast] at tag
  have div : 100 ∣ 10^h := Nat.pow_dvd_pow 10 (by have := s.big;omega : 2 ≤ h)
  obtain ⟨j,y,time,high,path⟩ := PairCycle.exit mode tag div g.time ready
  clear tag ready
  induction path with
  | refl => have := g.top;omega
  | @step t a b k z eq tail ih =>
    have := tail.order
    have lt : t < 10^h := by omega
    have rule : trial D h c t a = (b:Int) := by
      rw [trial,if_pos (by omega),Int.toNat_natCast];omega
    have step := gain g
    rw [rule,Int.toNat_natCast,Int.toNat_natCast] at step
    have bound : b ≤ w.toNat+(9*h+1)+(t+1)*(9*h+1) := by rw [Nat.succ_mul t];omega
    by_cases hit : 10^h ≤ b
    · exact ⟨t,reset s g lt (by rw [rule];omega),by unfold Delayed;omega⟩
    obtain ⟨next,q⟩ := advancing s g lt (by rw [rule];omega)
    rw [rule] at next q
    obtain ⟨i,r,d⟩ := ih next bound time high
    exact ⟨i,r.prepend q,d⟩

set_option maxHeartbeats 2400000 in
theorem firstReset (s : Scale h f) (g : State h f c p 0 w) (mode : Mode c p) :
    ∃ j, Reset h f c p 0 w j ∧ Delayed h j w := by
  obtain ⟨i,x,_,cap,a,path,ready⟩ := early s (advancing s) g mode
  obtain ⟨j,r,d⟩ := force (w:=w) s a mode ready (by omega)
  exact ⟨j,r.prepend path,d⟩

set_option maxHeartbeats 2400000 in
theorem finishOrReset {i : Nat} {z : Int} (s : Scale h f) (g : State h f c p i z)
    (low : z.toNat ≤ w.toNat+(9*h+1)+i*(9*h+1)) :
    (∃ y, State h f c p (10^h) y ∧ Walk h c i z (10^h) y) ∨
    (∃ j, Reset h f c p i z j ∧ Delayed h j w) := by
  by_cases e : i = 10^h
  · subst i;exact .inl ⟨z,g,Walk.refl _ _ _ _⟩
  have lt : i < 10^h := by have := g.time;omega
  have := gain g
  have cap : (trial D h c i z).toNat ≤ w.toNat+(9*h+1)+(i+1)*(9*h+1) := by
    rw [Nat.succ_mul i];omega
  by_cases hit : (10^h:Nat) ≤ trial D h c i z
  · exact .inr ⟨i,reset s g lt hit,by unfold Delayed;omega⟩
  obtain ⟨b,q⟩ := advancing s g lt (by omega)
  rcases finishOrReset s b cap with ⟨y,next,r⟩|⟨j,r,d⟩
  · exact .inl ⟨y,next,q.trans r⟩
  exact .inr ⟨j,r.prepend q,d⟩
termination_by 10^h-i
decreasing_by omega

end Classification.Decimal.PairCycle.Sort

namespace Classification.Decimal.PairCycle.Sort
open Clock
open Envelope (Track)

variable {h c p i j x y : Nat} {w z : Int} {f : Nat → Nat}

def Small (h c i : Nat) (w : Int) :=
  0 ≤ w → ∃ k x, OnTime h c k ∧ x ≤ floor h ∧ Stamp 3 c 0 k x ∧ Track c 0 k x i w.toNat

set_option maxHeartbeats 2400000 in
theorem beginSmall (g : State h f c 3 i w) (ready : OnTime h c i) (lo : w.toNat ≤ floor h) :
    Small h c i w := by
  intro pos
  exact ⟨i,w.toNat,ready,lo,ofTag (.inl rfl) (g.tag.tag pos),.start⟩

set_option maxHeartbeats 2400000 in
theorem nextSmall (s : Scale h f) (g : State h f c 3 i w)
    (ready : OnTime h c i) (low : Small h c i w) (lt : i < 10^h) :
    ∃ z, State h f c 3 (i+1) z ∧ Walk h c i w (i+1) z ∧ Small h c (i+1) z := by
  let z := trial D h c i w
  have size := ample s
  by_cases good : 0 ≤ w
  · obtain ⟨k,x,t,a,b,p⟩ := low good
    have eq : z = w+D.s w.toNat+(c:Nat)-D.s i := by
      unfold z;rw [trial,if_pos good]
    have path (high : 0 ≤ z) : Track c 0 k x (i+1) z.toNat := by
      apply Track.step p (by omega)
      have := residue w.toNat
      have := residue i
      unfold Envelope.phase;omega
    have lim : z < ((10^h:Nat):Int) := by
      by_cases high : 0 ≤ z
      · have := (bounded s g.coeff t lt a b (path high)).1;omega
      omega
    obtain ⟨h',q⟩ := advancing s g lt lim
    exact ⟨z,h',q,fun high => ⟨k,x,t,a,b,path high⟩⟩
  have := gain g
  have cap : z.toNat ≤ floor h := by unfold z;omega
  obtain ⟨h',q⟩ := advancing s g lt (by change z < ((10^h:Nat):Int);omega)
  exact ⟨z,h',q,beginSmall h' (by unfold OnTime at *;omega) cap⟩

set_option maxHeartbeats 2400000 in
theorem finishSmall {i : Nat} {w : Int} (s : Scale h f) (g : State h f c 3 i w)
    (ready : OnTime h c i) (low : Small h c i w) :
    ∃ z, State h f c 3 (10^h) z ∧ Walk h c i w (10^h) z ∧ z.toNat ≤ floor h := by
  by_cases e : i = 10^h
  · subst i
    refine ⟨w,g,Walk.refl _ _ _ _,?_⟩
    by_cases pos : 0 ≤ w
    · obtain ⟨k,x,t,a,b,p⟩ := low pos
      exact (bounded s g.coeff t (Nat.le_refl _) a b p).2 rfl
    omega
  have lt : i < 10^h := by have := g.time;omega
  obtain ⟨z,h',r,b⟩ := nextSmall s g ready low lt
  obtain ⟨v,t,q,lim⟩ := finishSmall s h' (by unfold OnTime at *;omega) b
  exact ⟨v,t,r.trans q,lim⟩
termination_by 10^h-i
decreasing_by omega

set_option maxHeartbeats 2400000 in
theorem zero (s : Scale h f) (g : State h f 0 p 0 w) (entry : p = 3 → w.toNat ≤ floor h) :
    ∃ z, State h f 0 3 (10^h) z ∧ Walk h 0 0 w (10^h) z ∧ z.toNat ≤ floor h := by
  rcases g.tag.1 with e|e
  · subst p
    exact finishSmall s g (.inl rfl) (beginSmall g (.inl rfl) (entry rfl))
  subst p
  obtain ⟨j,⟨_,x,lo,h',path⟩,_⟩ := firstReset s g (by unfold Mode;decide)
  have b : (x:Nat) ≤ floor h := by have := ample s;omega
  obtain ⟨z,v,r,cap⟩ := finishSmall s h' (.inl rfl) (beginSmall h' (.inl rfl) b)
  exact ⟨z,v,path.trans r,cap⟩

end Classification.Decimal.PairCycle.Sort

namespace Classification.Decimal.PairCycle.Sort
open Clock

variable {h p i j x y v : Nat} {w z : Int} {f : Nat → Nat}

def Arrive (h : Nat) (f : Nat → Nat) (i : Nat) (w : Int) :=
  ∃ p z, State h f 1 p (10^h) z ∧ Walk h 1 i w (10^h) z ∧ (p = 3 → z.toNat ≤ floor h)

set_option maxHeartbeats 2400000 in
theorem Arrive.prepend (q : Walk h 1 i w j z) (g : Arrive h f j z) :
    Arrive h f i w := by
  obtain ⟨p,v,a,r,c⟩ := g
  exact ⟨p,v,a,q.trans r,c⟩

set_option maxHeartbeats 2400000 in
theorem lateThree (s : Scale h f) (g : State h f 1 3 i (x:Nat))
    (late : cut h ≤ i) (lo : x ≤ 9*h+1) : Arrive h f i x := by
  have low : Small h 1 i (x:Nat) := beginSmall g (.inr late) (by have := ample s;omega)
  obtain ⟨z,a,r,lim⟩ := finishSmall s g (.inr late) low
  exact ⟨3,z,a,r,fun _ => lim⟩

set_option maxHeartbeats 2400000 in
theorem six (s : Scale h f) (g : State h f 1 6 i (x:Nat)) (lo : x ≤ 9*h+1) :
    Arrive h f i x := by
  rcases finishOrReset (w:=(x:Int)) s g (by omega) with ⟨z,a,q⟩|⟨j,⟨_,v,b,c,r⟩,d⟩
  · exact ⟨6,z,a,q,by omega⟩
  have gap : (x:Int).toNat+10^(h-1) ≤ 10^h := by
    have := ample s
    rw [show 10^h = 10*10^(h-1) by rw [← Nat.pow_succ',show (h-1).succ = h by have := s.big;omega]]
    omega
  exact (lateThree s c (slow s gap d) b).prepend r

set_option maxHeartbeats 2400000 in
theorem earlyThree (s : Scale h f) (g : State h f 1 3 i (x:Nat))
    (time : i ≤ 1) : Arrive h f i x := by
  have a := g.tag.tag (by omega)
  rw [Int.toNat_natCast] at a
  have ready : Ready 1 3 i x := by
    unfold Ready Tag at *
    split at a <;> omega
  obtain ⟨_,⟨_,y,low,t,path⟩,_⟩ := force (w:=(x:Int)) s g (by unfold Mode;decide) ready (by omega)
  exact (six s t low).prepend path

set_option maxHeartbeats 2400000 in
theorem one (s : Scale h f) (g : State h f 1 p 0 ((10^h:Nat)-1-(v:Int)))
    (sep : p = 6 → v ≤ 11*h ∨ 10^(h-1) ≤ v) :
    Arrive h f 0 ((10^h:Nat)-1-(v:Int)) := by
  rcases g.tag.1 with e|e
  · subst p
    obtain ⟨j,⟨_,x,lo,a,q⟩,_⟩ := firstReset s g (by unfold Mode;decide)
    exact (six s a lo).prepend q
  subst p
  rcases sep rfl with small|far
  · obtain ⟨i,z,time,t,q,b⟩ := earlyHit s (advancing s) g small
    have lt : i < 10^h := by have := ample s;omega
    obtain ⟨_,x,_,a,r⟩ := reset s t lt b
    exact (earlyThree s a time).prepend (q.trans r)
  obtain ⟨j,⟨_,x,lo,a,q⟩,d⟩ := firstReset s g (by unfold Mode;decide)
  have large : 10^(h-1) ≤ 10^h := D.pow_mono (Nat.sub_le h 1)
  exact (lateThree s a (slow s (by omega) d) lo).prepend q

end Classification.Decimal.PairCycle.Sort

namespace Classification.Decimal.PairCycle.Sort
open ZeroCycle.Short

set_option maxHeartbeats 2400000 in
private theorem crossing {d k u v : Nat} (small : u < 10^k)
    (hit : D.Reaches d u v) (high : 10^k ≤ v) :
    ∃ w, 10^k+w ≤ v ∧ Gate.Cross D k d u w := by
  obtain ⟨n,h⟩ := hit
  induction n generalizing u with
  | zero => change u = v at h;omega
  | succ n ih =>
    let t := D.T d u
    change Radix.iter (D.T d) n t = v at h
    by_cases stay : t < 10^k
    · obtain ⟨w,le,x,p,lt,eq⟩ := ih stay h
      exact ⟨w,le,x,D.reachTrans (D.reachStep _ _) p,lt,eq⟩
    have := D.iterLower d t n
    rw [h] at this
    exact ⟨t-10^k,by omega,u,D.reachRefl _ _,small,
      (Nat.add_sub_of_le (show 10^k ≤ t by omega)).symm⟩

set_option maxHeartbeats 2400000 in
private theorem pairLabel {x d y : Nat}
    (label : (x+d)%9 = 3 ∨ (x+d)%9 = 6) (hit : D.Reaches d x y) :
    (y+d)%9 = 3 ∨ (y+d)%9 = 6 := by
  obtain ⟨n,e⟩ := hit
  have g := table10.invariant D.nontriv (by decide) (by decide) d x n
  rw [Gate.termIter,e] at g
  have key : ∀ r : Fin 9, decLabel r.val = 3 ↔ r.val = 3 ∨ r.val = 6 := by decide
  have iff (t : Nat) : decLabel (t%9) = 3 ↔ t%9 = 3 ∨ t%9 = 6 :=
    key ⟨_,Nat.mod_lt _ (by decide)⟩
  exact (iff _).mp (g.trans ((iff _).mpr label))

set_option maxHeartbeats 2400000 in
theorem first : ∃ L, ∀ h ≥ L, ∀ x ≤ 9*10^(h+h),
    ((x+(10^h-9*h-2))%9 = 3 ∨ (x+(10^h-9*h-2))%9 = 6) →
    ∃ v, v ≤ 10^h+9*h+7 ∧ (v%9 = 3 ∨ v%9 = 6) ∧
      (v%9 = 3 → v ≤ 11*h ∨ 10^(h-1) ≤ v) ∧
      D.Reaches (10^h-9*h-2) x (10*10^(h+h)+v) := by
  obtain ⟨L,sep⟩ := Front.separation
  refine ⟨L+10,?_⟩
  intro h hh x small label
  let d := 10^h-9*h-2
  let H := 10^h+9*h+7
  have grow : 300*h+600 < 10^h := Reverse.growth D h (by omega)
  have room : H < 10^(h+h) := by
    have : 10^(h+1) ≤ 10^(h+h) := D.pow_mono (by omega : h+1 ≤ h+h)
    rw [Nat.pow_succ] at this
    unfold H;omega
  have positive : 0 < d := by unfold d;omega
  obtain ⟨u,low,left⟩ := D.entry (d:=d) (B:=H) (.inl positive) small (by
    intro t ht
    have : D.s t ≤ 9*(h+h+1) := D.lowDigits _ _ (by
      change t < 10^(h+h+1);rw [Nat.pow_succ];omega)
    unfold H d;omega)
  have hu := Nat.lt_of_le_of_lt low room
  have nine : D.s 9 = 9 := D.small _ (by decide)
  obtain ⟨v,lim,right⟩ := D.entry (d:=d+D.s 9) (B:=H) (.inl (by omega))
    (Nat.le_of_lt hu) (by
      intro t ht
      have : D.s t ≤ 9*(h+h) := D.lowDigits _ _ ht
      unfold H d;omega)
  obtain ⟨w,le,cross⟩ := crossing hu right (Nat.le_add_right _ _)
  have reach : D.Reaches d x (10*10^(h+h)+w) := D.reachTrans left (Gate.crossLift D cross)
  have stamp := pairLabel label reach
  have wt := power (h+h)
  have wp := power h
  refine ⟨w,by change w ≤ H;omega,by unfold d at *;omega,?_,reach⟩
  intro lab
  obtain ⟨t,g,_,e⟩ := cross
  have localHit : D.Reaches (d+D.s 9) u (10^(h+h)+w) :=
    D.reachTrans g ⟨1,e⟩
  obtain ⟨n,rfl⟩ : ∃ n, h = n+1 := ⟨h-1,by omega⟩
  rw [show d+D.s 9 = Front.drift n by unfold d Front.drift;omega,Nat.pow_add] at localHit
  exact sep n (by omega) u w low localHit lab

end Classification.Decimal.PairCycle.Sort

namespace Classification.Decimal.PairCycle.Sort

def LocalMeeting (h : Nat) := ∃ z, z < 10^(h+h+2) ∧
  ∀ x ≤ 9*10^(h+h), ((x+(10^h-9*h-2))%9 = 3 ∨ (x+(10^h-9*h-2))%9 = 6) →
    D.Reaches (10^h-9*h-2) x z

set_option maxHeartbeats 2400000 in
theorem outer (g : ∀ L, ∃ h ≥ L, LocalMeeting h) (e : Nat) :
    OneLabel 10 e 9 decLabel 3 := by
  intro x y hx hy lx ly
  obtain ⟨h,large,z,small,meet⟩ := g (x+y+e+96)
  let d := 10^h-9*h-2
  let k := h+h+2
  let P := D.ones (d-e)
  let N := P*10^k
  have grow : 300*h+600 < 10^h := Reverse.growth D h (by omega)
  have drift : d+9*h+2 = 10^h := by unfold d;omega
  obtain ⟨weight,size,lo⟩ := D.onesSpec (d-e)
  have pe : e+D.s P = d := by unfold P;rw [weight];omega
  have lim : x+y ≤ N := by
    have positive : 0 < P := by unfold P;omega
    have := Nat.le_mul_of_pos_left (10^k) positive
    have : k < 10^k := D.grows k
    unfold N k at *;omega
  have budget (i : Nat) (hi : i < N) : D.s i+e ≤ 9*10^(h+h)+1 := by
    have len : i < 10^(d-e+k) := by
      rw [Nat.pow_add]
      exact Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right _ (Nat.le_of_lt size))
    have : D.s i ≤ 9*(d-e+k) := D.lowDigits _ _ len
    have : 10^h ≤ 10^(h+h) := D.pow_mono (by omega : h ≤ h+h)
    unfold k at *;omega
  have reach (u : Nat) (hu : Permitted e u) (le : u ≤ x+y) (label : decLabel ((u+e)%9) = 3) :
      ∃ j, term 10 e u j = N+z := by
    obtain ⟨v,hv,path⟩ := D.entry hu (Nat.le_trans le lim) budget
    have mark : decLabel ((v+d)%9) = 3 := by
      have place : (N+v+e)%9 = (v+(e+D.s P))%9 := Gate.labelPrefix D (by decide) e P k v
      obtain ⟨j,eq⟩ := path
      rw [← pe,← place,← eq,← Gate.termIter,table10.invariant (by decide : 2 ≤ D.b)
        (by decide) (by decide : 9 ∣ D.b-1)]
      exact label
    have cases9 : ∀ r : Fin 9, decLabel r.val = 3 → r.val = 3 ∨ r.val = 6 := by decide
    have localPath := meet v hv (cases9 ⟨(v+d)%9,Nat.mod_lt _ (by decide)⟩ mark)
    change D.Reaches d v z at localPath
    rw [← pe] at localPath
    have lifted : D.Reaches e (N+v) (N+z) := D.prefixReach (L:=k) localPath small
    obtain ⟨j,t⟩ := D.reachTrans path lifted
    exact ⟨j,(Gate.termIter D e u j).trans t⟩
  obtain ⟨j,a⟩ := reach x hx (by omega) lx
  obtain ⟨l,b⟩ := reach y hy (by omega) ly
  exact ⟨j,l,a.trans b.symm⟩

end Classification.Decimal.PairCycle.Sort

namespace Classification.Decimal.PairCycle.Sort

def tick (K e t : Nat) (y : Int) : Int :=
  if 0 ≤ y then y+D.s y.toNat+1-D.s (t-1)
  else y+K+1-D.s (-1-y).toNat-D.s (t-1+e)

def loc (h t : Nat) (y : Int) :=
  (((13*10^(h+h):Nat):Int)-((t*10^h:Nat):Int)+y).toNat

set_option maxHeartbeats 2400000 in
private theorem wordSum {h z v : Nat} (hz : z < 10^h) (hv : v < 10^h) :
    D.s ((12*10^h+(10^h-1-z))*10^h+v)+D.s z = 3+9*h+D.s v := by
  have a : D.s ((12*10^h+(10^h-1-z))*10^h+v) = D.s (12*10^h+(10^h-1-z))+D.s v :=
    D.prefixSum _ h _ hv
  have b : D.s (12*10^h+(10^h-1-z)) = D.s 12+D.s (10^h-1-z) :=
    D.prefixSum _ h _ (by change _ < 10^h;omega)
  have d : D.s (10^h-1-z)+D.s z = 9*h := D.complement h z hz
  have prefixSum : D.s 12 = 3 := by rw [digEq 12 (by decide)];rfl
  omega

set_option maxHeartbeats 2400000 in
theorem tickStep {h t : Nat} {y : Int} (hh : 96 ≤ h) (lo : 0 < t) (hi : t < 10^h)
    (lb : -((10^h:Nat):Int) ≤ y) (ub : y < ((10^h:Nat):Int)) :
    D.T (10^h-9*h-2) (loc h t y) = loc h (t-1) (tick (9*h) 1 t y) := by
  have size : 300*h+600 < 10^h := Reverse.growth D _ (by omega)
  have step : (t-1)*10^h+10^h = t*10^h := by
    rw [← Nat.succ_mul,show (t-1).succ = t by omega]
  have room := Nat.mul_le_mul_right (10^h) hi
  rw [Nat.succ_mul] at room
  have fit : 10^h ≤ 10^h*10^h := Nat.le_mul_of_pos_left _ (by omega)
  have pos : (loc h t y:Int) = ((13*10^(h+h):Nat):Int)-((t*10^h:Nat):Int)+y := by
    unfold loc
    rw [Nat.pow_add]
    omega
  unfold ZeroCycle.Short.Radix.T ZeroCycle.Short.Radix.F
  rw [tick]
  split
  next nonneg =>
    have eq : (12*10^h+(10^h-1-(t-1)))*10^h+y.toNat = loc h t y := by
      rw [show 10^h-1-(t-1) = 10^h-t by omega,Nat.add_mul,Nat.sub_mul,Nat.mul_assoc]
      rw [Nat.pow_add] at pos
      omega
    have digit := wordSum (by omega : t-1 < 10^h) (by omega : y.toNat < 10^h)
    rw [eq] at digit
    conv => rhs;unfold loc
    omega
  next neg =>
    let z := (-1-y).toNat
    have hz : z < 10^h := by unfold z;omega
    have eq : (12*10^h+(10^h-1-t))*10^h+(10^h-1-z) = loc h t y := by
      rw [show 10^h-1-t = 10^h-t-1 by omega,Nat.add_mul,Nat.sub_mul,Nat.sub_mul,
        Nat.one_mul,Nat.mul_assoc]
      rw [Nat.pow_add] at pos
      unfold z;omega
    have digit := wordSum hi (by omega : 10^h-1-z < 10^h)
    rw [eq] at digit
    have rem : D.s (10^h-1-z)+D.s z = 9*h := D.complement h z hz
    rw [show t-1+1 = t by omega]
    conv => rhs;unfold loc
    change D.s (10^h-1-z)+D.s (-1-y).toNat = 9*h at rem
    omega

set_option maxHeartbeats 2400000 in
theorem startLoc {h : Nat} {w : Int} (top : w < ((10^h:Nat):Int)) :
    point h 0 (10^h) w = loc h (10^h-1) (-1-w) := by
  have p : (Clock.pos D h (10^h) w:Int) = (((10^h+1)*10^h:Nat):Int)-1-w :=
    Clock.posEq D _ top
  rw [Nat.succ_mul] at p
  have pos : 0 < 10^h := D.pow_pos _
  have fit : 10^h ≤ 10^h*10^h := Nat.le_mul_of_pos_left _ pos
  unfold point loc
  rw [Nat.pow_add,Nat.sub_mul (10^h),Nat.one_mul]
  omega

end Classification.Decimal.PairCycle.Sort

namespace Classification.Decimal.PairCycle.Sort
open Clock

variable {h v x : Nat} {w : Int} {f : Nat → Nat}

set_option maxHeartbeats 2400000 in
theorem entrance (s : Scale h f) (lo : v ≤ 10^h+9*h+7)
    (phase : v%9 = 3 ∨ v%9 = 6) (sep : v%9 = 3 → v ≤ 11*h ∨ 10^(h-1) ≤ v) :
    Arrive h f 0 ((10^h:Nat)-1-(v:Int)) := by
  let p := 9-v%9
  have g : State h f 1 p 0 ((10^h:Nat)-1-(v:Int)) := by
    have := s.low (10^h-1-0)
    have pos : 0 < 10^h := D.pow_pos _
    refine ⟨by decide,Nat.zero_le _,by omega,by omega,by intro;omega,?_⟩
    have := power h
    unfold Signed p;rw [if_pos (by decide : 0%2 = 0)];omega
  exact one s g (fun e => sep (by unfold p at e;omega))

set_option maxHeartbeats 2400000 in
theorem align (s : Scale h f) (lo : v ≤ 10^h+9*h+7)
    (phase : v%9 = 3 ∨ v%9 = 6) (sep : v%9 = 3 → v ≤ 11*h ∨ 10^(h-1) ≤ v)
    (hit : D.Reaches (10^h-9*h-2) x (10*10^(h+h)+v)) :
    ∃ z, State h f 0 3 (10^h) z ∧ z.toNat ≤ floor h ∧
      D.Reaches (10^h-9*h-2) x (loc h (10^h-1) (-1-z)) := by
  obtain ⟨p,w,a,r,b⟩ := entrance s lo phase sep
  obtain ⟨z,g,t,cap⟩ := zero s (switch s a) b
  unfold Walk at r t
  rw [boundaryPoint (by decide : 1 ≤ 1) a.top (by decide)] at r
  have start : point h 1 0 ((10^h:Nat)-1-(v:Int)) = 10*10^(h+h)+v := by
    rw [point,show 11-1 = 10 by decide]
    exact congrArg _ (Clock.start D h v)
  rw [start] at r
  refine ⟨z,g,cap,?_⟩
  rw [← startLoc g.top]
  exact D.reachTrans hit (D.reachTrans r t)

set_option maxHeartbeats 2400000 in
theorem sorted : ∃ L, ∀ h ≥ L, ∀ f, Scale h f → ∀ x ≤ 9*10^(h+h),
    ((x+(10^h-9*h-2))%9 = 3 ∨ (x+(10^h-9*h-2))%9 = 6) →
    ∃ z, State h f 0 3 (10^h) z ∧ z.toNat ≤ floor h ∧
      D.Reaches (10^h-9*h-2) x (loc h (10^h-1) (-1-z)) := by
  obtain ⟨L,g⟩ := first
  refine ⟨L,?_⟩
  intro h hh f s x hx lab
  obtain ⟨v,a,b,c,hit⟩ := g h hh x hx lab
  exact align s a b c hit

end Classification.Decimal.PairCycle.Sort

namespace Classification.Decimal.PairCycle.Sort

set_option maxHeartbeats 2400000 in
theorem locBound {h t : Nat} {y : Int} (hh : 96 ≤ h) (hi : t < 10^h)
    (lb : -((10^h:Nat):Int) ≤ y) (ub : y < ((10^h:Nat):Int)) :
    12*10^(h+h) ≤ loc h t y ∧ loc h t y < 10^(h+h+2) := by
  have size : 300*h+600 < 10^h := Reverse.growth D _ (by omega)
  have room := Nat.mul_le_mul_right (10^h) hi
  rw [Nat.succ_mul,← Nat.pow_add] at room
  unfold loc
  rw [Nat.pow_add 10 (h+h) 2]
  omega

def Phase (t : Nat) (y : Int) :=
  (y-(t:Int)+3)%9 = if t%2 = 0 then (3:Int) else 6

set_option maxHeartbeats 2400000 in
theorem tickPhase {K e t : Nat} {y : Int} (balance : K%9+1 = e ∨ K%9+1 = e+9)
    (pos : 0 < t) (g : Phase t y) : Phase (t-1) (tick K e t y) := by
  unfold Phase at g ⊢
  rw [tick]
  split
  · have := residue y.toNat
    have := residue (t-1)
    split at g <;> split <;> omega
  have := residue (-1-y).toNat
  have := residue (t-1+e)
  split at g <;> split <;> omega

set_option maxHeartbeats 2400000 in
theorem stampFinal {h t : Nat} {y : Int} (hh : 96 ≤ h) (hi : t < 10^h)
    (neg : y < 0) (g : Phase t y) :
    Stamp 3 0 1 (10^h-1-t) (-1-y).toNat := by
  have even : 2 ∣ 10^h :=
    Nat.dvd_trans (by decide : 2 ∣ 10^1) (Nat.pow_dvd_pow 10 (by omega))
  have := power h
  refine ⟨.inl rfl,?_⟩
  unfold Phase at g
  unfold Envelope.phase
  split at g <;> split <;> omega

end Classification.Decimal.PairCycle.Sort

namespace Classification.Decimal.PairCycle.Sort
open Envelope (Track)

def finish (K e : Nat) : Nat → Int → Int
  | 0,y => y
  | t+1,y => finish K e t (tick K e (t+1) y)

structure Stable (h : Nat) (f : Nat → Nat) (t : Nat) (y : Int) : Prop where
  time : t < 10^h
  phase : Phase t y
  top : y ≤ (f t:Int)
  below : y < 0 → ∃ i x, x ≤ floor h ∧ Stamp 3 0 1 i x ∧
    Track 0 1 i x (10^h-1-t) (-1-y).toNat

variable {h t u : Nat} {y z : Int} {f : Nat → Nat}

set_option maxHeartbeats 2400000 in
theorem Stable.band (s : Scale h f) (g : Stable h f t y) :
    -((10^(h/5):Nat):Int) ≤ y ∧ y ≤ ((11*h:Nat):Int) := by
  have := s.big
  have := s.high t
  have := g.top
  have size := ample s
  by_cases neg : y < 0
  · obtain ⟨i,x,hx,tag,path⟩ := g.below neg
    have lim : (-1-y).toNat ≤ peak h :=
      (longFloor (by omega : 3 ≤ h/10) (by omega : 2*(h/10)+10 ≤ h)
        (.inl rfl) (by omega : 10^h-1-t ≤ 10^h) hx tag path).1
    omega
  omega

set_option maxHeartbeats 2400000 in
theorem Stable.fit (s : Scale h f) (g : Stable h f t y) :
    -((10^h:Nat):Int) ≤ y ∧ y < ((10^h:Nat):Int) := by
  have := g.band s
  have := ample s
  omega

set_option maxHeartbeats 2400000 in
theorem startStable (s : Scale h f) (g : State h f 0 3 (10^h) z) (small : z.toNat ≤ floor h) :
    Stable h f (10^h-1) (-1-z) := by
  have top := g.endFloor rfl
  have := s.low (10^h-1)
  have pos : 0 < 10^h := D.pow_pos _
  have tag := g.tag.2
  have even : 2 ∣ 10^h := Nat.dvd_trans (by decide : 2 ∣ 10^1)
    (Nat.pow_dvd_pow 10 (by have := s.big;omega))
  have ph : Phase (10^h-1) (-1-z) := by
    have := power h
    unfold Phase
    rw [if_pos (by omega : 10^h%2 = 0)] at tag
    rw [if_neg (by omega : ¬(10^h-1)%2 = 0)]
    omega
  refine ⟨by omega,ph,by omega,?_⟩
  intro neg
  exact ⟨_,_,by omega,stampFinal s.big (by omega) neg ph,.start⟩

set_option maxHeartbeats 2400000 in
theorem Stable.step (s : Scale h f) (g : Stable h f (t+1) y) :
    Stable h f t (tick (9*h) 1 (t+1) y) := by
  let z := tick (9*h) 1 (t+1) y
  have hi := g.time
  have ph : Phase t z := tickPhase (K:=9*h) (e:=1) (t:=t+1) (by omega) (by omega) g.phase
  have lo := s.low t
  have dig : D.s t ≤ 9*h := D.lowDigits _ _ (by change t < 10^h;omega)
  by_cases pos : 0 ≤ y
  · have eq : z = y+D.s y.toNat+1-D.s t := by
      unfold z;rw [tick,if_pos pos,Nat.add_sub_cancel]
    have := g.top
    have := s.next t y.toNat (by omega)
    refine ⟨by omega,ph,by change z ≤ _;omega,?_⟩
    intro neg
    have := ample s
    change z < 0 at neg
    exact ⟨_,_,by omega,stampFinal s.big (by omega) neg ph,.start⟩
  have eq : z = y+(9*h:Nat)+1-D.s (-1-y).toNat-D.s (t+1) := by
    unfold z;rw [tick,if_neg pos,Nat.add_sub_cancel]
  refine ⟨by omega,ph,by change z ≤ _;omega,?_⟩
  intro neg
  change z < 0 at neg
  obtain ⟨i,x,hx,tag,path⟩ := g.below (by omega)
  have clock : D.s (10^h-1-(t+1))+D.s (t+1) = 9*h := D.complement _ _ hi
  refine ⟨i,x,hx,tag,?_⟩
  rw [show 10^h-1-t = 10^h-1-(t+1)+1 by omega]
  change Track 0 1 i x _ (-1-z).toNat
  apply Track.step path (by omega)
  have prev := (tag.last path).2
  have next := (stampFinal s.big (by omega) neg ph).2
  rw [show 10^h-1-t = 10^h-1-(t+1)+1 by omega] at next
  rw [prev,next]
  split <;> split <;> omega

end Classification.Decimal.PairCycle.Sort

namespace Classification.Decimal.PairCycle.Sort

def U (K : Nat) := 10^(K/18)
def W (K : Nat) := 10^(K/45)

def Sync (K e : Nat) := ∃ z, ∀ y : Int, -(W K:Int) ≤ y → y ≤ (W K:Int) →
    Phase (U K) y → finish K e (U K) y = z

def Cofinal := ∀ L, ∃ h ≥ L, Sync (9*h) 1

variable {h t u x : Nat} {y z : Int} {f : Nat → Nat}

set_option maxHeartbeats 2400000 in
theorem Stable.run (s : Scale h f) (g : Stable h f t y) (lim : u ≤ t) :
    ∃ v, Stable h f u v ∧ D.Reaches (10^h-9*h-2) (loc h t y) (loc h u v) ∧
      finish (9*h) 1 t y = finish (9*h) 1 u v := by
  induction t generalizing y with
  | zero =>
    rw [show u = 0 by omega]
    exact ⟨y,g,D.reachRefl _ _,rfl⟩
  | succ t ih =>
    by_cases e : u = t+1
    · subst u;exact ⟨y,g,D.reachRefl _ _,rfl⟩
    obtain ⟨a,b⟩ := g.fit s
    have step := tickStep s.big (by omega : 0 < t+1) g.time a b
    rw [Nat.add_sub_cancel] at step
    obtain ⟨v,hv,q,last⟩ := ih (g.step s) (by omega)
    exact ⟨v,hv,D.reachTrans ⟨1,step⟩ q,last⟩

set_option maxHeartbeats 2400000 in
theorem commonClock : ∃ L, ∀ h ≥ L, ∀ f, Scale h f → ∀ x ≤ 9*10^(h+h),
    ((x+(10^h-9*h-2))%9 = 3 ∨ (x+(10^h-9*h-2))%9 = 6) →
    ∃ y, Stable h f (U (9*h)) y ∧ -(W (9*h):Int) ≤ y ∧ y ≤ (W (9*h):Int) ∧
      D.Reaches (10^h-9*h-2) x (loc h (U (9*h)) y) := by
  obtain ⟨L,g⟩ := sorted
  refine ⟨L,?_⟩
  intro h hh f s x hx label
  obtain ⟨w,a,b,r⟩ := g h hh f s x hx label
  have lt : U (9*h) < 10^h := D.powStrict (by have := s.big;omega : 9*h/18 < h)
  obtain ⟨y,t,q,_⟩ := (startStable s a b).run s (by omega : U (9*h) ≤ 10^h-1)
  have := t.band s
  have := ample s
  have eq : W (9*h) = 10^(h/5) := by rw [W,show 9*h/45 = h/5 by omega]
  exact ⟨y,t,by rw [eq];omega,by rw [eq];omega,D.reachTrans r q⟩

set_option maxHeartbeats 2400000 in
theorem meetings (law : Cofinal) : ∀ L, ∃ h ≥ L, LocalMeeting h := by
  obtain ⟨T,g⟩ := commonClock
  obtain ⟨S,e⟩ := scales
  intro L
  obtain ⟨h,hh,z,test⟩ := law (L+S+T)
  obtain ⟨f,s⟩ := e h (by omega)
  have reach (x : Nat) (hx : x ≤ 9*10^(h+h))
      (lab : (x+(10^h-9*h-2))%9 = 3 ∨ (x+(10^h-9*h-2))%9 = 6) :
      Stable h f 0 z ∧ D.Reaches (10^h-9*h-2) x (loc h 0 z) := by
    obtain ⟨y,a,lo,hi,p⟩ := g h (by omega) f s x hx lab
    have goal := test y lo hi a.phase
    obtain ⟨v,b,q,last⟩ := a.run s (Nat.zero_le _)
    rw [finish] at last
    rw [← goal,last]
    exact ⟨b,D.reachTrans p q⟩
  have size : 300*h+600 < 10^h := Reverse.growth D _ (by have := s.big;omega)
  have big : 10^h ≤ 10^(h+h) := D.pow_mono (Nat.le_add_right _ _)
  have start := (reach 4 (by omega) (by have := power h;omega)).1
  have fit := start.fit s
  exact ⟨h,by omega,loc h 0 z,(locBound s.big start.time fit.1 fit.2).2,fun x a b => (reach x a b).2⟩

set_option maxHeartbeats 2400000 in
theorem pair (law : Cofinal) (e : Nat) : OneLabel 10 e 9 decLabel 3 :=
  outer (meetings law) e

end Classification.Decimal.PairCycle.Sort

namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort

def size (K : Nat) := 10^(K/36)

variable {K e i : Nat} {y : Int}

set_option maxHeartbeats 2400000 in
private theorem room (big : 9998 ≤ K) : K+1 ≤ W K ∧ W K < size K ∧ size K < U K := by
  have grow : 300*(K/45)+600 < 10^(K/45) := Reverse.growth D _ (by omega)
  exact ⟨by unfold W;omega,D.powStrict (by omega : K/45 < K/36),
    D.powStrict (by omega : K/36 < K/18)⟩

private def Band (K i : Nat) (y : Int) :=
  (-(K:Int) ≤ 2*y ∨ (i:Int)-(W K:Int) ≤ y) ∧
  (y ≤ (K:Int)+1 ∨ y+i ≤ (W K:Int))

set_option maxHeartbeats 2400000 in
private theorem bandStep (big : 9998 ≤ K) (small : e ≤ 1)
    (hi : i < size K) (b : Band K i y) :
    Band K (i+1) (tick K e (U K-i) y) := by
  obtain ⟨enough,_,more⟩ := room big
  have iy : i < U K := by omega
  have bound (v : Nat) (le : v ≤ W K) : D.s v ≤ 9*(K/45) :=
    D.lowInclusive (u:=K/45) (by omega) le
  have clk : D.s (U K-i-1) ≤ 9*(K/18) :=
    D.lowInclusive (u:=K/18) (by omega) (by change _ ≤ U K;omega)
  have negClk : D.s (U K-i-1+e) ≤ 9*(K/18) :=
    D.lowInclusive (u:=K/18) (by omega) (by change _ ≤ U K;omega)
  have add : D.s (U K-i-1)+D.s i = 9*(K/18) := by
    rw [show U K-i-1 = U K-1-i by omega]
    exact D.complement (K/18) _ iy
  have short : D.s i ≤ 9*(K/36) := D.lowDigits (K/36) _ hi
  unfold Band at b ⊢
  rw [tick]
  split
  · have := bound y.toNat (by omega)
    omega
  have := bound (-1-y).toNat (by omega)
  omega

set_option maxHeartbeats 2400000 in
theorem bulk {K e : Nat} {y : Int} (big : 9998 ≤ K) (small : e ≤ 1)
    (balance : K%9+1 = e ∨ K%9+1 = e+9) (lo : -(W K:Int) ≤ y) (hi : y ≤ (W K:Int))
    (ph : Phase (U K) y) :
    ∃ z : Int, -(K:Int) ≤ 2*z ∧ z ≤ (K:Int)+1 ∧ Phase (U K-size K) z ∧
      finish K e (U K) y = finish K e (U K-size K) z := by
  obtain ⟨_,wide,more⟩ := room big
  have go (i : Nat) (limit : i ≤ size K) :
      ∃ z, Band K i z ∧ Phase (U K-i) z ∧ finish K e (U K) y = finish K e (U K-i) z := by
    induction i with
    | zero => exact ⟨y,by unfold Band;omega,ph,rfl⟩
    | succ i ih =>
      obtain ⟨z,b,g,eq⟩ := ih (by omega)
      have pos : 0 < U K-i := by omega
      refine ⟨_,bandStep big small limit b,?_,?_⟩
      · rw [show U K-i.succ = U K-i-1 by omega]
        exact tickPhase balance pos g
      rw [eq,show U K-i = (U K-i.succ)+1 by omega,finish]
  obtain ⟨z,b,g,eq⟩ := go (size K) (Nat.le_refl _)
  unfold Band at b
  exact ⟨z,by omega,by omega,g,eq⟩

end Classification.Decimal.PairCycle.Sync

namespace Classification.Decimal.PairCycle.Sync

open Ascend (fullRow)

def roof (x : Nat) :=
  max (x+dig x) (max (fullRow (x/10-1)) (max (fullRow (x/10-2)) (max (fullRow (x/10-3)) (fullRow (x/10-4)))))

set_option maxHeartbeats 2400000 in
theorem roofBound {x v : Nat} (le : x ≤ v) (lim : v < 20000) : x+D.s x ≤ roof v := by
  have h : D.s x = D.s (x/10)+x%10 := D.s_div _
  have k : D.s v = D.s (v/10)+v%10 := D.s_div _
  have full : x+D.s x ≤ fullRow (x/10) := by
    unfold fullRow
    rw [← digEq (x/10) (by omega)]
    omega
  have g : D.s x ≤ 37 := by
    have e : D.s x = D.s (x/10000)+D.s (x%10000) := D.splitDigit x 4
    rw [D.small (x/10000) (by change _ < 10;omega)] at e
    have : D.s (x%10000) ≤ 36 := D.lowDigits 4 _ (by change _ < 10000;omega)
    omega
  unfold roof
  rw [← digEq v (by omega)]
  by_cases small : x+D.s x ≤ v+D.s v
  · exact Nat.le_trans small (Nat.le_max_left _ _)
  have sep : x/10 = v/10-1 ∨ x/10 = v/10-2 ∨ x/10 = v/10-3 ∨ x/10 = v/10-4 := by
    by_cases eq : x/10 = v/10
    · rw [eq] at h;omega
    omega
  rcases sep with e|e|e|e <;> rw [e] at full <;> omega

private def test (H V L : Nat) : Nat → Nat → Bool
  | 0,y => decide (y ≤ V)
  | i+1,y => decide (y ≤ V) && test H V L i (max H (roof y+L-dig i))

variable {H V L N y : Nat}

set_option maxHeartbeats 2400000 in
private theorem revSound (small : V < 20000) (floor : H ≤ y) (len : N ≤ 10000)
    (check : test H V L N y = true) :
    ∃ f : Nat → Nat, f N = y ∧ (∀ i ≤ N, H ≤ f i ∧ f i ≤ V) ∧
      ∀ i < N, ∀ x ≤ f (i+1), x+D.s x+L ≤ f i+D.s i := by
  induction N generalizing y with
  | zero =>
    rw [test] at check
    exact ⟨fun _ => y,rfl,fun _ _ => ⟨floor,of_decide_eq_true check⟩,by intro;omega⟩
  | succ j ih =>
    rw [test,Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨f,e,h,g⟩ := ih (Nat.le_max_left _ _) (by omega) check.2
    let F := fun i => if i ≤ j then f i else y
    refine ⟨F,by unfold F;rw [if_neg (by omega)],?_,?_⟩
    · intro i _
      unfold F;split
      next l => exact h i l
      exact ⟨floor,check.1⟩
    intro i hi x hx
    rw [show F i = f i by unfold F;rw [if_pos (by omega)]]
    by_cases eq : i = j
    · subst i
      rw [show F (j+1) = y by unfold F;rw [if_neg (by omega)]] at hx
      have := roofBound hx (by omega)
      rw [digEq j (by omega)]
      omega
    rw [show F (i+1) = f (i+1) by unfold F;rw [if_pos (by omega)]] at hx
    exact g i (by omega) x hx

set_option maxHeartbeats 2400000 in
private theorem cyclic (small : V < 20000) (floor : H ≤ V)
    (check : test H V L 10000 V = true) : D.Rev (L:Int) H V false := by
  obtain ⟨f,e,h,g⟩ := revSound small floor (Nat.le_refl _) check
  intro c hc
  refine ⟨fun i => f (i%10000),?_⟩
  intro i
  have li : i%10000 < 10000 := by omega
  refine ⟨(h _ (Nat.le_of_lt li)).1,(h _ (Nat.le_of_lt li)).2,?_⟩
  intro x hx _
  have upper : x ≤ f (i%10000+1) := by
    by_cases last : i%10000+1 = 10000
    · rw [last,e];exact Nat.le_trans hx (h ((i+1)%10000) (by omega)).2
    rw [show i%10000+1 = (i+1)%10000 by omega];exact hx
  have t := g _ li x upper
  have digitEq : D.s i = D.s (i/10000)+D.s (i%10000) := D.splitDigit i 4
  change ((x+D.s x:Nat):Int)+c ≤ (f (i%10000):Int)+D.s i
  omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem seedRev : D.Rev 1 10100 13526 false :=
  cyclic (L:=1) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 2400000 in
theorem initialRev : D.Rev 1 10100 (10^5) false :=
  D.revMono seedRev (by decide) (by decide) (by decide)

end Classification.Decimal.PairCycle.Sync

namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort

set_option maxHeartbeats 2400000 in
theorem initialWindow {K e H V t : Nat} {y : Int}
    (big : 9998 ≤ K) (small : e ≤ 1) (balance : K%9+1 = e ∨ K%9+1 = e+9)
    (rev : D.Rev 1 H V false) (floor : K+1 ≤ H) (time : t ≤ U K-size K)
    (lo : -(W K:Int) ≤ y) (hi : y ≤ (W K:Int)) (ph : Phase (U K) y) :
    ∃ z : Int, -(K:Int) ≤ 2*z ∧ z ≤ (V:Int) ∧ Phase t z ∧
      finish K e (U K) y = finish K e t z := by
  obtain ⟨z,l,u,p,f⟩ := bulk big small balance lo hi ph
  obtain ⟨g,b⟩ := rev 1 (by decide)
  have go (n : Nat) (x : Int) (lim : n ≤ U K) (stop : t ≤ n)
      (low : -(K:Int) ≤ 2*x) (top : x ≤ (g n:Int)) (tag : Phase n x) :
      ∃ w : Int, -(K:Int) ≤ 2*w ∧ w ≤ (V:Int) ∧ Phase t w ∧ finish K e n x = finish K e t w := by
    induction n generalizing x with
    | zero =>
      have := (b 0).2.1
      rw [show t = 0 by omega]
      exact ⟨x,low,by omega,tag,rfl⟩
    | succ n ih =>
      by_cases last : t = n+1
      · have := (b (n+1)).2.1
        rw [last]
        exact ⟨x,low,by omega,tag,rfl⟩
      have bound (i : Nat) (h : i ≤ U K) : D.s i ≤ 9*(K/18) :=
        D.lowInclusive (u:=K/18) (by omega) h
      have next : Phase n (tick K e (n+1) x) := tickPhase balance (by omega) tag
      rw [finish]
      apply ih _ (by omega) (by omega) _ _ next
      · rw [tick,Nat.add_sub_cancel]
        split
        · have := bound n (by omega)
          omega
        have := bound (n+e) (by omega)
        have := Speed.shortDigits (by omega : 64 ≤ K/18)
          (by omega : (-1-x).toNat ≤ 81*(K/18))
        omega
      rw [tick,Nat.add_sub_cancel]
      split
      · have := (b n).2.2 x.toNat (by omega) (by intro;contradiction)
        unfold ZeroCycle.Short.Radix.F at this
        omega
      have := (b n).1
      omega
  rw [f]
  have := (b (U K-size K)).1
  exact go _ _ (Nat.sub_le _ _) time l (by omega) p

set_option maxHeartbeats 2400000 in
private theorem largeTime {K : Nat} (big : 9998 ≤ K) : 10950 ≤ U K-size K := by
  have a : 10^5 ≤ size K := D.pow_mono (by omega : 5 ≤ K/36)
  have b : 2*size K < U K := D.double (by omega : K/36 < K/18)
  omega

set_option maxHeartbeats 2400000 in
theorem seedInput {y : Int} (lo : -(W 9998:Int) ≤ y) (hi : y ≤ (W 9998:Int))
    (ph : Phase (U 9998) y) :
    ∃ z : Int, -4999 ≤ z ∧ z ≤ 13526 ∧ Phase 10950 z ∧
      finish 9998 0 (U 9998) y = finish 9998 0 10950 z := by
  obtain ⟨z,l,u,tag,f⟩ := initialWindow (e:=0) (by decide : 9998 ≤ 9998) (by decide)
    (by decide) seedRev (by decide) (largeTime (by decide)) lo hi ph
  exact ⟨z,by omega,u,tag,f⟩

end Classification.Decimal.PairCycle.Sync

/- 从一个有限的同步计算出发，由 replay 和 tower 将同步性质推到任意大尺度。 -/

namespace Classification.Decimal.PairCycle.Sync

def code (j r : Nat) :=
  if r = 0 ∨ 50000 ≤ r then 0
  else if 5000 ≤ r then r+dig (r-5000)+1-dig j
  else r+9999-dig (4999-r)-dig j

def collect (j prev : Nat) : List Nat → List Nat
  | [] => [prev]
  | r::xs =>
    let v := code j r
    if prev = v then collect j v xs else prev::collect j v xs

def image (j : Nat) : List Nat → List Nat
  | [] => []
  | r::xs => collect j (code j r) xs

def run : Nat → Nat → List Nat → List Nat
  | 0,_,xs => xs
  | n+1,t,xs => run n (t-1) (image (t-1) xs)

def starts := (List.range 2059).map fun r => 2+9*r

set_option maxHeartbeats 2400000 in
theorem runAdd (m n t : Nat) (xs : List Nat) :
    run (m+n) t xs = run n (t-m) (run m t xs) := by
  induction m generalizing t xs with
  | zero => rw [Nat.zero_add,Nat.sub_zero,run]
  | succ m ih =>
    rw [Nat.succ_add,run,ih,show run (m+1) t xs = run m (t-1) (image (t-1) xs) by rw [run],show t-1-m = t-(m+1) by omega]

end Classification.Decimal.PairCycle.Sync

namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort (tick finish Phase)

set_option maxHeartbeats 2400000 in
private theorem collectMem {v j a : Nat} {xs : List Nat}
    (h : v = a ∨ ∃ r∈xs, v = code j r) : v∈collect j a xs := by
  induction xs generalizing a with
  | nil => simpa [collect] using h
  | cons r xs ih =>
    have step : v = a ∨ v = code j r ∨ ∃ b∈xs, v = code j b := by
      rcases h with e|⟨b,q,e⟩
      · exact .inl e
      rw [List.mem_cons] at q
      rcases q with rfl|q
      · exact .inr (.inl e)
      exact .inr (.inr ⟨b,q,e⟩)
    rw [collect]
    split
    next eq =>
      rw [eq] at step
      exact ih (step.elim Or.inl id)
    rw [List.mem_cons]
    exact step.imp_right ih

set_option maxHeartbeats 2400000 in
private theorem imageMem {r j : Nat} {xs : List Nat} (h : r∈xs) :
    code j r ∈ image j xs := by
  cases xs with
  | nil => contradiction
  | cons a xs =>
    rw [image]
    apply collectMem
    rw [List.mem_cons] at h
    rcases h with rfl|h
    · exact .inl rfl
    exact .inr ⟨_,h,rfl⟩

set_option maxHeartbeats 2400000 in
private theorem codeStep {j r : Nat} {y : Int} (small : j < 100000)
    (enc : r = 0 ∨ (r:Int) = 5000+y) :
    code j r = 0 ∨ (code j r:Int) = 5000+tick 9998 0 (j+1) y := by
  unfold code
  split
  · exact .inl rfl
  next ok =>
    have e := enc.resolve_left (by omega)
    rw [tick,Nat.add_sub_cancel,Nat.add_zero j,digEq j small]
    by_cases pos : 5000 ≤ r
    · rw [if_pos pos,if_pos (by omega : 0 ≤ y),
        show y.toNat = r-5000 by omega,digEq _ (by omega)]
      omega
    rw [if_neg pos,if_neg (by omega : ¬0 ≤ y),
      show (-1-y).toNat = 4999-r by omega,digEq _ (by omega)]
    omega

set_option maxHeartbeats 2400000 in
private theorem follow {n t r : Nat} {y : Int} {xs : List Nat}
    (test : run n t xs=[14993]) (room : n ≤ t) (time : t ≤ 100000)
    (mem : r∈xs) (enc : r = 0 ∨ (r:Int) = 5000+y) :
    finish 9998 0 t y = finish 9998 0 (t-n) 9993 := by
  induction n generalizing t r y xs with
  | zero =>
    rw [run] at test
    rw [test,List.mem_singleton] at mem
    rw [Nat.sub_zero,show y = 9993 by omega]
  | succ n ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [run,Nat.add_sub_cancel] at test
      rw [finish,Nat.succ_sub_succ_eq_sub]
      exact ih test (by omega) (by omega)
        (imageMem mem) (codeStep (by omega) enc)

set_option maxHeartbeats 2400000 in
theorem seedSound (test : run 4101 10950 starts=[14993]) {y : Int} (lo : -4999 ≤ y)
    (hi : y ≤ 13526) (g : Phase 10950 y) :
    finish 9998 0 10950 y = finish 9998 0 6849 9993 := by
  let r := (5000+y).toNat
  change (y-10950+3)%9 = 3 at g
  have mem : r∈starts := by
    rw [starts,List.mem_map]
    refine ⟨r/9,List.mem_range.mpr ?_,?_⟩ <;> unfold r <;> omega
  have enc : (r : Int) = 5000+y := Int.toNat_of_nonneg (by omega)
  have finalRow := follow (n:=4101) (t:=10950) (xs:=starts) (r:=r) (y:=y)
    test (by decide) (by decide) mem (.inr enc)
  rw [show (10950 : Nat)-4101 = 6849 by decide] at finalRow
  exact finalRow

end Classification.Decimal.PairCycle.Sync

namespace Classification.Decimal.PairCycle.Sync

def row10944 : List Nat := [
  9968,9977,9995,10004,10013,10004,10013,10022,10031,10049,10067,10094,10103,10112,10121,10139,
  10157,10184,10193,10202,10211,10220,10247,10274,10283,10301,10310,10337,10364,10373,10391,10400,
  10427,10454,10463,10481,10490,10499,10517,10544,10553,10571,10580,10598,10607,10634,10643,10661,
  10670,10688,10697,10706,10724,10733,10751,10760,10778,10787,10796,10814,10823,10841,10850,10868,
  10877,10895,10913,10931,10940,10958,10967,10985,10967,10985,11012,11003,11012,11021,11039,11057,
  11084,11093,11102,11111,11120,11147,11174,11183,11201,11210,11237,11264,11273,11291,11300,11327,
  11354,11363,11381,11390,11399,11417,11444,11453,11471,11480,11498,11507,11534,11543,11561,11570,
  11588,11597,11606,11624,11633,11651,11660,11678,11687,11696,11714,11723,11741,11750,11768,11777,
  11795,11813,11831,11840,11858,11867,11885,11903,11912,11921,11930,11948,11957,11975,11993,11975,
  12002,12011,12002,12011,12002,12011,12020,12047,12074,12083,12101,12110,12137,12164,12173,12191,
  12200,12227,12254,12263,12281,12290,12299,12317,12344,12353,12371,12380,12398,12407,12434,12443,
  12461,12470,12488,12497,12506,12524,12533,12551,12560,12578,12587,12596,12614,12623,12641,12650,
  12668,12677,12695,12713,12731,12740,12758,12767,12785,12803,12812,12821,12830,12848,12857,12875,
  12893,12911,12920,12938,12947,12965,12983,12992,13010,13001,13010,13001,13010,13001,13010,13037,
  13064,13073,13091,13100,13127,13154,13163,13181,13190,13199,13217,13244,13253,13271,13280,13298,
  13307,13334,13343,13361,13370,13388,13397,13406,13424,13433,13451,13460,13478,13487,13496,13514,
  13523,13541,13550,13568,13577,13595,13613,13631,13640,13658,13667,13685,13703,13712,13721,13730,
  13748,13757,13775,13793,13811,13820,13838,13847,13865,13883,13892,13910,13919,13928,13937,13955,
  13973,13982,14000,14009,14000,14009,14000,14009,14000,14009,14000,14027,14054,14063,14081,14090,
  14099,14117,14144,14153,14171,14180,14198,14207,14234,14243,14261,14270,14288,14297,14306,14324,
  14333,14351,14360,14378,14387,14396,14414,14423,14441,14450,14468,14477,14495,14513,14531,14540,
  14558,14567,14585,14603,14612,14621,14630,14648,14657,14675,14693,14711,14720,14738,14747,14765,
  14783,14792,14810,14819,14828,14837,14855,14873,14882,14909,14918,14927,14945,14963,14972,15008,
  14990,14999,15008,14999,15008,14990,14999,14981,14963,5009,5018,5027,5063,5072,5081,5099,
  5108,5117,5153,5162,5171,5180,5189,5198,5207,5243,5252,5261,5270,5288,5297,5333,
  5342,5351,5360,5369,5387,5423,5432,5441,5450,5459,5477,5486,5504,5513,5522,5531,
  5540,5549,5567,5594,5603,5612,5621,5630,5639,5657,5684,5693,5702,5711,5720,5729,
  5747,5774,5801,5810,5819,5837,5864,5891,5900,5909,5927,5954,5981,5990,5999,5990,
  5999,5990,5999,5990,5999,6008,6017,6053,6062,6071,6080,6089,6098,6107,6143,6152,
  6161,6170,6188,6197,6233,6242,6251,6260,6269,6287,6323,6332,6341,6350,6359,6377,
  6386,6404,6413,6422,6431,6440,6449,6467,6494,6503,6512,6521,6530,6539,6557,6584,
  6593,6602,6611,6620,6629,6647,6674,6701,6710,6719,6737,6764,6791,6800,6809,6827,
  6854,6881,6890,6899,6917,6944,6971,6980,6998,6989,6998,6989,6998,6989,6998,6989,
  6998,7007,7043,7052,7061,7070,7088,7097,7133,7142,7151,7160,7169,7187,7223,7232,
  7241,7250,7259,7277,7286,7304,7313,7322,7331,7340,7349,7367,7394,7403,7412,7421,
  7430,7439,7457,7484,7493,7502,7511,7520,7529,7547,7574,7601,7610,7619,7637,7664,
  7691,7700,7709,7727,7754,7781,7790,7799,7817,7844,7871,7880,7898,7907,7934,7961,
  7970,7988,7997,7988,7997,8033,8042,8051,8060,8069,8087,8123,8132,8141,8150,8159,
  8177,8186,8204,8213,8222,8231,8240,8249,8267,8294,8303,8312,8321,8330,8339,8357,
  8384,8393,8402,8411,8420,8429,8447,8474,8501,8510,8519,8537,8564,8591,8600,8609,
  8627,8654,8681,8690,8699,8717,8744,8771,8780,8798,8807,8834,8861,8870,8888,8897,
  8906,8924,8951,8960,8978,8987,9005,8987,9005,8987,9005,8987,9005,8987,9023,9032,
  9041,9050,9059,9077,9086,9104,9113,9122,9131,9140,9149,9167,9194,9203,9212,9221,
  9230,9239,9257,9284,9293,9302,9311,9320,9329,9347,9374,9401,9410,9419,9437,9464,
  9491,9500,9509,9527,9554,9581,9590,9599,9617,9644,9671,9680,9698,9707,9734,9761,
  9770,9788,9797,9806,9824,9851,9860,9878,9887,9896,9914,9941,9950,9968,9977,9995,
  10013,10004,10013,10004,10013,10022,10031,10040,10049,10067,10094,10103,10112,10121,10130,10139,
  10157,10184,10193,10202,10211,10220,10229,10247,10274,10301,10310,10319,10337,10364,10391,10400,
  10409,10427,10454,10481,10490,10499,10517,10544,10571,10580,10598,10607,10634,10661,10670,10688,
  10697,10706,10724,10751,10760,10778,10787,10796,10814,10841,10850,10868,10877,10895,10913,10931,
  10940,10958,10967,10985,11003,11012,11003,11012,11021,11030,11039,11057,11084,11093,11102,11111,
  11120,11129,11147,11174,11201,11210,11219,11237,11264,11291,11300,11309,11327,11354,11381,11390,
  11399,11417,11444,11471,11480,11498,11507,11534,11561,11570,11588,11597,11606,11624,11651,11660,
  11678,11687,11696,11714,11741,11750,11768,11777,11795,11813,11831,11840,11858,11867,11885,11903,
  11912,11921,11930,11948,11957,11975,11993,12002,12011,12002,12011,12002,12011,12020,12029,12047,
  12074,12101,12110,12119,12137,12164,12191,12200,12209,12227,12254,12281,12290,12299,12317,12344,
  12371,12380,12398,12407,12434,12461,12470,12488,12497,12506,12524,12551,12560,12578,12587,12596,
  12614,12641,12650,12668,12677,12695,12713,12731,12740,12758,12767,12785,12803,12812,12821,12830,
  12848,12857,12875,12893,12902,12911,12920,12938,12947,12965,12983,12992,13010,13001,13010,13001,
  13010,13019,13037,13064,13091,13100,13109,13127,13154,13181,13190,13199,13217,13244,13271,13280,
  13298,13307,13334,13361,13370,13388,13397,13406,13424,13451,13460,13478,13487,13496,13514,13541,
  13550,13568,13577,13595,13613,13631,13640,13658,13667,13685,13703,13712,13721,13730,13748,13757,
  13775,13793,13802,13811,13820,13838,13847,13865,13883,13892,13910,13919,13928,13937,13955,13973,
  13982,14000,14009,14000,14009,14000,14009,14000,14009,14027,14054,14081,14090,14099,14117,14144,
  14171,14180,14198,14207,14234,14261,14270,14288,14297,14306,14324,14351,14360,14378,14387,14396,
  14414,14441,14450,14468,14477,14495,14513,14531,14540,14558,14567,14585,14603,14612,14621,14630,
  14648,14657,14675,14693,14702,14711,14720,14738,14747,14765,14783,14792,14810,14819,14828,14837,
  14855,14873,14882,14900,14909,14918,14927,14945,14963,14972,14990,15008,14990,15008,14999,15008,
  14990,14999,15008,14990,14999,15008,14990,14999,15008,15017,15053,15062,15071,15080,15089,15098,
  15107,15143,15152,15161,15170,15188,15197,15233,15242,15251,15260,15269,15287,15323,15332,15341,
  15350,15359,15377,15386,15404,15413,15422,15431,15440,15449,15467,15494,15503,15512,15521,15530,
  15539,15557,15584,15593,15602,15611,15620,15629,15647,15674,15701,15710,15719,15737,15764,15791,
  15800,15809,15827,15854,15881,15890,15899,15917,15944,15971,15980,15998,15989,15998,15989,15998,
  15989,15998,15989,15998,16007,16043,16052,16061,16070,16088,16097,16133,16142,16151,16160,16169,
  16187,16223,16232,16241,16250,16259,16277,16286,16304,16313,16322,16331,16340,16349,16367,16394,
  16403,16412,16421,16430,16439,16457,16484,16493,16502,16511,16520,16529,16547,16574,16601,16610,
  16619,16637,16664,16691,16700,16709,16727,16754,16781,16790,16799,16817,16844,16871,16880,16898,
  16907,16934,16961,16970,16988,16997,16988,16997,17033,17042,17051,17060,17069,17087,17123,17132,
  17141,17150,17159,17177,17186,17204,17213,17222,17231,17240,17249,17267,17294,17303,17312,17321,
  17330,17339,17357,17384,17393,17402,17411,17420,17429,17447,17474,17501,17510,17519,17537,17564,
  17591,17600,17609,17627,17654,17681,17690,17699,17717,17744,17771,17780,17798,17807,17834,17861,
  17870,17888,17897,17906,17924,17951,17960,17978,17987,18005,17987,18005,17987,18005,17987,18005,
  17987,18023,18032,18041,18050,18059,18077,18086,18104,18113,18122,18131,18140,18149,18167,18194,
  18203,18212,18221,18230,18239,18257,18284,18293,18302,18311,18320,18329,18347,18374,18401,18410,
  18419,18437,18464,18491,18500]

def row10930 : List Nat := [
  10008,9999,10071,10098,10161,10206,10251,10314,10341,10413,10431,10512,10521,10602,10620,10692,
  10710,10728,10782,10809,10827,10863,10872,10908,10935,10953,10962,10998,11007,11061,11106,11151,
  11214,11241,11313,11331,11412,11421,11502,11520,11592,11610,11628,11682,11709,11727,11763,11772,
  11808,11835,11853,11862,11898,11925,11943,11952,11988,11997,12024,12006,12051,12114,12141,12213,
  12231,12312,12321,12402,12420,12492,12510,12528,12582,12609,12627,12663,12672,12708,12735,12753,
  12762,12798,12825,12843,12852,12888,12906,12933,12942,12978,13005,13014,13041,13113,13131,13212,
  13221,13302,13320,13392,13410,13428,13482,13509,13527,13563,13572,13608,13635,13653,13662,13698,
  13725,13743,13752,13788,13806,13833,13842,13878,13905,13932,13977,14022,14031,14013,14031,14112,
  14121,14202,14220,14292,14310,14328,14382,14409,14427,14463,14472,14508,14535,14553,14562,14598,
  14625,14643,14652,14688,14706,14733,14742,14778,14805,14832,14877,14931,14958,14967,14985,15021,
  15003,15021,15003,15021,15003,15021,15003,15021,15003,15021,15003,15021,15012,5031,5040,5049,
  5067,5094,5139,5157,5193,5202,5247,5274,5301,5319,5364,5391,5400,5409,5481,5499,
  5571,5598,5661,5706,5751,5814,5841,5913,5931,6012,6039,6057,6093,6102,6147,6174,
  6201,6219,6264,6291,6300,6309,6381,6399,6471,6498,6561,6606,6651,6714,6741,6813,
  6831,6912,6921,7002,7011,7047,7074,7101,7119,7164,7191,7200,7209,7281,7299,7371,
  7398,7461,7506,7551,7614,7641,7713,7731,7812,7821,7902,7920,7992,8001,8019,8064,
  8091,8100,8109,8181,8199,8271,8298,8361,8406,8451,8514,8541,8613,8631,8712,8721,
  8802,8820,8892,8928,8982,9000,9009,9081,9099,9171,9198,9261,9306,9351,9414,9441,
  9513,9531,9612,9621,9702,9720,9792,9828,9882,9927,9963,9972,10008,9999,10071,10098,
  10161,10206,10251,10314,10341,10413,10431,10512,10521,10602,10620,10692,10728,10782,10827,10863,
  10872,10935,10953,10962,10998,11007,11061,11106,11151,11214,11241,11313,11331,11412,11421,11502,
  11520,11592,11628,11682,11727,11763,11772,11835,11853,11862,11898,11925,11943,11952,11988,11997,
  12024,12006,12051,12114,12141,12213,12231,12312,12321,12402,12420,12492,12528,12582,12627,12663,
  12672,12735,12753,12762,12798,12825,12843,12852,12888,12906,12933,12942,12978,13005,13014,13041,
  13113,13131,13212,13221,13302,13320,13392,13428,13482,13527,13563,13572,13635,13653,13662,13698,
  13725,13743,13752,13788,13806,13833,13842,13878,13905,13932,13977,14022,14031,14013,14031,14112,
  14121,14202,14220,14292,14328,14382,14427,14463,14472,14535,14553,14562,14598,14625,14643,14652,
  14688,14706,14733,14742,14778,14805,14832,14877,14931,14958,14967,14985,15021,15003,15021,15003,
  15021,15003,15021,15003,15021,15003,15021,15003,15039,15057,15093,15102,15147,15174,15201,15219,
  15264,15291,15300,15309,15381,15399,15471,15498,15561,15606,15651,15714,15741,15813,15831,15912,
  15921,16002,16011,16047,16074,16101,16119,16164,16191,16200,16209,16281,16299,16371,16398,16461,
  16506,16551,16614,16641,16713,16731,16812,16821,16902,16920,16992,17001,17019,17064,17091,17100,
  17109,17181,17199,17271,17298,17361,17406,17451,17514,17541,17613,17631,17712,17721,17802,17820,
  17892,17928,17982,18000,18009,18081,18099,18171,18198,18261,18306,18351,18414,18441,18513]

def row10900 : List Nat := [
  10014,10041,10113,10131,10221,10320,10428,10572,10743,10878,10932,10977,11022,11031,11013,11031,
  11121,11220,11328,11472,11643,11778,11832,11877,11931,11967,11985,12012,12021,12120,12228,12372,
  12543,12678,12732,12777,12831,12867,12885,12930,12975,13020,13038,13020,13038,13128,13272,13443,
  13578,13632,13677,13731,13767,13785,13830,13875,13947,14001,14010,14019,14028,14082,14028,14082,
  14172,14343,14478,14532,14577,14631,14667,14685,14730,14775,14847,14901,14910,14946,15000,15018,
  15009,15000,5064,5109,5181,5199,5271,5298,5361,5406,5451,5514,5541,5613,5631,5721,
  5820,5928,6000,6009,6081,6099,6171,6198,6261,6306,6351,6414,6441,6513,6531,6621,
  6720,6828,6972,7008,7071,7098,7161,7206,7251,7314,7341,7413,7431,7521,7620,7728,
  7872,8007,8061,8106,8151,8214,8241,8313,8331,8421,8520,8628,8772,8943,9006,9051,
  9114,9141,9213,9231,9321,9420,9528,9672,9843,9978,10014,10041,10113,10131,10221,10320,
  10428,10572,10743,10878,10932,10977,11031,11013,11031,11121,11220,11328,11472,11643,11778,11832,
  11877,11967,11985,12012,12021,12120,12228,12372,12543,12678,12732,12777,12867,12885,12930,12975,
  13020,13038,13020,13038,13128,13272,13443,13578,13632,13677,13767,13785,13830,13875,13947,14001,
  14010,14019,14028,14082,14028,14082,14172,14343,14478,14532,14577,14667,14685,14730,14775,14847,
  14901,14910,14946,15000,15018,15009,15081,15099,15171,15198,15261,15306,15351,15414,15441,15513,
  15531,15621,15720,15828,15972,16008,16071,16098,16161,16206,16251,16314,16341,16413,16431,16521,
  16620,16728,16872,17007,17061,17106,17151,17214,17241,17313,17331,17421,17520,17628,17772,17943,
  18006,18051,18114,18141,18213,18231,18321,18420,18528]

def row10800 : List Nat := [
  10031,10121,10328,10643,11012,11021,11228,11543,11930,12038,12128,12443,12830,13028,13082,13343,
  13730,14063,14072,14135,14243,14630,15017,14999,15017,5198,5414,5621,5828,5972,6008,6098,
  6314,6521,6728,7007,7214,7421,7628,7943,8006,8114,8321,8528,8843,9014,9221,9428,
  9743,10031,10121,10328,10643,11012,11021,11228,11543,11930,12038,12128,12443,12830,13028,13082,
  13343,13730,14063,14072,14135,14243,14630,15017,14999,15098,15314,15521,15728,16007,16214,16421,
  16628,16943,17006,17114,17321,17528,17843,18014,18221,18428]

def row10500 : List Nat := [
  10082,11135,12332,13646,13898,14798,15023,5528,6014,6428,7031,7328,8021,8228,9038,9128,
  10082,11135,12332,13646,13898,14798,15023,15428,16031,16328,17021,17228,18038,18128]

def row10000 : List Nat := [
  12525,14757,15243,15072,6135,7332,8898,10500,12525,14757,15243,16332,17898,19500]

def row8500 : List Nat := [
  9000,14031,15003,9000,14031,15003]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at10944 : run 6 10950 starts = row10944 := by
  decide +kernel

end Classification.Decimal.PairCycle.Sync

namespace Classification.Decimal.PairCycle.Sync

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at10930 : run 14 10944 row10944 = row10930 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at10900 : run 30 10930 row10930 = row10900 := by decide +kernel

end Classification.Decimal.PairCycle.Sync

namespace Classification.Decimal.PairCycle.Sync

def row10672 : List Nat := [
  10011,10164,11001,11064,11919,12000,12819,13098,13719,14214,14313,14619,15015,5088,5664,5997,
  6564,6987,7464,8004,8364,9012,9264,10011,10164,11001,11064,11919,12000,12819,13098,13719,
  14214,14313,14619,15015,15564,15987,16464,17004,17364,18012,18264]

def row10544 : List Nat := [
  10009,10027,10999,12106,13240,13411,14311,15004,5527,6004,6427,7012,7327,8002,8227,9001,
  9127,10009,10027,10999,12106,13240,13411,14311,15004,15427,16012,16327,17002,17227,18001,18127]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at10800 : run 100 10900 row10900 = row10800 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at10672 : run 128 10800 row10800 = row10672 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at10544 : run 128 10672 row10672 = row10544 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at10500 : run 44 10544 row10544 = row10500 := by decide +kernel

end Classification.Decimal.PairCycle.Sync

namespace Classification.Decimal.PairCycle.Sync

def row10372 : List Nat := [
  10098,11313,13014,14553,14697,15021,5364,6012,6264,7011,7164,8001,8064,9000,10098,11313,
  13014,14553,14697,15021,15264,16011,16164,17001,17064,18000]

def row10244 : List Nat := [
  10411,12112,14038,15019,5227,6001,6127,7009,7027,7999,9106,10411,12112,14038,15019,15127,
  16009,16027,16999,18106]

def row10116 : List Nat := [
  11309,13307,14999,5099,5999,7043,8195,9662,11309,13307,14999,16043,17195,18662]

def row9872 : List Nat := [
  11857,14350,14980,14899,5818,7717,9688,11857,14350,14980,16717,18688]

def row9744 : List Nat := [
  11531,13997,14996,14987,6437,8831,11531,13997,14996,15437,17831]

def row9616 : List Nat := [
  10989,14013,15003,5157,8271,10989,14013,15003,17271]

def row9488 : List Nat := [
  10933,13993,15001,7729,10933,13993,15001,16729]

def row9360 : List Nat := [
  11012,14000,14990,6998,11012,14000,14990,15998]

def row9232 : List Nat := [
  11001,14007,15015,6834,11001,14007,15015,15834]

def row9104 : List Nat := [
  10999,14050,15004,6607,10999,14050,15004,15607]

def row8976 : List Nat := [
  10871,13976,14939,5912,10871,13976,14939,14984]

def row8848 : List Nat := [
  10329,14001,14991,14910,10329,14001,14991]

def row8720 : List Nat := [
  9841,14008,14989,9841,14008,14989]

def row8592 : List Nat := [
  9461,13997,14996,9461,13997,14996]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at10372 : run 128 10500 row10500 = row10372 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at10244 : run 128 10372 row10372 = row10244 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at10116 : run 128 10244 row10244 = row10116 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at10000 : run 116 10116 row10116 = row10000 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at9872 : run 128 10000 row10000 = row9872 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at9744 : run 128 9872 row9872 = row9744 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at9616 : run 128 9744 row9744 = row9616 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at9488 : run 128 9616 row9616 = row9488 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at9360 : run 128 9488 row9488 = row9360 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at9232 : run 128 9360 row9360 = row9232 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at9104 : run 128 9232 row9232 = row9104 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at8976 : run 128 9104 row9104 = row8976 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at8848 : run 128 8976 row8976 = row8848 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at8720 : run 128 8848 row8848 = row8720 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at8592 : run 128 8720 row8720 = row8592 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at8500 : run 92 8592 row8592 = row8500 := by decide +kernel

end Classification.Decimal.PairCycle.Sync

namespace Classification.Decimal.PairCycle.Sync

def row8372 : List Nat := [
  8899,14011,14992,8899,14011,14992]

def row8244 : List Nat := [
  8987,14009,14999,8987,14009,14999]

def row8116 : List Nat := [
  9012,14043,14988,9012,14043,14988]

def row7988 : List Nat := [
  8911,14221,15004,8911,14221,15004]

def row7860 : List Nat := [
  8099,14012,15011,8099,14012,15011]

def row7732 : List Nat := [
  7701,14001,14991,7701,14001,14991]

def row7604 : List Nat := [
  7087,13999,14998,7087,13999,14998]

def row7476 : List Nat := [
  6671,13997,14996,6671,13997,14996]

def row7348 : List Nat := [
  6129,14013,15003,6129,14013,15003]

def row7220 : List Nat := [
  5920,14038,15010,5920,14038,15010]

def row7092 : List Nat := [
  5990,14306,14990,5990,14306,14990]

def row6964 : List Nat := [
  5628,14898,14997,5628,14898,14997]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at8372 : run 128 8500 row8500 = row8372 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at8244 : run 128 8372 row8372 = row8244 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at8116 : run 128 8244 row8244 = row8116 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at7988 : run 128 8116 row8116 = row7988 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at7860 : run 128 7988 row7988 = row7860 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at7732 : run 128 7860 row7860 = row7732 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at7604 : run 128 7732 row7732 = row7604 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at7476 : run 128 7604 row7604 = row7476 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at7348 : run 128 7476 row7476 = row7348 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at7220 : run 128 7348 row7348 = row7220 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at7092 : run 128 7220 row7220 = row7092 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at6964 : run 128 7092 row7092 = row6964 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem at6849 : run 115 6964 row6964=[14993] := by decide +kernel

end Classification.Decimal.PairCycle.Sync

namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort (finish)

set_option maxHeartbeats 2400000 in
theorem joinRun {m n t : Nat} {xs ys zs : List Nat} (a : run m t xs = ys)
    (b : run n (t-m) ys = zs) : run (m+n) t xs = zs := by
  rw [runAdd,a];exact b

set_option maxHeartbeats 2400000 in
theorem checked : run 4101 10950 starts=[14993] :=
  joinRun (m:=6) (n:=4095) (t:=10950) at10944
    (joinRun (m:=14) (n:=4081) (t:=10944) at10930
    (joinRun (m:=30) (n:=4051) (t:=10930) at10900
    (joinRun (m:=100) (n:=3951) (t:=10900) at10800
    (joinRun (m:=128) (n:=3823) (t:=10800) at10672
    (joinRun (m:=128) (n:=3695) (t:=10672) at10544
    (joinRun (m:=44) (n:=3651) (t:=10544) at10500
    (joinRun (m:=128) (n:=3523) (t:=10500) at10372
    (joinRun (m:=128) (n:=3395) (t:=10372) at10244
    (joinRun (m:=128) (n:=3267) (t:=10244) at10116
    (joinRun (m:=116) (n:=3151) (t:=10116) at10000
    (joinRun (m:=128) (n:=3023) (t:=10000) at9872
    (joinRun (m:=128) (n:=2895) (t:=9872) at9744
    (joinRun (m:=128) (n:=2767) (t:=9744) at9616
    (joinRun (m:=128) (n:=2639) (t:=9616) at9488
    (joinRun (m:=128) (n:=2511) (t:=9488) at9360
    (joinRun (m:=128) (n:=2383) (t:=9360) at9232
    (joinRun (m:=128) (n:=2255) (t:=9232) at9104
    (joinRun (m:=128) (n:=2127) (t:=9104) at8976
    (joinRun (m:=128) (n:=1999) (t:=8976) at8848
    (joinRun (m:=128) (n:=1871) (t:=8848) at8720
    (joinRun (m:=128) (n:=1743) (t:=8720) at8592
    (joinRun (m:=92) (n:=1651) (t:=8592) at8500
    (joinRun (m:=128) (n:=1523) (t:=8500) at8372
    (joinRun (m:=128) (n:=1395) (t:=8372) at8244
    (joinRun (m:=128) (n:=1267) (t:=8244) at8116
    (joinRun (m:=128) (n:=1139) (t:=8116) at7988
    (joinRun (m:=128) (n:=1011) (t:=7988) at7860
    (joinRun (m:=128) (n:=883) (t:=7860) at7732
    (joinRun (m:=128) (n:=755) (t:=7732) at7604
    (joinRun (m:=128) (n:=627) (t:=7604) at7476
    (joinRun (m:=128) (n:=499) (t:=7476) at7348
    (joinRun (m:=128) (n:=371) (t:=7348) at7220
    (joinRun (m:=128) (n:=243) (t:=7220) at7092
    (joinRun (m:=128) (n:=115) (t:=7092) at6964
    (at6849)))))))))))))))))))))))))))))))))))

set_option maxHeartbeats 2400000 in
theorem seed : PairCycle.Sort.Sync 9998 0 := by
  refine ⟨finish 9998 0 6849 9993,?_⟩
  intro y lo hi ph
  obtain ⟨z,l,u,g,e⟩ := seedInput lo hi ph
  exact e.trans (seedSound checked l u g)

end Classification.Decimal.PairCycle.Sync

namespace Classification.Decimal.PairCycle.Sync

def digitTotal : Nat → Nat
  | 0 => 0
  | i+1 => digitTotal i + D.s i

set_option maxHeartbeats 2400000 in
theorem digitTail (q r : Nat) (hr : r ≤ 10) :
    2*digitTotal (10*q+r)+r = 2*digitTotal (10*q)+r*(2*D.s q)+r*r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have e : D.s (10*q+r) = D.s q+r := D.digit q r hr
    have := ih (by omega)
    rw [← Nat.add_assoc (10*q) r 1,digitTotal,e,Nat.succ_mul r,Nat.succ_mul r,
      Nat.mul_succ r]
    omega

set_option maxHeartbeats 2400000 in
theorem digitDecade (q : Nat) :
    2*digitTotal (10*q) = 10*(2*digitTotal q)+90*q := by
  induction q with
  | zero => simp [digitTotal]
  | succ q ih =>
    have := digitTail q 10 (Nat.le_refl _)
    rw [Nat.mul_succ 10 q,Nat.mul_succ 90 q,show digitTotal (q+1) = digitTotal q+D.s q from rfl]
    omega

set_option maxHeartbeats 2400000 in
private theorem interpolate {u q r : Nat} (hr : r ≤ 10)
    (left : 2*digitTotal q ≤ 9*u*q)
    (right : 0 < r → 2*digitTotal (q+1) ≤ 9*u*(q+1)) :
    10*(2*digitTotal q)+r*(2*D.s q) ≤ 10*(9*u*q)+r*(9*u) := by
  by_cases zero : r = 0
  · rw [zero,Nat.zero_mul,Nat.zero_mul];omega
  have a := Nat.mul_le_mul_left (10-r) left
  have b := Nat.mul_le_mul_left r (right (by omega))
  have := Nat.mul_le_mul_right (9*u*q) hr
  rw [Nat.sub_mul,Nat.sub_mul] at a
  rw [digitTotal,Nat.mul_add 2,Nat.mul_succ (9*u),Nat.mul_add r,Nat.mul_add r] at b
  omega

set_option maxHeartbeats 2400000 in
theorem average {u t : Nat} (lt : t ≤ 10^u) : 2*digitTotal t ≤ 9*u*t := by
  induction u generalizing t with
  | zero =>
    rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl
    · exact Nat.le_refl _
    rw [digitTotal,digitTotal,D.s_zero]
  | succ u ih =>
    rw [Nat.pow_succ] at lt
    let q := t/10
    let r := t%10
    have eq : 10*q+r = t := Nat.div_add_mod t 10
    have rem : r ≤ 10 := by unfold r;omega
    have line := interpolate (q:=q) rem (ih (by omega)) (fun h => ih (by omega))
    have tail := digitTail q r rem
    rw [digitDecade] at tail
    have := Nat.mul_le_mul_right r rem
    rw [← eq,Nat.mul_succ 9,Nat.add_mul,Nat.mul_add (9*u),Nat.mul_left_comm (9*u) 10 q,
      Nat.mul_comm (9*u) r]
    omega

end Classification.Decimal.PairCycle.Sync

namespace Classification.Decimal.PairCycle.Sync

private def reset (C : Int) (u j t : Nat) :=
  if t ≤ 10^u then 10^u+digitTotal t-(9*(j:Int)-9*(u:Int)-C).toNat*t else 0

variable {C : Int} {u j t : Nat}

set_option maxHeartbeats 2400000 in
private theorem resetBound (h : 27*(u:Int)+2*C+2 ≤ 18*(j:Int)) (t : Nat) :
    reset C u j t ≤ 10^u-t := by
  unfold reset
  split
  next ht =>
    have a := average ht
    have rate : 9*u+2 ≤ 2*(9*(j:Int)-9*(u:Int)-C).toNat := by omega
    have g := Nat.mul_le_mul_right t rate
    rw [Nat.add_mul,Nat.mul_assoc 2] at g
    omega
  omega

set_option maxHeartbeats 2400000 in
private theorem resetStep (h : 27*(u:Int)+2*C+2 ≤ 18*(j:Int))
    (pos : 0 < reset C u j t) :
    (reset C u j t:Int)+D.s t+9*u+C ≤ (reset C u j (t+1):Int)+9*j := by
  have bound := resetBound h t
  have lt : t+1 ≤ 10^u := by omega
  unfold reset at pos ⊢
  rw [if_pos (Nat.le_of_lt lt)] at pos ⊢
  rw [if_pos lt,digitTotal,Nat.mul_succ]
  omega

set_option maxHeartbeats 2400000 in
theorem boost {C : Int} {H u j v : Nat} (hu : 1 ≤ u) (hj : u < j) (hv : j ≤ v)
    (h : 27*(u:Int)+2*C+2 ≤ 18*(j:Int))
    (size : 9*v+C.toNat+2 < 10^(v-j))
    (r : D.Rev (C-1) H (10^u) false) : D.Rev C H (10^v) false := by
  intro c hc
  let Q := 10^u
  let N := 10^j
  let L := 9*v+C.toNat
  have pos : 0 < N := D.pow_pos j
  have fit : Q ≤ N := D.pow_mono (Nat.le_of_lt hj)
  have r' (a : Nat) := r (c-(a+1:Nat)) (by omega)
  let f (a : Nat) := Classical.choose (r' a)
  have hf (a i : Nat) := Classical.choose_spec (r' a) i
  let k := fun i => D.s (i/N)-1
  let g := fun i => if i < N then Q+(N-i)*L else max (f (k i) (i%N)) (reset C u j (N-i%N))
  have m (i : Nat) : i%N < N := Nat.mod_lt _ pos
  have top (i : Nat) : g i ≤ Q+(N-i)*L := by
    have cap : f (k i) (i%N) ≤ Q := (hf (k i) (i%N)).2.1
    have : reset C u j (N-i%N) ≤ Q := Nat.le_trans (resetBound h _) (Nat.sub_le _ _)
    unfold g
    split <;> omega
  have bound (i : Nat) : g i ≤ 10^v := by
    have d := Nat.mul_le_mul_left N (Nat.le_of_lt size)
    rw [show 9*v+C.toNat+2 = L+2 by rfl,Nat.mul_add,Nat.mul_comm N L] at d
    have e : N*10^(v-j) = 10^v := by unfold N;rw [← Nat.pow_add,Nat.add_sub_of_le hv]
    rw [e] at d
    have l := Nat.mul_le_mul_right L (Nat.sub_le N i)
    rw [Nat.mul_comm N L] at l
    have := top i
    omega
  refine ⟨g,fun i => ⟨?_,bound i,?_⟩⟩
  · have a := hf (k i) (i%N)
    have t : H ≤ f (k i) (i%N) := a.1
    have y : H ≤ Q := Nat.le_trans a.1 a.2.1
    unfold g
    split <;> omega
  intro x hx _
  by_cases early : i < N
  · have a := top (i+1)
    have l : D.s x ≤ 9*v := D.lowInclusive (by omega : 1 ≤ v) (Nat.le_trans hx (bound _))
    unfold g
    rw [if_pos early,show N-i = N-(i+1)+1 by omega,Nat.succ_mul]
    unfold L ZeroCycle.Short.Radix.F at *
    omega
  have xq : x ≤ Q := by
    have := top (i+1)
    rw [Nat.sub_eq_zero_of_le (by omega : N ≤ i+1),Nat.zero_mul] at this
    omega
  have small (t : Nat) (ht : i%N+t+1 = N) (xt : x ≤ reset C u j t) (rt : 0 < reset C u j t) :
      (D.F x:Int)+c ≤ (g i:Int)+D.s i := by
    have step := resetStep h rt
    have cost : 1+D.s (i%N) ≤ D.s i := D.costMod (p:=j) (by change N ≤ i;omega)
    have eq : D.s (N-1-i%N)+D.s (i%N) = 9*j := D.complement j _ (m i)
    rw [show N-1-i%N = t by omega] at eq
    have dx : D.s x ≤ 9*u := D.lowInclusive hu xq
    unfold g ZeroCycle.Short.Radix.F
    rw [if_neg early,show N-i%N = t+1 by omega]
    omega
  by_cases last : i%N+1 = N
  · have q : reset C u j 0 = Q := by simp [reset,digitTotal,Q]
    have positive : 0 < Q := D.pow_pos _
    exact small 0 (by omega) (by omega) (by omega)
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
  · have e := D.s_pos (i/N) ((Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.one_mul];omega))
    have d : k i+1 = D.s (i/N) := by unfold k;omega
    have q := (hf (k i) (i%N)).2.2 _ sm (by intro;contradiction)
    change (D.F x:Int)+(c-((k i+1:Nat):Int)) ≤ (f (k i) (i%N):Int)+D.s (i%N) at q
    have eq : D.s i = D.s (i/N)+D.s (i%N) := D.splitDigit i j
    unfold g
    rw [if_neg early]
    omega
  have := m i
  exact small (N-(i%N+1)) (by omega) (by omega) (by omega)

end Classification.Decimal.PairCycle.Sync

namespace Classification.Decimal.PairCycle.Sync

set_option maxHeartbeats 2400000 in
theorem secondRev : D.Rev 2 10100 (10^11) false :=
  boost (u:=5) (j:=8) (by decide) (by decide) (by decide)
    (by decide) (by decide) initialRev

set_option maxHeartbeats 2400000 in
private theorem firstRoof : D.Rev 11 10100 (10^740) false := by
  have r3 : D.Rev 3 10100 (10^20) false :=
    boost (u:=11) (j:=17) (by decide) (by decide) (by decide)
      (by decide) (by decide) secondRev
  have r4 : D.Rev 4 10100 (10^34) false :=
    boost (u:=20) (j:=31) (by decide) (by decide) (by decide)
      (by decide) (by decide) r3
  have r5 : D.Rev 5 10100 (10^55) false :=
    boost (u:=34) (j:=52) (by decide) (by decide) (by decide)
      (by decide) (by decide) r4
  have r6 : D.Rev 6 10100 (10^88) false :=
    boost (u:=55) (j:=84) (by decide) (by decide) (by decide)
      (by decide) (by decide) r5
  have r7 : D.Rev 7 10100 (10^137) false :=
    boost (u:=88) (j:=133) (by decide) (by decide) (by decide)
      (by decide) (by decide) r6
  have r8 : D.Rev 8 10100 (10^211) false :=
    boost (u:=137) (j:=207) (by decide) (by decide) (by decide)
      (by decide) (by decide) r7
  have r9 : D.Rev 9 10100 (10^322) false :=
    boost (u:=211) (j:=318) (v:=322) (by decide) (by decide) (by decide)
      (by decide) (by decide) r8
  have r10 : D.Rev 10 10100 (10^489) false :=
    boost (u:=322) (j:=485) (v:=489) (by decide) (by decide) (by decide)
      (by decide) (by decide) r9
  have r11 : D.Rev 11 10100 (10^740) false :=
    boost (u:=489) (j:=735) (v:=740) (by decide) (by decide) (by decide)
      (by decide) (by decide) r10
  exact r11

set_option maxHeartbeats 2400000 in
private theorem firstSize {p q k : Nat} (eq : 9*k+1 = 10^p) (gap : q+2 ≤ p) :
    2*(10^p+10^q) ≤ 19*k := by
  have g : 10^(q+2) ≤ 10^p := D.pow_mono gap
  have : 0 < 10^q := D.pow_pos _
  rw [Nat.pow_add] at g
  omega

set_option maxHeartbeats 2400000 in
private theorem raises {H u : Nat} (hu : 21 ≤ u) (base : D.Rev 0 H (10^u) false)
    (c : Nat) (hc : c ≤ 19) : D.Rev c H (10^(4^c*u)) false := by
  induction c with
  | zero => rw [Nat.pow_zero,Nat.one_mul];exact base
  | succ c ih =>
    have floor : u ≤ 4^c*u := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact Reverse.raise D (u:=4^c*u) (C:=c) (by omega) (by omega) (ih (by omega))

set_option maxHeartbeats 2400000 in
private theorem laterRoof {a : Nat} (ha : 10^100 ≤ a) :
    ∃ W, D.Rev 19 (9*a+19) W false ∧ 2*W ≤ 10^a := by
  let u := (a-1)/4^19
  have hu : 21 ≤ u ∧ 4^19*u < a ∧ a ≤ 4^19*(u+1) := by unfold u;omega
  have size : 12*(9*(a+3)) ≤ 10^u := by
    have g : 300*(u-14)+600 < 10^(u-14) := Reverse.growth D _ (by omega)
    have e : 10^u = 10^(u-14)*10^14 := by
      rw [← Nat.pow_add,Nat.sub_add_cancel (by omega : 14 ≤ u)]
    omega
  have small := (PairCycle.large (by omega : 14 ≤ a+3)).1
  rw [Cap,if_neg (by omega : a+3 ≠ 2),if_neg (by omega : a+3 ≠ 3),
    if_neg (by omega : ¬a+3 ≤ 13),if_neg (by omega : ¬a+3 ≤ 111)] at small
  have base : D.Rev 0 (9*a+19) (10^u) false :=
    D.revMono small (by omega) (by omega) size
  exact ⟨_,raises hu.1 base 19 (by decide),Nat.le_of_lt (D.double hu.2.1)⟩

set_option maxHeartbeats 2400000 in
private theorem initialPivot {p q k : Nat} (eq : 9*k+1 = 10^p) (cap : 9*p+10 ≤ 10100)
    (roof : D.Rev 11 10100 (10^q) false) : D.Rev 10 (9*k+8) (10^p+10^q) false := by
  apply D.powPivot (C:=10) (L:=10100) p
  · change 9*k+8 ≤ 10^p+10100
    rw [← eq];omega
  · change ((9*p:Nat):Int)+10 ≤ (10100:Nat);omega
  exact roof

set_option maxHeartbeats 2400000 in
theorem reverseTower {k : Nat} (shape : 9*k+1 = 10^1111 ∨ ∃ a ≥ 10^100, k = 10^a) :
    ∃ V, D.Rev 10 (9*k+8) V false ∧ 2*V ≤ 19*k := by
  rcases shape with eq | ⟨a,ha,rfl⟩
  · exact ⟨_,initialPivot (p:=1111) (q:=740) eq (by decide) firstRoof,
      firstSize (p:=1111) (q:=740) eq (by decide)⟩
  obtain ⟨W,roof,size⟩ := laterRoof ha
  refine ⟨9*10^a+W,?_,by omega⟩
  apply D.pivotRev (C:=10) (P:=9*10^a) (L:=9*a+19) (by omega)
  · intro x hx
    have bound : D.s x ≤ 9*(a+1) :=
      D.lowDigits (a+1) _ (by change x < 10^(a+1);rw [Nat.pow_succ];omega)
    unfold ZeroCycle.Short.Radix.F;omega
  rw [Speed.nineSum]
  exact roof

end Classification.Decimal.PairCycle.Sync

namespace Classification.Decimal.PairCycle.Sync
open Envelope (Track prior sameBlock)

private def digits7 (x : Nat) := dig (x/1000)+dig (x%1000)

set_option maxHeartbeats 2400000 in
private theorem digits7Eq {x : Nat} (hx : x < 10^7) : digits7 x = D.s x := by
  have e : D.s x = D.s (x/1000)+D.s (x%1000) := D.splitDigit _ 3
  rw [e,digits7,digEq _ (by omega),digEq _ (by omega)]

private def best (z : Nat) := max (z+digits7 z) (prior z+digits7 (prior z))

set_option maxHeartbeats 2400000 in
private theorem bestBound {x z : Nat} (le : x ≤ z) (same : x%9 = z%9)
    (small : z < 10^7) : x+D.s x ≤ best z := by
  have low : prior z ≤ z := Nat.sub_le _ _
  rw [best,digits7Eq small,digits7Eq (by omega : prior z < 10^7)]
  by_cases h : x/1000 = z/1000
  · exact Nat.le_trans (sameBlock le same h) (Nat.le_max_left _ _)
  by_cases t : x/1000+1 = z/1000
  · apply Nat.le_trans _ (Nat.le_max_right _ _)
    have prev : prior z = 1000*(z/1000)-9+(z%1000)%9 := by unfold prior;omega
    have endBlock : x/1000 = prior z/1000 := by rw [prev];omega
    have label : z%9 = prior z%9 := by unfold prior;omega
    exact sameBlock (by rw [prev];omega) (same.trans label) endBlock
  have : D.s x ≤ 63 := D.lowDigits 7 _ (by change x < 10^7;omega)
  omega

private def rounded (u b : Nat) := b-(b+u+(if u%2 = 0 then 3 else 6))%9

private def update (u b : Nat) := max 40000 (best (rounded u b)+dig u-62)

private def verify : Nat → Nat → Bool
  | 0,b => decide (b ≤ 992911)
  | u+1,b => decide (b < 10^7) && verify u (update u b)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem terminal : verify 1000 1001330 = true := by decide +kernel

set_option maxHeartbeats 2400000 in
private theorem restart {n b : Nat} (test : verify n b = true) (large : 40000 ≤ b)
    {r : Nat} (le : r ≤ n) : ∃ v, 40000 ≤ v ∧ verify r v = true := by
  induction n generalizing b with
  | zero => rw [show r = 0 by omega];exact ⟨b,large,test⟩
  | succ n ih =>
    by_cases e : r = n+1
    · rw [e];exact ⟨b,large,test⟩
    rw [verify,Bool.and_eq_true] at test
    exact ih test.2 (Nat.le_max_left _ _) (by omega)

set_option maxHeartbeats 2400000 in
private theorem next {m t x y u b : Nat} (hm : 7 ≤ m) (time : t+1+u = 10^m) (small : u < 1000)
    (tag : Stamp 3 1 0 t x) (le : x ≤ b) (cap : b < 10^7)
    (step : y+D.s t+0 ≤ x+D.s x+1) : y ≤ update u b := by
  have even : 10^m%2 = 0 := by
    rw [show 10^m = 10*10^(m-1) by rw [← Nat.pow_succ',show (m-1).succ = m by omega]]
    omega
  have := power m
  have good : x ≤ rounded u b ∧ x%9 = rounded u b%9 := by
    have e := tag.2
    unfold Envelope.phase at e
    unfold rounded
    split at e <;> split <;> omega
  have high : rounded u b ≤ b := Nat.sub_le _ _
  have := bestBound good.1 good.2 (by omega)
  have clock : D.s (10^m-1-u)+D.s u = 9*m := D.complement m u (by change u < 10^m;omega)
  rw [show 10^m-1-u = t by omega,digEq u (by omega)] at clock
  unfold update;omega

set_option maxHeartbeats 2400000 in
theorem repair {m i x y : Nat} (hm : 7 ≤ m) (lo : 10^m ≤ i+1000)
    (start : x ≤ 40000 ∨ (i+1000 = 10^m ∧ x ≤ 1001330))
    (tag : Stamp 3 1 0 i x) (p : Track 1 0 i x (10^m) y) : y+6500 ≤ 1000000 := by
  suffices follow : ∀ j z, Track 1 0 i x j z → j ≤ 10^m →
      ∃ b, z ≤ b ∧ verify (10^m-j) b = true by
    obtain ⟨b,le,g⟩ := follow _ _ p (Nat.le_refl _)
    rw [Nat.sub_self,verify,decide_eq_true_eq] at g
    omega
  intro j z path time
  induction path with
  | start =>
    rcases start with low|⟨eq,low⟩
    · obtain ⟨b,a,g⟩ := restart terminal (by decide) (by omega : 10^m-i ≤ 1000)
      exact ⟨b,by omega,g⟩
    rw [show 10^m-i = 1000 by omega]
    exact ⟨_,low,terminal⟩
  | @step t v w past step _ ih =>
    obtain ⟨b,le,g⟩ := ih (by omega)
    have := past.time
    rw [show 10^m-t = 10^m-(t+1)+1 by omega,verify,Bool.and_eq_true,decide_eq_true_eq] at g
    exact ⟨_,next hm (by omega) (by omega) (tag.last past) le g.1 step,g.2⟩

end Classification.Decimal.PairCycle.Sync

namespace Classification.Decimal.PairCycle.Sync
open Envelope (Track phase boundStep boundStepSpec)

private def firstScan : Nat → Nat → Nat → Bool
  | 0,_,v => decide (v ≤ 22)
  | n+1,i,v => decide (v ≤ 1122) && firstScan n (i+1)
      (boundStep 1 54 i (if i%2 = 0 then 6 else 3) v)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem firstChecked : firstScan 9880 120 54 = true := by decide +kernel

variable {m i j x y : Nat}

set_option maxHeartbeats 2400000 in
private theorem startScan (lo : 120 ≤ i) (hi : i ≤ 10000) :
    ∃ v, firstScan (10000-i) i v = true := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases e : i+1 = 120
    · rw [e];exact ⟨54,firstChecked⟩
    obtain ⟨v,g⟩ := ih (by omega) (by omega)
    rw [show 10000-i = 10000-(i+1)+1 by omega,firstScan,Bool.and_eq_true] at g
    exact ⟨_,g.2⟩

set_option maxHeartbeats 2400000 in
private theorem initialWord (lo : 120 ≤ i) (hi : j ≤ 10000) (low : x ≤ 54)
    (tag : Stamp 3 2 1 i x) (p : Track 2 1 i x j y) :
    y ≤ 1122 ∧ (j = 10000 → y ≤ 54) := by
  suffices run : ∃ v, firstScan (10000-j) j v = true ∧ y ≤ max 54 v by
    obtain ⟨v,test,h⟩ := run
    by_cases last : j = 10000
    · rw [show 10000-j = 0 by omega,firstScan,decide_eq_true_eq] at test
      omega
    rw [show 10000-j = 10000-(j+1)+1 by omega,firstScan,Bool.and_eq_true,
      decide_eq_true_eq] at test
    omega
  induction p with
  | start =>
    obtain ⟨v,test⟩ := startScan lo hi
    exact ⟨v,test,by omega⟩
  | @step t v z past le _ ih =>
    obtain ⟨b,test,small⟩ := ih (by omega)
    rw [show 10000-t = 10000-(t+1)+1 by omega,firstScan,Bool.and_eq_true,
      decide_eq_true_eq] at test
    have lab : phase 1 0 t v = (if t%2 = 0 then 6 else 3) := by
      have old := (tag.last past).2
      unfold phase at old ⊢
      split at old <;> split <;> omega
    have top := boundStepSpec (by omega : max 54 b < 20000) small hi lab
      (by omega : z+D.s t ≤ v+D.s v+1)
    exact ⟨_,test.2,Nat.le_trans top (Nat.le_max_right _ _)⟩

set_option maxHeartbeats 2400000 in
private theorem firstPart (hm : 6 ≤ m) (time : 10^m+120 ≤ i)
    (stop : j ≤ 10^m+10000) (low : x ≤ 54)
    (tag : Stamp 3 2 0 i x) (path : Track 2 0 i x j y) :
    y ≤ 1122 ∧ (j = 10^m+10000 → y ≤ 54) := by
  have size : 10000 ≤ 10^m := D.pow_mono (by omega : 4 ≤ m)
  have := path.time
  have a : 1*10^m+(i-10^m) = i := by omega
  have b : 1*10^m+(j-10^m) = j := by omega
  have g := Stamp.removeClock (Q:=1) (n:=m) (i:=i-10^m)
    (by rw [a];exact tag : Stamp 3 2 0 _ x) (by omega)
  have t := Envelope.removeClock (Q:=1) (n:=m) (i:=i-10^m) (j:=j-10^m)
    (by rw [a,b];exact path : Track 2 0 _ x _ y) (by omega)
  rw [D.small 1 (by decide)] at g t
  have h := initialWord (by omega) (by omega) low g t
  exact ⟨h.1,fun _ => h.2 (by omega)⟩

set_option maxHeartbeats 2400000 in
private theorem laterWords (hm : 6 ≤ m) :
    Block 3 2 0 (10^m+10000) (10^(m+1)-(10^m+10000)) 0 240 1330 240 := by
  let q := 10^(m-4)+1
  have start : 10^m+10000 = q*10^4 := by
    unfold q;rw [Nat.succ_mul,← Nat.pow_add,Nat.sub_add_cancel (by omega : 4 ≤ m)];rfl
  have span : 10^(m+1-4) = 10*10^(m-4) := by
    rw [← Nat.pow_succ',show (m-4).succ = m+1-4 by omega]
  have pos : 0 < 10^(m-4) := D.pow_pos _
  have later : q < 10^(m+1-4) := by rw [span];unfold q;omega
  rw [start]
  apply suffix (by decide : 1 ≤ 4) (by omega : 4 ≤ m+1) later (by intro;omega) _
    (fun _ h => weak h)
  intro t lo hi
  rw [span] at hi
  have top : t/10^(m-4) < 10 := (Nat.div_lt_iff_lt_mul pos).mpr hi
  have first : 1 ≤ t/10^(m-4) := (Nat.le_div_iff_mul_le pos).mpr (by unfold q at lo;omega)
  have e : D.s t = D.s (t/10^(m-4))+D.s (t%10^(m-4)) := D.splitDigit t (m-4)
  rw [D.small _ top] at e
  have paid : 2 ≤ D.s t := by
    by_cases eq : t/10^(m-4) = 1
    · have rem := Nat.div_add_mod t (10^(m-4))
      rw [eq,Nat.mul_one] at rem
      have := D.s_pos (t%10^(m-4)) (by unfold q at lo;omega)
      omega
    omega
  exact ⟨D.s t-2,by rw [D.s_zero];omega,.inl rfl⟩

set_option maxHeartbeats 2400000 in
theorem delay {m i j x y : Nat} (hm : 6 ≤ m) (time : 10^m+120 ≤ i)
    (endAt : j ≤ 10^(m+1)) (low : x ≤ 54) (tag : Stamp 3 2 0 i x)
    (path : Track 2 0 i x j y) : y ≤ 1330 := by
  by_cases early : j ≤ 10^m+10000
  · have := (firstPart hm time early low tag path).1;omega
  have later := laterWords hm
  by_cases late : 10^m+10000 ≤ i
  · exact (later late (by omega) (by omega) tag path).1
  obtain ⟨v,left,right⟩ := path.cutAt (by omega : i ≤ 10^m+10000) (by omega)
  have := (firstPart hm time (Nat.le_refl _) low tag left).2 rfl
  exact (later (Nat.le_refl _) (by omega) (by omega) (tag.last left) right).1

end Classification.Decimal.PairCycle.Sync

namespace Classification.Decimal.PairCycle.Sync
open Envelope

set_option maxHeartbeats 2400000 in
private theorem removePhase {B j y : Nat} (time : B ≤ j) (top : B ≤ y) :
    phase 1 0 j y = phase 1 0 (j-B) (y-B) := by
  unfold phase;omega

set_option maxHeartbeats 2400000 in
private theorem removeStamp {B j y : Nat} (ten : 10 ∣ B) (time : B ≤ j) (top : B ≤ y)
    (tag : Stamp 3 1 0 j y) : Stamp 3 1 0 (j-B) (y-B) := by
  unfold Stamp at tag ⊢
  rw [removePhase time top,show j%2 = (j-B)%2 by omega] at tag
  exact tag

set_option maxHeartbeats 2400000 in
theorem strip {m B i x j y : Nat} (align : 10^m ∣ B) (ten : 10 ∣ B)
    (room : B ≤ 100*10^m) (start : B ≤ i) (small : x ≤ B+9*m+40)
    (path : Lag i x j y) (stop : j ≤ B+10^m) (top : B ≤ y) :
    ∃ a b, b ≤ 9*m+40 ∧ Lag a b (j-B) (y-B) := by
  induction path with
  | start tag =>
    exact ⟨_,_,by omega,.start (removeStamp ten start top tag)⟩
  | @step t v w past lag le update ih =>
    have time : B ≤ t := Nat.le_trans start past.track.time
    by_cases low : v < B
    · have bound : D.s v ≤ 9*(m+2) :=
        D.lowDigits (m+2) v (by change v < 10^(m+2);rw [Nat.pow_add];omega)
      have tag := (Lag.step past lag le update).last
      exact ⟨_,_,by omega,.start (removeStamp ten (by omega) top tag)⟩
    have above : B ≤ v := by omega
    obtain ⟨a,b,h,r⟩ := ih (by omega) above
    have digits := Speed.prefixDigits align (by omega : t-B < 10^m)
    rw [Nat.add_sub_of_le time] at digits
    have bound := D.subadd B (v-B)
    rw [Nat.add_sub_of_le above] at bound
    rw [removePhase (by omega : B ≤ t+1) top,removePhase time above,
      show t+1-B = t-B+1 by omega] at update
    rw [show t+1-B = t-B+1 by omega]
    exact ⟨a,b,h,.step r (by omega) (by omega) update⟩

set_option maxHeartbeats 2400000 in
theorem tailQuarter {m B i x y : Nat} (big : 4 ≤ m) (align : 10^m ∣ B)
    (room : B ≤ 100*10^m) (small : x ≤ B) (path : Lag i x (B+10^m) y) :
    4*y ≤ 4*B+10^m := by
  have size : 10000 ≤ 10^m := D.pow_mono big
  have ten : 10 ∣ B := Nat.dvd_trans (Nat.pow_dvd_pow 10 (by omega : 1 ≤ m)) align
  by_cases early : y < B
  · omega
  have segment : ∃ t v, B ≤ t ∧ v ≤ B+9*m+40 ∧ Lag t v (B+10^m) y := by
    by_cases late : B+2 ≤ i
    · exact ⟨i,x,by omega,by omega,path⟩
    obtain ⟨z,_,r,h⟩ := path.cut (by omega : i ≤ B+2) (by omega)
    have := h (by omega)
    exact ⟨B+2,z,by omega,by omega,r⟩
  obtain ⟨t,v,time,low,q⟩ := segment
  obtain ⟨a,b,h,r⟩ := strip align ten room time low q (Nat.le_refl _) (by omega)
  rw [Nat.add_sub_cancel_left] at r
  have := PairCycle.quarter big h r
  omega

set_option maxHeartbeats 2400000 in
theorem gapStart {i x y : Nat} (low : x ≤ 40000) (path : Lag i x 1000000 y) :
    y+6500 ≤ 1000000 := by
  have := tailQuarter (m:=5) (B:=900000) (by decide) (by decide)
    (by decide) (by omega : x ≤ 900000) path
  omega

set_option maxHeartbeats 2400000 in
theorem endLag {k i x y : Nat} (hk : 96 ≤ k) (top : x ≤ 9*10^k-10^(k-1))
    (path : Lag i x (9*10^k) y) : 4*y+3*10^(k-1) ≤ 4*(9*10^k) := by
  have scale : 10^k = 10*10^(k-1) := by
    rw [← Nat.pow_succ',show (k-1).succ = k by omega]
  have endTime : 9*10^k = 89*10^(k-1)+10^(k-1) := by omega
  rw [endTime] at path
  have := tailQuarter (by omega : 4 ≤ k-1) (Nat.dvd_mul_left (10^(k-1)) 89)
    (by omega) (by omega : x ≤ 89*10^(k-1)) path
  omega

end Classification.Decimal.PairCycle.Sync

namespace Classification.Decimal.PairCycle.Sync
open Envelope (Track)

variable {i j m x y : Nat}

set_option maxHeartbeats 2400000 in
theorem wait120 (pos : 0 < i) (low : x+6500 ≤ 1000000) (time : j ≤ i+120)
    (q : Track 1 0 i x j y) : y < 1000000 := by
  suffices y ≤ x+54*(j-i) by omega
  induction q with
  | start => omega
  | @step t v w past le _ ih =>
    have := past.time
    have := ih (by omega)
    have := D.s_pos t (by omega)
    have : D.s v ≤ 54 := D.lowDigits 6 _ (by change v < 1000000;omega)
    omega

set_option maxHeartbeats 2400000 in
theorem narrow (hm : 6 ≤ m) (lo : 10^m ≤ i) (hi : j ≤ 10^(m+1))
    (low : x+6500 ≤ 1000000) (tag : Stamp 3 1 0 i x) (q : Track 1 0 i x j y) :
    y ≤ 1001330 := by
  by_cases top : y < 1000000
  · omega
  have pos : 0 < 10^m := D.pow_pos _
  have eq : 2+0 = 1+D.s 1000000+0 := by rw [show D.s 1000000 = 1 from D.powSum 6]
  suffices g : ∃ t v, 10^m+120 ≤ t ∧ v ≤ 54 ∧ Stamp 3 2 0 t v ∧
      Track 2 0 t v j (y-1000000) by
    obtain ⟨t,v,time,b,h,p⟩ := g
    have := delay hm time hi b h p;omega
  induction q with
  | start => omega
  | @step t v w past le e ih =>
    have a := past.time
    have full := Track.step past le e
    by_cases under : v < 1000000
    · have after : 10^m+120 ≤ t+1 := by
        by_cases early : t+1 ≤ i+120
        · have := wait120 (by omega) low early full;omega
        omega
      have : D.s v ≤ 54 := D.lowDigits 6 _ (by change v < 1000000;omega)
      exact ⟨t+1,_,after,by omega,(tag.last full).excess eq (by omega),.start⟩
    obtain ⟨u,b,lim,small,r,h⟩ := ih (by omega) under
    have d := D.subadd 1000000 (v-1000000)
    rw [Nat.add_sub_of_le (by omega : 1000000 ≤ v)] at d
    rw [Envelope.excessPhase eq (by omega : 1000000 ≤ v),
        Envelope.excessPhase eq (by omega : 1000000 ≤ w)] at e
    exact ⟨u,b,lim,small,r,.step h (by omega) e⟩

set_option maxHeartbeats 2400000 in
theorem renew (hm : 6 ≤ m) (lo : 10^m ≤ i) (small : x+6500 ≤ 1000000)
    (late : 10^m < i → x ≤ 40000) (tag : Stamp 3 1 0 i x)
    (q : Track 1 0 i x (10^(m+1)) y) : y+6500 ≤ 1000000 := by
  have scale : 10^(m+1) = 10*10^m := Nat.pow_succ'
  have size : 1000000 ≤ 10^m := D.pow_mono hm
  by_cases last : 10^(m+1) ≤ i+1000
  · exact repair (by omega) last (.inl (late (by omega))) tag q
  obtain ⟨z,l,r⟩ := q.cutAt (by omega : i ≤ 10^(m+1)-1000) (by omega)
  have h := narrow hm lo (by omega) small tag l
  exact repair (by omega) (by omega) (.inr ⟨by omega,h⟩) (tag.last l) r

set_option maxHeartbeats 2400000 in
theorem fixedGap (hm : 6 ≤ m) (small : x ≤ 40000) (p : Lag i x (10^m) y) :
    y+6500 ≤ 1000000 := by
  induction m generalizing y with
  | zero => omega
  | succ m ih =>
    by_cases base : m = 5
    · subst m;exact gapStart small p
    by_cases late : 10^m ≤ i
    · exact renew (by omega) late (by omega) (fun _ => small) p.tag p.track
    obtain ⟨z,b,r,_⟩ := p.cut (by omega : i ≤ 10^m) (D.powStrict (by omega : m < m+1))
    exact renew (by omega) (Nat.le_refl _) (ih (by omega) b) (by intro;omega) r.tag r.track

end Classification.Decimal.PairCycle.Sync

namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort (Phase tick U W)

def Shape (k : Nat) := 9*k+1 = 10^1111 ∨ ∃ a ≥ 10^100, k = 10^a

structure Data (k T K e : Nat) : Prop where
  big : 1111 ≤ k
  kind : (k = 1111 ∧ T = 10^k ∧ K+2 = T ∧ e = 0) ∨
    (Shape k ∧ T = 9*10^k ∧ K+1 = T+e ∧ e ≤ 1)

def width (k : Nat) := 10^(k/40)
def start (k : Nat) := 10^(2*(k/40)+10)
def cap (k : Nat) := 2*10^(k/40+4)
def dist (T : Nat) (y : Int) := ((T:Int)-1-y).toNat

structure Ribbon (k T K e : Nat) (y : Nat → Int) : Prop where
  data : Data k T K e
  step : ∀ t, t < 19*10^k → y t = tick K e (t+1) (y (t+1))
  phase : ∀ t ≤ 19*10^k, Phase t (y t)
  low : ∀ t ≤ 19*10^k, -((9*k+18:Nat):Int) ≤ y t
  high : ∀ t ≤ 19*10^k, y t ≤ ((T+width k:Nat):Int)
  tight : T = 9*10^k → ∀ t ≤ 19*10^k, 2*y t ≤ ((2*T+19*k:Nat):Int)

variable {k T K e : Nat}

set_option maxHeartbeats 2400000 in
theorem Data.range (g : Data k T K e) :
    10^k ≤ T ∧ T ≤ 9*10^k ∧ K ≤ T ∧ T ≤ K+2 ∧ e ≤ 1 := by
  have := g.kind;omega

set_option maxHeartbeats 2400000 in
theorem Data.balance (g : Data k T K e) : K%9+1 = e ∨ K%9+1 = e+9 := by
  have := power k
  have := g.kind;omega

set_option maxHeartbeats 2400000 in
theorem Data.grow (g : Data k T K e) : 300*k+600 < 10^k :=
  Reverse.growth D _ (by have := g.big;omega)

end Classification.Decimal.PairCycle.Sync

namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort (Phase tick)

structure Word (k T K e B : Nat) (y : Nat → Int) extends Ribbon k T K e y where
  row : (T = 10^k ∧ B = 2*10^k) ∨ (T = 9*10^k ∧ (B = 19*10^k ∨ B = 10*10^k))

def inside (T : Nat) (y : Int) := 0 ≤ y ∧ y < (T:Int)

variable {k T K e B i j x u : Nat} {y : Nat → Int}

set_option maxHeartbeats 2400000 in
theorem Word.bounds (g : Word k T K e B y) :
    10^k ≤ T ∧ T ≤ B ∧ B ≤ 19*10^k ∧ B-T ≥ 10^k := by have := g.row;omega

set_option maxHeartbeats 2400000 in
theorem Word.cost (g : Word k T K e B y) (time : i < T) :
    D.s (B-1-i)+D.s i = 9*k+(if T = 10^k then 1 else 9) := by
  let P := 10^k
  have pos : 0 < P := D.pow_pos _
  let a := i/P
  let v := i%P
  have low : v < P := Nat.mod_lt _ pos
  have eq : a*P+v = i := by unfold a v;rw [Nat.mul_comm,Nat.div_add_mod]
  have d : D.s i = D.s a+D.s v := by rw [← eq];exact D.prefixSum a k _ low
  have comp : D.s (P-1-v)+D.s v = 9*k := D.complement _ _ low
  have one (q : Nat) (top : B = q*P) :
      D.s (B-1-i)+D.s i = D.s (q-1-a)+D.s a+9*k := by
    have room := g.bounds
    have lt : a < q := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
    have split : D.s ((q-1-a)*P+(P-1-v)) = D.s (q-1-a)+D.s (P-1-v) :=
      D.prefixSum _ k _ (by change P-1-v < P;omega)
    have rel : (q-1-a)*P+a*P+P = q*P := by rw [← Nat.add_mul,← Nat.succ_mul,
      show (q-1-a+a).succ = q by omega]
    rw [show B-1-i = (q-1-a)*P+(P-1-v) by omega,split,d];omega
  have := Nat.zero_le a
  rcases g.row with ⟨rfl,eqB⟩|⟨rfl,eqB|eqB⟩
  · have zero : a = 0 := Nat.div_eq_of_lt time
    rw [one 2 eqB,zero,if_pos rfl,D.s_zero,show D.s (2-1-0) = 1 from D.small 1 (by decide)]
    omega
  · have h : a < 9 := (Nat.div_lt_iff_lt_mul pos).mpr time
    rw [one 19 eqB,Ascend.digit (by omega),D.small a (by change a < 10;omega),
      if_neg (by change ¬9*P = P;omega)]
    unfold Ascend.sum;omega
  · have h : a < 9 := (Nat.div_lt_iff_lt_mul pos).mpr time
    rw [one 10 eqB,D.small (10-1-a) (by change _ < 10;omega),
      D.small a (by change a < 10;omega),if_neg (by change ¬9*P = P;omega)]
    omega

set_option maxHeartbeats 2400000 in
theorem Word.complement (g : Word k T K e B y) (lo : x < T) :
    D.s (T-1-x)+D.s x+1 = 9*k+(if T = 10^k then 1 else 9) := by
  rcases g.row with ⟨rfl,_⟩|⟨rfl,_⟩
  · rw [if_pos rfl]
    have : D.s (10^k-1-x)+D.s x = 9*k := D.complement _ _ lo
    omega
  have pos : 0 < 10^k := D.pow_pos _
  let a := x/10^k
  let v := x%10^k
  have small : a < 9 := (Nat.div_lt_iff_lt_mul pos).mpr lo
  have low : v < 10^k := Nat.mod_lt _ pos
  have split : a*10^k+v = x := by unfold a v;rw [Nat.mul_comm,Nat.div_add_mod]
  have d : D.s x = D.s a+D.s v := by rw [← split];exact D.prefixSum a _ _ low
  have b : D.s ((8-a)*10^k+(10^k-1-v)) = D.s (8-a)+D.s (10^k-1-v) :=
    D.prefixSum _ _ _ (by change _ < 10^k;omega)
  have h : D.s (10^k-1-v)+D.s v = 9*k := D.complement _ _ low
  have z : (8-a)*10^k+a*10^k = 8*10^k := by rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  have := Nat.zero_le a
  rw [show 9*10^k-1-x = (8-a)*10^k+(10^k-1-v) by omega,b,d,
    D.small a (by change a < 10;omega),D.small (8-a) (by change _ < 10;omega),if_neg (by omega)]
  omega

set_option maxHeartbeats 2400000 in
theorem Word.rule (g : Word k T K e B y) (time : i < T) (h : inside T (y (B-i))) :
    (T:Int)-1-y (B-(i+1))+(D.s i:Int)=
    (dist T (y (B-i)):Int)+D.s (dist T (y (B-i))) := by
  have := g.bounds
  have eq := g.step (B-(i+1)) (by omega)
  rw [tick,Nat.add_sub_cancel,show B-(i+1)+1 = B-i by omega,if_pos h.1,
    show B-(i+1) = B-1-i by omega] at eq
  unfold inside at h
  have := g.cost time
  have := g.complement (by omega : (y (B-i)).toNat < T)
  rw [show B-(i+1) = B-1-i by omega]
  rw [show dist T (y (B-i)) = T-1-(y (B-i)).toNat by unfold dist;omega];omega

set_option maxHeartbeats 2400000 in
theorem Word.tag (g : Word k T K e B y) (time : i ≤ T) (h : inside T (y (B-i))) :
    Tag 0 6 i (dist T (y (B-i))) := by
  have := g.bounds
  have ph := g.phase (B-i) (by omega)
  have := g.row
  have := power k
  have even : 2 ∣ 10^k := Nat.dvd_trans (by decide : 2 ∣ 10^1)
    (Nat.pow_dvd_pow 10 (by have := g.data.big;omega))
  unfold inside at h
  unfold Phase at ph
  unfold Tag dist
  split at ph <;> split <;> omega

end Classification.Decimal.PairCycle.Sync

namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort (tick)
open Envelope (Track)
open Ascend (Path)

variable {k T K e B i j t x u : Nat} {y : Nat → Int}

def Interior (T B : Nat) (y : Nat → Int) (i j : Nat) :=
  ∀ t, i ≤ t → t ≤ j → inside T (y (B-t))

set_option maxHeartbeats 2400000 in
theorem Word.negStep (g : Word k T K e B y) (time : i < T) (neg : y (B-i) < 0) :
    0 ≤ y (B-(i+1)) ∧ dist T (y (B-(i+1))) ≤ 30*k := by
  have := g.data.range
  have := g.data.big
  have := g.data.grow
  have := g.bounds
  have := g.low (B-i) (by omega)
  have clk : D.s (B-(i+1)+e) ≤ 9*(k+2) :=
    D.lowDigits _ _ (by change _ < 10^(k+2);rw [Nat.pow_add];omega)
  have short := D.s_self (-1-y (B-i)).toNat
  have eq := g.step (B-(i+1)) (by omega)
  rw [tick,Nat.add_sub_cancel,show B-(i+1)+1 = B-i by omega,if_neg (by omega)] at eq
  unfold dist;omega

set_option maxHeartbeats 2400000 in
theorem Word.fresh (g : Word k T K e B y) (time : i < T) (out : ¬inside T (y (B-i))) :
    dist T (y (B-(i+1))) ≤ 30*k := by
  have := g.data.big
  have := g.bounds
  by_cases neg : y (B-i) < 0
  · exact (g.negStep time neg).2
  have clk : D.s (B-(i+1)) ≤ 9*(k+2) :=
    D.lowDigits _ _ (by change _ < 10^(k+2);rw [Nat.pow_add];omega)
  have eq := g.step (B-(i+1)) (by omega)
  rw [tick,Nat.add_sub_cancel,show B-(i+1)+1 = B-i by omega,if_pos (by omega)] at eq
  unfold inside at out
  unfold dist;omega

set_option maxHeartbeats 2400000 in
theorem Word.nonnegative (g : Word k T K e B y) : 0 ≤ y (B-T) := by
  have := g.bounds
  have := g.data.grow
  have cost : D.s (B-T) = 1 := by
    have eq : B-T = 10^k ∨ B-T = 10^(k+1) := by
      have := g.row;rw [Nat.pow_succ'];omega
    rcases eq with a|a <;> rw [a] <;> exact D.powSum _
  by_cases neg : y (B-T+1) < 0
  · have v := g.negStep (by omega : T-1 < T) (by rw [show B-(T-1) = B-T+1 by omega];exact neg)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ T)] at v
    exact v.1
  have h := g.step (B-T) (by omega)
  rw [tick,if_pos (by omega),Nat.add_sub_cancel,cost] at h;omega

set_option maxHeartbeats 2400000 in
theorem Word.portion (g : Word k T K e B y) (time : j ≤ T) (mid : inside T (y (B-j))) :
    ∃ i, i ≤ j ∧ Interior T B y i j ∧ (i = 0 ∨ dist T (y (B-i)) ≤ 30*k) := by
  induction j with
  | zero =>
    exact ⟨0,Nat.le_refl _,fun t a b => by rw [show t = 0 by omega];exact mid,.inl rfl⟩
  | succ j ih =>
    by_cases prev : inside T (y (B-j))
    · obtain ⟨i,lo,p,small⟩ := ih (by omega) prev
      refine ⟨i,by omega,?_,small⟩
      intro t a b
      by_cases last : t = j+1
      · rw [last];exact mid
      exact p t a (by omega)
    exact ⟨j+1,Nat.le_refl _,fun t a b => by rw [show t = j+1 by omega];exact mid,
      .inr (g.fresh time prev)⟩

set_option maxHeartbeats 2400000 in
theorem Word.follow (g : Word k T K e B y) (p : Path 0 i x j u) (hi : j ≤ T)
    (q : Interior T B y i T) (eq : x = dist T (y (B-i))) :
    u = dist T (y (B-j)) := by
  induction p with
  | refl => exact eq
  | @step t v w m z e tail ih =>
    have := tail.order
    have next := q (t+1) (by omega) (by omega)
    have rule := g.rule (by omega : t < T) (q t (by omega) (by omega))
    rw [eq] at e
    apply ih hi (fun r l u => q r (by omega) u)
    unfold inside at next
    unfold dist at *;omega

set_option maxHeartbeats 2400000 in
theorem Word.lags (g : Word k T K e B y) (q : Interior T B y i T)
    (lo : i ≤ j) (hi : j ≤ T) (unit : j%10 ≤ 2) : dist T (y (B-j)) ≤ j := by
  have := g.data.big
  have div : 100 ∣ 10^k := Nat.pow_dvd_pow 10 (by omega : 2 ≤ k)
  have align : 100 ∣ T := by
    rcases g.data.kind with ⟨_,eq,_⟩|⟨_,eq,_⟩
    · rw [eq];exact div
    rw [eq];exact Nat.dvd_mul_left_of_dvd div _
  by_cases ready : j+1 ≤ dist T (y (B-j))
  · obtain ⟨t,z,lim,top,p⟩ := PairCycle.exit (by unfold Mode;decide)
      (g.tag hi (q j lo hi)) align hi (by unfold Ready;omega)
    have eq := g.follow p lim (fun r a b => q r (by omega) b) rfl
    have := p.order
    have a := q t (by omega) lim
    unfold inside at a;unfold dist at eq;omega
  omega

set_option maxHeartbeats 2400000 in
theorem Word.part (g : Word k T K e B y) (q : Interior T B y i T)
    (lo : i ≤ j) (hi : j ≤ T) : Path 0 i (dist T (y (B-i))) j (dist T (y (B-j))) := by
  induction j with
  | zero => rw [show i = 0 by omega];exact .refl _ _
  | succ j ih =>
    by_cases eq : i = j+1
    · rw [eq];exact .refl _ _
    have b := q (j+1) lo hi
    have r := g.rule hi (q j (by omega) (by omega))
    apply (ih (by omega) (by omega)).trans
    apply Path.step _ (.refl _ _)
    unfold inside at b;unfold dist at *;omega

end Classification.Decimal.PairCycle.Sync

namespace Classification.Decimal.PairCycle.Sync
open Envelope (Track)
open Ascend (Path)

variable {k T K e B i j : Nat} {y : Nat → Int}

set_option maxHeartbeats 2400000 in
theorem Word.smallStart (g : Word k T K e B y) (q : Interior T B y i T) (lo : i ≤ T)
    (sm : i = 0 ∨ dist T (y (B-i)) ≤ 30*k) : dist T (y (B-i)) ≤ 30*k := by
  rcases sm with a|a
  · subst i;have := g.lags q (Nat.le_refl _) lo (by decide);omega
  exact a

set_option maxHeartbeats 2400000 in
theorem Word.shift (g : Word k T K e B y) (q : Interior T B y i T)
    (lo : i ≤ j) (hi : j ≤ T) :
    Lag (i+1) (dist T (y (B-i))) (j+1) (dist T (y (B-j))) := by
  induction j with
  | zero =>
    have e : i = 0 := by omega
    subst i
    have tag := g.tag hi (q 0 (Nat.le_refl _) hi)
    apply Lag.start
    unfold Tag at tag
    unfold Stamp Envelope.phase
    simp only [Nat.zero_mod,if_true] at tag
    rw [if_neg (by decide : ¬(0+1)%2 = 0)];omega
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i
      have tag := g.tag hi (q (j+1) (Nat.le_refl _) hi)
      apply Lag.start
      unfold Tag at tag
      unfold Stamp Envelope.phase
      split at tag <;> split <;> omega
    have old := ih (by omega) (by omega)
    have a := q (j+1) lo hi
    have step : dist T (y (B-(j+1)))+D.s j=
        dist T (y (B-j))+D.s (dist T (y (B-j))) := by
      have r := g.rule hi (q j (by omega) (by omega))
      unfold inside at a
      unfold dist at *;omega
    apply Lag.step old
    · intro h
      have := g.lags q (by omega : i ≤ j) (by omega) (by omega);omega
    · have := D.nextDigit j;omega
    have := residue j
    have := residue (dist T (y (B-j)))
    unfold Envelope.phase;omega

set_option maxHeartbeats 2400000 in
theorem Word.terminal (g : Word k T K e B y) (q : Interior T B y i T)
    (lo : i < T) : dist T (y (B-T)) ≤ dist T (y (B-(T-1))) := by
  have prev := q (T-1) (by omega) (by omega)
  have r := g.rule (by omega : T-1 < T) prev
  rw [Nat.sub_add_cancel (by omega : 1 ≤ T)] at r
  have last := q T (by omega) (Nat.le_refl _)
  have d := g.complement (by omega : 0 < T)
  rw [Nat.sub_zero,D.s_zero] at d
  unfold inside at prev last
  have b := g.complement (by omega : (y (B-(T-1))).toNat < T)
  rw [show T-1-(y (B-(T-1))).toNat = dist T (y (B-(T-1))) by unfold dist;omega] at b
  unfold dist at *;omega

set_option maxHeartbeats 2400000 in
theorem Word.lastLag (g : Word k T K e B y) (q : Interior T B y i T) (lo : i < T) :
    Lag (i+1) (dist T (y (B-i))) T (dist T (y (B-(T-1)))) := by
  have p := g.shift q (by omega : i ≤ T-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ T)] at p
  exact p

end Classification.Decimal.PairCycle.Sync

namespace Classification.Decimal.PairCycle.Sync
open Ascend (Path)

variable {k T K e B i : Nat} {y : Nat → Int}

set_option maxHeartbeats 2400000 in
private theorem lengthBound (hk : 1111 ≤ k) :
    start k*(20*(9*k+9)) ≤ 10^k := by
  have high : 300*(k/40)+600 < 10^(k/40) := Reverse.growth D _ (by omega)
  have cost : 20*(9*k+9) ≤ 10^(k/40+2) := by rw [Nat.pow_add];omega
  apply Nat.le_trans (Nat.mul_le_mul_left (start k) cost)
  unfold start
  rw [← Nat.pow_add]
  exact D.pow_mono (by omega)

set_option maxHeartbeats 2400000 in
private theorem untilHit {x j z : Nat} (g : Word k T K e B y)
    (p : Path 0 i x j z) (lim : j ≤ T) (top : T ≤ z)
    (state : (x:Int) = (T:Int)-1-y (B-i))
    (gap : 20*x+10^k ≤ 20*T+i*(20*(9*k+9))) :
    ∃ t, start k ≤ t ∧ t ≤ T ∧ y (B-t) < 0 := by
  have late (t v : Nat) (high : T ≤ v) (bound : 20*v+10^k ≤ 20*T+t*(20*(9*k+9))) :
      start k ≤ t := by
    by_cases early : t < start k
    · have := Nat.mul_lt_mul_of_pos_right early (by omega : 0 < 20*(9*k+9))
      have := lengthBound g.data.big
      omega
    omega
  induction p with
  | refl i x =>
    exact ⟨i,late i x top gap,lim,by omega⟩
  | @step i x v j z step rest ih =>
    have order := rest.order
    by_cases done : T ≤ x
    · exact ⟨i,late i x done gap,by omega,by omega⟩
    have mid : inside T (y (B-i)) := by unfold inside;omega
    have rule := g.rule (by omega : i < T) mid
    rw [show dist T (y (B-i)) = x by unfold dist;omega] at rule
    have digits : D.s x ≤ 9*k+9 := by
      have := g.complement (by omega : x < T)
      split at this <;> omega
    apply ih lim top (by omega)
    rw [Nat.succ_mul i];omega

set_option maxHeartbeats 2400000 in
theorem hit (g : Word k T K e B y) (time : i ≤ 2)
    (mid : inside T (y (B-i))) (ready : i+1 ≤ dist T (y (B-i)))
    (gap : 20*dist T (y (B-i))+10^k ≤ 20*T) :
    ∃ j, start k ≤ j ∧ j ≤ T ∧ y (B-j) < 0 := by
  have align : 100 ∣ T := by
    have d : 100 ∣ 10^k := Nat.pow_dvd_pow 10 (by have := g.data.big;omega : 2 ≤ k)
    rcases g.row with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact d
    exact Nat.dvd_mul_left_of_dvd d _
  have bound : i ≤ T := by have := g.bounds;have := g.data.grow;omega
  have good : PairCycle.Ready 0 6 i (dist T (y (B-i))) := by
    unfold PairCycle.Ready;omega
  obtain ⟨j,z,lim,high,path⟩ :=
    PairCycle.exit (.inl ⟨rfl,rfl⟩) (g.tag bound mid) align bound good
  apply untilHit g path lim high
  · unfold inside at mid;unfold dist;omega
  omega

end Classification.Decimal.PairCycle.Sync

namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort (tick)

set_option maxHeartbeats 2400000 in
private theorem aboveStep {k T K e B i : Nat} {y : Nat → Int}
    (g : Word k T K e B y) (nine : T = 9*10^k) (time : i ≤ 1)
    (top : (T:Int) ≤ y (B-i)) :
    (T:Int)-9*k ≤ y (B-(i+1)) ∧ y (B-(i+1))+8*k ≤ y (B-i)+2 := by
  have big := g.data.big
  have size := g.data.grow
  have side := g.bounds
  have tight := g.tight nine (B-i) (by omega)
  let z := (y (B-i)).toNat-T
  have small : z ≤ 81*k := by unfold z;omega
  have short := Speed.shortDigits (by omega : 64 ≤ k) small
  have digits : D.s (y (B-i)).toNat = 9+D.s z := by
    have sum : D.s (9*10^k+z) = D.s 9+D.s z := D.prefixSum 9 k _ (by change z < 10^k;omega)
    rw [show 9*10^k+z = (y (B-i)).toNat by unfold z;omega,D.small 9 (by decide)] at sum
    exact sum
  have cost := g.cost (by omega : i < T)
  rw [if_neg (by omega : T ≠ 10^k),D.small i (by change i < 10;omega)] at cost
  have step := g.step (B-(i+1)) (by omega)
  rw [tick,Nat.add_sub_cancel,show B-(i+1)+1 = B-i by omega,if_pos (by omega : 0 ≤ y (B-i)),
    show B-(i+1) = B-1-i by omega] at step
  rw [show B-(i+1) = B-1-i by omega]
  omega

set_option maxHeartbeats 2400000 in
theorem launch {k T K e B : Nat} {y : Nat → Int} (g : Word k T K e B y)
    (typeB : T = 9*10^k ∧ B = 10*10^k) (nonneg : 0 ≤ y B)
    (gap : 20*dist T (y B)+10^k ≤ 20*T) :
    ∃ i, i ≤ 2 ∧ inside T (y (B-i)) ∧ i+1 ≤ dist T (y (B-i)) ∧
      20*dist T (y (B-i))+10^k ≤ 20*T := by
  have size := g.data.grow
  have big := g.data.big
  by_cases first : y B < (T:Int)
  · have h : inside T (y (B-0)) := ⟨nonneg,first⟩
    have tag := g.tag (Nat.zero_le T) h
    refine ⟨0,by decide,h,?_,gap⟩
    rw [Tag,if_pos (by decide : 0%2 = 0)] at tag
    omega
  have one := aboveStep g typeB.1 (by decide : 0 ≤ 1) (by rw [Nat.sub_zero];omega)
  rw [Nat.sub_zero,show 0+1 = 1 by rfl] at one
  by_cases second : y (B-1) < (T:Int)
  · have h : inside T (y (B-1)) := ⟨by omega,second⟩
    have tag := g.tag (by omega : 1 ≤ T) h
    refine ⟨1,by decide,h,?_,by unfold dist;omega⟩
    rw [Tag,if_neg (by decide : ¬1%2 = 0)] at tag
    omega
  have two := aboveStep g typeB.1 (by decide : 1 ≤ 1) (by omega)
  rw [show 1+1 = 2 by rfl] at two
  have := g.tight typeB.1 B (by omega)
  refine ⟨2,by decide,?_,?_,?_⟩
  · unfold inside;omega
  · unfold dist;omega
  unfold dist;omega

end Classification.Decimal.PairCycle.Sync

namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort (Phase U tick finish)

def offset (k T : Nat) := if T = 10^k then 10^(k-1) else 9*10^(k-2)

variable {k T K e : Nat} {y : Nat → Int}

set_option maxHeartbeats 2400000 in
private theorem origins (g : Data k T K e) :
    10^k ∣ T ∧ 10^(k-2) ∣ offset k T ∧ D.s (offset k T) = D.s T ∧
    D.s (T-1)+1 = D.s T+9*k ∧ offset k T+10^(k-2) ≤ 10^k := by
  have hk := g.big
  have a : 10^(k-1) = 10*10^(k-2) := by rw [← Nat.pow_succ',show (k-2).succ = k-1 by omega]
  have b : 10^k = 10*10^(k-1) := by rw [← Nat.pow_succ',show (k-1).succ = k by omega]
  have pos : 0 < 10^k := D.pow_pos _
  unfold offset
  split
  next eq =>
    subst T
    have z : D.s (10^k-1-0)+D.s 0 = 9*k := D.complement k 0 pos
    rw [Nat.sub_zero,D.s_zero,Nat.add_zero] at z
    rw [show D.s (10^k) = 1 from D.powSum _,show D.s (10^(k-1)) = 1 from D.powSum _]
    exact ⟨Nat.dvd_refl _,Nat.pow_dvd_pow _ (by omega),rfl,by omega,by omega⟩
  next ne =>
    have eq : T = 9*10^k := by have := g.kind;omega
    rw [eq,Speed.nineSum,Speed.nineSum,Speed.beforeNine]
    exact ⟨Nat.dvd_mul_left _ _,Nat.dvd_mul_left _ _,rfl,by omega,by omega⟩

set_option maxHeartbeats 2400000 in
private theorem widthBound (g : Data k T K e) : U (9*k-1) ≤ 10^(k-2) :=
  D.pow_mono (by have := g.big;omega : (9*k-1)/18 ≤ k-2)

set_option maxHeartbeats 2400000 in
theorem offsetTime (g : Data k T K e) : offset k T+U (9*k-1) ≤ 10^k := by
  have := (origins g).2.2.2.2
  have := widthBound g
  omega

set_option maxHeartbeats 2400000 in
private theorem copyPhase {t : Nat} {w : Int} (g : Data k T K e)
    (phase : Phase (offset k T+t) w) : Phase t (w-(T:Int)) := by
  obtain ⟨_,div,eq,_,_⟩ := origins g
  have even : 2 ∣ offset k T :=
    Nat.dvd_trans (by decide : 2 ∣ 10^1)
      (Nat.dvd_trans (Nat.pow_dvd_pow _ (by have := g.big;omega)) div)
  have modEq : offset k T%9 = T%9 := by rw [residue,eq,← residue]
  unfold Phase at *
  split at phase <;> split <;> omega

set_option maxHeartbeats 2400000 in
private theorem copyTick {t : Nat} {w : Int} (g : Data k T K e)
    (time : t < U (9*k-1))
    (near : -((10^k:Nat):Int) < w-(T:Int) ∧ w-(T:Int) < ((10^k:Nat):Int)) :
    tick K e (offset k T+(t+1)) w-(T:Int) = tick (9*k-1) 0 (t+1) (w-(T:Int)) := by
  obtain ⟨db,dc,eq,drop,_⟩ := origins g
  have ht := g.range.1
  have hk := g.big
  have cost := Speed.prefixDigits dc (Nat.lt_of_lt_of_le time (widthBound g))
  rw [eq] at cost
  rw [tick,if_pos (by omega : 0 ≤ w),← Nat.add_assoc,Nat.add_sub_cancel,cost,tick,
    Nat.add_sub_cancel,Nat.add_zero t]
  split
  next pos =>
    have d := Speed.prefixDigits db (by omega : (w-(T:Int)).toNat < 10^k)
    rw [show T+(w-(T:Int)).toNat = w.toNat by omega] at d
    omega
  next neg =>
    have pos : 0 < 10^k := D.pow_pos _
    have d := Ascend.leftDigits db (by omega) (by omega : (-1-(w-(T:Int))).toNat < 10^k)
    rw [show T-1-(-1-(w-(T:Int))).toNat = w.toNat by omega] at d
    omega

set_option maxHeartbeats 2400000 in
private theorem finishAt (r : Ribbon k T K e y) {j : Nat} (time : j ≤ 19*10^k) :
    finish K e (19*10^k) (y (19*10^k)) = finish K e j (y j) := by
  suffices go : ∀ n, j ≤ n → n ≤ 19*10^k → finish K e n (y n) = finish K e j (y j) from
    go _ time (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro lo _;rw [show j = 0 by omega]
  | succ n ih =>
    intro lo hi
    by_cases same : j = n+1
    · rw [same]
    rw [finish,← r.step n hi]
    exact ih (by omega) (by omega)

set_option maxHeartbeats 2400000 in
theorem copy (r : Ribbon k T K e y)
    (near : ∀ t ≤ 10^k, -((10^k:Nat):Int) < y t-(T:Int) ∧ y t-(T:Int) < ((10^k:Nat):Int)) :
    ∃ z, Phase (U (9*k-1)) z ∧
      finish K e (19*10^k) (y (19*10^k))=
        finish K e (offset k T) ((T:Int)+finish (9*k-1) 0 (U (9*k-1)) z) ∧
      z = y (offset k T+U (9*k-1))-(T:Int) := by
  let A := offset k T
  let N := U (9*k-1)
  have cap : A+N ≤ 10^k := offsetTime r.data
  have exactCopy : ∀ t ≤ N, finish (9*k-1) 0 t (y (A+t)-(T:Int)) = y A-(T:Int) := by
    intro t
    induction t with
    | zero => intro _;rw [finish,Nat.add_zero]
    | succ t ih =>
      intro time
      have step : y (A+t)-(T:Int) = tick (9*k-1) 0 (t+1) (y (A+(t+1))-(T:Int)) := by
        rw [r.step (A+t) (by omega),Nat.add_assoc A t 1]
        exact copyTick r.data time (near _ (by omega))
      rw [finish,← step]
      exact ih (by omega)
  refine ⟨y (A+N)-(T:Int),copyPhase r.data (r.phase _ (by change A+N ≤ _;omega)),?_,rfl⟩
  rw [exactCopy N (Nat.le_refl _),show (T:Int)+(y A-(T:Int)) = y A by omega]
  exact finishAt r (by change A ≤ _;omega)

end Classification.Decimal.PairCycle.Sync

namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort (tick finish U W Phase tickPhase)

variable {k T K e : Nat}

set_option maxHeartbeats 2400000 in
private theorem widthRoom (hk : 1111 ≤ k) : 40*k ≤ width k := by
  let p := k/40
  have g : 300*(p-1)+600 < 10^(p-1) := Reverse.growth D _ (by unfold p;omega)
  have eq : width k = 10*10^(p-1) := by
    rw [← Nat.pow_succ',show (p-1).succ = p by unfold p;omega]
    rfl
  have : k < 40*(p+1) := by unfold p;omega
  omega

set_option maxHeartbeats 2400000 in
private theorem window (g : Data k T K e) :
    ∃ V, D.Rev 1 (K+1) (T+V) false ∧ V ≤ width k ∧ (T = 9*10^k → 2*V ≤ 19*k) := by
  have side := g.range
  have grow := g.grow
  rcases g.kind with ⟨small,eq,_,_⟩ | ⟨shape,eq,_,_⟩
  · refine ⟨10^11,?_,D.pow_mono (by omega : 11 ≤ k/40),by omega⟩
    rw [eq]
    apply D.powPivot (C:=1) (L:=10100) k
    · change K+1 ≤ 10^k+10100;omega
    · change ((9*k:Nat):Int)+1 ≤ (10100:Nat);omega
    exact secondRev
  obtain ⟨V,b,lim⟩ := reverseTower shape
  have := widthRoom g.big
  refine ⟨V,?_,by omega,fun _ => lim⟩
  rw [eq]
  apply D.pivotRev (P:=9*10^k) (C:=1) (L:=9*k+8) (by omega)
  · intro x hx
    have hi : x/10^k < 9 := (Nat.div_lt_iff_lt_mul (D.pow_pos k)).mpr hx
    have digits : D.s x = D.s (x/10^k)+D.s (x%10^k) := D.splitDigit x k
    rw [D.small (x/10^k) (by change x/10^k < 10;omega)] at digits
    have : D.s (x%10^k) ≤ 9*k := D.lowDigits k _ (Nat.mod_lt _ (D.pow_pos k))
    unfold ZeroCycle.Short.Radix.F;omega
  rw [Speed.nineSum]
  exact b

set_option maxHeartbeats 2400000 in
private theorem history (K e : Nat) (ok : Nat → Int → Prop) (N : Nat)
    (next : ∀ n < N, ∀ x, ok (n+1) x → ok n (tick K e (n+1) x))
    {n : Nat} {x : Int} (lim : n ≤ N) (init : ok n x) :
    ∃ y : Nat → Int, y n = x ∧ (∀ t < n, y t = tick K e (t+1) (y (t+1))) ∧
      ∀ t ≤ n, ok t (y t) ∧ finish K e n x = finish K e t (y t) := by
  induction n generalizing x with
  | zero =>
    refine ⟨fun _ => x,rfl,by intro;omega,?_⟩
    intro t ht
    rw [show t = 0 by omega]
    exact ⟨init,rfl⟩
  | succ n ih =>
    obtain ⟨y,eq,step,safe⟩ := ih (by omega) (next n lim x init)
    let z := fun t => if t ≤ n then y t else x
    have top : z (n+1) = x := if_neg (by omega)
    have keep (t : Nat) (ht : t ≤ n) : z t = y t := if_pos ht
    refine ⟨z,top,?_,?_⟩
    · intro t ht
      rw [keep t (by omega)]
      by_cases last : t = n
      · rw [last,top,eq]
      rw [keep (t+1) (by omega)]
      exact step t (by omega)
    intro t ht
    by_cases last : t = n+1
    · rw [last,top]
      exact ⟨init,rfl⟩
    rw [keep t (by omega),finish]
    exact safe t (by omega)

set_option maxHeartbeats 2400000 in
private theorem lastLow (g : Data k T K e) {t : Nat} (lim : t ≤ 19*10^k)
    {v : Int} (low : -(K:Int) ≤ 2*v) : -((9*k+18:Nat):Int) ≤ tick K e (t+1) v := by
  have := g.range
  have := g.grow
  have digits (i : Nat) (hi : i ≤ 19*10^k+1) : D.s i ≤ 9*(k+2) :=
    D.lowDigits (k+2) i (by change i < 10^(k+2);rw [Nat.pow_add];omega)
  rw [tick,Nat.add_sub_cancel]
  split
  · have := digits t (by omega)
    omega
  have := digits (t+e) (by omega)
  have := digits (-1-v).toNat (by omega)
  omega

set_option maxHeartbeats 2400000 in
theorem ribbon {k T K e : Nat} (g : Data k T K e) {x : Int}
    (lo : -(W K:Int) ≤ x) (hi : x ≤ (W K:Int)) (ph : Phase (U K) x) :
    ∃ y, Ribbon k T K e y ∧ finish K e (U K) x = finish K e (19*10^k) (y (19*10^k)) := by
  have := g.big
  have := g.range
  have := g.grow
  have big : 9998 ≤ K := by omega
  have time : 19*10^k < U K-size K := by
    have a : 10^(k+2) ≤ size K := D.pow_mono (by omega : k+2 ≤ K/36)
    have b : 2*size K < U K := D.double (by omega : K/36 < K/18)
    rw [Nat.pow_add] at a
    omega
  obtain ⟨z,l,u,p,output⟩ := bulk big (by omega : e ≤ 1) g.balance lo hi ph
  obtain ⟨V,rev,wide,tight⟩ := window g
  obtain ⟨f,b⟩ := rev 1 (by decide)
  let ok := fun t v => -(K:Int) ≤ 2*v ∧ v ≤ (f t:Int) ∧ Phase t v
  have next (n : Nat) (lim : n < U K) (v : Int) (old : ok (n+1) v) :
      ok n (tick K e (n+1) v) := by
    obtain ⟨low,top,tag⟩ := old
    have bound (i : Nat) (h : i ≤ U K) : D.s i ≤ 9*(K/18) :=
      D.lowInclusive (u:=K/18) (by omega) h
    refine ⟨?_,?_,tickPhase g.balance (by omega) tag⟩
    · rw [tick,Nat.add_sub_cancel]
      split
      · have := bound n (by omega)
        omega
      have := bound (n+e) (by omega)
      have := Speed.shortDigits (by omega : 64 ≤ K/18)
        (by omega : (-1-v).toNat ≤ 81*(K/18))
      omega
    rw [tick,Nat.add_sub_cancel]
    split
    · have := (b n).2.2 v.toNat (by omega) (by intro;contradiction)
      unfold ZeroCycle.Short.Radix.F at this
      omega
    have := (b n).1
    omega
  have start : ok (U K-size K) z := ⟨l,by have := (b (U K-size K)).1;omega,p⟩
  obtain ⟨y,_,step,safe⟩ := history K e ok (U K) next (Nat.sub_le _ _) start
  have bound (t : Nat) (ht : t ≤ 19*10^k) : y t ≤ ((T+V:Nat):Int) := by
    have h := (safe t (by omega)).1.2.1
    have := (b t).2.1
    omega
  refine ⟨y,⟨g,fun t ht => step t (by omega),fun t ht => (safe t (by omega)).1.2.2,
    ?_,?_,?_⟩,output.trans (safe _ (by omega)).2⟩
  · intro t ht
    rw [step t (by omega)]
    exact lastLow g ht (safe (t+1) (by omega)).1.1
  · intro t ht
    have := bound t ht
    omega
  intro eq t ht
  have := tight eq
  have := bound t ht
  omega

end Classification.Decimal.PairCycle.Sync

namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort (Phase tick W)
open Envelope (Track phase)

variable {a k T K e i : Nat} {y : Nat → Int}

set_option maxHeartbeats 2400000 in
private theorem lastRoom (big : 1111 ≤ k) :
    9*k ≤ width k ∧ width k ≤ cap k ∧ cap k < W (9*k-1) ∧ W (9*k-1) < 10^k := by
  have grow : 300*(k/40-1)+600 < 10^(k/40-1) := Reverse.growth D _ (by omega)
  have scale : 10^(k/40) = 10*10^(k/40-1) := by
    rw [← Nat.pow_succ',show (k/40-1).succ = k/40 by omega]
  have up : 10^(k/40) ≤ 10^(k/40+4) := D.pow_mono (by omega : k/40 ≤ k/40+4)
  unfold width cap W
  exact ⟨by omega,by omega,D.double (by omega : k/40+4 < (9*k-1)/45),
    D.powStrict (by omega : (9*k-1)/45 < k)⟩

set_option maxHeartbeats 2400000 in
private theorem lastStamp (r : Ribbon k T K e y) (shape : T = a*10^k)
    (time : i ≤ 10^k) (below : y (10^k-i) < (T:Int)) :
    Stamp 6 0 a i (dist T (y (10^k-i))) := by
  have pos := r.data.big
  have even : 2 ∣ 10^k :=
    Nat.dvd_trans (by decide : 2 ∣ 10^1) (Nat.pow_dvd_pow 10 (by omega))
  have mod : T%9 = a%9 := by rw [shape,Nat.mul_mod,power,Nat.mul_one,Nat.mod_mod]
  have := power k
  have ph := r.phase (10^k-i) (by omega)
  refine ⟨.inr rfl,?_⟩
  unfold phase dist
  unfold Phase at ph
  split at ph <;> split <;> omega

set_option maxHeartbeats 2400000 in
private theorem lastDigits {z : Int} (shape : T = a*10^k) (digit : 1 ≤ a ∧ a ≤ 9)
    (below : z < (T:Int)) (fit : dist T z < 10^k) :
    D.s z.toNat+D.s (dist T z)+1 = a+9*k := by
  let v := dist T z
  have split : D.s ((a-1)*10^k+(10^k-1-v)) = D.s (a-1)+D.s (10^k-1-v) :=
    D.prefixSum _ k _ (by change 10^k-1-v < 10^k;unfold v;omega)
  have comp : D.s (10^k-1-v)+D.s v = 9*k := D.complement k v fit
  have first : (a-1)*10^k+10^k = T := by
    rw [← Nat.succ_mul,show (a-1).succ = a by omega,← shape]
  have eq : (a-1)*10^k+(10^k-1-v) = z.toNat := by
    unfold v dist at *
    omega
  rw [eq,D.small (a-1) (by change _ < 10;omega)] at split
  change D.s z.toNat+D.s v+1 = a+9*k
  omega

private def LastTrack (k T a i : Nat) (z : Int) :=
  z < (T:Int) → ∃ j x, x ≤ width k ∧ Stamp 6 0 a j x ∧ Track 0 a j x i (dist T z)

set_option maxHeartbeats 2400000 in
private theorem lastPeak (big : 1111 ≤ k) (pos : 1 ≤ a) (time : i ≤ 10^k) {z : Int}
    (track : LastTrack k T a i z) : dist T z ≤ cap k := by
  by_cases below : z < (T:Int)
  · obtain ⟨j,x,low,tag,p⟩ := track below
    exact (PairCycle.longFloor (by omega : 3 ≤ k/40) (by omega : 2*(k/40)+10 ≤ k)
      (.inr ⟨rfl,pos⟩) time low tag p).1
  unfold dist;omega

set_option maxHeartbeats 2400000 in
private theorem lastTrack (r : Ribbon k T K e y) (shape : T = a*10^k)
    (digit : 1 ≤ a ∧ a ≤ 9) (small : dist T (y (10^k)) ≤ width k) (time : i ≤ 10^k) :
    LastTrack k T a i (y (10^k-i)) := by
  have big := r.data.big
  obtain ⟨room,_,peak,fit⟩ := lastRoom big
  induction i with
  | zero =>
    intro below
    exact ⟨_,_,small,lastStamp r shape time below,.start⟩
  | succ i ih =>
    have old := ih (by omega)
    have bound := lastPeak big digit.1 (by omega : i ≤ 10^k) old
    have pivot := r.data.range.1
    let z := y (10^k-i)
    let w := y (10^k-(i+1))
    have pos : 0 ≤ z := by unfold z;unfold dist at bound;omega
    have step : w = z+D.s z.toNat+1-D.s (10^k-(i+1)) := by
      have h := r.step (10^k-(i+1)) (by omega)
      rw [tick,Nat.add_sub_cancel,show 10^k-(i+1)+1 = 10^k-i by omega,if_pos pos] at h
      exact h
    have cost : D.s (10^k-(i+1))+D.s i = 9*k := by
      rw [show 10^k-(i+1) = 10^k-1-i by omega]
      exact D.complement k i time
    intro below
    change w < (T:Int) at below
    by_cases high : (T:Int) ≤ z
    · refine ⟨_,_,?_,lastStamp r shape time below,.start⟩
      change dist T w ≤ width k
      unfold dist;omega
    have low : z < (T:Int) := by omega
    obtain ⟨j,x,hx,tag,p⟩ := old low
    have d := lastDigits shape digit low (by unfold z;omega)
    have eq : dist T w+D.s i+a = dist T z+D.s (dist T z) := by
      unfold dist at d ⊢
      omega
    refine ⟨j,x,hx,tag,.step p ?_ ?_⟩
    · change dist T w+D.s i+a ≤ dist T z+D.s (dist T z)+0
      omega
    change phase 0 a (i+1) (dist T w) = 2*phase 0 a i (dist T z)%9
    have := residue i
    have := residue (dist T z)
    unfold phase;omega

set_option maxHeartbeats 2400000 in
theorem last {k T K e : Nat} {y : Nat → Int} (r : Ribbon k T K e y)
    (small : dist T (y (10^k)) ≤ width k) :
    ∀ t ≤ 10^k, -(W (9*k-1):Int) ≤ y t-(T:Int) ∧ y t-(T:Int) ≤ (W (9*k-1):Int) := by
  intro t ht
  obtain ⟨a,shape,digit⟩ : ∃ a, T = a*10^k ∧ 1 ≤ a ∧ a ≤ 9 := by
    rcases r.data.kind with h|h
    · exact ⟨1,by rw [Nat.one_mul];exact h.2.1,by decide⟩
    exact ⟨9,h.2.1,by decide⟩
  have track := lastTrack r shape digit small (by omega : 10^k-t ≤ 10^k)
  rw [Nat.sub_sub_self ht] at track
  have bound := lastPeak r.data.big digit.1 (by omega : 10^k-t ≤ 10^k) track
  have := lastRoom r.data.big
  have := r.high t (by omega)
  unfold dist at bound
  omega

end Classification.Decimal.PairCycle.Sync

namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort (U W finish)

def SmallFinish := ∀ {k T K e : Nat} {y : Nat → Int},
  Ribbon k T K e y → dist T (y (10^k)) ≤ width k

set_option maxHeartbeats 2400000 in
theorem replay (small : SmallFinish) {k T K e : Nat} (g : Data k T K e)
    (old : PairCycle.Sort.Sync (9*k-1) 0) : PairCycle.Sort.Sync K e := by
  obtain ⟨v,join⟩ := old
  refine ⟨finish K e (offset k T) ((T:Int)+v),?_⟩
  intro x lo hi ph
  obtain ⟨y,r,eq⟩ := ribbon g lo hi ph
  have bounds := last r (small r)
  have room : W (9*k-1) < 10^k := D.powStrict (by have := g.big;omega : (9*k-1)/45 < k)
  obtain ⟨z,phase,output,whereZ⟩ := copy r (fun t ht => by have := bounds t ht;omega)
  have band := bounds _ (offsetTime g)
  have common := join z (by omega) (by omega) phase
  rw [eq,output,common]

set_option maxHeartbeats 2400000 in
private theorem firstIndex {m : Nat} (hm : 1111 ≤ m) :
    ∃ k, 10^100 ≤ k ∧ 9*k+1 = 10^m := by
  have := power m
  have : 10^102 ≤ 10^m := D.pow_mono (by omega : 102 ≤ m)
  exact ⟨10^m/9,by omega,by omega⟩

set_option maxHeartbeats 2400000 in
private theorem tower (small : SmallFinish) (n : Nat) :
    ∃ k, n ≤ k ∧ 10^100 ≤ k ∧ Shape k ∧ PairCycle.Sort.Sync (9*k-1) 0 := by
  induction n with
  | zero =>
    obtain ⟨k,large,eq⟩ := firstIndex (by decide : 1111 ≤ 1111)
    have t : Data 1111 (10^1111) (9*k-1) 0 := by
      refine ⟨Nat.le_refl _,.inl ⟨rfl,rfl,?_,rfl⟩⟩
      rw [← eq]
      omega
    exact ⟨k,Nat.zero_le _,large,.inl eq,replay small t seed⟩
  | succ n ih =>
    obtain ⟨k,lo,large,shape,old⟩ := ih
    have big : 1111 ≤ k := by omega
    have grow : k < 10^k := D.grows k
    have t : Data k (9*10^k) (9*10^k-1) 0 :=
      ⟨big,.inr ⟨shape,rfl,by omega,by decide⟩⟩
    exact ⟨10^k,by omega,by omega,.inr ⟨k,large,rfl⟩,replay small t old⟩

set_option maxHeartbeats 2400000 in
theorem cofinal (small : SmallFinish) : PairCycle.Sort.Cofinal := by
  intro L
  obtain ⟨k,lo,large,shape,old⟩ := tower small L
  have grow : k < 10^k := D.grows k
  have t : Data k (9*10^k) (9*10^k) 1 :=
    ⟨by omega,.inr ⟨shape,rfl,rfl,by decide⟩⟩
  exact ⟨10^k,by omega,replay small t old⟩

end Classification.Decimal.PairCycle.Sync

namespace Classification.Decimal.PairCycle.Sync
open Envelope (Track)

variable {k T K e B i x z : Nat} {y : Nat → Int}

set_option maxHeartbeats 2400000 in
theorem sizeWidth (hk : 1111 ≤ k) : 40*k ≤ width k ∧ 1000000 ≤ width k := by
  let p := k/40
  have big : 300*(p-1)+600 < 10^(p-1) := Reverse.growth D _ (by unfold p;omega)
  have d : 10^p = 10^(p-1)*10 := by rw [← Nat.pow_succ,show (p-1).succ = p by unfold p;omega]
  have large : 1000000 ≤ 10^p := D.pow_mono (by unfold p;omega : 6 ≤ p)
  change 40*k ≤ 10^p ∧ 1000000 ≤ 10^p
  have : k ≤ 40*p+39 := by unfold p;omega
  omega

set_option maxHeartbeats 2400000 in
theorem lateEnd (hk : 1111 ≤ k) (low : x ≤ 40*k) (lo : start k ≤ i)
    (tag : Stamp 6 0 0 i x) (path : Track 0 0 i x (9*10^k) z) : z ≤ width k := by
  let b := 2*(k/40)+10
  let n := 9*10^(k-b)-2
  have size : 3 ≤ k/40 ∧ 1 ≤ b ∧ b ≤ k := by unfold b;omega
  have pos : 0 < 10^(k-b) := D.pow_pos _
  have eq : start k+(n+1)*10^b = 9*10^k := by
    change 10^b+_ = _
    rw [Nat.add_comm,← Nat.succ_mul,show (n+1).succ = 9*10^(k-b) by unfold n;omega,
      Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel size.2.2]
  have blocks (t : Nat) (_ht : t ≤ n) :
      Block 6 0 0 (start k+t*10^b) (10^b) (0+t*0) (width k) (cap k) (width k) := by
    change Block 6 0 0 (10^b+t*10^b) _ _ _ _ _
    rw [Nat.add_comm (10^b),← Nat.succ_mul,Nat.mul_zero,Nat.zero_add]
    apply translate (n:=b) (c':=0) (d':=D.s (t+1)) size.2.1 _ _
      (longFloor size.1 (Nat.le_refl b) (.inr ⟨rfl,D.s_pos _ (by omega)⟩))
    · rw [D.s_zero,Nat.succ_eq_add_one];omega
    intro;omega
  have g := concat (R:=0) (by omega) blocks
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at g
  have := sizeWidth hk
  simpa only [Nat.zero_add] using (g lo (Nat.le_of_eq eq.symm) (by omega) tag path).2 eq.symm

set_option maxHeartbeats 2400000 in
theorem firstWord (g : Word k T K e B y) (typeB : T = 9*10^k) :
    20*dist T (y (B-T))+10^k ≤ 20*T := by
  have hk := g.data.big
  have big := g.data.grow
  have pow : 10^k = 10*10^(k-1) := by rw [← Nat.pow_succ',show (k-1).succ = k by omega]
  by_cases top : (T:Int) ≤ y (B-T)
  · unfold dist;omega
  have mid : inside T (y (B-T)) := ⟨g.nonnegative,by omega⟩
  obtain ⟨i,le,q,sm⟩ := g.portion (Nat.le_refl _) mid
  have small := g.smallStart q le sm
  by_cases done : i = T
  · subst i;omega
  have prev := g.terminal q (by omega)
  have lag := g.lastLag q (by omega)
  rw [typeB] at lag
  have lt : dist (9*10^k) (y (B-i)) ≤ 9*10^k-10^(k-1) := by rw [← typeB];omega
  have b := endLag (by omega : 96 ≤ k) lt lag
  rw [← typeB] at b
  omega

set_option maxHeartbeats 2400000 in
theorem secondWord (g : Word k T K e B y) (typeB : T = 9*10^k ∧ B = 10*10^k)
    (nonneg : 0 ≤ y B) (gap : 20*dist T (y B)+10^k ≤ 20*T) :
    dist T (y (B-T)) ≤ width k := by
  obtain ⟨i,t,a,b,c⟩ := launch g typeB nonneg gap
  obtain ⟨j,time,lim,neg⟩ := hit g t a b c
  by_cases top : (T:Int) ≤ y (B-T)
  · unfold dist;omega
  have mid : inside T (y (B-T)) := ⟨g.nonnegative,by omega⟩
  obtain ⟨l,le,q,sm⟩ := g.portion (Nat.le_refl _) mid
  have late : j < l := by
    by_cases early : l ≤ j
    · have := (q j early lim).1;omega
    omega
  have small := g.smallStart q le sm
  have path := Envelope.fromPath (g.part q le (Nat.le_refl _))
  have tag := ofTag (.inr rfl) (g.tag le (q _ (Nat.le_refl _) le))
  rw [typeB.1] at path tag small ⊢
  exact lateEnd g.data.big (by omega : dist (9*10^k) (y (B-l)) ≤ 40*k) (by omega) tag path

set_option maxHeartbeats 2400000 in
theorem shortWord (g : Word k T K e B y) (typeB : T = 10^k) :
    dist T (y (B-T)) ≤ width k := by
  have hk := g.data.big
  have size := sizeWidth hk
  have kEq : k = 1111 := by have := g.data.kind;have := g.data.grow;omega
  by_cases top : (T:Int) ≤ y (B-T)
  · unfold dist;omega
  have mid : inside T (y (B-T)) := ⟨g.nonnegative,by omega⟩
  obtain ⟨i,le,q,sm⟩ := g.portion (Nat.le_refl _) mid
  have small := g.smallStart q le sm
  by_cases done : i = T
  · subst i;omega
  have prev := g.terminal q (by omega)
  have lag := g.lastLag q (by omega)
  rw [typeB] at lag small
  have actual : dist (10^k) (y (B-i)) ≤ 40000 := by omega
  have b := fixedGap (by omega : 6 ≤ k) actual lag
  rw [← typeB] at b
  omega

set_option maxHeartbeats 2400000 in
theorem smallFinish : SmallFinish := by
  intro k T K e y r
  rcases r.data.kind with a|a
  · have g : Word k T K e (2*10^k) y := ⟨r,.inl ⟨a.2.1,rfl⟩⟩
    have b := shortWord g a.2.1
    rwa [show 2*10^k-T = 10^k by have := a.2.1;omega] at b
  have eq := a.2.1
  have first : Word k T K e (19*10^k) y := ⟨r,.inr ⟨eq,.inl rfl⟩⟩
  have second : Word k T K e (10*10^k) y := ⟨r,.inr ⟨eq,.inr rfl⟩⟩
  have b := firstWord first eq
  have nonneg := first.nonnegative
  rw [show 19*10^k-T = 10*10^k by omega] at b nonneg
  have h := secondWord second ⟨eq,rfl⟩ nonneg b
  rwa [show 10*10^k-T = 10^k by omega] at h

end Classification.Decimal.PairCycle.Sync

namespace Classification

set_option maxHeartbeats 2400000 in
theorem Decimal.signedClocks : Decimal.PairCycle.Sort.Cofinal :=
  Decimal.PairCycle.Sync.cofinal Decimal.PairCycle.Sync.smallFinish

set_option maxHeartbeats 2400000 in
theorem decimalThree (e : Nat) : OneLabel 10 e 9 decLabel 3 :=
  Decimal.PairCycle.Sort.pair Decimal.signedClocks e

end Classification

/- 取 gcd(k, 9) 作为代表元，分别应用三个相遇定理。 -/

namespace Classification

theorem omaMeet [Fact OMA.R_mo_385747_R3.H1] (k : ℕ) (hk : 0 < k) : Meet 10 0 k (Nat.gcd k 9) := by
  have h := omaGcd k
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h|h|h
  · rw [h]
    exact Decimal.allUnits 0 k 1 (.inr hk) (.inr (by decide))
      (by rw [Nat.add_zero, decimalLabel, h]) (by decide)
  · rw [h]
    exact decimalThree 0 k 3 (.inr hk) (.inr (by decide))
      (by rw [Nat.add_zero, decimalLabel, h]) (by decide)
  · rw [h]
    have div : 9 ∣ k := h ▸ Nat.gcd_dvd_left k 9
    obtain ⟨i,j,e⟩ := Decimal.D.basin 0 k 9 (.inr hk) (.inr (by decide))
      ⟨0, by rw [Decimal.D.decimal, Nat.pow_zero, Nat.one_mul, Nat.add_zero]; exact div⟩
      ⟨0, by decide⟩
    exact ⟨i,j,(Gate.termIter Decimal.D 0 k i).trans
      (e.trans (Gate.termIter Decimal.D 0 9 j).symm)⟩

end Classification

theorem OMA.solution : OMA.R_mo_385747_R3.H2 := by
  intro bound k hk
  have : Fact OMA.R_mo_385747_R3.H1 := ⟨bound⟩
  obtain ⟨i, j, e⟩ := Classification.omaMeet k hk
  exact ⟨i, j, (Classification.omaTerm k i).symm.trans (e.trans (Classification.omaTerm _ j))⟩
