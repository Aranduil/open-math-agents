import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H3_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @KoukiHama
/-!
Joint image and lifting for product ratio four in length seven.

Write Z(T)=T^2-4, Q(T)=T(T^2-1)(T^2-9), F=ZQ. The folded fraction
Z(Y)/Z(X) also occurs in Julsgaard, Lemma 10.3 of
https://aixiv.online/pdf/2612.03214v1. See the fixed-modulus discussion at
https://github.com/T-Julsgaard/Erdos677/blob/a81ae3e2cba9c05200dad6be2e576f235a57fd03/src/research/RESEARCH.md
and the center and direction tables in the preceding ratio-four branch.
The claim concerns the indicated local tests, not a solution of the
integral equation or a proof of its separate reciprocity hypotheses.

* Normalize primitive directions in two disjoint charts. For a fixed
  center lift, both Z and Q congruences must hold. Check both inclusions
  between the test and the explicit supports in the kernel. Count the
  disjoint products 8*15*120 and 8*18*5, and their two projections.
* Each of the 166 local rows includes a derivative inverse, stable
  congruence data for the gcd of both Z values, and truncated lcm
  valuations. One-variable Taylor expansion lifts without a cutoff.
* Use 16 spare digits to survive cancellation of the actual gcd. CRT
  combines the three prime powers, together with the part coprime to 30
  of the required modulus, where both centers can be taken to be zero.
* The seven-term product divided by the lcm has period 60 and divides
  720. Work to modulus 720 times the requested precision. Choose the
  representatives with enough separation that their lcms are strictly
  different. Thus each class survives every such congruence test.

The tables are explicit witnesses. No external computation is assumed.
-/

namespace SievePoly
def F (x : ℕ) := x*(x^2-1)*(x^2-4)*(x^2-9)
end SievePoly

namespace RatioFour
abbrev Row := ℕ × ℕ × ℕ
def T2 : List Row := [
  (0,1,6),(0,3,6),(0,13,6),(0,15,6),(8,5,6),(8,7,6),
  (8,9,6),(8,11,6)]

def T3 : List Row := [
  (0,0,11),(0,3,11),(0,6,11),(1,1,12),(1,2,13),(1,7,11),
  (1,8,15),(2,1,9),(2,2,12),(2,7,15),(2,8,15),(3,0,11),
  (3,3,11),(3,6,11),(6,0,11),(6,3,11),(6,6,11),(7,1,15),
  (7,2,15),(7,7,8),(7,8,13),(8,1,15),(8,2,11),(8,7,9),
  (8,8,8)]

def T5 : List Row := [
  (0,0,13),(0,1,12),(0,24,12),(1,0,12),(1,1,1),(1,24,0),
  (2,2,6),(2,3,9),(2,22,5),(2,23,4),(3,2,9),(3,3,2),
  (3,22,4),(3,23,5),(4,15,12),(4,19,1),(4,21,0),(5,9,12),
  (5,11,12),(5,20,13),(6,15,12),(6,19,0),(6,21,1),(7,8,4),
  (7,18,9),(8,7,4),(8,17,9),(9,5,12),(9,14,1),(9,16,0),
  (10,15,13),(10,19,12),(10,21,12),(11,5,12),(11,14,0),(11,16,1),
  (14,9,1),(14,11,0),(14,20,12),(15,4,12),(15,6,12),(15,10,13),
  (16,9,0),(16,11,1),(16,20,12),(17,8,9),(17,18,4),(18,7,9),
  (18,17,4),(19,4,1),(19,6,0),(19,10,12),(20,5,13),(20,14,12),
  (20,16,12),(21,4,0),(21,6,1),(21,10,12),(22,2,5),(22,3,4),
  (22,22,6),(22,23,9),(23,2,4),(23,3,5),(23,22,9),(23,23,2),
  (24,0,12),(24,1,0),(24,24,1)]

theorem inv125 {q : ℕ} (h : q%5 ≠ 0) : ∃ u, q*u ≡ 1 [MOD 125] := by
  have t : ∀ k : Fin 125, k.val%5 ≠ 0 → k.val*k.val^99%125=1 := by decide +kernel
  have r := t ⟨q%125,by omega⟩ (by change q%125%5 ≠ 0;omega)
  refine ⟨(q%125)^99,?_⟩
  exact ((Nat.mod_modEq q 125).symm.mul_right _).trans (show q%125*(q%125)^99 ≡ 1 [MOD 125] from r)

theorem inv9 {q : ℕ} (h : q%3 ≠ 0) : ∃ u, q*u ≡ 1 [MOD 9] := by
  have t : ∀ k : Fin 9, k.val%3 ≠ 0 → k.val*k.val^5%9=1 := by decide
  have r := t ⟨q%9,by omega⟩ (by change q%9%3 ≠ 0;omega)
  exact ⟨(q%9)^5,((Nat.mod_modEq q 9).symm.mul_right _).trans
    (show q%9*(q%9)^5 ≡ 1 [MOD 9] from r)⟩
end RatioFour

namespace SieveAux
theorem one_unit {p q l : ℕ} (cop : Nat.gcd q p = 1) (big : 1 < l)
    (bad : p % l = 0) : q % l ≠ 0 := by
  intro h
  have d := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (Nat.dvd_of_mod_eq_zero bad)
  rw [cop] at d
  exact Nat.ne_of_gt big (Nat.eq_one_of_dvd_one d)
end SieveAux

/- An integer version of a one-variable lift. The signed increments do not have
to be digits. The input derivative and its inverse are checked by exact equations. -/
namespace SieveLift

def F (x : ℤ) := x*(x^2-1)*(x^2-4)*(x^2-9)
def D (y : ℤ) := 7*y^6-70*y^4+147*y^2-36

theorem first (y w : ℤ) : ∃ A : ℤ, F (y+w) = F y + w * D y + w^2*A := by
  refine ⟨21*y^5+35*y^4*w+35*y^3*w^2+21*y^2*w^3+7*y*w^4+w^5
    -14*(10*y^3+10*y^2*w+5*y*w^2+w^3)+49*(3*y+w),?_⟩
  unfold F D
  ring

theorem second (y w : ℤ) : ∃ B : ℤ, D (y+w) = D y+w*B := by
  refine ⟨7*(6*y^5+15*y^4*w+20*y^3*w^2+15*y^2*w^3+6*y*w^4+w^5)
    -70*(4*y^3+6*y^2*w+4*y*w^2+w^3)+147*(2*y+w),?_⟩
  unfold D
  ring

def Seed (p x y z : ℤ) (r s : ℕ) : Prop :=
  s < r ∧ ∃ e t m : ℤ, F y - 4*F x = p^(r+s)*e ∧ D y=p^s*t ∧ t*z=1+p*m

theorem step {p x y z : ℤ} {r s : ℕ} (h : Seed p x y z r s) :
    ∃ Y, p^r ∣ Y-y ∧ Seed p x Y z (r+1) s := by
  obtain ⟨sr,e,t,m,res,dy,inv⟩ := h
  let k := r-(s+1)
  have up : p^r = p^s*p*p^k := by
    rw [←pow_succ,←pow_add,show s+1+k=r by unfold k;omega]
  let a := -e*z
  let w := p^r*a
  obtain ⟨A,u⟩ := first y w
  obtain ⟨B,v⟩ := second y w
  refine ⟨y+w,⟨a,by rw [add_sub_cancel_left]⟩,by omega,
    -e*m+p^k*a^2*A,t+p*p^k*a*B,m+p^k*a*B*z,?_,?_,?_⟩
  · rw [u,show r+1+s=r+s+1 by omega,pow_succ]
    have d : F y=4*F x+p^(r+s)*e := by linarith
    have b : e+a*t = -p*(e*m) := by
      unfold a
      rw [show -e*z*t = -e*(t*z) by ring,inv]
      ring
    calc
      _ = p^(r+s)*(e+a*t) + p^r*p^r*a^2*A := by
        rw [d,dy,pow_add];unfold w;ring
      _ = _ := by rw [b];simp only [pow_add,pow_one,up];ring
  · rw [v,dy];unfold w;rw [up];ring
  · rw [add_mul,inv];ring

theorem unlimited {p x y z : ℤ} {r s : ℕ} (h : Seed p x y z r s) (n : ℕ) :
    ∃ Y, p^r ∣ Y-y ∧ p^(r+n+s) ∣ F Y - 4*F x := by
  suffices ∃ Y, p^r ∣ Y-y ∧ Seed p x Y z (r+n) s by
    obtain ⟨Y,a,_,e,t,m,b,_⟩ := this
    exact ⟨Y,a,e,b⟩
  induction n with
  | zero => exact ⟨y,by simp,h⟩
  | succ n ih =>
    obtain ⟨T,ht,st⟩ := ih
    obtain ⟨Y,u,b⟩ := step st
    have d : p^r ∣ Y-T := (pow_dvd_pow p (by omega : r ≤ r+n)).trans u
    exact ⟨Y,by rw [show Y-y=(Y-T)+(T-y) by ring];exact Int.dvd_add d ht,b⟩

end SieveLift

/- Explicit lift certificates for all 166 local incidences. -/
namespace SieveLift
structure Row where
  p : ℕ
  d : ℕ
  h : ℕ
  tag : ℕ
  x₀ : ℕ
  y₀ : ℕ
  a : ℕ
  b : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  r : ℕ
  s : ℕ
  g : ℕ
  top : ℕ

def peak (m x : ℕ) : ℕ :=
  ((List.range 7).map (fun i => Nat.gcd m (x-3+i))).foldl max 1

def residue (p x y z : ℤ) (r s : ℕ) : Bool :=
  let e := (F y-4*F x)/p^(r+s)
  let t := D y/p^s
  let m := (t*z-1)/p
  decide (s < r ∧ F y-4*F x=p^(r+s)*e ∧ D y=p^s*t ∧ t*z=1+p*m)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem residue_sound {p x y z : ℤ} {r s : ℕ} (h : residue p x y z r s = true) :
    Seed p x y z r s := by
  unfold residue at h
  dsimp only at h
  obtain ⟨a,b⟩ := of_decide_eq_true h
  exact ⟨a,(F y-4*F x)/p^(r+s),D y/p^s,((D y/p^s)*z-1)/p,b⟩

def stable (w : Row) : Bool :=
  let m := w.p^w.r
  let G := w.p^w.g
  let Z := w.x^2-4
  let W := w.y^2-4
  decide (4 ≤ w.x ∧ 4 ≤ w.y ∧ w.x < m ∧ w.y < m ∧
    w.x%w.d=w.x₀ ∧ w.y%w.d=w.y₀ ∧ m%w.d=0 ∧
    ((w.b=1 ∧ w.a<w.h) ∨ (w.a=1 ∧ w.b<w.h ∧ w.b%w.p=0)) ∧
    w.top<w.r ∧ peak m w.x=w.p^w.top ∧ peak m w.y=w.p^w.top ∧
    Nat.gcd (Nat.gcd Z W) m=G ∧ m%(G*w.h)=0 ∧
    (Z*w.a)%(G*w.h)=(W*w.b)%(G*w.h))

def ok (w : Row) := residue w.p w.x w.y w.z w.r w.s && stable w
def sample : List Row := [
  ⟨2, 16, 128, 6, 0, 1, 1, 44, 4096, 4097, 1, 13, 4, 0, 12⟩,
  ⟨2, 16, 128, 6, 0, 3, 1, 76, 4096, 4099, 1, 13, 4, 0, 12⟩,
  ⟨2, 16, 128, 6, 0, 13, 1, 76, 4096, 4093, 1, 13, 4, 0, 12⟩,
  ⟨2, 16, 128, 6, 0, 15, 1, 44, 4096, 4095, 1, 13, 4, 0, 12⟩,
  ⟨2, 16, 128, 6, 8, 5, 1, 76, 8, 101, 1, 7, 4, 0, 3⟩,
  ⟨2, 16, 128, 6, 8, 7, 1, 44, 8, 311, 1, 9, 4, 0, 3⟩,
  ⟨2, 16, 128, 6, 8, 9, 1, 44, 8, 25, 1, 8, 4, 0, 3⟩,
  ⟨2, 16, 128, 6, 8, 11, 1, 76, 8, 331, 1, 9, 4, 0, 3⟩,
  ⟨3, 9, 9, 11, 0, 0, 1, 1, 2187, 2187, 2, 8, 2, 0, 7⟩,
  ⟨3, 9, 9, 11, 0, 3, 1, 1, 2187, 2190, 2, 8, 2, 0, 7⟩,
  ⟨3, 9, 9, 11, 0, 6, 1, 1, 2187, 2184, 2, 8, 2, 0, 7⟩,
  ⟨3, 9, 9, 11, 1, 7, 0, 1, 2188, 4372, 2, 8, 1, 1, 7⟩,
  ⟨3, 9, 9, 11, 1, 7, 3, 1, 19, 7, 2, 3, 1, 1, 2⟩,
  ⟨3, 9, 9, 11, 1, 7, 6, 1, 10, 16, 2, 3, 1, 1, 2⟩,
  ⟨3, 9, 9, 11, 3, 0, 1, 1, 2190, 2187, 2, 8, 2, 0, 7⟩,
  ⟨3, 9, 9, 11, 3, 3, 1, 1, 2190, 2190, 2, 8, 2, 0, 7⟩,
  ⟨3, 9, 9, 11, 3, 6, 1, 1, 2190, 2184, 2, 8, 2, 0, 7⟩,
  ⟨3, 9, 9, 11, 6, 0, 1, 1, 6, 9, 2, 3, 2, 0, 2⟩,
  ⟨3, 9, 9, 11, 6, 3, 1, 1, 6, 39, 2, 4, 2, 0, 2⟩,
  ⟨3, 9, 9, 11, 6, 6, 1, 1, 6, 276, 2, 6, 2, 0, 2⟩,
  ⟨3, 9, 9, 11, 8, 2, 0, 1, 26, 56, 2, 4, 1, 1, 3⟩,
  ⟨3, 9, 9, 11, 8, 2, 3, 1, 8, 20, 2, 3, 1, 1, 2⟩,
  ⟨3, 9, 9, 11, 8, 2, 6, 1, 17, 11, 2, 3, 1, 1, 2⟩,
  ⟨3, 9, 9, 15, 1, 8, 1, 1, 2188, 2186, 1, 8, 1, 1, 7⟩,
  ⟨3, 9, 9, 15, 1, 8, 4, 1, 10, 8, 1, 4, 1, 1, 2⟩,
  ⟨3, 9, 9, 15, 1, 8, 7, 1, 19, 44, 1, 4, 1, 1, 2⟩,
  ⟨3, 9, 9, 15, 2, 7, 2, 1, 20, 43, 2, 4, 1, 2, 2⟩,
  ⟨3, 9, 9, 15, 2, 7, 5, 1, 731, 2914, 2, 8, 1, 6, 6⟩,
  ⟨3, 9, 9, 15, 2, 7, 8, 1, 11, 7, 2, 4, 1, 2, 2⟩,
  ⟨3, 9, 9, 15, 2, 8, 1, 0, 2189, 4373, 1, 8, 1, 1, 7⟩,
  ⟨3, 9, 9, 15, 2, 8, 1, 3, 20, 8, 1, 3, 1, 1, 2⟩,
  ⟨3, 9, 9, 15, 2, 8, 1, 6, 11, 71, 1, 5, 1, 1, 2⟩,
  ⟨3, 9, 9, 15, 7, 1, 1, 0, 25, 55, 1, 4, 1, 1, 3⟩,
  ⟨3, 9, 9, 15, 7, 1, 1, 3, 7, 19, 1, 3, 1, 1, 2⟩,
  ⟨3, 9, 9, 15, 7, 1, 1, 6, 16, 145, 1, 5, 1, 1, 2⟩,
  ⟨3, 9, 9, 15, 7, 2, 2, 1, 7, 65, 2, 4, 1, 2, 2⟩,
  ⟨3, 9, 9, 15, 7, 2, 5, 1, 25, 110, 2, 5, 1, 3, 3⟩,
  ⟨3, 9, 9, 15, 7, 2, 8, 1, 16, 20, 2, 4, 1, 2, 2⟩,
  ⟨3, 9, 9, 15, 8, 1, 1, 1, 26, 28, 1, 4, 1, 1, 3⟩,
  ⟨3, 9, 9, 15, 8, 1, 4, 1, 17, 19, 1, 4, 1, 1, 2⟩,
  ⟨3, 9, 9, 15, 8, 1, 7, 1, 8, 64, 1, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 2, 3, 1, 0, 390627, 390628, 4, 9, 1, 1, 8⟩,
  ⟨5, 25, 125, 9, 2, 3, 1, 5, 602, 228, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 2, 3, 1, 10, 202, 78, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 2, 3, 1, 15, 52, 178, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 2, 3, 1, 20, 152, 528, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 2, 3, 1, 25, 502, 503, 4, 4, 1, 1, 3⟩,
  ⟨5, 25, 125, 9, 2, 3, 1, 30, 477, 103, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 2, 3, 1, 35, 77, 578, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 2, 3, 1, 40, 552, 53, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 2, 3, 1, 45, 27, 403, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 2, 3, 1, 50, 377, 378, 4, 4, 1, 1, 3⟩,
  ⟨5, 25, 125, 9, 2, 3, 1, 55, 352, 603, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 2, 3, 1, 60, 577, 453, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 2, 3, 1, 65, 427, 553, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 2, 3, 1, 70, 527, 278, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 2, 3, 1, 75, 252, 253, 4, 4, 1, 1, 3⟩,
  ⟨5, 25, 125, 9, 2, 3, 1, 80, 227, 478, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 2, 3, 1, 85, 452, 328, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 2, 3, 1, 90, 302, 428, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 2, 3, 1, 95, 402, 153, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 2, 3, 1, 100, 127, 128, 4, 4, 1, 1, 3⟩,
  ⟨5, 25, 125, 9, 2, 3, 1, 105, 102, 353, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 2, 3, 1, 110, 327, 203, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 2, 3, 1, 115, 177, 303, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 2, 3, 1, 120, 277, 28, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 3, 2, 0, 1, 390628, 390627, 1, 9, 1, 1, 8⟩,
  ⟨5, 25, 125, 9, 3, 2, 5, 1, 603, 2477, 1, 5, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 3, 2, 10, 1, 203, 202, 1, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 3, 2, 15, 1, 53, 52, 1, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 3, 2, 20, 1, 153, 777, 1, 5, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 3, 2, 25, 1, 503, 502, 1, 4, 1, 1, 3⟩,
  ⟨5, 25, 125, 9, 3, 2, 30, 1, 478, 2352, 1, 5, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 3, 2, 35, 1, 78, 77, 1, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 3, 2, 40, 1, 553, 552, 1, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 3, 2, 45, 1, 28, 652, 1, 5, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 3, 2, 50, 1, 378, 377, 1, 4, 1, 1, 3⟩,
  ⟨5, 25, 125, 9, 3, 2, 55, 1, 353, 2227, 1, 5, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 3, 2, 60, 1, 578, 577, 1, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 3, 2, 65, 1, 428, 427, 1, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 3, 2, 70, 1, 528, 1152, 1, 5, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 3, 2, 75, 1, 253, 252, 1, 4, 1, 1, 3⟩,
  ⟨5, 25, 125, 9, 3, 2, 80, 1, 228, 2102, 1, 5, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 3, 2, 85, 1, 453, 452, 1, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 3, 2, 90, 1, 303, 302, 1, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 3, 2, 95, 1, 403, 1027, 1, 5, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 3, 2, 100, 1, 128, 127, 1, 4, 1, 1, 3⟩,
  ⟨5, 25, 125, 9, 3, 2, 105, 1, 103, 1977, 1, 5, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 3, 2, 110, 1, 328, 327, 1, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 3, 2, 115, 1, 178, 177, 1, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 3, 2, 120, 1, 278, 902, 1, 5, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 7, 18, 6, 1, 107, 493, 2, 4, 1, 1, 1⟩,
  ⟨5, 25, 125, 9, 7, 18, 31, 1, 82, 518, 2, 4, 1, 1, 1⟩,
  ⟨5, 25, 125, 9, 7, 18, 56, 1, 57, 543, 2, 4, 1, 1, 1⟩,
  ⟨5, 25, 125, 9, 7, 18, 81, 1, 32, 568, 2, 4, 1, 1, 1⟩,
  ⟨5, 25, 125, 9, 7, 18, 106, 1, 7, 593, 2, 4, 1, 1, 1⟩,
  ⟨5, 25, 125, 9, 8, 17, 16, 1, 33, 317, 3, 4, 1, 1, 1⟩,
  ⟨5, 25, 125, 9, 8, 17, 41, 1, 58, 292, 3, 4, 1, 1, 1⟩,
  ⟨5, 25, 125, 9, 8, 17, 66, 1, 83, 267, 3, 4, 1, 1, 1⟩,
  ⟨5, 25, 125, 9, 8, 17, 91, 1, 108, 242, 3, 4, 1, 1, 1⟩,
  ⟨5, 25, 125, 9, 8, 17, 116, 1, 8, 342, 3, 4, 1, 1, 1⟩,
  ⟨5, 25, 125, 9, 17, 8, 16, 1, 92, 183, 3, 4, 1, 1, 1⟩,
  ⟨5, 25, 125, 9, 17, 8, 41, 1, 67, 208, 3, 4, 1, 1, 1⟩,
  ⟨5, 25, 125, 9, 17, 8, 66, 1, 42, 233, 3, 4, 1, 1, 1⟩,
  ⟨5, 25, 125, 9, 17, 8, 91, 1, 17, 258, 3, 4, 1, 1, 1⟩,
  ⟨5, 25, 125, 9, 17, 8, 116, 1, 117, 158, 3, 4, 1, 1, 1⟩,
  ⟨5, 25, 125, 9, 18, 7, 6, 1, 18, 7, 2, 4, 1, 1, 1⟩,
  ⟨5, 25, 125, 9, 18, 7, 31, 1, 43, 607, 2, 4, 1, 1, 1⟩,
  ⟨5, 25, 125, 9, 18, 7, 56, 1, 68, 582, 2, 4, 1, 1, 1⟩,
  ⟨5, 25, 125, 9, 18, 7, 81, 1, 93, 557, 2, 4, 1, 1, 1⟩,
  ⟨5, 25, 125, 9, 18, 7, 106, 1, 118, 532, 2, 4, 1, 1, 1⟩,
  ⟨5, 25, 125, 9, 22, 23, 0, 1, 622, 623, 1, 5, 1, 1, 4⟩,
  ⟨5, 25, 125, 9, 22, 23, 5, 1, 22, 1273, 1, 5, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 22, 23, 10, 1, 422, 423, 1, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 22, 23, 15, 1, 572, 573, 1, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 22, 23, 20, 1, 472, 2973, 1, 5, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 22, 23, 25, 1, 122, 123, 1, 4, 1, 1, 3⟩,
  ⟨5, 25, 125, 9, 22, 23, 30, 1, 147, 1398, 1, 5, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 22, 23, 35, 1, 547, 548, 1, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 22, 23, 40, 1, 72, 73, 1, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 22, 23, 45, 1, 597, 3098, 1, 5, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 22, 23, 50, 1, 247, 248, 1, 4, 1, 1, 3⟩,
  ⟨5, 25, 125, 9, 22, 23, 55, 1, 272, 1523, 1, 5, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 22, 23, 60, 1, 47, 48, 1, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 22, 23, 65, 1, 197, 198, 1, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 22, 23, 70, 1, 97, 2598, 1, 5, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 22, 23, 75, 1, 372, 373, 1, 4, 1, 1, 3⟩,
  ⟨5, 25, 125, 9, 22, 23, 80, 1, 397, 1648, 1, 5, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 22, 23, 85, 1, 172, 173, 1, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 22, 23, 90, 1, 322, 323, 1, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 22, 23, 95, 1, 222, 2723, 1, 5, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 22, 23, 100, 1, 497, 498, 1, 4, 1, 1, 3⟩,
  ⟨5, 25, 125, 9, 22, 23, 105, 1, 522, 1773, 1, 5, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 22, 23, 110, 1, 297, 298, 1, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 22, 23, 115, 1, 447, 448, 1, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 22, 23, 120, 1, 347, 2848, 1, 5, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 23, 22, 1, 0, 623, 622, 4, 5, 1, 1, 4⟩,
  ⟨5, 25, 125, 9, 23, 22, 1, 5, 23, 397, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 23, 22, 1, 10, 423, 547, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 23, 22, 1, 15, 573, 447, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 23, 22, 1, 20, 473, 97, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 23, 22, 1, 25, 123, 122, 4, 4, 1, 1, 3⟩,
  ⟨5, 25, 125, 9, 23, 22, 1, 30, 148, 522, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 23, 22, 1, 35, 548, 47, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 23, 22, 1, 40, 73, 572, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 23, 22, 1, 45, 598, 222, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 23, 22, 1, 50, 248, 247, 4, 4, 1, 1, 3⟩,
  ⟨5, 25, 125, 9, 23, 22, 1, 55, 273, 22, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 23, 22, 1, 60, 48, 172, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 23, 22, 1, 65, 198, 72, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 23, 22, 1, 70, 98, 347, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 23, 22, 1, 75, 373, 372, 4, 4, 1, 1, 3⟩,
  ⟨5, 25, 125, 9, 23, 22, 1, 80, 398, 147, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 23, 22, 1, 85, 173, 297, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 23, 22, 1, 90, 323, 197, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 23, 22, 1, 95, 223, 472, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 23, 22, 1, 100, 498, 497, 4, 4, 1, 1, 3⟩,
  ⟨5, 25, 125, 9, 23, 22, 1, 105, 523, 272, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 23, 22, 1, 110, 298, 422, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 23, 22, 1, 115, 448, 322, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 9, 23, 22, 1, 120, 348, 597, 4, 4, 1, 1, 2⟩,
  ⟨5, 25, 125, 13, 0, 0, 1, 1, 390625, 1562500, 4, 9, 0, 0, 8⟩,
  ⟨5, 25, 125, 13, 5, 20, 1, 1, 5, 1895, 4, 5, 0, 0, 1⟩,
  ⟨5, 25, 125, 13, 10, 15, 1, 1, 10, 2540, 4, 5, 0, 0, 1⟩,
  ⟨5, 25, 125, 13, 15, 10, 1, 1, 15, 685, 4, 5, 0, 0, 1⟩,
  ⟨5, 25, 125, 13, 20, 5, 1, 1, 20, 1330, 4, 5, 0, 0, 1⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem tested : sample.length=166 ∧ sample.all ok=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem instances (w : Row) (hw : w ∈ sample) (N : ℕ) :
    stable w = true ∧ ∃ Y : ℤ, (w.p:ℤ)^w.r ∣ Y-w.y ∧
    (w.p:ℤ)^(w.r+N+w.s) ∣ F Y - 4*F w.x := by
  have t : ok w = true := List.all_eq_true.mp tested.2 w hw
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp t
  exact ⟨b,unlimited (residue_sound a) N⟩

end SieveLift

namespace SieveJoint
open Finset
open RatioFour

/- A support row keeps a center and a normalized direction together. -/
abbrev Vec := ℕ × ℕ × ℕ × ℕ

def point (w : SieveLift.Row) : Vec := (w.x₀,w.y₀,w.a,w.b)
def support (P t : ℕ) : Finset Vec :=
  ((SieveLift.sample.filter (fun w => w.p==P && w.tag==t)).map point).toFinset

def z (h x : ℕ) := x*x+h-4
def q5 (h x : ℕ) := x*(x*x+h-1)*(x*x+h-9)

def check (h x y a b : ℕ) : Bool :=
  (z h x*a)%h == (z h y*b)%h && (q5 h y*a)%h == (4*q5 h x*b)%h

/- First filter the small residues. Search the larger lifts only
for a remaining direction that has no recorded seed. -/
def validated (d h u v a b : ℕ) (C : Finset Vec) : Bool :=
  !check d u v a b || decide ((u,v,a,b) ∈ C) ||
    (List.range (h/d)).all fun i =>
      (List.range (h/d)).all fun j =>
        !check h (u+d*i) (v+d*j) a b

def test (P d h u v : ℕ) (C : Finset Vec) : Bool :=
  (List.range h).all fun a =>
    validated d h u v a 1 C &&
    (a%P != 0 || validated d h u v 1 a C)

def rowsGood (P d h t : ℕ) (L : List RatioFour.Row) : Bool :=
  L.all fun w => w.2.2 != t || test P d h w.1 w.2.1 (support P t)


set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem counts : (support 2 6).card=8 ∧ (support 3 11).card=15 ∧
    (support 3 15).card=18 ∧ (support 5 9).card=120 ∧ (support 5 13).card=5 := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem three : rowsGood 3 9 9 11 T3 = true ∧ rowsGood 3 9 9 15 T3 = true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem five : rowsGood 5 25 125 9 T5 = true ∧ rowsGood 5 25 125 13 T5 = true := by
  decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem two : rowsGood 2 16 128 6 T2 = true := by
  decide +kernel
end SieveJoint

namespace SieveJoint
open Finset
open RatioFour

def choice (P h a b : ℕ) : Prop :=
  (a<h ∧ b=1) ∨ (a=1 ∧ b<h ∧ b%P=0)

theorem tested {P d h u v a b : ℕ} {C : Finset Vec} (c : choice P h a b)
    (ok : test P d h u v C = true) : validated d h u v a b C = true := by
  unfold test at ok
  rcases c with ⟨lo,rfl⟩|⟨rfl,lo,dv⟩
  · exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok a (List.mem_range.mpr lo))).1
  · have s := List.all_eq_true.mp ok b (List.mem_range.mpr lo)
    simpa [dv] using (Bool.and_eq_true_iff.mp s).2

theorem digit (x : ℕ) {h d : ℕ} (dv : d ∣ h) (hd : 0<d) (hh : 0<h) :
    ∃ i<h/d, x % d + d*i=x%h := by
  refine ⟨x%h/d,?_,?_⟩
  · rw [Nat.div_lt_iff_lt_mul hd,Nat.div_mul_cancel dv]
    exact Nat.mod_lt _ hh
  · have a := Nat.mod_add_div (x%h) d
    rw [Nat.mod_mod_of_dvd x dv] at a
    exact a

theorem fromTable {P d h t x y a b : ℕ} {L : List RatioFour.Row}
    (dv : d ∣ h) (hd : 0<d) (hh : 0<h)
    (valid : rowsGood P d h t L = true)
    (row : (x%d,y%d,t) ∈ L) (c : choice P h a b)
    (sub : check d (x%d) (y%d) a b = true)
    (eq : check h (x%h) (y%h) a b = true) :
    (x%d,y%d,a,b) ∈ support P t := by
  have pass := List.all_eq_true.mp valid _ row
  simp only [bne_self_eq_false,Bool.false_or] at pass
  obtain ⟨i,hi,ei⟩ := digit x dv hd hh
  obtain ⟨j,hj,ej⟩ := digit y dv hd hh
  have t := tested c pass
  unfold validated at t
  by_contra hn
  rw [sub,Bool.not_true,decide_eq_false hn,Bool.false_or,Bool.false_or] at t
  have r := List.all_eq_true.mp (List.all_eq_true.mp t i (List.mem_range.mpr hi))
    j (List.mem_range.mpr hj)
  rw [ei,ej,eq] at r
  contradiction

def Q (t : ℕ) := t*(t^2-1)*(t^2-9)

theorem factor {x h k : ℕ} (hx : 4 ≤ x) (hh : 9 ≤ h) (hk : k ≤ 9) :
    (x%h)*(x%h)+h-k ≡ x^2-k [MOD h] := by
  have xx : 16 ≤ x^2 := Nat.pow_le_pow_left hx 2
  apply Nat.ModEq.add_right_cancel' k
  rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega),pow_two]
  simpa only [add_zero] using ((Nat.mod_modEq x h).mul (Nat.mod_modEq x h)).add
    (show h ≡ 0 [MOD h] from Nat.modEq_zero_iff_dvd.mpr dvd_rfl)

theorem qeval {x h : ℕ} (hx : 4 ≤ x) (hh : 9 ≤ h) :
    q5 h (x%h) ≡ Q x [MOD h] :=
  ((Nat.mod_modEq x h).mul (factor hx hh (by decide : 1 ≤ 9))).mul
    (factor hx hh (by decide : 9 ≤ 9))

theorem sound {x y h a b : ℕ} (hx : 4 ≤ x) (hy : 4 ≤ y) (hh : 9 ≤ h)
    (e : (x^2-4)*a ≡ (y^2-4)*b [MOD h]) (f : Q y*a ≡ 4*Q x*b [MOD h]) :
    check h (x%h) (y%h) a b = true := by
  have ez := ((factor hx hh (by decide : 4 ≤ 9)).mul_right a).trans
    (e.trans ((factor hy hh (by decide : 4 ≤ 9)).mul_right b).symm)
  have fq := ((qeval hy hh).mul_right a).trans (f.trans (((qeval hx hh).mul_left 4).mul_right b).symm)
  exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr ez,beq_iff_eq.mpr fq⟩

end SieveJoint

namespace SieveJoint
open Finset
open RatioFour

theorem inv128 {q : ℕ} (h : q%2 ≠ 0) : ∃ u, q*u ≡ 1 [MOD 128] := by
  have t : ∀ k : Fin 128, k.val%2 ≠ 0 → k.val*k.val^63%128=1 := by decide +kernel
  have r := t ⟨q%128,by omega⟩ (by change q%128%2 ≠ 0;omega)
  exact ⟨(q%128)^63, ((Nat.mod_modEq q 128).symm.mul_right _).trans
    (show q%128*(q%128)^63 ≡ 1 [MOD 128] from r)⟩

theorem normalize {P h p q : ℕ} (cop : Nat.gcd q p = 1) (gt : 1<P)
    (pos : 0<h) (dv : P∣h)
    (inv : ∀ {u : ℕ}, u%P≠0 → ∃ w, u*w ≡ 1 [MOD h]) :
    ∃ a b w : ℕ, choice P h a b ∧ p*w ≡ a [MOD h] ∧ q*w ≡ b [MOD h] := by
  by_cases test : q%P=0
  · obtain ⟨w,hw⟩ := inv (show p%P≠0 from fun z => SieveAux.one_unit cop gt z test)
    refine ⟨1,q*w%h,w,Or.inr ⟨rfl,Nat.mod_lt _ pos,?_⟩,hw,(Nat.mod_modEq _ _).symm⟩
    rw [Nat.mod_mod_of_dvd _ dv,Nat.mul_mod,test,zero_mul,Nat.zero_mod]
  obtain ⟨w,hw⟩ := inv test
  exact ⟨p*w%h,1,w,Or.inl ⟨Nat.mod_lt _ pos,rfl⟩,(Nat.mod_modEq _ _).symm,hw⟩

theorem scale {h p q w a b : ℕ} (pa : p*w ≡ a [MOD h]) (qb : q*w ≡ b [MOD h])
    {m n : ℕ} (e : m*p=n*q) : m*a ≡ n*b [MOD h] := by
  refine (pa.symm.mul_left m).trans (?_ : m*(p*w) ≡ n*b [MOD h])
  rw [←mul_assoc,e,mul_assoc]
  exact qb.mul_left n

def Match (d h x y p q : ℕ) (z : Vec) : Prop :=
  z.1=x%d ∧ z.2.1=y%d ∧ p*z.2.2.2 ≡ z.2.2.1*q [MOD h]

theorem member {P d h t x y p q : ℕ} {L : List RatioFour.Row}
    (hx : 4 ≤ x) (hy : 4 ≤ y)
    (cop : Nat.gcd q p=1)
    (ez : (x^2-4)*p=(y^2-4)*q) (eq : Q y*p=4*Q x*q)
    (gt : 1<P) (lo : 9≤d) (hi : 9≤h) (pd : P∣h) (dv : d∣h)
    (inv : ∀ {u : ℕ}, u%P≠0 → ∃ w, u*w ≡ 1 [MOD h])
    (valid : rowsGood P d h t L=true)
    (row : (x%d,y%d,t) ∈ L) :
    ∃ z ∈ support P t, Match d h x y p q z := by
  obtain ⟨a,b,w,c,pa,qb⟩ := normalize cop gt (by omega) pd inv
  have ze := scale pa qb ez
  have qe := scale pa qb eq
  have r := fromTable dv (by omega) (by omega) valid row c
    (sound hx hy lo (ze.of_dvd dv) (qe.of_dvd dv)) (sound hx hy hi ze qe)
  refine ⟨_,r,rfl,rfl,?_⟩
  change p*b ≡ a*q [MOD h]
  refine (qb.symm.mul_left p).trans ?_
  rw [show p*(q*w)=p*w*q by ring]
  exact pa.mul_right q

abbrev Key3 := Vec × Vec × Vec
def branch (i j : ℕ) : Finset Key3 := support 2 6 ×ˢ support 3 i ×ˢ support 5 j
def paired := branch 11 9 ∪ branch 15 13

theorem capacity : (branch 11 9).card=14400 ∧ (branch 15 13).card=720 ∧ paired.card=15120 := by
  have clash : ∀ a ∈ support 3 11, a ∉ support 3 15 := by decide +kernel
  have dj : Disjoint (branch 11 9) (branch 15 13) := by
    apply disjoint_left.mpr
    intro k l h
    exact clash k.2.1 (mem_product.mp (mem_product.mp l).2).1 (mem_product.mp (mem_product.mp h).2).1
  rw [paired,card_union_of_disjoint dj]
  obtain ⟨a,b,c,d,e⟩ := counts
  simp only [branch,card_product,a,b,c,d,e]
  decide

def hits (x y p q : ℕ) (k : Key3) : Prop :=
  Match 16 128 x y p q k.1 ∧ Match 9 9 x y p q k.2.1 ∧ Match 25 125 x y p q k.2.2

end SieveJoint

namespace ImageLC
open Finset
-- Credit: @aptimass for the interval identity.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/af620f069572d6b558430390b9fd5fd93a7d2f9c/reductions/Erdos677.erdos_677.R3.lean#L31-L38 (via LTS Wiki)
theorem interval_succ (n k : ℕ) :
    lcmInterval n (k + 1) = Nat.lcm (n + k + 1) (lcmInterval n k) := by
  have h : Ioc n (n + (k + 1)) = insert (n + k + 1) (Ioc n (n + k)) := by
    ext i
    simp only [mem_Ioc, mem_insert]
    omega
  simp only [lcmInterval, h, lcm_insert, id_eq]
  rfl

theorem gd {x y z : Nat} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    Nat.gcd x (Nat.lcm y z) = Nat.lcm (Nat.gcd x y) (Nat.gcd x z) := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_of_mul_dvd_mul_right (Nat.lcm_pos hx (Nat.lcm_pos hy hz))
    rw [Nat.gcd_mul_lcm, ← Nat.lcm_mul_left]
    apply Nat.lcm_dvd
    · rw [← Nat.gcd_mul_lcm x y]
      exact Nat.mul_dvd_mul (Nat.dvd_lcm_left _ _)
        (Nat.lcm_dvd_lcm_of_dvd_right x (Nat.dvd_lcm_left _ _))
    · rw [← Nat.gcd_mul_lcm x z]
      exact Nat.mul_dvd_mul (Nat.dvd_lcm_right _ _)
        (Nat.lcm_dvd_lcm_of_dvd_right x (Nat.dvd_lcm_right _ _))
  · exact Nat.lcm_dvd (Nat.gcd_dvd_gcd_of_dvd_right x (Nat.dvd_lcm_left _ _))
      (Nat.gcd_dvd_gcd_of_dvd_right x (Nat.dvd_lcm_right _ _))

def interval (u j : Nat) : Nat := Nat.rec (motive:=fun _ => Nat) 1 (fun i z => Nat.lcm z (u+i+1)) j
def prod7 (u j : Nat) : Nat := Nat.rec (motive:=fun _ => Nat) 1 (fun i z => z*(u+i+1)) j
def excess (u j : Nat) : Nat := Nat.rec (motive:=fun _ => Nat) 1 (fun i z => z * Nat.gcd (u+i+1) (interval 0 i)) j

theorem interval_step (r j : Nat) : interval r (j+1) = Nat.lcm (interval r j) (r+j+1) := rfl
theorem prod_step (r j : Nat) : prod7 r (j+1) = prod7 r j * (r+j+1) := rfl
theorem excess_step (r j : Nat) : excess r (j+1) = excess r j * Nat.gcd (r+j+1) (interval 0 j) := rfl
theorem align (r j : Nat) : lcmInterval r j = interval r j := by
  induction j with
  | zero => change lcmInterval r 0 = 1; simp [lcmInterval]
  | succ j ih => rw [interval_succ, ih, interval_step, Nat.lcm_comm]
theorem posI (n k : Nat) : 0 < interval n k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.lcm_pos ih (Nat.succ_pos _)

theorem mirror (n t k : Nat) :
    Nat.gcd (n+t+k+1) (interval n k) = Nat.gcd (n+t+k+1) (interval t k) := by
  have head (u j : Nat) : interval u (j+1) = Nat.lcm (interval (u+1) j) (u+1) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [interval_step u (j+1), ih, interval_step (u+1) j, show u+(j+1)+1 = u+1+j+1 by omega,
        Nat.lcm_assoc, Nat.lcm_comm (u+1), ← Nat.lcm_assoc]
  induction k generalizing n t with
  | zero => rfl
  | succ k ih =>
    rw [interval_step, head t k, gd (by omega) (posI _ _) (by omega),
      gd (by omega) (posI _ _) (by omega)]
    have h := ih n (t+1)
    rw [show n+(t+1)+k+1 = n+t+(k+1)+1 by omega] at h
    rw [h, ← Nat.gcd_self_sub_right (m:=n+t+(k+1)+1) (n:=n+k+1) (by omega),
      show n+t+(k+1)+1-(n+k+1) = t+1 by omega]

theorem product_excess (n k : Nat) : prod7 n k = excess n k * interval n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : Nat.gcd (n+k+1) (interval n k) = Nat.gcd (n+k+1) (interval 0 k) := mirror n 0 k
    rw [prod_step, ih, excess_step, interval_step, ← h,
      Nat.lcm_comm (interval n k), Nat.mul_assoc (excess n k) (Nat.gcd _ _),
      Nat.gcd_mul_lcm]
    ac_rfl

theorem per60 (n k : Nat) (hk : k ≤ 7) : excess n k = excess (n%60) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hd : ∀ j : Fin 7, interval 0 j.val ∣ 60 := by decide
    have h : interval 0 k ∣ 60 := hd ⟨k,by omega⟩
    have e : Nat.gcd (n+k+1) (interval 0 k) = Nat.gcd (n%60+k+1) (interval 0 k) := by
      rw [Nat.gcd_comm, Nat.gcd_comm (n%60+k+1), Nat.gcd_rec (interval 0 k) (n+k+1),
        Nat.gcd_rec (interval 0 k) (n%60+k+1), Nat.add_assoc n, Nat.add_assoc (n%60),
        Nat.add_mod n, Nat.add_mod (n%60), Nat.mod_mod_of_dvd n h]
    rw [excess_step,excess_step, ih (by omega),e]

theorem prod_eq (n : Nat) : ((fun x : Nat => x * (x^2-1) * (x^2-4) * (x^2-9)) (n+4)) = prod7 n 7 := by
  have h1 : (n+4)^2-1 = (n+3)*(n+5) := by
    have : (n+4)^2 = (n+3)*(n+5)+1 := by grind
    omega
  have h2 : (n+4)^2-4 = (n+2)*(n+6) := by
    have : (n+4)^2 = (n+2)*(n+6)+4 := by grind
    omega
  have h3 : (n+4)^2-9 = (n+1)*(n+7) := by
    have : (n+4)^2 = (n+1)*(n+7)+9 := by grind
    omega
  dsimp only
  rw [h1,h2,h3]
  change _ = 1*(n+1)*(n+2)*(n+3)*(n+4)*(n+5)*(n+6)*(n+7)
  rw [Nat.one_mul]
  ac_rfl

theorem local_gcd (p n j : ℕ) (hp : 0 < p) :
    Nat.gcd p (interval n j) = Nat.gcd p (interval (n%p) j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have pair : Nat.gcd p (n+j+1) = Nat.gcd p (n%p+j+1) := by
      rw [Nat.gcd_rec p (n+j+1),Nat.gcd_rec p (n%p+j+1),
        Nat.add_assoc n,Nat.add_assoc (n%p),Nat.mod_add_mod]
    rw [interval_step,interval_step,gd hp (posI _ _) (by omega),
      gd hp (posI _ _) (by omega), ih, pair]


end ImageLC

namespace SieveJoint
open Finset RatioFour

def c2 : List (ℕ × ℕ) := [(0,1),(0,3),(0,13),(0,15),(8,5),(8,7),(8,9),(8,11)]
def a3 : List (ℕ × ℕ) := [(0,0),(0,3),(0,6),(1,7),(3,0),(3,3),(3,6),(6,0),(6,3),(6,6),(8,2)]
def a5 : List (ℕ × ℕ) := [(2,3),(3,2),(7,18),(8,17),(17,8),(18,7),(22,23),(23,22)]
def b3 : List (ℕ × ℕ) := [(1,8),(2,7),(2,8),(7,1),(7,2),(8,1)]
def b5 : List (ℕ × ℕ) := [(0,0),(5,20),(10,15),(15,10),(20,5)]
def tagged (u v a b c d : ℕ) : Prop :=
  (u,v)∈c2 ∧ (((a,b)∈a3 ∧ (c,d)∈a5) ∨ ((a,b)∈b3 ∧ (c,d)∈b5))

def Z (x : ℕ) := x^2-4
def valid (P d h : ℕ) (w : Vec) : Prop :=
  choice P h w.2.2.1 w.2.2.2 ∧
  ∃ x y : ℕ, 4≤x ∧ 4≤y ∧ x%d=w.1 ∧ y%d=w.2.1 ∧
    Z x*w.2.2.1 ≡ Z y*w.2.2.2 [MOD h] ∧ Q y*w.2.2.1 ≡ 4*Q x*w.2.2.2 [MOD h]
def eligible (k : Key3) : Prop :=
  tagged k.1.1 k.1.2.1 k.2.1.1 k.2.1.2.1 k.2.2.1 k.2.2.2.1 ∧
    valid 2 16 128 k.1 ∧ valid 3 9 9 k.2.1 ∧ valid 5 25 125 k.2.2

def Lookup (P d h t : ℕ) (C : List (ℕ × ℕ)) (T : List RatioFour.Row) : Prop :=
  (∀ u ∈ C, (u.1,u.2,t) ∈ T) ∧
  (∀ w ∈ SieveLift.sample, w.p=P → w.tag=t → w.d=d ∧ w.h=h ∧ (w.x₀,w.y₀) ∈ C)
instance (P d h t : ℕ) (C : List (ℕ × ℕ)) (T : List RatioFour.Row) :
    Decidable (Lookup P d h t C T) := by unfold Lookup;infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2600000 in
theorem lookups :
    Lookup 2 16 128 6 c2 T2 ∧ Lookup 3 9 9 11 a3 T3 ∧ Lookup 3 9 9 15 b3 T3 ∧
    Lookup 5 25 125 9 a5 T5 ∧ Lookup 5 25 125 13 b5 T5 := by decide +kernel

/- Additional checks on the same 166 seeds. In particular the two
congruences use the same pair x,y and the same direction. -/
def geometry (w : SieveLift.Row) : Bool :=
  let M := w.p^w.r
  let G := w.p^w.g
  decide (4≤w.x ∧ 4≤w.y ∧ w.x%w.d=w.x₀ ∧ w.y%w.d=w.y₀ ∧
    ((w.a<w.h ∧ w.b=1) ∨ (w.a=1 ∧ w.b<w.h ∧ w.b%w.p=0)) ∧
    Z w.x*w.a ≡ Z w.y*w.b [MOD w.h] ∧ Q w.y*w.a ≡ 4*Q w.x*w.b [MOD w.h] ∧
    M%w.d=0 ∧ Nat.gcd (Nat.gcd (Z w.x) (Z w.y)) M=G ∧
    M%(G*w.h)=0 ∧ Z w.x*w.a ≡ Z w.y*w.b [MOD (G*w.h)] ∧
    w.top<w.r ∧ w.g<w.r ∧ w.r≤16 ∧
    Nat.gcd M (ImageLC.interval (w.x-4) 7)=w.p^w.top ∧
    Nat.gcd M (ImageLC.interval (w.y-4) 7)=w.p^w.top)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4800000 in
theorem seedGeometry : SieveLift.sample.all geometry=true := by decide +kernel

theorem findSeed {P d h t : ℕ} {C : List (ℕ × ℕ)} {T : List RatioFour.Row}
    {v : Vec} (ok : Lookup P d h t C T) (hv : v∈support P t) :
    ∃ w ∈ SieveLift.sample, w.p=P ∧ w.d=d ∧ w.h=h ∧ point w=v ∧ (w.x₀,w.y₀)∈C := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  obtain ⟨hm,a⟩ := List.mem_filter.mp hw
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp a
  have z := beq_iff_eq.mp p
  obtain ⟨r,s,u⟩ := ok.2 w hm z (beq_iff_eq.mp q)
  exact ⟨w,hm,z,r,s,rfl,u⟩

theorem certify {P d h t : ℕ} {C : List (ℕ × ℕ)} {T : List RatioFour.Row}
    {v : Vec} (ok : Lookup P d h t C T) (hv : v∈support P t) :
    (v.1,v.2.1)∈C ∧ valid P d h v := by
  obtain ⟨w,hw,rfl,rfl,rfl,rfl,c⟩ := findSeed ok hv
  have a : geometry w=true := List.all_eq_true.mp seedGeometry w hw
  unfold geometry at a
  dsimp only at a
  obtain ⟨x,y,u,v,h,b,e,_⟩ := of_decide_eq_true a
  exact ⟨c,h,w.x,w.y,x,y,u,v,b,e⟩

theorem necessary {P d h t : ℕ} {C : List (ℕ × ℕ)} {T : List RatioFour.Row}
    {v : Vec} (ok : Lookup P d h t C T) (hd : 9≤d) (hh : 9≤h) (dv : d∣h)
    (table : rowsGood P d h t T=true)
    (ctr : (v.1,v.2.1)∈C) (pass : valid P d h v) : v ∈ support P t := by
  obtain ⟨c,x,y,hx,hy,u,w,e,f⟩ := pass
  have row : (x%d,y%d,t)∈T := by rw [u,w];exact ok.1 _ ctr
  have r := fromTable dv (by omega) (by omega) table row c
    (sound hx hy hd (e.of_dvd dv) (f.of_dvd dv)) (sound hx hy hh e f)
  rw [u,w] at r
  exact r

end SieveJoint

namespace SieveJoint
open Finset RatioFour

theorem imageEq (k : Key3) : k ∈ paired ↔ eligible k := by
  obtain ⟨l,u,v,w,r⟩ := lookups
  simp only [paired,branch,mem_union,mem_product]
  constructor
  · rintro (⟨a,b,c⟩|⟨a,b,c⟩)
    · obtain ⟨x,i⟩ := certify l a
      obtain ⟨y,j⟩ := certify u b
      obtain ⟨z,t⟩ := certify w c
      exact ⟨⟨x,Or.inl ⟨y,z⟩⟩,i,j,t⟩
    · obtain ⟨x,i⟩ := certify l a
      obtain ⟨y,j⟩ := certify v b
      obtain ⟨z,t⟩ := certify r c
      exact ⟨⟨x,Or.inr ⟨y,z⟩⟩,i,j,t⟩
  · rintro ⟨⟨a,d⟩,i,j,t⟩
    have x := necessary l (by decide) (by decide) (by decide) two a i
    rcases d with ⟨b,c⟩|⟨b,c⟩
    · exact Or.inl ⟨x,necessary u (by decide) (by decide) (by decide) three.1 b j,
        necessary w (by decide) (by decide) (by decide) five.1 c t⟩
    · exact Or.inr ⟨x,necessary v (by decide) (by decide) (by decide) three.2 b j,
        necessary r (by decide) (by decide) (by decide) five.2 c t⟩

theorem includePoint (x y p q : ℕ) (hx : 4 ≤ x) (hy : 4 ≤ y)
    (cop : Nat.gcd q p=1) (ez : Z x*p=Z y*q) (ef : Q y*p=4*Q x*q)
    (tag : tagged (x%16) (y%16) (x%9) (y%9) (x%25) (y%25)) :
    ∃ k ∈ paired, hits x y p q k := by
  obtain ⟨l,u,v,w,r⟩ := lookups
  obtain ⟨a0,dis⟩ := tag
  obtain ⟨a,ha,ma⟩ := member hx hy cop ez ef (by decide) (by decide) (by decide)
    (by decide) (by decide) inv128 two (l.1 _ a0)
  rcases dis with ⟨b0,c0⟩|⟨b0,c0⟩
  · obtain ⟨b,hb,mb⟩ := member hx hy cop ez ef (by decide) (by decide) (by decide)
      (by decide) (by decide) inv9 three.1 (u.1 _ b0)
    obtain ⟨c,hc,mc⟩ := member hx hy cop ez ef (by decide) (by decide) (by decide)
      (by decide) (by decide) inv125 five.1 (w.1 _ c0)
    exact ⟨(a,b,c),mem_union.mpr (Or.inl (mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,hc⟩⟩)),ma,mb,mc⟩
  · obtain ⟨b,hb,mb⟩ := member hx hy cop ez ef (by decide) (by decide) (by decide)
      (by decide) (by decide) inv9 three.2 (v.1 _ b0)
    obtain ⟨c,hc,mc⟩ := member hx hy cop ez ef (by decide) (by decide) (by decide)
      (by decide) (by decide) inv125 five.2 (r.1 _ c0)
    exact ⟨(a,b,c),mem_union.mpr (Or.inr (mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,hc⟩⟩)),ma,mb,mc⟩

def Carries (P d h : ℕ) (v : Vec) : Prop :=
  ∃ w ∈ SieveLift.sample, w.p=P ∧ w.d=d ∧ w.h=h ∧ point w=v

theorem extract {P d h t : ℕ} {C : List (ℕ × ℕ)} {T : List RatioFour.Row}
    {v : Vec} (ok : Lookup P d h t C T) (hv : v∈support P t) :
    Carries P d h v := by
  obtain ⟨w,hw,a,b,c,e,_⟩ := findSeed ok hv
  exact ⟨w,hw,a,b,c,e⟩

theorem triple {k : Key3} (m : k ∈ paired) :
    Carries 2 16 128 k.1 ∧ Carries 3 9 9 k.2.1 ∧ Carries 5 25 125 k.2.2 := by
  obtain ⟨l,u,v,w,r⟩ := lookups
  simp only [paired,branch,mem_union,mem_product] at m
  rcases m with ⟨a,b,c⟩|⟨a,b,c⟩
  · exact ⟨extract l a,extract u b,extract w c⟩
  · exact ⟨extract l a,extract v b,extract r c⟩
end SieveJoint

namespace SieveJoint
open Finset
def xyPair (w : Vec) := (w.1,w.2.1)
def ray (w : Vec) := w.2.2
def project3 (f : Vec → ℕ × ℕ) (k : Key3) := (f k.1,f k.2.1,f k.2.2)
def column (f : Vec → ℕ × ℕ) (p t : ℕ) := (support p t).image f

theorem projectBranch (f : Vec → ℕ × ℕ) (i j : ℕ) :
    (branch i j).image (project3 f)=column f 2 6 ×ˢ column f 3 i ×ˢ column f 5 j := by
  ext ⟨x,y,z⟩
  simp only [branch,column,mem_image,mem_product]
  constructor
  · rintro ⟨⟨a,b,c⟩,⟨ha,hb,hc⟩,e⟩
    simp only [project3,Prod.mk.injEq] at e
    exact ⟨⟨a,ha,e.1⟩,⟨b,hb,e.2.1⟩,⟨c,hc,e.2.2⟩⟩
  · rintro ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩,⟨c,hc,ec⟩⟩
    exact ⟨(a,b,c),⟨ha,hb,hc⟩,by simp [project3,ea,eb,ec]⟩

theorem unionCount (A B C D E : Finset (ℕ × ℕ))
    (sep : Disjoint B D ∨ Disjoint C E) :
    ((A ×ˢ B ×ˢ C) ∪ (A ×ˢ D ×ˢ E)).card =
    A.card*(B.card*C.card) + A.card*(D.card*E.card) := by
  have both : Disjoint (A ×ˢ B ×ˢ C) (A ×ˢ D ×ˢ E) := by
    apply disjoint_left.mpr
    intro k h l
    obtain ⟨b,c⟩ := mem_product.mp (mem_product.mp h).2
    obtain ⟨y,z⟩ := mem_product.mp (mem_product.mp l).2
    exact sep.elim (fun t => disjoint_left.mp t b y) (fun t => disjoint_left.mp t c z)
  rw [card_union_of_disjoint both]
  simp only [card_product]

theorem productCount (f : Vec → ℕ × ℕ)
    (sep : Disjoint (column f 3 11) (column f 3 15) ∨
      Disjoint (column f 5 9) (column f 5 13)) :
    (paired.image (project3 f)).card =
    (column f 2 6).card*((column f 3 11).card*(column f 5 9).card) +
      (column f 2 6).card*((column f 3 15).card*(column f 5 13).card) := by
  have u := (image_union (f:=project3 f) (branch 11 9) (branch 15 13)).trans
    (congrArg₂ (fun S T => S ∪ T) (projectBranch f 11 9) (projectBranch f 15 13))
  exact (congrArg Finset.card u).trans (unionCount _ _ _ _ _ sep)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem projections :
    (paired.image (project3 xyPair)).card=944 ∧
    (paired.image (project3 ray)).card=498 := by
  have a : ∀ x ∈ column xyPair 3 11, x ∉ column xyPair 3 15 := by decide +kernel
  have b : ∀ x ∈ column ray 5 9, x ∉ column ray 5 13 := by decide +kernel
  have u : Disjoint (column xyPair 3 11) (column xyPair 3 15) :=
    disjoint_left.mpr (fun _ h => a _ h)
  have v : Disjoint (column ray 5 9) (column ray 5 13) :=
    disjoint_left.mpr (fun _ h => b _ h)
  exact ⟨(productCount xyPair (Or.inl u)).trans (by decide +kernel),
    (productCount ray (Or.inr v)).trans (by decide +kernel)⟩

theorem uniqueChart {P h a b c d : ℕ} (gt : 1<P) (dv : P∣h)
    (v : choice P h a b) (w : choice P h c d)
    (e : a*d ≡ c*b [MOD h]) : a=c ∧ b=d := by
  have reduce (x y : ℕ) (t : x*y ≡ 1 [MOD h]) (s : y%P=0) : False := by
    have r := t.of_dvd dv
    unfold Nat.ModEq at r
    rw [Nat.mul_mod,s,mul_zero,Nat.zero_mod,Nat.mod_eq_of_lt gt] at r
    contradiction
  rcases v with ⟨lo,rfl⟩|⟨rfl,lo,bt⟩ <;> rcases w with ⟨hi,rfl⟩|⟨rfl,hi,dt⟩
  · rw [mul_one,mul_one] at e
    unfold Nat.ModEq at e
    rw [Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt hi] at e
    exact ⟨e,rfl⟩
  · rw [one_mul] at e
    exact (reduce a d e dt).elim
  · rw [one_mul] at e
    exact (reduce c b e.symm bt).elim
  · rw [one_mul,one_mul] at e
    unfold Nat.ModEq at e
    rw [Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt hi] at e
    exact ⟨rfl,e.symm⟩
end SieveJoint

namespace SieveJoint
open Finset

theorem capOrder {p r i a : ℕ} (pp : p.Prime) (ha : 0<a)
    (low : i<r) (h : Nat.gcd (p^r) a=p^i) : a.factorization p=i := by
  have pos : 0 < p^r := pow_pos pp.pos _
  have t := congrArg (fun u : ℕ => u.factorization p) h
  rw [Nat.factorization_gcd pos.ne' ha.ne',Finsupp.inf_apply,
    Nat.factorization_pow_self pp,Nat.factorization_pow_self pp] at t
  change min r (a.factorization p)=i at t
  omega

theorem boundCap {p a i : ℕ} (pp : p.Prime) (ha : 0<a)
    (e : a.factorization p=i) (N : ℕ) :
    Nat.gcd (p^N) a ∣ p^i := by
  obtain ⟨v,_,z⟩ := (Nat.dvd_prime_pow pp).mp (Nat.gcd_dvd_left (p^N) a)
  have d := Nat.gcd_dvd_right (p^N) a
  rw [z] at d ⊢
  have l := (pp.pow_dvd_iff_le_factorization ha.ne').mp d
  exact pow_dvd_pow p (e ▸ l)

theorem divideMod {g m a b c h : ℕ} (pos : 0 < m)
    (bound : Nat.gcd m g ∣ c) (d : c*h∣m) (e : g*a ≡ g*b [MOD m]) :
    a ≡ b [MOD h] := by
  apply (Nat.ModEq.cancel_left_div_gcd pos e).of_dvd
  apply (Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left _ _)).mpr
  exact (Nat.mul_dvd_mul bound (dvd_refl h)).trans d

theorem gcdResidue {a b c d m : ℕ} (x : a ≡ c [MOD m]) (y : b ≡ d [MOD m]) :
    Nat.gcd (Nat.gcd a b) m=Nat.gcd (Nat.gcd c d) m := by
  rw [Nat.gcd_assoc,y.gcd_eq,←Nat.gcd_assoc,Nat.gcd_comm a d,
      Nat.gcd_assoc,x.gcd_eq,←Nat.gcd_assoc,Nat.gcd_comm d c]

theorem zz {x y h : ℕ} (hx : 4≤x) (hy : 4≤y) (eq : x ≡ y [MOD h]) :
    Z x ≡ Z y [MOD h] := by
  have a : 16 ≤ x^2 := Nat.pow_le_pow_left hx 2
  have b : 16 ≤ y^2 := Nat.pow_le_pow_left hy 2
  exact (eq.pow 2).sub (by omega : 4≤x^2) (by omega : 4≤y^2) (Nat.ModEq.refl 4)

theorem fcast {x : ℕ} (hx : 4≤x) : (SievePoly.F x : ℤ) = SieveLift.F (x:ℤ) := by
  have a : 16 ≤ x^2 := Nat.pow_le_pow_left hx 2
  unfold SievePoly.F SieveLift.F
  push_cast [Nat.cast_sub (show 9≤x^2 by omega),Nat.cast_sub (show 4≤x^2 by omega),
    Nat.cast_sub (show 1≤x^2 by omega)]
  rfl

theorem freduce {x y h : ℤ} (e : x ≡ y [ZMOD h]) :
    SieveLift.F x ≡ SieveLift.F y [ZMOD h] :=
  ((e.mul ((e.pow 2).sub (Int.ModEq.refl 1))).mul ((e.pow 2).sub (Int.ModEq.refl 4))).mul
    ((e.pow 2).sub (Int.ModEq.refl 9))

theorem chooseNat (x : ℤ) {m : ℕ} (pos : 0< m) :
    ∃ a : ℕ, (a:ℤ) ≡ x [ZMOD (m:ℤ)] := by
  have z : 0 < (m:ℤ) := by exact_mod_cast pos
  refine ⟨(x%(m:ℤ)).toNat,?_⟩
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ z.ne')]
  unfold Int.ModEq
  rw [Int.emod_emod]

theorem intervalCap {x n M : ℕ} (hx : 4≤x) (pos : 0<M)
    (e : n+4 ≡ x [MOD M]) :
    Nat.gcd M (lcmInterval n 7)=Nat.gcd M (ImageLC.interval (x-4) 7) := by
  have r : n ≡ x-4 [MOD M] := by
    apply Nat.ModEq.add_right_cancel' 4
    rw [Nat.sub_add_cancel hx]
    exact e
  rw [ImageLC.align,ImageLC.local_gcd M n _ pos,ImageLC.local_gcd M (x-4) _ pos]
  unfold Nat.ModEq at r
  rw [r]

theorem direction {u v a b p q g M G h : ℕ}
    (_pm : 0 < M) (ph : 0 < h) (pg : 0 < G)
    (cu : Z u=g*q) (cv : Z v=g*p)
    (cap : Nat.gcd M g=G) (dvd : G*h ∣ M)
    (matchEq : Z u*a ≡ Z v*b [MOD G*h]) : p*b ≡ a*q [MOD h] := by
  have bd : Nat.gcd (G*h) g ∣ G := by
    rw [← cap]
    apply Nat.dvd_gcd
    · rw [cap]
      exact (Nat.gcd_dvd_left _ _).trans dvd
    · exact Nat.gcd_dvd_right _ _
  apply divideMod (g:=g) (Nat.mul_pos pg ph) bd (dvd_refl _)
  rw [cu,cv,mul_assoc,mul_assoc,mul_comm q a] at matchEq
  exact matchEq.symm

theorem quotMod {x y p q g d N : ℕ} (pp : d.Prime)
    (z : Z x=g*q) (w : Z y=g*p) (pos : 0<g)
    (lo : g.factorization d≤16)
    (e : SievePoly.F y ≡ 4*SievePoly.F x [MOD d^(N+16)]) :
    Q y*p ≡ 4*Q x*q [MOD d^N] := by
  have bd := (boundCap pp pos rfl (N+16)).trans (pow_dvd_pow d lo)
  apply divideMod (g:=g) (pow_pos pp.pos _) bd
  · rw [←pow_add,Nat.add_comm]
  · have a : g*(Q y*p)=SievePoly.F y := by unfold Q SievePoly.F;unfold Z at w;rw [w];ring
    have b : g*(4*Q x*q)=4*SievePoly.F x := by unfold Q SievePoly.F;unfold Z at z;rw [z];ring
    rw [a,b]
    exact e
end SieveJoint

namespace SieveJoint
open Finset

def LocalData (P d h N : ℕ) (v : Vec) (n m : ℕ) : Prop :=
  SievePoly.F (m+4) ≡ 4*SievePoly.F (n+4) [MOD P^N] ∧
  (lcmInterval n 7).factorization P=(lcmInterval m 7).factorization P ∧
  ∀ p q g : ℕ, 0<g → Nat.gcd q p=1 → Z (n+4)=g*q → Z (m+4)=g*p →
    Match d h (n+4) (m+4) p q v ∧ Q (m+4)*p ≡ 4*Q (n+4)*q [MOD P^N]

theorem shifted {x y n m h : ℕ} {b : ℤ} (_pos : 0<h)
    (a : n+4 ≡ x [MOD h]) (c : m+4 ≡ y [MOD h]) (r : (y:ℤ) ≡ b [ZMOD (h:ℤ)])
    (e : (h:ℤ) ∣ SieveLift.F b-4*SieveLift.F x) :
    SievePoly.F (m+4) ≡ 4*SievePoly.F (n+4) [MOD h] := by
  have u := Int.natCast_modEq_iff.mpr a
  have t := (Int.natCast_modEq_iff.mpr c).trans r
  have q : 4*SieveLift.F x ≡ SieveLift.F b [ZMOD (h:ℤ)] := Int.modEq_iff_dvd.mpr e
  apply Int.natCast_modEq_iff.mp
  rw [Nat.cast_mul,Nat.cast_ofNat,fcast (by omega),fcast (by omega)]
  exact (freduce t).trans (q.symm.trans ((freduce u).symm.mul_left 4))

set_option maxHeartbeats 1200000 in
theorem localCell {P d h : ℕ} {v : Vec} (pp : P.Prime) (ph : 0<h)
    (row : Carries P d h v) (N : ℕ) :
    ∃ x y : ℕ, ∀ n m : ℕ, n+4 ≡ x [MOD P^(N+16)] →
      m+4 ≡ y [MOD P^(N+16)] → LocalData P d h N v n m := by
  obtain ⟨w,mem,rfl,rfl,rfl,rfl⟩ := row
  have cert : geometry w=true := List.all_eq_true.mp seedGeometry w mem
  unfold geometry at cert
  dsimp only at cert
  obtain ⟨hx,hy,x0,y0,_,_,_,dd,gg,hd,zw,tr,gr,r16,cx,cy⟩ := of_decide_eq_true cert
  let M := w.p^w.r
  let H := w.p^(N+16)
  let G := w.p^w.g
  have pm : 0<M := pow_pos pp.pos _
  have pg : 0<G := pow_pos pp.pos _
  have pos : 0<H := pow_pos pp.pos _
  have dvd : M∣H := pow_dvd_pow _ (by omega : w.r≤N+16)
  have ext : w.d∣M := Nat.dvd_of_mod_eq_zero dd
  have dgh : G*w.h∣M := Nat.dvd_of_mod_eq_zero hd
  obtain ⟨_,b,close,precision⟩ := SieveLift.instances w mem (N+16)
  obtain ⟨y,yy⟩ := chooseNat b pos
  have t : (w.y:ℤ) ≡ b [ZMOD (M:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    unfold M;push_cast;exact close
  have deep : (H:ℤ) ∣ SieveLift.F b-4*SieveLift.F w.x := by
    unfold H
    push_cast
    exact (pow_dvd_pow (w.p:ℤ) (by omega : N+16 ≤ w.r+(N+16)+w.s)).trans precision
  refine ⟨w.x,y,?_⟩
  intro n m xn ym
  have re := shifted pos xn ym yy deep
  have x : n+4 ≡ w.x [MOD M] := xn.of_dvd dvd
  have y' : m+4 ≡ w.y [MOD M] := (ym.of_dvd dvd).trans
    (Int.natCast_modEq_iff.mp ((yy.of_dvd (by exact_mod_cast dvd : (M:ℤ)∣(H:ℤ))).trans t.symm))
  have l := (intervalCap hx pm x).trans cx
  have r := (intervalCap hy pm y').trans cy
  have u : 0<lcmInterval n 7 := by rw [ImageLC.align];exact ImageLC.posI _ _
  have v' : 0<lcmInterval m 7 := by rw [ImageLC.align];exact ImageLC.posI _ _
  refine ⟨re.of_dvd (pow_dvd_pow _ (by omega : N≤N+16)),(capOrder pp u tr l).trans
    (capOrder pp v' tr r).symm,?_⟩
  intro p q g gp cop ex ey
  have a := zz (by omega) hx x
  have b' := zz (by omega) hy y'
  have order := (gcdResidue a b').trans gg
  rw [ex,ey,Nat.gcd_mul_left,cop,mul_one,Nat.gcd_comm g] at order
  have ord : g.factorization w.p=w.g := capOrder pp gp gr order
  have link : Z (n+4)*w.a ≡ Z (m+4)*w.b [MOD G*w.h] :=
    ((a.of_dvd dgh).mul_right w.a).trans (zw.trans ((b'.of_dvd dgh).mul_right w.b).symm)
  refine ⟨⟨?_,?_,direction pm ph pg ex ey order dgh link⟩,
    quotMod pp ex ey gp (ord.trans_le (by omega)) re⟩
  · exact x0.symm.trans (x.of_dvd ext).symm
  · exact y0.symm.trans (y'.of_dvd ext).symm

end SieveJoint

namespace SieveJoint

def modulus (N c : ℕ) := 2^N*(3^N*(5^N*c))
def Away (c : ℕ) := Nat.Coprime 2 c ∧ Nat.Coprime 3 c ∧ Nat.Coprime 5 c

theorem separate {D : ℕ} (pos : 0<D) :
    ∃ N c : ℕ, 0<c ∧ Away c ∧ 720*D ∣ modulus N c := by
  obtain ⟨i,a,u,t⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show 720*D≠0 by omega) 2 (by decide)
  have pa : a ≠ 0 := by intro e;rw [e,mul_zero] at t;omega
  obtain ⟨j,b,v,r⟩ := Nat.exists_eq_pow_mul_and_not_dvd pa 3 (by decide)
  have pb : b≠0 := by intro e;rw [e,mul_zero] at r;exact pa r
  obtain ⟨k,c,w,s⟩ := Nat.exists_eq_pow_mul_and_not_dvd pb 5 (by decide)
  have pc : 0<c := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at s;exact pb s)
  have d : c∣b := s.symm ▸ dvd_mul_left c (5^k)
  have f : b∣a := r.symm ▸ dvd_mul_left b (3^j)
  refine ⟨i+j+k,c,pc,⟨Nat.prime_two.coprime_iff_not_dvd.mpr (fun e => u (e.trans (d.trans f))),
    Nat.prime_three.coprime_iff_not_dvd.mpr (fun e => v (e.trans d)),
    (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr w⟩,?_⟩
  rw [t,r,s,modulus]
  exact Nat.mul_dvd_mul (pow_dvd_pow _ (by omega)) (Nat.mul_dvd_mul
    (pow_dvd_pow _ (by omega)) (Nat.mul_dvd_mul (pow_dvd_pow _ (by omega)) (dvd_refl c)))

theorem apart (N c : ℕ) (away : Away c) :
    Nat.Coprime (5^N) c ∧ Nat.Coprime (3^N) (5^N*c) ∧
    Nat.Coprime (2^N) (3^N*(5^N*c)) := by
  obtain ⟨u,v,w⟩ := away
  exact ⟨w.pow_left _,(((by decide : Nat.Coprime 3 5).pow_right N).mul_right v).pow_left _,
    (((by decide : Nat.Coprime 2 3).pow_right N).mul_right
      (((by decide : Nat.Coprime 2 5).pow_right N).mul_right u)).pow_left _⟩

theorem merge {N c a b : ℕ} (away : Away c)
    (u : a ≡ b [MOD 2^N]) (v : a ≡ b [MOD 3^N])
    (w : a ≡ b [MOD 5^N]) (s : a ≡ b [MOD c]) :
    a ≡ b [MOD modulus N c] := by
  obtain ⟨x,y,z⟩ := apart N c away
  exact (Nat.modEq_and_modEq_iff_modEq_mul z).mp ⟨u,
    (Nat.modEq_and_modEq_iff_modEq_mul y).mp ⟨v,
      (Nat.modEq_and_modEq_iff_modEq_mul x).mp ⟨w,s⟩⟩⟩

theorem crt (N c x y z : ℕ) (away : Away c) :
    ∃ a : ℕ, ∀ b : ℕ, b ≡ a [MOD modulus N c] →
      b ≡ x [MOD 2^N] ∧ b ≡ y [MOD 3^N] ∧ b ≡ z [MOD 5^N] ∧ c ∣ b := by
  obtain ⟨u,v,w⟩ := apart N c away
  obtain ⟨i,h₁,h₂⟩ := Nat.chineseRemainder u z 0
  obtain ⟨j,h₃,h₄⟩ := Nat.chineseRemainder v y i
  obtain ⟨a,h₅,h₆⟩ := Nat.chineseRemainder w x j
  refine ⟨a,?_⟩
  intro b eq
  obtain ⟨b₂,r⟩ := (Nat.modEq_and_modEq_iff_modEq_mul w).mpr eq
  obtain ⟨b₃,t⟩ := (Nat.modEq_and_modEq_iff_modEq_mul v).mpr (r.trans h₆)
  obtain ⟨b₅,s⟩ := (Nat.modEq_and_modEq_iff_modEq_mul u).mpr (t.trans h₄)
  exact ⟨b₂.trans h₅,b₃.trans h₃,b₅.trans h₁,Nat.modEq_zero_iff_dvd.mp (s.trans h₂)⟩

theorem largeRepresentatives (a b B L : ℕ) (pos : 0<L) :
    ∃ n m : ℕ, B≤n ∧ n+7≤ m ∧ m≤2*n ∧ 3*(n+7)≤2*(m+1) ∧
      n+4 ≡ a [MOD L] ∧ m+4 ≡ b [MOD L] := by
  let W := L*(B+100)
  have bound : B+100≤W :=
    (show B+100=1*(B+100) by simp).trans_le (Nat.mul_le_mul_right _ pos)
  have big : 100*L≤W := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have r := Nat.mod_lt a pos
  have t := Nat.mod_lt b pos
  have e (d z : ℕ) : z%L + d*W ≡ z [MOD L] := by
    have h : d*W ≡ 0 [MOD L] := Nat.modEq_zero_iff_dvd.mpr
      ((dvd_mul_right L (B+100)).trans (dvd_mul_left W d))
    simpa only [add_zero] using (Nat.mod_modEq z L).add h
  refine ⟨a%L+4*W-4,b%L+7*W-4,by omega,by omega,by omega,by omega,?_,?_⟩
  · rw [Nat.sub_add_cancel (by omega)];exact e _ _
  · rw [Nat.sub_add_cancel (by omega)];exact e _ _

end SieveJoint

namespace SieveJoint
open Finset ImageLC

set_option maxHeartbeats 1800000 in
theorem excessTable :
    (∀ i : Fin 60, 0<excess i.val 7 ∧ excess i.val 7 ∣ 720) ∧
    (∀ i : Fin 60, (i.val+4)%4=0 → ∀ j : Fin 60, (j.val+4)%2=1 →
      ((i.val+4)%3=0 ↔ (j.val+4)%3=0) → (i.val+j.val+8)%5=0 →
        excess j.val 7=4*excess i.val 7) := by decide +kernel

theorem excessOfTags {n m : ℕ}
    (tag : tagged ((n+4)%16) ((m+4)%16) ((n+4)%9) ((m+4)%9)
      ((n+4)%25) ((m+4)%25)) : excess m 7=4*excess n 7 := by
  have T : ∀ u ∈ c2, u.1%4=0 ∧ u.2%2=1 := by decide +kernel
  have U : ∀ u ∈ a3 ++ b3, (u.1%3=0 ↔ u.2%3=0) := by decide +kernel
  have V : ∀ u ∈ a5 ++ b5, (u.1+u.2)%5=0 := by decide +kernel
  obtain ⟨x,f⟩ := tag
  have a := T _ x
  have b := U (((n+4)%9),((m+4)%9)) (List.mem_append.mpr
    (f.elim (fun z => Or.inl z.1) (fun z => Or.inr z.1)))
  have c := V (((n+4)%25),((m+4)%25)) (List.mem_append.mpr
    (f.elim (fun z => Or.inl z.2) (fun z => Or.inr z.2)))
  dsimp only at a b c
  rw [per60 m 7 (by decide),per60 n 7 (by decide)]
  apply excessTable.2 ⟨n%60,by omega⟩ _ ⟨m%60,by omega⟩
  all_goals dsimp only <;> omega

theorem bounds (n k : ℕ) : (n+1)^k ≤ prod7 n k ∧ prod7 n k ≤ (n+k)^k := by
  induction k with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ k ih =>
    rw [prod_step,pow_succ,pow_succ]
    constructor
    · exact Nat.mul_le_mul ih.1 (by omega)
    · exact Nat.mul_le_mul (ih.2.trans (Nat.pow_le_pow_left (by omega) k)) (by omega)

theorem growth {n m : ℕ} (gap : 3*(n+7)≤2*(m+1)) :
    4*SievePoly.F (n+4)<SievePoly.F (m+4) := by
  have v := Nat.pow_le_pow_left gap 7
  rw [mul_pow,mul_pow] at v
  have u : 0 < (n+7)^7 := by positivity
  have z : 4*(n+7)^7 < (m+1)^7 := by norm_num at v;omega
  have a : SievePoly.F (n+4) = prod7 n 7 := prod_eq n
  have b : SievePoly.F (m+4) = prod7 m 7 := prod_eq m
  rw [a,b]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (bounds n 7).2)
    (lt_of_lt_of_le z (bounds m 7).1)

theorem compareLCM {D n m : ℕ} (pos : 0<D)
    (gap : 3*(n+7)≤2*(m+1)) (law : excess m 7=4*excess n 7)
    (hi : SievePoly.F (m+4) ≡ 4*SievePoly.F (n+4) [MOD 720*D]) :
    lcmInterval n 7 ≡ lcmInterval m 7 [MOD D] ∧ lcmInterval n 7<lcmInterval m 7 := by
  have a : SievePoly.F (n+4) = prod7 n 7 := prod_eq n
  have b : SievePoly.F (m+4) = prod7 m 7 := prod_eq m
  have mn := growth gap
  have info := excessTable.1 ⟨m%60,by omega⟩
  have h : 0<excess m 7 ∧ excess m 7 ∣ 720 := by
    rw [per60 m 7 (by decide)]
    exact info
  rw [a,b,product_excess,product_excess,←mul_assoc,←law] at mn hi
  rw [align,align]
  constructor
  · have t : excess m 7*interval n 7 ≡ excess m 7*interval m 7 [MOD excess m 7*D] :=
      hi.symm.of_dvd (Nat.mul_dvd_mul h.2 (dvd_refl D))
    have v := Nat.ModEq.cancel_left_div_gcd (Nat.mul_pos h.1 pos) t
    rw [Nat.gcd_eq_right (dvd_mul_right _ _), Nat.mul_div_cancel_left _ h.1] at v
    exact v
  · exact lt_of_mul_lt_mul_left mn (Nat.zero_le _)

end SieveJoint

namespace SieveJoint
open Finset

theorem realize {k : Key3} (hk : k∈paired)
    (D B : ℕ) (pos : 0<D) :
    ∃ n m c N : ℕ, B≤n ∧ n+7≤ m ∧ m≤2*n ∧ 3*(n+7)≤2*(m+1) ∧
      Away c ∧ 720*D ∣ modulus N c ∧ c∣n+4 ∧ c∣m+4 ∧
      LocalData 2 16 128 N k.1 n m ∧ LocalData 3 9 9 N k.2.1 n m ∧
      LocalData 5 25 125 N k.2.2 n m := by
  obtain ⟨N,c,pc,hc,d⟩ := separate pos
  obtain ⟨a,b,z⟩ := triple hk
  obtain ⟨x,y,t₂⟩ := localCell Nat.prime_two (by decide) a N
  obtain ⟨u,v,t₃⟩ := localCell Nat.prime_three (by decide) b N
  obtain ⟨r,s,t₅⟩ := localCell (by decide) (by decide) z N
  obtain ⟨A,hA⟩ := crt (N+16) c x u r hc
  obtain ⟨C,hC⟩ := crt (N+16) c y v s hc
  obtain ⟨n,m,lo,gap,hi,grow,n₀,m₀⟩ := largeRepresentatives A C B (modulus (N+16) c)
    (by unfold modulus;positivity)
  obtain ⟨n₂,n₃,n₅,cn⟩ := hA _ n₀
  obtain ⟨m₂,m₃,m₅,cm⟩ := hC _ m₀
  exact ⟨n,m,c,N,lo,gap,hi,grow,hc,d,cn,cm,
    t₂ n m n₂ m₂,t₃ n m n₃ m₃,t₅ n m n₅ m₅⟩

theorem freeOutside {c x y : ℕ} (dx : c∣x) (dy : c∣y) (p q : ℕ) :
    SievePoly.F y ≡ 4*SievePoly.F x [MOD c] ∧ Q y*p ≡ 4*Q x*q [MOD c] := by
  have f (u : ℕ) (e : c∣u) : c∣SievePoly.F u :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left e _) _) _
  have z (u : ℕ) (e : c∣u) : c∣Q u := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left e _) _
  exact ⟨(Nat.modEq_zero_iff_dvd.mpr (f y dy)).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (f x dx) 4)).symm,
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (z y dy) p)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (z x dx) 4) q)).symm⟩

theorem actualLaw {k : Key3} {n m p q : ℕ} (hk : k∈paired)
    (ok : hits (n+4) (m+4) p q k) :
    ImageLC.excess m 7=4*ImageLC.excess n 7 := by
  have a := ((imageEq k).mp hk).1
  obtain ⟨⟨e,f,_⟩,⟨g,h,_⟩,⟨i,j,_⟩⟩ := ok
  rw [e,f,g,h,i,j] at a
  exact excessOfTags a

def Persistent (k : Key3) : Prop :=
  ∀ D B : ℕ, 0<D → ∃ n m p q g : ℕ, B≤n ∧ n+7≤ m ∧ m≤2*n ∧
    Nat.gcd q p=1 ∧ Z (n+4)=g*q ∧ Z (m+4)=g*p ∧ hits (n+4) (m+4) p q k ∧
    SievePoly.F (m+4) ≡ 4*SievePoly.F (n+4) [MOD D] ∧
    Q (m+4)*p ≡ 4*Q (n+4)*q [MOD D] ∧
    (∀ r∈[2,3,5], (lcmInterval n 7).factorization r=(lcmInterval m 7).factorization r) ∧
    lcmInterval n 7 ≡ lcmInterval m 7 [MOD D] ∧ lcmInterval n 7 < lcmInterval m 7

set_option maxHeartbeats 900000 in
theorem survive (k : Key3) (hk : k∈paired) : Persistent k := by
  intro D B pos
  obtain ⟨n,m,c,N,lo,gap,hi,grow,hc,d,cn,cm,
    ⟨f₂,v₂,s₂⟩,⟨f₃,v₃,s₃⟩,⟨f₅,v₅,s₅⟩⟩ := realize hk D B pos
  let g := Nat.gcd (Z (n+4)) (Z (m+4))
  let q := Z (n+4)/g
  let p := Z (m+4)/g
  have a : 16 ≤ (n+4)^2 := Nat.pow_le_pow_left (Nat.le_add_left 4 n) 2
  have z : 0<Z (n+4) := by unfold Z;omega
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ z
  have cop : Nat.gcd q p=1 := Nat.gcd_div_gcd_div_gcd_of_pos_left z
  have u : Z (n+4)=g*q := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have v : Z (m+4)=g*p := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  obtain ⟨e₂,q₂⟩ := s₂ _ _ _ gp cop u v
  obtain ⟨e₃,q₃⟩ := s₃ _ _ _ gp cop u v
  obtain ⟨e₅,q₅⟩ := s₅ _ _ _ gp cop u v
  have hit : hits (n+4) (m+4) p q k := ⟨e₂,e₃,e₅⟩
  obtain ⟨fc,qc⟩ := freeOutside cn cm p q
  have fm := (merge hc f₂ f₃ f₅ fc).of_dvd d
  have qm := (merge hc q₂ q₃ q₅ qc).of_dvd d
  have val : ∀ r∈[2,3,5], (lcmInterval n 7).factorization r=(lcmInterval m 7).factorization r := by
    intro r hr
    simp at hr
    rcases hr with rfl|rfl|rfl
    · exact v₂
    · exact v₃
    · exact v₅
  exact ⟨n,m,p,q,g,lo,gap,hi,cop,u,v,hit,fm.of_mul_left 720,qm.of_mul_left 720,val,
    compareLCM pos grow (actualLaw hk hit) fm⟩

end SieveJoint

open SieveJoint

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem SieveJoint.exactImage : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H3_R1.H1 := by
  exact ⟨paired,capacity.2.2,projections.1,projections.2,imageEq,survive,includePoint⟩

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H3_R1.H1 := by
  exact SieveJoint.exactImage
