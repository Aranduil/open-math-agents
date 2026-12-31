import OMAReductions.R_arxiv_1801_04770_R2_H1_R2_H1_R1
import Mathlib

/-!
# Uniqueness for the product of two shifted fourth powers

Write a^4 - 2 and b^4 - 2 as the same squarefree integer times squares.
For an even common coefficient, use two Pell indices and their gcd.
After normalization by g = gcd(a,b), each remaining index gives a
square in the odd sequence starting at S = g^2, a multiple of four.

Four Jacobi symbols with denominators S P_b + 1 and S P_b - 1
transform together. A half-index factorization gives their initial
signs. If P_n is a square, the signed index is 1 modulo 16 and then
1 modulo arbitrarily high powers of three, unless it is divisible by
three. In that case the quotient at the triple index is 5 modulo 8
and its squarefree part would divide three. This also proves uniqueness
for the consecutive-coefficient equation with coefficient 8 times a square.

The odd common coefficient is covered by the earlier signed-index proof.
The result applies to every positive multiple of four as exponent.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/378933
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/395053

noncomputable section
namespace TwoLogs
open Set Real

/-! ## A pair of Jacobi symbols for a trace starting at a multiple of four

For odd n write (S + √D)^n / 2^((n-1)/2) = S P_n + Q_n √D with
D=S²-2. The four entries below have numerators P_n,Q_n and moduli
S P_b + 1, S P_b - 1. Only the plus signs in the first row are needed
to test for a square. All indices are signed.
-/
namespace OddTrace

def e8 (n : ℤ) : ℤ := if n%8=1 ∨ n%8=7 then 1 else -1
def e4 (n : ℤ) : ℤ := if n%4=1 then 1 else -1

lemma e8sq (n : ℤ) : e8 n*e8 n=1 := by unfold e8;split <;> norm_num

structure Grid (P Q M R : ℤ → ℤ → ℤ) : Prop where
  initial : ∀ b, b%2=1 → P 1 b=1 ∧ Q 1 b=1 ∧ M 1 b=1 ∧ R 1 b=1
  left : ∀ n b, n%2=1 → b%2=1 →
    P (-n) b=P n b ∧ Q (-n) b=Q n b ∧ M (-n) b=M n b ∧ R (-n) b= -R n b
  right : ∀ n b, n%2=1 → b%2=1 →
    P n (-b)=P n b ∧ Q n (-b)=Q n b ∧ M n (-b)=M n b ∧ R n (-b)=R n b
  up : ∀ n b, n%2=1 → b%2=1 →
    P (n+2*b) b=e8 b*Q n b ∧ Q (n+2*b) b=e8 b*P n b ∧
    M (n+2*b) b= -(e4 b*e8 b)*R n b ∧ R (n+2*b) b=e4 b*e8 b*M n b
  moveRight : ∀ n b, n%2=1 → b%2=1 →
    P n (b+2*n)=M n b ∧ Q n (b+2*n)=Q n b ∧
    M n (b+2*n)=P n b ∧ R n (b+2*n)=R n b

-- The elementary extension of a period to integer multiples is also
-- used in https://github.com/lefttosolve2/open-math-agents/pull/395053 .
lemma periods (f : ℤ → ℤ) (u x : ℤ) (hx : x%2=1) (hu : u%2=0)
    (h : ∀ i : ℤ, i%2=1 → f (i+u)=f i) (k : ℤ) : f (x+k*u)=f x := by
  have ho (j : ℤ) : (x+j*u)%2=1 := by
    rw [Int.add_emod,Int.mul_emod,hx,hu];norm_num
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_mul,one_mul,← add_assoc,h _ (ho _),ih]
  | pred n ih =>
    have hh := h _ (ho (-(n:ℤ)-1))
    rw [show x+(-(n:ℤ)-1)*u+u=x+(-(n:ℤ))*u by ring] at hh
    exact hh.symm.trans ih

variable {P Q M R : ℤ → ℤ → ℤ}

lemma Grid.shiftP (H : Grid P Q M R) {n b : ℤ} (hn : n%2=1) (hb : b%2=1) (k : ℤ) :
    P (n+k*(4*b)) b=P n b := by
  refine periods (fun i => P i b) (4*b) n hn (by omega) ?_ k
  intro i hi
  have h₁ := (H.up i b hi hb).2.1
  have h₂ := (H.up (i+2*b) b (by omega) hb).1
  rw [show i+2*b+2*b=i+4*b by ring,h₁,← mul_assoc,e8sq,one_mul] at h₂
  exact h₂

lemma Grid.moveQ (H : Grid P Q M R) {n b : ℤ} (hn : n%2=1) (hb : b%2=1) (k : ℤ) :
    Q n (b+k*(2*n))=Q n b :=
  periods (Q n) (2*n) b hb (by omega) (fun i h => (H.moveRight n i hn h).2.1) k

lemma Grid.moveP (H : Grid P Q M R) {n b : ℤ} (hn : n%2=1) (hb : b%2=1) (k : ℤ) :
    P n (b+k*(4*n))=P n b := by
  refine periods (P n) (4*n) b hb (by omega) ?_ k
  intro i hi
  have h := (H.moveRight n (i+2*n) hn (by omega)).1
  rw [show i+2*n+2*n=i+4*n by ring,(H.moveRight n i hn hi).2.2.1] at h
  exact h

lemma Grid.moveM (H : Grid P Q M R) {n b : ℤ} (hn : n%2=1) (hb : b%2=1) (k : ℤ) :
    M n (b+k*(4*n))=M n b := by
  refine periods (M n) (4*n) b hb (by omega) ?_ k
  intro i hi
  have h := (H.moveRight n (i+2*n) hn (by omega)).2.2.1
  rw [show i+2*n+2*n=i+4*n by ring,(H.moveRight n i hn hi).1] at h
  exact h

lemma Grid.at_one (H : Grid P Q M R) : P 3 1=1 ∧ Q 3 1=1 ∧ M 3 1= -1 := by
  have h := H.up 1 1 (by decide) (by decide)
  obtain ⟨a,b,c,d⟩ := H.initial 1 (by decide)
  norm_num [a,b,c,d,e8,e4] at h
  exact ⟨h.1,h.2.1,h.2.2.1⟩

lemma Grid.at_three (H : Grid P Q M R) {b : ℤ} (hb : b%2=1) (h : ¬3 ∣ b) :
    Q 3 b=1 := by
  have hh := H.at_one.2.1
  by_cases h₀ : b%6=1
  · obtain ⟨k,hk⟩ : (6:ℤ) ∣ b-1 := by omega
    rw [show b=1+k*(2*3) by omega,H.moveQ (by decide) (by decide),hh]
  have h₂ : b%6%2=1 := by rw [Int.emod_emod_of_dvd b (by decide : (2:ℤ) ∣ 6),hb]
  have h₃ : b%6%3 ≠ 0 := by
    rw [Int.emod_emod_of_dvd b (by decide : (3:ℤ) ∣ 6)]
    exact fun e => h (Int.dvd_of_emod_eq_zero e)
  have hh' : b%6=5 := by
    have h₄ := Int.emod_nonneg b (by decide : (6:ℤ)≠0)
    have h₅ := Int.emod_lt_of_pos b (by decide : (0:ℤ)<6)
    interval_cases b%6 <;> norm_num at * <;> contradiction
  obtain ⟨k,hk⟩ : (6:ℤ) ∣ b+1 := ⟨b/6+1,by omega⟩
  rw [show b= -1+k*(2*3) by omega,H.moveQ (by decide) (by decide),
    (H.right 3 1 (by decide) (by decide)).2.1,hh]

lemma Grid.three_left (H : Grid P Q M R) {b : ℤ} (hb : b%12=5 ∨ b%12=11) :
    P 3 b= (if b%12=5 then -1 else 1) := by
  have h₀ := H.at_one
  have h₁ := H.right 3 1 (by decide) (by decide)
  split_ifs with h
  · obtain ⟨k,hk⟩ : (12:ℤ) ∣ b-5 := by omega
    rw [show b= -1+2*3+k*(4*3) by omega,H.moveP (by decide) (by decide),
      (H.moveRight 3 (-1) (by decide) (by decide)).1,h₁.2.2.1,h₀.2.2]
  obtain ⟨k,hk⟩ : (12:ℤ) ∣ b+1 := by omega
  rw [show b= -1+k*(4*3) by omega,H.moveP (by decide) (by decide),h₁.1,h₀.1]

lemma Grid.three_right (H : Grid P Q M R) {b : ℤ} (hb : b%12=1 ∨ b%12=7) :
    M 3 b= (if b%12=1 then -1 else 1) := by
  have h₀ := H.at_one
  split_ifs with h
  · obtain ⟨k,hk⟩ : (12:ℤ) ∣ b-1 := by omega
    rw [show b=1+k*(4*3) by omega,H.moveM (by decide) (by decide),h₀.2.2]
  obtain ⟨k,hk⟩ : (12:ℤ) ∣ b-7 := by omega
  rw [show b=1+2*3+k*(4*3) by omega,H.moveM (by decide) (by decide),
    (H.moveRight 3 1 (by decide) (by decide)).2.2.1,h₀.1]

lemma Grid.start (H : Grid P Q M R) {n : ℤ} (hn : n%8=1) (h3 : ¬3 ∣ n)
    (hp : ∀ b : ℤ, b%2=1 → P n b≠ -1) :
    n%16=1 ∧ n%3=1 := by
  constructor
  · by_contra h
    obtain ⟨b,hb⟩ : (2:ℤ) ∣ n-3 := by omega
    have h₁ := (H.up 3 b (by decide) (by omega)).1
    rw [show 3+2*b=n by omega,H.at_three (by omega) (by omega),
      show e8 b= -1 by unfold e8;split <;> omega,mul_one] at h₁
    exact hp b (by omega) h₁
  by_contra h
  obtain ⟨k,hk⟩ : (12:ℤ) ∣ n-5 := by omega
  have hh := H.shiftP (n:= -1+2*3) (b:=3) (by decide) (by decide) k
  rw [show -1+2*3+k*(4*3)=n by omega,(H.up (-1) 3 (by decide) (by decide)).1,
    (H.left 1 3 (by decide) (by decide)).2.1,(H.initial 3 (by decide)).2.1,
    show e8 3= -1 by decide,mul_one] at hh
  exact hp 3 (by decide) hh

end OddTrace

namespace OddTrace

variable {P Q M R : ℤ → ℤ → ℤ}

lemma Grid.firstPath (H : Grid P Q M R) {Z h : ℤ} (hZ : Z%4=1) (hd : 3 ∣ Z)
    (hh : 2*h=Z+1) : Q (3*Z) h=e8 h*(if h%12=5 then -1 else 1) := by
  have h₂ : h%2=1 := by omega
  have h₀ : h%12=5 ∨ h%12=11 := by omega
  rw [show 3*Z= -3+2*h+2*h+2*h by omega,
    (H.up (-3+2*h+2*h) h (by omega) h₂).2.1,(H.up (-3+2*h) h (by omega) h₂).1,
    (H.up (-3) h (by decide) h₂).2.1,← mul_assoc,e8sq,one_mul,
    (H.left 3 h (by decide) h₂).1,H.three_left h₀]

lemma Grid.secondPath (H : Grid P Q M R) {Z h b : ℤ} (hZ : Z%4=1) (hd : 3 ∣ Z)
    (hh : 2*h=Z+1) (hb : 2*b=5*Z+1) :
    Q (3*Z) b=e8 b*(e4 (3*h)*e8 (3*h))*(e4 (h+2)*e8 (h+2))*
      (if (h+2)%12=1 then -1 else 1) := by
  have h₂ : h%2=1 := by omega
  have hb' : b%2=1 := by omega
  have hu : (2*Z+1)%2=1 := by omega
  have hv : (Z+2)%2=1 := by omega
  have h₀ : (h+2)%12=1 ∨ (h+2)%12=7 := by omega
  have ha : P (2*Z+1) b=M (2*Z+1) (3*h) := by
    have e := (H.moveRight (2*Z+1) (-(3*h)) hu (by omega)).1
    rw [show -(3*h)+2*(2*Z+1)=b by omega,(H.right (2*Z+1) (3*h) hu (by omega)).2.2.1] at e
    exact e
  have hr : R (Z+2) (3*h)=R (Z+2) (h+2) := by
    have e := (H.moveRight (Z+2) (-(h+2)) hv (by omega)).2.2.2
    rw [show -(h+2)+2*(Z+2)=3*h by omega,(H.right (Z+2) (h+2) hv (by omega)).2.2.2] at e
    exact e
  have hm := (H.up (-(Z+2)) (3*h) (by omega) (by omega)).2.2.1
  rw [show -(Z+2)+2*(3*h)=2*Z+1 by omega,(H.left (Z+2) (3*h) hv (by omega)).2.2.2,hr] at hm
  have hn := (H.up (-3) (h+2) (by decide) (by omega)).2.2.2
  rw [show -3+2*(h+2)=Z+2 by omega,(H.left 3 (h+2) (by decide) (by omega)).2.2.1,
    H.three_right h₀] at hn
  have hx := (H.up (-(2*Z+1)) b (by omega) hb').2.1
  rw [show -(2*Z+1)+2*b=3*Z by omega,(H.left (2*Z+1) b hu hb').1,ha,hm,hn] at hx
  rw [hx]
  ring

lemma first_sign {Z h a : ℤ} (hZ : Z%4=1) (hd : 3 ∣ Z) (hh : 2*h=Z+1)
    (ha : (2*a+3*Z)%16=1) :
    e8 a*(e8 h*(if h%12=5 then -1 else 1))= -1 := by
  unfold e8
  split_ifs <;> norm_num <;> omega

set_option maxHeartbeats 900000 in
lemma second_sign {Z h a b : ℤ} (hZ : Z%4=1) (hd : 3 ∣ Z)
    (hh : 2*h=Z+1) (ha : (2*a+3*Z)%16=1) (hb : 2*b=5*Z+1) :
    e8 a*(e8 b*(e4 (3*h)*e8 (3*h))*(e4 (h+2)*e8 (h+2))*
      (if (h+2)%12=1 then -1 else 1))= -1 := by
  have hs : e4 (3*h)*e4 (h+2)=1 := by unfold e4;split_ifs <;> norm_num <;> omega
  have ht : e8 a*e8 b*e8 (3*h)*e8 (h+2)*(if (h+2)%12=1 then -1 else 1)= -1 := by
    unfold e8
    split_ifs <;> norm_num <;> omega
  linear_combination (e4 (3*h)*e4 (h+2))*ht-hs

lemma Grid.lift (H : Grid P Q M R) {n Z : ℤ} (hn : n%16=1) (hZ : Z%4=1) (hd : 3 ∣ Z)
    (hz : Z ∣ n-1) (hp : ∀ b : ℤ, b%2=1 → P n b≠ -1) :
    -3*Z ∣ n-1 := by
  obtain ⟨u,hu⟩ := hz
  have he : (Z:ℤ) % 2=1 := by omega
  have hc : IsCoprime Z (16:ℤ) := by
    have hh : IsCoprime Z (2:ℤ) := by
      obtain ⟨v,hv⟩ := Int.odd_iff.mpr he
      exact ⟨1,-v,by linarith⟩
    exact hh.pow_right (n:=4)
  have h₁ : 16 ∣ u := hc.symm.dvd_of_dvd_mul_left (by rw [← hu];omega)
  by_contra hnot
  have h₃ : ¬3 ∣ u := by
    rintro ⟨v,rfl⟩
    exact hnot ⟨-v,by rw [hu];ring⟩
  obtain ⟨a,ha⟩ : (2:ℤ) ∣ n-3*Z := by omega
  have ha' : a%2=1 := by omega
  have hv := (H.up (3*Z) a (by omega) ha').1
  rw [show 3*Z+2*a=n by omega] at hv
  obtain ⟨h,hh⟩ : (2:ℤ) ∣ Z+1 := by omega
  have hh' : 2*h=Z+1 := hh.symm
  apply hp a ha'
  rw [hv]
  have h₄ : u%12%4=0 := by
    rw [Int.emod_emod_of_dvd u (by decide : (4:ℤ) ∣ 12)]
    exact Int.emod_eq_zero_of_dvd (dvd_trans (by decide : (4:ℤ) ∣ 16) h₁)
  have h₅ : u%12≠0 := fun h => h₃ (dvd_trans (by decide : (3:ℤ) ∣ 12) (Int.dvd_of_emod_eq_zero h))
  have h₆ : u%12=4 ∨ u%12=8 := by omega
  have hs : 12 ∣ u-4 ∨ 12 ∣ u-8 := by
    rcases h₆ with e|e
    · exact .inl ⟨u/12,by omega⟩
    exact .inr ⟨u/12,by omega⟩
  rcases hs with hv|hv
  · obtain ⟨v,hv⟩ := hv
    have heq : a=h+v*(2*(3*Z)) := by
      apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
      linear_combination -ha-hh'+hu+Z*hv
    rw [heq,H.moveQ (by omega) (by omega),H.firstPath hZ hd hh']
    exact first_sign hZ hd hh' (by rw [← heq];omega)
  obtain ⟨b,hb⟩ : (2:ℤ) ∣ 5*Z+1 := by omega
  obtain ⟨v,hv⟩ := hv
  have heq : a=b+v*(2*(3*Z)) := by
    apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
    linear_combination -ha+hb+hu+Z*hv
  rw [heq,H.moveQ (by omega) (by omega),H.secondPath hZ hd hh' hb.symm]
  exact second_sign hZ hd hh' (by rw [← heq];omega) hb.symm

theorem Grid.index (H : Grid P Q M R) {n : ℤ} (hn : n%8=1) (h3 : ¬3 ∣ n)
    (hp : ∀ b : ℤ, b%2=1 → P n b≠ -1) : n=1 := by
  obtain ⟨hn',hn₃⟩ := H.start hn h3 hp
  have hd (k : ℕ) : (-3:ℤ)^(k+1) ∣ n-1 ∧ (-3:ℤ)^(k+1)%4=1 ∧ 3 ∣ (-3:ℤ)^(k+1) := by
    induction k with
    | zero => rw [pow_one];exact ⟨neg_dvd.mpr (by omega),by decide,by decide⟩
    | succ k ih =>
      rw [pow_succ' (-3:ℤ) (k+1)]
      exact ⟨H.lift hn' ih.2.1 ih.2.2 ih.1 hp,by omega,dvd_mul_of_dvd_left (by decide) _⟩
  by_contra he
  let m := (n-1).natAbs
  have h := (hd m).1
  have h' := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_pow] at h'
  have h₀ : 0 < m := Int.natAbs_pos.mpr (sub_ne_zero.mpr he)
  have ha : 3^(m+1) ≤ m := Nat.le_of_dvd h₀ h'
  have hb (j : ℕ) : j<3^(j+1) := by
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ];omega
  exact (hb m).not_ge ha

end OddTrace

namespace OddTrace

open Zsqrtd Polynomial Polynomial.Chebyshev

/-- The two coordinates of the orbit, normalized to start at (1,1). -/
structure Track (s : ℤ) (F : ℤ → ℕ) (Y : ℤ → ℤ) : Prop where
  large : 4 ≤ s
  even : 4 ∣ s
  first : F 1=1 ∧ Y 1=1
  neg : ∀ {n : ℤ}, n%2=1 → F (-n)=F n ∧ Y (-n)= -Y n
  pos : ∀ n : ℤ, n%2=1 → 0<F n ∧ (0<n → 0<Y n)
  norm : ∀ n : ℤ, n%2=1 → (s*F n)^2-(s^2-2)*(Y n)^2=2
  add : ∀ n b : ℤ, n%2=1 → b%2=1 →
    (F (n+2*b):ℤ)=((s*F b)^2-1)*F n+(s^2-2)*F b*Y b*Y n ∧
    Y (n+2*b)=((s*F b)^2-1)*Y n+s^2*F b*Y b*F n

-- Adapted from the norm-two orbit in https://github.com/lefttosolve2/open-math-agents/pull/395053 .
-- Credit: @Antimony67
set_option maxHeartbeats 1300000 in
lemma make_track (s : ℤ) (hs : 4 ≤ s) (h4 : 4 ∣ s) :
    ∃ (F : ℤ → ℕ) (Y : ℤ → ℤ), Track s F Y ∧
      ∀ n : ℕ, Odd n → (T ℤ (n:ℤ)).eval (s^2-1)+1=s^2*(F n:ℤ)^2 := by
  let D := s^2-2
  have hD : 0<D := by unfold D;nlinarith
  have hs₀ : 0<s := by omega
  have hsq : 0<s^2-1 := by nlinarith
  let z : Zsqrtd D := ⟨s,1⟩
  let g : Zsqrtd D := ⟨s^2-1,s⟩
  have hz : z.norm=2 := by simp only [norm_def,z,D];ring
  have hg : g.norm=1 := by simp only [norm_def,g,D];ring
  have hzz : z^2=2*g := by
    ext <;> simp [sq,z,g,D] <;> ring
  have hgz : star g*z=star z := by
    ext <;> simp only [z,g,D,re_mul,im_mul,re_star,im_star] <;> ring
  let u : (Zsqrtd D)ˣ :=
    ⟨g,star g,by rw [← norm_eq_mul_conj,hg,Int.cast_one],
      by rw [mul_comm,← norm_eq_mul_conj,hg,Int.cast_one]⟩
  let R := fun i : ℤ => (↑(u^i) : Zsqrtd D)
  let W := fun i => R i*z
  have ra (i j : ℤ) : R (i+j)=R i*R j := by unfold R;rw [zpow_add,Units.val_mul]
  have r₀ : R 0=1 := by simp [R]
  have r₁ : R 1=g := by unfold R;rw [zpow_one]
  have rs (i : ℤ) : R (-i)=star (R i) := by
    let G := Units.map (starRingEnd (Zsqrtd D)).toMonoidHom
    have hu : G u=u⁻¹ := Units.ext rfl
    have hh := map_zpow G u i
    rw [hu,inv_zpow,← zpow_neg] at hh
    exact (congrArg Units.val hh).symm
  have wa (i j : ℤ) : W (i+j)=R i*W j := by unfold W;rw [ra,mul_assoc]
  have wz : W 0=z := by unfold W;rw [r₀,one_mul]
  have ws (i : ℤ) : W (-i-1)=star (W i) := by
    rw [sub_eq_add_neg,wa,show W (-1)=star z by unfold W;rw [rs,r₁,hgz],
      show W i=R i*z by rfl,star_mul,rs,mul_comm]
  have wn (i : ℤ) : (W i).re^2-D*(W i).im^2=2 := by
    have he : W i*star (W i)=z*star z := by
      unfold W
      rw [star_mul,← rs]
      calc
        _ = (R i*R (-i))*(z*star z) := by ring
        _ = _ := by rw [← ra,add_neg_cancel,r₀,one_mul]
    rw [← norm_eq_mul_conj,← norm_eq_mul_conj,hz] at he
    have ht := congrArg Zsqrtd.re he
    rw [re_intCast,re_intCast,norm_def] at ht
    linear_combination ht
  have wp (i : ℕ) : 0<(W i).re ∧ 0<(W i).im ∧ s ∣ (W i).re := by
    induction i with
    | zero => rw [Nat.cast_zero,wz];exact ⟨hs₀,by change (0:ℤ)<1;decide,dvd_refl _⟩
    | succ i ih =>
      rw [Nat.cast_succ,add_comm,wa,r₁]
      obtain ⟨h₁,h₂,h₃⟩ := ih
      simp only [g,re_mul,im_mul]
      refine ⟨by positivity,by positivity,?_⟩
      exact dvd_add (dvd_mul_of_dvd_right h₃ _) (by exact ⟨D*(W i).im,by ring⟩)
  have wp' (i : ℤ) : 0<(W i).re ∧ s ∣ (W i).re := by
    rcases le_or_gt 0 i with hi|hi
    · have hp := wp i.toNat
      rw [Int.toNat_of_nonneg hi] at hp
      exact ⟨hp.1,hp.2.2⟩
    have hp := wp (-i-1).toNat
    rw [Int.toNat_of_nonneg (by omega),ws,re_star] at hp
    exact ⟨hp.1,hp.2.2⟩
  let j := fun n : ℤ => (n-1)/2
  let F := fun n => ((W (j n)).re/s).toNat
  let Y := fun n => (W (j n)).im
  have hf (n : ℤ) : s*F n=(W (j n)).re := by
    obtain ⟨h₁,h₂⟩ := wp' (j n)
    unfold F
    rw [Int.toNat_of_nonneg (Int.ediv_nonneg h₁.le hs₀.le),Int.mul_ediv_cancel' h₂]
  have hN (n : ℤ) : (s*F n)^2-D*(Y n)^2=2 := by rw [hf];exact wn _
  have hsq' (n : ℤ) (hn : n%2=1) : (W (j n))^2=2*R n := by
    unfold W
    rw [mul_pow,hzz,sq (R _),← ra,← r₁,mul_left_comm,← ra]
    rw [show j n+j n+1=n by unfold j;omega]
  have hr (n : ℤ) (hn : n%2=1) : (R n).re=(s*F n)^2-1 ∧ (R n).im=s*F n*Y n := by
    have hr' := congrArg Zsqrtd.re (hsq' n hn)
    have hi' := congrArg Zsqrtd.im (hsq' n hn)
    simp only [sq,re_mul,im_mul] at hr' hi'
    norm_num at hr' hi'
    rw [hf]
    unfold Y
    exact ⟨by nlinarith only [wn (j n),hr'],by nlinarith only [hi']⟩
  have hj₁ : j 1=0 := by unfold j;decide
  refine ⟨F,Y,⟨hs,h4,?_,?_,?_,fun n _ => hN n,?_⟩,?_⟩
  · have ht := hf 1
    rw [hj₁,wz] at ht
    have he : (F 1:ℤ)=1 :=
      mul_left_cancel₀ hs₀.ne' (by rw [ht,mul_one])
    exact ⟨by exact_mod_cast he,by unfold Y;rw [hj₁,wz]⟩
  · intro n hn
    have h : j (-n)= -j n-1 := by unfold j;omega
    have eq : (F (-n):ℤ)=F n := by
      apply mul_left_cancel₀ hs₀.ne'
      rw [hf,hf,h,ws,re_star]
    exact ⟨by exact_mod_cast eq,by unfold Y;rw [h,ws,im_star]⟩
  · intro n hn
    constructor
    · have hh := (wp' (j n)).1
      rw [← hf] at hh
      exact_mod_cast pos_of_mul_pos_right hh hs₀.le
    intro hn'
    have hp := (wp (j n).toNat).2.1
    rw [Int.toNat_of_nonneg (by unfold j;omega)] at hp
    exact hp
  · intro n b hn hb
    have hw : W (j (n+2*b))=R b*W (j n) := by
      rw [show j (n+2*b)=b+j n by unfold j;omega,wa]
    have ht := congrArg Zsqrtd.re hw
    have hu := congrArg Zsqrtd.im hw
    rw [re_mul (R b) (W (j n)),(hr b hb).1,(hr b hb).2,← hf,← hf] at ht
    rw [im_mul (R b) (W (j n)),(hr b hb).1,(hr b hb).2,← hf] at hu
    change (F (n+2*b):ℤ)=_ ∧ Y (n+2*b)=_
    change s*F (n+2*b)=((s*F b)^2-1)*(s*F n)+D*(s*F b*Y b)*Y n at ht
    constructor
    · apply mul_left_cancel₀ hs₀.ne'
      unfold D at ht
      linear_combination ht
    change Y (n+2*b)=((s*F b)^2-1)*Y n+s*F b*Y b*(s*F n) at hu
    linear_combination hu
  intro n hn
  have ch (i : ℕ) : (T ℤ (i:ℤ)).eval (s^2-1)=(R i).re := by
    induction i using Nat.twoStepInduction with
    | zero => simp [r₀]
    | one => rw [Nat.cast_one,T_one,eval_X,r₁]
    | more i h₁ h₂ =>
      have h₃ := ra 1 (((i+1:ℕ):ℤ))
      have h₄ := ra (-1) (((i+1:ℕ):ℤ))
      rw [show 1+((i+1:ℕ):ℤ)=(i:ℤ)+2 by omega,r₁] at h₃
      rw [show -1+((i+1:ℕ):ℤ)=(i:ℤ) by omega,rs,r₁] at h₄
      rw [show ((i+2:ℕ):ℤ)=(i:ℤ)+2 by norm_num,T_add_two,eval_sub,eval_mul,eval_mul,
        eval_ofNat,eval_X,← show ((i+1:ℕ):ℤ)=(i:ℤ)+1 by norm_num,h₂,h₁,h₃,h₄]
      simp only [g,re_star,im_star,re_mul]
      ring
  rw [ch,(hr _ (by have := Nat.odd_iff.mp hn;omega)).1,mul_pow]
  ring

end OddTrace

namespace OddTrace

variable {s : ℤ} {F : ℤ → ℕ} {Y : ℤ → ℤ}

lemma Track.next (H : Track s F Y) {n : ℤ} (ho : n%2=1) :
    (F (n+2):ℤ)=(s^2-1)*F n+(s^2-2)*Y n ∧
    Y (n+2)=(s^2-1)*Y n+s^2*F n := by
  simpa only [H.first.1,H.first.2,Nat.cast_one,mul_one] using H.add n 1 ho (by decide)

lemma eSigns {n : ℤ} (h : n%2=1) :
    e4 (n+2)= -e4 n ∧ e8 (n+2)= -(e4 n*e8 n) := by
  unfold e4 e8
  split_ifs <;> norm_num <;> omega

/- Taking the half-index in the auxiliary quadratic ring gives two integral
coordinates B,C. The identities below are proved directly from the unit step. -/
set_option maxHeartbeats 1400000 in
lemma Track.split (H : Track s F Y) (j : ℕ) :
    let n := 2*(j:ℤ)+1
    ∃ B C : ℤ, 4 ∣ C ∧ 0<B+C ∧ B%4=e8 n%4 ∧
       B^2+2*C^2+2*s*B*C=1 ∧
       s*F n=s*(B^2+2*C^2)+4*B*C ∧
       Y n=e4 n*(B^2-2*C^2) ∧
       (e4 n=1 → 0<B ∧ C≤0) ∧ (e4 n= -1 → 0<C ∧ B<0) := by
  have hs := H.large
  induction j with
  | zero =>
    refine ⟨1,0,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      norm_num [H.first.1,H.first.2,e4,e8]
  | succ j ih =>
    let n := 2*(j:ℤ)+1
    have ho : n%2=1 := by unfold n;omega
    change ∃ B C : ℤ, 4 ∣ C ∧ 0<B+C ∧ B%4=e8 n%4 ∧
      B^2+2*C^2+2*s*B*C=1 ∧ s*F n=s*(B^2+2*C^2)+4*B*C ∧
      Y n=e4 n*(B^2-2*C^2) ∧ (e4 n=1 → 0<B ∧ C≤0) ∧
      (e4 n= -1 → 0<C ∧ B<0) at ih
    obtain ⟨B,C,hc,hbc,hb,he,hx,hy,hp,hq⟩ := ih
    have hh := H.next ho
    obtain ⟨ha,hd⟩ := eSigns ho
    have hz : 2*((j+1:ℕ):ℤ)+1=n+2 := by unfold n;omega
    dsimp only
    rw [hz,ha,hd,hh.1,hh.2,hy]
    rcases (show e4 n=1 ∨ e4 n= -1 by unfold e4;split <;> simp) with h|h
    · obtain ⟨hp₁,hp₂⟩ := hp h
      have ht := mul_le_mul_of_nonneg_right hs hp₁.le
      have hv : 4 ∣ C+s*B := dvd_add hc (dvd_mul_of_dvd_left H.even _)
      rw [h]
      refine ⟨-B,C+s*B,hv,by omega,?_,?_,?_,?_,?_,?_⟩
      · rw [one_mul];omega
      · linear_combination he
      · linear_combination (s^2-1)*hx
      · linear_combination s*hx
      · norm_num
      · intro;constructor <;> omega
    obtain ⟨hq₁,hq₂⟩ := hq h
    have ht := mul_le_mul_of_nonneg_right hs hq₁.le
    have hv : 4 ∣ 2*s*C := dvd_mul_of_dvd_right hc _
    rw [h]
    refine ⟨B+2*s*C,-C,dvd_neg.mpr hc,by nlinarith only [ht,hbc,hq₁],?_,?_,?_,?_,?_,?_⟩
    · rw [neg_one_mul,neg_neg];omega
    · linear_combination he
    · linear_combination (s^2-1)*hx
    · linear_combination s*hx
    · intro;constructor <;> nlinarith only [ht,hbc,hq₁]
    · norm_num

lemma Track.residues_nat (H : Track s F Y) (j : ℕ) :
    let n := 2*(j:ℤ)+1
    (F n:ℤ)%8=(e4 n*n)%8 ∧ Y n%8=e4 n%8 := by
  have hs : 8 ∣ s^2 := by obtain ⟨v,hv⟩ := H.even;rw [hv];exact ⟨2*v^2,by ring⟩
  induction j with
  | zero => norm_num [e4,H.first.1,H.first.2]
  | succ j ih =>
    let n := 2*(j:ℤ)+1
    have hn : n%2=1 := by unfold n;omega
    change (F n:ℤ)%8=(e4 n*n)%8 ∧ Y n%8=e4 n%8 at ih
    have hd : (s^2-1 : ℤ) ≡ -1 [ZMOD 8] := by unfold Int.ModEq;omega
    have hd' : (s^2-2 : ℤ) ≡ -2 [ZMOD 8] := by unfold Int.ModEq;omega
    have hs' : (s^2 : ℤ) ≡ 0 [ZMOD 8] := by unfold Int.ModEq;omega
    have hz : 2*((j+1:ℕ):ℤ)+1=n+2 := by unfold n;omega
    dsimp only
    rw [hz,(H.next hn).1,(H.next hn).2,(eSigns hn).1]
    have h₀ : (F n:ℤ) ≡ e4 n*n [ZMOD 8] := ih.1
    have h₁ : Y n ≡ e4 n [ZMOD 8] := ih.2
    constructor
    · exact ((hd.mul h₀).add (hd'.mul h₁)).trans (by rw [show -1*(e4 n*n)+ -2*e4 n= -e4 n*(n+2) by ring])
    exact ((hd.mul h₁).add (hs'.mul_right (F n:ℤ))).trans
      (by rw [zero_mul,add_zero,neg_one_mul])

lemma Track.residues (H : Track s F Y) {n : ℤ} (hn : n%2=1) :
    (F n:ℤ)%8=(e4 n*n)%8 ∧ Y n%8=e4 n%8 := by
  have ha (m : ℤ) (hm : m%2=1) (hm' : 0 < m) :
      (F m:ℤ)%8=(e4 m*m)%8 ∧ Y m%8=e4 m%8 := by
    have hh : m=2*((((m-1)/2).toNat:ℕ):ℤ)+1 := by omega
    rw [hh];exact H.residues_nat _
  rcases le_or_gt n 0 with h|h
  · have hh := ha (-n) (by omega) (by omega)
    rw [(H.neg hn).1,(H.neg hn).2,show e4 (-n)= -e4 n by
      unfold e4;split_ifs <;> omega,neg_mul_neg] at hh
    exact ⟨hh.1,by omega⟩
  exact ha n hn h

lemma Track.mod_four (H : Track s F Y) {n : ℤ} (hn : n%2=1) : F n%4=1 := by
  have hh := (H.residues hn).1
  unfold e4 at hh
  split_ifs at hh <;> norm_num at hh <;> omega

end OddTrace

namespace OddTrace

open NumberTheorySymbols

lemma sym_eq {m : ℕ} {u v : ℤ} (h : (m:ℤ) ∣ v-u) :
    jacobiSym u m=jacobiSym v m := jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr h).eq

lemma sym_one {m : ℕ} {u : ℤ} (h : (m:ℤ) ∣ u-1) : jacobiSym u m=1 :=
  (sym_eq h).symm.trans (jacobiSym.one_left _)

lemma sym_neg {m : ℕ} (hm : m%2=1) :
    jacobiSym (-1) m=e4 m := by
  rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr hm)]
  by_cases h : m%4=1
  · rw [ZMod.χ₄_nat_one_mod_four h]
    unfold e4;split <;> omega
  rw [ZMod.χ₄_nat_three_mod_four (by omega : m%4=3)]
  unfold e4;split <;> omega

lemma sym_change_sign {m : ℕ} (hm : m%2=1) (u : ℤ) :
    jacobiSym (-u) m=e4 m*jacobiSym u m := by
  rw [neg_eq_neg_one_mul,jacobiSym.mul_left,sym_neg hm]

lemma signed_reciprocity {m a : ℕ} (ha : a%2=1) (hm : m%2=1) :
    jacobiSym a m=jacobiSym (e4 m*m) a := by
  by_cases h : m%4=1
  · rw [show e4 m=1 by unfold e4;split <;> omega,one_mul]
    exact jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr ha) h
  rw [show e4 m= -1 by unfold e4;split <;> omega,neg_one_mul,sym_change_sign ha]
  by_cases h' : a%4=1
  · rw [show e4 a=1 by unfold e4;split <;> omega,one_mul]
    exact jacobiSym.quadratic_reciprocity_one_mod_four h' (Nat.odd_iff.mpr hm)
  rw [show e4 a= -1 by unfold e4;split <;> omega,neg_one_mul]
  exact jacobiSym.quadratic_reciprocity_three_mod_four (by omega) (by omega)

lemma strips_twos {m : ℕ} (hm : m%2=1) (hm' : m%8=1 ∨ m%8=7)
    (c : ℕ) (hc : (c:ℤ) ∣ e4 m*m-1) : jacobiSym c m=1 := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    rcases eq_or_ne c 0 with h|h
    · rw [h,Nat.cast_zero,zero_dvd_iff] at hc
      have ht : m=1 := by unfold e4 at hc;split_ifs at hc <;> omega
      rw [ht,jacobiSym.one_right]
    by_cases ho : c%2=1
    · rw [signed_reciprocity ho hm]
      exact sym_one hc
    obtain ⟨d,hd⟩ : 2 ∣ c := by omega
    have hk : (d:ℤ) ∣ e4 m*m-1 := dvd_trans
      (by exact_mod_cast (show d ∣ c by rw [hd];exact dvd_mul_left _ _)) hc
    have hi := ih d (by omega) hk
    have h₂ : jacobiSym 2 m=1 := by
      rw [jacobiSym.at_two (Nat.odd_iff.mpr hm),ZMod.χ₈_nat_eq_if_mod_eight]
      rcases hm' with hm'|hm' <;> norm_num [hm,hm']
    rw [hd,Nat.cast_mul,Nat.cast_ofNat,jacobiSym.mul_left,hi,h₂,mul_one]

lemma auxiliary_C {m : ℕ} {C : ℤ} (hm : m%2=1) (hm' : m%8=1 ∨ m%8=7)
    (hc : C ∣ e4 m*m-1) (hs : e4 m= -1 → 0<C) : jacobiSym C m=1 := by
  have ht := strips_twos hm hm' C.natAbs (Int.natAbs_dvd.mpr hc)
  rw [Int.natCast_natAbs] at ht
  rcases le_or_gt 0 C with h|h
  · rwa [abs_of_nonneg h] at ht
  have h₁ : e4 m=1 := by
    have : e4 m≠ -1 := fun e => (hs e).not_ge h.le
    unfold e4 at *
    split_ifs at * <;> omega
  rwa [abs_of_neg h,sym_change_sign hm,h₁,one_mul] at ht

lemma symbol_square_unit {a : ℕ} {C s : ℤ} (h : (a:ℤ) ∣ (3-2*s)*C^2-1) :
    jacobiSym (C^2) a=1 := by
  have hr := sym_one h
  rw [jacobiSym.mul_left,jacobiSym.pow_left] at hr
  rw [jacobiSym.pow_left]
  rcases jacobiSym.trichotomy C a with hd|hd|hd
  · norm_num [hd] at hr
  · norm_num [hd]
  norm_num [hd]

lemma plus_residue {m : ℕ} {B C X s : ℤ} (hm : m%2=1) (hm' : m%8=1 ∨ m%8=7)
    (hc : 4 ∣ C) (hpos : 0<B+C) (hsign : e4 m= -1 → 0<C)
    (hone : B^2+2*C^2+2*s*B*C=1)
    (hX : X=s*(B^2+2*C^2)+4*B*C)
    (hN : e4 m*m=B^2-2*C^2) :
    jacobiSym (X+1) m=e4 (B+C) := by
  have hC : jacobiSym C m=1 := by
    apply auxiliary_C hm hm' _ hsign
    exact ⟨-4*C-2*s*B,by linear_combination hN+hone⟩
  have hx : (m:ℤ) ∣ (X+1)*C-(B+C) :=
    ⟨-(B+s*C)*e4 m,by linear_combination C*hX+B*hone+(B+s*C)*hN⟩
  have he := sym_eq hx
  rw [jacobiSym.mul_left,hC,mul_one] at he
  rw [← he]
  let a := (B+C).toNat
  have ha : (a:ℤ)=B+C := Int.toNat_of_nonneg hpos.le
  have ho : a%2=1 := by
    have hd : (e4 m*m)%2=1 := by unfold e4;split <;> omega
    rw [hN] at hd
    have ht : B^2%2=1 := by omega
    by_contra h
    obtain ⟨r,hr⟩ : (2:ℤ) ∣ B := by omega
    rw [hr,show (2*r)^2=2*(2*r^2) by ring] at ht
    omega
  rw [← ha,signed_reciprocity ho hm]
  have hu : (a:ℤ) ∣ (3-2*s)*C^2-1 := by
    rw [ha]
    exact ⟨C-B-2*s*C,by linear_combination hone⟩
  have hv : (a:ℤ) ∣ e4 m*m- -(C^2) := by
    rw [ha,hN]
    exact ⟨B-C,by ring⟩
  rw [← sym_eq hv,sym_change_sign ho,symbol_square_unit hu,mul_one]

end OddTrace

namespace OddTrace

open NumberTheorySymbols
variable {s : ℤ} {F : ℤ → ℕ} {Y : ℤ → ℤ}

lemma Track.magnitude (H : Track s F Y) {b : ℤ} (hb : b%2=1) : 4 ≤ s*F b := by
  have hs := H.large
  have h : (1:ℤ)≤F b := by exact_mod_cast (H.pos b hb).1
  nlinarith only [hs,mul_le_mul_of_nonneg_left h (show 0 ≤ s by omega)]

lemma Track.qmod (H : Track s F Y) (b : ℤ) :
    (s*F b+1)%4=1 ∧ (s*F b-1)%4=3 := by
  have ht : 4 ∣ s*F b := dvd_mul_of_dvd_left H.even _
  omega

lemma Track.factor_sign (H : Track s F Y) {b : ℤ} (hb : b%2=1) (hb' : 0<b) :
    let m := (Y b).toNat
    jacobiSym (s*F b+1) m=e8 b ∧ jacobiSym (s*F b-1) m=e8 b := by
  let m := (Y b).toNat
  have hv : (m:ℤ)=Y b := Int.toNat_of_nonneg ((H.pos b hb).2 hb').le
  have hy := (H.residues hb).2
  have hm : m%8=1 ∨ m%8=7 := by unfold e4 at hy;split_ifs at hy <;> omega
  have he : e4 m=e4 b := by unfold e4 at hy ⊢;split_ifs at * <;> omega
  have hj : b=2*((((b-1)/2).toNat:ℕ):ℤ)+1 := by omega
  have hq := H.split ((b-1)/2).toNat
  dsimp only at hq
  rw [← hj] at hq
  obtain ⟨B,C,hc,hpos,hB,h₁,h₂,h₃,_,h₄⟩ := hq
  have h₅ : e4 m*m=B^2-2*C^2 := by
    rw [he,hv,h₃,← mul_assoc,show e4 b*e4 b=1 by unfold e4;split <;> norm_num,one_mul]
  have h₆ : jacobiSym (s*F b+1) m=e8 b := by
    rw [plus_residue (by omega : m%2=1) hm hc hpos
      (fun h => (h₄ (he ▸ h)).1) h₁ h₂ h₅]
    unfold e4
    have h : e8 b=1 ∨ e8 b= -1 := by unfold e8;split <;> simp
    split <;> omega
  have h₇ : jacobiSym ((s*F b+1)*(s*F b-1)) m=1 := by
    apply sym_one
    rw [hv]
    exact ⟨(s^2-2)*Y b,by linear_combination H.norm b hb⟩
  rw [jacobiSym.mul_left,h₆] at h₇
  exact ⟨h₆,by
    change jacobiSym (s*F b-1) m=e8 b
    apply mul_left_cancel₀ (show e8 b≠0 by unfold e8;split <;> norm_num)
    rw [h₇,e8sq]⟩

lemma Track.positive_symbols (H : Track s F Y) {b : ℤ} (hb : b%2=1) (hb' : 0<b)
    {u v : ℕ} (hu : (u:ℤ)=s*F b+1) (hv : (v:ℤ)=s*F b-1) :
    jacobiSym (Y b) u=e8 b ∧ jacobiSym (Y b) v=e4 b*e8 b := by
  let m := (Y b).toNat
  have h₀ : (m:ℤ)=Y b := Int.toNat_of_nonneg ((H.pos b hb).2 hb').le
  have hy := (H.residues hb).2
  have h₁ : m%2=1 := by unfold e4 at hy;split_ifs at hy <;> omega
  have hm : e4 m=e4 b := by unfold e4 at hy ⊢;split_ifs at * <;> omega
  have h₄ := H.qmod b
  have h₅ := H.factor_sign hb hb'
  rw [← h₀,signed_reciprocity h₁ (by omega : u%2=1),
    signed_reciprocity h₁ (by omega : v%2=1),
    show e4 u=1 by unfold e4;split <;> omega,one_mul,
    show e4 v= -1 by unfold e4;split <;> omega,neg_one_mul,sym_change_sign h₁,hm,hu,hv]
  exact ⟨h₅.1,congrArg (fun z => e4 b*z) h₅.2⟩

lemma Track.signs (H : Track s F Y) {b : ℤ} (hb : b%2=1)
    {u v : ℕ} (hu : (u:ℤ)=s*F b+1) (hv : (v:ℤ)=s*F b-1) :
    jacobiSym (Y b) u=e8 b ∧ jacobiSym (Y b) v=e4 b*e8 b := by
  rcases le_or_gt b 0 with h|h
  · have h₀ := H.qmod b
    have hh := H.positive_symbols (b:= -b) (u:=u) (v:=v) (by omega) (by omega)
      (by rw [(H.neg hb).1,hu]) (by rw [(H.neg hb).1,hv])
    rw [(H.neg hb).2,sym_change_sign (by omega : u%2=1),sym_change_sign (by omega : v%2=1),
      show e4 u=1 by unfold e4;split <;> omega,one_mul,
      show e4 v= -1 by unfold e4;split <;> omega,neg_one_mul,
      show e4 (-b)= -e4 b by unfold e4;split_ifs <;> omega,
      show e8 (-b)=e8 b by unfold e8;split_ifs <;> omega,neg_mul,neg_inj] at hh
    exact hh
  exact H.positive_symbols hb h hu hv

end OddTrace

namespace OddTrace

open NumberTheorySymbols
variable {s : ℤ} {F : ℤ → ℕ} {Y : ℤ → ℤ}

lemma sym_right {a : ℤ} {r t : ℕ} (hr : r%2=1) (ht : t%2=1)
    (hd : 4*a ∣ (t:ℤ)-r) : jacobiSym a r=jacobiSym a t := by
  rw [jacobiSym.mod_right a (Nat.odd_iff.mpr hr),jacobiSym.mod_right a (Nat.odd_iff.mpr ht)]
  have hc : (((4*a.natAbs:ℕ)):ℤ) ∣ (t:ℤ)-r := by
    rw [show 4*a.natAbs=(4*a).natAbs by rw [Int.natAbs_mul];rfl]
    exact Int.natAbs_dvd.mpr hd
  have hh := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hc)
  exact congrArg (jacobiSym a) hh

lemma shifted_mod {x : ℤ} {q : ℕ} (h : (q:ℤ)=x+1 ∨ (q:ℤ)=x-1) :
    (q:ℤ) ∣ x^2-1 := by
  rcases h with h|h
  · exact ⟨x-1,by rw [h];ring⟩
  exact ⟨x+1,by rw [h];ring⟩

lemma Track.constant (H : Track s F Y) {b : ℤ} (hb : b%2=1)
    {q : ℕ} (hq : q%2=1) (h : (q:ℤ)=s*F b+1 ∨ (q:ℤ)=s*F b-1) :
    jacobiSym (F b) q=1 ∧ jacobiSym (s^2-2) q=e4 q ∧ jacobiSym (s^2) q=1 := by
  have h0 := H.mod_four hb
  have h₁ : jacobiSym (F b) q=1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four h0 (Nat.odd_iff.mpr hq)]
    rcases h with h|h
    · exact sym_one ⟨s,by rw [h];ring⟩
    have he : (F b:ℤ) ∣ (q:ℤ)- -1 := ⟨s,by rw [h];ring⟩
    rw [← sym_eq he,sym_neg (by omega : F b%2=1)]
    unfold e4;split <;> omega
  have h₂ : jacobiSym (s^2) q=1 := by
    have he := sym_one (shifted_mod h)
    rw [mul_pow,jacobiSym.mul_left,jacobiSym.pow_left (F b) 2 q,h₁] at he
    simpa using he
  have h₃ : (q:ℤ) ∣ (s^2-2)*Y b^2- -1 := by
    rw [show (s^2-2)*Y b^2- -1=(s*F b)^2-1 by linear_combination -(H.norm b hb)]
    exact shifted_mod h
  have hh := sym_eq h₃
  rw [sym_neg hq,jacobiSym.mul_left,jacobiSym.pow_left] at hh
  refine ⟨h₁,?_,h₂⟩
  have h₄ : e4 q≠0 := by unfold e4;split <;> norm_num
  rcases jacobiSym.trichotomy (Y b) q with ha|ha|ha <;>
    rw [ha] at hh <;> norm_num at hh
  · exact (h₄ hh).elim
  · exact hh.symm
  · exact hh.symm

lemma Track.translate (H : Track s F Y) {n b : ℤ} (hn : n%2=1) (hb : b%2=1)
    {q : ℕ} (hq : q%2=1) (h : (q:ℤ)=s*F b+1 ∨ (q:ℤ)=s*F b-1) :
    jacobiSym (F (n+2*b)) q=e4 q*jacobiSym (Y b) q*jacobiSym (Y n) q ∧
    jacobiSym (Y (n+2*b)) q=jacobiSym (Y b) q*jacobiSym (F n) q := by
  obtain ⟨h₁,h₂,h₃⟩ := H.constant hb hq h
  have hd := shifted_mod h
  have ht := H.add n b hn hb
  have ha : (q:ℤ) ∣ (F (n+2*b):ℤ)-(s^2-2)*F b*Y b*Y n := by
    rw [ht.1,add_sub_cancel_right];exact dvd_mul_of_dvd_left hd _
  have he : (q:ℤ) ∣ Y (n+2*b)-s^2*F b*Y b*F n := by
    rw [ht.2,add_sub_cancel_right];exact dvd_mul_of_dvd_left hd _
  rw [← sym_eq ha,← sym_eq he]
  simp only [jacobiSym.mul_left,h₁,h₂,h₃,mul_one,one_mul,and_self]

lemma Track.move (H : Track s F Y) {n b : ℤ} (hn : n%2=1) (hb : b%2=1) :
    (F n:ℤ) ∣ s*F (b+2*n)+s*F b ∧ 4*Y n ∣ s*F (b+2*n)-s*F b := by
  rw [(H.add b n hb hn).1]
  refine ⟨⟨s*(s^2*F n*F b+(s^2-2)*Y n*Y b),by ring⟩,?_⟩
  have hv := H.norm n hn
  obtain ⟨r,hr⟩ := H.even
  refine ⟨r*(s^2-2)*(Y n*F b+F n*Y b),?_⟩
  linear_combination (s*F b)*hv + ((s^2-2)*Y n*(Y n*F b+F n*Y b))*hr

lemma Track.swap (H : Track s F Y) {n b : ℤ} (hn : n%2=1) (hb : b%2=1)
    {u v : ℕ} (hu : u%2=1) (hv : v%2=1)
    (ha : (u:ℤ)+v=s*F (b+2*n)+s*F b) : jacobiSym (F n) u=jacobiSym (F n) v := by
  have h₀ := H.mod_four hn
  have hd : (F n:ℤ) ∣ (u:ℤ)- -(v:ℤ) := by
    rw [sub_neg_eq_add,ha];exact (H.move hn hb).1
  rw [jacobiSym.quadratic_reciprocity_one_mod_four h₀ (Nat.odd_iff.mpr hu),
    jacobiSym.quadratic_reciprocity_one_mod_four h₀ (Nat.odd_iff.mpr hv),
    ← sym_eq hd,sym_change_sign (by omega : F n%2=1)]
  rw [show e4 (F n)=1 by unfold e4;split <;> omega,one_mul]

end OddTrace

namespace OddTrace
variable {s : ℤ} {F : ℤ → ℕ} {Y : ℤ → ℤ}

/-- The index divisible by three needs only one local computation.
The factor 2(s F_b)^2-3 is 5 modulo 8. Its common squarefree part
with F_b divides three, excluding both possible square classes. -/
lemma Track.triple (H : Track s F Y) {b : ℤ} (hb : b%2=1) {x : ℕ}
    (he : F (3*b)=x^2) : False := by
  let v := (2*(s*F b)^2-3).toNat
  have hm := H.magnitude hb
  have hv : (v:ℤ)=2*(s*F b)^2-3 := Int.toNat_of_nonneg (by nlinarith)
  have hf := (H.add b b hb hb).1
  rw [show b+2*b=3*b by ring,he,Nat.cast_pow] at hf
  have hval : F b*v=x^2 := by
    rw [← Nat.cast_inj (R:=ℤ),Nat.cast_mul,Nat.cast_pow,hv]
    linear_combination -hf+(F b:ℤ)*H.norm b hb
  obtain ⟨d,u,y,_,hu,hy⟩ := OMA.R_arxiv_1801_04770_R2.common_twist (H.pos b hb).1 hval
  have hd : d ∣ 3 := by
    have hd' : (d:ℤ) ∣ 3 := by
      have hu' : (F b:ℤ)=d*(u:ℤ)^2 := by exact_mod_cast hu.symm
      have hy' : (v:ℤ)=d*(y:ℤ)^2 := by exact_mod_cast hy.symm
      rw [hu',hy'] at hv
      exact ⟨2*s^2*d*(u:ℤ)^4-(y:ℤ)^2,by linear_combination hv⟩
    exact_mod_cast hd'
  have hshape : d=1 ∨ d=3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd
  have hres : v%8=5 := by
    obtain ⟨k,hk⟩ := H.even
    rw [hk,show 2*(4*k*(F b:ℤ))^2-3=32*(k*F b)^2-3 by ring] at hv
    omega
  have hs : y^2%8=0 ∨ y^2%8=1 ∨ y^2%8=4 := by
    rw [Nat.pow_mod]
    exact (by decide : ∀ j : Fin 8, j.val^2%8=0 ∨ j.val^2%8=1 ∨ j.val^2%8=4)
      ⟨y%8,by omega⟩
  rcases hshape with rfl|rfl <;> omega

end OddTrace

namespace OddTrace
open NumberTheorySymbols
variable {s : ℤ} {F : ℤ → ℕ} {Y : ℤ → ℤ}

set_option maxHeartbeats 1000000 in
lemma Track.grid (H : Track s F Y) :
    ∃ (P Q M R : ℤ → ℤ → ℤ), Grid P Q M R ∧
    ∀ n b : ℤ, P n b=jacobiSym (F n) (s*F b+1).toNat := by
  let u := fun b => (s*F b+1).toNat
  let v := fun b => (s*F b-1).toNat
  have hu (b : ℤ) (hb : b%2=1) : (u b:ℤ)=s*F b+1 :=
    Int.toNat_of_nonneg (by have := H.magnitude hb;omega)
  have hv (b : ℤ) (hb : b%2=1) : (v b:ℤ)=s*F b-1 :=
    Int.toNat_of_nonneg (by have := H.magnitude hb;omega)
  have hp (b : ℤ) (hb : b%2=1) : u b%4=1 := by
    have := H.qmod b;have he := hu b hb;omega
  have hm (b : ℤ) (hb : b%2=1) : v b%4=3 := by
    have := H.qmod b;have he := hv b hb;omega
  let P := fun n b => jacobiSym (F n) (u b)
  let Q := fun n b => jacobiSym (Y n) (u b)
  let M := fun n b => jacobiSym (F n) (v b)
  let R := fun n b => jacobiSym (Y n) (v b)
  refine ⟨P,Q,M,R,⟨?_,?_,?_,?_,?_⟩,fun _ _ => rfl⟩
  · intro b hb
    simp [P,Q,M,R,H.first.1,H.first.2,jacobiSym.one_left]
  · intro n b hn hb
    have hp' := hp b hb
    have hm' := hm b hb
    unfold P Q M R
    rw [(H.neg hn).1,(H.neg hn).2,sym_change_sign (by omega : u b%2=1),
      sym_change_sign (by omega : v b%2=1),
      show e4 (u b)=1 by unfold e4;split <;> omega,
      show e4 (v b)= -1 by unfold e4;split <;> omega]
    simp
  · intro n b hn hb
    simp only [P,Q,M,R,u,v,(H.neg hb).1,and_self]
  · intro n b hn hb
    have hp' := hp b hb
    have hm' := hm b hb
    have ha := H.translate hn hb (by omega : u b%2=1) (Or.inl (hu b hb))
    have he := H.translate hn hb (by omega : v b%2=1) (Or.inr (hv b hb))
    obtain ⟨a,c⟩ := H.signs hb (hu b hb) (hv b hb)
    rw [a,show e4 (u b)=1 by unfold e4;split <;> omega,one_mul] at ha
    rw [c,show e4 (v b)= -1 by unfold e4;split <;> omega,neg_one_mul] at he
    exact ⟨ha.1,ha.2,he.1,he.2⟩
  intro n b hn hb
  have hb' : (b+2*n)%2=1 := by omega
  have hp₁ := hp b hb
  have hm₁ := hm b hb
  have hp₂ := hp _ hb'
  have hm₂ := hm _ hb'
  have ht := (H.move hn hb).2
  unfold P Q M R
  refine ⟨H.swap hn hb (by omega) (by omega) ?_,sym_right (by omega) (by omega) ?_,
    H.swap hn hb (by omega) (by omega) ?_,sym_right (by omega) (by omega) ?_⟩
  · rw [hu _ hb',hv _ hb];ring
  · rw [hu _ hb,hu _ hb',show s*F b+1-(s*F (b+2*n)+1)= -(s*F (b+2*n)-s*F b) by ring]
    exact dvd_neg.mpr ht
  · rw [hv _ hb',hu _ hb];ring
  rw [hv _ hb,hv _ hb',show s*F b-1-(s*F (b+2*n)-1)= -(s*F (b+2*n)-s*F b) by ring]
  exact dvd_neg.mpr ht

lemma Track.square_index (H : Track s F Y) (p : ℕ) (hp : 1<p)
    (ho : Odd p) {x : ℕ} (he : F p=x^2) : False := by
  obtain ⟨P,Q,M,R,H',H₀⟩ := H.grid
  have hn : (p:ℤ)%2=1 := by have := Nat.odd_iff.mp ho;omega
  have hv := (H.residues hn).1
  have hf := H.mod_four hn
  rw [he] at hv hf
  have hx : (x:ℤ)%2=1 := by
    by_contra ht
    obtain ⟨k,hk⟩ : 2 ∣ x := by omega
    rw [hk,show (2*k)^2=4*k^2 by ring] at hf
    omega
  have hm : (p:ℤ)%8=1 ∨ (p:ℤ)%8=7 := by
    have hsq : (x:ℤ)^2%8=1 := by
      have hi : ((x:ℤ):ZMod 8)^2=1 := by
        have h : ∀ z : ZMod 8, z.val%2=1 → z^2=1 := by decide +kernel
        exact h _ (by have := ZMod.val_intCast (n:=8) (x:ℤ);omega)
      rw [← Int.cast_pow] at hi
      have hv' := congrArg ZMod.val hi
      rw [show (1:ZMod 8).val=1 by decide] at hv'
      have := ZMod.val_intCast (n:=8) ((x:ℤ)^2)
      omega
    rw [Nat.cast_pow,hsq] at hv
    unfold e4 at hv
    split_ifs at hv <;> norm_num at hv <;> omega
  have h3 : ¬ (3:ℤ) ∣ (p:ℤ) := by
    intro h
    obtain ⟨b,hb⟩ := h
    apply H.triple (b:=b) (x:=x) (by omega)
    rw [← hb,he]
  obtain ⟨n,h₁,h₂,h₃,h₄⟩ :
      ∃ n : ℤ, n%8=1 ∧ ¬3 ∣ n ∧ F n=x^2 ∧ n≠1 := by
    have hp₁ := hp
    rcases hm with h|h
    · exact ⟨p,h,h3,he,by omega⟩
    exact ⟨-(p:ℤ),by omega,by omega,((H.neg hn).1.trans he),by omega⟩
  apply h₄
  apply H'.index h₁ h₂
  intro b hb
  rw [H₀,h₃,Nat.cast_pow,jacobiSym.pow_left]
  exact ne_of_gt (by have := sq_nonneg (jacobiSym x (s*F b+1).toNat);linarith)

theorem no_square_multiple_four {s : ℤ} (hs : 4 ≤ s) (h4 : 4 ∣ s)
    {p : ℕ} (hp : 1<p) (ho : Odd p) (t : ℕ) :
    (Polynomial.Chebyshev.T ℤ (p:ℤ)).eval (s^2-1)+1≠s^2*(t:ℤ)^4 := by
  obtain ⟨F,Y,H,ht⟩ := make_track s hs h4
  intro h
  rw [ht p ho] at h
  have hpos : 0<s := by omega
  have ht' := mul_left_cancel₀ (by positivity : s^2≠0) h
  apply H.square_index p hp ho (x:=t)
  apply Nat.pow_left_injective (by decide : (2:ℕ)≠0)
  change (F p)^2=(t^2)^2
  have h' : (F p)^2=t^4 := by exact_mod_cast ht'
  rw [h'];ring

end OddTrace

namespace FullQuartic
open Polynomial Chebyshev OMA.R_arxiv_1801_04770_R2 OMA.R_arxiv_1801_04770_R2_H1_R2

lemma quotient_index {g n t : ℕ} (hg : 2≤g) (hev : 2 ∣ g) (hn : Odd n)
    (h : (T ℤ (n:ℤ)).eval ((g:ℤ)^4-1)+1=((g*t:ℕ):ℤ)^4) : n=1 := by
  have ho := hn.pos
  by_contra hh
  have he : 4 ∣ (g:ℤ)^2 := by
    exact_mod_cast (show 4 ∣ g^2 from pow_dvd_pow_of_dvd hev 2)
  have hpos : 4≤(g:ℤ)^2 := by exact_mod_cast (show 4≤g^2 from Nat.pow_le_pow_left hg 2)
  apply OddTrace.no_square_multiple_four hpos he (show 1<n by omega) hn t
  rw [← pow_mul]
  change (T ℤ (n:ℤ)).eval ((g:ℤ)^4-1)+1=(g:ℤ)^4*(t:ℤ)^4
  rw [h,Nat.cast_mul,mul_pow]

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/378933
-- Credit: @Antimony67
lemma joined {a b s i j : ℕ} (ha : 2≤a) (he : 2 ∣ a) (hf : 2 ∣ b) (hs : 2 ≤ s)
    (hi : (T ℤ (2*(i:ℤ)+1)).eval ((s:ℤ)^2-1)+1=(a:ℤ)^4)
    (hj : (T ℤ (2*(j:ℤ)+1)).eval ((s:ℤ)^2-1)+1=(b:ℤ)^4) : a=b := by
  obtain ⟨V,hv⟩ := realize
  let m := 2*i+1
  let n := 2*j+1
  have hm : Odd m := odd_two_mul_add_one _
  have hn : Odd n := odd_two_mul_add_one _
  have hx : 3 ≤ s^2 := by nlinarith
  have ha' : V (s^2) m=a^4 := by
    have hh := hv _ m hx
    dsimp only [m] at hh
    push_cast at hh
    exact_mod_cast hh.trans hi
  have hb' : V (s^2) n=b^4 := by
    have hh := hv _ n hx
    dsimp only [n] at hh
    push_cast at hh
    exact_mod_cast hh.trans hj
  let g := a.gcd b
  let d := m.gcd n
  have hev : 2 ∣ g := Nat.dvd_gcd he hf
  have hg : 2≤g := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b (by omega : 0<a)) hev
  have hd : 0<d := Nat.gcd_pos_of_pos_left _ hm.pos
  have hs' : V (s^2) d=g^4 := by
    unfold d g
    rw [← gcd_value V hv hx hm hn,ha',hb',common_power a b 4 (by omega)]
  have hz : 3≤g^4 := (by decide : 3≤2^4).trans (Nat.pow_le_pow_left hg 4)
  have h₀ {k c : ℕ} (hk : Odd k) (hh : d ∣ k) (hc : g ∣ c)
      (hv' : V (s^2) k=c^4) : k=d := by
    have heq := Nat.mul_div_cancel' hh
    have ho := Odd.of_dvd_nat hk (show k/d ∣ k from ⟨d,by rw [mul_comm,heq]⟩)
    have hu : V (g^4) (k/d)=(g*(c/g))^4 := by
      rw [← hs',← compose_value V hv hx hd,heq,Nat.mul_div_cancel' hc,hv']
    have ht := hv (g^4) (k/d) hz
    rw [hu,Nat.cast_pow g] at ht
    have hn₁ := quotient_index hg hev ho (t:=c/g) (by exact_mod_cast ht.symm)
    rw [hn₁,mul_one] at heq
    exact heq.symm
  have h₁ := h₀ hm (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _) ha'
  have h₂ := h₀ hn (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _) hb'
  rw [h₁] at ha'
  rw [h₂] at hb'
  exact Nat.pow_left_injective (by decide : (4:ℕ)≠0) (ha'.symm.trans hb')

lemma both_even {a b d u v : ℕ} (ha : 2≤a) (hb : 2≤b) (he : 2 ∣ a) (hf : 2 ∣ b)
    (h : d*u^2+2=a^4) (k : d*v^2+2=b^4) : a=b := by
  obtain ⟨s,i,j,hs,hi,hj⟩ := two_pell_indices (d:=(d:ℤ)) (t:=(a:ℤ)^2) (w:=(b:ℤ)^2)
    (u:=(u:ℤ)) (v:=(v:ℤ))
    (by exact_mod_cast (show 2<a^2 by nlinarith)) (by exact_mod_cast (show 2<b^2 by nlinarith))
    (by positivity) (by positivity)
    (by rw [← pow_mul];exact_mod_cast h) (by rw [← pow_mul];exact_mod_cast k)
  rw [← pow_mul] at hi hj
  exact joined ha he hf hs hi hj

end FullQuartic

namespace OddTrace
variable {s : ℤ} {F : ℤ → ℕ} {Y : ℤ → ℤ}

set_option maxHeartbeats 850000 in
lemma Track.entire (H : Track s F Y) (P Q : ℤ) (hp : 0<P) (hq : 0<Q)
    (he : (s*P)^2-(s^2-2)*Q^2=2) :
    ∃ n : ℕ, Odd n ∧ (F n:ℤ)=P ∧ Y n=Q := by
  have hs := H.large
  let d := s^2-2
  have hd : 14≤d := by unfold d;nlinarith
  have heq : d*(Q^2-P^2)=2*(P^2-1) := by unfold d;linear_combination -he
  by_cases hp₁ : P=1
  · have h : Q=1 := by
      have hu : Q^2-P^2=0 :=
        (mul_eq_zero.mp (heq.trans (by rw [hp₁];ring))).resolve_left (by omega)
      nlinarith
    exact ⟨1,odd_one,by simp [H.first.1,hp₁],by simp [H.first.2,h]⟩
  let t := Q-P
  have ht : 0<t := by
    by_contra! h
    have hu := mul_nonneg (show 0≤d by omega) (show 0≤P^2-Q^2 by unfold t at h;nlinarith)
    nlinarith [show 2≤P by omega]
  let C := P-d*t
  let B := t-C
  have hc : 2*P*C=2+d*t^2 := by unfold C t;linear_combination -heq
  have hbig : 14≤d*t^2 := hd.trans (le_mul_of_one_le_right (by omega) (by nlinarith))
  have hcp : 0<C := pos_of_mul_pos_right (by linarith only [hc,hbig] : 0<2*P*C) (by omega)
  have hcl : C<P := sub_lt_self _ (mul_pos (by omega) ht)
  have hb : 0<B := by
    have hh : 2*P*B=d*t^2+2*C*t-2 := by
      have h₀ : P=C+d*t := by unfold C;ring
      unfold B
      linear_combination -hc+2*t*h₀
    exact pos_of_mul_pos_right (by nlinarith only [hh,hbig,mul_pos hcp ht] : 0<2*P*B)
      (by omega)
  have he' : (s*C)^2-(s^2-2)*B^2=2 := by unfold B C t d;linear_combination he
  have hdec : C.toNat<P.toNat := by omega
  obtain ⟨n,hn,ha,hb'⟩ := H.entire C B hcp hb he'
  have hh := H.add (n:=(n:ℤ)) (b:=1) (by have := Nat.odd_iff.mp hn;omega) (by decide)
  rw [H.first.1,H.first.2,Nat.cast_one,ha,hb'] at hh
  refine ⟨n+2,by rw [Nat.odd_iff];have := Nat.odd_iff.mp hn;omega,?_⟩
  rw [show ((n+2:ℕ):ℤ)=n+2*(1:ℤ) by omega,hh.1,hh.2]
  unfold B C t d
  constructor <;> ring
termination_by P.toNat
decreasing_by exact hdec

/-- The consecutive-coefficient quartic with coefficient 8 times a square. -/
theorem consecutive {k x y : ℕ} (hk : 0<k) (hx : 0<x) (hy : 0<y)
    (h : 8*k^2*x^4=(8*k^2-1)*y^2+1) : x=1 ∧ y=1 := by
  let s : ℤ := 4*k
  obtain ⟨F,Y,H,_⟩ := make_track s (by unfold s;omega) (by exact dvd_mul_right _ _)
  have hℤ : 8*(k:ℤ)^2*(x:ℤ)^4=(8*(k:ℤ)^2-1)*(y:ℤ)^2+1 := by
    rw [← Nat.cast_inj (R:=ℤ),Nat.cast_add,Nat.cast_mul (8*k^2-1) (y^2),
      Nat.cast_sub (by nlinarith : 1≤8*k^2)] at h
    push_cast at h
    exact h
  have he : (s*(x:ℤ)^2)^2-(s^2-2)*(y:ℤ)^2=2 := by
    unfold s
    linear_combination 2*hℤ
  obtain ⟨n,hn,ha,hb⟩ := H.entire _ _ (by positivity) (by positivity) he
  have hh : F n=x^2 := by exact_mod_cast ha
  have h₁ : n=1 := by
    have := hn.pos
    by_contra h₂
    exact H.square_index n (by omega) hn hh
  rw [h₁,Nat.cast_one,H.first.1] at hh
  rw [h₁,Nat.cast_one,H.first.2] at hb
  exact ⟨by nlinarith,by omega⟩

end OddTrace

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/395053
/-! ## A periodicity lemma for pairs of odd indices

The sign rules are those of the real odd-index Lehmer sequence. The
proof uses the same reciprocity idea as Yuan and Li, Acta Arith. 139
(2009), 275–302, https://doi.org/10.4064/aa139-3-6.
-/
namespace OddIndex

abbrev Pair := ℤ → ℤ → ℤ

def eps (x : ℤ) : ℤ := if x%8=3 ∨ x%8=5 then -1 else 1
def swapSign (x y : ℤ) : ℤ := if eps x= -1 ∧ eps y= -1 then -1 else 1

structure Rules (J : Pair) : Prop where
  reflect : ∀ x y, x%2=1 → y%2=1 → J (-x) y=J x y
  reciprocal : ∀ x y, x%2=1 → y%2=1 → J x y=swapSign x y*J y x
  two : ∀ x y, x%2=1 → y%2=1 → J (x+2*y) y=eps y*J x y

lemma eps_same {x y : ℤ} (h : x%8=y%8) : eps x=eps y := by simp only [eps,h]
lemma eps_sq (x : ℤ) : eps x*eps x=1 := by unfold eps;split <;> norm_num
lemma eps_ne (x : ℤ) : eps x≠0 := by unfold eps;split <;> norm_num
lemma swap_same {x y u v : ℤ} (hx : x%8=u%8) (hy : y%8=v%8) :
    swapSign x y=swapSign u v := by simp only [swapSign,eps_same hx,eps_same hy]

lemma all_steps (f : ℤ → ℤ) (h : ∀ k, f (k+1)=f k) (k : ℤ) : f k=f 0 := by
  induction k using Int.induction_on with
  | zero => rfl
  | succ n ih => exact (h _).trans ih
  | pred n ih =>
    have hh := h (-(n:ℤ)-1)
    rw [sub_add_cancel] at hh
    exact hh.symm.trans ih

variable {J : Pair}

lemma Rules.period (h : Rules J) {x y : ℤ} (hx : x%2=1) (hy : y%2=1) (k : ℤ) :
    J (x+4*k*y) y=J x y := by
  let f := fun i : ℤ => J (x+4*i*y) y
  have ht (i) : f (i+1)=f i := by
    have hh : (x+4*i*y)%2=1 := by rw [mul_assoc];omega
    unfold f
    rw [show x+4*(i+1)*y=x+4*i*y+2*y+2*y by ring,h.two (x+4*i*y+2*y) y (by omega) hy,
      h.two _ _ hh hy,← mul_assoc,eps_sq,one_mul]
  simpa [f] using all_steps f ht k

lemma eight_steps (f k : ℤ → ℤ) (h : ∀ i, f (i+1)=k i*f i)
    (hs : ∀ i, k i*k i=1) (hp : ∀ i, k (i+4)=k i) (i : ℤ) :
    f (i+8)=f i := by
  let w (j : ℤ) := k (j+3)*k (j+2)*k (j+1)*k j
  have step (j : ℤ) : f (j+4)=w j*f j := by
    rw [show j+4=j+3+1 by ring,h,
      show j+3=j+2+1 by ring,h (j+2),
      show j+2=j+1+1 by ring,h (j+1),h j]
    unfold w
    ring
  have per : w (i+4)=w i := by
    unfold w
    rw [show i+4+3=i+3+4 by ring,show i+4+2=i+2+4 by ring,
        show i+4+1=i+1+4 by ring,hp,hp,hp,hp]
  have sqw : w i*w i=1 := by
    rw [← sq]
    simp only [w,mul_pow]
    simp only [sq,hs,one_mul]
  rw [show i+8=i+4+4 by ring,step,step,per,← mul_assoc,sqw,one_mul]

lemma Rules.diagonal (h : Rules J) {x y : ℤ} (hx : x%2=1) (hy : y%2=1) (k : ℤ) :
    J (x+8*k*(x-y)) (y+8*k*(x-y))=J x y := by
  let z (i : ℤ) := x+i*(x-y)
  have hi (i) : z i%2=1 := by
    obtain ⟨n,hn⟩ : (2:ℤ)∣x-y := by omega
    unfold z
    rw [hn,show i*(2*n)=2*(i*n) by ring]
    omega
  have hz (i) : z (i+1)= -z (i-1)+2*z i := by unfold z;ring
  have h8 (i) : z (i+4)%8=z i%8 := by
    unfold z
    rw [add_mul]
    omega
  let f (i : ℤ) := J (z i) (z (i-1))
  let v (i : ℤ) := eps (z i)*swapSign (z (i-1)) (z i)
  have step (i) : f (i+1)=v i*f i := by
    unfold f v
    rw [add_sub_cancel_right,hz,h.two (-z (i-1)) _ (by have := hi (i-1);omega) (hi i),
      h.reflect _ _ (hi (i-1)) (hi i),h.reciprocal _ _ (hi (i-1)) (hi i),mul_assoc]
  have sqv (i) : v i*v i=1 := by
    unfold v
    rw [mul_mul_mul_comm,eps_sq,one_mul]
    unfold swapSign
    split <;> norm_num
  have perp (i) : v (i+4)=v i := by
    unfold v
    rw [eps_same (h8 i),show i+4-1=i-1+4 by ring,swap_same (h8 (i-1)) (h8 i)]
  have ht := all_steps (fun j => f (8*j)) (fun j => by
    rw [show 8*(j+1)=8*j+8 by ring]
    exact eight_steps f v step sqv perp _) k
  dsimp only [f,z] at ht
  rw [show x+(8*k-1)*(x-y)=y+8*k*(x-y) by ring,mul_zero,
    show x+(0-1)*(x-y)=y by ring,zero_mul,add_zero] at ht
  exact ht

end OddIndex


namespace OddIndex

/-- Move along a fixed direction by eight times the determinant. -/
def Along (J : Pair) (a b : ℤ) : Prop :=
  ∀ x y k : ℤ, x%2=1 → y%2=1 →
  J (x+8*k*a*(x*b-y*a)) (y+8*k*b*(x*b-y*a))=J x y

variable {J : Pair} {a b : ℤ}

lemma increment (x k u d : ℤ) : (x+8*k*u*d)%8=x%8 := by
  simp only [mul_assoc]
  omega

lemma Along.exchange (h : Rules J) (H : Along J a b) : Along J b a := by
  intro x y k hx hy
  have h1 := increment x k b (x*a-y*b)
  have h2 := increment y k a (x*a-y*b)
  rw [h.reciprocal (x+8*k*b*(x*a-y*b)) (y+8*k*a*(x*a-y*b)) (by omega) (by omega),
    swap_same h1 h2,h.reciprocal _ _ hx hy]
  have ht := H y x (-k) hy hx
  rw [show y+8*(-k)*a*(y*b-x*a)=y+8*k*a*(x*a-y*b) by ring,
      show x+8*(-k)*b*(y*b-x*a)=x+8*k*b*(x*a-y*b) by ring] at ht
  rw [ht]

lemma Along.negate (h : Rules J) (H : Along J a b) : Along J (-a) b := by
  intro x y k hx hy
  have ht := H (-x) y (-k) (by omega) hy
  rw [show -x+8*(-k)*a*(-x*b-y*a)= -(x+8*k*(-a)*(x*b-y*(-a))) by ring,
    show y+8*(-k)*b*(-x*b-y*a)=y+8*k*b*(x*b-y*(-a)) by ring] at ht
  have h1 := increment x k (-a) (x*b-y*(-a))
  have h2 := increment y k b (x*b-y*(-a))
  rw [h.reflect (x+8*k*(-a)*(x*b-y*(-a))) (y+8*k*b*(x*b-y*(-a)))
    (by omega) (by omega),h.reflect _ _ hx hy] at ht
  exact ht

lemma Along.absolute (h : Rules J) (H : Along J (a.natAbs:ℤ) b) : Along J a b := by
  rw [Int.natCast_natAbs] at H
  rcases abs_choice a with he|he
  · rwa [he] at H
  rw [he] at H
  simpa only [neg_neg] using Along.negate h H

lemma Along.shear (h : Rules J) (H : Along J (a-2*b) b) : Along J a b := by
  intro x y k hx hy
  let u := x+8*k*a*(x*b-y*a)
  let v := y+8*k*b*(x*b-y*a)
  have h1 : u%8=x%8 := increment _ _ _ _
  have h2 : v%8=y%8 := increment _ _ _ _
  have ht := H (x-2*y) y k (by omega) hy
  rw [show x-2*y+8*k*(a-2*b)*((x-2*y)*b-y*(a-2*b))=u-2*v by unfold u v;ring,
    show y+8*k*b*((x-2*y)*b-y*(a-2*b))=v by unfold v;ring] at ht
  change J u v=J x y
  have hv := h.two (u-2*v) v (by omega) (by omega)
  have hy' := h.two (x-2*y) y (by omega) hy
  rw [sub_add_cancel,ht,eps_same h2] at hv
  rw [sub_add_cancel] at hy'
  exact hv.trans hy'.symm

lemma Rules.direction (h : Rules J) (c d : ℕ) : Along J (c:ℤ) (d:ℤ) := by
  suffices H : ∀ n : ℕ, ∀ a b : ℕ, a+b≤n → Along J (a:ℤ) (b:ℤ) from H (c+d) c d le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have descend (a b : ℕ) (h₀ : a+b≤n) (h₁ : b<a) : Along J (a:ℤ) (b:ℤ) := by
      by_cases hb : b=0
      · subst b
        intro x y k hx hy
        have ht := h.period hx hy (-2*k*a*a)
        rw [show x+4*(-2*k*a*a)*y=x+8*k*(a:ℤ)*(x*0-y*a) by ring] at ht
        simpa only [Nat.cast_zero,mul_zero,zero_mul,add_zero] using ht
      apply Along.shear h
      apply Along.absolute h
      have hh : ((a:ℤ)-2*b).natAbs+b<n := by omega
      exact ih _ hh _ _ le_rfl
    intro a b hn
    rcases lt_trichotomy a b with he|he|he
    · exact Along.exchange h (descend b a (by omega) he)
    · subst b
      intro x y k hx hy
      convert h.diagonal hx hy (k*a*a) using 2 <;> ring
    exact descend a b hn he

/-- For arguments ax+r and bx+s, the symbol has period 8(rb-sa). -/
theorem Rules.periodic_pair (h : Rules J) (a b : ℕ) (x y r s : ℤ)
    (hx : ((a:ℤ)*x+r)%2=1) (hy : ((b:ℤ)*x+s)%2=1)
    (he : 8*(r*b-s*a) ∣ y-x) :
    J ((a:ℤ)*y+r) ((b:ℤ)*y+s)=J ((a:ℤ)*x+r) ((b:ℤ)*x+s) := by
  obtain ⟨k,hk⟩ := he
  have hv : y=x+8*(r*b-s*a)*k := by linarith only [hk]
  rw [hv]
  have ht := h.direction a b _ _ k hx hy
  rw [show (a:ℤ)*x+r+8*k*a*(((a:ℤ)*x+r)*b-((b:ℤ)*x+s)*a)=
     (a:ℤ)*(x+8*(r*b-s*a)*k)+r by ring,
     show (b:ℤ)*x+s+8*k*b*(((a:ℤ)*x+r)*b-((b:ℤ)*x+s)*a)=
     (b:ℤ)*(x+8*(r*b-s*a)*k)+s by ring] at ht
  exact ht

end OddIndex


namespace OddIndex

def near (x y : ℤ) := (x+y)%(2*y)-y
def coefficient (x y : ℤ) := (x+y)/(2*y)
def nextSign (x y : ℤ) :=
  if coefficient x y%2=0 then (1:ℤ) else eps y

/-- Zero signals no certificate. Any nonzero return certifies the exact sign. -/
def readPair : ℕ → ℤ → ℤ → ℤ
  | 0,_,_ => 0
  | l+1,x,y =>
    if y=1 then 1 else
      let t := |near x y|
      nextSign x y * swapSign t y * readPair l y t

lemma near_decomp (x y : ℤ) : near x y+2*coefficient x y*y=x := by
  unfold near coefficient
  linear_combination Int.emod_add_mul_ediv (x+y) (2*y)

lemma near_odd {x : ℤ} (hx : x%2=1) (y : ℤ) : near x y%2=1 := by
  have hh := near_decomp x y
  rw [mul_assoc] at hh
  omega

variable {J : Pair}

lemma Rules.evaluate_step (h : Rules J) {x y : ℤ} (hx : x%2=1) (hy : y%2=1) :
    J x y=nextSign x y * swapSign |near x y| y * J y |near x y| := by
  have ht := near_odd hx y
  have ha : |near x y|%2=1 := by rcases abs_choice (near x y) with e|e <;> rw [e] <;> omega
  have hg : J (near x y) y=swapSign |near x y| y * J y |near x y| := by
    rw [← h.reciprocal _ _ ha hy]
    rcases abs_choice (near x y) with he|he
    · rw [he]
    rw [he,h.reflect _ _ ht hy]
  have hh := near_decomp x y
  rw [mul_assoc,← hg]
  unfold nextSign
  split
  · next he =>
      have heq : x=near x y+4*(coefficient x y/2)*y := by
        have hm : coefficient x y=2*(coefficient x y/2) := by omega
        rw [hm] at hh
        linarith only [hh]
      exact (congrArg (fun r => J r y) heq).trans ((h.period ht hy _).trans (one_mul _).symm)
  next he =>
    have heq : x=near x y+2*y+4*(coefficient x y/2)*y := by
      have hm : coefficient x y=2*(coefficient x y/2)+1 := by omega
      rw [hm] at hh
      linarith only [hh]
    have hh' := h.period (x:=near x y+2*y) (by omega) hy (coefficient x y/2)
    rw [← heq,h.two _ _ ht hy] at hh'
    exact hh'

lemma Rules.evaluate (h : Rules J) (h₁ : ∀ x : ℤ, x%2=1 → J x 1=1) (n : ℕ) (x y : ℤ)
    (hx : x%2=1) (hy : y%2=1) (hr : readPair n x y≠0) :
    J x y=readPair n x y := by
  induction n generalizing x y with
  | zero => exact (hr rfl).elim
  | succ n ih =>
    rw [readPair] at hr ⊢
    by_cases e : y=1
    · rw [if_pos e,e,h₁ x hx]
    rw [if_neg e] at hr ⊢
    have ht := near_odd hx y
    have ha : |near x y|%2=1 := by rcases abs_choice (near x y) with e|e <;> rw [e] <;> omega
    have hn : readPair n y |near x y|≠0 := right_ne_zero_of_mul hr
    exact (h.evaluate_step hx hy).trans
      (congrArg (fun v => nextSign x y*swapSign |near x y| y*v) (ih _ _ hy ha hn))

lemma Rules.replace_left (h : Rules J) {x y w : ℤ} (hw : w%2=1) (hy : y%2=1)
    (he : 4*y ∣ x-w) : J x y=J w y := by
  obtain ⟨k,hk⟩ := he
  rw [show x=w+4*k*y by linarith only [hk]]
  exact h.period hw hy k

end OddIndex



namespace OddIndex

structure Condition (J : Pair) (p : ℤ) (m : Bool) : Prop extends Rules J where
  unit : ∀ x : ℤ, x%2=1 → J x 1=1
  restriction : ∀ q : ℕ, q%2=1 → J p q ≠ 0 →
    J p q=if m then jacobiSym p q else 1

def startModuli : List ℕ := [3,5,7,9,15,21,35,45,63,105,315]

def agreesAt (m : Bool) (x q : ℕ) : Bool :=
  let c := readPair 324 x q
  decide (c=0 ∨ c=(if m then jacobiSym (x:ℤ) q else 1))

def route (m : Bool) (x : ℤ) : Prop :=
  (x%3=1 ∧ (x%5=1 ∨ (m=true ∧ x%5=3))) ∨
  (if m then x%315=8 else x%315=307)

lemma start_properties : ∀ q ∈ startModuli, q%2=1 ∧ (4*q:ℤ) ∣ 1260 := by
  unfold startModuli
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
lemma initial_table :
    (List.range 1260).all (fun x =>
      !(decide (x%4=1 ∧ x%3≠0 ∧ x%5≠0 ∧ (x%7≠0 ∨ x=1253))) ||
      [false,true].all fun m =>
        !(startModuli.all (agreesAt m x)) ||
        decide (((x:ℤ)%3=1 ∧ ((x:ℤ)%5=1 ∨ (m=true ∧ (x:ℤ)%5=3))) ∨
          (if m then (x:ℤ)%315=8 else (x:ℤ)%315=307)))=true := by
  decide +kernel

variable {J : Pair} {p : ℤ} {m : Bool}

lemma Condition.base (hc : Condition J p m) (hp : p%4=1) (h3 : p%3≠0)
    (h5 : p%5≠0) (h7 : p%7≠0 ∨ p= -7) : route m p := by
  let z := (p%1260).toNat
  have hz : (z:ℤ)=p%1260 := by unfold z;omega
  have he : (1260:ℤ) ∣ p-z := by omega
  have hs : (z:ℤ)%2=1 := by omega
  have hstart : startModuli.all (agreesAt m z)=true := by
    rw [List.all_eq_true]
    intro q hq
    obtain ⟨ho,hd⟩ := start_properties q hq
    have hq' : (q:ℤ)%2=1 := by omega
    have hj := hc.toRules.replace_left hs hq' (hd.trans he)
    have hn : jacobiSym p q=jacobiSym z q := by
      apply jacobiSym.mod_left'
      symm
      exact Int.modEq_iff_dvd.mpr ((dvd_mul_left (q:ℤ) 4).trans (hd.trans he))
    unfold agreesAt
    apply decide_eq_true
    by_cases hn' : readPair 324 z q=0
    · exact Or.inl hn'
    right
    have hv := hj.trans (hc.toRules.evaluate hc.unit 324 _ _ hs hq' hn')
    rw [← hv,hc.restriction q ho (by rw [hv];exact hn'),hn]
  have hi := List.all_eq_true.mp initial_table z (List.mem_range.mpr (by omega))
  have hh : z%4=1 ∧ z%3≠0 ∧ z%5≠0 ∧ (z%7≠0 ∨ z=1253) := by omega
  rw [decide_eq_true hh,Bool.not_true,Bool.false_or] at hi
  have ht := List.all_eq_true.mp hi m ((show ∀ x : Bool, x∈[false,true] by decide) m)
  simp only [hstart,Bool.not_true,Bool.false_or,decide_eq_true_eq] at ht
  unfold route
  rw [show p%3=(z:ℤ)%3 by omega,show p%5=(z:ℤ)%5 by omega,show p%315=(z:ℤ)%315 by omega]
  exact ht

end OddIndex


namespace OddIndex

lemma endless {p l : ℤ} (hl : l.natAbs≠1) (h₀ : l ∣ p)
    (hs : ∀ (k : ℕ) (u : ℤ), p=l^(k+1)*u → l ∣ u) : p=0 := by
  by_contra hn
  have hm : ∀ k : ℕ, l^(k+1) ∣ p := by
    intro k
    induction k with
    | zero => simpa using h₀
    | succ k ih =>
      obtain ⟨u,hu⟩ := ih
      obtain ⟨v,hv⟩ := hs k u hu
      exact ⟨v,by rw [hu,hv,← mul_assoc,← pow_succ]⟩
  obtain ⟨k,hk⟩ := FiniteMultiplicity.def.mp (Int.finiteMultiplicity_iff.mpr ⟨hl,hn⟩)
  exact hk (hm k)

def threeSet : List ℕ := [3,9,27,81]

lemma three_range (k : ℕ) : 3^(k+1)%120 ∈ threeSet := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ,Nat.mul_mod]
    exact (show ∀ u ∈ threeSet, u*(3%120)%120 ∈ threeSet by unfold threeSet;decide) _ ih

def good3 (m : Bool) (z t D : ℕ) : Bool :=
  let a := (t:ℤ)*z+1
  let v := readPair 1240 a (3*D*z)
  decide (v≠0 ∧ v≠(if m then jacobiSym a D else 1))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 50000 in
lemma three_table : ∀ z ∈ threeSet, ∀ t : Fin 60, ∀ m : Bool,
    (t.val*z+1)%4=1 →
    ((t.val*z+1)%5=1 ∨ (m=true ∧ (t.val*z+1)%5=3)) →
    t.val%3≠0 → ∃ D ∈ ([1,5] : List ℕ), good3 m z t.val D=true := by
  unfold threeSet
  decide +kernel

lemma three_symbol (p : ℤ) (hp : p%3=1) (k D : ℕ) (hd : 0<D) :
    jacobiSym p (3*D*3^(k+1))=jacobiSym p D := by
  have h : jacobiSym p 3=1 := by
    rw [jacobiSym.mod_left,show p%(↑(3:ℕ):ℤ)=1 from hp,jacobiSym.one_left]
  rw [jacobiSym.mul_right' _ (by positivity) (by positivity),jacobiSym.pow_right,
    jacobiSym.mul_right' _ (by decide) hd.ne',h,one_pow,mul_one,one_mul]

variable {J : Pair} {p : ℤ} {m : Bool}

set_option maxHeartbeats 1800000 in
lemma Condition.rise_three (hc : Condition J p m) (hp : p%4=1) (h3 : p%3=1)
    (h5 : p%5=1 ∨ (m=true ∧ p%5=3)) : p=1 := by
  apply sub_eq_zero.mp
  apply endless (l:=3) (by decide) (by omega)
  intro k u hu
  let X : ℕ := 3^(k+1)
  let z := X%120
  let t := (u%60).toNat
  have hr : z ∈ threeSet := three_range k
  have hx : (X:ℤ)%120=z := by unfold z;omega
  have ht : (t:ℤ)=u%60 := by unfold t;omega
  have hu' : p-1=(X:ℤ)*u := by unfold X;push_cast;exact hu
  obtain ⟨v,hv⟩ : (60:ℤ) ∣ u-t := by omega
  obtain ⟨w,hw⟩ : (120:ℤ) ∣ (X:ℤ)-z := by omega
  let A := (t:ℤ)*z+1
  have hA : (60:ℤ) ∣ p-A := by
    refine ⟨(X:ℤ)*v+2*t*w,?_⟩
    unfold A
    linear_combination hu'+(X:ℤ)*hv+(t:ℤ)*hw
  by_contra hno
  have hA' : (((t*z+1:ℕ):ℤ))=A := by simp [A]
  obtain ⟨D,hD,hd⟩ := three_table z hr ⟨t,by omega⟩ m
    (by change (t*z+1)%4=1;omega)
    (by
      change (t*z+1)%5=1 ∨ m=true ∧ (t*z+1)%5=3
      rcases h5 with e|⟨em,e⟩
      · exact Or.inl (by omega)
      exact Or.inr ⟨em,by omega⟩)
    (by change t%3≠0;omega)
  have hD0 : 0<D := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hD
    rcases hD with rfl|rfl <;> decide
  have hn : ((3*D:ℕ):ℤ)*z%2=1 := by
    have hv : ∀ i ∈ threeSet, ∀ d ∈ ([1,5] : List ℕ), (3*d*i)%2=1 := by
      unfold threeSet;decide
    exact_mod_cast hv z hr D hD
  have hn' : 8*((1:ℤ)*(3*D:ℕ)-0*(t:ℤ)) ∣ (X:ℤ)-z := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hD
    rcases hD with rfl|rfl <;> norm_num <;> omega
  have hread : readPair 1240 A (↑(3*D:ℕ)*z)≠0 ∧
      readPair 1240 A (↑(3*D:ℕ)*z)≠(if m then jacobiSym A D else 1) := by
    simpa only [A,Nat.cast_mul,Nat.cast_ofNat] using of_decide_eq_true hd
  have he : J A (↑(3*D:ℕ)*z)=readPair 1240 A (↑(3*D:ℕ)*z) :=
    hc.toRules.evaluate hc.unit _ _ _ (by omega) hn hread.1
  have hp' : J ((t:ℤ)*X+1) (↑(3*D:ℕ)*X)=J A (↑(3*D:ℕ)*z) := by
    simpa only [add_zero,A] using hc.toRules.periodic_pair t (3*D) z X 1 0
      (by change A%2=1;omega) (by rw [add_zero];exact hn) hn'
  have hdiv : 4*((3*D:ℕ):ℤ)*(X:ℤ) ∣ p-((t:ℤ)*X+1) := by
    have hm : p-((t:ℤ)*X+1)=60*v*(X:ℤ) := by linear_combination hu'+(X:ℤ)*hv
    rw [hm]
    apply mul_dvd_mul_right
    apply dvd_mul_of_dvd_left
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hD
    rcases hD with rfl|rfl <;> decide
  let q := 3*D*X
  have hq : q%2=1 := Nat.odd_iff.mp (Odd.mul (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hD
    rcases hD with rfl|rfl <;> decide) (Odd.pow (by decide : Odd (3:ℕ))))
  have hq' : (q:ℤ)%2=1 := by omega
  have ht' : ((t:ℤ)*X+1)%2=1 := by
    rw [show (t:ℤ)*X+1=p-60*(v*X) by linear_combination -hu'-(X:ℤ)*hv]
    omega
  have ha : J p q=readPair 1240 A (↑(3*D:ℕ)*z) := by
    rw [hc.toRules.replace_left ht' hq' (by unfold q; rw [Nat.cast_mul,← mul_assoc];exact hdiv)]
    unfold q
    rw [Nat.cast_mul,hp',he]
  have hm : jacobiSym p q=jacobiSym A D := by
    rw [three_symbol p h3 k D hD0]
    apply jacobiSym.mod_left'
    symm
    apply Int.modEq_iff_dvd.mpr
    exact dvd_trans (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hD
                        rcases hD with rfl|rfl <;> decide : (D:ℤ) ∣ 60) hA
  have ht₁ := hc.restriction q hq (by rw [ha];exact hread.1)
  rw [ha,hm] at ht₁
  exact hread.2 ht₁

end OddIndex


namespace OddIndex

def smallD : List ℕ := [1,3,7,9,21,63]

def good5 (z t D a : ℕ) : Bool :=
  let y := D*z%320
  decide ((a*D)%5=t ∧ (a*y)%4=1 ∧ readPair 1700 ((a:ℤ)*y+(-8)) (5*y)= -1)

lemma Dsmall : ∀ d∈smallD, 0<d ∧ d%2=1 ∧ d∣63 := by unfold smallD;decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12500000 in
lemma five_table : ∀ z : Fin 320, z.val%20=5 → ∀ t : Fin 5, t.val≠0 →
    ∃ D ∈ smallD, ∃ a ∈ List.range 20, good5 z.val t.val D a=true := by
  unfold smallD
  decide +kernel

lemma five_range (k : ℕ) : 5^(k+1)%20=5 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ,Nat.mul_mod,ih]

lemma symbol_eight {q : ℕ} (hq : q%2=1) : jacobiSym 8 q=eps q := by
  have ho := Nat.odd_iff.mpr hq
  rw [show (8:ℤ)=4*2 by norm_num,jacobiSym.mul_left,jacobiSym.at_four ho,one_mul,
    jacobiSym.at_two ho,ZMod.χ₈_nat_eq_if_mod_eight]
  unfold eps
  split_ifs <;> omega

lemma symbol_five {p : ℤ} (hp : p%315=8) (k D : ℕ) (hd : 0<D) (hd' : D∣63) :
    jacobiSym p (5*(D*5^(k+1)))=jacobiSym 8 (5*(D*5^(k+1))) := by
  have h5 : jacobiSym p 5=jacobiSym 8 5 := by
    apply jacobiSym.mod_left'
    omega
  have hD : jacobiSym p D=jacobiSym 8 D := by
    apply jacobiSym.mod_left'
    symm
    apply Int.modEq_iff_dvd.mpr
    exact dvd_trans (by exact_mod_cast hd' : (D:ℤ)∣63) (by omega)
  simp only [jacobiSym.mul_right' _ (show (5:ℕ)≠0 by decide)
    (show D*5^(k+1)≠0 by positivity),jacobiSym.mul_right' _ hd.ne'
      (show (5:ℕ)^(k+1)≠0 by positivity),jacobiSym.pow_right,h5,hD]

def orient (p : ℤ) (m : Bool) := if m then -p else p
def translate (p : ℤ) (m : Bool) (q : ℕ) :=
  if m then orient p m+2*q else orient p m

variable {J : Pair} {p : ℤ} {m : Bool}

lemma Condition.shift_five (hc : Condition J p m) (hp : p%4=1)
    (he : if m then p%315=8 else p%315=307) (k D : ℕ) (hd : D∈smallD) :
    let q := 5*(D*5^(k+1))
    J (translate p m q) q≠ -1 := by
  let q := 5*(D*5^(k+1))
  obtain ⟨hD,hd2,hd3⟩ := Dsmall D hd
  have ho : q%2=1 := Nat.odd_iff.mp ((by decide : Odd (5:ℕ)).mul
    ((Nat.odd_iff.mpr hd2).mul (Odd.pow (by decide : Odd (5:ℕ)))))
  have ho' : (q:ℤ)%2=1 := by omega
  change J (translate p m q) q≠ -1
  cases m
  · simp only [translate,orient,Bool.false_eq_true,if_false]
    intro h
    have H := hc.restriction q ho (by omega)
    simp only [Bool.false_eq_true,if_false] at H
    omega
  simp only [translate,orient,if_true]
  rw [hc.two (-p) _ (by omega) ho',hc.reflect _ _ (by omega) ho']
  intro h
  have hn : J p q≠0 := by intro hz;rw [hz,mul_zero] at h;omega
  have hr := hc.restriction q ho hn
  simp only [if_true] at he hr
  rw [hr,show jacobiSym p q=jacobiSym 8 q from symbol_five he k D hD hd3,
    symbol_eight ho,eps_sq] at h
  omega

lemma modulus_five (k D a : ℕ) (t u : ℤ) (h : t+8=(5:ℤ)^(k+1)*u)
    (ht : t%315=307) (hd : D ∈ smallD) (ha : (a*D:ℤ)%5=u%5) :
    ((5*(D*5^(k+1)):ℕ):ℤ) ∣ t-((a:ℤ)*(D*5^(k+1):ℕ)+(-8)) := by
  obtain ⟨_,_,hg⟩ := Dsmall D hd
  have hv : (D:ℤ) ∣ 63 := by exact_mod_cast hg
  have hc : IsCoprime (D:ℤ) (5:ℤ) :=
    (show IsCoprime (63:ℤ) 5 from ⟨2,-25,by decide⟩).of_isCoprime_of_dvd_left hv
  have h₀ : (D:ℤ) ∣ u :=
    (show IsCoprime (D:ℤ) ((5:ℤ)^(k+1)) from hc.pow_right).dvd_of_dvd_mul_left
      (by rw [← h];exact hv.trans (by omega))
  have h₁ := hc.mul_dvd (dvd_sub h₀ (dvd_mul_left _ (a:ℤ)))
    (show (5:ℤ) ∣ u-a*D by omega)
  obtain ⟨w,hw⟩ := h₁
  refine ⟨w,?_⟩
  push_cast
  linear_combination h+(5:ℤ)^(k+1)*hw

end OddIndex


namespace OddIndex

variable {J : Pair} {p : ℤ} {m : Bool}

lemma coprime_four (q : ℕ) (hq : q%2=1) : IsCoprime (4:ℤ) (q:ℤ) := by
  obtain ⟨a,ha⟩ : (2:ℤ) ∣ (q:ℤ)-1 := by omega
  have h : IsCoprime (2:ℤ) (q:ℤ) := ⟨-a,1,by linarith only [ha]⟩
  rw [show (4:ℤ)=2^2 by norm_num]
  exact h.pow_left

set_option maxHeartbeats 1600000 in
lemma Condition.witness_five (hc : Condition J p m) {k D a : ℕ} (hD : D∈smallD)
    {t : ℕ} (ht : good5 (5^(k+1)%320) t D a=true) :
    let Y := D*5^(k+1)
    ((a:ℤ)*Y+(-8))%4=1 ∧ J ((a:ℤ)*Y+(-8)) (5*(Y:ℤ))= -1 := by
  let Y := D*5^(k+1)
  let y := Y%320
  have h₀ : D*(5^(k+1)%320)%320=y := by
    unfold y Y
    rw [Nat.mul_mod D (5^(k+1)),Nat.mul_mod D (_%320),Nat.mod_mod]
  unfold good5 at ht
  rw [h₀] at ht
  have hh := of_decide_eq_true ht
  have hd := (Dsmall D hD).2.1
  have hY : Y%2=1 := Nat.odd_iff.mp
    ((Nat.odd_iff.mpr hd).mul (Odd.pow (by decide : Odd (5:ℕ))))
  have hw : (320:ℤ) ∣ (Y:ℤ)-y := by unfold y;omega
  have hA : ((a:ℤ)*y+(-8))%4=1 := by
    have : (((a*y:ℕ):ℤ))%4=1 := by exact_mod_cast hh.2.1
    rw [Nat.cast_mul] at this
    omega
  have hB : (↑(5:ℕ)*(y:ℤ)+0)%2=1 := by norm_num;unfold y;omega
  have hZ : readPair 1700 ((a:ℤ)*y+(-8)) (5*(y:ℤ))= -1 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hh.2.2
  have hu := hc.toRules.evaluate hc.unit 1700 ((a:ℤ)*y+(-8)) (5*y)
    (by omega) (by norm_num at hB;omega) (by rw [hZ];decide)
  have he := hc.toRules.periodic_pair a 5 y Y (-8) 0 (by omega) hB
    (by norm_num;omega)
  norm_num only [Nat.cast_ofNat,add_zero] at he
  refine ⟨?_,he.trans (hu.trans hZ)⟩
  obtain ⟨w,hw⟩ := hw
  have hh₀ : (4:ℤ) ∣ (a:ℤ)*Y-a*y := ⟨80*a*w,by linear_combination (a:ℤ)*hw⟩
  have hm : (a:ℤ)*y+(-8) ≡ (a:ℤ)*Y+(-8) [ZMOD 4] := by
    rw [Int.modEq_iff_dvd,add_sub_add_right_eq_sub]
    exact hh₀
  exact Eq.trans (show ((a:ℤ)*Y+(-8))%4=((a:ℤ)*y+(-8))%4 from hm.symm) hA

set_option maxHeartbeats 1800000 in
lemma Condition.rise_five (hc : Condition J p m) (hp : p%4=1)
    (he : if m then p%315=8 else p%315=307) : False := by
  let T := orient p m
  have ht : T%315=307 := by unfold T orient;cases m <;> simp at he ⊢ <;> omega
  have ht' : T%2=1 := by unfold T orient;split <;> omega
  suffices H : T+8=0 by omega
  apply endless (l:=5) (by decide) (by omega)
  intro k u hu
  by_contra hn
  let z := 5^(k+1)%320
  let t := (u%5).toNat
  have hz : z%20=5 := by have := five_range k;unfold z;omega
  have th : t < 5 ∧ t≠0 := by unfold t;omega
  obtain ⟨D,hD,a,_,hg⟩ := five_table ⟨z,Nat.mod_lt _ (by decide)⟩ hz ⟨t,th.1⟩ th.2
  let Y := D*5^(k+1)
  let q := 5*Y
  have hq : q%2=1 := Nat.odd_iff.mp ((by decide : Odd (5:ℕ)).mul
    ((Nat.odd_iff.mpr (Dsmall D hD).2.1).mul (Odd.pow (by decide : Odd (5:ℕ)))))
  have ha : (a:ℤ)*D%5=u%5 := by
    have ht₁ : a*D%5=t := (of_decide_eq_true hg).1
    have ht₂ : (((a*D:ℕ):ℤ))%5=t := by exact_mod_cast ht₁
    rw [Nat.cast_mul] at ht₂
    unfold t at ht₂
    omega
  obtain ⟨ha₄,hJ⟩ := hc.witness_five (k:=k) hD (a:=a) (t:=t) hg
  change ((a:ℤ)*Y+(-8))%4=1 at ha₄
  have hd : (q:ℤ) ∣ T-((a:ℤ)*Y+(-8)) := modulus_five k D a T u hu ht hD ha
  have hd₁ : (q:ℤ) ∣ translate p m q-((a:ℤ)*Y+(-8)) := by
    change (q:ℤ) ∣ (if m then T+2*q else T)-_
    split
    · rw [add_sub_right_comm]
      exact dvd_add hd (dvd_mul_left _ _)
    exact hd
  have hd₂ : (4:ℤ) ∣ translate p m q-((a:ℤ)*Y+(-8)) := by
    unfold translate orient
    cases m <;> simp only [if_true,Bool.false_eq_true,if_false] <;> omega
  have hr := hc.toRules.replace_left (by omega : ((a:ℤ)*Y+(-8))%2=1)
    (by omega : (q:ℤ)%2=1) ((coprime_four q hq).mul_dvd hd₂ hd₁)
  apply hc.shift_five hp he k D hD
  change J (translate p m q) (q:ℤ)= -1
  rw [hr,show (q:ℤ)=5*(Y:ℤ) by unfold q; norm_cast]
  exact hJ

theorem Condition.index_one (h : Condition J p m) (hp : p%4=1) (h3 : p%3≠0)
    (h5 : p%5≠0) (h7 : p%7≠0 ∨ p= -7) : p=1 := by
  rcases h.base hp h3 h5 h7 with ⟨e,t⟩|e
  · exact h.rise_three hp e t
  exact (h.rise_five hp e).elim

end OddIndex


/-! ## The odd indices for x² − d y² = 2 -/
namespace OddIndex
open Zsqrtd

abbrev RealOrder (d : ℕ) := Zsqrtd (d:ℤ)

structure Point (d : ℕ) where
  z : RealOrder d
  hd : Odd d
  pos : 0<z.re
  other : 0<z.im
  hn : z.norm=2

variable {d : ℕ} (A : Point d)

lemma Point.norm_eq : A.z.re^2-(d:ℤ)*A.z.im^2=2 := by
  have h := A.hn
  rw [norm_def] at h
  linarith only [h]

lemma Point.large : 1<A.z.re := by
  have hd : (0:ℤ)<d := by exact_mod_cast A.hd.pos
  have h : A.z.im^2>0 := sq_pos_of_ne_zero A.other.ne'
  have ht := mul_pos hd h
  nlinarith only [ht,A.norm_eq,A.pos]

lemma Point.mod_two : A.z.re%2=1 := by
  have h : (A.z.re:ZMod 4)^2-(d:ZMod 4)*(A.z.im:ZMod 4)^2=2 := by
    simpa only [Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] using
      congrArg (fun a : ℤ => (a:ZMod 4)) A.norm_eq
  have tab : ∀ a b c : ZMod 4, a^2-c*b^2=2 → c.val%2=1 → a.val%2=1 := by decide +kernel
  have ht := tab A.z.re A.z.im d h (by
    rw [ZMod.val_natCast]
    have := Nat.odd_iff.mp A.hd
    omega)
  have he := ZMod.val_intCast (n:=4) A.z.re
  omega

def Point.step (A : Point d) : RealOrder d :=
  ⟨A.z.re^2-1,A.z.re*A.z.im⟩

lemma Point.step_norm : A.step.norm=1 := by
  simp only [step,norm_def]
  linear_combination A.z.re^2*A.norm_eq

def Point.unit (A : Point d) : (RealOrder d)ˣ where
  val := A.step
  inv := star A.step
  val_inv := by rw [← norm_eq_mul_conj,A.step_norm,Int.cast_one]
  inv_val := by rw [mul_comm,← norm_eq_mul_conj,A.step_norm,Int.cast_one]

lemma Point.star_step : star A.step * A.z=star A.z := by
  ext
  · simp only [step,re_mul,re_star,im_star]
    linear_combination A.z.re*A.norm_eq
  simp only [step,im_mul,re_star,im_star]
  ring

def Point.rot (A : Point d) (i : ℤ) : RealOrder d := ↑(A.unit^i)
def Point.walk (A : Point d) (i : ℤ) : RealOrder d := A.rot i*A.z

lemma Point.rot_add (i j : ℤ) : A.rot (i+j)=A.rot i*A.rot j := by
  rw [rot,zpow_add,Units.val_mul]
  rfl

lemma Point.rot_star (i : ℤ) : star (A.rot i)=A.rot (-i) := by
  let g := Units.map (starRingEnd (RealOrder d)).toMonoidHom
  have hu : g A.unit=A.unit⁻¹ := Units.ext rfl
  have hh := map_zpow g A.unit i
  rw [hu,inv_zpow,← zpow_neg] at hh
  exact congrArg Units.val hh

lemma Point.walk_zero : A.walk 0=A.z := by simp [walk,rot]

lemma Point.walk_add (i j : ℤ) : A.walk (i+j)=A.rot i*A.walk j := by
  rw [walk,rot_add,mul_assoc,walk]

lemma Point.rot_one : A.rot 1=A.step := by rw [rot,zpow_one]; rfl

lemma Point.walk_star (i : ℤ) : A.walk (-i-1)=star (A.walk i) := by
  rw [sub_eq_add_neg,walk_add,walk,← A.rot_star 1,A.rot_one,A.star_step,
    walk,star_mul,A.rot_star,mul_comm]

lemma Point.walk_norm (i : ℤ) : (A.walk i).norm=2 := by
  have hmul : A.walk i*star (A.walk i)=A.z*star A.z := by
    rw [walk,star_mul,rot_star]
    calc
      _ = (A.rot i*A.rot (-i))*(A.z*star A.z) := by ring
      _ = _ := by rw [← rot_add,add_neg_cancel];simp [rot]
  have he := congrArg Zsqrtd.re hmul
  rw [← norm_eq_mul_conj,← norm_eq_mul_conj,re_intCast,re_intCast,A.hn] at he
  exact he

lemma Point.walk_pos_nat (i : ℕ) :
    0<(A.walk i).re ∧ 0<(A.walk i).im ∧ A.z.re ∣ (A.walk i).re := by
  induction i with
  | zero => rw [Nat.cast_zero,walk_zero];exact ⟨A.pos,A.other,dvd_refl _⟩
  | succ i ih =>
    have hd : (0:ℤ)<d := by exact_mod_cast A.hd.pos
    have hu := A.pos
    have hv := A.other
    have ht : 0<A.z.re^2-1 := by nlinarith only [A.large]
    obtain ⟨ha,hb,hc⟩ := ih
    rw [Nat.cast_succ,add_comm,walk_add,rot_one]
    simp only [re_mul,im_mul,step]
    refine ⟨by positivity,by positivity,?_⟩
    exact dvd_add (dvd_mul_of_dvd_right hc _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _)

lemma Point.walk_pos (i : ℤ) : 0<(A.walk i).re ∧ A.z.re ∣ (A.walk i).re := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, (A.walk i).re=(A.walk k).re := by
    rcases le_or_gt 0 i with h|h
    · exact ⟨i.toNat,by rw [Int.toNat_of_nonneg h]⟩
    exact ⟨(-i-1).toNat,by rw [Int.toNat_of_nonneg (show 0 ≤ -i-1 by omega),
      walk_star,re_star]⟩
  rw [hk]
  exact ⟨(A.walk_pos_nat k).1,(A.walk_pos_nat k).2.2⟩

end OddIndex


namespace OddIndex
open Zsqrtd

variable {d : ℕ} (A : Point d)

def half (n : ℤ) := (n-1)/2
def Point.F (A : Point d) (n : ℤ) :=
  ((A.walk (half n)).re/A.z.re).toNat

lemma Point.first (n : ℤ) : A.z.re*(A.F n:ℤ)=(A.walk (half n)).re := by
  obtain ⟨ht,h⟩ := A.walk_pos (half n)
  rw [F,Int.toNat_of_nonneg (Int.ediv_nonneg ht.le A.pos.le),Int.mul_ediv_cancel' h]

lemma Point.one : A.F 1=1 := by
  have h := A.first 1
  rw [show half 1=0 by decide,walk_zero] at h
  exact_mod_cast mul_left_cancel₀ A.pos.ne' (h.trans (mul_one _).symm)

lemma Point.neg {n : ℤ} (h : n%2=1) : A.F (-n)=A.F n := by
  have he := A.first (-n)
  rw [show half (-n)= -half n-1 by unfold half;omega,walk_star,re_star,
    ← A.first n] at he
  exact_mod_cast mul_left_cancel₀ A.pos.ne' he

lemma Point.shift {n m : ℤ} (hn : n%2=1) (hm : m%2=1) :
    (A.F m:ℤ) ∣ (A.F (n+2*m):ℤ)+A.F n := by
  let i := half n
  let j := half m
  let k := i+j+1
  have h₁ : half (n+2*m)=k+j := by unfold k i j half;omega
  have h₂ : -half n-1= -k+j := by unfold k i j;ring
  refine ⟨2*(A.rot k).re,?_⟩
  apply mul_left_cancel₀ A.pos.ne'
  rw [mul_add,A.first,A.first,← mul_assoc,A.first,h₁,← re_star (A.walk (half n)),
    ← walk_star,h₂,walk_add,walk_add (i:= -k),← A.rot_star]
  simp only [re_mul,re_star,im_star]
  unfold j
  ring

lemma Point.recur (n : ℤ) :
    (A.F (n+4):ℤ)+A.F n=2*(A.z.re^2-1)*(A.F (n+2):ℤ) := by
  let i := half (n+2)
  have h₁ : half (n+4)=1+i := by unfold i half;omega
  have h₂ : half n= -1+i := by unfold i half;omega
  apply mul_left_cancel₀ A.pos.ne'
  rw [mul_add,A.first,A.first,mul_left_comm,A.first,h₁,h₂,walk_add,walk_add (i:= -1),
    ← A.rot_star,A.rot_one]
  simp only [re_mul,re_star,im_star,step]
  unfold i
  ring

lemma Point.three : (A.F 3:ℤ)=2*A.z.re^2-3 := by
  have h := A.recur (-1)
  rw [show (-1:ℤ)+4=3 by decide,show (-1:ℤ)+2=1 by decide,A.neg (n:=1) (by decide),
    A.one,Nat.cast_one] at h
  linarith only [h]

lemma Point.mod_eight : (8:ℤ) ∣ A.z.re^2-1 := by
  obtain ⟨a,ha⟩ : (2:ℤ)∣A.z.re-1 := by have := A.mod_two;omega
  have he : A.z.re=2*a+1 := by omega
  obtain ⟨b,hb⟩ : (2:ℤ)∣a*(a+1) := by
    rcases (show 2∣a ∨ 2∣a+1 by omega) with h|h
    · exact dvd_mul_of_dvd_left h _
    exact dvd_mul_of_dvd_right h _
  exact ⟨b,by rw [he];linear_combination 4*hb⟩

lemma epsilon_step (n : ℤ) (hn : n%2=1) : eps (n+4)= -eps n := by
  unfold eps
  split_ifs <;> omega

lemma Point.sign_nat (i : ℕ) :
    (A.F (2*(i:ℤ)+1):ℤ)%8=eps (2*i+1)%8 := by
  induction i using Nat.twoStepInduction with
  | zero => norm_num [A.one,eps]
  | one =>
    have h := A.mod_eight
    norm_num [A.three,eps]
    omega
  | more i hi _ =>
    have h := A.recur (2*i+1)
    obtain ⟨z,hz⟩ := A.mod_eight
    rw [hz,show 2*(8*z)*(A.F (2*(i:ℤ)+1+2):ℤ)=
      16*(z*A.F (2*i+1+2)) by ring] at h
    rw [show 2*((↑(i+2:ℕ)):ℤ)+1=2*i+1+4 by push_cast;ring,epsilon_step _ (by omega)]
    omega

lemma Point.sign {n : ℤ} (hn : n%2=1) : (A.F n:ℤ)%8=eps n%8 := by
  have hpar : |n|%2=1 := by rcases abs_choice n with h|h <;> rw [h] <;> omega
  have hgt := abs_nonneg n
  obtain ⟨i,hi⟩ : ∃ i : ℕ, |n|=2*(i:ℤ)+1 := ⟨(half |n|).toNat,by unfold half;omega⟩
  have ht := A.sign_nat i
  rw [← hi] at ht
  rcases abs_choice n with h|h
  · rwa [h] at ht
  rwa [h,A.neg hn,show eps (-n)=eps n by unfold eps;split_ifs <;> omega] at ht

end OddIndex


namespace OddIndex

variable {d : ℕ} (A : Point d)

lemma Point.mod_seed (i : ℕ) :
    A.z.re ∣ (A.F (2*(i:ℤ)+1):ℤ)-(-1)^i*(2*i+1) := by
  induction i using Nat.twoStepInduction with
  | zero => norm_num [A.one]
  | one =>
    norm_num [A.three]
    exact ⟨2*A.z.re,by ring⟩
  | more i h₀ h₁ =>
    let n := 2*(i:ℤ)+1
    obtain ⟨u,hu⟩ := h₀
    obtain ⟨v,hv⟩ := h₁
    rw [show 2*((↑(i+1:ℕ)):ℤ)+1=n+2 by unfold n;push_cast;ring,pow_succ] at hv
    rw [show 2*((↑(i+2:ℕ)):ℤ)+1=n+4 by unfold n;push_cast;ring,pow_add]
    change (A.F n:ℤ)-(-1)^i*n=A.z.re*u at hu
    refine ⟨2*A.z.re*A.F (n+2)-u-2*v,?_⟩
    linear_combination A.recur n-hu-2*hv

lemma Point.odd_val {n : ℤ} (hn : n%2=1) : Odd (A.F n) := by
  have hh := A.sign hn
  unfold eps at hh
  rw [Nat.odd_iff]
  split at hh <;> omega

lemma Point.three_iff {n : ℤ} (hn : n%2=1) : (A.F n)%4=3 ↔ eps n= -1 := by
  have hh := A.sign hn
  have hs : eps n= -1 ∨ eps n=1 := by unfold eps;split <;> simp
  rcases hs with h|h <;> rw [h] at hh ⊢
  · exact iff_of_true (by omega) rfl
  exact iff_of_false (by omega) (by decide)

lemma Point.minus {n : ℤ} (hn : n%2=1) : ZMod.χ₄ (A.F n)=eps n := by
  have hh := A.sign hn
  unfold eps at *
  split_ifs at *
  · exact ZMod.χ₄_nat_three_mod_four (by omega)
  exact ZMod.χ₄_nat_one_mod_four (by omega)

def Point.symbol (A : Point d) : Pair := fun x y => jacobiSym (A.F x) (A.F y)

lemma Point.rules : Rules A.symbol := by
  refine ⟨?_,?_,?_⟩
  · intro x y hx _
    simp only [symbol,A.neg hx]
  · intro x y hx hy
    have h := (jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp (A.odd_val hx))
      (Nat.odd_iff.mp (A.odd_val hy))).symm
    unfold symbol swapSign
    rw [h]
    simp only [A.three_iff hx,A.three_iff hy]
    split <;> simp
  intro x y hx hy
  have he : -(A.F x:ℤ) ≡ (A.F (x+2*y):ℤ) [ZMOD (A.F y:ℤ)] := by
    rw [Int.modEq_iff_dvd,sub_neg_eq_add]
    exact A.shift hx hy
  unfold symbol
  rw [← jacobiSym.mod_left' he,jacobiSym.neg _ (A.odd_val hy),A.minus hy]

lemma Point.at_one (x : ℤ) (_ : x%2=1) : A.symbol x 1=1 := by
  rw [symbol,A.one,jacobiSym.one_right]

lemma plain_factor {w : ℕ} {a : ℤ} (hn : jacobiSym (a^2) w≠0) :
    jacobiSym (a^2) w=1 := by
  rcases eq_or_ne w 0 with e|e
  · rw [e,jacobiSym.zero_right]
  haveI : NeZero w := ⟨e⟩
  apply jacobiSym.sq_one'
  by_contra h
  have hh := jacobiSym.eq_zero_iff_not_coprime.mpr h
  rw [jacobiSym.pow_left,hh] at hn
  simp at hn

lemma Point.square_condition {p t : ℕ} (hp : (A.F p:ℕ)=t^2)
    {r : ℤ} (hr : r=p ∨ r= -(p:ℤ)) (ho : p%2=1) : Condition A.symbol r false := by
  refine ⟨A.rules,A.at_one,?_⟩
  intro q _ hn
  have he : A.F r=t^2 := by
    rcases hr with rfl|rfl
    · exact hp
    rw [A.neg (by omega : (p:ℤ)%2=1),hp]
  simp only [symbol,he,Nat.cast_pow,Bool.false_eq_true,if_false] at hn ⊢
  exact plain_factor hn

lemma Point.prime_flip {p : ℕ} (hp : p%4=1) (hps : (p:ℤ) ∣ A.z.re)
    {q : ℕ} (hq : q%2=1) : jacobiSym (p:ℤ) (A.F q)=jacobiSym p q := by
  have hq' : (q:ℤ)%2=1 := by omega
  rw [jacobiSym.quadratic_reciprocity_one_mod_four hp (A.odd_val hq'),
    jacobiSym.quadratic_reciprocity_one_mod_four hp (Nat.odd_iff.mpr hq)]
  obtain ⟨i,rfl⟩ := Nat.odd_iff.mpr hq
  have had := hps.trans (A.mod_seed i)
  have hh : (-1:ℤ)^i*(2*i+1) ≡ (A.F (2*(i:ℤ)+1):ℤ) [ZMOD (p:ℤ)] :=
    Int.modEq_iff_dvd.mpr had
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,← jacobiSym.mod_left' hh,
    jacobiSym.mul_left,jacobiSym.pow_left,jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₄_nat_one_mod_four hp,one_pow,one_mul]

lemma Point.twisted_condition {p t : ℕ} (he : A.F p=p*t^2) (hps : (p:ℤ) ∣ A.z.re)
    (hp : p%4=1) : Condition A.symbol (p:ℤ) true := by
  refine ⟨A.rules,A.at_one,?_⟩
  intro q hq hn
  simp only [symbol,he,Nat.cast_mul,Nat.cast_pow,jacobiSym.mul_left,if_true] at hn ⊢
  rw [plain_factor (right_ne_zero_of_mul hn),mul_one,A.prime_flip hp hps hq]

end OddIndex


namespace OddIndex

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/26547
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c6f8a26a2e79b8f10b841f4933d09e28f841db7/reductions/arxiv-1801.04770.R1.H2.R1.H3.R1.lean#L25-L37 (via LTS Wiki)
-- Credit: @yuka30240
lemma common_twist {A B x : ℕ} (ha : 0 < A) (h : A * B = x ^ 2) :
    ∃ d u v : ℕ, Squarefree d ∧ d * u ^ 2 = A ∧ d * v ^ 2 = B := by
  obtain ⟨d, u, hd, hu, hA, hfree⟩ := Nat.sq_mul_squarefree_of_pos ha
  have hux : u ^ 2 ∣ x ^ 2 := ⟨d * B, by rw [← h, ← hA]; ring⟩
  obtain ⟨w, hw⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hux
  rw [← hA, hw, mul_pow, mul_assoc] at h
  have hB := Nat.eq_of_mul_eq_mul_left (pow_pos hu 2) h
  obtain ⟨v, hv⟩ := (hfree.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    (show d ∣ w ^ 2 from ⟨B, hB.symm⟩)
  refine ⟨d, u, v, hfree, by simpa [mul_comm] using hA, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hd
  rw [hB, hv]
  ring


lemma square_mod (x : ℕ) : x^2%8=0 ∨ x^2%8=1 ∨ x^2%8=4 := by
  rw [Nat.pow_mod]
  exact (show ∀ y : Fin 8, y.val^2%8=0 ∨ y.val^2%8=1 ∨ y.val^2%8=4 by decide)
    ⟨x%8,Nat.mod_lt _ (by decide)⟩

lemma prime_test {p : ℕ} (hp : p.Prime) (ho : p%2=1) (hs : p%8=1 ∨ p%8=7)
    {J : Pair} {m : Bool} (h : ∀ r : ℤ, (r=p ∨ r= -(p:ℤ)) → r%4=1 → Condition J r m) : False := by
  have h3 : p%3≠0 := by
    intro he
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero he)
    omega
  have h5 : p%5≠0 := by
    intro he
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp
      (Nat.dvd_of_mod_eq_zero he)
    omega
  have h7 : p%7≠0 ∨ p=7 := by
    by_cases he : p%7=0
    · exact .inr ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp).mp
       (Nat.dvd_of_mod_eq_zero he)).symm
    exact .inl he
  obtain ⟨r,hr,he⟩ : ∃ r : ℤ, (r=p ∨ r= -(p:ℤ)) ∧ r%4=1 := by
    rcases hs with ht|ht
    · exact ⟨p,.inl rfl,by omega⟩
    exact ⟨-(p:ℤ),.inr rfl,by omega⟩
  have h₁ := (h r hr he).index_one he (by omega) (by omega) (by omega)
  have := hp.one_lt
  omega

variable {d : ℕ} (A : Point d)

lemma Point.no_square {p x : ℕ} (hp : p.Prime) (ho : p%2=1)
    (h : A.F p=x^2) : False := by
  have hh := A.sign (by omega : (p:ℤ)%2=1)
  rw [h] at hh
  have := square_mod x
  have hs : p%8=1 ∨ p%8=7 := by
    unfold eps at hh
    split at hh <;> omega
  exact prime_test hp ho hs (m:=false) (J:=A.symbol) fun _ hr _ =>
    A.square_condition h hr ho

lemma Point.no_multiple {p x : ℕ} (hp : p.Prime) (ho : p%2=1)
    (hd : (p:ℤ) ∣ A.z.re) (h : A.F p=p*x^2) : False := by
  have hh := A.sign (by omega : (p:ℤ)%2=1)
  rw [h] at hh
  have he : (p%8)*(x^2%8)%8=p*x^2%8 := (Nat.mul_mod _ _ _).symm
  have hs : p%8=1 := by
    rcases square_mod x with ht|ht|ht <;> rw [ht] at he <;>
      unfold eps at hh <;> split at hh <;> omega
  apply prime_test hp ho (Or.inl hs) (m:=true) (J:=A.symbol)
  intro r hr hr₁
  rw [show r=p by omega]
  exact A.twisted_condition h hd (by omega)

lemma Point.prime_exclusion {p x : ℕ} (hp : p.Prime) (ho : p%2=1)
    (hs : A.z.re*(A.F p:ℤ)=(x:ℤ)^2) : False := by
  have hz : (A.z.re.toNat:ℤ)=A.z.re := Int.toNat_of_nonneg A.pos.le
  have hu : A.z.re.toNat*A.F p=x^2 := by
    rw [← hz] at hs
    exact_mod_cast hs
  obtain ⟨e,u,v,_,hx,hy⟩ := common_twist (show 0<A.z.re.toNat by have := A.pos;omega) hu
  have hd : (e:ℤ) ∣ A.z.re := by
    rw [← hz]
    exact_mod_cast (show e ∣ A.z.re.toNat from ⟨u^2,hx.symm⟩)
  have hv : (e:ℤ) ∣ A.F p := by exact_mod_cast (show e ∣ A.F p from ⟨v^2,hy.symm⟩)
  have hpp : e ∣ p := by
    obtain ⟨i,hi⟩ := Nat.odd_iff.mpr ho
    have hpi : (p:ℤ)=2*i+1 := by exact_mod_cast hi
    have hmod := hd.trans (A.mod_seed i)
    rw [← hpi] at hmod
    have ha := dvd_sub hv hmod
    rw [sub_sub_cancel] at ha
    have hc : (e:ℤ) ∣ p := by
      rcases Nat.even_or_odd i with h|h
      · rwa [h.neg_one_pow,one_mul] at ha
      rwa [h.neg_one_pow,neg_one_mul,dvd_neg] at ha
    exact_mod_cast hc
  rcases (Nat.dvd_prime hp).mp hpp with rfl|rfl
  · rw [one_mul] at hy
    exact A.no_square hp ho hy.symm
  exact A.no_multiple hp ho hd hy.symm

end OddIndex


namespace OddIndex
open Zsqrtd

variable {d : ℕ} (A : Point d)

lemma Point.square_step : A.z^2=2*A.step := by
  ext
  · simp only [step,sq,re_mul,re_ofNat,im_ofNat]
    linear_combination -A.norm_eq
  simp only [step,sq,im_mul,re_ofNat,im_ofNat]
  ring

lemma Point.rebase (B : Point d) (k : ℤ) (h : B.z=A.walk k) :
    B.unit=A.unit^(2*k+1) := by
  have hh : (2:RealOrder d)*B.step=2*A.rot (2*k+1) := by
    rw [← B.square_step,h,walk,mul_pow,A.square_step,A.rot_add,A.rot_one,
      two_mul k,A.rot_add]
    ring
  apply Units.ext
  change B.step=A.rot (2*k+1)
  have h₁ := congrArg Zsqrtd.re hh
  have h₂ := congrArg Zsqrtd.im hh
  simp only [re_mul,im_mul,re_ofNat,im_ofNat,zero_mul,mul_zero,add_zero] at h₁ h₂
  ext <;> omega

lemma Point.composition (B : Point d) (i j : ℤ) (h : B.z=A.walk i) :
    B.walk j=A.walk ((2*i+1)*j+i) := by
  rw [A.walk_add,walk,rot,A.rebase B i h,h,← zpow_mul]
  rfl

lemma Point.exists_at (i : ℕ) : ∃ B : Point d, B.z=A.walk i := by
  have ht := A.walk_pos_nat i
  exact ⟨⟨A.walk i,A.hd,ht.1,ht.2.1,A.walk_norm i⟩,rfl⟩

lemma Point.exclusion (i : ℕ) (hi : 0 < i) (x : ℕ) :
    (A.walk i).re≠(x:ℤ)^2 := by
  intro hs
  obtain ⟨p,hp,t,ht⟩ := Nat.exists_prime_and_dvd (show 2*i+1≠1 by omega)
  have ho : Odd (p*t) := ⟨i,ht.symm⟩
  have hpo := Odd.of_dvd_nat ho (dvd_mul_right _ _)
  have hto := Odd.of_dvd_nat ho (dvd_mul_left _ _)
  obtain ⟨j,hj⟩ := hto
  obtain ⟨B,hB⟩ := A.exists_at j
  apply B.prime_exclusion (x:=x) hp (Nat.odd_iff.mp hpo)
  rw [B.first,A.composition B _ _ hB]
  obtain ⟨l,hl⟩ := hpo
  have he : half (p:ℤ)=l := by unfold half;omega
  have heq : (2*(j:ℤ)+1)*half (p:ℤ)+j=i := by
    rw [he]
    rw [hl,hj] at ht
    exact_mod_cast (show (2*j+1)*l+j=i by nlinarith only [ht])
  rw [heq,hs]

end OddIndex


namespace OddIndex
open Zsqrtd

variable {d : ℕ} (A B : Point d)

def Point.back (A B : Point d) := star A.step*B.z

lemma Point.back_pos : 0<(A.back B).re := by
  have hd : 0<(d:ℤ) := by exact_mod_cast A.hd.pos
  have hpos : 0<A.step.re := by
    change 0<A.z.re^2-1
    nlinarith only [A.large]
  have him : 0<A.step.im := mul_pos A.pos A.other
  have h₁ := A.step_norm
  rw [norm_def] at h₁
  let w := A.step.re*B.z.re+d*A.step.im*B.z.im
  have hw : 0<w := add_pos (mul_pos hpos B.pos) (mul_pos (mul_pos hd him) B.other)
  have he : (A.back B).re*w=B.z.re^2+2*d*A.step.im^2 := by
    simp only [back,w,re_mul,re_star,im_star]
    linear_combination B.z.re^2*h₁+(d:ℤ)*A.step.im^2*B.norm_eq
  apply pos_of_mul_pos_left _ hw.le
  rw [he]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero B.pos.ne') (by positivity)

lemma Point.back_def : (A.back B).re=B.z.re-
    (d:ℤ)*A.z.im*(A.z.re*B.z.im-B.z.re*A.z.im) := by
  simp only [back,step,re_mul,re_star,im_star]
  linear_combination B.z.re*A.norm_eq

lemma Point.compare : (d:ℤ)*((A.z.re*B.z.im)^2-(B.z.re*A.z.im)^2)=
    2*(B.z.re^2-A.z.re^2) := by
  linear_combination B.z.re^2*A.norm_eq-A.z.re^2*B.norm_eq

lemma Point.back_le (h : A.z.re≤B.z.re) : (A.back B).re≤B.z.re := by
  have hd : 0<(d:ℤ) := by exact_mod_cast A.hd.pos
  have hh := sub_nonneg.mpr (pow_le_pow_left₀ A.pos.le h 2)
  have h' := nonneg_of_mul_nonneg_right ((A.compare B).symm ▸
    (mul_nonneg (by norm_num : (0:ℤ)≤2) hh)) hd
  have he := (sq_le_sq₀ (mul_pos B.pos A.other).le (mul_pos A.pos B.other).le).mp
    (sub_nonneg.mp h')
  rw [back_def]
  exact sub_le_self _ (mul_nonneg (mul_pos hd A.other).le (sub_nonneg.mpr he))

lemma Point.back_lt (h : A.z.re<B.z.re) : (A.back B).re<B.z.re := by
  have hd : 0<(d:ℤ) := by exact_mod_cast A.hd.pos
  have hh := sub_pos.mpr ((sq_lt_sq₀ A.pos.le B.pos.le).mpr h)
  have h' : 0<(A.z.re*B.z.im)^2-(B.z.re*A.z.im)^2 := by
    apply pos_of_mul_pos_right _ hd.le
    rw [A.compare B]
    exact mul_pos (by decide) hh
  have he := (sq_lt_sq₀ (mul_pos B.pos A.other).le (mul_pos A.pos B.other).le).mp
    (sub_pos.mp h')
  rw [back_def]
  exact sub_lt_self _ (mul_pos (mul_pos hd A.other) (sub_pos.mpr he))

lemma Point.same (h : A.z.re=B.z.re) : B.z=A.z := by
  have hd : 0<(d:ℤ) := by exact_mod_cast A.hd.pos
  have hh : B.z.im^2=A.z.im^2 := by
    apply mul_left_cancel₀ hd.ne'
    have h₁ := A.norm_eq
    rw [h] at h₁
    linarith only [h₁,B.norm_eq]
  ext
  · exact h.symm
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hh).resolve_right
    (by have := A.other;have := B.other;omega)

def Minimal (A : Point d) := ∀ B : Point d, A.z.re ≤ B.z.re

lemma Point.down (hm : Minimal A) (hl : A.z.re<B.z.re) :
    ∃ C : Point d, C.z.re<B.z.re ∧ B.z=A.step*C.z := by
  let u := A.back B
  have h₁ : 0<u.re := A.back_pos B
  have h₂ : u.re<B.z.re := A.back_lt B hl
  have hz : B.z=A.step*u := (A.unit.mul_inv_cancel_left B.z).symm
  have hN : u.norm=2 := by rw [show u=star A.step*B.z from rfl,norm_mul,norm_conj,
    A.step_norm,B.hn,one_mul]
  have hi : u.im≠0 := by
    intro h
    rw [norm_def,h] at hN
    norm_num at hN
    rcases le_or_gt u.re 1 with hx|hx <;> nlinarith only [h₁,hx,hN]
  rcases lt_or_gt_of_ne hi with h|h
  · let C : Point d := ⟨star u,A.hd,by rw [re_star];exact h₁,by rw [im_star];exact neg_pos.mpr h,
        by rw [norm_conj,hN]⟩
    have he : (A.back C).re=B.z.re := by
      rw [hz]
      change (star A.step*star u).re=_
      rw [mul_comm,← star_mul,re_star]
    have hh : (A.back C).re≤u.re := A.back_le C (hm C)
    rw [he] at hh
    exact (not_le.mpr h₂ hh).elim
  exact ⟨⟨u,A.hd,h₁,h,hN⟩,h₂,hz⟩

lemma Point.orbit (A B : Point d) (hm : Minimal A) : ∃ n : ℕ, B.z=A.walk n := by
  rcases (hm B).eq_or_lt with he|hl
  · exact ⟨0,by rw [Nat.cast_zero,A.walk_zero];exact A.same B he⟩
  obtain ⟨C,hc,hh⟩ := A.down B hm hl
  obtain ⟨n,hn⟩ := Point.orbit A C hm
  exact ⟨n+1,by rw [Nat.cast_succ,add_comm,A.walk_add,A.rot_one,← hn,hh]⟩
termination_by B.z.re.toNat
decreasing_by have := C.pos;omega

lemma least (P : Point d) : ∃ A : Point d, Minimal A := by
  classical
  have h : ∃ n : ℕ, ∃ B : Point d, B.z.re.toNat=n := ⟨_,P,rfl⟩
  obtain ⟨A,ha⟩ := Nat.find_spec h
  refine ⟨A,fun B => ?_⟩
  have he := Nat.find_min' h (show ∃ C : Point d, C.z.re.toNat=B.z.re.toNat from ⟨B,rfl⟩)
  have := A.pos
  have := B.pos
  omega

end OddIndex


namespace OddIndex
open Zsqrtd

variable {d x y u v : ℕ}

lemma from_quartic (ho : Odd d) (h : d*u^2+2=x^4) :
    ∃ P : Point d, P.z=⟨(x:ℤ)^2,u⟩ := by
  have hx : 1<x := by
    by_contra! he
    interval_cases x <;> norm_num at h <;> omega
  have hu : 0<u := by
    by_contra! he
    rw [show u=0 by omega] at h
    have hh := Nat.pow_le_pow_left (show 2≤x by omega) 4
    norm_num at h hh
    omega
  refine ⟨⟨⟨(x:ℤ)^2,u⟩,ho,by dsimp;positivity,by dsimp;positivity,?_⟩,rfl⟩
  rw [Zsqrtd.norm_def]
  have hh : (d:ℤ)*u^2+2=(x:ℤ)^4 := by exact_mod_cast h
  dsimp
  linear_combination -hh

lemma start_of_square (A B : Point d) (h : Minimal A) (hx : B.z.re=(x:ℤ)^2) :
    B.z=A.z := by
  obtain ⟨n,hn⟩ := A.orbit B h
  by_cases h0 : n=0
  · rw [hn,h0,Nat.cast_zero,A.walk_zero]
  exact (A.exclusion n (by omega) x (hn ▸ hx)).elim

/-- The case with first coefficient one of Yuan and Li, Theorem 1.4.
    The coefficient d need not be squarefree. -/
theorem unique (ho : Odd d) (h : d*u^2+2=x^4) (k : d*v^2+2=y^4) :
    x=y ∧ u=v := by
  obtain ⟨P,hP⟩ := from_quartic ho h
  obtain ⟨Q,hQ⟩ := from_quartic ho k
  obtain ⟨A,ha⟩ := least P
  have hp := start_of_square (x:=x) A P ha (by rw [hP])
  have hq := start_of_square (x:=y) A Q ha (by rw [hQ])
  have he := hp.trans hq.symm
  rw [hP,hQ] at he
  have h₁ : (x:ℤ)^2=(y:ℤ)^2 := congrArg Zsqrtd.re he
  have h₂ : (u:ℤ)=v := congrArg Zsqrtd.im he
  have hx := (sq_eq_sq_iff_eq_or_eq_neg.mp h₁)
  omega

lemma large_power (a n : ℕ) (ha : 2<a) (hn : 0<n) : 2<a^n :=
  ha.trans_le (by simpa using Nat.pow_le_pow_right (show 0<a by omega) (show 1≤n from hn))

theorem product (a b k w : ℕ) (ha : 2<a) (hb : 2<b) (hk : 0<k)
    (ho : Odd a ∨ Odd b)
    (he : (a^(4*k)-2)*(b^(4*k)-2)=w^2) : a=b := by
  have h₁ := large_power _ (4*k) ha (by omega)
  have h₂ := large_power _ (4*k) hb (by omega)
  obtain ⟨d,u,v,_,hu,hv⟩ := common_twist (Nat.sub_pos_of_lt h₁) he
  have hd : Odd d := by
    rcases ho with h|h
    · have := Nat.odd_iff.mp (show Odd (a^(4*k)) from h.pow)
      exact Odd.of_dvd_nat (Nat.odd_iff.mpr (by omega : (a^(4*k)-2)%2=1)) ⟨u^2,hu.symm⟩
    have := Nat.odd_iff.mp (show Odd (b^(4*k)) from h.pow)
    exact Odd.of_dvd_nat (Nat.odd_iff.mpr (by omega : (b^(4*k)-2)%2=1)) ⟨v^2,hv.symm⟩
  have hx : d*u^2+2=(a^k)^4 := by rw [hu,← pow_mul,Nat.mul_comm k,Nat.sub_add_cancel h₁.le]
  have hy : d*v^2+2=(b^k)^4 := by rw [hv,← pow_mul,Nat.mul_comm k,Nat.sub_add_cancel h₂.le]
  exact (Nat.pow_left_inj hk.ne').mp (unique hd hx hy).1

end OddIndex

namespace FullQuartic

lemma even_if_even_twist {d x u : ℕ} (hd : ¬ Odd d) (h : d*u^2+2=x^4) :
    2 ∣ x := by
  have he : 2 ∣ d := by rw [Nat.odd_iff] at hd;omega
  exact (Nat.prime_two.dvd_of_dvd_pow
    (show 2 ∣ x^4 by rw [← h];exact dvd_add (dvd_mul_of_dvd_left he _) (dvd_refl _)))

/-- A fixed positive coefficient admits at most one positive quartic base. -/
theorem single {a b d u v : ℕ} (ha : 2≤a) (hb : 2≤b)
    (h : d*u^2+2=a^4) (k : d*v^2+2=b^4) : a=b := by
  by_cases hd : Odd d
  · exact (OddIndex.unique hd h k).1
  exact both_even ha hb (even_if_even_twist hd h) (even_if_even_twist hd k) h k

theorem product {a b w : ℕ} (ha : 2≤a) (hb : 2≤b)
    (h : (a^4-2)*(b^4-2)=w^2) : a=b := by
  have ha' : 2<a^4 := lt_of_lt_of_le (by decide : 2<2^4) (Nat.pow_le_pow_left ha 4)
  have hb' : 2<b^4 := lt_of_lt_of_le (by decide : 2<2^4) (Nat.pow_le_pow_left hb 4)
  obtain ⟨d,u,v,_,hu,hv⟩ :=
    OMA.R_arxiv_1801_04770_R2.common_twist (Nat.sub_pos_of_lt ha') h
  exact single (d:=d) (u:=u) (v:=v) ha hb
    (by rw [hu,Nat.sub_add_cancel ha'.le]) (by rw [hv,Nat.sub_add_cancel hb'.le])

theorem every_multiple_of_four {a b k w : ℕ} (ha : 2≤a) (hb : 2≤b) (hk : 0<k)
    (h : (a^(4*k)-2)*(b^(4*k)-2)=w^2) : a=b := by
  rw [Nat.mul_comm 4 k,pow_mul,pow_mul] at h
  have he := product (ha.trans (Nat.le_self_pow hk.ne' a))
    (hb.trans (Nat.le_self_pow hk.ne' b)) h
  exact Nat.pow_left_injective hk.ne' he

end FullQuartic

end TwoLogs
end

theorem OMA.solution : OMA.R_arxiv_1801_04770_R2_H1_R2_H1_R1.H1 := by
  intro a b w ha hb hw
  exact TwoLogs.FullQuartic.product ha hb hw
