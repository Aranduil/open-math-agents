import OMAReductions.R_oeis_a391251_R1_H1_R1_H2_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A391251
-- Uses @planet-poler-egion's bConcat and the derivative lemmas in the
-- parent. The block formula is from Dilcher and Tomkins, Integers 18 (2018).
/-!
# A slope obstruction for squares with a separated binary expansion

Write the derivative error at n = Kq+r as a quadratic in the factor
by which the power K of two is enlarged. In the linear case its constant
coefficient is positive and strictly less than its slope. The estimates
use the first difference u and a reflected block sum h. They work for
all positive odd q,r except the pair (1,1), with no length bounds.
-/

namespace Slope391251
open Polynomial OMA.S_oeis_a391251 OMA.R_oeis_a391251_R1_H1_R1
  OMA.R_oeis_a391251_R1_H1_R1_H2_R1

structure Rec (f : ℕ → ℤ) : Prop where
  z : f 0 = 0
  o : f 1 = 0
  even : ∀ n, f (2*n) = 2*f n + (n:ℤ)
  odd : ∀ n, f (2*n+1) = f n + f (n+1)

def u (f : ℕ → ℤ) (a : ℕ) := (a:ℤ) + f (a+1) - f a
def h (f : ℕ → ℤ) (K b : ℕ) := f (K-b) + f b - (b:ℤ)
def D (f : ℕ → ℤ) (K b : ℕ) := (K:ℤ) + h f K (b+1) - h f K b

variable {f : ℕ → ℤ} (hf : Rec f)
include hf

lemma ident (n : ℕ) : f n = (derivative (B n)).eval 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · interval_cases n <;> simp [hf.z,hf.o,B]
    let j := n/2
    have hj : n = 2*j ∨ n = 2*j+1 := by dsimp [j]; omega
    have h1 := ih j (by omega)
    rcases hj with he|he
    · rw [he,hf.even,evenD,h1]
    · have h2 := ih (j+1) (by omega)
      rw [he,hf.odd,oddD,h1,h2]

lemma block {K : ℕ} (hk : ∃ d : ℕ, K = 2^d) (a b : ℕ) (hb : b ≤ K) :
    f (K*a+b) = (K:ℤ)*f a + (a:ℤ)*h f K b + f b + (b:ℤ)*u f a := by
  obtain ⟨d,rfl⟩ := hk
  unfold h u
  simp only [ident hf]
  rw [bConcat a d b hb,map_add,derivative_mul,derivative_mul]
  simp only [eval_add,eval_mul,value,Nat.cast_sub hb,Nat.cast_add,Nat.cast_one]
  ring

lemma bounds (n : ℕ) : 0 ≤ f n ∧ 4*f n ≤ (n:ℤ)^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · interval_cases n <;> simp [hf.z,hf.o]
    let j := n/2
    have hj : n = 2*j ∨ n = 2*j+1 := by dsimp [j]; omega
    have h1 := ih j (by omega)
    have hp : 1 ≤ (j:ℤ) := by omega
    rcases hj with he|he
    · rw [he,hf.even]
      push_cast
      by_cases hx : j = 1
      · simp [hx,hf.o]
      have : 2 ≤ (j:ℤ) := by omega
      constructor <;> nlinarith [h1.1,h1.2]
    · have h2 := ih (j+1) (by omega)
      rw [he,hf.odd]
      push_cast at *
      constructor <;> nlinarith [h1.1,h1.2,h2.1,h2.2]

lemma ueven (n : ℕ) : u f (2*n) = u f n := by
  unfold u
  rw [hf.even,hf.odd]
  push_cast
  ring

lemma uodd (n : ℕ) : u f (2*n+1) = 2*(n:ℤ)+2+u f n := by
  unfold u
  rw [show 2*n+1+1=2*(n+1) by omega,hf.even,hf.odd]
  push_cast
  ring

lemma ubounds (n : ℕ) : 0 ≤ u f n ∧ u f n ≤ 2*(n:ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn,u,hf.o,hf.z]
    let j := n/2
    have hj : n = 2*j ∨ n = 2*j+1 := by dsimp [j]; omega
    have h1 := ih j (by omega)
    rcases hj with he|he
    · rw [he,ueven hf]; omega
    · rw [he,uodd hf]; omega

lemma ulow {n : ℕ} (hn : Odd n) : (n:ℤ)+1 ≤ u f n := by
  obtain ⟨j,rfl⟩ := hn
  rw [uodd hf]
  have := ubounds hf j
  omega

lemma uone : u f 1 = 2 := by
  have := ulow hf (n:=1) (by decide)
  have := (ubounds hf 1).2
  omega

lemma hdouble {K b : ℕ} (hk : ∃ d : ℕ, K = 2^d) (hb : b ≤ K) :
    h f (2*K) b = 2*h f K b + (K:ℤ) := by
  have t := block hf hk 1 (K-b) (by omega)
  unfold h at *
  rw [hf.o,uone hf,show K-(K-b)=b by omega,show K*1+(K-b)=2*K-b by omega] at t
  omega

lemma heven (K b : ℕ) (hb : b ≤ K) : h f (2*K) (2*b) = 2*h f K b + (K:ℤ) := by
  unfold h
  rw [← Nat.mul_sub_left_distrib,hf.even,hf.even]
  omega

lemma hodd (K b : ℕ) (hb : b < K) :
    h f (2*K) (2*b+1) = h f K b + h f K (b+1) := by
  unfold h
  rw [show 2*K-(2*b+1)=2*(K-(b+1))+1 by omega,hf.odd,hf.odd,
    show K-(b+1)+1=K-b by omega]
  omega

lemma hdblarg {d b : ℕ} (hb : 0 < b) (ht : 2*b ≤ 2^d) :
    h f (2^d) (2*b) = h f (2^d) b := by
  cases d with
  | zero => simp only [pow_zero] at ht; omega
  | succ d =>
    rw [pow_succ'] at ht ⊢
    rw [heven hf _ _ (by omega),hdouble hf ⟨d,rfl⟩ (by omega)]

lemma hbounds (d b : ℕ) (hb : 1 ≤ b) (ht : b ≤ 2^d) :
    4*f (2^d)-(2:ℤ)^d*((b:ℤ)+3) ≤ 4*h f (2^d) b ∧
    h f (2^d) b ≤ f (2^d)-(2:ℤ)^d := by
  induction d generalizing b with
  | zero =>
    simp only [pow_zero] at ht
    have : b = 1 := by omega
    norm_num [this,h,hf.o,hf.z]
  | succ d ih =>
    rw [pow_succ'] at ht
    rw [pow_succ',pow_succ' (2:ℤ),hf.even]
    push_cast
    have hp : 0 < (2:ℤ)^d := by positivity
    let j := b/2
    have hj : b=2*j ∨ b=2*j+1 := by dsimp [j]; omega
    rcases hj with he|he
    · rw [he,heven hf _ _ (by omega)]
      have hh := ih j (by omega) (by omega)
      push_cast
      constructor <;> nlinarith [hh.1,hh.2,mul_nonneg hp.le (Int.natCast_nonneg j)]
    · rw [he,hodd hf _ _ (by omega)]
      have hh := ih (j+1) (by omega) (by omega)
      by_cases hz : j=0
      · rw [hz] at hh ⊢
        rw [show h f (2^d) 0=f (2^d) by simp [h,hf.z]]
        push_cast at *
        constructor <;> linarith [hh.1,hh.2]
      have gg := ih j (by omega) (by omega)
      by_cases ho : j=1
      · rw [ho] at gg ⊢
        rw [show (1:ℕ)+1=2*1 by rfl,hdblarg hf (by omega) (by omega)]
        push_cast at *
        constructor <;> linarith [gg.1,gg.2]
      have hj' : 2 ≤ (j:ℤ) := by omega
      push_cast at *
      constructor <;> nlinarith [hh.1,hh.2,gg.1,gg.2,
        mul_le_mul_of_nonneg_left hj' hp.le]

lemma Dlow {K x : ℕ} (hx : Odd x) (hk : K%2=0) (ht : 2*x < 2*K) :
    ((2*K:ℕ):ℤ) ≤ 2*D f (2*K) (2*x) := by
  have h1 := ulow hf hx
  have h2 := ubounds hf ((K-1-x)/2)
  unfold D h
  rw [show 2*K-(2*x+1)=2*(K-1-x)+1 by omega,show 2*K-2*x=2*(K-x) by omega,
      hf.odd,hf.odd,hf.even,hf.even,show K-1-x+1=K-x by omega]
  have h3 : u f (K-1-x) ≤ (K-1-x:ℕ) := by
    obtain ⟨j,hj⟩ := hx
    have he : K-1-x=2*((K-1-x)/2) := by omega
    rw [he,ueven hf]
    omega
  unfold u at h1 h3
  rw [show K-1-x+1=K-x by omega] at h3
  omega

lemma ublock {K : ℕ} (hk : ∃ d : ℕ, K = 2^d) (a b : ℕ) (hb : b < K) :
    u f (K*a+b) = (a:ℤ)*D f K b + u f b + u f a := by
  unfold u D
  rw [show K*a+b+1=K*a+(b+1) by omega,
      block hf hk a b hb.le,block hf hk a (b+1) (by omega)]
  unfold u
  push_cast
  ring

def E (f : ℕ → ℤ) (n : ℕ) := f (n^2)-2*(n:ℤ)*f n

def a (f : ℕ → ℤ) (K q r : ℕ) :=
  (K:ℤ)*E f q + (q:ℤ)^2*(h f K (2*(q*r))+h f K (r^2)-2*h f K r)

def b (f : ℕ → ℤ) (K q r : ℕ) :=
  (K:ℤ)*(f (2*(q*r))-2*(r:ℤ)*f q-2*(q:ℤ)*f r+
    2*(q:ℤ)*r*(u f (q^2)-u f q)) +
  2*(q:ℤ)*r*(h f K (r^2)-h f K r) + ((q:ℤ)*r)^2*D f K (2*(q*r))

def c (f : ℕ → ℤ) (q r : ℕ) :=
  E f r + (r:ℤ)^2*(u f (q^2)+u f (q*r)-2*u f q)

lemma expand {K q r : ℕ} (hk : ∃ d : ℕ, K = 2^d) (hr : r ≤ K)
    (hs : r^2 ≤ K) (hw : 2*(q*r) < K) :
    E f (K*q+r) = (K:ℤ)*a f K q r + b f K q r + c f q r := by
  unfold a b c E
  rw [show (K*q+r)^2 = K*(K*q^2+2*(q*r))+r^2 by ring,
    block hf hk _ _ hs,block hf hk _ _ hw.le,
    ublock hf hk _ _ hw,ueven hf,block hf hk q r hr]
  push_cast
  ring

lemma rescale {K q r : ℕ} (hk : ∃ d : ℕ, K = 2^d) (hr : r ≤ K)
    (hs : r^2 ≤ K) (hw : 2*(q*r) < K) :
    a f (2*K) q r = 2*a f K q r ∧ b f (2*K) q r = 2*b f K q r := by
  unfold a b D
  rw [hdouble hf hk hr,hdouble hf hk hs,hdouble hf hk hw.le,
      hdouble hf hk (show 2*(q*r)+1 ≤ K by omega)]
  push_cast
  constructor <;> ring

lemma samples {K q r : ℕ} (hk : ∃ d : ℕ, K = 2^d) (hr : r ≤ K)
    (hs : r^2 ≤ K) (hw : 2*(q*r) < K) :
    let e0 := E f (K*q+r)
    let e1 := E f (2*K*q+r)
    let e2 := E f (2*(2*K)*q+r)
    e2-3*e1+2*e0 = 6*(K:ℤ)*a f K q r ∧
    15*e1-12*e0-3*e2 = 6*b f K q r ∧
    16*e0-12*e1+2*e2 = 6*c f q r := by
  have dbl {t : ℕ} (h : ∃ d : ℕ, t=2^d) : ∃ d : ℕ, 2*t=2^d := by
    obtain ⟨d,rfl⟩ := h
    exact ⟨d+1,(pow_succ' _ _).symm⟩
  have hk1 := dbl hk
  have hk2 := dbl hk1
  have j := rescale hf hk hr hs hw
  have l := rescale hf hk1 (show r ≤ 2*K by omega) (show r^2 ≤ 2*K by omega)
    (show 2*(q*r)<2*K by omega)
  dsimp only
  rw [expand hf hk hr hs hw, expand hf hk1 (by omega) (by omega) (by omega),
      expand hf hk2 (by omega) (by omega) (by omega),l.1,l.2,j.1,j.2]
  push_cast
  refine ⟨?_,?_,?_⟩ <;> ring

lemma cpos {q r : ℕ} (hq : Odd q) (hr : Odd r) (hne : ¬(q=1 ∧ r=1)) :
    0 < c f q r := by
  have q1 := ulow hf (hq.mul hq)
  rw [← sq] at q1
  have q2 := ulow hf (hq.mul hr)
  have q3 := (ubounds hf q).2
  have r1 : 1 ≤ (r:ℤ) := by obtain ⟨j,rfl⟩ := hr; omega
  have pos : 0 < 2*((q:ℤ)^2+(q:ℤ)*r+2-4*(q:ℤ))-(r:ℤ) := by
    by_cases eq : q=1
    · have : 3 ≤ (r:ℤ) := by obtain ⟨j,rfl⟩ := hr; omega
      rw [eq]
      push_cast
      linarith
    have qp : 3 ≤ (q:ℤ) := by obtain ⟨j,rfl⟩ := hq; omega
    nlinarith [mul_nonneg (sub_nonneg.mpr qp) (sub_nonneg.mpr r1)]
  push_cast at q1 q2
  have hpos := mul_pos (show 0 < (r:ℤ)^2 by positivity) pos
  unfold c E
  linarith only [hpos,(bounds hf (r^2)).1,
    mul_le_mul_of_nonneg_left (bounds hf r).2 (Int.natCast_nonneg r),
    mul_le_mul_of_nonneg_left q1 (sq_nonneg (r:ℤ)),
    mul_le_mul_of_nonneg_left q2 (sq_nonneg (r:ℤ)),
    mul_le_mul_of_nonneg_left q3 (sq_nonneg (r:ℤ))]

lemma cupper (q r : ℕ) :
    4*c f q r ≤ (r:ℤ)^2*((r:ℤ)^2+8*(q:ℤ)^2+8*(q:ℤ)*r) := by
  have u1 := (ubounds hf (q^2)).2
  have u2 := (ubounds hf (q*r)).2
  have h1 := (bounds hf (r^2)).2
  push_cast at u1 u2 h1
  unfold c E
  linarith only [h1,mul_nonneg (Int.natCast_nonneg r) (bounds hf r).1,
    mul_le_mul_of_nonneg_left u1 (sq_nonneg (r:ℤ)),
    mul_le_mul_of_nonneg_left u2 (sq_nonneg (r:ℤ)),
    mul_nonneg (sq_nonneg (r:ℤ)) (ubounds hf q).1]

omit hf in
/-- Eliminating the potentially large reflected block of r squared
using the vanishing leading coefficient. -/
lemma eliminate {K q r : ℕ} (ha : a f K q r=0) :
    (q:ℤ)*b f K q r =
    (K:ℤ)*((q:ℤ)*f (2*(q*r))+2*(q:ℤ)*r*f q-2*(q:ℤ)^2*f r+
      2*(q:ℤ)^2*r*(u f (q^2)-u f q)-2*(r:ℤ)*f (q^2)) +
    2*(q:ℤ)^2*r*(h f K r-h f K (2*(q*r))) + (q:ℤ)*((q:ℤ)*r)^2*D f K (2*(q*r)) := by
  unfold a E at ha
  unfold b
  linear_combination 2*(r:ℤ)*ha

lemma bbound {K q r : ℕ} (hk : ∃ d : ℕ, K=2^d) (hq : Odd q) (hr : Odd r)
    (hw : 2*(q*r)<K) (hd : (K:ℤ) ≤ 2*D f K (2*(q*r))) (ha : a f K q r=0) :
    (K:ℤ)*q*r*(((q:ℤ)-2)*r+3*(q:ℤ)^2-8*(q:ℤ)+7) ≤ 2*b f K q r := by
  have qp : 0 < q := by obtain ⟨j,rfl⟩ := hq; omega
  have rp : 0 < r := by obtain ⟨j,rfl⟩ := hr; omega
  have qr : r ≤ q*r := Nat.le_mul_of_pos_left _ qp
  have hh : (K:ℤ)*(1-(r:ℤ)) ≤ 4*(h f K r-h f K (2*(q*r))) := by
    obtain ⟨d,rfl⟩ := hk
    have h1 := (hbounds hf d r rp (by omega)).1
    have h2 := (hbounds hf d (2*(q*r)) (by omega) hw.le).2
    push_cast
    linarith only [h1,h2]
  have hu : (q:ℤ)^2+1-2*(q:ℤ) ≤ u f (q^2)-u f q := by
    have hv := ulow hf (hq.mul hq)
    rw [← sq] at hv
    push_cast at hv
    linarith only [hv,(ubounds hf q).2]
  have fw : (q:ℤ)*r ≤ f (2*(q*r)) := by
    rw [hf.even]
    push_cast
    linarith only [(bounds hf (q*r)).1]
  have ff := (bounds hf (q^2)).2
  push_cast at ff
  apply le_of_mul_le_mul_left _ (show 0 < (q:ℤ) by omega)
  linarith only [eliminate ha,
    mul_le_mul_of_nonneg_left hh (show 0 ≤ (q:ℤ)^2*r by positivity),
    mul_le_mul_of_nonneg_left hd (show 0 ≤ (q:ℤ)^3*(r:ℤ)^2 by positivity),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ (K:ℤ)*q^2*r by positivity),
    mul_le_mul_of_nonneg_left fw (show 0 ≤ (K:ℤ)*q by positivity),
    mul_le_mul_of_nonneg_left ff (show 0 ≤ (K:ℤ)*r by positivity),
    mul_nonneg (show 0 ≤ (K:ℤ)*q*r by positivity) (bounds hf q).1,
    mul_le_mul_of_nonneg_left (bounds hf r).2 (show 0 ≤ (K:ℤ)*q^2 by positivity)]

omit hf in
lemma compare {K q r : ℤ} (hq : 3 ≤ q) (hr : 1 ≤ r)
    (hs : r^2 ≤ K) (hw : 2*(q*r) < K) :
    r^2*(r^2+8*q^2+8*q*r) < 2*(K*q*r*((q-2)*r+3*q^2-8*q+7)) := by
  have h : r+2*q+4 ≤ (q-2)*r+3*q^2-8*q+7 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hr)]
  have k : 0 < K := by nlinarith
  have qr : 0 < q*r := by positivity
  linarith only [
    mul_le_mul_of_nonneg_left h (show 0 ≤ 2*K*q*r by positivity),
    mul_le_mul_of_nonneg_right hs (show 0 ≤ 2*q*r^2 by positivity),
    mul_le_mul_of_nonneg_right hs (show 0 ≤ 8*q*r by positivity),
    mul_lt_mul_of_pos_right hw (show 0 < 4*q^2*r by positivity),
    mul_le_mul_of_nonneg_right hq (show 0 ≤ r^4 by positivity),
    mul_le_mul_of_nonneg_right hq (show 0 ≤ q^2*r^2 by positivity),
    show 0 ≤ r^4 by positivity,show 0 ≤ q^2*r^2 by positivity]

lemma one {K r : ℕ} (hk : ∃ d : ℕ, K=2^d) (hr : Odd r)
    (hs : r^2 ≤ K) (hw : 2*(1*r)<K)
    (hd : (K:ℤ) ≤ 2*D f K (2*(1*r))) (ha : a f K 1 r=0) :
    c f 1 r < b f K 1 r := by
  have rp : 0 < (r:ℤ) := by obtain ⟨j,rfl⟩ := hr; omega
  have hh : h f K (2*(1*r))=h f K r := by
    obtain ⟨d,rfl⟩ := hk
    rw [one_mul] at hw ⊢
    exact hdblarg hf (by omega) hw.le
  have eq := eliminate ha
  rw [hh,hf.even,one_mul] at eq
  simp only [one_pow,hf.o,Int.natCast_one] at eq
  rw [one_mul] at hd
  have hb : (K:ℤ)*(2*(r:ℤ)+(r:ℤ)^2) ≤ 2*b f K 1 r := by
    linarith only [eq,mul_le_mul_of_nonneg_left hd (sq_nonneg (r:ℤ))]
  have fc := (bounds hf (r^2)).2
  push_cast at fc
  have hc : 4*c f 1 r ≤ (r:ℤ)^2*((r:ℤ)^2+8*(r:ℤ)-8) := by
    unfold c E
    rw [one_pow,one_mul,uone hf]
    linarith only [fc,mul_nonneg rp.le (bounds hf r).1,
      mul_le_mul_of_nonneg_left (ubounds hf r).2 (sq_nonneg (r:ℤ))]
  have hsr : (r:ℤ)^2 ≤ (K:ℤ) := by exact_mod_cast hs
  have hpos : 0 < (r:ℤ)^2*((r:ℤ)-2)^2+4*(r:ℤ)^2 := by positivity
  linarith only [hpos,hc,hb,
    mul_le_mul_of_nonneg_right hsr (show 0 ≤ 2*(r:ℤ)+(r:ℤ)^2 by positivity)]

lemma strict {K q r : ℕ} (hk : ∃ d : ℕ, K=2^d) (hq : Odd q) (hr : Odd r)
    (hs : r^2 ≤ K) (hw : 2*(q*r)<K) (ha : a f K q r=0) :
    c f q r < b f K q r := by
  have qr : 1 ≤ q*r := by obtain ⟨j,hj⟩ := hq.mul hr; omega
  have hd : (K:ℤ) ≤ 2*D f K (2*(q*r)) := by
    obtain ⟨d,rfl⟩ := hk
    match d with
    | 0 => simp only [pow_zero] at hw; omega
    | 1 => simp only [pow_one] at hw; omega
    | d+2 =>
      rw [pow_succ',pow_succ' (2:ℕ) d] at hw ⊢
      exact Dlow hf (hq.mul hr) (by omega) hw
  by_cases e : q=1
  · subst q
    exact one hf hk hr hs hw hd ha
  have qp : 3 ≤ (q:ℤ) := by obtain ⟨j,rfl⟩ := hq; omega
  have rp : 1 ≤ (r:ℤ) := by obtain ⟨j,rfl⟩ := hr; omega
  have he := compare (K:=(K:ℤ)) qp rp (by exact_mod_cast hs) (by exact_mod_cast hw)
  linarith only [he,cupper hf q r,bbound hf hk hq hr hw hd ha]

end Slope391251

open Slope391251 in
theorem OMA.solution : OMA.R_oeis_a391251_R1_H1_R1_H2_R1.H1 := by
  intro f f0 f1 he ho q r hq hr hne
  have hf : Rec f := ⟨f0,f1,he,ho⟩
  let d := Nat.log 2 (max (r^2) (2*(q*r))) + 1
  let K : ℕ := 2^d
  have hk : ∃ j : ℕ, K=2^j := ⟨d,rfl⟩
  have hd : max (r^2) (2*(q*r)) < K := Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨hs,hw⟩ := max_lt_iff.mp hd
  obtain ⟨s0,s1,s2⟩ := samples hf hk (by nlinarith) hs.le hw
  let y := fun i : ℕ => E f (2^(d+i)*q+r)
  change y 2-3*y 1+2*y 0=0 → ¬(15*y 1-12*y 0-3*y 2) ∣ (16*y 0-12*y 1+2*y 2)
  have e1 : 2^(d+1)=2*K := pow_succ' _ _
  have e2 : 2^(d+2)=2*(2*K) := by rw [pow_succ' _ (d+1),e1]
  simp only [y,Nat.add_zero,e1,e2]
  rw [s0,s1,s2]
  intro hz div
  have kp : 0 < (K:ℤ) := by omega
  have ha : a f K q r = 0 := (mul_eq_zero.mp hz).resolve_left (by positivity)
  have pos := cpos hf hq hr hne
  have lt := strict hf hk hq hr hs.le hw ha
  have := Int.le_of_dvd (by linarith : 0 < 6*c f q r) div
  linarith
