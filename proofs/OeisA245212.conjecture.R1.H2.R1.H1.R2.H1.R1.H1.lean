import OMAReductions.R_OeisA245212_conjecture_R1_H2_R1_H1_R2_H1_R1
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify
import Mathlib.Tactic.GCongr

-- Step OeisA245212.conjecture.R1.H2.R1.H1.R2.H1.R1.H1: hypothesis H1 of reduction OeisA245212.conjecture.R1.H2.R1.H1.R2.H1.R1
-- Credit: @a458312

/-!
No zeros of the signed two-prime equation in the dyadic branch of A245212.

We rule out the antecedent of H1 even for e,f ≥ 1. In the notation
of the parent file, if V*p ≥ 2*C, replacing each final digit by a
lower bound gives a strictly positive value. Consequently p ≤ 3*(k+1).
Restoring both final digits gives the weighted divisor equation.
Its last incomplete sum determines q by a ceiling division.

The analytic estimates and range certificates extend the nonsquare
calculation in #400205. Write D=2^(k+1), X=p^(e+1), Y=q^(f+1), s=p-1,
t=q-1, u=(e+1)s-1, v=(f+1)t-1. Clearing denominators gives a polynomial
of degree at most one in each of D,X,Y. None of the seven limiting
equations obtained by omitting one or more reciprocal powers can hold.
For the three powers in increasing order d,x,y, successive nonzero integral
gaps give d ≤ T, x ≤ T*d and y ≤ T*d*x with T=14*p*q*k*u*v.
Bounding q as well yields k,e,f ≤ 2390. Then 43 smaller boxes suffice.

When both e and f are even, the valuations at 2 of e+2 and f+2 must
each be one. The new progression of positive multiples of four covers
this case. All three progressions are checked with kernel reduction.

For the original divisor equation with two odd prime divisors see
@JaviSoto's earlier OMA.RankTwoAll245212.two. Here we work directly
with @WahajAB's signed equality and use the parent's weight_eq.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6cce97b125601fbee810c76f850f5996e48b7d9/proofs/OeisA245212.conjecture.R1.H2.R2.H2.R3.H1.lean
-- Related: https://github.com/lefttosolve2/open-math-agents/blob/002afaabbd2a965f35b007cafe2f85ff134433a7/proofs/OeisA245212.conjecture.R1.H2.R3.H2.lean#L8152-L8159

open Finset
namespace TwoOddPowers

/- If the two variable coefficients are nonzero integers, a small positive
value of the bilinear polynomial bounds the product of its arguments. -/
lemma bilinear_small {D X z M : ℕ} (hm : 1 ≤ M) (hz : 1 ≤ z)
    (hd : D ≤ 3*M) (hx : X ≤ z+D*M+M) :
    D*X ≤ 15*M^3*z := by
  have hh := Nat.mul_le_mul_right M hd
  have ha := Nat.mul_le_mul_right (3*M^2) hz
  have hb := Nat.mul_le_mul_right M hz
  have hc := Nat.mul_le_mul_right (M*z) hm
  have he := Nat.mul_le_mul_right z hm
  have bound : X ≤ 5*M^2*z := by linarith only [hx,hh,ha,hb,hc,he]
  have h := Nat.mul_le_mul hd bound
  linarith only [h]

lemma bilinear {D X U V F G L K s z M : ℕ} (hm : 1 ≤ M) (hz : 1 ≤ z)
    (hF : F ≤ M) (hL : L ≤ M) (hK : K ≤ M)
    (hfg : G < F) (hr : D*V + F < D*U + G)
    (eq : z+D*L+K+X*F+D*X*V = D*X*U + X*G+D*s) :
    D*X ≤ 15*M^3*z := by
  have hu : V < U := by
    by_contra! h
    linarith only [hr,hfg,Nat.mul_le_mul_left D h]
  have hl := Nat.mul_le_mul_left D hL
  have hf := Nat.mul_le_mul_left X hF
  have hg := Nat.mul_le_mul_left X (show 1+G ≤ F by omega)
  have he := Nat.mul_le_mul_left (D*X) (show 1+V ≤ U by omega)
  have hx : X ≤ z+D*M+M := by
    have hh := Nat.mul_le_mul_left X (show 1+(D*V+F) ≤ D*U+G by omega)
    linarith only [eq,hh,hl,hK,Nat.zero_le (D*s)]
  have hd : D ≤ z+X*M+M := by
    have hh := Nat.mul_le_mul_left D (show 1+(L+X*V) ≤ X*U+s by
      by_contra! hn
      have h := Nat.mul_le_mul_left D (show X*U+s ≤ L+X*V by omega)
      linarith only [eq,h,hg,hz,Nat.zero_le K,Nat.zero_le X])
    linarith only [eq,hh,hf,hK,Nat.zero_le (X*G)]
  by_cases a : D ≤ 3*M
  · exact bilinear_small hm hz a hx
  by_cases b : X ≤ 3*M
  · rw [mul_comm D X]
    exact bilinear_small hm hz b hd
  have aa := Nat.mul_le_mul_left X (show 3*M ≤ D by omega)
  have bb := Nat.mul_le_mul_left D (show 3*M ≤ X by omega)
  have hh : D*X ≤ 3*(z+M) := by
    linarith only [aa,bb,eq,hl,hf,hK,he,Nat.zero_le (D*s),Nat.zero_le (X*G)]
  have h1 := Nat.mul_le_mul_right z hm
  have h2 := Nat.mul_le_mul_right M hz
  have h3 := Nat.mul_le_mul_right (M*z) (Nat.one_le_pow 2 M hm)
  linarith only [hh,h1,h2,h3,Nat.zero_le (M^3*z)]

lemma power_sums (s e : ℕ) :
    s*(∑ i ∈ range (e+1), (s+1)^i) + 1 = (s+1)^(e+1) ∧
    s^2*(∑ i ∈ range (e+1), (s+1)^i*(i+1)) + (s+1)^(e+1) =
      (s+1)^(e+1)*((e+1)*s) + 1 := by
  induction e with
  | zero => simp; ring
  | succ e ih =>
    rw [sum_range_succ, sum_range_succ (fun i => (s+1)^i*(i+1)),
      pow_succ _ (e+1)]
    constructor
    · linarith only [ih.1]
    · linarith only [ih.2]

lemma factor_sums {p s e u : ℕ} (hp : p=s+1) (hu : (e+1)*s=u+1) :
    s*(∑ i ∈ range (e+1), p^i) + 1 = p^(e+1) ∧
    s^2*(∑ i ∈ range (e+1), p^i*(i+1)) = p^(e+1)*u + 1 := by
  subst p
  obtain ⟨hs,hf⟩ := power_sums s e
  rw [hu] at hf
  exact ⟨hs, by linarith only [hf]⟩

lemma upper_sums {p e : ℕ} (hp : 1 ≤ p) :
    (∑ i ∈ range (e+1), p^i) ≤ (e+1)*p^e ∧
    (∑ i ∈ range (e+1), p^i*(i+1)) ≤ (e+1)^2*p^e := by
  have lt : ∀ i ∈ range (e+1), p^i ≤ p^e :=
    fun i hi => Nat.pow_le_pow_right hp (Nat.le_of_lt_succ (mem_range.mp hi))
  constructor
  · simpa using sum_le_sum lt
  · have hh : ∀ i ∈ range (e+1), p^i*(i+1) ≤ p^e*(e+1) :=
      fun i hi => Nat.mul_le_mul (lt i hi) (mem_range.mp hi)
    have h := sum_le_sum hh
    simp only [sum_const,card_range,smul_eq_mul] at h
    linarith only [h]

lemma high_slope {D k s p a b u : ℕ} (hp : p=s+1) (hd : 4 ≤ D)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hu : a*s=u+1) (hs : k*b < s) :
    D*(k*b*p*u+p*s)+p*b*u < D*((k+1)*a*b*s^2)+p*s := by
  subst p
  have hk := Nat.mul_le_mul_left k hb
  have left := Nat.mul_le_mul_left D (show 2*k+(s+1) ≤ 2*s by omega)
  have right := Nat.mul_le_mul_right (s+1) hd
  have slope : D*(s+1)+4*D*k+4*(s+1) ≤ 4*D*s := by
    linarith only [left,right]
  have h1 := Nat.mul_le_mul_left (a*b*s) slope
  have h2 := Nat.mul_le_mul_right (D*(s+1)*s) (Nat.mul_le_mul ha hb)
  have h3 := congrArg (fun x => (D*k+1)*b*(s+1)*x) hu
  linarith only [h1,h2,h3,show 0 < (D*k+1)*b*(s+1) by positivity, Nat.zero_le ((s+1)*s)]

lemma normalize_gap {D k p X a b s u F S h : ℕ} (hd : 1 ≤ D)
    (hf : s^2*F=p*X*u+1) (hs : s*S+1=p*X)
    (he : h+(b*((D*k+1)*F)+(D-1)*S)=b*(D*(k+1)*(X*a))) :
    s^2*h+D*(k*b)+(b+s)+X*(p*b*u)+D*X*(k*b*p*u+p*s) =
    D*X*((k+1)*a*b*s^2)+X*(p*s)+D*s := by
  have eh := congrArg (fun x => s^2*x) he
  have ef := congrArg (fun x => b*(D*k+1)*x) hf
  have es := congrArg (fun x => s*(D-1)*x) hs
  have ed := congrArg (fun x => s*(p*X)*x) (Nat.sub_add_cancel hd)
  have ec := congrArg (fun x => s*x) (Nat.sub_add_cancel hd)
  linarith only [eh,ef,es,ed,ec]

lemma product_from_gap {D k p X a b s u h M : ℕ}
    (hm : 16 ≤ M) (hd : 4 ≤ D) (hp : p=s+1) (hs : 2 ≤ s)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hu : a*s=u+1)
    (hkM : k+1 ≤ M) (hpM : p ≤ M) (haM : a ≤ M) (hbM : b ≤ M)
    (hh : 0 < h)
    (eq : s^2*h+D*(k*b)+(b+s)+X*(p*b*u)+D*X*(k*b*p*u+p*s) =
      D*X*((k+1)*a*b*s^2)+X*(p*s)+D*s) :
    D*X ≤ M^15*h := by
  have hu' : s < u := by have := Nat.mul_le_mul_right s ha; omega
  have hg : s < b*u := by
    have := Nat.mul_le_mul_right u hb
    omega
  have fg : p*s < p*b*u := by
    rw [mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hg (by omega)
  have hr : D*(k*b*p*u+p*s)+p*b*u < D*((k+1)*a*b*s^2)+p*s := by
    by_cases hlt : k*b < s
    · exact high_slope hp hd ha hb hu hlt
    by_contra! hle
    have h1 := Nat.mul_le_mul_left X hle
    have h2 := Nat.mul_le_mul_left D (le_of_not_gt hlt)
    linarith only [eq,h1,h2,hb,hs,Nat.zero_le (s^2*h)]
  have m : 1 ≤ M := by omega
  have sm : s ≤ M := by omega
  have um : u ≤ M^2 := by rw [pow_two]; have := Nat.mul_le_mul haM sm; omega
  have h1 : p*b*u ≤ M^4 := by
    have hx := Nat.mul_le_mul (Nat.mul_le_mul hpM hbM) um
    linarith only [hx]
  have h2 : k*b ≤ M^4 := by
    have hx := Nat.mul_le_mul (show k ≤ M by omega) hbM
    linarith only [hx,Nat.pow_le_pow_right m (show 2 ≤ 4 by decide)]
  have h3 : b+s ≤ M^4 := by
    have hx := Nat.mul_le_mul_right M hm
    linarith only [hbM,sm,hx,Nat.pow_le_pow_right m (show 2 ≤ 4 by decide),m]
  have h4 : 1 ≤ s^2*h := by exact Nat.succ_le_of_lt (by positivity)
  have bound := bilinear (Nat.one_le_pow 4 M m) h4 h1 h2 h3 fg hr eq
  have hs2 := Nat.pow_le_pow_left sm 2
  have hh' := Nat.mul_le_mul (Nat.mul_le_mul_right ((M^4)^3) (show 15 ≤ M by omega))
    (Nat.mul_le_mul_right h hs2)
  linarith only [bound,hh']

lemma prime_height {M D k p e f h q : ℕ}
    (hm : 16 ≤ M) (hd : 4 ≤ D) (hp : 3 ≤ p) (he : 0 < e) (hf : 0 < f)
    (hkM : k+1 ≤ M) (hpM : p ≤ M) (heM : e+1 ≤ M) (hfM : f+1 ≤ M)
    (hh : 0 < h)
    (eh : h+( (f+1)*((D*k+1)*(∑ i ∈ range (e+1),p^i*(i+1)))+
      (D-1)*(∑ i ∈ range (e+1),p^i)) = (f+1)*(D*(k+1)*(p^e*(e+1))))
    (eq : q=(f*((D*k+1)*(∑ i ∈ range (e+1),p^i*(i+1)))+
      (D-1)*(∑ i ∈ range (e+1),p^i)-1)/h+1) :
    q ≤ M^20 := by
  obtain ⟨s,hps⟩ : ∃ s, p=s+1 := ⟨p-1,by omega⟩
  have hs : 2 ≤ s := by omega
  have hpos : 0 < (e+1)*s := by positivity
  obtain ⟨u,hu⟩ : ∃ u, (e+1)*s = u+1 := ⟨(e+1)*s-1, by omega⟩
  obtain ⟨hsum,hweight⟩ := factor_sums hps hu
  rw [pow_succ' p e] at hsum hweight
  have norm := normalize_gap (by omega : 1 ≤ D) hweight hsum eh
  have size := product_from_gap hm hd hps hs (by omega) (by omega) hu hkM hpM heM hfM hh norm
  obtain ⟨se,fe⟩ := upper_sums (e:=e) (by omega : 1 ≤ p)
  have f1 := fe.trans (Nat.mul_le_mul_right (p^e) (Nat.pow_le_pow_left heM 2))
  have s1 := se.trans (Nat.mul_le_mul_right (p^e) heM)
  have hk : D*k+1 ≤ D*M := by
    linarith only [Nat.mul_le_mul_left D hkM,hd]
  have bf := Nat.mul_le_mul (show f ≤ M by omega) (Nat.mul_le_mul hk f1)
  have cs := Nat.mul_le_mul (Nat.sub_le D 1) s1
  have br := Nat.mul_le_mul_left (M^4) size
  have cr := Nat.mul_le_mul_left M size
  have lh : M^16*h ≤ M^19*h := Nat.mul_le_mul_right h
    (Nat.pow_le_pow_right (by omega) (by decide))
  have rh : 2*M^19*h+h ≤ M^20*h := by
    have mul := Nat.mul_le_mul_right (M^19*h) hm
    have unit := Nat.mul_le_mul_right h (Nat.one_le_pow 19 M (by omega))
    linarith only [mul,unit,Nat.zero_le h]
  rw [eq]
  generalize hv : f*((D*k+1)*(∑ i ∈ range (e+1),p^i*(i+1)))+
      (D-1)*(∑ i ∈ range (e+1),p^i) = v at *
  apply Nat.le_of_mul_le_mul_right _ hh
  have div := (Nat.div_mul_le_self (v-1) h).trans (Nat.sub_le v 1)
  linarith only [div,hv,bf,cs,br,cr,lh,rh]

lemma integral_gap {a x y : ℤ} (ha : a ≠ 0) (hx : 0 ≤ x) (eq : a*x=y) :
    x ≤ |y| := by
  rw [← eq,abs_mul,abs_of_nonneg hx]
  have h : 1 ≤ |a| := by have := abs_pos.mpr ha; omega
  simpa using mul_le_mul_of_nonneg_right h hx

lemma seven_terms {b c d e f g h x y z u v w t H Z : ℤ}
    (hb : |b| ≤ H) (hc : |c| ≤ H) (hd : |d| ≤ H)
    (he : |e| ≤ H) (hf : |f| ≤ H) (hg : |g| ≤ H) (hh : |h| ≤ H)
    (hx : |x| ≤ Z) (hy : |y| ≤ Z) (hz : |z| ≤ Z)
    (hu : |u| ≤ Z) (hv : |v| ≤ Z) (hw : |w| ≤ Z) (ht : |t| ≤ Z) :
    |b*x+c*y+d*z+e*u+f*v+g*w+h*t| ≤ 7*H*Z := by
  have term : ∀ a X : ℤ, |a| ≤ H → |X| ≤ Z → |a*X| ≤ H*Z := by
    intro a X ha hX
    rw [abs_mul]
    exact mul_le_mul ha hX (abs_nonneg _) ((abs_nonneg _).trans ha)
  have plus : ∀ {a b A B : ℤ}, |a| ≤ A → |b| ≤ B → |a+b| ≤ A+B :=
    fun h1 h2 => (abs_add_le _ _).trans (add_le_add h1 h2)
  have hh' := plus (plus (plus (plus (plus (plus (term _ _ hb hx) (term _ _ hc hy))
    (term _ _ hd hz)) (term _ _ he hu)) (term _ _ hf hv)) (term _ _ hg hw)) (term _ _ hh ht)
  linarith only [hh']

lemma ordered {a b c d e f g h D X Y H : ℤ} (hD : 1 ≤ D) (hX : D ≤ X) (hY : X ≤ Y)
    (hb : |b| ≤ H) (hc : |c| ≤ H) (hd : |d| ≤ H)
    (he : |e| ≤ H) (hf : |f| ≤ H) (hg : |g| ≤ H) (hh : |h| ≤ H)
    (ha : a ≠ 0) (h1 : a*D ≠ b) (h2 : a*D*X ≠ b*X+c*D+e)
    (eq : a*D*X*Y=b*X*Y+c*D*Y+d*D*X+e*Y+f*X+g*D+h) :
    D ≤ 7*H ∧ X ≤ 7*H*D ∧ Y ≤ 7*H*D*X := by
  have h0 : 0 < D := by omega
  have x0 : 0 < X := by omega
  have y0 : 0 < Y := by omega
  have dy := mul_le_mul_of_nonneg_right hX y0.le
  have dx := mul_le_mul_of_nonneg_left hY h0.le
  have yxy : Y ≤ X*Y := by nlinarith only [mul_le_mul_of_nonneg_right (hD.trans hX) y0.le]
  have xdx : X ≤ D*X := by nlinarith only [mul_le_mul_of_nonneg_right hD x0.le]
  have absle : ∀ {x y : ℤ}, 0 ≤ x → x ≤ y → |x| ≤ y :=
    fun hx hy => (abs_of_nonneg hx).le.trans hy
  have Dm : D ≤ 7*H := by
    have comp := seven_terms hb hc hd he hf hg hh
      (absle (by positivity) (le_refl (X*Y))) (absle (by positivity) dy)
      (absle (by positivity) (dx.trans dy)) (absle y0.le yxy) (absle x0.le (hY.trans yxy))
      (absle h0.le (hX.trans (hY.trans yxy))) (absle zero_le_one (by omega))
    have hg' := integral_gap (x:=D*X*Y) ha (by positivity) (by linarith only [eq] :
      a*(D*X*Y)=b*(X*Y)+c*(D*Y)+d*(D*X)+e*Y+f*X+g*D+h*1)
    apply le_of_mul_le_mul_right _ (show 0 < X*Y by positivity)
    linarith only [hg',comp]
  have Xm : X ≤ 7*H*D := by
    have comp := seven_terms hb hc hd he hf hg hh
      (absle (le_refl 0) (by positivity : 0 ≤ D*Y)) (absle (by positivity) (le_refl (D*Y)))
      (absle (by positivity) dx) (absle y0.le (by nlinarith))
      (absle x0.le (by nlinarith)) (absle h0.le (by nlinarith)) (absle zero_le_one (by nlinarith))
    have hg' := integral_gap (x:=X*Y) (sub_ne_zero.mpr h1) (by positivity) (by linarith only [eq] :
      (a*D-b)*(X*Y)=b*0+c*(D*Y)+d*(D*X)+e*Y+f*X+g*D+h*1)
    apply le_of_mul_le_mul_right _ y0
    linarith only [hg',comp]
  have comp := seven_terms hb hc hd he hf hg hh
    (absle (le_refl 0) (by positivity : 0 ≤ D*X)) (absle (le_refl 0) (by positivity))
    (absle (by positivity) (le_refl (D*X))) (absle (le_refl 0) (by positivity))
    (absle x0.le xdx) (absle h0.le (hX.trans xdx)) (absle zero_le_one (by omega))
  have hg' := integral_gap (x:=Y) (sub_ne_zero.mpr h2) y0.le (by linarith only [eq] :
    (a*D*X-(b*X+c*D+e))*Y=b*0+c*0+d*(D*X)+e*0+f*X+g*D+h*1)
  exact ⟨Dm,Xm,by linarith only [hg',comp]⟩

lemma height_box {a b c d e f g h D X Y H : ℤ} (hD : 1 ≤ D) (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hb : |b| ≤ H) (hc : |c| ≤ H) (hd : |d| ≤ H)
    (he : |e| ≤ H) (hf : |f| ≤ H) (hg : |g| ≤ H) (hh : |h| ≤ H)
    (ha : a ≠ 0) (mD : a*D ≠ b) (mX : a*X ≠ c) (mY : a*Y ≠ d)
    (mDX : a*D*X ≠ b*X+c*D+e) (mDY : a*D*Y ≠ b*Y+d*D+f) (mXY : a*X*Y ≠ c*Y+d*X+g)
    (eq : a*D*X*Y=b*X*Y+c*D*Y+d*D*X+e*Y+f*X+g*D+h) :
    ( D ≤ 7*H ∧ X ≤ 7*H*D ∧ Y ≤ 7*H*D*X ) ∨
    ( D ≤ 7*H ∧ Y ≤ 7*H*D ∧ X ≤ 7*H*D*Y ) ∨
    ( X ≤ 7*H ∧ D ≤ 7*H*X ∧ Y ≤ 7*H*X*D ) ∨
    ( X ≤ 7*H ∧ Y ≤ 7*H*X ∧ D ≤ 7*H*X*Y ) ∨
    ( Y ≤ 7*H ∧ D ≤ 7*H*Y ∧ X ≤ 7*H*Y*D ) ∨
    ( Y ≤ 7*H ∧ X ≤ 7*H*Y ∧ D ≤ 7*H*Y*X ) := by
  have orders : D ≤ X ∧ X ≤ Y ∨ D ≤ Y ∧ Y ≤ X ∨ X ≤ D ∧ D ≤ Y ∨
      X ≤ Y ∧ Y ≤ D ∨ Y ≤ D ∧ D ≤ X ∨ Y ≤ X ∧ X ≤ D := by omega
  rcases orders with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
  · have bound := ordered hD l r hb hc hd he hf hg hh ha mD
      mDX (by linarith only [eq])
    exact Or.inl bound
  · have bound := ordered hD l r hb hd hc hf he hg hh ha mD
      mDY (by linarith only [eq])
    exact Or.inr (Or.inl bound)
  · have bound := ordered hX l r hc hb hd he hg hf hh ha mX
      (by intro heq; apply mDX; linarith only [heq]) (by linarith only [eq])
    exact Or.inr (Or.inr (Or.inl bound))
  · have bound := ordered hX l r hc hd hb hg he hf hh ha mX
      mXY (by linarith only [eq])
    exact Or.inr (Or.inr (Or.inr (Or.inl bound)))
  · have bound := ordered hY l r hd hb hc hf hg he hh ha mY
      (by intro heq; apply mDY; linarith only [heq]) (by linarith only [eq])
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl bound))))
  · have bound := ordered hY l r hd hc hb hg hf he hh ha mY
      (by intro heq; apply mXY; linarith only [heq]) (by linarith only [eq])
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (bound)))))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df73b7cde6c2fee80b690c672b847dfd7dc5db4b/proofs/oeis-a373867.R1.H3.R1.H2.lean#L204-L217 (via LTS Wiki)
theorem large_base_dominates (x y : ℕ) (hx : 3 ≤ x) (xy : x ≤ y) : y^x ≤ x^y := by
  have hxr : (3:ℝ) ≤ x := by exact_mod_cast hx
  have xyr : (x:ℝ) ≤ y := by exact_mod_cast xy
  have xp : 0 < (x:ℝ) := by linarith
  have yp : 0 < (y:ℝ) := xp.trans_le xyr
  have h := Real.log_div_self_antitoneOn (Real.exp_one_lt_three.le.trans hxr)
    (Real.exp_one_lt_three.le.trans (hxr.trans xyr)) xyr
  change Real.log y / y ≤ Real.log x / x at h
  have lhs := (div_le_div_iff₀ yp xp).mp h
  have hlog : Real.log ((y:ℝ)^x) ≤ Real.log ((x:ℝ)^y) := by
    rw [Real.log_pow,Real.log_pow]
    simpa [mul_comm] using lhs
  have hreal := (Real.log_le_log_iff (pow_pos yp x) (pow_pos xp y)).mp hlog
  exact_mod_cast hreal

lemma extra_power {p q e f j : ℕ} (hp : 3 ≤ p) (hpq : p < q)
    (hj : p=f+1+(j+1)) (he : q ≤ e+1) :
    (j+1)*q*q^(f+1) ≤ p^(e+1) := by
  have h1 : j+1 ≤ q^j :=
    (Nat.lt_two_pow_self (n:=j)).trans_le (Nat.pow_le_pow_left (by omega : 2 ≤ q) j)
  calc
    _ ≤ q^j*q*q^(f+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
    _ = q^p := by rw [hj, pow_add q (f+1) (j+1), pow_succ q j, mul_comm]
    _ ≤ p^q := large_base_dominates _ _ hp hpq.le
    _ ≤ _ := Nat.pow_le_pow_right (by omega) he

lemma prime_counts {r i k f : ℕ} (hr : r.Prime) (hk : k+1 < r) (hf : f+1 < r)
    (dvd : r ∣ (k+1)*(i+1)*(f+1)) : r ≤ i+1 := by
  rcases hr.dvd_mul.mp dvd with h|h
  · rcases hr.dvd_mul.mp h with l|l
    · exact (hk.not_ge (Nat.le_of_dvd (by omega) l)).elim
    · exact Nat.le_of_dvd (by omega) l
  · exact (hf.not_ge (Nat.le_of_dvd (by omega) h)).elim

lemma dominance {p q k e f s t u v X Y B C : ℕ}
    (hp : p=s+1) (hq : q=t+1) (hs : 1 ≤ s) (hpq : p < q)
    (hq' : q.Prime) (hk : 0 < k) (he : 0 < e) (hf : 0 < f)
    (hu : (e+1)*s=u+1) (hv : (f+1)*t=v+1)
    (hx : X=p^(e+1)) (hy : Y=q^(f+1)) (hbc : k*C ≤ B)
    (dvd : q ∣ (k+1)*(e+1)*(f+1)) :
    C*s*t*(X+Y) ≤ B*v*Y+B*u*X := by
  have hcb : C ≤ B := by linarith only [hbc,Nat.mul_le_mul_right C (show 1 ≤ k by omega)]
  have sk := Nat.mul_le_mul_left k (show 1 ≤ f by omega)
  have fk := Nat.mul_le_mul_right f (show 1 ≤ k by omega)
  have ek := Nat.mul_le_mul_right e (show 1 ≤ k by omega)
  have ke := Nat.mul_le_mul_left k (show 1 ≤ e by omega)
  have hvs : f*t ≤ v := by linarith only [hv,show 1 ≤ t by omega]
  have hus : e*s ≤ u := by linarith only [hu,hs]
  by_cases hv' : k*f < s
  · have hqle := prime_counts hq' (by omega : k+1 < q) (by omega : f+1 < q) dvd
    obtain ⟨j,hj⟩ : ∃ j, p=f+1+(j+1) := ⟨p-f-2,by omega⟩
    have big : (j+1)*t*Y ≤ X := by
      rw [hx,hy]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (show t ≤ q by omega))).trans
        (extra_power (by omega) hpq hj hqle)
    have us : s*t+1 ≤ u := by
      linarith only [hu,show 2 ≤ s by omega,Nat.mul_le_mul_right s (show t ≤ e by omega)]
    have a1 := Nat.mul_le_mul_right X (Nat.mul_le_mul hcb us)
    have a2 := Nat.mul_le_mul_right Y (Nat.mul_le_mul hcb hvs)
    have a3 := Nat.mul_le_mul_left C big
    have a4 := congrArg (fun z => C*z*t*Y) (show s=f+(j+1) by omega)
    linarith only [a1,a2,a3,a4]
  by_cases hu' : k*e < t
  · have dvd' : q ∣ (k+1)*(f+1)*(e+1) := by rw [mul_right_comm]; exact dvd
    have hqle := prime_counts hq' (by omega : k+1 < q) (by omega : e+1 < q) dvd'
    have big : s*X ≤ Y := by
      rw [hx,hy]
      calc
        s*p^(e+1) ≤ q*q^(e+1) :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hpq.le _)
        _ = q^(e+1+1) := (pow_succ' _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    have vs : s*t+t ≤ v := by
      linarith only [hvs,Nat.mul_le_mul_right t (show s+1 ≤ f by omega)]
    have a1 := Nat.mul_le_mul_right Y (Nat.mul_le_mul hcb vs)
    have a2 := Nat.mul_le_mul_left (C*t) big
    linarith only [a1,a2,Nat.zero_le (B*u*X)]
  have a1 := Nat.mul_le_mul_right Y (Nat.mul_le_mul hbc hvs)
  have a2 := Nat.mul_le_mul_right X (Nat.mul_le_mul hbc hus)
  have a3 := Nat.mul_le_mul_left (C*t*Y) (le_of_not_gt hv')
  have a4 := Nat.mul_le_mul_left (C*s*X) (le_of_not_gt hu')
  linarith only [a1,a2,a3,a4]

lemma both_tails {p q k e f s t u v X Y B C : ℕ}
    (hp : p=s+1) (hq : q=t+1) (hs : 1 ≤ s) (hpq : p < q)
    (hq' : q.Prime) (hk : 0 < k) (he : 0 < e) (hf : 0 < f)
    (hu : (e+1)*s=u+1) (hv : (f+1)*t=v+1)
    (hx : X=p^(e+1)) (hy : Y=q^(f+1)) (hbc : k*C ≤ B) (hb : 0 < B)
    (dvd : q ∣ (k+1)*(e+1)*(f+1)) :
    (B*u*v+C*s*t)*X*Y <
      B*(X*u+1)*(Y*v+1)+C*(s*(X-1))*(t*(Y-1)) := by
  have cmp := dominance hp hq hs hpq hq' hk he hf hu hv hx hy hbc dvd
  have xb : 1 ≤ X := hx.symm ▸ Nat.one_le_pow _ _ (by omega)
  have yb : 1 ≤ Y := hy.symm ▸ Nat.one_le_pow _ _ (by omega)
  obtain ⟨x,rfl⟩ : ∃ x, X=x+1 := ⟨X-1,by omega⟩
  obtain ⟨y,rfl⟩ : ∃ y, Y=y+1 := ⟨Y-1,by omega⟩
  simp only [Nat.add_sub_cancel]
  linarith only [cmp,hb,Nat.zero_le (C*s*t)]

lemma above {e s u X : ℕ} (hs : 1 ≤ s) (hu : (e+1)*s=u+1) :
    e*(s*(X-1)) < X*u+1 := by
  have h : e*s ≤ u := by linarith only [hs,hu]
  linarith only [Nat.mul_le_mul h (Nat.sub_le X 1)]

lemma ratio_product {e f X Y U V : ℕ} (he : e*X < U) (hf : f*Y < V) :
    e*f*(X*Y) < U*V := by
  have h := Nat.mul_lt_mul_of_lt_of_lt he hf
  linarith only [h]

lemma strict_ratio {e X U : ℕ} (h : e*X < U) (he : 0 < e) : X < U :=
  lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right X (show 1 ≤ e by omega)) h

lemma remove_power {q p a r : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (hd : q ∣ a*p^r) : q ∣ a := by
  exact ((Nat.coprime_primes hq hp).mpr hne).pow_right r |>.dvd_of_dvd_mul_right hd

lemma extract_count {q s t m : ℕ} (hq : q.Prime) (hs : 0 < s) (ht : 0 < t)
    (hsq : s < q) (htq : t < q) (hd : q ∣ m*s^2*t^2) : q ∣ m := by
  have cs := hq.coprime_iff_not_dvd.mpr (fun x => hsq.not_ge (Nat.le_of_dvd hs x))
  have ct := hq.coprime_iff_not_dvd.mpr (fun x => htq.not_ge (Nat.le_of_dvd ht x))
  exact (cs.pow_right 2).dvd_of_dvd_mul_right ((ct.pow_right 2).dvd_of_dvd_mul_right hd)

lemma odd_fixed {D X Y p q k e f s u B C A : ℕ}
    (hD : D=2^(k+1)) (hX : X=p^(e+1)) (hY : Y=q^(f+1))
    (pp : p.Prime) (qq : q.Prime) (ne : p ≠ q)
    (ps : p=s+1) (hs : 2 ≤ s) (hu : (e+1)*s=u+1)
    (hk : 0 < k) (he : 0 < e) (hf : 0 < f)
    (hA : A=(k+1)*(e+1)*(f+1)*s^2*Y) (hBC : f*C < B)
    (bal : A*D*X = p*q*((D*k+1)*(X*u+1)*B+(D-1)*(s*(X-1))*C)) :
    A ≠ p*q*(k*u*B+s*C) ∧ A*D ≠ p*q*((D*k+1)*u*B+(D-1)*s*C) := by
  have pm := pp.pos
  have qm := qq.pos
  have d : 1 ≤ D := by rw [hD]; exact Nat.one_le_pow _ _ (by decide)
  have x : 1 ≤ X := by rw [hX]; exact Nat.one_le_pow _ _ pm
  have hp2 : p ≠ 2 := by omega
  constructor
  · intro eq
    have dv : p ∣ (k+1)*(e+1)*(f+1)*s^2*Y := by
      rw [← hA,eq]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    rw [hY] at dv
    have dd := remove_power pp qq ne dv
    have cs := pp.coprime_iff_not_dvd.mpr
      (fun z : p ∣ s => (show s < p by omega).not_ge (Nat.le_of_dvd (by omega) z))
    have cnt := (cs.pow_right 2).dvd_of_dvd_mul_right dd
    have dv' : p ∣ (f+1)*(k+1)*(e+1) := by rw [mul_assoc,mul_comm]; exact cnt
    have gt := both_tails (p:=2) (s:=1) rfl ps le_rfl (by omega) pp hf hk he
      (by simp : (k+1)*1=k+1) hu hD hX hBC.le (by omega) dv'
    have g := Nat.mul_lt_mul_of_pos_left gt (show 0 < p*q by positivity)
    simp only [one_mul,mul_one] at g
    linarith only [g,bal,congrArg (fun z => z*D*X) eq]
  · intro eq
    have hmul := congrArg (fun z => z*X) eq
    have cd := congrArg (fun z => p*q*(D-1)*s*C*z) (Nat.sub_add_cancel x)
    have hB : (D*k+1)*B=(D-1)*s*C := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < p*q by positivity)
      linarith only [bal,hmul,cd]
    have dgt : k*(D-1) < D*k+1 := by
      linarith only [Nat.mul_le_mul_right k (Nat.sub_le D 1)]
    have gt := ratio_product dgt hBC
    have sk : k*f < s := by
      by_contra! h
      linarith only [gt,hB,Nat.mul_le_mul_right ((D-1)*C) h]
    have eq' : (k+1)*(f+1)*Y*D = p*q*(D-1)*C := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < (e+1)*s^2 by positivity)
      rw [hA] at eq
      have h1 := congrArg (fun z => p*q*u*z) hB
      have h2 := congrArg (fun z => p*q*(D-1)*s*C*z) hu
      linarith only [eq,h1,h2]
    have dv : p ∣ (k+1)*(f+1)*Y*D := by
      rw [eq']
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    rw [hD,hY] at dv
    have cnt := remove_power pp qq ne (remove_power pp Nat.prime_two hp2 dv)
    have kf := Nat.mul_le_mul_left k (show 1 ≤ f by omega)
    have fk := Nat.mul_le_mul_right f (show 1 ≤ k by omega)
    rcases pp.dvd_mul.mp cnt with h|h
    · have := Nat.le_of_dvd (by omega) h; omega
    · have := Nat.le_of_dvd (by omega) h; omega

lemma odd_faces {D X Y p q k e f s t u v A : ℕ}
    (hD : D=2^(k+1)) (hX : X=p^(e+1)) (hY : Y=q^(f+1))
    (pp : p.Prime) (qq : q.Prime) (ne : p ≠ q)
    (ps : p=s+1) (qt : q=t+1) (hs : 2 ≤ s) (ht : 2 ≤ t)
    (hu : (e+1)*s=u+1) (hv : (f+1)*t=v+1)
    (hk : 0 < k) (he : 0 < e) (hf : 0 < f)
    (hA : A=(k+1)*(e+1)*(f+1)*s^2*t^2)
    (bal : A*D*X*Y = p*q*((D*k+1)*(X*u+1)*(Y*v+1)+(D-1)*(s*(X-1))*(t*(Y-1)))) :
    A*Y ≠ p*q*(k*u*(Y*v+1)+s*(t*(Y-1))) ∧
    A*D*Y ≠ p*q*((D*k+1)*u*(Y*v+1)+(D-1)*s*(t*(Y-1))) := by
  let B := ∑ i ∈ range (f+1),q^i*(i+1)
  let C := ∑ i ∈ range (f+1),q^i
  let N := (k+1)*(e+1)*(f+1)*s^2*Y
  have hn : A*Y=t^2*N := by rw [hA]; unfold N; ring
  obtain ⟨hc,hb⟩ := factor_sums qt hv
  rw [← hY] at hc hb
  have b : Y*v+1=t^2*B := hb.symm
  have c : t*(Y-1)=t^2*C := by rw [← hc,Nat.add_sub_cancel]; unfold C; ring
  have ht2 : 0 < t^2 := by positivity
  have bc : f*C < B := by
    have hh := above (X:=Y) (by omega : 1 ≤ t) hv
    rw [b,c] at hh
    apply Nat.lt_of_mul_lt_mul_left (a:=t^2)
    linarith only [hh]
  rw [show A*D*X*Y=A*Y*D*X by ring,hn,b,c] at bal
  have eq : N*D*X = p*q*((D*k+1)*(X*u+1)*B+(D-1)*(s*(X-1))*C) := by
    apply Nat.eq_of_mul_eq_mul_left ht2
    linarith only [bal]
  obtain ⟨h1,h2⟩ := odd_fixed (A:=N) hD hX hY pp qq ne ps hs hu hk he hf rfl bc eq
  rw [show A*D*Y=A*Y*D by ring,hn,b,c]
  constructor
  · intro hel
    apply h1
    apply Nat.eq_of_mul_eq_mul_left ht2
    linarith only [hel]
  · intro hel
    apply h2
    apply Nat.eq_of_mul_eq_mul_left ht2
    linarith only [hel]

lemma central_faces {D X Y p q k e f s t u v A : ℕ}
    (hD : D=2^(k+1)) (hX : X=p^(e+1)) (hY : Y=q^(f+1))
    (pp : p.Prime) (qq : q.Prime) (ne : p < q)
    (ps : p=s+1) (qt : q=t+1) (hs : 2 ≤ s) (ht : 2 ≤ t)
    (hu : (e+1)*s=u+1) (hv : (f+1)*t=v+1)
    (hk : 0 < k) (he : 0 < e) (hf : 0 < f)
    (hA : A=(k+1)*(e+1)*(f+1)*s^2*t^2)
    (bal : A*D*X*Y = p*q*((D*k+1)*(X*u+1)*(Y*v+1)+(D-1)*(s*(X-1))*(t*(Y-1)))) :
    A ≠ p*q*(k*u*v+s*t) ∧ A*D ≠ p*q*((D*k+1)*u*v+(D-1)*s*t) ∧
    A*X*Y ≠ p*q*(k*(X*u+1)*(Y*v+1)+s*(X-1)*(t*(Y-1))) := by
  have pq : 0 < p*q := Nat.mul_pos pp.pos qq.pos
  have d : 1 ≤ D := by rw [hD]; exact Nat.one_le_pow _ _ (by decide)
  have bd : k*(D-1) < D*k+1 := by
    linarith only [Nat.mul_le_mul_right k (Nat.sub_le D 1)]
  have strict : D*(k*(X*u+1)*(Y*v+1)+s*(X-1)*(t*(Y-1))) <
      (D*k+1)*(X*u+1)*(Y*v+1)+(D-1)*(s*(X-1))*(t*(Y-1)) := by
    have ax := strict_ratio (above (X:=X) (by omega : 1 ≤ s) hu) he
    have ay := strict_ratio (above (X:=Y) (by omega : 1 ≤ t) hv) hf
    have ap := Nat.mul_lt_mul_of_lt_of_lt ax ay
    have eq := congrArg (fun z => z*(s*(X-1))*(t*(Y-1))) (Nat.sub_add_cancel d)
    linarith only [ap,eq]
  have low := Nat.mul_lt_mul_of_pos_left strict pq
  have counts : q ∣ A → q ∣ (k+1)*(e+1)*(f+1) := by
    rw [hA]
    exact extract_count qq (s:=s) (t:=t) (by omega) (by omega) (by omega) (by omega)
  refine ⟨?_,?_,?_⟩
  · intro eq
    have dvd : q ∣ A := by rw [eq]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have gt := both_tails ps qt (by omega) ne qq hk he hf hu hv hX hY
      (C:=1) (B:=k) (by simp) hk (counts dvd)
    have pos := Nat.mul_lt_mul_of_pos_left gt (show 0 < p*q*D by positivity)
    linarith only [pos,low,bal,congrArg (fun z => z*D*X*Y) eq]
  · intro eq
    have dvd : q ∣ A*D := by rw [eq]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    rw [hD] at dvd
    have h := counts (remove_power qq Nat.prime_two (by omega) dvd)
    have gt := both_tails ps qt (by omega) ne qq hk he hf hu hv hX hY bd.le (by omega) h
    have pos := Nat.mul_lt_mul_of_pos_left gt pq
    linarith only [pos,bal,congrArg (fun z => z*X*Y) eq]
  · intro eq
    linarith only [low,bal,congrArg (fun z => z*D) eq]

lemma width {R k u v K H : ℤ} (hr : 0 ≤ R) (hk : 1 ≤ k)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hl : 1 ≤ K) (hg : K ≤ u*v)
    (hh : H=2*R*k*u*v) :
    |R*(u*v-K)| ≤ H ∧ |R*(k*v-K)| ≤ H ∧ |R*(k*u-K)| ≤ H ∧
    |R*(v+K)| ≤ H ∧ |R*(u+K)| ≤ H ∧ |R*(k+K)| ≤ H ∧ |R*(1-K)| ≤ H := by
  have lu : u ≤ u*v := by nlinarith
  have lv : v ≤ u*v := by nlinarith
  have one : 1 ≤ u*v := by omega
  have h1 := mul_le_mul_of_nonneg_right hk (show 0 ≤ u*v by omega)
  have h2 := mul_le_mul_of_nonneg_left hu (show 0 ≤ k*v by positivity)
  have h3 := mul_le_mul_of_nonneg_left hv (show 0 ≤ k*u by positivity)
  have h4 := mul_le_mul_of_nonneg_left one (show 0 ≤ k by omega)
  have a : u*v ≤ k*u*v := by linarith only [h1]
  have b : k*v ≤ k*u*v := by linarith only [h2]
  have c : k*u ≤ k*u*v := by linarith only [h3]
  have d : k ≤ k*u*v := by linarith only [h4]
  have kv : 0 ≤ k*v := by positivity
  have ku : 0 ≤ k*u := by positivity
  have step : ∀ {w : ℤ}, |w| ≤ 2*(k*u*v) → |R*w| ≤ H := by
    intro w hw
    rw [abs_mul,abs_of_nonneg hr,hh]
    linarith only [mul_le_mul_of_nonneg_left hw hr]
  refine ⟨step ?_,step ?_,step ?_,step ?_,step ?_,step ?_,step ?_⟩ <;> rw [abs_le] <;> omega

lemma integer_height {D X Y A R k u v K : ℤ}
    (hD : 1 ≤ D) (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hr : 0 ≤ R) (hk : 1 ≤ k) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hl : 1 ≤ K) (hg : K ≤ u*v)
    (l0 : A ≠ R*(k*u*v+K))
    (lD : A*D ≠ R*((D*k+1)*u*v+(D-1)*K))
    (lX : A*X ≠ R*(k*v*(X*u+1)+K*(X-1)))
    (lY : A*Y ≠ R*(k*u*(Y*v+1)+K*(Y-1)))
    (lDX : A*D*X ≠ R*((D*k+1)*v*(X*u+1)+(D-1)*K*(X-1)))
    (lDY : A*D*Y ≠ R*((D*k+1)*u*(Y*v+1)+(D-1)*K*(Y-1)))
    (lXY : A*X*Y ≠ R*(k*(X*u+1)*(Y*v+1)+K*(X-1)*(Y-1)))
    (balance : A*D*X*Y = R*((D*k+1)*(X*u+1)*(Y*v+1)+(D-1)*K*(X-1)*(Y-1))) :
    ( D ≤ 14*R*k*u*v ∧ X ≤ 14*R*k*u*v*D ∧ Y ≤ 14*R*k*u*v*D*X ) ∨
    ( D ≤ 14*R*k*u*v ∧ Y ≤ 14*R*k*u*v*D ∧ X ≤ 14*R*k*u*v*D*Y ) ∨
    ( X ≤ 14*R*k*u*v ∧ D ≤ 14*R*k*u*v*X ∧ Y ≤ 14*R*k*u*v*X*D ) ∨
    ( X ≤ 14*R*k*u*v ∧ Y ≤ 14*R*k*u*v*X ∧ D ≤ 14*R*k*u*v*X*Y ) ∨
    ( Y ≤ 14*R*k*u*v ∧ D ≤ 14*R*k*u*v*Y ∧ X ≤ 14*R*k*u*v*Y*D ) ∨
    ( Y ≤ 14*R*k*u*v ∧ X ≤ 14*R*k*u*v*Y ∧ D ≤ 14*R*k*u*v*Y*X ) := by
  obtain ⟨hb,hc,hd,he,hf,hg',hh⟩ := width hr hk hu hv hl hg rfl
  rw [show 14*R*k*u*v=7*(2*R*k*u*v) by ring]
  refine height_box hD hX hY hb hc hd he hf hg' hh (sub_ne_zero.mpr l0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hn; apply lD; linarith only [hn]
  · intro hn; apply lX; linarith only [hn]
  · intro hn; apply lY; linarith only [hn]
  · intro hn; apply lDX; linarith only [hn]
  · intro hn; apply lDY; linarith only [hn]
  · intro hn; apply lXY; linarith only [hn]
  · linarith only [balance]

lemma power_height {D X Y p q k e f s t u v A : ℕ}
    (hD : D=2^(k+1)) (hX : X=p^(e+1)) (hY : Y=q^(f+1))
    (pp : p.Prime) (qq : q.Prime) (ne : p < q)
    (ps : p=s+1) (qt : q=t+1) (hs : 2 ≤ s) (ht : 2 ≤ t)
    (hu : (e+1)*s=u+1) (hv : (f+1)*t=v+1)
    (hk : 0 < k) (he : 0 < e) (hf : 0 < f)
    (hA : A=(k+1)*(e+1)*(f+1)*s^2*t^2)
    (bal : A*D*X*Y = p*q*((D*k+1)*(X*u+1)*(Y*v+1)+(D-1)*(s*(X-1))*(t*(Y-1)))) :
    ( D ≤ 14*(p*q)*k*u*v ∧ X ≤ 14*(p*q)*k*u*v*D ∧ Y ≤ 14*(p*q)*k*u*v*D*X ) ∨
    ( D ≤ 14*(p*q)*k*u*v ∧ Y ≤ 14*(p*q)*k*u*v*D ∧ X ≤ 14*(p*q)*k*u*v*D*Y ) ∨
    ( X ≤ 14*(p*q)*k*u*v ∧ D ≤ 14*(p*q)*k*u*v*X ∧ Y ≤ 14*(p*q)*k*u*v*X*D ) ∨
    ( X ≤ 14*(p*q)*k*u*v ∧ Y ≤ 14*(p*q)*k*u*v*X ∧ D ≤ 14*(p*q)*k*u*v*X*Y ) ∨
    ( Y ≤ 14*(p*q)*k*u*v ∧ D ≤ 14*(p*q)*k*u*v*Y ∧ X ≤ 14*(p*q)*k*u*v*Y*D ) ∨
    ( Y ≤ 14*(p*q)*k*u*v ∧ X ≤ 14*(p*q)*k*u*v*Y ∧ D ≤ 14*(p*q)*k*u*v*Y*X ) := by
  obtain ⟨l0,lD,lXY⟩ := central_faces hD hX hY pp qq ne ps qt hs ht hu hv hk he hf hA bal
  obtain ⟨lY,lDY⟩ := odd_faces hD hX hY pp qq ne.ne ps qt hs ht hu hv hk he hf hA bal
  have ha : A=(k+1)*(f+1)*(e+1)*t^2*s^2 := by rw [hA]; ring
  obtain ⟨lX,lDX⟩ := odd_faces hD hY hX qq pp ne.ne' qt ps ht hs hv hu hk hf he ha
    (by linarith only [bal])
  have d : 1 ≤ D := by rw [hD]; exact Nat.one_le_pow _ _ (by decide)
  have x : 1 ≤ X := by rw [hX]; exact Nat.one_le_pow _ _ pp.pos
  have y : 1 ≤ Y := by rw [hY]; exact Nat.one_le_pow _ _ qq.pos
  have us : s ≤ u := by linarith only [hu,hs,Nat.mul_le_mul_right s he]
  have vt : t ≤ v := by linarith only [hv,ht,Nat.mul_le_mul_right t hf]
  have lk : 1 ≤ s*t := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have bound := Nat.mul_le_mul us vt
  have iu : 1 ≤ u := by omega
  have iv : 1 ≤ v := by omega
  have ik : 1 ≤ k := hk
  zify [d,x,y] at l0 lD lX lY lDX lDY lXY bal
  zify at d x y lk bound iu iv ik
  have res := integer_height (R:=(p:ℤ)*q) (A:=(A:ℤ)) d x y (by positivity) ik iu iv lk bound l0
    (by intro hn; apply lD; linarith only [hn])
    (by intro hn; apply lX; linarith only [hn])
    (by intro hn; apply lY; linarith only [hn])
    (by intro hn; apply lDX; linarith only [hn])
    (by intro hn; apply lDY; linarith only [hn])
    (by intro hn; apply lXY; linarith only [hn])
    (by linarith only [bal])
  exact_mod_cast res

lemma clear_powers {D X Y p q k e f s t u v : ℕ}
    (hX : X=p^(e+1)) (hY : Y=q^(f+1))
    (ps : p=s+1) (qt : q=t+1) (hu : (e+1)*s=u+1) (hv : (f+1)*t=v+1)
    (bal : D*(k+1)*(p^e*(e+1))*(q^f*(f+1)) =
      (D*k+1)*(∑ j ∈ range (e+1),p^j*(j+1))*(∑ j ∈ range (f+1),q^j*(j+1)) +
      (D-1)*(∑ j ∈ range (e+1),p^j)*(∑ j ∈ range (f+1),q^j)) :
    (k+1)*(e+1)*(f+1)*s^2*t^2*D*X*Y =
      p*q*((D*k+1)*(X*u+1)*(Y*v+1)+(D-1)*(s*(X-1))*(t*(Y-1))) := by
  obtain ⟨sx,fx⟩ := factor_sums ps hu
  obtain ⟨sy,fy⟩ := factor_sums qt hv
  rw [← hX] at sx fx
  rw [← hY] at sy fy
  have sp : X-1=s*(∑ j ∈ range (e+1),p^j) := by omega
  have sq : Y-1=t*(∑ j ∈ range (f+1),q^j) := by omega
  rw [← fx,← fy,sp,sq,hX,hY,pow_succ p e,pow_succ q f]
  linarith only [congrArg (fun z => p*q*s^2*t^2*z) bal]

def Arrangement (D X Y T : ℕ) : Prop :=
    ( D ≤ T ∧ X ≤ T*D ∧ Y ≤ T*D*X ) ∨
    ( D ≤ T ∧ Y ≤ T*D ∧ X ≤ T*D*Y ) ∨
    ( X ≤ T ∧ D ≤ T*X ∧ Y ≤ T*X*D ) ∨
    ( X ≤ T ∧ Y ≤ T*X ∧ D ≤ T*X*Y ) ∨
    ( Y ≤ T ∧ D ≤ T*Y ∧ X ≤ T*Y*D ) ∨
    ( Y ≤ T ∧ X ≤ T*Y ∧ D ≤ T*Y*X )

lemma row_bounds {x y z T D : ℕ} (ht : 1 ≤ T) (hd : 1 ≤ D)
    (pos : D=x ∨ D=y ∨ D=z) (row : x ≤ T ∧ y ≤ T*x ∧ z ≤ T*x*y) :
    x ≤ T ∧ y ≤ T^2 ∧ z ≤ T^4 ∧
    x ≤ (T*D)^2 ∧ y ≤ (T*D)^2 ∧ z ≤ (T*D)^2 := by
  obtain ⟨le,mid,hi⟩ := row
  have b : T*x ≤ T^2 := by rw [pow_two]; exact Nat.mul_le_mul_left T le
  have m := mid.trans b
  have h : z ≤ T^4 := by linarith only [hi,Nat.mul_le_mul b m]
  have lt : T ≤ T^2 := by simpa using Nat.pow_le_pow_right ht (show 1 ≤ 2 by decide)
  have ss : T^2 ≤ (T*D)^2 := by
    exact Nat.pow_le_pow_left (by simpa using Nat.mul_le_mul_left T hd) 2
  refine ⟨le,m,h,le.trans (lt.trans ss),m.trans ss,?_⟩
  rcases pos with rfl|rfl|rfl
  · rw [pow_two]; exact hi.trans (Nat.mul_le_mul_left _ mid)
  · have byy : D ≤ D^2 := by simpa using Nat.pow_le_pow_right hd (show 1 ≤ 2 by decide)
    rw [mul_pow]; exact hi.trans (Nat.mul_le_mul b byy)
  · have byy : D ≤ D^2 := by simpa using Nat.pow_le_pow_right hd (show 1 ≤ 2 by decide)
    rw [mul_pow]; exact byy.trans (by simpa using Nat.mul_le_mul_right (D^2) (Nat.one_le_pow 2 T ht))

lemma arrangement_bounds {D X Y T : ℕ} (hd : 1 ≤ D) (ht : 1 ≤ T)
    (h : Arrangement D X Y T) :
    D ≤ T^4 ∧ X ≤ T^4 ∧ Y ≤ T^4 ∧
    X ≤ (T*D)^2 ∧ Y ≤ (T*D)^2 ∧
    (D ≤ T^2 ∨ X ≤ T^2 ∧ Y ≤ T^2) ∧ (D ≤ T ∨ X ≤ T ∨ Y ≤ T) := by
  have h12 : T ≤ T^2 := by simpa using Nat.pow_le_pow_right ht (show 1 ≤ 2 by decide)
  have h24 := Nat.pow_le_pow_right ht (show 2 ≤ 4 by decide)
  rcases h with h|h|h|h|h|h
  · obtain ⟨a,b,c,f,g,i⟩ := row_bounds ht hd (Or.inl rfl) h
    omega
  · obtain ⟨a,b,c,f,g,i⟩ := row_bounds ht hd (Or.inl rfl) h
    omega
  · obtain ⟨a,b,c,f,g,i⟩ := row_bounds ht hd (Or.inr (Or.inl rfl)) h
    omega
  · obtain ⟨a,b,c,f,g,i⟩ := row_bounds ht hd (Or.inr (Or.inr rfl)) h
    omega
  · obtain ⟨a,b,c,f,g,i⟩ := row_bounds ht hd (Or.inr (Or.inl rfl)) h
    omega
  · obtain ⟨a,b,c,f,g,i⟩ := row_bounds ht hd (Or.inr (Or.inr rfl)) h
    omega

lemma short_power {M D k p q e f : ℕ}
    (hm : 16 ≤ M) (hD : D=2^(k+1))
    (hp : 3 ≤ p) (pp : p.Prime) (qq : q.Prime) (ne : p < q)
    (hk : 0 < k) (he : 0 < e) (hf : 0 < f)
    (hkM : k+1 ≤ M) (heM : e+1 ≤ M) (hfM : f+1 ≤ M)
    (hpM : p ≤ M) (hqM : q ≤ M^20)
    (bal : D*(k+1)*(p^e*(e+1))*(q^f*(f+1)) =
      (D*k+1)*(∑ j ∈ range (e+1),p^j*(j+1))*(∑ j ∈ range (f+1),q^j*(j+1)) +
      (D-1)*(∑ j ∈ range (e+1),p^j)*(∑ j ∈ range (f+1),q^j)) :
    D ≤ M^184 ∧ p^(e+1) ≤ M^184 ∧ q^(f+1) ≤ M^184 := by
  obtain ⟨s,ps⟩ : ∃ s, p=s+1 := ⟨p-1,by omega⟩
  obtain ⟨t,qt⟩ : ∃ t, q=t+1 := ⟨q-1,by omega⟩
  have hs : 2 ≤ s := by omega
  have ht : 2 ≤ t := by omega
  have ae : 0 < (e+1)*s := by positivity
  have af : 0 < (f+1)*t := by positivity
  obtain ⟨u,hu⟩ : ∃ u, (e+1)*s=u+1 := ⟨(e+1)*s-1,by omega⟩
  obtain ⟨v,hv⟩ : ∃ v, (f+1)*t=v+1 := ⟨(f+1)*t-1,by omega⟩
  have eq := clear_powers rfl rfl ps qt hu hv bal
  have arr := power_height hD rfl rfl pp qq ne ps qt hs ht hu hv hk he hf rfl eq
  have pos : 1 ≤ 14*(p*q)*k*u*v := by
    have := Nat.mul_le_mul_right s he
    have := Nat.mul_le_mul_right t hf
    have um : 0 < u := by linarith
    have vm : 0 < v := by linarith
    have qp := qq.pos
    have pp' := pp.pos
    exact Nat.succ_le_of_lt (by positivity)
  have d : 1 ≤ D := by rw [hD]; exact Nat.one_le_pow _ _ (by decide)
  obtain ⟨hd,hx,hy,_⟩ := arrangement_bounds d pos arr
  have small : 14*(p*q)*k*u*v ≤ M^46 := by
    have huM : u ≤ M*M := by
      have := Nat.mul_le_mul heM (show s ≤ M by omega)
      omega
    have hvM : v ≤ M*M^20 := by
      have := Nat.mul_le_mul hfM (show t ≤ M^20 by omega)
      omega
    have ub := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (show 14 ≤ M by omega) (Nat.mul_le_mul hpM hqM))
      (show k ≤ M by omega)) huM) hvM
    linarith only [ub]
  have high := Nat.pow_le_pow_left small 4
  rw [← pow_mul] at high
  exact ⟨hd.trans high,hx.trans high,hy.trans high⟩

lemma above_threshold {v : ℕ} (hv : 13 ≤ v) : 552*(v+1) < 2^v := by
  induction v, hv using Nat.le_induction with
  | base => decide
  | succ v h ih => rw [pow_succ 2 v]; omega

lemma finite_cut {n M : ℕ} (hm : M ≤ max 16 (3*n)) (h : 2^n ≤ M^184) :
    n < 2392 := by
  let v := n/184
  have lo : v*184 ≤ n := Nat.div_mul_le_self _ _
  have hi : n < 184*(v+1) := Nat.lt_mul_div_succ _ (by decide)
  have lh : 2^v ≤ M := by
    apply (Nat.pow_le_pow_iff_left (by decide : (184:ℕ) ≠ 0)).mp
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) lo).trans h
  by_contra! hbad
  have hb := above_threshold (by omega : 13 ≤ v)
  omega

theorem finite_height {D k p q e f h : ℕ} (hD : D=2^(k+1)) (hk : 0 < k)
    (hp : 3 ≤ p) (hpp : p ≤ 3*(k+1)) (pp : p.Prime) (qq : q.Prime) (ne : p < q)
    (he : 0 < e) (hf : 0 < f)
    (hh : 0 < h)
    (eh : h+((f+1)*((D*k+1)*(∑ i ∈ range (e+1),p^i*(i+1)))+
      (D-1)*(∑ i ∈ range (e+1),p^i)) = (f+1)*(D*(k+1)*(p^e*(e+1))))
    (eq : q=(f*((D*k+1)*(∑ i ∈ range (e+1),p^i*(i+1)))+
      (D-1)*(∑ i ∈ range (e+1),p^i)-1)/h+1)
    (bal : D*(k+1)*(p^e*(e+1))*(q^f*(f+1)) =
      (D*k+1)*(∑ j ∈ range (e+1),p^j*(j+1))*(∑ j ∈ range (f+1),q^j*(j+1)) +
      (D-1)*(∑ j ∈ range (e+1),p^j)*(∑ j ∈ range (f+1),q^j)) :
    k ≤ 2390 ∧ e ≤ 2390 ∧ f ≤ 2390 := by
  let n := max (k+1) (max (e+1) (f+1))
  let M := max 16 (3*n)
  have hm : 16 ≤ M := le_max_left _ _
  have hn : 3*n ≤ M := le_max_right _ _
  have kl : k+1 ≤ n := le_max_left _ _
  have el : e+1 ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have fl : f+1 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hd : 4 ≤ D := by
    rw [hD]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k+1)
  have kg : k+1 ≤ M := by omega
  have eg : e+1 ≤ M := by omega
  have fg : f+1 ≤ M := by omega
  have pg : p ≤ M := by omega
  have qg := prime_height hm hd hp he hf kg pg eg fg hh eh eq
  obtain ⟨kd,pe,qf⟩ := short_power hm hD hp pp qq ne hk he hf kg eg fg pg qg bal
  have en := (Nat.pow_le_pow_left (by omega : 2 ≤ p) (e+1)).trans pe
  have fn := (Nat.pow_le_pow_left (by omega : 2 ≤ q) (f+1)).trans qf
  rw [hD] at kd
  have bound : 2^n ≤ M^184 := by
    rcases (show n=k+1 ∨ n=e+1 ∨ n=f+1 by unfold n; omega) with l | l | l
    · rw [l]; exact kd
    · rw [l]; exact en
    · rw [l]; exact fn
  have hcut := finite_cut (show M ≤ max 16 (3*n) from le_rfl) bound
  omega

-- Credit: @MattGaiser, local valuation lemmas from the companion step.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df73b7cde6c2fee80b690c672b847dfd7dc5db4b/proofs/OeisA245212.conjecture.R1.H2.R2.H2.R1.H1.lean#L14-L257 (via LTS Wiki)
lemma val_add_of_lt {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : padicValNat 2 a < padicValNat 2 b) :
    padicValNat 2 (a+b) = padicValNat 2 a := by
  have hv : padicValRat 2 (a:ℚ) < padicValRat 2 (b:ℚ) := by
    simpa using (show (padicValNat 2 a : ℤ) < padicValNat 2 b by exact_mod_cast h)
  have hh := padicValRat.add_eq_of_lt (p:=2)
    (q:=(a:ℚ)) (r:=(b:ℚ)) (by positivity) (by positivity) (by positivity) hv
  simpa only [← Nat.cast_add, padicValRat.of_nat, Nat.cast_inj] using hh

lemma odd_quotient {a : ℕ} (ha : 0 < a) :
    Odd (a / 2 ^ padicValNat 2 a) := by
  have hd : 2 ^ padicValNat 2 a ∣ a :=
    (padicValNat_dvd_iff_le ha.ne').mpr le_rfl
  have hp : 0 < a / 2 ^ padicValNat 2 a :=
    Nat.div_pos (Nat.le_of_dvd ha hd) (by positivity)
  have hv : padicValNat 2 (a / 2 ^ padicValNat 2 a) = 0 := by
    rw [padicValNat.div_pow hd, Nat.sub_self]
  have hn : ¬ 2 ∣ a / 2 ^ padicValNat 2 a := by
    intro hd'
    have hh := one_le_padicValNat_of_dvd hp.ne' hd'
    omega
  exact Nat.not_even_iff_odd.mp (by simpa only [even_iff_two_dvd] using hn)

lemma val_add_of_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (he : padicValNat 2 a = padicValNat 2 b) :
    padicValNat 2 a < padicValNat 2 (a+b) := by
  let e := padicValNat 2 a
  have hda : 2^e ∣ a := (padicValNat_dvd_iff_le ha.ne').mpr le_rfl
  have hdb : 2^e ∣ b := (padicValNat_dvd_iff_le hb.ne').mpr he.le
  have hao : Odd (a/2^e) := odd_quotient ha
  have hbo : Odd (b/2^e) := by simpa only [e,he] using odd_quotient hb
  have hs : 2 ∣ a/2^e + b/2^e := (hao.add_odd hbo).two_dvd
  have hd : 2^(e+1) ∣ a+b := by
    rw [pow_succ]
    have hh := Nat.mul_dvd_mul_left (2^e) hs
    simpa only [Nat.mul_add, Nat.mul_div_cancel' hda, Nat.mul_div_cancel' hdb] using hh
  have hh := (padicValNat_dvd_iff_le (show a+b≠0 by omega)).mp hd
  change e < padicValNat 2 (a+b)
  omega

def weighted (a t : ℕ) : ℕ := ∑ j ∈ range t, (j+1)*a^j
def geometric (a t : ℕ) : ℕ := ∑ j ∈ range t, a^j

lemma weighted_pos {a t : ℕ} (ht : 0 < t) : 0 < weighted a t := by
  apply sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨0,mem_range.mpr ht,by simp⟩

lemma geometric_pos {a t : ℕ} (ht : 0 < t) : 0 < geometric a t := by
  apply sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨0,mem_range.mpr ht,by simp⟩

lemma weighted_double (a t : ℕ) :
    weighted a (2*t) + geometric (a^2) t = 2*(a+1)*weighted (a^2) t := by
  induction t with
  | zero => simp [weighted,geometric]
  | succ t ih =>
    have hw (x n : ℕ) : weighted x (n+1) = weighted x n+(n+1)*x^n := by
      simp [weighted,sum_range_succ]
    have hg (x n : ℕ) : geometric x (n+1) = geometric x n+x^n := by
      simp [geometric,sum_range_succ]
    rw [show 2*(t+1)=2*t+1+1 by omega,hw,hw,hg,hw]
    rw [pow_add,pow_one,←pow_mul]
    nlinarith only [ih]

lemma val_odd {a : ℕ} (ha : a%2=1) : padicValNat 2 a = 0 := by
  exact padicValNat.eq_zero_of_not_dvd (by omega)

lemma val_mod_four {a : ℕ} (ha : a%4=2) : padicValNat 2 a = 1 := by
  have hp : a≠0 := by omega
  have hlow : 1 ≤ padicValNat 2 a := one_le_padicValNat_of_dvd hp (by omega)
  have hhigh : ¬ 2 ≤ padicValNat 2 a := by
    intro h
    have hh := (padicValNat_dvd_iff_le hp).mpr h
    norm_num only [pow_succ,pow_one] at hh
    omega
  omega

lemma geometric_mod_two {a : ℕ} (ha : a%2=1) (t : ℕ) :
    geometric a t % 2 = t%2 := by
  induction t with
  | zero => simp [geometric]
  | succ t ih =>
    simp only [geometric,sum_range_succ] at *
    rw [Nat.add_mod,ih,Nat.pow_mod,ha,one_pow]
    omega

lemma geometric_double (a t : ℕ) :
    geometric a (2*t) = (a^t+1)*geometric a t := by
  unfold geometric
  rw [show 2*t=t+t by omega,sum_range_add]
  simp only [pow_add]
  rw [←mul_sum]
  ring

lemma geometric_val {a : ℕ} (ha : a%4=1) {t : ℕ} (ht : 0 < t) :
    padicValNat 2 (geometric a t) = padicValNat 2 t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases he : t%2=1
    · rw [val_odd he]
      exact val_odd (by simpa only [he] using geometric_mod_two (a:=a) (by omega) t)
    · have ht0 : t%2=0 := by omega
      let r := t/2
      have hr : 0 < r := by dsimp [r]; omega
      have heq : t=2*r := by dsimp [r]; omega
      have hrlt : r < t := by omega
      have hm : (a^r+1)%4=2 := by
        rw [Nat.add_mod,Nat.pow_mod,ha,one_pow]
        norm_num
      have hh := ih r hrlt hr
      rw [heq,geometric_double,
        padicValNat.mul (by omega : a^r+1≠0) (geometric_pos hr).ne',
        val_mod_four hm,hh,
        padicValNat.mul (by decide : 2≠0) hr.ne',padicValNat_self]

lemma square_mod_four {a : ℕ} (ha : Odd a) : a^2%4=1 := by
  have ham : a%2=1 := Nat.odd_iff.mp ha
  have h : a%4=1 ∨ a%4=3 := by omega
  rw [Nat.pow_mod]
  rcases h with h|h <;> norm_num [h]

lemma val_left_of_sum_gt {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : padicValNat 2 b < padicValNat 2 (a+b)) :
    padicValNat 2 a = padicValNat 2 b := by
  rcases lt_trichotomy (padicValNat 2 a) (padicValNat 2 b) with hl|he|hg
  · have hh := val_add_of_lt ha hb hl
    omega
  · exact he
  · have hh := val_add_of_lt hb ha hg
    rw [add_comm] at hh
    omega

lemma val_left_of_sum_lt {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : padicValNat 2 (a+b) < padicValNat 2 b) :
    padicValNat 2 a = padicValNat 2 (a+b) := by
  rcases lt_trichotomy (padicValNat 2 a) (padicValNat 2 b) with hl|he|hg
  · exact (val_add_of_lt ha hb hl).symm
  · have hh := val_add_of_eq ha hb he
    omega
  · have hh := val_add_of_lt hb ha hg
    rw [add_comm] at hh
    omega

lemma val_left_of_sum_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : padicValNat 2 (a+b) = padicValNat 2 b) :
    padicValNat 2 b < padicValNat 2 a := by
  rcases lt_trichotomy (padicValNat 2 a) (padicValNat 2 b) with hl|he|hg
  · have hh := val_add_of_lt ha hb hl
    omega
  · have hh := val_add_of_eq ha hb he
    omega
  · exact hg

lemma weighted_double_val {a r : ℕ} (ha : Odd a) (hr : 0 < r)
    (hsmall : padicValNat 2 (weighted (a^2) r)+1 =
      padicValNat 2 r + padicValNat 2 (r+1)) :
    padicValNat 2 (weighted a (2*r)) = padicValNat 2 r := by
  have heven : 2 ∣ a+1 := ha.add_odd (by decide : Odd (1:ℕ)) |>.two_dvd
  have hlow : 1 ≤ padicValNat 2 (a+1) :=
    one_le_padicValNat_of_dvd (by omega) heven
  have hg := geometric_val (square_mod_four ha) hr
  have hright : padicValNat 2 r < padicValNat 2 (2*(a+1)*weighted (a^2) r) := by
    rw [padicValNat.mul (by positivity) (weighted_pos hr).ne',
      padicValNat.mul (by decide : 2≠0) (by omega : a+1≠0),padicValNat_self]
    omega
  have hsum : padicValNat 2 (geometric (a^2) r) <
      padicValNat 2 (weighted a (2*r)+geometric (a^2) r) := by
    rw [hg,weighted_double]
    exact hright
  exact (val_left_of_sum_gt (weighted_pos (by omega)) (geometric_pos hr) hsum).trans hg

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df73b7cde6c2fee80b690c672b847dfd7dc5db4b/proofs/OeisA245212.conjecture.R1.H2.R2.H2.R1.H1.lean#L185-L223 (via LTS Wiki)
theorem weighted_val (a t : ℕ) (ha : Odd a) (ht : 0 < t) :
    padicValNat 2 (weighted a t)+1 = padicValNat 2 t+padicValNat 2 (t+1) := by
  induction t using Nat.strong_induction_on generalizing a with
  | h t ih =>
    by_cases hone : t=1
    · subst t
      norm_num [weighted,padicValNat_self]
    rcases Nat.mod_two_eq_zero_or_one t with he|ho
    · let r := t/2
      have hr : 0 < r := by dsimp [r]; omega
      have hrlt : r < t := by dsimp [r]; omega
      have heq : t=2*r := by dsimp [r]; omega
      have hsmall := ih r hrlt (a^2) ha.pow hr
      have hw := weighted_double_val ha hr hsmall
      rw [heq,hw,padicValNat.mul (by decide : 2≠0) hr.ne',padicValNat_self,
        val_odd (a:=2*r+1) (by omega)]
      omega
    · let r := (t+1)/2
      have hr : 0 < r := by dsimp [r]; omega
      have hrlt : r < t := by dsimp [r]; omega
      have heq : t+1=2*r := by dsimp [r]; omega
      have hsmall := ih r hrlt (a^2) ha.pow hr
      have hw := weighted_double_val ha hr hsmall
      have hs : weighted a (2*r) = weighted a t+(t+1)*a^t := by
        rw [←heq]
        simp [weighted,sum_range_succ]
      have hp : 0 < a := ha.pos
      have hvpow : padicValNat 2 (a^t)=0 := by
        rw [padicValNat.pow,val_odd (Nat.odd_iff.mp ha),mul_zero]
      have hvterm : padicValNat 2 ((t+1)*a^t)=1+padicValNat 2 r := by
        rw [padicValNat.mul (by omega : t+1≠0) (pow_ne_zero _ hp.ne'),
          hvpow,add_zero,heq,padicValNat.mul (by decide : 2≠0) hr.ne',padicValNat_self]
      have hvs : padicValNat 2 (weighted a t+(t+1)*a^t)=padicValNat 2 r := by
        rw [←hs,hw]
      have hlt : padicValNat 2 (weighted a t+(t+1)*a^t) <
          padicValNat 2 ((t+1)*a^t) := by rw [hvs,hvterm]; omega
      have hwt := (val_left_of_sum_lt (weighted_pos ht) (by positivity) hlt).trans hvs
      rw [hwt,val_odd ho,heq,padicValNat.mul (by decide : 2≠0) hr.ne',padicValNat_self]
      omega

lemma geometric_alternate (a t : ℕ) :
    geometric a (2*t) = (a+1)*geometric (a^2) t := by
  induction t with
  | zero => simp [geometric]
  | succ t ih =>
    have hg (x n : ℕ) : geometric x (n+1)=geometric x n+x^n := by
      simp [geometric,sum_range_succ]
    rw [show 2*(t+1)=2*t+1+1 by omega,hg,hg,hg,ih]
    rw [pow_add,pow_one,←pow_mul]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df73b7cde6c2fee80b690c672b847dfd7dc5db4b/proofs/OeisA245212.conjecture.R1.H2.R2.H2.R1.H1.lean#L236-L257 (via LTS Wiki)
lemma geometric_val_odd_base {a e : ℕ} (ha : Odd a) :
    padicValNat 2 (geometric a (e+1)) = padicValNat 2 (e+1) +
      if Odd e then padicValNat 2 (a+1)-1 else 0 := by
  by_cases he : Odd e
  · let r := (e+1)/2
    have hem : e%2=1 := Nat.odd_iff.mp he
    have hr : 0 < r := by dsimp [r]; omega
    have heq : e+1=2*r := by dsimp [r]; omega
    have hap : 1 ≤ padicValNat 2 (a+1) :=
      one_le_padicValNat_of_dvd (by omega)
        ((ha.add_odd (by decide : Odd (1:ℕ))).two_dvd)
    rw [if_pos he,heq,geometric_alternate,
      padicValNat.mul (by omega : a+1≠0) (geometric_pos hr).ne',
      geometric_val (square_mod_four ha) hr,
      padicValNat.mul (by decide : 2≠0) hr.ne',padicValNat_self]
    omega
  · have hem : (e+1)%2=1 := by
      have := Nat.mod_two_eq_zero_or_one e
      have hn : e%2≠1 := fun h => he (Nat.odd_iff.mpr h)
      omega
    rw [if_neg he,val_odd hem,add_zero]
    exact val_odd (by simpa only [hem] using geometric_mod_two (Nat.odd_iff.mp ha) (e+1))

lemma low_bits {D k p q e f : ℕ} (hD : D=2^(k+1)) (hk : 0 < k)
    (op : Odd p) (oq : Odd q)
    (bal : D*(k+1)*(p^e*(e+1))*(q^f*(f+1)) =
      (D*k+1)*(∑ j ∈ range (e+1),p^j*(j+1))*(∑ j ∈ range (f+1),q^j*(j+1)) +
      (D-1)*(∑ j ∈ range (e+1),p^j)*(∑ j ∈ range (f+1),q^j)) :
    let U := (if Odd e then padicValNat 2 (p+1)-1 else 0) +
             (if Odd f then padicValNat 2 (q+1)-1 else 0)
    let E := padicValNat 2 (e+2) + padicValNat 2 (f+2)
    2 + min 2 U ≤ E ∧ (U < 2 → E=2+U) := by
  let U := (if Odd e then padicValNat 2 (p+1)-1 else 0) +
           (if Odd f then padicValNat 2 (q+1)-1 else 0)
  let E := padicValNat 2 (e+2) + padicValNat 2 (f+2)
  let T := padicValNat 2 (e+1) + padicValNat 2 (f+1)
  let A := (D*k+1)*weighted p (e+1)*weighted q (f+1)
  let B := (D-1)*geometric p (e+1)*geometric q (f+1)
  change 2 + min 2 U ≤ E ∧ (U < 2 → E=2+U)
  have he := weighted_pos (a:=p) (by omega : 0 < e+1)
  have hf := weighted_pos (a:=q) (by omega : 0 < f+1)
  have se := geometric_pos (a:=p) (by omega : 0 < e+1)
  have sf := geometric_pos (a:=q) (by omega : 0 < f+1)
  have d : 1 < D := by rw [hD]; exact Nat.one_lt_two_pow (by omega)
  have dm : D%2=0 := by rw [hD,Nat.pow_mod]; simp
  have da : (D*k+1)%2=1 := by rw [Nat.add_mod,Nat.mul_mod,dm]; simp
  have db : (D-1)%2=1 := by omega
  have bc : 0 < D-1 := by omega
  have ba : 0 < A := by unfold A; positivity
  have bb : 0 < B := by unfold B; positivity
  have va : padicValNat 2 A + 2 = T+E := by
    unfold A T E
    rw [padicValNat.mul (by positivity) hf.ne',padicValNat.mul (by positivity) he.ne',val_odd da]
    have pe := weighted_val p (e+1) op (by omega)
    have pf := weighted_val q (f+1) oq (by omega)
    rw [show e+1+1=e+2 by omega] at pe
    rw [show f+1+1=f+2 by omega] at pf
    omega
  have vb : padicValNat 2 B = T+U := by
    unfold B T U
    rw [padicValNat.mul (by positivity) sf.ne',padicValNat.mul (by positivity) se.ne',val_odd db,
      geometric_val_odd_base op,geometric_val_odd_base oq]
    omega
  have full : A+B=D*(k+1)*(p^e*(e+1))*(q^f*(f+1)) := by
    unfold A B weighted geometric
    simpa only [mul_comm _ (_+1)] using bal.symm
  have pp := op.pos
  have qq := oq.pos
  have vl : T+2 ≤ padicValNat 2 (A+B) := by
    rw [full,padicValNat.mul (by positivity) (by positivity),
      padicValNat.mul (by positivity) (by positivity),
      padicValNat.mul (by positivity) (by positivity),
      padicValNat.mul (by positivity : p^e ≠ 0) (by positivity : e+1 ≠ 0),
      padicValNat.mul (by positivity : q^f ≠ 0) (by positivity : f+1 ≠ 0),
      show padicValNat 2 D=k+1 by rw [hD]; exact padicValNat.prime_pow (k+1)]
    unfold T
    omega
  constructor
  · by_contra! h
    have := val_add_of_lt ba bb (by omega)
    omega
  · intro l
    have := val_left_of_sum_gt ba bb (by omega)
    omega

def firstF (p : ℕ) := if p%4=1 then 2 else if p%8=3 then 6 else 14
def stepF (p : ℕ) := if p%4=1 then 8 else 16

lemma residues {p f : ℕ} (op : Odd p)
    (lo : 2 + min 2 (padicValNat 2 (p+1)-1) ≤ padicValNat 2 (f+2))
    (eq : padicValNat 2 (p+1)-1 < 2 →
      padicValNat 2 (f+2) = 2+(padicValNat 2 (p+1)-1)) :
    f%stepF p=firstF p := by
  have pm := Nat.odd_iff.mp op
  have ph : 0 < p+1 := by omega
  have fh : 0 < f+2 := by omega
  have valP (n : ℕ) : 2^n ∣ p+1 ↔ n ≤ padicValNat 2 (p+1) :=
    padicValNat_dvd_iff_le ph.ne'
  have valF (n : ℕ) : 2^n ∣ f+2 ↔ n ≤ padicValNat 2 (f+2) :=
    padicValNat_dvd_iff_le fh.ne'
  have a := valP 1
  have b := valP 2
  have c := valP 3
  have d := valF 2
  have e := valF 3
  have g := valF 4
  norm_num at a b c d e g
  unfold stepF firstF
  split_ifs <;> omega

lemma parity_cases {D k p q e f : ℕ} (hD : D=2^(k+1)) (hk : 0 < k)
    (op : Odd p) (oq : Odd q)
    (bal : D*(k+1)*(p^e*(e+1))*(q^f*(f+1)) =
      (D*k+1)*(∑ j ∈ range (e+1),p^j*(j+1))*(∑ j ∈ range (f+1),q^j*(j+1)) +
      (D-1)*(∑ j ∈ range (e+1),p^j)*(∑ j ∈ range (f+1),q^j)) (ev : Even ((e+1)*(f+1))) :
    e%2=1 ∧ f%stepF p=firstF p ∨ e%4=2 ∧ f%2=1 := by
  have h := low_bits hD hk op oq bal
  dsimp only at h
  by_cases he : Odd e
  · have m := Nat.odd_iff.mp he
    have pe := val_odd (by omega : (e+2)%2=1)
    have df : ¬ Odd f := by
      intro hf
      have fm := Nat.odd_iff.mp hf
      have pf := val_odd (by omega : (f+2)%2=1)
      omega
    rw [if_pos he,if_neg df,add_zero,pe,zero_add] at h
    exact Or.inl ⟨m,residues op h.1 h.2⟩
  · rw [Nat.even_mul] at ev
    have me : e%2 ≠ 1 := fun r => he (Nat.odd_iff.mpr r)
    have mf : f%2=1 := by
      simp only [Nat.even_iff] at ev
      omega
    have pf := val_odd (by omega : (f+2)%2=1)
    have dd := (padicValNat_dvd_iff_le (by omega : e+2≠0)).mpr
      (show 2 ≤ padicValNat 2 (e+2) by omega)
    norm_num at dd
    exact Or.inr ⟨by omega,mf⟩

lemma square_stride {D k p q e f : ℕ} (hD : D=2^(k+1)) (hk : 0 < k)
    (op : Odd p) (oq : Odd q)
    (bal : D*(k+1)*(p^e*(e+1))*(q^f*(f+1)) =
      (D*k+1)*(∑ j ∈ range (e+1),p^j*(j+1))*(∑ j ∈ range (f+1),q^j*(j+1)) +
      (D-1)*(∑ j ∈ range (e+1),p^j)*(∑ j ∈ range (f+1),q^j))
    (ev : ¬ Even ((e+1)*(f+1))) : e%4 = 0 ∧ f%4 = 0 := by
  have h := low_bits hD hk op oq bal
  have ee : ¬ Odd e := fun h => ev (Even.mul_right (by
    simp only [Nat.even_iff]
    have := Nat.odd_iff.mp h
    omega) _)
  have ef : ¬ Odd f := fun h => ev (Even.mul_left (by
    simp only [Nat.even_iff]
    have := Nat.odd_iff.mp h
    omega) _)
  simp only [if_neg ee,if_neg ef,zero_add] at h
  have z := h.2 (by decide)
  have e0 : e%2≠1 := fun h => ee (Nat.odd_iff.mpr h)
  have f0 : f%2≠1 := fun h => ef (Nat.odd_iff.mpr h)
  have ve (j : ℕ) : 2^j ∣ e+2 ↔ j ≤ padicValNat 2 (e+2) :=
    padicValNat_dvd_iff_le (by omega)
  have vf (j : ℕ) : 2^j ∣ f+2 ↔ j ≤ padicValNat 2 (f+2) :=
    padicValNat_dvd_iff_le (by omega)
  have a := ve 1
  have b := ve 2
  have c := vf 1
  have d := vf 2
  norm_num at a b c d
  omega

lemma simple_aux {p s : ℕ} (ps : p=s+1) (e : ℕ) :
    s*(∑ i ∈ range (e+1),p^i*(i+1)) + (∑ i ∈ range (e+1),p^i) =
      (e+1)*p*p^e := by
  subst p
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ _ (e+1),sum_range_succ _ (e+1),pow_succ (s+1) e]
    linarith only [ih]

lemma simple_bounds {p s e F S X : ℕ} (ps : p=s+1) (hs : 2 ≤ s)
    (fx : F=∑ i ∈ range (e+1),p^i*(i+1)) (sx : S=∑ i ∈ range (e+1),p^i)
    (hx : X=p^e) :
    X ≤ S ∧ 2*S ≤ 3*X ∧ 2*F ≤ 3*(e+1)*X ∧
    s*F+S=(e+1)*p*X ∧ (e+1)*p*X+e*X ≤ p*F := by
  have lp : X ≤ S := by rw [sx,hx,sum_range_succ]; omega
  have fs : s*F+S=(e+1)*p*X := by rw [fx,sx,hx]; exact simple_aux ps e
  have lim : s*S+1=p*X := by
    rw [sx,hx,← pow_succ' p e,ps]
    exact (power_sums _ _).1
  have upper : 2*S ≤ 3*X := by
    rw [ps] at lim
    linarith only [lim,Nat.mul_le_mul hs lp,Nat.mul_le_mul_right S hs,
      Nat.mul_le_mul_left (s-2) lp,congrArg (fun z => z*S) (Nat.sub_add_cancel hs),
      congrArg (fun z => z*X) (Nat.sub_add_cancel hs)]
  have w : 2*F ≤ 3*(e+1)*X := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < s by omega)
    rw [ps] at fs
    linarith only [fs,Nat.mul_le_mul_right ((e+1)*X) hs,Nat.zero_le S]
  refine ⟨lp,upper,w,fs,?_⟩
  subst F
  subst X
  cases e with
  | zero => simp
  | succ e =>
    rw [sum_range_succ _ (e+1),sum_range_succ _ e,pow_succ p e]
    linarith only [Nat.zero_le (p*(∑ i ∈ range e,p^i*(i+1)))]

lemma small_side {D k p e f F S X h : ℕ}
    (pp : 0 < p) (he : 0 < e)
    (low : (e+1)*p*X+e*X ≤ p*F)
    (hh : 0 < h) (eh : h+((f+1)*((D*k+1)*F)+(D-1)*S)=(f+1)*(D*(k+1)*(X*(e+1)))) :
    k*e < p*(e+1) ∧ k < 2*p := by
  have b : (D*k+1)*F < D*(k+1)*(X*(e+1)) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=f+1)
    linarith only [eh,hh,Nat.zero_le ((D-1)*S)]
  have le : k*e < p*(e+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=D*X)
    linarith only [Nat.mul_lt_mul_of_pos_left b pp,Nat.mul_le_mul_left (D*k) low,Nat.zero_le (p*F)]
  refine ⟨le,?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a:=e)
  linarith only [le,Nat.mul_le_mul_left p (show e+1 ≤ 2*e by omega)]

lemma quotient_le {a b c f q h : ℕ} (hh : h+((f+1)*b+c)=(f+1)*a)
    (eq : q=(f*b+c-1)/h+1) :
    q*h ≤ (f+1)*a := by
  rw [eq]
  linarith only [hh,Nat.div_mul_le_self (f*b+c-1) h,Nat.sub_le (f*b+c) 1,Nat.zero_le b]

lemma wide {D k p e f F S X h s q : ℕ} (hd : 4 ≤ D)
    (hk : k+2 ≤ D) (ps : p=s+1) (kp : k+2 ≤ p) (hf : 0 < f) (xp : 0 < X)
    (lp : X ≤ S) (upper : 2*S ≤ 3*X) (fs : s*F+S=(e+1)*p*X)
    (eh : h+((f+1)*((D*k+1)*F)+(D-1)*S)=(f+1)*(D*(k+1)*(X*(e+1))))
    (qh : q*h ≤ (f+1)*(D*(k+1)*(X*(e+1)))) :
    q ≤ 6*(k+1)*(e+1) := by
  have v : D*k+p ≤ D*s := by
    have lt := Nat.mul_le_mul_left (D-1) (show k+1 ≤ s by omega)
    have dk := congrArg (fun z => z*(k+1)) (Nat.sub_add_cancel (by omega : 1 ≤ D))
    have ds := congrArg (fun z => z*s) (Nat.sub_add_cancel (by omega : 1 ≤ D))
    linarith only [lt,dk,ds,hk,ps]
  have gap : (D*k+1)*F+(D-1)*X ≤ D*(k+1)*(X*(e+1)) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < s by omega)
    have h1 := congrArg (fun z => (D*k+1)*z) fs
    have h2 := Nat.mul_le_mul_left (e*X) v
    have h3 := Nat.mul_le_mul_left (D*k+1) lp
    have h4 := congrArg (fun z => s*X*z) (Nat.sub_add_cancel (by omega : 1 ≤ D))
    rw [ps] at h1 h2
    linarith only [h1,h2,h3,h4]
  have low : f*(D-1)*X ≤ 2*h := by
    have h1 := Nat.mul_le_mul_left (f+1) gap
    have h2 := Nat.mul_le_mul_left (D-1) upper
    have h3 := Nat.mul_le_mul_right ((D-1)*X) hf
    linarith only [eh,h1,h2,h3]
  have le : 2*(f+1)*D ≤ 6*f*(D-1) := by
    have a := Nat.mul_le_mul_left D (show f+1 ≤ 2*f by omega)
    have b := Nat.mul_le_mul_left f (show 4*D ≤ 6*(D-1) by omega)
    linarith only [a,b]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < f*(D-1)*X by
    have : 0 < D-1 := by omega
    positivity)
  linarith only [qh,Nat.mul_le_mul_left q low,Nat.mul_le_mul_right ((k+1)*(e+1)*X) le]

lemma sides {D X U V F G L K s z : ℕ} (hz : 1 ≤ z)
    (hfg : G < F) (hr : D*V + F < D*U + G)
    (eq : z+D*L+K+X*F+D*X*V = D*X*U + X*G+D*s) :
    X ≤ z+D*L+K ∧ D ≤ z+X*F+K ∧ D*X ≤ z+D*L+K+X*F := by
  have hu : V < U := by
    by_contra! h
    linarith only [hr,hfg,Nat.mul_le_mul_left D h]
  have hg := Nat.mul_le_mul_left X (show 1+G ≤ F by omega)
  have he := Nat.mul_le_mul_left (D*X) (show 1+V ≤ U by omega)
  have hx : X ≤ z+D*L+K := by
    have hh := Nat.mul_le_mul_left X (show 1+(D*V+F) ≤ D*U+G by omega)
    linarith only [eq,hh,Nat.zero_le (D*s)]
  have hd : D ≤ z+X*F+K := by
    have hh := Nat.mul_le_mul_left D (show 1+(L+X*V) ≤ X*U+s by
      by_contra! hn
      have h := Nat.mul_le_mul_left D (show X*U+s ≤ L+X*V by omega)
      linarith only [eq,h,hg,hz,Nat.zero_le K,Nat.zero_le X])
    linarith only [eq,hh,Nat.zero_le (X*G)]
  refine ⟨hx,hd,?_⟩
  linarith only [eq,he,Nat.zero_le (D*s),Nat.zero_le (X*G)]

lemma slope_sides {D k p X a b s u h : ℕ}
    (hd : 4 ≤ D) (hp : p=s+1) (hs : 2 ≤ s)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hu : a*s=u+1)
    (hh : 0 < h)
    (eq : s^2*h+D*(k*b)+(b+s)+X*(p*b*u)+D*X*(k*b*p*u+p*s) =
      D*X*((k+1)*a*b*s^2)+X*(p*s)+D*s) :
    X ≤ s^2*h+D*(k*b)+(b+s) ∧ D ≤ s^2*h+X*(p*b*u)+(b+s) ∧
    D*X ≤ s^2*h+D*(k*b)+(b+s)+X*(p*b*u) := by
  have hu' : s < u := by have := Nat.mul_le_mul_right s ha; omega
  have hg : s < b*u := by
    have := Nat.mul_le_mul_right u hb
    omega
  have fg : p*s < p*b*u := by
    rw [mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hg (by omega)
  have hr : D*(k*b*p*u+p*s)+p*b*u < D*((k+1)*a*b*s^2)+p*s := by
    by_cases hlt : k*b < s
    · exact high_slope hp hd ha hb hu hlt
    by_contra! hle
    have h1 := Nat.mul_le_mul_left X hle
    have h2 := Nat.mul_le_mul_left D (le_of_not_gt hlt)
    linarith only [eq,h1,h2,hb,hs,Nat.zero_le (s^2*h)]
  exact sides (Nat.succ_le_of_lt (by positivity)) fg hr eq

lemma large_two {D X L F Z h : ℕ} (hl : 1 ≤ L)
    (dl : 6*L*F ≤ D)
    (hd : D ≤ Z*h+X*F) (hm : D*X ≤ Z*h+D*L+X*F) :
    D*X ≤ (6*L*Z)*h := by
  by_cases hx : X ≤ 3*L
  · have a := Nat.mul_le_mul_right F hx
    have d : D ≤ 2*(Z*h) := by linarith only [a,hd,dl]
    linarith only [Nat.mul_le_mul d hx]
  have df : 3*F ≤ D := by linarith only [Nat.mul_le_mul_right F hl,dl,Nat.zero_le F]
  have z := Nat.mul_le_mul_left D (le_of_not_ge hx)
  have f := Nat.mul_le_mul_left X df
  have t := Nat.mul_le_mul_right (Z*h) hl
  linarith only [z,f,hm,t,Nat.zero_le (Z*h)]

def smallQ (k p e f : ℕ) :=
  (k+1)*(e+1)*(f+1)* (2^(k+1)*(p^2+(f+1+p)+2^(k+1)*(k*(f+1))))

def largeQ (k p e f : ℕ) :=
  (k+1)*(e+1)*(f+1)* (6*(k*(f+1))*(p^2+(f+1+p)))

def trigger (k p e f : ℕ) := 6*(k*(f+1))*(p*(f+1)*((e+1)*p))

lemma q_limits {D k p q e f h : ℕ} (hD : D=2^(k+1)) (hk : 0 < k)
    (hp : 3 ≤ p)
    (he : 0 < e) (hf : 0 < f)
    (hh : 0 < h)
    (eh : h+((f+1)*((D*k+1)*(∑ i ∈ range (e+1),p^i*(i+1)))+
      (D-1)*(∑ i ∈ range (e+1),p^i)) = (f+1)*(D*(k+1)*(p^e*(e+1))))
    (eq : q=(f*((D*k+1)*(∑ i ∈ range (e+1),p^i*(i+1)))+
      (D-1)*(∑ i ∈ range (e+1),p^i)-1)/h+1) :
    k*e < p*(e+1) ∧ k < 2*p ∧
    (k+2 ≤ p → q ≤ 6*(k+1)*(e+1)) ∧ q ≤ smallQ k p e f ∧
    (trigger k p e f ≤ D → q ≤ largeQ k p e f) := by
  obtain ⟨s,ps⟩ : ∃ s, p=s+1 := ⟨p-1,by omega⟩
  have hs : 2 ≤ s := by omega
  have ph : 0 < (e+1)*s := by positivity
  obtain ⟨u,hu⟩ : ∃ u, (e+1)*s=u+1 := ⟨(e+1)*s-1,by omega⟩
  have d : 4 ≤ D := by
    rw [hD]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k+1)
  have dk : k+2 ≤ D := by rw [hD]; exact Nat.lt_two_pow_self (n:=k+1)
  have x : 0 < p^e := by positivity
  obtain ⟨lp,upper,_,fs,low⟩ := simple_bounds (e:=e) ps hs rfl rfl rfl
  have qh := quotient_le eh eq
  obtain ⟨kl,kp⟩ := small_side (by omega : 0 < p) he low hh eh
  refine ⟨kl,kp,fun l => wide d dk ps l hf x lp upper fs eh qh,?_,?_⟩
  all_goals
    obtain ⟨ss,ff⟩ := factor_sums ps hu
    rw [pow_succ' p e] at ss ff
    have norm := normalize_gap (by omega : 1 ≤ D) ff ss eh
    obtain ⟨l1,l2,l3⟩ := slope_sides d ps hs (by omega) (by omega) hu hh norm
    have z : s^2*h+(f+1+s) ≤ (p^2+(f+1+p))*h := by
      have u1 := Nat.mul_le_mul_right h (Nat.pow_le_pow_left (show s ≤ p by omega) 2)
      have u2 := Nat.mul_le_mul (show f+1+s ≤ f+1+p by omega) hh
      linarith only [u1,u2]
  · have xbound : p^e ≤ (p^2+(f+1+p)+D*(k*(f+1)))*h := by
      linarith only [l1,z,Nat.mul_le_mul_left (D*(k*(f+1))) hh]
    unfold smallQ
    rw [← hD]
    apply Nat.le_of_mul_le_mul_right _ hh
    linarith only [qh,Nat.mul_le_mul_left ((k+1)*(e+1)*(f+1)*D) xbound]
  · intro test
    have ut : u ≤ (e+1)*p := by have := Nat.mul_le_mul_left (e+1) (show s ≤ p by omega); omega
    have dl := (Nat.mul_le_mul_left (6*(k*(f+1)))
      (Nat.mul_le_mul_left (p*(f+1)) ut)).trans test
    have prod := large_two (Nat.mul_pos hk (Nat.succ_pos f)) dl
      (Z:=p^2+(f+1+p)) (X:=p^e) (h:=h) (by linarith only [z,l2]) (by linarith only [z,l3])
    unfold largeQ
    apply Nat.le_of_mul_le_mul_right _ hh
    linarith only [qh,Nat.mul_le_mul_left ((k+1)*(e+1)*(f+1)) prod]

def weightedN (p e : ℕ) : ℕ :=
  (p^(e+1)*((e+1)*(p-1)-1)+1)/((p-1)*(p-1))
def simpleN (p e : ℕ) : ℕ := (p^(e+1)-1)/(p-1)
def exclude (a b c p f : ℕ) : Bool :=
  let h := (f+1)*a-((f+1)*b+c)
  let q := (f*b+c-1)/h+1
  h == 0 || Nat.ble q p || (b+c)%q != 0 ||
    a*(q^f*(f+1)) != b*weightedN q f + c*simpleN q f
def probe (p k e f : ℕ) : Bool :=
  let D := 2^(k+1)
  let a := D*(k+1)*(p^e*(e+1))
  let b := (D*k+1)*weightedN p e
  let c := (D-1)*simpleN p e
  exclude a b c p f

lemma closed_sums {p e : ℕ} (hp : 3 ≤ p) :
    weightedN p e=(∑ i ∈ range (e+1),p^i*(i+1)) ∧
    simpleN p e=(∑ i ∈ range (e+1),p^i) := by
  have ps : p=p-1+1 := by omega
  have s : 0 < p-1 := by omega
  have u : (e+1)*(p-1)=((e+1)*(p-1)-1)+1 := by
    have : 0 < (e+1)*(p-1) := by positivity
    omega
  obtain ⟨sg,fg⟩ := factor_sums ps u
  unfold weightedN simpleN
  rw [← fg,← sg,Nat.add_sub_cancel]
  rw [pow_two]
  exact ⟨Nat.mul_div_cancel_left _ (by positivity),
    Nat.mul_div_cancel_left _ s⟩

lemma result_mod {a b c q f : ℕ} (hf : 0 < f)
    (eq : a*(q^f*(f+1))=b*(∑ i ∈ range (f+1),q^i*(i+1))+c*(∑ i ∈ range (f+1),q^i)) :
    q ∣ b+c := by
  have dl : q ∣ a*(q^f*(f+1)) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ hf.ne') _) _
  rw [eq,sum_range_succ',sum_range_succ' (fun i => q^i)] at dl
  simp only [pow_zero,zero_add,mul_one] at dl
  have d1 : q ∣ ∑ i ∈ range f,q^(i+1)*(i+1+1) :=
    dvd_sum fun i _ => dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have d2 : q ∣ ∑ i ∈ range f,q^(i+1) :=
    dvd_sum fun i _ => dvd_pow_self _ (by omega)
  rw [mul_add,mul_add c,mul_one,mul_one,add_add_add_comm] at dl
  exact (Nat.dvd_add_right (dvd_add (dvd_mul_of_dvd_right d1 b) (dvd_mul_of_dvd_right d2 c))).mp dl

lemma probe_false {D k p q e f h : ℕ} (hD : D=2^(k+1))
    (hp : 3 ≤ p) (ne : p < q)
    (hf : 0 < f)
    (hh : 0 < h)
    (eq : q=(f*((D*k+1)*(∑ i ∈ range (e+1),p^i*(i+1)))+
      (D-1)*(∑ i ∈ range (e+1),p^i)-1)/h+1)
    (eh : h=(f+1)*(D*(k+1)*(p^e*(e+1)))-((f+1)*((D*k+1)*(∑ i ∈ range (e+1),p^i*(i+1)))+
      (D-1)*(∑ i ∈ range (e+1),p^i)))
    (bal : D*(k+1)*(p^e*(e+1))*(q^f*(f+1)) =
      (D*k+1)*(∑ j ∈ range (e+1),p^j*(j+1))*(∑ j ∈ range (f+1),q^j*(j+1)) +
      (D-1)*(∑ j ∈ range (e+1),p^j)*(∑ j ∈ range (f+1),q^j)) : probe p k e f=false := by
  have dvd := result_mod hf bal
  obtain ⟨wp,sp⟩ := closed_sums (e:=e) hp
  obtain ⟨wq,sq⟩ := closed_sums (e:=f) (show 3 ≤ q by omega)
  unfold probe exclude
  dsimp only
  rw [← hD,wp,sp,← eh,← eq,wq,sq,bal,Nat.mod_eq_zero_of_dvd dvd]
  have lt : Nat.ble q p = false := by
    cases hq : Nat.ble q p with
    | false => rfl
    | true => exact (ne.not_ge (Nat.ble_eq.mp hq)).elim
  simp [lt,hh.ne']

def Control (D X Y T : ℕ) : Prop :=
  D ≤ T^4 ∧ X ≤ T^4 ∧ Y ≤ T^4 ∧ X ≤ (T*D)^2 ∧ Y ≤ (T*D)^2 ∧
  (D ≤ T^2 ∨ X ≤ T^2 ∧ Y ≤ T^2) ∧ (D ≤ T ∨ X ≤ T ∨ Y ≤ T)

lemma increase {D X Y T N : ℕ} (h : Control D X Y T) (ht : T ≤ N) : Control D X Y N := by
  have h4 := Nat.pow_le_pow_left ht 4
  have h2 := Nat.pow_le_pow_left ht 2
  have hd := Nat.pow_le_pow_left (Nat.mul_le_mul_right D ht) 2
  unfold Control at h ⊢
  omega

def weight (k p e f : ℕ) := 14*k*p^2*(e+1)*(f+1)

lemma control_power {D k p q e f : ℕ}
    (hD : D=2^(k+1))
    (hp : 3 ≤ p) (pp : p.Prime) (qq : q.Prime) (ne : p < q)
    (hk : 0 < k) (he : 0 < e) (hf : 0 < f)
    (bal : D*(k+1)*(p^e*(e+1))*(q^f*(f+1)) =
      (D*k+1)*(∑ j ∈ range (e+1),p^j*(j+1))*(∑ j ∈ range (f+1),q^j*(j+1)) +
      (D-1)*(∑ j ∈ range (e+1),p^j)*(∑ j ∈ range (f+1),q^j)) :
    Control D (p^(e+1)) (q^(f+1)) (weight k p e f*q^2) := by
  obtain ⟨s,ps⟩ : ∃ s, p=s+1 := ⟨p-1,by omega⟩
  obtain ⟨t,qt⟩ : ∃ t, q=t+1 := ⟨q-1,by omega⟩
  have hs : 2 ≤ s := by omega
  have ht : 2 ≤ t := by omega
  have ae : 0 < (e+1)*s := by positivity
  have af : 0 < (f+1)*t := by positivity
  obtain ⟨u,hu⟩ : ∃ u, (e+1)*s=u+1 := ⟨(e+1)*s-1,by omega⟩
  obtain ⟨v,hv⟩ : ∃ v, (f+1)*t=v+1 := ⟨(f+1)*t-1,by omega⟩
  have eq := clear_powers rfl rfl ps qt hu hv bal
  have arr := power_height hD rfl rfl pp qq ne ps qt hs ht hu hv hk he hf rfl eq
  have pos : 1 ≤ 14*(p*q)*k*u*v := by
    have := Nat.mul_le_mul_right s he
    have := Nat.mul_le_mul_right t hf
    have um : 0 < u := by linarith
    have vm : 0 < v := by linarith
    have qp := qq.pos
    have pp' := pp.pos
    exact Nat.succ_le_of_lt (by positivity)
  have d : 1 ≤ D := by rw [hD]; exact Nat.one_le_pow _ _ (by decide)
  have h := arrangement_bounds d pos arr
  apply increase (T:=14*(p*q)*k*u*v) h
  have up : u ≤ (e+1)*p := by
    have := Nat.mul_le_mul_left (e+1) (show s ≤ p by omega)
    omega
  have vq : v ≤ (f+1)*q := by
    have := Nat.mul_le_mul_left (f+1) (show t ≤ q by omega)
    omega
  unfold weight
  linarith only [Nat.mul_le_mul_left (14*(p*q)*k) (Nat.mul_le_mul up vq)]

structure Candidate (k p e f q : ℕ) : Prop where
  hk : 1 ≤ k
  hp : 3 ≤ p
  he : 1 ≤ e
  hf : 1 ≤ f
  pp : p.Prime
  pk : p ≤ 3*(k+1)
  pq : p < q
  max : k ≤ 2390 ∧ e ≤ 2390 ∧ f ≤ 2390
  ke : k*e < p*(e+1)
  kp : k < 2*p
  wide : k+2 ≤ p → q ≤ 6*(k+1)*(e+1)
  small : q ≤ smallQ k p e f
  large : trigger k p e f ≤ 2^(k+1) → q ≤ largeQ k p e f
  rank : Control (2^(k+1)) (p^(e+1)) (q^(f+1)) (weight k p e f*q^2)
  par : (e%4=0 ∧ f%4=0) ∨ e%2=1 ∧ f%stepF p=firstF p ∨ e%4=2 ∧ f%2=1
  fail : probe p k e f=false

lemma candidate {k p q e f h : ℕ} (hk : 0 < k)
    (hp : 3 ≤ p) (hpp : p ≤ 3*(k+1)) (pp : p.Prime) (qq : q.Prime) (ne : p < q)
    (he : 0 < e) (hf : 0 < f)
    (hh : 0 < h)
    (eh : h+((f+1)*((2^(k+1)*k+1)*(∑ i ∈ range (e+1),p^i*(i+1)))+
      (2^(k+1)-1)*(∑ i ∈ range (e+1),p^i)) = (f+1)*(2^(k+1)*(k+1)*(p^e*(e+1))))
    (eq : q=(f*((2^(k+1)*k+1)*(∑ i ∈ range (e+1),p^i*(i+1)))+
      (2^(k+1)-1)*(∑ i ∈ range (e+1),p^i)-1)/h+1)
    (bal : 2^(k+1)*(k+1)*(p^e*(e+1))*(q^f*(f+1)) =
      (2^(k+1)*k+1)*(∑ j ∈ range (e+1),p^j*(j+1))*(∑ j ∈ range (f+1),q^j*(j+1)) +
      (2^(k+1)-1)*(∑ j ∈ range (e+1),p^j)*(∑ j ∈ range (f+1),q^j))
    : Candidate k p e f q := by
  have lim := finite_height rfl hk hp hpp pp qq ne he hf hh eh eq bal
  obtain ⟨ke,kp,far,sm,bg⟩ := q_limits rfl hk hp he hf hh eh eq
  have h := control_power rfl hp pp qq ne hk he hf bal
  have par : (e%4=0 ∧ f%4=0) ∨ e%2=1 ∧ f%stepF p=firstF p ∨ e%4=2 ∧ f%2=1 := by
    by_cases ev : Even ((e+1)*(f+1))
    · exact Or.inr (parity_cases rfl hk (pp.odd_of_ne_two (by omega)) (qq.odd_of_ne_two (by omega)) bal ev)
    exact Or.inl (square_stride rfl hk (pp.odd_of_ne_two (by omega)) (qq.odd_of_ne_two (by omega)) bal ev)
  have fail := probe_false rfl hp ne hf hh eq (by omega) bal
  exact ⟨hk,hp,he,hf,pp,hpp,ne,lim,ke,kp,far,sm,bg,h,par,fail⟩

def lowP (w : Bool) (a : ℕ) := if w then a+2 else max 3 (a/2+1)
def highP (w : Bool) (b : ℕ) := if w then 3*(b+1) else b+1
def window (w : Bool) (a b k p : ℕ) : Prop :=
  a ≤ k ∧ k ≤ b ∧ (if w then k+2 ≤ p else p ≤ k+1)

def highQ (w : Bool) (a b E F : ℕ) :=
  if w then 6*(b+1)*(E+1)
  else if trigger b (b+1) E F ≤ 2^(a+1) then largeQ b (b+1) E F else smallQ b (b+1) E F

lemma in_box {w : Bool} {a b k p e f q E F : ℕ} (h : Candidate k p e f q)
    (win : window w a b k p) (le : e ≤ E) (lf : f ≤ F) :
    lowP w a ≤ p ∧ p ≤ highP w b ∧ q ≤ highQ w a b E F := by
  obtain ⟨ka,kb,hp⟩ := win
  have kp := h.kp
  have pl := h.hp
  have pr := h.pk
  cases w with
  | true =>
    simp only [lowP,highP,highQ,if_true] at hp ⊢
    refine ⟨by omega,by omega,(h.wide hp).trans ?_⟩
    gcongr
  | false =>
    simp only [lowP,highP,highQ,Bool.false_eq_true,if_false] at hp ⊢
    have pb : p ≤ b+1 := by omega
    refine ⟨by omega,pb,?_⟩
    split
    next ht =>
      have test : trigger k p e f ≤ 2^(k+1) := by
        have h1 : trigger k p e f ≤ trigger b (b+1) E F := by unfold trigger; gcongr
        exact h1.trans (ht.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      apply (h.large test).trans
      unfold largeQ
      gcongr
    next =>
      apply h.small.trans
      unfold smallQ
      gcongr <;> omega

lemma scale_down {l q W b r : ℕ} (hl : l ≤ q) (ll : 0 < l)
    (hw : 1 ≤ W) (h : q^b ≤ W*q^r) :
    l^b ≤ W*l^r := by
  have hq : 0 < q := by omega
  by_cases hb : r ≤ b
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hb
    rw [add_comm,pow_add] at h ⊢
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left hl m).trans
      (Nat.le_of_mul_le_mul_right h (by positivity)))
  have hx := Nat.pow_le_pow_right (by omega : 0 < l) (le_of_not_ge hb)
  simpa using Nat.mul_le_mul hw hx

lemma scale_weight {l q W b r M : ℕ} (hl : l ≤ q) (ll : 0 < l)
    (hw : 1 ≤ W) (hm : 1 ≤ M)
    (h : q^b ≤ (W*q^2)^r*M) :
    l^b ≤ (W*l^2)^r*M := by
  have v (z : ℕ) : (W*z^2)^r*M=W^r*M*z^(2*r) := by
    rw [mul_pow,pow_mul,mul_right_comm]
  rw [v] at h ⊢
  exact scale_down hl ll (Nat.mul_le_mul (Nat.one_le_pow _ _ hw) hm) h

def ceiling (a b T V : ℕ) :=
  if T^2 < 2^(a+1) then V^2 else min (V^4) ((V*2^(b+1))^2)

lemma floor_facts {L l D X q b W T U : ℕ}
    (hD : 1 ≤ D) (hL : 2^(L+1) ≤ D) (hU : D ≤ 2^(U+1))
    (hl : l ≤ q) (ll : 0 < l) (hw : 1 ≤ W) (ht : W*q^2 ≤ T)
    (h : Control D X (q^b) (W*q^2)) :
    D ≤ T^4 ∧ X ≤ ceiling L U T T ∧ l^b ≤ ceiling L U T (W*l^2) ∧
    (2^(L+1) ≤ T ∨ X ≤ T ∨ l^b ≤ W*l^2) := by
  obtain ⟨d,x,y,xx,yy,small,tiny⟩ := h
  have scale : ∀ {i : ℕ}, q^b ≤ (W*q^2)^i → l^b ≤ (W*l^2)^i := by
    intro i hi
    have := scale_weight (b:=b) (r:=i) hl ll hw (M:=1) le_rfl (by simpa using hi)
    simpa using this
  have last : 2^(L+1) ≤ T ∨ X ≤ T ∨ l^b ≤ W*l^2 := by
    rcases tiny with a|a|a
    · exact Or.inl (hL.trans (a.trans ht))
    · exact Or.inr (Or.inl (a.trans ht))
    · exact Or.inr (Or.inr (scale_down hl ll hw a))
  have dd := d.trans (Nat.pow_le_pow_left ht 4)
  unfold ceiling
  split
  next l0 =>
    have hlt : (W*q^2)^2 < D := (Nat.pow_le_pow_left ht 2).trans_lt (l0.trans_le hL)
    obtain ⟨u,v⟩ := small.resolve_left hlt.not_ge
    exact ⟨dd,u.trans (Nat.pow_le_pow_left ht 2),scale v,last⟩
  next =>
    have x1 := xx.trans (Nat.pow_le_pow_left (Nat.mul_le_mul ht hU) 2)
    rw [mul_pow] at yy
    have y1 := scale_weight hl ll hw (Nat.one_le_pow 2 D hD) yy
    refine ⟨dd,le_min (x.trans (Nat.pow_le_pow_left ht 4)) x1,le_min (scale y) ?_,last⟩
    rw [mul_pow]
    exact y1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hU 2))

def capW (w : Bool) (b E F : ℕ) := weight b (highP w b) E F
def capT (w : Bool) (a b E F : ℕ) := capW w b E F * highQ w a b E F ^2
def capV (w : Bool) (a b E F : ℕ) := capW w b E F * (lowP w a + 1)^2

lemma numeric {w : Bool} {a b k p e f q E F : ℕ} (h : Candidate k p e f q)
    (win : window w a b k p) (le : e ≤ E) (lf : f ≤ F) :
    let T := capT w a b E F
    let V := capV w a b E F
    let l := lowP w a
    2^(k+1) ≤ T^4 ∧ l^(e+1) ≤ ceiling a b T T ∧ (l+1)^(f+1) ≤ ceiling a b T V ∧
    (2^(a+1) ≤ T ∨ l^(e+1) ≤ T ∨ (l+1)^(f+1) ≤ V) := by
  obtain ⟨pl,pu,qu⟩ := in_box h win le lf
  have kb := win.2.1
  have wle : weight k p e f ≤ capW w b E F := by
    unfold capW weight
    gcongr
  have wp : 1 ≤ capW w b E F := by
    apply le_trans _ wle
    have := h.hk
    have := h.hp
    unfold weight
    exact Nat.succ_le_of_lt (by positivity)
  have st := increase h.rank (Nat.mul_le_mul_right (q^2) wle)
  have bound : capW w b E F*q^2 ≤ capT w a b E F :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left qu 2)
  have pow := Nat.pow_le_pow_left pl (e+1)
  have ll : lowP w a + 1 ≤ q := by have := h.pq; omega
  have ka := win.1
  have d : 1 ≤ 2^(k+1) := Nat.one_le_pow _ _ (by decide)
  obtain ⟨hd,hx,hy,hu⟩ := floor_facts d
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ ka))
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ kb)) ll (by omega) wp bound st
  refine ⟨hd,pow.trans hx,hy,?_⟩
  rcases hu with g|g|g
  · exact Or.inl g
  · exact Or.inr (Or.inl (pow.trans g))
  · exact Or.inr (Or.inr g)

def tighter (w : Bool) (a b E F c G H : ℕ) : Bool :=
  let T := capT w a b E F
  let V := capV w a b E F
  let l := lowP w a
  (decide (b ≤ c) || decide (T^4 < 2^(c+2))) &&
  (decide (E ≤ G) || decide (ceiling a b T T < l^(G+2))) &&
  (decide (F ≤ H) || decide (ceiling a b T V < (l+1)^(H+2)))

lemma low_pos (w : Bool) (a : ℕ) : 1 ≤ lowP w a := by
  unfold lowP; split <;> omega

lemma pow_cut {x u z B : ℕ} (hx : 1 ≤ x) (h : x^(u+1) ≤ B) (lt : B < x^(z+2)) :
    u ≤ z := by
  by_contra! hz
  have := Nat.pow_le_pow_right hx (show z+2 ≤ u+1 by omega)
  omega

lemma refine_box {w : Bool} {a b k p e f q E F c G H : ℕ} (h : Candidate k p e f q)
    (win : window w a b k p) (le : e ≤ E) (lf : f ≤ F)
    (cert : tighter w a b E F c G H=true) :
    k ≤ c ∧ e ≤ G ∧ f ≤ H := by
  obtain ⟨hd,hx,hy,_⟩ := numeric h win le lf
  simp only [tighter,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at cert
  obtain ⟨⟨d,x⟩,y⟩ := cert
  exact ⟨d.elim (fun t => win.2.1.trans t) (pow_cut (by decide) hd),
    x.elim (fun t => le.trans t) (pow_cut (low_pos w a) hx),
    y.elim (fun t => lf.trans t) (pow_cut (by omega) hy)⟩

abbrev Advice := List (ℕ × ℕ × ℕ)

def chain (w : Bool) (a b E F c G H : ℕ) : Advice → Bool
  | [] => tighter w a b E F c G H
  | (r,x,y)::tail => tighter w a b E F r x y && chain w a r x y c G H tail

lemma chain_sound {w : Bool} {a b k p e f q E F c G H : ℕ} (h : Candidate k p e f q)
    (win : window w a b k p) (le : e ≤ E) (lf : f ≤ F)
    {r : Advice} (cert : chain w a b E F c G H r=true) :
    k ≤ c ∧ e ≤ G ∧ f ≤ H := by
  induction r generalizing b E F with
  | nil => exact refine_box h win le lf cert
  | cons s tail ih =>
    obtain ⟨b',x,y⟩ := s
    rw [chain,Bool.and_eq_true] at cert
    obtain ⟨kc,eg,fh⟩ := refine_box h win le lf cert.1
    exact ih ⟨win.1,kc,win.2.2⟩ eg fh cert.2

def divides_box (w : Bool) (a b E F G H : ℕ) : Bool :=
  let T := capT w a b E F
  let V := capV w a b E F
  let l := lowP w a
  decide (E ≤ G) || decide (F ≤ H) ||
  (decide (T < 2^(a+1)) && decide (T < l^(G+2)) && decide (V < (l+1)^(H+2)))

lemma split_sound {w : Bool} {a b k p e f q E F G H : ℕ} (h : Candidate k p e f q)
    (win : window w a b k p) (le : e ≤ E) (lf : f ≤ F)
    (cert : divides_box w a b E F G H=true) :
    e ≤ G ∨ f ≤ H := by
  obtain ⟨_,_,_,last⟩ := numeric h win le lf
  simp only [divides_box,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at cert
  rcases cert with (l|l)|⟨⟨d,x⟩,y⟩
  · exact Or.inl (le.trans l)
  · exact Or.inr (lf.trans l)
  rcases last with a0|b0|c0
  · exact (d.not_ge a0).elim
  · exact Or.inl (pow_cut (low_pos w a) b0 x)
  · exact Or.inr (pow_cut (by omega) c0 y)

def progression (n d m : ℕ) := List.range' n ((m+d-n)/d) d

def startK (w : Bool) (a p : ℕ) :=
  max a (if w then (p-1)/3 else p-1)
def stopK (w : Bool) (b p e : ℕ) :=
  min b (if w then p-2 else p+(p-1)/e)

def row (w : Bool) (a b F G H p e n d : ℕ) : Bool :=
  let fs := progression n d (if Nat.ble e G then F else H)
  let k₀ := startK w a p
  let k₁ := stopK w b p e
  (List.range' k₀ (k₁+1-k₀)).all fun k => fs.all (probe p k e)

def grid (w : Bool) (a b E F G H p : ℕ) : Bool :=
  ((progression 4 4 E).all fun e => row w a b F G H p e 4 4) &&
  (((progression 1 2 E).all fun e => row w a b F G H p e (firstF p) (stepF p)) &&
   ((progression 2 4 E).all fun e => row w a b F G H p e 1 2))

def trial (p : ℕ) : Bool :=
  (List.range' 2 28).all fun j => Nat.ble p j || p%j != 0

def piece (w : Bool) (a b E F G H lo hi : ℕ) : Bool :=
  (List.range' lo (hi+1-lo)).all fun p => !trial p || grid w a b E F G H p

lemma progress_mem {d i m n : ℕ} (hd : 0 < d) (hi : i ≤ m) (hr : i%d=n) :
    i ∈ progression n d m := by
  apply List.mem_range'.mpr
  have he : i=n+d*(i/d) := by rw [← hr,Nat.mod_add_div]
  refine ⟨i/d,?_,he⟩
  apply (Nat.lt_div_iff_mul_lt hd).mpr
  rw [mul_comm]
  omega

lemma four_mem {i m : ℕ} (hi : 0 < i) (hm : i ≤ m) (hr : i%4=0) :
    i ∈ progression 4 4 m := by
  exact List.mem_range'.mpr ⟨i/4-1,by omega,by omega⟩

lemma starts {w : Bool} {a b k p e f q : ℕ} (h : Candidate k p e f q)
    (win : window w a b k p) :
    startK w a p ≤ k ∧ k ≤ stopK w b p e := by
  obtain ⟨lo,hi,side⟩ := win
  have pk := h.pk
  have hp := h.hp
  have ke := h.ke
  have he := h.he
  cases w with
  | true =>
    simp only [startK,stopK,if_true] at side ⊢
    omega
  | false =>
    simp only [startK,stopK,Bool.false_eq_true,if_false] at side ⊢
    have d : k ≤ p+(p-1)/e := by
      by_cases h0 : k ≤ p
      · exact h0.trans (Nat.le_add_right _ _)
      obtain ⟨j,rfl⟩ : ∃ j, k=p+j := ⟨k-p,by omega⟩
      have hh : j*e ≤ p-1 := by linarith only [ke,Nat.sub_add_cancel (by omega : 1 ≤ p)]
      have := (Nat.le_div_iff_mul_le he).mpr hh
      omega
    omega

lemma row_false {w : Bool} {a b k p e f q F G H n d : ℕ} (h : Candidate k p e f q)
    (win : window w a b k p) (lf : f ≤ F) (alt : e ≤ G ∨ f ≤ H)
    (prog : ∀ m : ℕ, f ≤ m → f ∈ progression n d m) : row w a b F G H p e n d=false := by
  obtain ⟨l,r⟩ := starts h win
  have m : k ∈ List.range' (startK w a p) (stopK w b p e+1-startK w a p) :=
    List.mem_range'.mpr ⟨k-startK w a p,by omega,by omega⟩
  have bnd : f ≤ (if Nat.ble e G then F else H) := by
    split
    · exact lf
    next t =>
      have : ¬ e ≤ G := fun z => t (Nat.ble_eq.mpr z)
      omega
  have mf := prog _ bnd
  apply Bool.eq_false_iff.mpr
  intro valid
  have yes := List.all_eq_true.mp (List.all_eq_true.mp valid k m) f mf
  exact Bool.false_ne_true (h.fail.symm.trans yes)

lemma trial_true {p : ℕ} (hp : p.Prime) : trial p=true := by
  apply List.all_eq_true.mpr
  intro j hj
  obtain ⟨r,hr,rfl⟩ := List.mem_range'.mp hj
  rw [Bool.or_eq_true,Nat.ble_eq,bne_iff_ne]
  by_cases h : p ≤ 2+1*r
  · exact Or.inl h
  · refine Or.inr fun e => ?_
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_iff_mod_eq_zero.mpr e) with hh|hh <;> omega

def Clear (w : Bool) (a b E F G H lo hi : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → lo ≤ p → p ≤ hi → grid w a b E F G H p=true

lemma scanned {w : Bool} {a b E F G H lo hi : ℕ}
    (pass : piece w a b E F G H lo hi=true) : Clear w a b E F G H lo hi := by
  intro p hp lp up
  have pm : p ∈ List.range' lo (hi+1-lo) := List.mem_range'.mpr ⟨p-lo,by omega,by omega⟩
  have ok := List.all_eq_true.mp pass p pm
  simpa only [trial_true hp,Bool.not_true,Bool.false_or] using ok

lemma combine {w : Bool} {a b E F G H lo mid hi : ℕ}
    (left : Clear w a b E F G H lo mid) (right : Clear w a b E F G H (mid+1) hi) :
    Clear w a b E F G H lo hi := by
  intro p hp lp up
  by_cases h : p ≤ mid
  · exact left p hp lp h
  · exact right p hp (by omega) up

lemma eliminate {w : Bool} {a b k p e f q E F G H : ℕ} (h : Candidate k p e f q)
    (win : window w a b k p) (le : e ≤ E) (lf : f ≤ F)
    (alt : e ≤ G ∨ f ≤ H)
    (cleared : Clear w a b E F G H (lowP w a) (highP w b)) : False := by
  obtain ⟨lo,hi,_⟩ := in_box h win le lf
  have test := cleared p h.pp lo hi
  simp only [grid,Bool.and_eq_true] at test
  rcases h.par with ⟨m,n⟩|⟨m,n⟩|⟨m,n⟩
  · have r := row_false (n:=4) (d:=4) h win lf alt (fun _ hl => four_mem h.hf hl n)
    exact Bool.false_ne_true (r.symm.trans (List.all_eq_true.mp test.1 e
      (four_mem h.he le m)))
  · have st : 0 < stepF p := by unfold stepF; split <;> decide
    have r := row_false (n:=firstF p) (d:=stepF p) h win lf alt (fun _ hl => progress_mem st hl n)
    exact Bool.false_ne_true (r.symm.trans (List.all_eq_true.mp test.2.1 e
      (progress_mem (by decide) le m)))
  · have r := row_false (n:=1) (d:=2) h win lf alt (fun _ hl => progress_mem (by decide) hl n)
    exact Bool.false_ne_true (r.symm.trans (List.all_eq_true.mp test.2.2 e
      (progress_mem (by decide) le m)))

def Excluded (w : Bool) (a b : ℕ) : Prop :=
  ∀ ⦃k p e f q : ℕ⦄, Candidate k p e f q → window w a b k p → False

lemma verify_range {w : Bool} {a b c E F G H : ℕ} {path : Advice}
    (cut : chain w a b 2390 2390 c E F path=true)
    (sep : divides_box w a c E F G H=true)
    (cleared : Clear w a c E F G H (lowP w a) (highP w c)) : Excluded w a b := by
  intro k p e f q h win
  obtain ⟨kc,le,lf⟩ := chain_sound h win h.max.2.1 h.max.2.2 cut
  have wc : window w a c k p := ⟨win.1,kc,win.2.2⟩
  exact eliminate h wc le lf (split_sound h wc le lf sep) cleared

lemma combine_windows {w : Bool} {a b c : ℕ}
    (h1 : Excluded w a b) (h2 : Excluded w (b+1) c) : Excluded w a c := by
  intro k p e f q h win
  obtain ⟨ka,kc,x⟩ := win
  by_cases kb : k ≤ b
  · exact h1 h ⟨ka,kb,x⟩
  · exact h2 h ⟨by omega,kc,x⟩

lemma outer1Cut : chain true 1 3 2390 2390 3 60 30
    [(3,88,42),(3,62,31)]=true := by decide +kernel
lemma outer1Split : divides_box true 1 3 60 30 60 30=true := by decide +kernel

lemma outer4Cut : chain true 4 7 2390 2390 7 42 27
    [(7,60,35),(7,43,27)]=true := by decide +kernel
lemma outer4Split : divides_box true 4 7 42 27 42 27=true := by decide +kernel

lemma outer8Cut : chain true 8 11 2390 2390 11 36 25
    [(11,51,33),(11,37,26)]=true := by decide +kernel
lemma outer8Split : divides_box true 8 11 36 25 36 25=true := by decide +kernel

lemma outer12Cut : chain true 12 15 2390 2390 15 34 25
    [(15,47,32),(15,35,26)]=true := by decide +kernel
lemma outer12Split : divides_box true 12 15 34 25 34 25=true := by decide +kernel

lemma outer16Cut : chain true 16 23 2390 2390 23 37 28
    [(23,48,34),(23,37,29)]=true := by decide +kernel
lemma outer16Split : divides_box true 16 23 37 28 37 28=true := by decide +kernel

lemma outer24Cut : chain true 24 31 2390 2390 31 37 29
    [(31,47,35),(31,37,30)]=true := by decide +kernel
lemma outer24Split : divides_box true 24 31 37 29 37 29=true := by decide +kernel

lemma outer32Cut : chain true 32 39 2390 2390 39 38 31
    [(39,47,36)]=true := by decide +kernel
lemma outer32Split : divides_box true 32 39 38 31 38 31=true := by decide +kernel

lemma outer40Cut : chain true 40 47 2390 2390 47 39 32
    [(47,48,37)]=true := by decide +kernel
lemma outer40Split : divides_box true 40 47 39 32 39 32=true := by decide +kernel

lemma outer48Cut : chain true 48 63 2390 2390 63 44 32
    [(63,52,40)]=true := by decide +kernel
lemma outer48Split : divides_box true 48 63 44 32 44 32=true := by decide +kernel

lemma outer64Cut : chain true 64 79 2390 2390 79 41 30
    [(79,54,38),(79,42,31),(79,42,30)]=true := by decide +kernel
lemma outer64Split : divides_box true 64 79 41 30 9 6=true := by decide +kernel

lemma outer80Cut : chain true 80 95 2390 2390 95 40 30
    [(95,55,37),(95,41,30)]=true := by decide +kernel
lemma outer80Split : divides_box true 80 95 40 30 9 6=true := by decide +kernel

lemma outer96Cut : chain true 96 127 2390 2390 127 40 30
    [(127,54,37),(127,41,30)]=true := by decide +kernel
lemma outer96Split : divides_box true 96 127 40 30 9 6=true := by decide +kernel

lemma outer128Cut : chain true 128 159 2390 2390 159 38 29
    [(159,52,36),(159,39,29)]=true := by decide +kernel
lemma outer128Split : divides_box true 128 159 38 29 8 6=true := by decide +kernel

lemma outer160Cut : chain true 160 191 2390 2390 191 17 13
    [(191,50,35),(191,18,14)]=true := by decide +kernel
lemma outer160Split : divides_box true 160 191 17 13 8 6=true := by decide +kernel

lemma outer192Cut : chain true 192 223 2390 2390 223 16 13
    [(223,24,16),(223,17,13)]=true := by decide +kernel
lemma outer192Split : divides_box true 192 223 16 13 7 6=true := by decide +kernel

lemma outer224Cut : chain true 224 255 2390 2390 255 16 12
    [(255,23,16),(255,16,13)]=true := by decide +kernel
lemma outer224Split : divides_box true 224 255 16 12 7 5=true := by decide +kernel

lemma outer256Cut : chain true 256 2390 2390 2390 273 16 12
    [(451,27,18),(298,17,13),(277,16,12)]=true := by decide +kernel
lemma outer256Split : divides_box true 256 273 16 12 7 5=true := by decide +kernel

lemma inner1Cut : chain false 1 3 2390 2390 3 100 27
    [(3,158,38),(3,106,28),(3,101,27)]=true := by decide +kernel
lemma inner1Split : divides_box false 1 3 100 27 100 27=true := by decide +kernel

lemma inner4Cut : chain false 4 7 2390 2390 7 139 35
    [(7,193,46),(7,143,36),(7,140,35)]=true := by decide +kernel
lemma inner4Split : divides_box false 4 7 139 35 139 35=true := by decide +kernel

lemma inner8Cut : chain false 8 11 2390 2390 11 114 32
    [(11,152,40),(11,117,33)]=true := by decide +kernel
lemma inner8Split : divides_box false 8 11 114 32 114 32=true := by decide +kernel

lemma inner12Cut : chain false 12 15 2390 2390 15 110 32
    [(15,142,39),(15,112,32)]=true := by decide +kernel
lemma inner12Split : divides_box false 12 15 110 32 110 32=true := by decide +kernel

lemma inner16Cut : chain false 16 23 2390 2390 23 126 35
    [(23,153,41),(23,128,35)]=true := by decide +kernel
lemma inner16Split : divides_box false 16 23 126 35 126 35=true := by decide +kernel

lemma inner24Cut : chain false 24 31 2390 2390 31 131 36
    [(31,154,41),(31,132,36)]=true := by decide +kernel
lemma inner24Split : divides_box false 24 31 131 36 131 36=true := by decide +kernel

lemma inner32Cut : chain false 32 39 2390 2390 39 140 37
    [(39,160,42)]=true := by decide +kernel
lemma inner32Split : divides_box false 32 39 140 37 140 37=true := by decide +kernel

lemma inner40Cut : chain false 40 47 2390 2390 47 73 35
    [(47,168,43),(47,75,36)]=true := by decide +kernel
lemma inner40Split : divides_box false 40 47 73 35 73 35=true := by decide +kernel

lemma inner48Cut : chain false 48 63 2390 2390 63 78 35
    [(63,195,44),(63,80,36)]=true := by decide +kernel
lemma inner48Split : divides_box false 48 63 78 35 78 35=true := by decide +kernel

lemma inner64Cut : chain false 64 79 2390 2390 79 79 33
    [(79,97,42),(79,80,34)]=true := by decide +kernel
lemma inner64Split : divides_box false 64 79 79 33 79 33=true := by decide +kernel

lemma inner80Cut : chain false 80 95 2390 2390 95 81 32
    [(95,98,41),(95,82,33)]=true := by decide +kernel
lemma inner80Split : divides_box false 80 95 81 32 81 32=true := by decide +kernel

lemma inner96Cut : chain false 96 127 2390 2390 127 91 32
    [(127,107,40),(127,91,33)]=true := by decide +kernel
lemma inner96Split : divides_box false 96 127 91 32 91 32=true := by decide +kernel

lemma inner128Cut : chain false 128 159 2390 2390 159 87 31
    [(159,111,38),(159,89,32),(159,88,31)]=true := by decide +kernel
lemma inner128Split : divides_box false 128 159 87 31 87 31=true := by decide +kernel

lemma inner160Cut : chain false 160 191 2390 2390 191 85 30
    [(191,114,37),(191,86,31)]=true := by decide +kernel
lemma inner160Split : divides_box false 160 191 85 30 20 6=true := by decide +kernel

lemma inner192Cut : chain false 192 223 2390 2390 223 83 30
    [(223,110,37),(223,84,30)]=true := by decide +kernel
lemma inner192Split : divides_box false 192 223 83 30 20 6=true := by decide +kernel

lemma inner224Cut : chain false 224 255 2390 2390 255 81 29
    [(255,108,36),(255,83,30)]=true := by decide +kernel
lemma inner224Split : divides_box false 224 255 81 29 19 6=true := by decide +kernel

lemma inner256Cut : chain false 256 287 2390 2390 287 80 29
    [(287,106,35),(287,81,29)]=true := by decide +kernel
lemma inner256Split : divides_box false 256 287 80 29 19 6=true := by decide +kernel

lemma inner288Cut : chain false 288 319 2390 2390 319 36 13
    [(319,105,35),(319,80,29),(319,39,14)]=true := by decide +kernel
lemma inner288Split : divides_box false 288 319 36 13 17 6=true := by decide +kernel

lemma inner320Cut : chain false 320 351 2390 2390 351 36 13
    [(351,103,35),(351,39,14)]=true := by decide +kernel
lemma inner320Split : divides_box false 320 351 36 13 17 6=true := by decide +kernel

lemma inner352Cut : chain false 352 383 2390 2390 383 35 13
    [(383,102,34),(383,38,14),(383,36,13)]=true := by decide +kernel
lemma inner352Split : divides_box false 352 383 35 13 17 6=true := by decide +kernel

lemma inner384Cut : chain false 384 415 2390 2390 415 35 13
    [(415,101,34),(415,38,13)]=true := by decide +kernel
lemma inner384Split : divides_box false 384 415 35 13 17 6=true := by decide +kernel

lemma inner416Cut : chain false 416 447 2390 2390 447 35 13
    [(447,49,16),(447,36,13)]=true := by decide +kernel
lemma inner416Split : divides_box false 416 447 35 13 17 6=true := by decide +kernel

lemma inner448Cut : chain false 448 479 2390 2390 479 35 13
    [(479,49,16)]=true := by decide +kernel
lemma inner448Split : divides_box false 448 479 35 13 17 6=true := by decide +kernel

lemma inner480Cut : chain false 480 511 2390 2390 511 35 13
    [(511,48,16)]=true := by decide +kernel
lemma inner480Split : divides_box false 480 511 35 13 17 6=true := by decide +kernel

lemma inner512Cut : chain false 512 543 2390 2390 543 34 12
    [(543,48,16),(543,35,13)]=true := by decide +kernel
lemma inner512Split : divides_box false 512 543 34 12 16 5=true := by decide +kernel

lemma inner544Cut : chain false 544 2390 2390 2390 573 34 12
    [(887,53,17),(618,37,13),(582,35,13),(577,34,12),(574,34,12)]=true := by decide +kernel
lemma inner544Split : divides_box false 544 573 34 12 16 5=true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 18000 in
lemma far_domain : Excluded true 1 2390 := by
  have outer1Range : Excluded true 1 3 := by
    have part0 : piece true 1 3 60 30 60 30 3 12=true := by decide +kernel
    exact verify_range outer1Cut outer1Split
      (scanned part0)
  have outer4Range : Excluded true 4 7 := by
    have part0 : piece true 4 7 42 27 42 27 6 24=true := by decide +kernel
    exact verify_range outer4Cut outer4Split
      (scanned part0)
  have outer8Range : Excluded true 8 11 := by
    have part0 : piece true 8 11 36 25 36 25 10 36=true := by decide +kernel
    exact verify_range outer8Cut outer8Split
      (scanned part0)
  have outer12Range : Excluded true 12 15 := by
    have part0 : piece true 12 15 34 25 34 25 14 48=true := by decide +kernel
    exact verify_range outer12Cut outer12Split
      (scanned part0)
  have outer16Range : Excluded true 16 23 := by
    have part0 : piece true 16 23 37 28 37 28 18 36=true := by decide +kernel
    have part1 : piece true 16 23 37 28 37 28 37 46=true := by decide +kernel
    have part2 : piece true 16 23 37 28 37 28 47 72=true := by decide +kernel
    exact verify_range outer16Cut outer16Split
      (combine (scanned part0) (combine (scanned part1) (scanned part2)))
  have outer24Range : Excluded true 24 31 := by
    have part0 : piece true 24 31 37 29 37 29 26 42=true := by decide +kernel
    have part1 : piece true 24 31 37 29 37 29 43 58=true := by decide +kernel
    have part2 : piece true 24 31 37 29 37 29 59 70=true := by decide +kernel
    have part3 : piece true 24 31 37 29 37 29 71 88=true := by decide +kernel
    have part4 : piece true 24 31 37 29 37 29 89 96=true := by decide +kernel
    exact verify_range outer24Cut outer24Split
      (combine (combine (scanned part0) (scanned part1)) (combine (scanned part2) (combine (scanned part3) (scanned part4))))
  have outer32Range : Excluded true 32 39 := by
    have part0 : piece true 32 39 38 31 38 31 34 46=true := by decide +kernel
    have part1 : piece true 32 39 38 31 38 31 47 60=true := by decide +kernel
    have part2 : piece true 32 39 38 31 38 31 61 72=true := by decide +kernel
    have part3 : piece true 32 39 38 31 38 31 73 88=true := by decide +kernel
    have part4 : piece true 32 39 38 31 38 31 89 100=true := by decide +kernel
    have part5 : piece true 32 39 38 31 38 31 101 112=true := by decide +kernel
    have part6 : piece true 32 39 38 31 38 31 113 120=true := by decide +kernel
    exact verify_range outer32Cut outer32Split
      (combine (combine (scanned part0) (combine (scanned part1) (scanned part2))) (combine (combine (scanned part3) (scanned part4)) (combine (scanned part5) (scanned part6))))
  have outer40Range : Excluded true 40 47 := by
    have part0 : piece true 40 47 39 32 39 32 42 60=true := by decide +kernel
    have part1 : piece true 40 47 39 32 39 32 61 72=true := by decide +kernel
    have part2 : piece true 40 47 39 32 39 32 73 88=true := by decide +kernel
    have part3 : piece true 40 47 39 32 39 32 89 100=true := by decide +kernel
    have part4 : piece true 40 47 39 32 39 32 101 108=true := by decide +kernel
    have part5 : piece true 40 47 39 32 39 32 109 130=true := by decide +kernel
    have part6 : piece true 40 47 39 32 39 32 131 144=true := by decide +kernel
    exact verify_range outer40Cut outer40Split
      (combine (combine (scanned part0) (combine (scanned part1) (scanned part2))) (combine (combine (scanned part3) (scanned part4)) (combine (scanned part5) (scanned part6))))
  have outer48Range : Excluded true 48 63 := by
    have part0 : piece true 48 63 44 32 44 32 50 60=true := by decide +kernel
    have part1 : piece true 48 63 44 32 44 32 61 66=true := by decide +kernel
    have part2 : piece true 48 63 44 32 44 32 67 70=true := by decide +kernel
    have part3 : piece true 48 63 44 32 44 32 71 72=true := by decide +kernel
    have part4 : piece true 48 63 44 32 44 32 73 78=true := by decide +kernel
    have part5 : piece true 48 63 44 32 44 32 79 82=true := by decide +kernel
    have part6 : piece true 48 63 44 32 44 32 83 88=true := by decide +kernel
    have part7 : piece true 48 63 44 32 44 32 89 96=true := by decide +kernel
    have part8 : piece true 48 63 44 32 44 32 97 100=true := by decide +kernel
    have part9 : piece true 48 63 44 32 44 32 101 102=true := by decide +kernel
    have part10 : piece true 48 63 44 32 44 32 103 106=true := by decide +kernel
    have part11 : piece true 48 63 44 32 44 32 107 108=true := by decide +kernel
    have part12 : piece true 48 63 44 32 44 32 109 112=true := by decide +kernel
    have part13 : piece true 48 63 44 32 44 32 113 126=true := by decide +kernel
    have part14 : piece true 48 63 44 32 44 32 127 130=true := by decide +kernel
    have part15 : piece true 48 63 44 32 44 32 131 136=true := by decide +kernel
    have part16 : piece true 48 63 44 32 44 32 137 138=true := by decide +kernel
    have part17 : piece true 48 63 44 32 44 32 139 148=true := by decide +kernel
    have part18 : piece true 48 63 44 32 44 32 149 150=true := by decide +kernel
    have part19 : piece true 48 63 44 32 44 32 151 156=true := by decide +kernel
    have part20 : piece true 48 63 44 32 44 32 157 162=true := by decide +kernel
    have part21 : piece true 48 63 44 32 44 32 163 172=true := by decide +kernel
    have part22 : piece true 48 63 44 32 44 32 173 192=true := by decide +kernel
    exact verify_range outer48Cut outer48Split
      (combine (combine (combine (combine (scanned part0) (scanned part1)) (combine (scanned part2) (combine (scanned part3) (scanned part4)))) (combine (combine (scanned part5) (combine (scanned part6) (scanned part7))) (combine (scanned part8) (combine (scanned part9) (scanned part10))))) (combine (combine (combine (scanned part11) (combine (scanned part12) (scanned part13))) (combine (scanned part14) (combine (scanned part15) (scanned part16)))) (combine (combine (scanned part17) (combine (scanned part18) (scanned part19))) (combine (scanned part20) (combine (scanned part21) (scanned part22))))))
  have outer64Range : Excluded true 64 79 := by
    have part0 : piece true 64 79 41 30 9 6 66 96=true := by decide +kernel
    have part1 : piece true 64 79 41 30 9 6 97 108=true := by decide +kernel
    have part2 : piece true 64 79 41 30 9 6 109 136=true := by decide +kernel
    have part3 : piece true 64 79 41 30 9 6 137 156=true := by decide +kernel
    have part4 : piece true 64 79 41 30 9 6 157 178=true := by decide +kernel
    have part5 : piece true 64 79 41 30 9 6 179 196=true := by decide +kernel
    have part6 : piece true 64 79 41 30 9 6 197 240=true := by decide +kernel
    exact verify_range outer64Cut outer64Split
      (combine (combine (scanned part0) (combine (scanned part1) (scanned part2))) (combine (combine (scanned part3) (scanned part4)) (combine (scanned part5) (scanned part6))))
  have outer80Range : Excluded true 80 95 := by
    have part0 : piece true 80 95 40 30 9 6 82 106=true := by decide +kernel
    have part1 : piece true 80 95 40 30 9 6 107 130=true := by decide +kernel
    have part2 : piece true 80 95 40 30 9 6 131 148=true := by decide +kernel
    have part3 : piece true 80 95 40 30 9 6 149 166=true := by decide +kernel
    have part4 : piece true 80 95 40 30 9 6 167 190=true := by decide +kernel
    have part5 : piece true 80 95 40 30 9 6 191 210=true := by decide +kernel
    have part6 : piece true 80 95 40 30 9 6 211 232=true := by decide +kernel
    have part7 : piece true 80 95 40 30 9 6 233 256=true := by decide +kernel
    have part8 : piece true 80 95 40 30 9 6 257 288=true := by decide +kernel
    exact verify_range outer80Cut outer80Split
      (combine (combine (combine (scanned part0) (scanned part1)) (combine (scanned part2) (scanned part3))) (combine (combine (scanned part4) (scanned part5)) (combine (scanned part6) (combine (scanned part7) (scanned part8)))))
  have outer96Range : Excluded true 96 127 := by
    have part0 : piece true 96 127 40 30 9 6 98 126=true := by decide +kernel
    have part1 : piece true 96 127 40 30 9 6 127 136=true := by decide +kernel
    have part2 : piece true 96 127 40 30 9 6 137 138=true := by decide +kernel
    have part3 : piece true 96 127 40 30 9 6 139 148=true := by decide +kernel
    have part4 : piece true 96 127 40 30 9 6 149 156=true := by decide +kernel
    have part5 : piece true 96 127 40 30 9 6 157 162=true := by decide +kernel
    have part6 : piece true 96 127 40 30 9 6 163 172=true := by decide +kernel
    have part7 : piece true 96 127 40 30 9 6 173 178=true := by decide +kernel
    have part8 : piece true 96 127 40 30 9 6 179 180=true := by decide +kernel
    have part9 : piece true 96 127 40 30 9 6 181 192=true := by decide +kernel
    have part10 : piece true 96 127 40 30 9 6 193 196=true := by decide +kernel
    have part11 : piece true 96 127 40 30 9 6 197 210=true := by decide +kernel
    have part12 : piece true 96 127 40 30 9 6 211 226=true := by decide +kernel
    have part13 : piece true 96 127 40 30 9 6 227 228=true := by decide +kernel
    have part14 : piece true 96 127 40 30 9 6 229 232=true := by decide +kernel
    have part15 : piece true 96 127 40 30 9 6 233 240=true := by decide +kernel
    have part16 : piece true 96 127 40 30 9 6 241 250=true := by decide +kernel
    have part17 : piece true 96 127 40 30 9 6 251 256=true := by decide +kernel
    have part18 : piece true 96 127 40 30 9 6 257 268=true := by decide +kernel
    have part19 : piece true 96 127 40 30 9 6 269 276=true := by decide +kernel
    have part20 : piece true 96 127 40 30 9 6 277 280=true := by decide +kernel
    have part21 : piece true 96 127 40 30 9 6 281 282=true := by decide +kernel
    have part22 : piece true 96 127 40 30 9 6 283 292=true := by decide +kernel
    have part23 : piece true 96 127 40 30 9 6 293 310=true := by decide +kernel
    have part24 : piece true 96 127 40 30 9 6 311 316=true := by decide +kernel
    have part25 : piece true 96 127 40 30 9 6 317 346=true := by decide +kernel
    have part26 : piece true 96 127 40 30 9 6 347 384=true := by decide +kernel
    exact verify_range outer96Cut outer96Split
      (combine (combine (combine (combine (scanned part0) (combine (scanned part1) (scanned part2))) (combine (scanned part3) (combine (scanned part4) (scanned part5)))) (combine (combine (scanned part6) (combine (scanned part7) (scanned part8))) (combine (combine (scanned part9) (scanned part10)) (combine (scanned part11) (scanned part12))))) (combine (combine (combine (scanned part13) (combine (scanned part14) (scanned part15))) (combine (combine (scanned part16) (scanned part17)) (combine (scanned part18) (scanned part19)))) (combine (combine (scanned part20) (combine (scanned part21) (scanned part22))) (combine (combine (scanned part23) (scanned part24)) (combine (scanned part25) (scanned part26))))))
  have outer128Range : Excluded true 128 159 := by
    have part0 : piece true 128 159 38 29 8 6 130 156=true := by decide +kernel
    have part1 : piece true 128 159 38 29 8 6 157 166=true := by decide +kernel
    have part2 : piece true 128 159 38 29 8 6 167 178=true := by decide +kernel
    have part3 : piece true 128 159 38 29 8 6 179 180=true := by decide +kernel
    have part4 : piece true 128 159 38 29 8 6 181 192=true := by decide +kernel
    have part5 : piece true 128 159 38 29 8 6 193 196=true := by decide +kernel
    have part6 : piece true 128 159 38 29 8 6 197 210=true := by decide +kernel
    have part7 : piece true 128 159 38 29 8 6 211 226=true := by decide +kernel
    have part8 : piece true 128 159 38 29 8 6 227 228=true := by decide +kernel
    have part9 : piece true 128 159 38 29 8 6 229 232=true := by decide +kernel
    have part10 : piece true 128 159 38 29 8 6 233 240=true := by decide +kernel
    have part11 : piece true 128 159 38 29 8 6 241 250=true := by decide +kernel
    have part12 : piece true 128 159 38 29 8 6 251 256=true := by decide +kernel
    have part13 : piece true 128 159 38 29 8 6 257 268=true := by decide +kernel
    have part14 : piece true 128 159 38 29 8 6 269 276=true := by decide +kernel
    have part15 : piece true 128 159 38 29 8 6 277 280=true := by decide +kernel
    have part16 : piece true 128 159 38 29 8 6 281 282=true := by decide +kernel
    have part17 : piece true 128 159 38 29 8 6 283 292=true := by decide +kernel
    have part18 : piece true 128 159 38 29 8 6 293 306=true := by decide +kernel
    have part19 : piece true 128 159 38 29 8 6 307 312=true := by decide +kernel
    have part20 : piece true 128 159 38 29 8 6 313 316=true := by decide +kernel
    have part21 : piece true 128 159 38 29 8 6 317 330=true := by decide +kernel
    have part22 : piece true 128 159 38 29 8 6 331 336=true := by decide +kernel
    have part23 : piece true 128 159 38 29 8 6 337 346=true := by decide +kernel
    have part24 : piece true 128 159 38 29 8 6 347 348=true := by decide +kernel
    have part25 : piece true 128 159 38 29 8 6 349 352=true := by decide +kernel
    have part26 : piece true 128 159 38 29 8 6 353 366=true := by decide +kernel
    have part27 : piece true 128 159 38 29 8 6 367 378=true := by decide +kernel
    have part28 : piece true 128 159 38 29 8 6 379 388=true := by decide +kernel
    have part29 : piece true 128 159 38 29 8 6 389 400=true := by decide +kernel
    have part30 : piece true 128 159 38 29 8 6 401 418=true := by decide +kernel
    have part31 : piece true 128 159 38 29 8 6 419 432=true := by decide +kernel
    have part32 : piece true 128 159 38 29 8 6 433 460=true := by decide +kernel
    have part33 : piece true 128 159 38 29 8 6 461 480=true := by decide +kernel
    exact verify_range outer128Cut outer128Split
      (combine (combine (combine (combine (combine (scanned part0) (scanned part1)) (combine (scanned part2) (scanned part3))) (combine (combine (scanned part4) (scanned part5)) (combine (scanned part6) (scanned part7)))) (combine (combine (combine (scanned part8) (scanned part9)) (combine (scanned part10) (scanned part11))) (combine (combine (scanned part12) (scanned part13)) (combine (scanned part14) (combine (scanned part15) (scanned part16)))))) (combine (combine (combine (combine (scanned part17) (scanned part18)) (combine (scanned part19) (scanned part20))) (combine (combine (scanned part21) (scanned part22)) (combine (scanned part23) (scanned part24)))) (combine (combine (combine (scanned part25) (scanned part26)) (combine (scanned part27) (scanned part28))) (combine (combine (scanned part29) (scanned part30)) (combine (scanned part31) (combine (scanned part32) (scanned part33)))))))
  have outer160Range : Excluded true 160 191 := by
    have part0 : piece true 160 191 17 13 8 6 162 198=true := by decide +kernel
    have part1 : piece true 160 191 17 13 8 6 199 232=true := by decide +kernel
    have part2 : piece true 160 191 17 13 8 6 233 256=true := by decide +kernel
    have part3 : piece true 160 191 17 13 8 6 257 280=true := by decide +kernel
    have part4 : piece true 160 191 17 13 8 6 281 310=true := by decide +kernel
    have part5 : piece true 160 191 17 13 8 6 311 336=true := by decide +kernel
    have part6 : piece true 160 191 17 13 8 6 337 358=true := by decide +kernel
    have part7 : piece true 160 191 17 13 8 6 359 396=true := by decide +kernel
    have part8 : piece true 160 191 17 13 8 6 397 420=true := by decide +kernel
    have part9 : piece true 160 191 17 13 8 6 421 448=true := by decide +kernel
    have part10 : piece true 160 191 17 13 8 6 449 466=true := by decide +kernel
    have part11 : piece true 160 191 17 13 8 6 467 508=true := by decide +kernel
    have part12 : piece true 160 191 17 13 8 6 509 576=true := by decide +kernel
    exact verify_range outer160Cut outer160Split
      (combine (combine (combine (scanned part0) (combine (scanned part1) (scanned part2))) (combine (scanned part3) (combine (scanned part4) (scanned part5)))) (combine (combine (scanned part6) (combine (scanned part7) (scanned part8))) (combine (combine (scanned part9) (scanned part10)) (combine (scanned part11) (scanned part12)))))
  have outer192Range : Excluded true 192 223 := by
    have part0 : piece true 192 223 16 13 7 6 194 240=true := by decide +kernel
    have part1 : piece true 192 223 16 13 7 6 241 270=true := by decide +kernel
    have part2 : piece true 192 223 16 13 7 6 271 306=true := by decide +kernel
    have part3 : piece true 192 223 16 13 7 6 307 336=true := by decide +kernel
    have part4 : piece true 192 223 16 13 7 6 337 366=true := by decide +kernel
    have part5 : piece true 192 223 16 13 7 6 367 396=true := by decide +kernel
    have part6 : piece true 192 223 16 13 7 6 397 420=true := by decide +kernel
    have part7 : piece true 192 223 16 13 7 6 421 448=true := by decide +kernel
    have part8 : piece true 192 223 16 13 7 6 449 478=true := by decide +kernel
    have part9 : piece true 192 223 16 13 7 6 479 520=true := by decide +kernel
    have part10 : piece true 192 223 16 13 7 6 521 556=true := by decide +kernel
    have part11 : piece true 192 223 16 13 7 6 557 576=true := by decide +kernel
    have part12 : piece true 192 223 16 13 7 6 577 612=true := by decide +kernel
    have part13 : piece true 192 223 16 13 7 6 613 672=true := by decide +kernel
    exact verify_range outer192Cut outer192Split
      (combine (combine (combine (scanned part0) (combine (scanned part1) (scanned part2))) (combine (combine (scanned part3) (scanned part4)) (combine (scanned part5) (scanned part6)))) (combine (combine (scanned part7) (combine (scanned part8) (scanned part9))) (combine (combine (scanned part10) (scanned part11)) (combine (scanned part12) (scanned part13)))))
  have outer224Range : Excluded true 224 255 := by
    have part0 : piece true 224 255 16 12 7 5 226 276=true := by decide +kernel
    have part1 : piece true 224 255 16 12 7 5 277 310=true := by decide +kernel
    have part2 : piece true 224 255 16 12 7 5 311 346=true := by decide +kernel
    have part3 : piece true 224 255 16 12 7 5 347 378=true := by decide +kernel
    have part4 : piece true 224 255 16 12 7 5 379 408=true := by decide +kernel
    have part5 : piece true 224 255 16 12 7 5 409 442=true := by decide +kernel
    have part6 : piece true 224 255 16 12 7 5 443 466=true := by decide +kernel
    have part7 : piece true 224 255 16 12 7 5 467 520=true := by decide +kernel
    have part8 : piece true 224 255 16 12 7 5 521 562=true := by decide +kernel
    have part9 : piece true 224 255 16 12 7 5 563 592=true := by decide +kernel
    have part10 : piece true 224 255 16 12 7 5 593 616=true := by decide +kernel
    have part11 : piece true 224 255 16 12 7 5 617 652=true := by decide +kernel
    have part12 : piece true 224 255 16 12 7 5 653 676=true := by decide +kernel
    have part13 : piece true 224 255 16 12 7 5 677 756=true := by decide +kernel
    have part14 : piece true 224 255 16 12 7 5 757 768=true := by decide +kernel
    exact verify_range outer224Cut outer224Split
      (combine (combine (combine (scanned part0) (combine (scanned part1) (scanned part2))) (combine (combine (scanned part3) (scanned part4)) (combine (scanned part5) (scanned part6)))) (combine (combine (combine (scanned part7) (scanned part8)) (combine (scanned part9) (scanned part10))) (combine (combine (scanned part11) (scanned part12)) (combine (scanned part13) (scanned part14)))))
  have outer256Range : Excluded true 256 2390 := by
    have part0 : piece true 256 273 16 12 7 5 258 330=true := by decide +kernel
    have part1 : piece true 256 273 16 12 7 5 331 396=true := by decide +kernel
    have part2 : piece true 256 273 16 12 7 5 397 456=true := by decide +kernel
    have part3 : piece true 256 273 16 12 7 5 457 540=true := by decide +kernel
    have part4 : piece true 256 273 16 12 7 5 541 600=true := by decide +kernel
    have part5 : piece true 256 273 16 12 7 5 601 660=true := by decide +kernel
    have part6 : piece true 256 273 16 12 7 5 661 738=true := by decide +kernel
    have part7 : piece true 256 273 16 12 7 5 739 822=true := by decide +kernel
    exact verify_range outer256Cut outer256Split
      (combine (combine (combine (scanned part0) (scanned part1)) (combine (scanned part2) (scanned part3))) (combine (combine (scanned part4) (scanned part5)) (combine (scanned part6) (scanned part7))))
  exact (combine_windows
    (combine_windows (combine_windows
    (combine_windows outer1Range outer4Range)
    (combine_windows outer8Range outer12Range))
    (combine_windows (combine_windows outer16Range outer24Range)
    (combine_windows outer32Range outer40Range)))
    (combine_windows (combine_windows
    (combine_windows outer48Range outer64Range)
    (combine_windows outer80Range outer96Range))
    (combine_windows (combine_windows outer128Range outer160Range)
    (combine_windows outer192Range
    (combine_windows outer224Range outer256Range)))))

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 18000 in
lemma near_domain : Excluded false 1 2390 := by
  have inner1Range : Excluded false 1 3 := by
    have part0 : piece false 1 3 100 27 100 27 3 4=true := by decide +kernel
    exact verify_range inner1Cut inner1Split
      (scanned part0)
  have inner4Range : Excluded false 4 7 := by
    have part0 : piece false 4 7 139 35 139 35 3 8=true := by decide +kernel
    exact verify_range inner4Cut inner4Split
      (scanned part0)
  have inner8Range : Excluded false 8 11 := by
    have part0 : piece false 8 11 114 32 114 32 5 12=true := by decide +kernel
    exact verify_range inner8Cut inner8Split
      (scanned part0)
  have inner12Range : Excluded false 12 15 := by
    have part0 : piece false 12 15 110 32 110 32 7 16=true := by decide +kernel
    exact verify_range inner12Cut inner12Split
      (scanned part0)
  have inner16Range : Excluded false 16 23 := by
    have part0 : piece false 16 23 126 35 126 35 9 22=true := by decide +kernel
    have part1 : piece false 16 23 126 35 126 35 23 24=true := by decide +kernel
    exact verify_range inner16Cut inner16Split
      (combine (scanned part0) (scanned part1))
  have inner24Range : Excluded false 24 31 := by
    have part0 : piece false 24 31 131 36 131 36 13 32=true := by decide +kernel
    exact verify_range inner24Cut inner24Split
      (scanned part0)
  have inner32Range : Excluded false 32 39 := by
    have part0 : piece false 32 39 140 37 140 37 17 36=true := by decide +kernel
    have part1 : piece false 32 39 140 37 140 37 37 40=true := by decide +kernel
    exact verify_range inner32Cut inner32Split
      (combine (scanned part0) (scanned part1))
  have inner40Range : Excluded false 40 47 := by
    have part0 : piece false 40 47 73 35 73 35 21 48=true := by decide +kernel
    exact verify_range inner40Cut inner40Split
      (scanned part0)
  have inner48Range : Excluded false 48 63 := by
    have part0 : piece false 48 63 78 35 78 35 25 58=true := by decide +kernel
    have part1 : piece false 48 63 78 35 78 35 59 64=true := by decide +kernel
    exact verify_range inner48Cut inner48Split
      (combine (scanned part0) (scanned part1))
  have inner64Range : Excluded false 64 79 := by
    have part0 : piece false 64 79 79 33 79 33 33 70=true := by decide +kernel
    have part1 : piece false 64 79 79 33 79 33 71 80=true := by decide +kernel
    exact verify_range inner64Cut inner64Split
      (combine (scanned part0) (scanned part1))
  have inner80Range : Excluded false 80 95 := by
    have part0 : piece false 80 95 81 32 81 32 41 82=true := by decide +kernel
    have part1 : piece false 80 95 81 32 81 32 83 96=true := by decide +kernel
    exact verify_range inner80Cut inner80Split
      (combine (scanned part0) (scanned part1))
  have inner96Range : Excluded false 96 127 := by
    have part0 : piece false 96 127 91 32 91 32 49 96=true := by decide +kernel
    have part1 : piece false 96 127 91 32 91 32 97 100=true := by decide +kernel
    have part2 : piece false 96 127 91 32 91 32 101 102=true := by decide +kernel
    have part3 : piece false 96 127 91 32 91 32 103 106=true := by decide +kernel
    have part4 : piece false 96 127 91 32 91 32 107 108=true := by decide +kernel
    have part5 : piece false 96 127 91 32 91 32 109 112=true := by decide +kernel
    have part6 : piece false 96 127 91 32 91 32 113 128=true := by decide +kernel
    exact verify_range inner96Cut inner96Split
      (combine (combine (scanned part0) (combine (scanned part1) (scanned part2))) (combine (combine (scanned part3) (scanned part4)) (combine (scanned part5) (scanned part6))))
  have inner128Range : Excluded false 128 159 := by
    have part0 : piece false 128 159 87 31 87 31 65 106=true := by decide +kernel
    have part1 : piece false 128 159 87 31 87 31 107 130=true := by decide +kernel
    have part2 : piece false 128 159 87 31 87 31 131 136=true := by decide +kernel
    have part3 : piece false 128 159 87 31 87 31 137 138=true := by decide +kernel
    have part4 : piece false 128 159 87 31 87 31 139 148=true := by decide +kernel
    have part5 : piece false 128 159 87 31 87 31 149 150=true := by decide +kernel
    have part6 : piece false 128 159 87 31 87 31 151 160=true := by decide +kernel
    exact verify_range inner128Cut inner128Split
      (combine (combine (scanned part0) (combine (scanned part1) (scanned part2))) (combine (combine (scanned part3) (scanned part4)) (combine (scanned part5) (scanned part6))))
  have inner160Range : Excluded false 160 191 := by
    have part0 : piece false 160 191 85 30 20 6 81 130=true := by decide +kernel
    have part1 : piece false 160 191 85 30 20 6 131 156=true := by decide +kernel
    have part2 : piece false 160 191 85 30 20 6 157 166=true := by decide +kernel
    have part3 : piece false 160 191 85 30 20 6 167 178=true := by decide +kernel
    have part4 : piece false 160 191 85 30 20 6 179 192=true := by decide +kernel
    exact verify_range inner160Cut inner160Split
      (combine (combine (scanned part0) (scanned part1)) (combine (scanned part2) (combine (scanned part3) (scanned part4))))
  have inner192Range : Excluded false 192 223 := by
    have part0 : piece false 192 223 83 30 20 6 97 138=true := by decide +kernel
    have part1 : piece false 192 223 83 30 20 6 139 178=true := by decide +kernel
    have part2 : piece false 192 223 83 30 20 6 179 192=true := by decide +kernel
    have part3 : piece false 192 223 83 30 20 6 193 196=true := by decide +kernel
    have part4 : piece false 192 223 83 30 20 6 197 210=true := by decide +kernel
    have part5 : piece false 192 223 83 30 20 6 211 224=true := by decide +kernel
    exact verify_range inner192Cut inner192Split
      (combine (combine (scanned part0) (combine (scanned part1) (scanned part2))) (combine (scanned part3) (combine (scanned part4) (scanned part5))))
  have inner224Range : Excluded false 224 255 := by
    have part0 : piece false 224 255 81 29 19 6 113 172=true := by decide +kernel
    have part1 : piece false 224 255 81 29 19 6 173 210=true := by decide +kernel
    have part2 : piece false 224 255 81 29 19 6 211 226=true := by decide +kernel
    have part3 : piece false 224 255 81 29 19 6 227 228=true := by decide +kernel
    have part4 : piece false 224 255 81 29 19 6 229 232=true := by decide +kernel
    have part5 : piece false 224 255 81 29 19 6 233 240=true := by decide +kernel
    have part6 : piece false 224 255 81 29 19 6 241 256=true := by decide +kernel
    exact verify_range inner224Cut inner224Split
      (combine (combine (scanned part0) (combine (scanned part1) (scanned part2))) (combine (combine (scanned part3) (scanned part4)) (combine (scanned part5) (scanned part6))))
  have inner256Range : Excluded false 256 287 := by
    have part0 : piece false 256 287 80 29 19 6 129 180=true := by decide +kernel
    have part1 : piece false 256 287 80 29 19 6 181 228=true := by decide +kernel
    have part2 : piece false 256 287 80 29 19 6 229 250=true := by decide +kernel
    have part3 : piece false 256 287 80 29 19 6 251 256=true := by decide +kernel
    have part4 : piece false 256 287 80 29 19 6 257 262=true := by decide +kernel
    have part5 : piece false 256 287 80 29 19 6 263 270=true := by decide +kernel
    have part6 : piece false 256 287 80 29 19 6 271 280=true := by decide +kernel
    have part7 : piece false 256 287 80 29 19 6 281 288=true := by decide +kernel
    exact verify_range inner256Cut inner256Split
      (combine (combine (combine (scanned part0) (scanned part1)) (combine (scanned part2) (scanned part3))) (combine (combine (scanned part4) (scanned part5)) (combine (scanned part6) (scanned part7))))
  have inner288Range : Excluded false 288 319 := by
    have part0 : piece false 288 319 36 13 17 6 145 268=true := by decide +kernel
    have part1 : piece false 288 319 36 13 17 6 269 292=true := by decide +kernel
    have part2 : piece false 288 319 36 13 17 6 293 320=true := by decide +kernel
    exact verify_range inner288Cut inner288Split
      (combine (scanned part0) (combine (scanned part1) (scanned part2)))
  have inner320Range : Excluded false 320 351 := by
    have part0 : piece false 320 351 36 13 17 6 161 280=true := by decide +kernel
    have part1 : piece false 320 351 36 13 17 6 281 316=true := by decide +kernel
    have part2 : piece false 320 351 36 13 17 6 317 352=true := by decide +kernel
    exact verify_range inner320Cut inner320Split
      (combine (scanned part0) (combine (scanned part1) (scanned part2)))
  have inner352Range : Excluded false 352 383 := by
    have part0 : piece false 352 383 35 13 17 6 177 310=true := by decide +kernel
    have part1 : piece false 352 383 35 13 17 6 311 348=true := by decide +kernel
    have part2 : piece false 352 383 35 13 17 6 349 372=true := by decide +kernel
    have part3 : piece false 352 383 35 13 17 6 373 384=true := by decide +kernel
    exact verify_range inner352Cut inner352Split
      (combine (combine (scanned part0) (scanned part1)) (combine (scanned part2) (scanned part3)))
  have inner384Range : Excluded false 384 415 := by
    have part0 : piece false 384 415 35 13 17 6 193 330=true := by decide +kernel
    have part1 : piece false 384 415 35 13 17 6 331 378=true := by decide +kernel
    have part2 : piece false 384 415 35 13 17 6 379 396=true := by decide +kernel
    have part3 : piece false 384 415 35 13 17 6 397 416=true := by decide +kernel
    exact verify_range inner384Cut inner384Split
      (combine (combine (scanned part0) (scanned part1)) (combine (scanned part2) (scanned part3)))
  have inner416Range : Excluded false 416 447 := by
    have part0 : piece false 416 447 35 13 17 6 209 348=true := by decide +kernel
    have part1 : piece false 416 447 35 13 17 6 349 400=true := by decide +kernel
    have part2 : piece false 416 447 35 13 17 6 401 420=true := by decide +kernel
    have part3 : piece false 416 447 35 13 17 6 421 448=true := by decide +kernel
    exact verify_range inner416Cut inner416Split
      (combine (combine (scanned part0) (scanned part1)) (combine (scanned part2) (scanned part3)))
  have inner448Range : Excluded false 448 479 := by
    have part0 : piece false 448 479 35 13 17 6 225 358=true := by decide +kernel
    have part1 : piece false 448 479 35 13 17 6 359 430=true := by decide +kernel
    have part2 : piece false 448 479 35 13 17 6 431 448=true := by decide +kernel
    have part3 : piece false 448 479 35 13 17 6 449 460=true := by decide +kernel
    have part4 : piece false 448 479 35 13 17 6 461 480=true := by decide +kernel
    exact verify_range inner448Cut inner448Split
      (combine (combine (scanned part0) (scanned part1)) (combine (scanned part2) (combine (scanned part3) (scanned part4))))
  have inner480Range : Excluded false 480 511 := by
    have part0 : piece false 480 511 35 13 17 6 241 382=true := by decide +kernel
    have part1 : piece false 480 511 35 13 17 6 383 448=true := by decide +kernel
    have part2 : piece false 480 511 35 13 17 6 449 466=true := by decide +kernel
    have part3 : piece false 480 511 35 13 17 6 467 498=true := by decide +kernel
    have part4 : piece false 480 511 35 13 17 6 499 512=true := by decide +kernel
    exact verify_range inner480Cut inner480Split
      (combine (combine (scanned part0) (scanned part1)) (combine (scanned part2) (combine (scanned part3) (scanned part4))))
  have inner512Range : Excluded false 512 543 := by
    have part0 : piece false 512 543 34 12 16 5 257 400=true := by decide +kernel
    have part1 : piece false 512 543 34 12 16 5 401 486=true := by decide +kernel
    have part2 : piece false 512 543 34 12 16 5 487 520=true := by decide +kernel
    have part3 : piece false 512 543 34 12 16 5 521 544=true := by decide +kernel
    exact verify_range inner512Cut inner512Split
      (combine (combine (scanned part0) (scanned part1)) (combine (scanned part2) (scanned part3)))
  have inner544Range : Excluded false 544 2390 := by
    have part0 : piece false 544 573 34 12 16 5 273 430=true := by decide +kernel
    have part1 : piece false 544 573 34 12 16 5 431 520=true := by decide +kernel
    have part2 : piece false 544 573 34 12 16 5 521 546=true := by decide +kernel
    have part3 : piece false 544 573 34 12 16 5 547 574=true := by decide +kernel
    exact verify_range inner544Cut inner544Split
      (combine (combine (scanned part0) (scanned part1)) (combine (scanned part2) (scanned part3)))
  exact (combine_windows
    (combine_windows (combine_windows
    (combine_windows inner1Range
    (combine_windows inner4Range inner8Range))
    (combine_windows inner12Range
    (combine_windows inner16Range inner24Range)))
    (combine_windows (combine_windows inner32Range
    (combine_windows inner40Range inner48Range))
    (combine_windows (combine_windows inner64Range inner80Range)
    (combine_windows inner96Range inner128Range))))
    (combine_windows (combine_windows
    (combine_windows inner160Range
    (combine_windows inner192Range inner224Range))
    (combine_windows inner256Range
    (combine_windows inner288Range inner320Range)))
    (combine_windows (combine_windows inner352Range
    (combine_windows inner384Range inner416Range))
    (combine_windows (combine_windows inner448Range inner480Range)
    (combine_windows inner512Range inner544Range)))))

theorem none {k p e f q : ℕ} (h : Candidate k p e f q) : False := by
  by_cases test : k+2 ≤ p
  · exact far_domain h ⟨h.hk,h.max.1,test⟩
  · exact near_domain h ⟨h.hk,h.max.1,by simpa using (show p ≤ k+1 by omega)⟩

/-- If both leading coefficients are too large, the polynomial is strictly positive. -/
lemma positive_form {C V p q X Y A B : ℤ}
    (hc : 0 < C) (hv : 0 < V) (hp : 0 < p) (hq : p < q)
    (hx : 0 < X) (hy : 0 < Y) (ap : (p-1)*X ≤ A) (bq : (q-1)*Y ≤ B)
    (big : 2*C ≤ V*p) :
    0 < (V*q-C)*A*Y+(V*p-C)*B*X-(V*(p*q-p-q)+C)*X*Y := by
  have cmp : 2*C ≤ V*q := big.trans (mul_le_mul_of_nonneg_left hq.le hv.le)
  have last : 0 < V*p*q-C*(p+q-1) := by
    linarith only [mul_le_mul_of_nonneg_right big (show 0 ≤ q by omega),
      mul_le_mul_of_nonneg_right cmp hp.le,hc]
  have aa := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ap (show 0 ≤ V*q-C by omega)) hy.le
  have bb := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left bq (show 0 ≤ V*p-C by omega)) hx.le
  linarith only [aa,bb,mul_pos (mul_pos last hx) hy]

lemma positive_sum {p e : ℕ} (h : 0 < e) :
    0 < (∑ i ∈ range e, p^i*(i+1)) := by
  have t := single_le_sum (f:=fun i => p^i*(i+1)) (fun _ _ => Nat.zero_le _)
    (show 0 ∈ range e from mem_range.mpr h)
  exact lt_of_lt_of_le (by simp) t

lemma one_weight (p e : ℕ) :
    ((p:ℤ)-1)*((∑ i ∈ range e, p^i*(i+1) : ℕ) : ℤ) ≤ ((e:ℤ)+1)*p^e := by
  rw [OMA.R_OeisA245212_conjecture_R1_H2_R1_H1_R2.odd_identity p e]
  exact le_add_of_nonneg_left (Int.natCast_nonneg _)

lemma pivot {k p q e f : ℕ} (hk : 0 < k) (hp : 3 ≤ p) (pq : p < q)
    (he : 0 < e) (hf : 0 < f)
    (eq : let V := (2:ℤ)^(k+1)-1
    let C := ((k:ℤ)+1)*2^(k+1)
    let X := ((∑ i ∈ range e, p^i*(i+1) : ℕ) : ℤ)
    let Y := ((∑ i ∈ range f, q^i*(i+1) : ℕ) : ℤ)
    (V*q-C)*((e:ℤ)+1)*(p:ℤ)^e*Y+(V*p-C)*((f:ℤ)+1)*(q:ℤ)^f*X-
      (V*((p:ℤ)*q-p-q)+C)*X*Y=0) :
    p ≤ 3*(k+1) := by
  have step : (2:ℤ)^(k+1) ≥ 4 := by
    exact pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (by omega : 2 ≤ k+1)
  have vp : (((2:ℤ)^(k+1)-1)*p) < 2*(((k:ℤ)+1)*2^(k+1)) := by
    by_contra! h
    have cmp := positive_form (by positivity) (by omega : 0 < (2:ℤ)^(k+1)-1)
      (by omega : 0 < (p:ℤ)) (show (p:ℤ) < q by omega)
      (Int.natCast_pos.mpr (positive_sum (p:=p) he)) (Int.natCast_pos.mpr (positive_sum (p:=q) hf))
      (one_weight p e) (one_weight q f) h
    dsimp only at eq
    exact (ne_of_gt cmp) (by simpa only [mul_assoc] using eq)
  by_contra! h
  have p3 : 3*((k:ℤ)+1) ≤ p := by omega
  linarith only [vp,mul_le_mul_of_nonneg_left p3 (show 0 ≤ (2:ℤ)^(k+1)-1 by omega),
    mul_le_mul_of_nonneg_left step (show 0 ≤ (k:ℤ)+1 by omega),
    show (0:ℤ) ≤ k+1 by positivity]

lemma restore {k p q e f : ℕ}
    (eq : let V := (2:ℤ)^(k+1)-1
    let C := ((k:ℤ)+1)*2^(k+1)
    let X := ((∑ i ∈ range e, p^i*(i+1) : ℕ) : ℤ)
    let Y := ((∑ i ∈ range f, q^i*(i+1) : ℕ) : ℤ)
    (V*q-C)*((e:ℤ)+1)*(p:ℤ)^e*Y+(V*p-C)*((f:ℤ)+1)*(q:ℤ)^f*X-
      (V*((p:ℤ)*q-p-q)+C)*X*Y=0) :
    2^(k+1)*(k+1)*(p^e*(e+1))*(q^f*(f+1)) =
    (2^(k+1)*k+1)*(∑ i ∈ range (e+1),p^i*(i+1))*(∑ i ∈ range (f+1),q^i*(i+1)) +
    (2^(k+1)-1)*(∑ i ∈ range (e+1),p^i)*(∑ i ∈ range (f+1),q^i) := by
  apply Int.ofNat_inj.mp
  have g : 1 ≤ 2^(k+1) := Nat.one_le_pow _ _ (by decide)
  have hp := OMA.R_OeisA245212_conjecture_R1_H2_R1_H1_R2.odd_identity p e
  have hq := OMA.R_OeisA245212_conjecture_R1_H2_R1_H1_R2.odd_identity q f
  dsimp only at eq
  rw [sum_range_succ (fun i => p^i*(i+1)),sum_range_succ (fun i => q^i*(i+1))]
  push_cast [Int.ofNat_sub g] at hp hq eq ⊢
  rw [show (∑ i ∈ range (e+1), (p:ℤ)^i) = _ by exact eq_sub_of_add_eq hp.symm,
      show (∑ i ∈ range (f+1), (q:ℤ)^i) = _ by exact eq_sub_of_add_eq hq.symm]
  linear_combination eq

/-- The leading digit in the last base determines the only possible base. -/
lemma tail_division {a b c q f : ℕ} (hq : 2 ≤ q) (hf : 0 < f) (hb : 0 < b)
    (bal : a*(q^f*(f+1)) =
      b*(∑ i ∈ range (f+1),q^i*(i+1)) + c*(∑ i ∈ range (f+1),q^i)) :
    ∃ h : ℕ, 0 < h ∧ h+((f+1)*b+c)=(f+1)*a ∧ q=(f*b+c-1)/h+1 := by
  let R := b*(∑ i ∈ range f,q^i*(i+1)) + c*(∑ i ∈ range f,q^i)
  let A := f*b+c
  have ha : 0 < A := by unfold A; positivity
  have hqf : 0 < q^f := by positivity
  have top : A*q^f ≤ q*R := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hf
    unfold A R
    rw [add_comm 1 j, sum_range_succ, sum_range_succ (fun i => q^i), pow_succ]
    linarith only [Nat.zero_le (q*b*(∑ i ∈ range j,q^i*(i+1))),
      Nat.zero_le (q*c*(∑ i ∈ range j,q^i))]
  have pos : 0 < R := Nat.pos_of_ne_zero (fun r => by
    rw [r,mul_zero] at top
    exact (Nat.not_le_of_lt (Nat.mul_pos ha hqf)) top)
  have tail : (q-1)*R < A*q^f := by
    have le : R ≤ A*(∑ i ∈ range f,q^i) := by
      have aux : (∑ i ∈ range f,q^i*(i+1)) ≤ (∑ i ∈ range f,q^i)*f := by
        rw [sum_mul]
        exact sum_le_sum fun i hi => Nat.mul_le_mul_left _ (mem_range.mp hi)
      unfold A R
      linarith only [Nat.mul_le_mul_left b aux]
    have close : (q-1)*(∑ i ∈ range f,q^i) + 1 = q^f := by
      obtain ⟨m,rfl⟩ : ∃ m, f=m+1 := ⟨f-1,by omega⟩
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ q)] using (power_sums (q-1) m).1
    linarith only [Nat.mul_le_mul_left (q-1) le,congrArg (fun z => A*z) close,ha]
  have work : q^f*((f+1)*a) = q^f*((f+1)*b+c) + R := by
    rw [sum_range_succ, sum_range_succ (fun i => q^i)] at bal
    unfold R
    linarith only [bal]
  have delta : (f+1)*b+c < (f+1)*a := by
    apply Nat.lt_of_mul_lt_mul_left (a:=q^f)
    omega
  obtain ⟨h,hh⟩ := Nat.exists_eq_add_of_le delta.le
  have hpos : 0 < h := by omega
  have val : q^f*h = R := by linarith only [work,congrArg (fun z => q^f*z) hh]
  rw [← val] at top tail
  have u : A ≤ q*h := by
    apply Nat.le_of_mul_le_mul_right _ hqf
    linarith only [top]
  have v : (q-1)*h < A := by
    apply Nat.lt_of_mul_lt_mul_right (a:=q^f)
    linarith only [tail]
  have l := (Nat.le_div_iff_mul_le hpos).mpr (show (q-1)*h ≤ A-1 by omega)
  have r := (Nat.div_lt_iff_lt_mul hpos).mpr (show A-1 < q*h by omega)
  refine ⟨h,hpos,by omega,?_⟩
  change q=(A-1)/h+1
  omega

/-- No positive exponents on two distinct odd primes can satisfy the polynomial.
The exponent of two is any positive integer. -/
theorem signed_impossible {k p q e f : ℕ} (hk : 0 < k) (pp : p.Prime) (qq : q.Prime)
    (hp : 3 ≤ p) (pq : p < q) (he : 0 < e) (hf : 0 < f)
    (eq : let V := (2:ℤ)^(k+1)-1
    let C := ((k:ℤ)+1)*2^(k+1)
    let X := ((∑ i ∈ range e, p^i*(i+1) : ℕ) : ℤ)
    let Y := ((∑ i ∈ range f, q^i*(i+1) : ℕ) : ℤ)
    (V*q-C)*((e:ℤ)+1)*(p:ℤ)^e*Y+(V*p-C)*((f:ℤ)+1)*(q:ℤ)^f*X-
      (V*((p:ℤ)*q-p-q)+C)*X*Y=0) : False := by
  have bal := restore eq
  have hpp := pivot hk hp pq he hf eq
  have bp : 0 < (2^(k+1)*k+1)*(∑ i ∈ range (e+1),p^i*(i+1)) :=
    Nat.mul_pos (Nat.succ_pos _) (positive_sum (Nat.succ_pos _))
  obtain ⟨h,hh,dh,recover⟩ := tail_division (q:=q) (by omega) hf bp bal
  exact none (candidate hk hp hpp pp qq pq he hf hh dh recover bal)

end TwoOddPowers

theorem OMA.solution : OMA.R_OeisA245212_conjecture_R1_H2_R1_H1_R2_H1_R1.H1 := by
  intro k p q e f hk pp qq op _ pq he hf t V C X Y z
  have hp : 3 ≤ p := by
    have := pp.two_le
    have := Nat.odd_iff.mp op
    omega
  have hq : 3 ≤ q := by omega
  apply False.elim
  apply TwoOddPowers.signed_impossible (k:=k) (e:=e) (f:=f) hk pp qq hp pq (by omega) (by omega)
  dsimp only [V,C,t,X,Y] at z
  rw [OMA.R_OeisA245212_conjecture_R1_H2_R1_H1_R2_H1_R1.weight_eq hp he,
      OMA.R_OeisA245212_conjecture_R1_H2_R1_H1_R2_H1_R1.weight_eq hq hf] at z
  push_cast [Int.ofNat_sub (Nat.one_le_pow (k+1) 2 (by decide))] at z
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_mul,
    Nat.cast_sum] using z
