import OMAReductions.R_mo_181683_R2
import Mathlib

/-!
An alternative to the defect sieve of @AndrewG179. Write s = 2d + h and
k = (d⁴ - 1) / (4(s+d)²s). The first transform T = d² - 2ks satisfies
(T-1)(T+1) = 4s²k(s+2d+k). We separate two arithmetic problems.

* If T is a square, two integral remainders bound the half-gap x in terms
  of k alone. For fixed k only divisors y of x⁴ - 1 need to be tested.
* Otherwise split the consecutive integers (T±1)/2. Each ordered coprime
  factorization mn of s²k admits at most one positive pair X,Y in the
  indicated short intervals with nY-mX=1. The final test eliminates d.

Credit: @soyo-seoul. Both resulting problems remain open.
-/

namespace OMA.R_mo_181683_R2_H2_R2

def H1 : Prop := ∀ k x y : ℤ, 2 ≤ k → k < x → x^2 < 3*k^5 → 35*x < y →
    (x+y)^2 < 140000*k^11 → y ∣ x^4-1 → x ∣ y^4-1 → k ∣ 2*x*y →
    k*(2048+2*(x+y)) < 2*x*y →
    k^2*((x+y)^4-1) ≠ 8*x*y*(k*(x+y)+2*x*y)^2

def H2 : Prop := ∀ s k m n X Y : ℤ, 0 < s → 0 < k → 144*k < s →
    0 < m → 0 < n → 0 < X → 0 < Y → Odd n →
    s^2*k = m*n → n*Y-m*X = 1 → 8*k*Y < m → 8*k*X < n →
    4 ≤ X*Y-s-k → X*Y-s-k < s-2048 →
    (∀ l : ℤ, 2*n*Y-1 ≠ l^2) →
    (X*Y-s-k)^2 ≠ 4*(2*n*Y-1+2*s*k)

theorem short_unique {m n X Y X' Y' : ℤ} (nn : 0 < n)
    (a : n*Y-m*X = 1) (b : n*Y'-m*X' = 1)
    (x : 0 < X) (x' : 0 < X') (hx : X < n) (hx' : X' < n) :
    X = X' ∧ Y = Y' := by
  have e : X-X' = n*(X*Y'-X'*Y) := by linear_combination X'*a - X*b
  have eq : X = X' := by
    rcases lt_trichotomy (X*Y'-X'*Y) 0 with h|h|h
    · nlinarith only [e,x,hx',mul_le_mul_of_nonneg_left (show X*Y'-X'*Y ≤ -1 by omega) nn.le]
    · rw [h,mul_zero] at e; omega
    · nlinarith only [e,x',hx,mul_le_mul_of_nonneg_left (show 1 ≤ X*Y'-X'*Y by omega) nn.le]
  subst X'
  exact ⟨rfl, mul_left_cancel₀ nn.ne' (by linarith)⟩

set_option maxHeartbeats 1800000 in
theorem gap {d s k l : ℤ} (hd : 2 ≤ d) (hs : 2*d < s) (hk : 0 < k) (hl : 0 ≤ l)
    (he : d^4-1 = 4*(s+d)^2*s*k) (ht : d^2-2*k*s = l^2) :
    2*k < d-l ∧ 18*(d-l) < d ∧ 7*(d-l)^3 < 2*k^2*d ∧
    2 ∣ d-l ∧
    2*k^2*(d^4-1) = (d-l)*(2*d-(d-l))*(2*d*(k+(d-l))-(d-l)^2)^2 := by
  let j := d-l
  have hd' : 0 < d := by omega
  have hs' : 0 < s := by omega
  have hj : 0 < j := by
    dsimp [j]
    nlinarith [mul_pos hk hs']
  have hz : j*(2*d-j) = 2*k*s := by dsimp [j]; linear_combination ht
  have h1 : 2*k < j := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 2*d by omega)
    nlinarith [mul_lt_mul_of_pos_left hs hk]
  have h2 : 18*j < d := by
    have ha : 36*k*s < d^2 := by
      apply lt_of_mul_lt_mul_right _ (sq_nonneg d)
      have hb : 9*d^2 < (s+d)^2 := by nlinarith
      linarith only [he,mul_lt_mul_of_pos_right hb (show 0 < 4*s*k by positivity)]
    apply lt_of_mul_lt_mul_right _ hd'.le
    have hb : j*d ≤ j*(2*d-j) := mul_le_mul_of_nonneg_left (by dsimp [j]; omega) hj.le
    linarith only [ha,hb,hz]
  have he' : 2*k^2*(d^4-1) = j*(2*d-j)*(2*d*(k+j)-j^2)^2 := by
    have hp : 2*d*(k+j)-j^2 = 2*k*(s+d) := by linear_combination hz
    rw [hp,hz,he]
    ring
  have h3 : 7*j^3 < 2*k^2*d := by
    have h0 : 0 < 2*d-j := by omega
    have h4 : 7*d^3 < (2*d-j)^3 := by
      have hc := pow_lt_pow_left₀ (show 35*d < 18*(2*d-j) by omega)
        (show 0 ≤ 35*d by omega) (show (3 : ℕ) ≠ 0 by decide)
      linarith only [hc, show 0 < d^3 by positivity]
    have h5 : (j*(2*d-j))^2 < (2*d*(k+j)-j^2)^2 := by
      exact pow_lt_pow_left₀ (by nlinarith [mul_pos hd' hk]) (by positivity) (by decide)
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ d^3 by positivity)
    linarith only [he',mul_lt_mul_of_pos_left h4 (show 0 < j^3 by positivity),
      mul_lt_mul_of_pos_left h5 (show 0 < j*(2*d-j) by positivity),sq_nonneg k]
  have h4 : 2 ∣ j := by
    have hb : (2 : ℤ) ∣ j^2 := ⟨j*d-k*s,by linear_combination -hz⟩
    exact Int.prime_two.dvd_of_dvd_pow hb
  exact ⟨h1,h2,h3,h4,he'⟩

set_option maxHeartbeats 1800000 in
theorem residual {d k j : ℤ} (he : 2*k^2*(d^4-1) = j*(2*d-j)*(2*d*(k+j)-j^2)^2) :
    (8*j*(k+j)^2 - 2*k^2*d - (3*j-2*k)*k^2) * d^2 * (2*d-3*j+2*k) =
    (25*j^2+4*k*j+4*k^2)*k^2*d^2 - (12*j^5+8*k*j^4)*d + 2*j^6 - 4*k^2 := by
  linear_combination -2*he

set_option maxHeartbeats 1800000 in
theorem bound {d k j : ℤ} (hk : 0 < k) (h1 : 2*k < j) (h2 : 18*j < d)
    (h3 : 7*j^3 < 2*k^2*d) (h4 : 2 ∣ j)
    (he : 2*k^2*(d^4-1) = j*(2*d-j)*(2*d*(k+j)-j^2)^2) :
    2 ≤ (8*j*(k+j)^2 - 2*k^2*d - (3*j-2*k)*k^2) ∧ 5*(8*j*(k+j)^2 - 2*k^2*d - (3*j-2*k)*k^2)*j < 24*k^4 := by
  have hd : 0 < d := by omega
  have hj : 0 < j := by omega
  have eq := residual he
  have lo : 0 < (8*j*(k+j)^2 - 2*k^2*d - (3*j-2*k)*k^2) := by
    have ha : (12*j^5+8*k*j^4)*d < 16*j^5*d := by
      linarith only [mul_lt_mul_of_pos_right h1 (show 0 < j^4*d by positivity)]
    have hb : 16*j^5*d < 5*j^2*k^2*d^2 := by
      linarith only [mul_lt_mul_of_pos_right h3 (show 0 < j^2*d by positivity),
        show 0 < j^2*k^2*d^2 by positivity]
    have hc : 4*k^2 < 20*j^2*k^2*d^2 := by
      have hx : 1 ≤ j^2*d^2 := by
        have hx' : 0 < j^2*d^2 := by positivity
        omega
      linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg k), show 0 < k^2 by positivity]
    apply pos_of_mul_pos_left _ (show 0 ≤ d^2*(2*d-3*j+2*k) by
      exact mul_nonneg (sq_nonneg d) (by omega))
    linarith only [eq,ha,hb,hc,show 0 < j^6 by positivity,show 0 < k^3*j*d^2 by positivity,
      show 0 < k^4*d^2 by positivity]
  have hi : (8*j*(k+j)^2 - 2*k^2*d - (3*j-2*k)*k^2) * (2*d-3*j+2*k) < 28*j^2*k^2 := by
    have ha : 25*j^2+4*k*j+4*k^2 < 28*j^2 := by nlinarith
    apply lt_of_mul_lt_mul_right _ (sq_nonneg d)
    linarith only [eq,mul_lt_mul_of_pos_right ha (show 0 < k^2*d^2 by positivity),
      mul_lt_mul_of_pos_right h2 (show 0 < j^5 by positivity),show 0 < k*j^4*d by positivity,
      show 0 < j^6 by positivity,sq_nonneg k]
  constructor
  · obtain ⟨a,ha⟩ := h4
    have hdiv : 2 ∣ (8*j*(k+j)^2 - 2*k^2*d - (3*j-2*k)*k^2) := by
      refine ⟨4*j*(k+j)^2-k^2*d-(3*a-k)*k^2,?_⟩
      rw [ha]; ring
    omega
  · have hu : 5*(8*j*(k+j)^2 - 2*k^2*d - (3*j-2*k)*k^2)*d < 84*j^2*k^2 := by
      linarith only [hi,mul_lt_mul_of_pos_left (show 5*d < 3*(2*d-3*j+2*k) by omega) lo]
    apply lt_of_mul_lt_mul_right _ hd.le
    linarith only [mul_lt_mul_of_pos_right hu hj,mul_lt_mul_of_pos_right h3 (show 0 < k^2 by positivity)]

/- Height bound on all putative first steps, even without a new integral quotient. -/
set_option maxHeartbeats 1800000 in
theorem first {d s k l : ℤ} (hd : 2 ≤ d) (hs : 2*d < s) (hk : 0 < k) (hl : 0 ≤ l)
    (he : d^4-1 = 4*(s+d)^2*s*k) (ht : d^2-2*k*s = l^2) :
    2 ≤ k ∧ 5*(d-l) < 12*k^4 ∧ d < 125*k^10 := by
  obtain ⟨h1,h2,h3,h4,eq⟩ := gap hd hs hk hl he ht
  let j := d-l
  have hj : 0 < j := by dsimp [j]; omega
  obtain ⟨lo,hi⟩ := bound hk h1 h2 h3 h4 eq
  have hb : 5*j < 12*k^4 := by
    change 5*(8*j*(k+j)^2 - 2*k^2*d - (3*j-2*k)*k^2)*j < 24*k^4 at hi
    linarith only [hi,mul_le_mul_of_nonneg_right lo hj.le]
  have hupper : k^2*d < 9*j^3 := by
    have ha : 4*(k+j)^2 < 9*j^2 := by
      change 2*k < j at h1
      nlinarith
    have hc : 0 < (3*j-2*k)*k^2 :=
      mul_pos (by change 2*k < j at h1; omega) (by positivity)
    change 2 ≤ (8*j*(k+j)^2 - 2*k^2*d - (3*j-2*k)*k^2) at lo
    linarith only [lo,hc,mul_lt_mul_of_pos_left ha hj]
  refine ⟨?_,hb,?_⟩
  · by_contra! hk'
    have : k = 1 := by omega
    subst k
    norm_num at hb
    dsimp [j] at hb
    omega
  · have hp := pow_lt_pow_left₀ hb (by positivity) (show (3 : ℕ) ≠ 0 by decide)
    apply lt_of_mul_lt_mul_left _ (sq_nonneg k)
    linarith only [hupper,hp,show 0 < k^12 by positivity]

set_option maxHeartbeats 1800000 in
lemma second {d k j : ℤ}
    
    (he : 2*k^2*(d^4-1) = j*(2*d-j)*(2*d*(k+j)-j^2)^2)
    {q : ℤ} (hq : j^4-16 = (2*d-j)*q) :
    (14*(8*j*(k+j)^2 - 2*k^2*d - (3*j-2*k)*k^2) - 88*q + 11*k^2*j - 22*k^3)*(2*d-j)*d^2 =
    (184*k*j^4+25*k^2*j^3+17*k^3*j^2-10*k^4*j)*d +
    12*k^4*d^2 + ((17*j-6*k)*d - (21*j^2-5*k*j))*(8*j*(k+j)^2 - 2*k^2*d - (3*j-2*k)*k^2)*d +
    1408*d^2 + 28*(j^6-2*k^2) := by
  linear_combination -28*he + 88*d^2*hq

set_option maxHeartbeats 1800000 in
lemma second_bound {d k j q : ℤ}
    (hk : 2 ≤ k) (h1 : 2*k < j) (h2 : 18*j < d)
    (h3 : 7*j^3 < 2*k^2*d) (h4 : 2 ∣ j)
    (he : 2*k^2*(d^4-1) = j*(2*d-j)*(2*d*(k+j)-j^2)^2)
    (hq : j^4-16 = (2*d-j)*q) :
    j^2 < 12*k^5 := by
  have hk' : 0 < k := by omega
  have hj : 0 < j := by omega
  have hd : 0 < d := by omega
  let D := (8*j*(k+j)^2 - 2*k^2*d - (3*j-2*k)*k^2)
  let Z := 14*D - 88*q + 11*k^2*j - 22*k^3
  have hE : Z*(2*d-j)*d^2 =
    (184*k*j^4+25*k^2*j^3+17*k^3*j^2-10*k^4*j)*d +
    12*k^4*d^2 + ((17*j-6*k)*d - (21*j^2-5*k*j))*D*d +
    1408*d^2 + 28*(j^6-2*k^2) := second he hq
  obtain ⟨hD,hD'⟩ : 2 ≤ D ∧ 5*D*j < 24*k^4 := bound hk' h1 h2 h3 h4 he
  have hD0 : 0 < D := by omega
  have hLo : 2 ≤ Z := by
    have ha : 0 < (184*k*j^4+25*k^2*j^3+17*k^3*j^2-10*k^4*j)*d := by
      apply mul_pos _ hd
      linarith only [mul_lt_mul_of_pos_left h1 (show 0 < k^3*j by positivity),
        show 0 < k*j^4 by positivity,show 0 < k^2*j^3 by positivity,show 0 < k^3*j^2 by positivity]
    have hb : 0 < ((17*j-6*k)*d - (21*j^2-5*k*j))*D*d := by
      refine mul_pos (mul_pos ?_ hD0) hd
      linarith only [mul_lt_mul_of_pos_right h1 hd,mul_lt_mul_of_pos_right h2 hj,
        show 0 < j^2 by positivity,show 0 < k*j by positivity]
    have hc : 0 < Z := by
      apply pos_of_mul_pos_left _ (show 0 ≤ (2*d-j)*d^2 from mul_nonneg (by omega) (sq_nonneg d))
      have hp : k^2 < d^2 := pow_lt_pow_left₀ (by omega) hk'.le (by decide)
      linarith only [hE,hp,ha,hb,show 0 < k^4*d^2 by positivity, show 0 < j^6 by positivity,
        sq_nonneg d]
    obtain ⟨a,ha⟩ := h4
    have hh : 2 ∣ Z := by
      refine ⟨7*D-44*q+11*k^2*a-11*k^3,?_⟩
      unfold Z
      rw [ha]; ring
    omega
  have hHi : Z*(2*d-j) < 150*k^3*j := by
    have ha : (184*k*j^4+25*k^2*j^3+17*k^3*j^2-10*k^4*j)*d < 60*k^3*j*d^2 := by
      linarith only [mul_lt_mul_of_pos_right h1 (show 0 < k*j^3*d by positivity),
        mul_lt_mul_of_pos_right h1 (show 0 < k^2*j^2*d by positivity),
        mul_lt_mul_of_pos_right h3 (show 0 < k*j*d by positivity),
        show 0 < k^4*j*d by positivity,show 0 < k*j^4*d by positivity]
    have hb : ((17*j-6*k)*d - (21*j^2-5*k*j))*D*d < 43*k^3*j*d^2 := by
      linarith only [mul_lt_mul_of_pos_right hD' (show 0 < d^2 by positivity),
        mul_lt_mul_of_pos_right h1 (show 0 < j*D*d by positivity),
        mul_lt_mul_of_pos_right h1 (show 0 < k^3*d^2 by positivity),
        show 0 < k*D*d^2 by positivity,show 0 < j^2*D*d by positivity,show 0 < k^4*d^2 by positivity]
    have hc : 1408*d^2 < 36*k^3*j*d^2 := by
      have hu : 8 ≤ k^3 := by simpa using pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) hk 3
      have hv : 40 ≤ k^3*j := by nlinarith [show 5 ≤ j by omega]
      linarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg d),show 0 < d^2 by positivity]
    have hd' : 28*j^6 < 3*k^4*d^2 := by
      have hx := pow_lt_pow_left₀ h3 (by positivity) (show (2:ℕ) ≠ 0 by decide)
      linarith only [hx,show 0 < k^4*d^2 by positivity]
    apply lt_of_mul_lt_mul_right _ (sq_nonneg d)
    linarith only [hE,ha,hb,hc,hd',sq_nonneg k,
      mul_lt_mul_of_pos_right h1 (show 0 < k^3*d^2 by positivity),show 0 < k^4*d^2 by positivity]
  have hFin : 13*j^3 < 150*k^5*j := by
    have hq' : 2*(2*d-j) < 150*k^3*j := by
      linarith only [hHi,mul_le_mul_of_nonneg_right hLo (show 0 ≤ 2*d-j by omega)]
    linarith only [h3,mul_lt_mul_of_pos_right hq' (show 0 < k^2 by positivity),
      mul_lt_mul_of_pos_right h2 (show 0 < k^2 by positivity),show 0 < j^3 by positivity]
  apply lt_of_mul_lt_mul_right _ hj.le
  linarith only [hFin,show 0 < k^5*j by positivity]

/- Effective bound for the entire square branch, without divisibility conditions on the next quotient. -/
set_option maxHeartbeats 1800000 in
theorem height {d s k l : ℤ} (hd : 2 ≤ d) (hs : 2*d < s) (hk : 0 < k) (hl : 0 ≤ l)
    (he : d^4-1 = 4*(s+d)^2*s*k) (ht : d^2-2*k*s = l^2) :
    2 ≤ k ∧ (d-l)^2 < 12*k^5 ∧ d^2 < 140000*k^11 := by
  let j := d-l
  obtain ⟨h1,h2,h3,h4,eq⟩ := gap hd hs hk hl he ht
  have hk2 := (first hd hs hk hl he ht).1
  have hj : 0 < j := by dsimp [j]; omega
  have hz : j*(2*d-j) = 2*k*s := by dsimp [j]; linear_combination ht
  have hq : (2*d-j) ∣ j^4-16 := by
    refine ⟨32*j*(s+d)^2 - (j+2*d)*(j^2+4*d^2),?_⟩
    linear_combination 16*he - 32*(s+d)^2*hz
  obtain ⟨q,hq⟩ := hq
  have hb : j^2 < 12*k^5 := second_bound hk2 h1 h2 h3 h4 eq hq
  have hupper : k^2*d < 9*j^3 := by
    have ha : 4*(k+j)^2 < 9*j^2 := by
      change 2*k < j at h1
      nlinarith
    have hc : 0 < (3*j-2*k)*k^2 :=
      mul_pos (by change 2*k < j at h1; omega) (by positivity)
    have lo : 2 ≤ (8*j*(k+j)^2 - 2*k^2*d - (3*j-2*k)*k^2) := (bound hk h1 h2 h3 h4 eq).1
    linarith only [lo,hc,mul_lt_mul_of_pos_left ha hj]
  refine ⟨hk2,hb,?_⟩
  have hp := pow_lt_pow_left₀ hb (sq_nonneg j) (show (3 : ℕ) ≠ 0 by decide)
  have hu := pow_lt_pow_left₀ hupper (show 0 ≤ k^2*d by
    exact mul_nonneg (sq_nonneg k) (by omega)) (show (2 : ℕ) ≠ 0 by decide)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ k^4 by positivity)
  linarith only [hp,hu,show 0 < k^15 by positivity]

set_option maxHeartbeats 1800000 in
theorem split {d s k : ℤ} (hd : 2 ≤ d) (hs : 2*d ≤ s) (hk : 1 ≤ k)
    (eq : d^4-1 = 4*(s+d)^2*s*k) :
    ∃ m n X Y : ℤ, 0 < m ∧ 0 < n ∧ 0 < X ∧ 0 < Y ∧
      s^2*k = m*n ∧ d^2-1-2*s*k = 2*m*X ∧ d^2+1-2*s*k = 2*n*Y ∧
      s+2*d+k = X*Y ∧ n*Y-m*X = 1 ∧ Odd n ∧
      8*k*Y < m ∧ 8*k*X < n := by
  have sp : 0 < s := by omega
  have kp : 0 < k := hk
  obtain ⟨u,hu⟩ : ∃ u : ℤ, d^2 = 2*u+1 := by
    rcases Int.even_or_odd (d^2) with ⟨u,hu⟩ | ⟨u,hu⟩
    · have H : 4*(u^2-(s+d)^2*s*k) = 1 := by
        rw [show d^4 = (d^2)^2 by ring,hu] at eq
        linarith only [eq]
      omega
    · exact ⟨u,hu⟩
  let z := u-s*k
  have he : z*(z+1) = s^2*k*(s+2*d+k) := by
    apply mul_left_cancel₀ (by norm_num : (4:ℤ) ≠ 0)
    unfold z
    linear_combination eq - (d^2+2*u+1-4*s*k)*hu
  have skp : 0 < s^2*k := by positivity
  obtain ⟨m,n,hm,hn,hmn⟩ := dvd_mul.mp (show s^2*k ∣ z*(z+1) from ⟨_,he⟩)
  obtain ⟨m,n,mp,hm,hn,hmn⟩ : ∃ m n : ℤ, 0 < m ∧ m ∣ z ∧ n ∣ z+1 ∧ s^2*k = m*n := by
    by_cases h : 0 < m
    · exact ⟨m,n,h,hm,hn,hmn⟩
    · have h0 : m ≠ 0 := by intro h; rw [h,zero_mul] at hmn; omega
      exact ⟨-m,-n,by omega,by simpa,by simpa,by simpa using hmn⟩
  have np : 0 < n := pos_of_mul_pos_right (hmn ▸ skp : 0 < m*n) mp.le
  obtain ⟨X,hX⟩ := hm
  obtain ⟨Y,hY⟩ := hn
  have hx : d^2-1-2*s*k = 2*m*X := by unfold z at hX; linarith only [hu,hX]
  have hy : d^2+1-2*s*k = 2*n*Y := by unfold z at hY; linarith only [hu,hY]
  have adj : n*Y-m*X=1 := by linarith only [hX,hY]
  have ht : s+2*d+k = X*Y := by
    apply mul_left_cancel₀ skp.ne'
    rw [← he, hmn, hY, hX]
    ring
  have small : 4*s*k < d^2 := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg d)
    have hl := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by omega : 0 ≤ d) (show d ≤ s+d by omega) 2)
      (show 0 ≤ 4*s*k by positivity)
    linarith only [eq,hl]
  have xp : 0 < X := by
    apply pos_of_mul_pos_right _ (by positivity : 0 ≤ 2*m)
    linarith only [hx,small,show 1 ≤ s*k by exact one_le_mul_of_one_le_of_one_le sp hk]
  have yp : 0 < Y := pos_of_mul_pos_right (by linarith only [ht,hd,sp,hk] : 0 < X*Y) xp.le
  have on : Odd n := by
    by_contra h
    obtain ⟨q,hq⟩ := Int.not_odd_iff_even.mp h
    have es : Even (s*k) := by
      have ev : Even (s^2*k) := hmn.symm ▸ (show Even (m*n) from (show Even n from ⟨q,hq⟩).mul_left _)
      rcases Int.even_or_odd s with se | so
      · exact se.mul_right _
      rcases Int.even_or_odd k with ke | ko
      · exact ke.mul_left _
      exact False.elim (Int.not_even_iff_odd.mpr ((show Odd (s^2) from so.pow).mul ko) ev)
    obtain ⟨w,hw⟩ := es
    rcases Int.even_or_odd d with ⟨t,ht'⟩ | ⟨t,ht'⟩
    · rw [ht'] at hu
      have : 2*(u-2*t^2) = -1 := by linarith only [hu]
      omega
    · rw [ht', mul_assoc 2 s k, hw, hq] at hy
      have : 4*(t^2+t-w-q*Y) = -2 := by linarith only [hy]
      omega
  have big : 8*k*Y < m := by
    apply lt_of_mul_lt_mul_right _ np.le
    rw [← hmn]
    have hs' := pow_le_pow_left₀ (by omega : 0 ≤ 2*d) hs 2
    have hlt : 8*Y*n < s^2 := by
      linarith only [hs',hy,show 1 ≤ s*k by exact one_le_mul_of_one_le_of_one_le sp hk]
    linarith only [mul_lt_mul_of_pos_right hlt kp]
  have big' : 8*k*X < n := by
    apply lt_of_mul_lt_mul_right _ mp.le
    rw [mul_comm n m, ← hmn]
    have hs' := pow_le_pow_left₀ (by omega : 0 ≤ 2*d) hs 2
    have hlt : 8*X*m < s^2 := by linarith only [hs',hx,show 0 < s*k by positivity]
    linarith only [mul_lt_mul_of_pos_right hlt kp]
  exact ⟨m,n,X,Y,mp,np,xp,yp,hmn,hx,hy,ht,adj,on,big,big'⟩

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → OMA.R_mo_181683_R2.H2 := by
  intro sq ns h d hh hd _ _ _ bad
  obtain ⟨k,hk⟩ := bad
  let s := 2*d+h
  have hs : 2*d+2048 < s := by unfold s; omega
  have sp : 0 < s := by omega
  have he : d^4-1 = 4*(s+d)^2*s*k := by rw [hk]; unfold s; ring
  have dp : 0 < d := by omega
  have kp : 0 < k := pos_of_mul_pos_right
    (by rw [← he]; exact sub_pos.mpr (one_lt_pow₀ (by omega) (by decide)))
    (by positivity : 0 ≤ 4*(s+d)^2*s)
  by_cases caseSq : ∃ l : ℤ, d^2-2*k*s = l^2
  · obtain ⟨l,hl⟩ := caseSq
    have ht : d^2-2*k*s = |l|^2 := by rwa [sq_abs]
    obtain ⟨hk2,bx,bd⟩ := height hd (by omega) kp (abs_nonneg l) he ht
    obtain ⟨hj,hj',_,⟨x,hx⟩,_⟩ := gap hd (by omega) kp (abs_nonneg l) he ht
    let y := d-x
    have sum : d = x+y := by unfold y; ring
    have rel : 2*x*y = k*s := by
      rw [show |l| = d-2*x by omega] at ht
      unfold y; linarith
    have mul : (x+y)^4-1 = 8*x*y*(s+d)^2 := by
      rw [← sum]
      linear_combination he - 4*(s+d)^2*rel
    have dy : y ∣ x^4-1 := by
      refine ⟨8*x*(s+d)^2 - (2*x+y)*((x+y)^2+x^2),?_⟩
      linear_combination mul
    have dx : x ∣ y^4-1 := by
      refine ⟨8*y*(s+d)^2 - (x+2*y)*((x+y)^2+y^2),?_⟩
      linear_combination mul
    rw [hx] at bx
    apply sq k x y hk2 (by omega) (by linarith) (by omega) (by rwa [← sum]) dy dx ⟨s,rel⟩
      (by rw [rel,← sum]; exact mul_lt_mul_of_pos_left (by omega) kp)
    rw [mul,show k*(x+y)+2*x*y = k*(s+d) by rw [rel, ← sum]; ring]
    ring
  · obtain ⟨m,n,X,Y,mp,np,xp,yp,hmn,_,hy,ht,adj,on,bl,br⟩ :=
      split hd (by omega) kp he
    have small : 72*k < d := by
      have b₁ : 9*d^2 ≤ (s+d)^2 := by nlinarith
      have b₂ : 18*d^3 ≤ (s+d)^2*s := by
        linarith only [mul_le_mul_of_nonneg_right b₁ sp.le,
          mul_le_mul_of_nonneg_left (show 2*d ≤ s by omega) (sq_nonneg d)]
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ d^3 by positivity)
      linarith only [he,mul_le_mul_of_nonneg_right b₂ kp.le]
    apply ns s k m n X Y sp kp (by omega) mp np xp yp on hmn adj bl br
      (by omega) (by omega) (fun l el => caseSq ⟨l,by linarith⟩)
    rw [show X*Y-s-k = 2*d by omega]
    linarith

end OMA.R_mo_181683_R2_H2_R2
