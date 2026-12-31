import OMAReductions.R_mo_181683_R1_H2_R1_H3_R1_H1_R1

-- Reduction of mo-181683.R1.H2.R1.H3.R1.H1.R1.H4
-- Credit: @PythonProgrammer77

/-!
# Two successive divisor tests for MO 181683

Use the endpoint coordinates in the reduction by @pankajarm to recover
d = r-s and k. The split of the two neighbors of d² goes back to the
ancestor R1.H2.R1 by @pmaster. See also the simultaneous Pell analysis
by @TheBeems and the difference searches of @perturbedmuffin.

Orient r = ab so that m is the smaller of the two cofactors, writing
d²+e = 2a²m and d²-e = 2b²n. The quotient h = m(b²-m)/(r-d) is integral.
The estimate k h³ d² < 11 m⁶ leaves finitely many h and d for any fixed m.
Moreover b must divide m⁴-e h², and the complementary divisor c must
satisfy b ∣ c²-4m⁷. Both tests come before any search for d. The final
conditions are a quadratic and a divisibility test that preserves the
integral radius. The lemma recover checks the converse algebra.

The two remaining statements differ by the sign e. Neither has an
a priori upper bound on m. The formal proof uses no numerical search.

Source https://mathoverflow.net/questions/181683
-/
namespace OMA.R_mo_181683_R1_H2_R1_H3_R1_H1_R1_H4_R1

lemma split_square (r w : ℤ) (hw : 0 < w)
    (h : r^2 ∣ w*(w+1)) :
    ∃ a b m n : ℤ, r = a*b ∧ w = a^2*m ∧ w+1 = b^2*n ∧ 0 < m ∧ 0 < n := by
  have h1 : r ∣ w*(w+1) := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) h
  obtain ⟨a,b,ha,hb,hrab⟩ := dvd_mul.mp h1
  have ha' : a^2 ∣ w*(w+1) := dvd_trans (pow_dvd_pow_of_dvd (show a ∣ r by
    rw [hrab]; exact dvd_mul_right _ _) 2) h
  have hb' : b^2 ∣ w*(w+1) := dvd_trans (pow_dvd_pow_of_dvd (show b ∣ r by
    rw [hrab]; exact dvd_mul_left _ _) 2) h
  have da : a^2 ∣ w := by
    have e := dvd_sub ha' (pow_dvd_pow_of_dvd ha 2)
    rwa [show w*(w+1)-w^2 = w by ring] at e
  have db : b^2 ∣ w+1 := by
    have e := dvd_sub (pow_dvd_pow_of_dvd hb 2) hb'
    rwa [show (w+1)^2-w*(w+1) = w+1 by ring] at e
  obtain ⟨m,hm⟩ := da
  obtain ⟨n,hn⟩ := db
  refine ⟨a,b,m,n,hrab,hm,hn,?_,?_⟩
  · by_contra! ht
    linarith only [hw,hm,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) ht]
  · by_contra! ht
    linarith only [hw,hn,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) ht]

lemma factors (d r k : ℤ) (hd : 73 ≤ d) (hr : 3*d ≤ r)
    (h : d^4-1 = 4*k*r^2*(r-d)) :
    ∃ a b m n : ℤ, r = a*b ∧ d^2-1 = 2*a^2*m ∧ d^2+1 = 2*b^2*n ∧
      0 < m ∧ 0 < n ∧ m*n = k*(r-d) := by
  obtain ⟨w,hw⟩ : (2:ℤ) ∣ d^2-1 := by
    have he : (2:ℤ) ∣ (d^2-1)^2 := by
      refine ⟨2*k*r^2*(r-d) - (d^2-1),?_⟩
      linear_combination h
    exact Int.prime_two.dvd_of_dvd_pow he
  have hpos : 0 < w := by nlinarith
  have he : w*(w+1) = r^2 * (k*(r-d)) := by
    apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    linear_combination h - (d^2+1+2*w)*hw
  obtain ⟨a,b,m,n,hab,ha,hb,hm,hn⟩ := split_square r w hpos ⟨_,he⟩
  refine ⟨a,b,m,n,hab,by linarith,by linarith,hm,hn,?_⟩
  have rr : 0 < r := by omega
  apply mul_left_cancel₀ (show r^2 ≠ 0 by positivity)
  rw [← he]
  calc
    _ = (a*b)^2*(m*n) := by rw [hab]
    _ = _ := by linear_combination -(w+1)*ha - (a^2*m)*hb

lemma small (d r k m n : ℤ) (hd : 73 ≤ d) (hr : 3*d ≤ r)
    (hm : 0 < m) (hmn : m ≤ n) (he : m*n = k*(r-d))
    (h : d^4-1 = 4*k*r^2*(r-d)) : 6*m < d := by
  by_contra! bad
  have h1 : d^2 ≤ 36*(m*n) := by
    nlinarith only [mul_nonneg (show 0 ≤ m by omega) (sub_nonneg.mpr hmn),
      mul_nonneg (show 0 ≤ 6*m-d by omega) (show 0 ≤ 6*m+d by omega)]
  have h2 : 9*d^2 ≤ r^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ r-3*d by omega) (show 0 ≤ r+3*d by omega)]
  have hn : 0 < n := by omega
  have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
  rw [he] at h3
  nlinarith only [h3,h]

lemma big_factor (d r m b e : ℤ) (hd : 73 ≤ d) (hr : 3*d ≤ r)
    (hm : 0 < m) (he : e ≤ 1) (hid : b^2*(d^2+e) = 2*m*r^2) :
    17*m < b^2 := by
  have h2 : 9*d^2 ≤ r^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ r-3*d by omega) (show 0 ≤ r+3*d by omega)]
  by_contra! bad
  have hx := mul_le_mul_of_nonneg_left h2 hm.le
  have hb := mul_le_mul_of_nonneg_left (show d^2+e ≤ d^2+1 by omega) (sq_nonneg b)
  have ha := mul_le_mul_of_nonneg_right bad (show 0 ≤ d^2+1 by positivity)
  have hc := mul_lt_mul_of_pos_left (show 17*(d^2+1) < 18*d^2 by nlinarith) hm
  nlinarith only [hx,hb,ha,hc,hid]

lemma cross (d r k a b m n : ℤ) (hab : r = a*b)
    (hmn : m*n = k*(r-d)) (hsub : b^2*n + a^2*m = d^2)
    (h : d^4-1 = 4*k*r^2*(r-d)) :
    (r-d) ∣ m*(b^2-m) := by
  have co : IsCoprime r (r-d) := by
    exact ⟨d^3,-(d^3+4*k*r^2),by linear_combination h⟩
  have ca : IsCoprime a (r-d) :=
    co.of_isCoprime_of_dvd_left (by rw [hab]; exact dvd_mul_right _ _)
  have ca2 : IsCoprime (r-d) (a^2) := (IsCoprime.pow_left ca).symm
  apply ca2.dvd_of_dvd_mul_left
  refine ⟨m*(r+d)+b^2*k,?_⟩
  linear_combination -m*(r+a*b)*hab + b^2*hmn - m*hsub

lemma cubic_bound (d r k m h e : ℤ)
    (hd : 73 ≤ d) (hr : 3*d ≤ r) (hk : 0 < k)
    (hm : 0 < m) (hh : 0 < h) (he : -1 ≤ e)
    (main_eq : d^4-1 = 4*k*r^2*(r-d))
    (rel : h*(r-d)*(d^2+e) = m^2*(2*r^2-d^2-e)) :
    k*h^3*d^2 < 11*m^6 ∧ h < m^2 := by
  have dp : 0 < d := by omega
  have rp : 0 < r := by omega
  have low : 99*d^2 < 100*(d^2+e) := by nlinarith
  have high : 2*r ≤ 3*(r-d) := by omega
  have pos : 0 < d^2+e := by nlinarith
  have lin : 33*h*d^2 < 100*m^2*r := by
    apply lt_of_mul_lt_mul_right _ rp.le
    have x := mul_lt_mul_of_pos_left low (show 0 < h*r by positivity)
    have y := mul_le_mul_of_nonneg_right high (show 0 ≤ h*(d^2+e) by positivity)
    have z := mul_pos (show 0 < m^2 by positivity) pos
    nlinarith only [x,y,z,rel]
  have r3 : 8*k*r^3 < 3*d^4 := by
    nlinarith only [main_eq,mul_le_mul_of_nonneg_right high (show 0 ≤ k*r^2 by positivity)]
  have cube : (33*h*d^2)^3 < (100*m^2*r)^3 := by gcongr
  have res : k*h^3*d^2 < 11*m^6 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ d^4 by positivity)
    have x := mul_lt_mul_of_pos_left cube hk
    have y := mul_lt_mul_of_pos_left r3 (show 0 < m^6 by positivity)
    have z : 0 < m^6*d^4 := by positivity
    linarith only [x,y,z]
  refine ⟨res,?_⟩
  by_contra! hf
  have hc : (m^2)^3 ≤ h^3 := by gcongr
  have ht : 0 ≤ (k-1)*d^2 := mul_nonneg (by omega) (sq_nonneg _)
  have kc : 11 ≤ k*d^2 := by nlinarith
  nlinarith only [mul_le_mul hc kc (by decide) (by positivity),res]

/-- The complementary factor has to pass two successive divisor tests,
both of which are independent of the difference d. -/
lemma divisor_tests (d r a b m n h e : ℤ)
    (hab : r = a*b) (ha : d^2+e = 2*a^2*m) (hb : d^2-e = 2*b^2*n)
    (hc : m*(b^2-m) = (r-d)*h) :
    ∃ c : ℤ, m^4-e*h^2 = b*c ∧ b ∣ c^2-4*m^7 := by
  let w := h*a-m*b
  have hw : h*d = m^2+b*w := by
    unfold w
    linear_combination hc + h*hab
  let c := -2*m^2*w + b*(2*n*h^2-w^2)
  have he : m^4-e*h^2 = b*c := by
    unfold c
    linear_combination h^2*hb - (h*d + m^2+b*w)*hw
  have ht : b ∣ c+2*m^2*h*a := by
    refine ⟨2*m^3+2*n*h^2-w^2,?_⟩
    unfold c w
    ring
  have hu : b ∣ m*a^2-e := by
    refine ⟨b*n,?_⟩
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination hb - ha
  refine ⟨c,he,?_⟩
  have hx : b ∣ h^2*(m*a^2-e)-(m^4-e*h^2) :=
    dvd_sub (dvd_mul_of_dvd_right hu _) ⟨c,he⟩
  have hy := dvd_add (dvd_mul_of_dvd_left ht (c-2*m^2*h*a))
    (dvd_mul_of_dvd_right hx (4*m^3))
  have eq : (c+2*m^2*h*a)*(c-2*m^2*h*a) + 4*m^3*(h^2*(m*a^2-e)-(m^4-e*h^2)) =
      c^2-4*m^7 := by ring
  rwa [eq] at hy

set_option maxHeartbeats 1500000 in
lemma orient (d r k a b m n e : ℤ)
    (hd : 73 ≤ d) (hr : 3*d ≤ r) (hk : 0 < k) (hm : 0 < m)
    (he : -1 ≤ e ∧ e ≤ 1)
    (hab : r = a*b) (ha : d^2+e = 2*a^2*m) (hb : d^2-e = 2*b^2*n)
    (h : d^4-1 = 4*k*r^2*(r-d)) (hmn : m*n = k*(r-d)) :
    ∃ h c : ℤ, 0 < h ∧ h < m^2 ∧ 17*m < b^2 ∧
      k*h^3*d^2 < 11*m^6 ∧ m^4-e*h^2 = b*c ∧ b ∣ c^2-4*m^7 ∧
      m*(b^2-m) = (r-d)*h ∧
      2*m*(h*d+m*(b^2-m))^2 = h^2*b^2*(d^2+e) ∧
      h*(d^2-e) = 2*k*b^2*(b^2-m) := by
  have hid : b^2*(d^2+e) = 2*m*r^2 := by
    rw [ha,hab]; ring
  have hl := big_factor d r m b e hd hr hm he.2 hid
  obtain ⟨l,heq⟩ := cross d r k a b m n hab hmn (by linarith) h
  have hp : 0 < l := by
    have hp' := mul_pos hm (show 0 < b^2-m by omega)
    rw [heq] at hp'
    exact pos_of_mul_pos_right hp' (by omega)
  have hrel : l*(r-d)*(d^2+e) = m^2*(2*r^2-d^2-e) := by
    linear_combination m*hid - (d^2+e)*heq
  obtain ⟨ht,hh⟩ := cubic_bound d r k m l e hd hr hk hm hp he.1 h hrel
  obtain ⟨c,hc,hb'⟩ := divisor_tests d r a b m n l e hab ha hb heq
  refine ⟨l,c,hp,hh,hl,ht,hc,hb',heq,?_,?_⟩
  · rw [heq,show l*d+(r-d)*l=r*l by ring]
    linear_combination -l^2*hid
  · apply mul_left_cancel₀ hm.ne'
    linear_combination m*l*hb + 2*b^2*l*hmn - 2*k*b^2*heq

/-- Recover the integral radius a*b and its original quartic equation.
In particular the divisibility in the two tests preserves integrality. -/
lemma recover (m h b d k e : ℤ) (he : e^2=1) (hh : 0 < h) (hb : 0 < b^2)
    (hcone : 2*h*d ≤ m*(b^2-m))
    (hd : h*b ∣ h*d+m*(b^2-m))
    (hq : 2*m*(h*d+m*(b^2-m))^2 = h^2*b^2*(d^2+e))
    (hf : h*(d^2-e) = 2*k*b^2*(b^2-m)) :
    ∃ a : ℤ, 3*d ≤ a*b ∧ d^2+e = 2*a^2*m ∧
      m*(b^2-m) = (a*b-d)*h ∧ d^4-1 = 4*k*(a*b)^2*(a*b-d) := by
  obtain ⟨a,ha⟩ := hd
  have ht : m*(b^2-m) = (a*b-d)*h := by linear_combination ha
  have hr : 3*d ≤ a*b := by
    apply le_of_mul_le_mul_left _ hh
    linarith only [hcone,ht]
  rw [ha] at hq
  have hsq : d^2+e = 2*a^2*m := by
    apply mul_left_cancel₀ (show h^2*b^2 ≠ 0 by positivity)
    linear_combination -hq
  refine ⟨a,hr,hsq,ht,?_⟩
  apply mul_left_cancel₀ hh.ne'
  linear_combination h*he + h*(d^2-e)*hsq + 2*a^2*m*hf + 4*k*(a*b)^2*ht


/-- A version of the last test useful when enumerating by m first.
The quadratic in b must have a square discriminant. -/
lemma square_test (m h a b d : ℤ) (hs : m*(b^2-m) = (a*b-d)*h) :
    (a*h)^2+4*m^3-4*m*h*d = (2*m*b-a*h)^2 := by
  linear_combination -4*m*hs

/-- The small cofactor occurs on the d²−1 side. -/
def H1 : Prop :=
  ∀ m h b c d k : ℤ, 0 < m → 0 < h → h < m^2 → 17*m < b^2 →
    m^4+h^2 = b*c → b ∣ c^2-4*m^7 →
    73 ≤ d → 6*m < d → 0 < k → k*h^3*d^2 < 11*m^6 →
    2*h*d ≤ m*(b^2-m) → h*b ∣ h*d+m*(b^2-m) →
    2*b^2 ∣ d^2+1 → 2*b^2*m ≤ d^2+1 →
    2*m*(h*d+m*(b^2-m))^2 = h^2*b^2*(d^2-1) →
    h*(d^2+1) ≠ 2*k*b^2*(b^2-m)

/-- The small cofactor occurs on the d²+1 side. -/
def H2 : Prop :=
  ∀ m h b c d k : ℤ, 0 < m → 0 < h → h < m^2 → 17*m < b^2 →
    m^4-h^2 = b*c → b ∣ c^2-4*m^7 →
    73 ≤ d → 6*m < d → 0 < k → k*h^3*d^2 < 11*m^6 →
    2*h*d ≤ m*(b^2-m) → h*b ∣ h*d+m*(b^2-m) →
    2*b^2 ∣ d^2-1 → 2*b^2*m ≤ d^2-1 →
    2*m*(h*d+m*(b^2-m))^2 = h^2*b^2*(d^2+1) →
    h*(d^2-1) ≠ 2*k*b^2*(b^2-m)

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_mo_181683_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro h₁ h₂ g r L hg hr hd _ _ _ hp hk _ heq
  obtain ⟨d,hgd⟩ := hd
  obtain ⟨k,hL⟩ := hk
  have hd' : 73 ≤ d := by omega
  have hr' : 3*d ≤ r := by omega
  have hk' : 0 < k := by omega
  have h : d^4-1 = 4*k*r^2*(r-d) := by
    rw [show L = 432*k-2*r+9*g by omega,show g = r-3*d by omega] at heq
    apply mul_left_cancel₀ (by decide : (-324:ℤ) ≠ 0)
    linear_combination heq
  obtain ⟨a,b,m,n,hab,ha,hb,hm,hn,hmn⟩ := factors d r k hd' hr' h
  rcases le_total m n with hs|hs
  · have hsm := small d r k m n hd' hr' hm hs hmn h
    obtain ⟨l,c,hl,hu,hlb,ht,hc,hdiv,hsum,hq,hfinal⟩ :=
      orient d r k a b m n (-1) hd' hr' hk' hm (by decide) hab
        (by linarith) (by linarith) h hmn
    exact h₁ m l b c d k hm hl hu hlb (by linarith) hdiv hd' hsm hk' ht
      (by nlinarith only [hsum,mul_le_mul_of_nonneg_right hr' hl.le])
      ⟨a,by rw [hsum,hab]; ring⟩ ⟨n,hb⟩
      (by rw [hb]; exact mul_le_mul_of_nonneg_left hs (by positivity))
      (by linear_combination hq) (by linear_combination hfinal)
  · rw [mul_comm m n] at hmn
    rw [mul_comm a b] at hab
    have hsn := small d r k n m hd' hr' hn hs hmn h
    obtain ⟨l,c,hl,hu,hla,ht,hc,hdiv,hsum,hq,hfinal⟩ :=
      orient d r k b a n m 1 hd' hr' hk' hn (by decide) hab hb ha h hmn
    exact h₂ n l a c d k hn hl hu hla (by linarith) hdiv hd' hsn hk' ht
      (by nlinarith only [hsum,mul_le_mul_of_nonneg_right hr' hl.le])
      ⟨b,by rw [hsum,hab]; ring⟩ ⟨m,ha⟩
      (by rw [ha]; exact mul_le_mul_of_nonneg_left hs (by positivity)) hq hfinal

end OMA.R_mo_181683_R1_H2_R1_H3_R1_H1_R1_H4_R1
