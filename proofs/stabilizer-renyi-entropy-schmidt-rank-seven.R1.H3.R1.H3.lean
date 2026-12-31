import OMAReductions.R_stabilizer_renyi_entropy_schmidt_rank_seven_R1_H3_R1
import Mathlib

namespace Seven.Spectrum

set_option maxHeartbeats 1000000 in
private lemma cubic {z a b c d r : ℝ}
    (hz : r ≤ z) (ha : 0 < a)
    (hr : 0 ≤ a*r^3+b*r^2+c*r+d)
    (hg : 0 ≤ 4*a*(c+b*r+a*r^2)-(b+a*r)^2) :
    0 ≤ a*z^3+b*z^2+c*z+d := by
  have p : 0 ≤ a*z^2+(b+a*r)*z+(c+b*r+a*r^2) := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4*a by positivity)
    nlinarith only [hg, sq_nonneg (2*a*z+(b+a*r))]
  nlinarith only [hr, mul_nonneg (sub_nonneg.mpr hz) p]

noncomputable def charge (z v m a b : ℝ) :=
    16/3 * v * (max (z-a) 0)^2 + (61 / (3*m)) * (max (z-b) 0)^2

set_option maxHeartbeats 1000000 in
private lemma shortRange (z : ℝ) (hz : 0 ≤ z) :
    16/3 * 2 * (max (z-1/2) 0)^2 ≤ (4+7/6*z)*z^2 := by
  rcases le_total z (1/2) with h | h
  · rw [max_eq_right (by linarith : z-1/2 ≤ 0)]
    nlinarith [pow_nonneg hz 3, sq_nonneg z]
  rw [max_eq_left (by linarith : 0 ≤ z-1/2)]
  have := cubic (z:=z) (a:=7/6) (b:=-20/3) (c:=32/3) (d:=-8/3)
    (r:=1/3) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  linarith

set_option maxHeartbeats 1000000 in
private lemma cubic_zero (z : ℝ) (hz : 0 ≤ z) :
    charge z 0 1 1 3 ≤ (0+7/6*z)*z^2 := by
  unfold charge
  rcases le_total z 3 with h | h
  · rw [max_eq_right (by linarith : z-3 ≤ 0)]
    nlinarith [pow_nonneg hz 3]
  rw [max_eq_left (by linarith : 0 ≤ z-3)]
  nlinarith only [mul_nonneg (show 0 ≤ 4*z-9 by linarith) (sq_nonneg (z-9)), pow_nonneg hz 3]

set_option maxHeartbeats 1000000 in
private lemma cubic_one (z : ℝ) (hz : 0 ≤ z) :
    charge z 1 1 1 3 ≤ (3+7/6*z)*z^2 := by
  unfold charge
  rcases le_total z 3 with h | h
  · rw [max_eq_right (by linarith : z-3 ≤ 0)]
    have h1 : max (z-1) 0 ≤ max (z-1/2) 0 := max_le_max (by linarith) le_rfl
    nlinarith only [shortRange z hz, pow_le_pow_left₀ (le_max_right _ _) h1 2,
      pow_nonneg hz 3, sq_nonneg z]
  rw [max_eq_left (by linarith : 0 ≤ z-3), max_eq_left (by linarith : 0 ≤ z-1)]
  have := cubic (z:=z) (a:=7/6) (b:=-68/3) (c:=398/3) (d:=-565/3)
    (r:=9/4) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  linarith

set_option maxHeartbeats 1000000 in
private lemma cubic_twoA (z : ℝ) (hz : 0 ≤ z) :
    charge z 2 2 (1/2) (7/2) ≤ (4+7/6*z)*z^2 := by
  unfold charge
  rcases le_total z (7/2) with h | h
  · rw [max_eq_right (by linarith : z-7/2 ≤ 0)]
    linarith [shortRange z hz]
  rw [max_eq_left (by linarith : 0 ≤ z-1/2), max_eq_left (by linarith : 0 ≤ z-7/2)]
  have := cubic (z:=z) (a:=7/6) (b:=-101/6) (c:=491/6) (d:=-3053/24)
    (r:=7/2) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  linarith

set_option maxHeartbeats 1000000 in
private lemma cubic_twoB (z : ℝ) (hz : 0 ≤ z) :
    charge z 2 2 (2/3) 3 ≤ (4+7/6*z)*z^2 := by
  unfold charge
  rcases le_total z 3 with h | h
  · rw [max_eq_right (by linarith : z-3 ≤ 0)]
    have h1 : max (z-2/3) 0 ≤ max (z-1/2) 0 := max_le_max (by linarith) le_rfl
    nlinarith only [shortRange z hz, pow_le_pow_left₀ (le_max_right _ _) h1 2]
  rw [max_eq_left (by linarith : 0 ≤ z-2/3), max_eq_left (by linarith : 0 ≤ z-3)]
  have := cubic (z:=z) (a:=7/6) (b:=-101/6) (c:=677/9) (d:=-5197/54)
    (r:=11/5) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  linarith

set_option maxHeartbeats 1000000 in
private lemma pay {x z a A B : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (ha : 0 < A) (hb : 72^2 ≤ A*B) :
    144*z*x*(z-a) ≤ A*x^2*z^2+B*(max (z-a) 0)^2 := by
  have h := mul_le_mul_of_nonneg_left (le_max_left (z-a) 0)
    (show 0 ≤ 144*z*x by positivity)
  apply le_trans h
  apply le_of_mul_le_mul_left _ ha
  nlinarith only [sq_nonneg (A*x*z-72*max (z-a) 0),
    mul_le_mul_of_nonneg_right hb (sq_nonneg (max (z-a) 0))]

set_option maxHeartbeats 1000000 in
private lemma dual {v m a b c D s : ℝ}
    (hv : 0 ≤ v) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) (hD : 0 ≤ D) (hs : 0 ≤ s)
    (h : ∀ z : ℝ, 0 ≤ z → charge z v m a b ≤ (c+7/6*z)*z^2) :
    144*(v*D+s) ≤ 122/21*v*D^2 + 195/128*m*s^2 +
      168*(c+2*Real.sqrt (v*a*D+b*s)) := by
  let r := Real.sqrt (v*a*D+b*s)
  have rr : r^2=v*a*D+b*s := Real.sq_sqrt (by positivity)
  let z := 6/7*r
  have zr : 7/6*z=r := by unfold z; ring
  have zp : 0 ≤ z := by unfold z r; positivity
  rcases zp.eq_or_lt with he | hp
  · have hr : r=0 := by linarith
    have zz : v*D = 0 := by
      by_contra hne
      have vp := lt_of_le_of_ne (mul_nonneg hv hD) (Ne.symm hne)
      nlinarith only [mul_pos vp ha, mul_nonneg hb.le hs, rr, congrArg (·^2) hr]
    have ss : s = 0 := by
      apply (mul_eq_zero.mp (show b*s=0 by
        nlinarith only [congrArg (·^2) hr, rr, congrArg (·*a) zz])).resolve_left hb.ne'
    rw [zz, ss, add_zero, mul_zero]
    positivity
  have h₁ := mul_le_mul_of_nonneg_left (pay (a:=a) (A:=122/21) (B:=896)
    hD zp (by norm_num) (by norm_num)) hv
  have h₂ := pay (a:=b) (A:=195/128*m) (B:=168*(61/(3*m))) hs zp
    (by positivity) (by field_simp; linarith)
  have h₃ := h z zp
  rw [charge, zr] at h₃
  have h₄ : 144*z*(v*a*D+b*s) = 168*r*z^2 := by rw [← rr, ← zr]; ring
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  change _ ≤ (122/21*v*D^2 + 195/128*m*s^2 + 168*(c+2*r))*z^2
  linarith only [h₁,h₂,h₃,h₄]

set_option maxHeartbeats 1000000 in
private lemma sharedRoot {h k q : ℝ} (hk : 0 ≤ k) (hq : 0 ≤ q) :
    4*(k*(h+k+q)+3*(h*q)) ≤ (h+2*k+3*q)^2 := by
  nlinarith only [sq_nonneg (h-3*q), mul_nonneg hk hq]

set_option maxHeartbeats 1000000 in
private lemma splitRoot {h k q : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) (hq : 0 ≤ q) :
    4*(k*(h+k+q)+7/2*(h*q)) ≤ (h+2*k+3*q)^2 ∨
    4*(4/3*(k*(h+k+q))+3*(h*q)) ≤ (h+2*k+3*q)^2 := by
  by_cases hf : 4*(k*(h+k+q)+7/2*(h*q)) ≤ (h+2*k+3*q)^2
  · exact Or.inl hf
  right
  have kq : 8*k ≤ 7*q := by
    by_contra! hn
    nlinarith only [sq_nonneg (h-4*q), hf, mul_nonneg (sub_nonneg.mpr hn.le) hq]
  rcases le_total h (4*q) with hl|hl
  · nlinarith only [sq_nonneg (h-3*q), mul_nonneg hk (show 0 ≤ 5*q-h-k by linarith)]
  nlinarith only [sq_nonneg (h-4*q), mul_nonneg (sub_nonneg.mpr hl) hq,
    mul_nonneg (show 0 ≤ 7*q-8*k by linarith) (sub_nonneg.mpr hl),
    mul_nonneg hk (show 0 ≤ q-k by linarith), sq_nonneg q]

set_option maxHeartbeats 1000000 in
private lemma linearCost {D g s B Y a b : ℝ}
    (hd : 0 ≤ D) (hs : 0 ≤ s) (hb : 1 ≤ B)
    (hy : 0 ≤ Y) (ha : 0 ≤ a) (hb' : 3 ≤ b)
    (hg : s ≤ g) (hw : g-s ≤ 17*(B^2-1))
    (hr : 4*(a*D+b*g) ≤ Y^2) :
    2*Real.sqrt (a*D+b*s)+5/6*(g-s) ≤ B*Y := by
  have h0 : 0 ≤ b := by linarith
  have h1 : 0 ≤ B^2-1 := by nlinarith
  have tt : 0 ≤ g-s := sub_nonneg.mpr hg
  let u := Real.sqrt (a*D+b*s)
  let v := Real.sqrt (B^2-1)
  let w := Real.sqrt (b*(g-s))
  have hu : u^2=a*D+b*s := Real.sq_sqrt (by positivity)
  have hv : v^2=B^2-1 := Real.sq_sqrt h1
  have ww : w^2=b*(g-s) := Real.sq_sqrt (by positivity)
  have vw : 5/6*(g-s) ≤ 2*v*w := by
    apply le_of_sq_le_sq _ (by unfold v w; positivity)
    rw [mul_pow, mul_pow, mul_pow, hv, ww]
    nlinarith only [mul_le_mul_of_nonneg_right hw tt,
      mul_le_mul_of_nonneg_right hb' (mul_nonneg h1 tt), sq_nonneg (g-s)]
  refine le_trans (add_le_add le_rfl vw) ?_
  change 2*u+2*v*w ≤ B*Y
  apply le_of_sq_le_sq _ (mul_nonneg (by linarith) hy)
  have i : 4*(u^2+w^2) ≤ Y^2 := by linarith only [hu,ww,hr]
  have j := mul_le_mul_of_nonneg_left i (sq_nonneg B)
  nlinarith only [j, sq_nonneg (u*v-w), congrArg (·*(u^2+w^2)) hv]

noncomputable def margin (D g s Y B v m : ℝ) :=
    122/21*v*D^2+15/128*m*(g^2+12*s^2)-144*v*D-168*g+24*s+
    168*((v+2)*B^2+B*Y)

set_option maxHeartbeats 1000000 in
private lemma vertices {h k q B s : ℝ}
    (hh : 0 ≤ h) (hk : 0 ≤ k) (hq : 0 ≤ q) (hb : 1 ≤ B)
    (hs : 0 ≤ s) (hg : s ≤ h*q) (hw : h*q-s ≤ 17*(B^2-1)) :
    let D := k*(h+k+q)
    let g := h*q
    let Y := h+2*k+3*q
    0 ≤ margin D g s Y B 0 1 ∧ 0 ≤ margin D g s Y B 1 1 ∧
    0 ≤ margin D g s Y B 2 2 := by
  let D := k*(h+k+q)
  let g := h*q
  let Y := h+2*k+3*q
  have hd : 0 ≤ D := by unfold D; positivity
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hr : 4*(D+3*g) ≤ Y^2 := sharedRoot hk hq
  have t : 0 ≤ g-s := sub_nonneg.mpr hg
  have e := mul_nonneg hs t
  constructor
  · have p := dual (v:=0) (m:=1) (a:=1) (b:=3) (c:=0) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hd hs cubic_zero
    have r := linearCost (a:=0*1) (b:=3) hd hs hb hy (by norm_num) (by norm_num) hg hw
      (by linarith only [hr,hd])
    change 0 ≤ margin D g s Y B 0 1
    unfold margin
    nlinarith only [p,r,e,hw,t,sq_nonneg (g-s-36),sq_nonneg (g-s)]
  constructor
  · have p := dual (v:=1) (m:=1) (a:=1) (b:=3) (c:=3) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hd hs cubic_one
    have r := linearCost (a:=1*1) (b:=3) hd hs hb hy (by norm_num) (by norm_num) hg hw
      (by linarith only [hr])
    change 0 ≤ margin D g s Y B 1 1
    unfold margin
    nlinarith only [p,r,e,hw,t,sq_nonneg (g-s)]
  · change 0 ≤ margin D g s Y B 2 2
    unfold margin
    rcases splitRoot hh hk hq with u|u
    · have p := dual (v:=2) (m:=2) (a:=1/2) (b:=7/2) (c:=4) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hd hs cubic_twoA
      have r := linearCost (a:=2*(1/2)) (b:=7/2) hd hs hb hy (by norm_num) (by norm_num) hg hw
        (by linarith only [u])
      nlinarith only [p,r,e,hw,t,sq_nonneg (g-s)]
    · have p := dual (v:=2) (m:=2) (a:=2/3) (b:=3) (c:=4) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hd hs cubic_twoB
      have r := linearCost (a:=2*(2/3)) (b:=3) hd hs hb hy (by norm_num) (by norm_num) hg hw
        (by linarith only [u])
      nlinarith only [p,r,e,hw,t,sq_nonneg (g-s)]

theorem comparison {h k q B s v : ℝ}
    (hh : 0 ≤ h) (hk : 0 ≤ k) (hq : 0 ≤ q) (hb : 1 ≤ B)
    (hs : 0 ≤ s) (hg : s ≤ h*q) (hw : h*q-s ≤ 17*(B^2-1))
    (v0 : 0 ≤ v) (v2 : v ≤ 2) :
    0 ≤ margin (k*(h+k+q)) (h*q) s (h+2*k+3*q) B v (max 1 v) := by
  obtain ⟨p0,p1,p2⟩ := vertices hh hk hq hb hs hg hw
  rcases le_total v 1 with h1|h1
  · rw [max_eq_left h1]
    have e := add_nonneg (mul_nonneg (sub_nonneg.mpr h1) p0) (mul_nonneg v0 p1)
    unfold margin at e ⊢
    linarith only [e]
  rw [max_eq_right h1]
  have e := add_nonneg (mul_nonneg (sub_nonneg.mpr v2) p1) (mul_nonneg (sub_nonneg.mpr h1) p2)
  unfold margin at e ⊢
  linarith only [e]
end Seven.Spectrum

namespace Seven.Spectrum

noncomputable def penalty (h k q b s V W u v : ℝ) :=
    (12*(k*(h+k+q))^2 + k^2*(k^2+(h^2+q^2)/2))*u +
    ((h*q)^2+12*s^2)*v -
    (144*V*(k*(h+k+q))+(168*h*q-24*s)*W-
    168*((V+2*W)*b^2+W*b*(h+2*k+3*q)))



lemma quadratic (h k q : ℝ) :
    (k*(h+k+q))^2 ≤ 5*(k^2*(k^2+(h^2+q^2)/2)) := by
  have a : (h+k+q)^2 ≤ 5*(k^2+(h^2+q^2)/2) := by
    nlinarith only [sq_nonneg (h-2*k),sq_nonneg (q-2*k),sq_nonneg (h-q)]
  nlinarith only [mul_le_mul_of_nonneg_left a (sq_nonneg k)]

lemma close {h k q b s V W u v : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) (hq : 0 ≤ q)
    (hb : 1 ≤ b) (hs : 0 ≤ s) (hg : s ≤ h*q) (hw : h*q-s ≤ 17*(b^2-1))
    (v0 : 0 ≤ V) (w2 : V ≤ 2*W) (hu : 10*V ≤ 21*u) (hv : 15*max W V ≤ 128*v) :
    0 ≤ penalty h k q b s V W u v := by
  have w0 : 0 ≤ W := by linarith
  have u0 : 0 ≤ u := by linarith
  have h1 := mul_le_mul_of_nonneg_left (quadratic h k q) u0
  have h2 := mul_le_mul_of_nonneg_left hu (sq_nonneg (k*(h+k+q)))
  have h3 := mul_le_mul_of_nonneg_left hv (show 0 ≤ (h*q)^2+12*s^2 by positivity)
  have h4 :
      0 ≤ 122/21*V*(k*(h+k+q))^2 + 15/128*max W V*((h*q)^2+12*s^2) -
        144*V*(k*(h+k+q)) - 168*W*(h*q)+24*W*s+
        168*((V+2*W)*b^2+W*b*(h+2*k+3*q)) := by
    rcases w0.eq_or_lt with e | wp
    · have z : V=0 := by linarith
      rw [← e,z,max_self]; norm_num
    have iv : V/W ≤ 2 := (div_le_iff₀ wp).mpr w2
    have hp := mul_nonneg w0 (comparison hh hk hq hb hs hg hw (div_nonneg v0 w0) iv)
    rw [margin, show max 1 (V/W) = max W V / W by
      rcases le_total W V with wv|vw
      · rw [max_eq_right wv,max_eq_right ((one_le_div wp).mpr wv)]
      · rw [max_eq_left vw, max_eq_left ((div_le_one wp).mpr vw),div_self wp.ne']] at hp
    field_simp at hp
    linarith only [hp]
  unfold penalty
  linarith only [h1,h2,h3,h4]

end Seven.Spectrum

theorem OMA.solution : OMA.R_stabilizer_renyi_entropy_schmidt_rank_seven_R1_H3_R1.H3 := by
  intro h k q b s x y u v
  exact Seven.Spectrum.close


