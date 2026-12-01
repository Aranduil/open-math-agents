import Mathlib
import Zeta11Tail

/-! A converse to the positive-residue irrationality criterion. -/
namespace ZetaElevenCriterion
open Filter

lemma good_with_large_denominator {x : ℝ} (hx : Irrational x) (B : ℕ) :
    ∃ r : ℚ, B < r.den ∧ |x-r| < 1/(r.den : ℝ)^2 := by
  let D := B.factorial
  have hd : 0 < (D:ℝ) := by exact_mod_cast Nat.factorial_pos B
  let z := round ((D:ℝ)*x)
  let t : ℚ := z/(D:ℚ)
  obtain ⟨r,hgood,hbetter⟩ := Real.exists_rat_abs_sub_lt_and_lt_of_irrational hx t
  refine ⟨r,?_,hgood⟩
  by_contra! hle
  obtain ⟨a,ha⟩ := Nat.dvd_factorial r.den_pos hle
  change D = r.den*a at ha
  have hr : (D:ℝ)*(r:ℝ) = (a:ℝ)*r.num := by
    rw [ha,Rat.cast_def]
    push_cast
    field_simp [show (r.den:ℝ) ≠ 0 by exact_mod_cast r.den_ne_zero]
  have ht : (D:ℝ)*(t:ℝ) = z := by dsimp [t]; push_cast; field_simp
  have h := mul_lt_mul_of_pos_left hbetter hd
  rw [← abs_of_pos hd] at h
  simp only [← abs_mul,mul_sub,hr,ht] at h
  have hmin := round_le ((D:ℝ)*x) ((a:ℤ)*r.num)
  push_cast at hmin
  exact (not_lt_of_ge hmin) h

/-- Turn an upper good approximant into a lower one by inverting its
numerator modulo its denominator. This keeps the multiplier at most d. -/
lemma lower_seed {x : ℝ} (hx : Irrational x) (B : ℕ) :
    ∃ q : ℕ, 0 < q ∧ ∃ b : ℤ,
      0 < (q:ℝ)*x-b ∧ (q:ℝ)*((q:ℝ)*x-b) ≤ 1 ∧
      (B:ℝ)*((q:ℝ)*x-b) < 1 := by
  obtain ⟨r,hr,hgood⟩ := good_with_large_denominator hx (max B 2)
  have hd : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have hBig : (B:ℝ)<r.den := by exact_mod_cast (show B<r.den by omega)
  have hmul : (r:ℝ)*r.den = r.num := by exact_mod_cast Rat.mul_den_eq_num r
  have hgood' := (lt_div_iff₀ (sq_pos_of_pos hd)).mp hgood
  rcases lt_or_gt_of_ne (hx.ne_rat r) with hlo | hhi
  · obtain ⟨u,v,huv⟩ := r.isCoprime_num_den
    let d : ℤ := r.den
    let a := u % d
    let b := -(v + (u/d)*r.num)
    have hdZ : (0:ℤ) < d := by dsimp [d]; exact_mod_cast r.den_pos
    have han : 0 ≤ a := Int.emod_nonneg _ hdZ.ne'
    have hal : a < d := Int.emod_lt_of_pos _ hdZ
    have haeq : a * r.num - b*d = 1 := by
      dsimp only [a,b]
      change u*r.num+v*d=1 at huv
      linear_combination huv + r.num*(Int.emod_add_mul_ediv u d)
    have ha0 : 0 < a := by
      by_contra! hh
      have ha : a=0 := by omega
      rw [ha,zero_mul,zero_sub] at haeq
      have hh : d ∣ (1:ℤ) := ⟨-b, by linear_combination -haeq⟩
      have hone := Int.le_of_dvd (by decide : (0:ℤ)<1) hh
      dsimp only [d] at hone
      omega
    let q := a.toNat
    have hqZ : (q:ℤ)=a := Int.toNat_of_nonneg han
    have hq : 0 < q := by omega
    have hqd : (q:ℝ) < r.den := by exact_mod_cast (show (q:ℤ)<r.den by omega)
    have eq1 : (q:ℝ)*r.num - (b:ℝ)*r.den = 1 := by
      exact_mod_cast (show (q:ℤ)*r.num-b*r.den=1 by simpa only [hqZ] using haeq)
    have hrel : ((q:ℝ)*x-b)*r.den = 1 - (q:ℝ)*((r:ℝ)-x)*r.den := by
      linear_combination eq1 + (q:ℝ)*hmul
    rw [abs_of_neg (sub_neg.mpr hlo)] at hgood'
    have herr : (q:ℝ)*((r:ℝ)-x)*r.den < 1 := by
      have hh := mul_le_mul_of_nonneg_right hqd.le (mul_nonneg (sub_nonneg.mpr hlo.le) hd.le)
      nlinarith
    have he : 0 < (q:ℝ)*x-b := by
      apply pos_of_mul_pos_left (b:= (r.den:ℝ)) _ hd.le
      linarith
    have hle : ((q:ℝ)*x-b)*r.den ≤ 1 := by
      rw [hrel]
      have hp : 0 ≤ (q:ℝ)*((r:ℝ)-x)*r.den := by positivity
      linarith
    exact ⟨q,hq,b,he,by nlinarith [mul_le_mul_of_nonneg_right hqd.le he.le],
      by nlinarith [mul_lt_mul_of_pos_right hBig he]⟩
  · refine ⟨r.den,r.den_pos,r.num,?_,?_,?_⟩
    all_goals have herr : (r.den:ℝ)*x-r.num = (x-(r:ℝ))*r.den := by linear_combination hmul
    all_goals rw [herr, abs_of_pos (sub_pos.mpr hhi)] at *
    · positivity
    · nlinarith
    · nlinarith [mul_lt_mul_of_pos_right hBig (mul_pos (sub_pos.mpr hhi) hd)]

end ZetaElevenCriterion

namespace ZetaElevenCriterion
open Filter

lemma balanced_lower_seed {x : ℝ} (hx : Irrational x) (Q : ℕ) :
    ∃ q : ℕ, Q ≤ q ∧ 0 < q ∧ ∃ b : ℤ,
      1/4 < (q:ℝ)*((q:ℝ)*x-b) ∧ (q:ℝ)*((q:ℝ)*x-b) ≤ 1 := by
  obtain ⟨a,ha,b,hpos,hunit,htiny⟩ := lower_seed hx (4*Q^2)
  let e := (a:ℝ)*x-b
  have haR : (1:ℝ) ≤ a := by exact_mod_cast ha
  have he : 0 < e := hpos
  have hprod : 0 < (a:ℝ)*e := mul_pos (by linarith) he
  have hrec : 1 ≤ 1/((a:ℝ)*e) := (le_div_iff₀ hprod).mpr (by simpa [e] using hunit)
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hrec (by norm_num : (1:ℝ)<4)
  let t := 2^j
  have ht : (0:ℝ)<t := by dsimp [t]; positivity
  have ht2 : (t:ℝ)^2 = (4:ℝ)^j := by
    dsimp [t]
    push_cast
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hU := (le_div_iff₀ hprod).mp hj
  have hL := (div_lt_iff₀ hprod).mp hj'
  rw [pow_succ] at hL
  let q := t*a
  let z : ℤ := t*b
  have hscaled : (q:ℝ)*x-z = t*e := by dsimp [q,z,e]; push_cast; ring
  have hid : (q:ℝ)*((q:ℝ)*x-z) = (4:ℝ)^j*((a:ℝ)*e) := by
    rw [hscaled, ← ht2]
    dsimp [q]
    push_cast
    ring
  have hQ : Q ≤ q := by
    by_contra! hfail
    have hqR : (q:ℝ) ≤ Q := by exact_mod_cast hfail.le
    have htq : (t:ℝ) ≤ q := by dsimp [q]; push_cast; exact le_mul_of_one_le_right ht.le haR
    have hm := mul_le_mul hqR (htq.trans hqR) ht.le (Nat.cast_nonneg (α:=ℝ) Q)
    have hme := mul_le_mul_of_nonneg_right hm he.le
    push_cast at htiny
    change 4*(Q:ℝ)^2*e < 1 at htiny
    rw [hscaled] at hid
    nlinarith only [hid,hL,hme,htiny]
  refine ⟨q,hQ, Nat.mul_pos (by exact_mod_cast ht) ha,z,?_,?_⟩
  · rw [hid]
    linarith
  · rw [hid]
    exact hU

end ZetaElevenCriterion

namespace ZetaElevenCriterion
open Filter ZetaElevenTail

lemma modulus_from_approximation {S : ℚ} (q : ℕ) (b : ℤ) (A : ℕ) (hA : 0 < A)
    (hlo : (0:ℝ) ≤ q*(S:ℝ)-b) (hhi : (A:ℝ)*(q*(S:ℝ)-b) < 1) :
    (A:ℤ)*(((q:ℤ)*S.num) % (S.den:ℤ)) < S.den := by
  let z : ℤ := (q:ℤ)*S.num - b*S.den
  have hd : (0:ℝ) < S.den := by exact_mod_cast S.den_pos
  have hr : (S:ℝ)*S.den=S.num := by exact_mod_cast Rat.mul_den_eq_num S
  have he : (z:ℝ) = ((q:ℝ)*(S:ℝ)-b)*S.den := by
    dsimp [z]
    push_cast
    rw [sub_mul,mul_assoc,hr]
  have hz : (0:ℤ) ≤ z := by
    exact_mod_cast (show (0:ℝ) ≤ z by rw [he]; exact mul_nonneg hlo hd.le)
  have hz' : (A:ℤ)*z < S.den := by
    have h := mul_lt_mul_of_pos_right hhi hd
    exact_mod_cast (show (A:ℝ)*(z:ℝ) < S.den by rw [he]; linarith)
  have hsmall : z < S.den := by
    have hAA : (1:ℤ) ≤ A := by exact_mod_cast hA
    linarith [mul_le_mul_of_nonneg_right hAA hz]
  have hm : z % (S.den:ℤ) = ((q:ℤ)*S.num) % (S.den:ℤ) := by
    dsimp [z]
    rw [mul_comm b, Int.sub_mul_emod_self_left]
  rw [← hm, Int.emod_eq_of_lt hz hsmall]
  exact hz'

/-- The arithmetic condition used in the proposed reduction, with its precise
numerator, denominator, multiplier interval, and least nonnegative residue. -/
def ResidueCondition : Prop :=
  ∃ᶠ n : ℕ in atTop, ∃ q : ℕ, 2^n ≤ q ∧ q ≤ 4^n ∧
    (2:ℤ)^n * (((q:ℤ)*(rationalTruncation n).num) % ((rationalTruncation n).den:ℤ)) <
      ((rationalTruncation n).den:ℤ)

theorem residue_condition_of_irrational (hx : Irrational seriesValue) : ResidueCondition := by
  apply frequently_atTop.mpr
  intro M
  let m := max M 3
  obtain ⟨q,hqmin,hq,b,hlo,hhi⟩ := balanced_lower_seed hx (2^m)
  let n := Nat.log 2 q
  have hn : m ≤ n := Nat.le_log_of_pow_le (by decide) hqmin
  have hn3 : 3 ≤ n := (le_max_right M 3).trans hn
  let A := 2^n
  have hA : 0 < A := by dsimp [A]; positivity
  have hqA : A ≤ q := Nat.pow_log_le_self _ hq.ne'
  have hq2 : q < 2*A := by
    simpa [n,A,pow_succ,Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
  have hAA : 2 ≤ A := by
    dsimp [A]
    exact (show 2^1 ≤ 2^n from Nat.pow_le_pow_right (by decide) (by omega))
  have hsq : 4^n = A^2 := by dsimp [A]; rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  have hfour : (16:ℝ)^n = (A:ℝ)^4 := by
    dsimp [A]; push_cast; rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  have hq4 : q ≤ 4^n := by rw [hsq]; nlinarith [Nat.mul_le_mul_right A hAA]
  have hePos : 0 < (q:ℝ)*seriesValue-b := by
    apply pos_of_mul_pos_right (a:=(q:ℝ)) _ (by positivity)
    linarith
  obtain ⟨hpos,herr⟩ := rational_even_tail hn3
  have hqR : (q:ℝ) ≤ 2*A := by exact_mod_cast hq2.le
  have hAA' : (2:ℝ) ≤ A := by exact_mod_cast hAA
  have hAp : (0:ℝ)<A := by exact_mod_cast hA
  have hqp : (0:ℝ)<q := by exact_mod_cast hq
  have htail : (q:ℝ)^2 * (seriesValue-(rationalTruncation n:ℝ)) ≤ 1/4 := by
    rw [div_pow,one_pow,hfour] at herr
    have hqSq : (q:ℝ)^2 ≤ (2*A)^2 := by
      simpa only [sq] using mul_self_le_mul_self hqp.le hqR
    calc
      _ ≤ (2*(A:ℝ))^2*(1/(A:ℝ)^4/4) := mul_le_mul hqSq herr hpos.le (by positivity)
      _ = 1/(A:ℝ)^2 := by field_simp; norm_num
      _ ≤ 1/4 := by
        apply one_div_le_one_div_of_le (by norm_num)
        nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ)≤2) hAA']
  have high : (A:ℝ)*((q:ℝ)*(rationalTruncation n:ℝ)-b) < 1 := by
    have hh := mul_le_mul_of_nonneg_right (show (A:ℝ) ≤ q by exact_mod_cast hqA) hePos.le
    have hs := mul_pos hAp (mul_pos hqp hpos)
    nlinarith
  have low : (0:ℝ) ≤ (q:ℝ)*(rationalTruncation n:ℝ)-b := by
    apply nonneg_of_mul_nonneg_right (a:=(q:ℝ)) _ hqp
    nlinarith
  refine ⟨n,(le_max_left M 3).trans hn,q,hqA,hq4,?_⟩
  simpa only [A,Nat.cast_pow,Nat.cast_ofNat] using modulus_from_approximation q b A hA low high

end ZetaElevenCriterion

namespace ZetaElevenCriterion
open Filter ZetaElevenTail

lemma approximation_from_modulus (S : ℚ) (q A : ℕ)
    (h : (A:ℤ)*(((q:ℤ)*S.num) % (S.den:ℤ)) < S.den) :
    ∃ b : ℤ, 0 ≤ (q:ℝ)*(S:ℝ)-b ∧ (A:ℝ)*((q:ℝ)*(S:ℝ)-b) < 1 := by
  let d : ℤ := S.den
  let b := ((q:ℤ)*S.num)/d
  let u := ((q:ℤ)*S.num)%d
  have hd : 0 < (d:ℝ) := by dsimp [d]; exact_mod_cast S.den_pos
  have hu : 0 ≤ u := Int.emod_nonneg _ (by dsimp [d]; exact_mod_cast S.den_ne_zero)
  have he : u+d*b=(q:ℤ)*S.num := Int.emod_add_mul_ediv _ _
  have heR : (u:ℝ)+(d:ℝ)*b=(q:ℝ)*S.num := by exact_mod_cast he
  have hr : (S:ℝ)*(d:ℝ)=S.num := by dsimp [d]; exact_mod_cast Rat.mul_den_eq_num S
  have hfrac : (q:ℝ)*(S:ℝ)-b=(u:ℝ)/d := by
    apply (eq_div_iff hd.ne').mpr
    linear_combination (q:ℝ)*hr - heR
  refine ⟨b,by rw [hfrac]; exact div_nonneg (by exact_mod_cast hu) hd.le,?_⟩
  rw [hfrac,← mul_div_assoc, div_lt_one hd]
  exact_mod_cast h

theorem irrational_of_residue_condition (hc : ResidueCondition) : Irrational seriesValue := by
  rintro ⟨r, hr⟩
  obtain ⟨n,hn,q,hql,hqu,hmod⟩ := frequently_atTop.mp hc (max 3 (2*r.den))
  obtain ⟨b,hl,hh⟩ := approximation_from_modulus (rationalTruncation n) q (2^n) (by exact_mod_cast hmod)
  push_cast at hh
  obtain ⟨hpos,hu⟩ := rational_even_tail (n:=n) (by omega)
  let A := (2:ℝ)^n
  have hA : 0 < A := by dsimp [A]; positivity
  have hq : (0:ℝ)<q := by exact_mod_cast (Nat.two_pow_pos n).trans_le hql
  have hqhi : (q:ℝ) ≤ (4:ℝ)^n := by exact_mod_cast hqu
  have hqA : A*(q:ℝ) ≤ 16^n := by
    calc
      _ ≤ (2:ℝ)^n*4^n := mul_le_mul_of_nonneg_left hqhi hA.le
      _ = (8:ℝ)^n := by rw [← mul_pow]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have herr : A*((q:ℝ)*(seriesValue-(rationalTruncation n:ℝ))) ≤ 1 := by
    rw [← mul_assoc]
    calc
      _ ≤ (16:ℝ)^n*((1/16)^n/4) := mul_le_mul hqA hu hpos.le (by positivity)
      _ = 1/4 := by rw [div_pow,one_pow]; field_simp
      _ ≤ 1 := by norm_num
  let e := (q:ℝ)*seriesValue-b
  have he : 0 < e := by dsimp [e]; linarith [mul_pos hq hpos]
  have hE : A*e < 2 := by
    change A*((q:ℝ)*(rationalTruncation n:ℝ)-b) < 1 at hh
    dsimp [e]
    linarith
  have hd : 2*(r.den:ℝ) ≤ A := by
    dsimp [A]
    exact_mod_cast (show 2*r.den ≤ 2^n from (by omega : 2*r.den ≤ n).trans (show n < 2^n from Nat.lt_two_pow_self).le)
  let z : ℤ := (q:ℤ)*r.num - b*r.den
  have hz : (z:ℝ) = e*(r.den:ℝ) := by
    have hrq : (r:ℝ)*r.den=r.num := by exact_mod_cast Rat.mul_den_eq_num r
    dsimp [z,e]
    push_cast
    rw [← hr, sub_mul, mul_assoc, hrq]
  have hzi : (0:ℤ)<z := by
    exact_mod_cast (show (0:ℝ)<z by rw [hz]; exact mul_pos he (by exact_mod_cast r.den_pos))
  have hzj : z < 1 := by
    exact_mod_cast (show (z:ℝ)<1 by rw [hz]; nlinarith [mul_le_mul_of_nonneg_right hd he.le])
  omega

/-- The arithmetic hypothesis is exactly equivalent to irrationality once the
analytic series has been identified. Infinitely many witnesses are essential. -/
theorem residue_condition_iff_irrational : ResidueCondition ↔ Irrational seriesValue :=
  ⟨irrational_of_residue_condition, residue_condition_of_irrational⟩

theorem residue_condition_iff_zeta :
    ResidueCondition ↔ ∃ x : ℝ, Irrational x ∧ riemannZeta 11 = (x:ℂ) := by
  rw [residue_condition_iff_irrational]
  constructor
  · intro hx
    exact ⟨seriesValue,hx,zeta_eleven_equals_series⟩
  · rintro ⟨x,hx,hz⟩
    have he : seriesValue=x := Complex.ofReal_injective (zeta_eleven_equals_series.symm.trans hz)
    exact he.symm ▸ hx

end ZetaElevenCriterion

