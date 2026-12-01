import Mathlib

/-! Prime divisors of the exact rational Borwein–Bradley approximants for ζ(11). -/
namespace ZetaElevenArithmetic
open Finset

def rationalTerm (k : ℕ) : ℚ :=
  let v : ℚ := 1 / (k : ℚ)^4
  let A := ∑ j ∈ Icc 1 (k-1), 1 / (j : ℚ)^4
  let B := ∑ j ∈ Icc 1 (k-1), 1 / (j : ℚ)^8
  5 * (-1 : ℚ)^(k+1) / (2 * (k : ℚ)^3 * ((2*k).choose k : ℚ)) *
    (v^2 + 5*v*A + (25*A^2 - 15*B)/2)

def rationalTruncation (n : ℕ) : ℚ := ∑ k ∈ Icc 1 (2*n), rationalTerm k

variable {p : ℕ} [Fact p.Prime]

/-- A rational number represented by a fraction with denominator invertible modulo p. -/
def Residue (q : ℚ) (v : ZMod p) : Prop :=
  ∃ a b : ℤ, (b : ZMod p) ≠ 0 ∧ q * b = a ∧ v * b = a

namespace Residue
variable {q r : ℚ} {u v : ZMod p}
lemma intCast (a : ℤ) : Residue (a : ℚ) (a : ZMod p) := ⟨a, 1, by simp, by simp, by simp⟩
lemma natCast (a : ℕ) : Residue (a : ℚ) (a : ZMod p) := by exact_mod_cast intCast (p:=p) (a:ℤ)

lemma add (hq : Residue q u) (hr : Residue r v) : Residue (q+r) (u+v) := by
  obtain ⟨a,b,hb,hq,hq'⟩ := hq
  obtain ⟨c,d,hd,hr,hr'⟩ := hr
  refine ⟨a*d+c*b,b*d,by push_cast; exact mul_ne_zero hb hd,?_,?_⟩
  · push_cast
    linear_combination (d:ℚ)*hq + (b:ℚ)*hr
  · push_cast
    linear_combination (d:ZMod p)*hq' + (b:ZMod p)*hr'

lemma neg (hq : Residue q u) : Residue (-q) (-u) := by
  obtain ⟨a,b,hb,hq,hq'⟩ := hq
  exact ⟨-a,b,hb,by push_cast; rw [neg_mul,hq],by push_cast; rw [neg_mul,hq']⟩

lemma sub (hq : Residue q u) (hr : Residue r v) : Residue (q-r) (u-v) := by
  simpa only [sub_eq_add_neg] using hq.add hr.neg

lemma mul (hq : Residue q u) (hr : Residue r v) : Residue (q*r) (u*v) := by
  obtain ⟨a,b,hb,hq,hq'⟩ := hq
  obtain ⟨c,d,hd,hr,hr'⟩ := hr
  refine ⟨a*c,b*d,by push_cast; exact mul_ne_zero hb hd,?_,?_⟩
  · push_cast
    linear_combination (r*d)*hq + (a:ℚ)*hr
  · push_cast
    linear_combination (v*d)*hq' + (a:ZMod p)*hr'

lemma inv (hq : Residue q u) (hu : u ≠ 0) : Residue q⁻¹ u⁻¹ := by
  obtain ⟨a,b,hb,hq,hq'⟩ := hq
  have ha : (a : ZMod p) ≠ 0 := hq' ▸ mul_ne_zero hu hb
  have haq : (a : ℚ) ≠ 0 := by
    intro h
    have hz : a = 0 := by exact_mod_cast h
    exact ha (by simp [hz])
  have hq0 : q ≠ 0 := by intro h; exact haq (by simpa [h] using hq.symm)
  refine ⟨b,a,ha,?_,?_⟩
  · rw [← hq, inv_mul_cancel_left₀ hq0]
  · rw [← hq', inv_mul_cancel_left₀ hu]

lemma div (hq : Residue q u) (hr : Residue r v) (hv : v ≠ 0) : Residue (q/r) (u/v) := by
  simpa only [div_eq_mul_inv] using hq.mul (hr.inv hv)

lemma pow (hq : Residue q u) (s : ℕ) : Residue (q^s) (u^s) := by
  induction s with
  | zero => simpa using natCast (p:=p) 1
  | succ s ih => simpa only [pow_succ] using ih.mul hq

lemma sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (g : ι → ZMod p)
    (h : ∀ i ∈ s, Residue (f i) (g i)) : Residue (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using natCast (p:=p) 0
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

lemma unique (hq : Residue q u) (hr : Residue q v) : u = v := by
  obtain ⟨a,b,hb,hq,hq'⟩ := hq
  obtain ⟨c,d,hd,hr,hr'⟩ := hr
  have eqQ : (a:ℚ)*d = c*b := by linear_combination (b:ℚ)*hr - (d:ℚ)*hq
  have eqZ : a*d = c*b := by exact_mod_cast eqQ
  have eqF : (a:ZMod p)*d = c*b := by
    simpa only [Int.cast_mul] using congrArg (fun z : ℤ => (z:ZMod p)) eqZ
  apply mul_right_cancel₀ (mul_ne_zero hb hd)
  linear_combination (d:ZMod p)*hq' - (b:ZMod p)*hr' + eqF

lemma exists_of_den (q : ℚ) (hd : ¬ p ∣ q.den) : ∃ v : ZMod p, Residue q v := by
  have h : (q.den : ZMod p) ≠ 0 := by simpa only [ne_eq, ZMod.natCast_eq_zero_iff] using hd
  refine ⟨(q.num:ZMod p)/q.den,q.num,q.den,by exact_mod_cast h,?_,?_⟩
  · norm_cast
    rw [Rat.mul_den_eq_num]
  · push_cast
    exact div_mul_cancel₀ _ h

end Residue
end ZetaElevenArithmetic

namespace ZetaElevenArithmetic
open Finset
variable {p : ℕ} [Fact p.Prime]

lemma cast_ne {j : ℕ} (hj : 0 < j) (hlt : j < p) : (j:ZMod p) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hj hlt

lemma half_power_sum (m s : ℕ) (hp : p = 2*m+1) (hs : 0 < s) (hsp : s < p-1)
    (he : Even s) : (∑ j ∈ Icc 1 m, 1/(j:ZMod p)^s) = 0 := by
  let f : ℕ → ZMod p := fun j => 1/(j:ZMod p)^s
  have full : (∑ j ∈ range p, f j) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    let e : Fin p ≃ ZMod p :=
      { toFun := fun j => (j.val : ZMod p)
        invFun := fun a => ⟨a.val, ZMod.val_lt a⟩
        left_inv := fun j => Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt])
        right_inv := fun a => ZMod.natCast_zmod_val a }
    calc
      _ = ∑ x : ZMod p, 1/x^s := e.sum_comp (fun x => 1/x^s)
      _ = ∑ x : ZMod p, x^s := by
        simpa [one_div] using Equiv.sum_comp (Equiv.inv (ZMod p)) (fun x => x^s)
      _ = 0 := FiniteField.sum_pow_lt_card_sub_one _ _ (by simpa using hsp)
  have f0 : f 0 = 0 := by simp [f, Nat.ne_of_gt hs]
  have refl_eq (i : ℕ) (hi : i < m) : f (m+i+1) = f (m-1-i+1) := by
    have hsum : m+i+1+(m-1-i+1) = p := by omega
    have hsum' : ((m+i+1:ℕ):ZMod p) + ((m-1-i+1:ℕ):ZMod p) = 0 := by
      rw [← Nat.cast_add, hsum, ZMod.natCast_self]
    have hneg : ((m+i+1:ℕ):ZMod p) = -((m-1-i+1:ℕ):ZMod p) := eq_neg_of_add_eq_zero_left hsum'
    simp only [f,hneg,he.neg_pow]
  have hr : (∑ i ∈ range m, f (m+i+1)) = ∑ i ∈ range m, f (i+1) := by
    rw [← sum_range_reflect (fun j => f (j+1)) m]
    exact sum_congr rfl (fun i hi => refl_eq i (mem_range.mp hi))
  have hd : (∑ j ∈ range (m+m+1), f j) = 0 := by
    rwa [show m+m+1=p by omega]
  rw [sum_range_succ', f0, add_zero, sum_range_add, hr] at hd
  have htwo : (2:ZMod p) ≠ 0 := by exact_mod_cast cast_ne (p:=p) (j:=2) (by decide) (by omega)
  have half : (∑ i ∈ range m, f (i+1)) = 0 := by
    rw [← two_mul] at hd
    exact (mul_eq_zero.mp hd).resolve_left htwo
  have intervals (t : ℕ) : (∑ j ∈ Icc 1 t, f j) = ∑ j ∈ range t, f (j+1) := by
    induction t with
    | zero => simp
    | succ t ih => rw [sum_Icc_succ_top (by omega), sum_range_succ, ih]
  exact (intervals m).trans half

end ZetaElevenArithmetic

namespace ZetaElevenArithmetic
open Finset
variable {p : ℕ} [Fact p.Prime]

def moment (F : Type*) [Field F] (k s : ℕ) : F := ∑ j ∈ Icc 1 (k-1), 1/(j:F)^s

/-- Rational summand after multiplication by its central binomial factor. -/
def amplitude (F : Type*) [Field F] (k : ℕ) : F :=
  let v : F := 1 / (k:F)^4
  let A := moment F k 4
  let B := moment F k 8
  5 * (-1:F)^(k+1) / (2 * (k:F)^3) * (v^2 + 5*v*A + (25*A^2-15*B)/2)

lemma term_div (k : ℕ) : rationalTerm k = amplitude ℚ k / ((2*k).choose k : ℚ) := by
  simp only [rationalTerm, amplitude, moment, div_eq_mul_inv, mul_inv_rev]
  ring

lemma moment_residue (k s : ℕ) (hk : k < p) :
    Residue (moment ℚ k s) (moment (ZMod p) k s) := by
  unfold moment
  apply Residue.sum
  intro j hj
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  have h := cast_ne (p:=p) (j:=j) (by omega) (by omega)
  simpa only [one_div] using ((Residue.natCast (p:=p) j).pow s).inv (pow_ne_zero _ h)

lemma amplitude_residue (k : ℕ) (hl : 0 < k) (hk : k < p) (hp : 2 < p) :
    Residue (amplitude ℚ k) (amplitude (ZMod p) k) := by
  have one : Residue 1 (1:ZMod p) := by simpa using Residue.natCast (p:=p) 1
  have two : Residue 2 (2:ZMod p) := by simpa using Residue.natCast (p:=p) 2
  have five : Residue 5 (5:ZMod p) := by simpa using Residue.natCast (p:=p) 5
  have a15 : Residue 15 (15:ZMod p) := by simpa using Residue.natCast (p:=p) 15
  have a25 : Residue 25 (25:ZMod p) := by simpa using Residue.natCast (p:=p) 25
  have k0 := cast_ne hl hk
  have h2 : (2:ZMod p) ≠ 0 := by exact_mod_cast cast_ne (p:=p) (j:=2) (by decide) hp
  have kr := Residue.natCast (p:=p) k
  have v := one.div (kr.pow 4) (pow_ne_zero _ k0)
  have A := moment_residue k 4 hk
  have B := moment_residue k 8 hk
  exact ((five.mul (one.neg.pow (k+1))).div (two.mul (kr.pow 3)) (mul_ne_zero h2 (pow_ne_zero _ k0))).mul
    (((v.pow 2).add ((five.mul v).mul A)).add (((a25.mul (A.pow 2)).sub (a15.mul B)).div two h2))

lemma term_integral (k : ℕ) (hk : 0 < k) (hs : 2*k < p) (hp : 2 < p) :
    ∃ v : ZMod p, Residue (rationalTerm k) v := by
  have hp' : Nat.Prime p := Fact.out
  have hcb : ¬ p ∣ (2*k).choose k :=
    hp'.coprime_iff_not_dvd.mp (hp'.coprime_choose_of_lt hs (by omega))
  have hz : (((2*k).choose k : ℕ) : ZMod p) ≠ 0 := by
    simpa only [ne_eq, ZMod.natCast_eq_zero_iff] using hcb
  rw [term_div]
  exact ⟨_, (amplitude_residue k hk (by omega) hp).div (Residue.natCast _) hz⟩

lemma last_amplitude_ne_zero (m : ℕ) (hp : p = 2*m+1) (hlarge : 10 < p) :
    amplitude (ZMod p) (m+1) ≠ 0 := by
  have h4 := half_power_sum (p:=p) m 4 hp (by decide) (by omega) (by decide)
  have h8 := half_power_sum (p:=p) m 8 hp (by decide) (by omega) (by decide)
  have h2 : (2:ZMod p) ≠ 0 := by exact_mod_cast cast_ne (p:=p) (j:=2) (by decide) (by omega)
  have h5 : (5:ZMod p) ≠ 0 := by exact_mod_cast cast_ne (p:=p) (j:=5) (by decide) (by omega)
  have hm : ((m+1:ℕ):ZMod p) ≠ 0 := cast_ne (by omega) (by omega)
  unfold amplitude moment
  simp only [Nat.add_sub_cancel, h4, h8, mul_zero, zero_pow (by decide : 2 ≠ 0),
    sub_zero, zero_div, add_zero]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero h5 (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
    (mul_ne_zero h2 (pow_ne_zero _ hm))) (pow_ne_zero _ (div_ne_zero one_ne_zero (pow_ne_zero _ hm)))

end ZetaElevenArithmetic

namespace ZetaElevenArithmetic
open Finset Filter
variable {p : ℕ} [Fact p.Prime]

lemma integral_prefix (m : ℕ) (hm : 2*m < p) (hp : 2 < p) :
    ∃ t : ZMod p, Residue (∑ k ∈ Icc 1 m, rationalTerm k) t := by
  have hex : ∀ k ∈ Icc 1 m, ∃ t : ZMod p, Residue (rationalTerm k) t := by
    intro k hk
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    exact term_integral k (by omega) (by omega) hp
  classical
  let t (k : ℕ) : ZMod p := if h : k ∈ Icc 1 m then (hex k h).choose else 0
  exact ⟨_, Residue.sum (Icc 1 m) rationalTerm t (by
    intro k hk
    simpa only [t, dif_pos hk] using (hex k hk).choose_spec)⟩

/-- At the first index where the central binomial factor is a multiple of p,
earlier summands are p-integral and the last numerator has nonzero residue. -/
theorem first_binomial_prime (m : ℕ) (hp : p = 2*m+1) (hlarge : 10 < p) :
    p ∣ (∑ k ∈ Icc 1 (m+1), rationalTerm k).den := by
  let c := (2*(m+1)).choose (m+1)
  have hc : p ∣ c := (Fact.out : Nat.Prime p).dvd_choose (by omega) (by omega) (by omega)
  have hc0 : (c:ZMod p) = 0 := (ZMod.natCast_eq_zero_iff c p).mpr hc
  have hcQ : (c:ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega) : 0 < (2*(m+1)).choose (m+1)).ne'
  let s := ∑ k ∈ Icc 1 m, rationalTerm k
  have prior := integral_prefix (p:=p) m (by omega) (by omega)
  let S := ∑ k ∈ Icc 1 (m+1), rationalTerm k
  have split : (c:ℚ)*S = (c:ℚ)*s + amplitude ℚ (m+1) := by
    dsimp only [S,s]
    rw [sum_Icc_succ_top (by omega), term_div (m+1), mul_add]
    change _ + (c:ℚ)*(amplitude ℚ (m+1)/(c:ℚ)) = _
    field_simp
  obtain ⟨v,hv⟩ := prior
  have rc : Residue (c:ℚ) (0:ZMod p) := hc0 ▸ Residue.natCast (p:=p) c
  have hscaled : Residue ((c:ℚ)*S) (amplitude (ZMod p) (m+1)) := by
    rw [split]
    simpa only [zero_mul,zero_add] using
      (rc.mul hv).add (amplitude_residue (m+1) (by omega) (by omega) (by omega))
  by_contra hd
  obtain ⟨z,hz⟩ := Residue.exists_of_den (p:=p) S hd
  have hx : Residue ((c:ℚ)*S) (0:ZMod p) := by simpa only [zero_mul] using rc.mul hz
  exact last_amplitude_ne_zero m hp hlarge (hscaled.unique hx)

/-- In particular, if 4n−1 is prime and exceeds ten, it survives all rational
cancellations in the even truncation S_n. -/
theorem prime_dvd_truncation (n : ℕ) (hp : p+1 = 4*n) (hlarge : 10 < p) :
    p ∣ (rationalTruncation n).den := by
  let m := 2*n-1
  have he : m+1 = 2*n := by dsimp [m]; omega
  have h := first_binomial_prime (p:=p) m (by dsimp [m]; omega) hlarge
  simpa only [rationalTruncation, he] using h

/-- Arbitrarily large distinct primes divide the reduced denominators of the
canonical Borwein–Bradley approximants. -/
theorem unbounded_prime_divisors (B : ℕ) :
    ∃ n p : ℕ, B < p ∧ p.Prime ∧ p+1 = 4*n ∧ p ∣ (rationalTruncation n).den := by
  have hf := Nat.frequently_atTop_prime_and_modEq (q:=4) (a:=3) (by decide) (by decide)
  obtain ⟨p, ⟨hprime,hcong⟩, hB⟩ := (hf.and_eventually (eventually_ge_atTop (max B 10 + 1))).exists
  have hm : p % 4 = 3 := by simpa [Nat.ModEq] using hcong
  let n := (p+1)/4
  have hpn : p+1 = 4*n := by dsimp [n]; omega
  have : Fact p.Prime := ⟨hprime⟩
  exact ⟨n,p,by omega,hprime,hpn,prime_dvd_truncation n hpn (by omega)⟩

end ZetaElevenArithmetic

namespace ZetaElevenArithmetic
open Finset
variable {p : ℕ} [Fact p.Prime]

lemma choose_pred_mod (j : ℕ) (hj : j < p) :
    (((p-1).choose j : ℕ) : ZMod p) = (-1 : ZMod p)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hp : p.Prime := Fact.out
    have hc : ((p.choose (j+1) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_choose_self (by omega) hj)
    have h := Nat.choose_succ_succ (p-1) j
    simp only [Nat.succ_eq_add_one] at h
    rw [show p-1+1=p by omega] at h
    have hh := congrArg (fun z : ℕ => (z:ZMod p)) h
    simp only [Nat.cast_add] at hh
    rw [hc, ih (by omega)] at hh
    rw [pow_succ]
    linear_combination -hh

omit [Fact p.Prime] in
lemma prime_over_central (m : ℕ) (hp : p=2*m+1) (hm : 0 < m) :
    (p:ℚ)/((2*(m+1)).choose (m+1) : ℚ) =
    ((m+1:ℕ):ℚ)*m / (((p+1:ℕ):ℚ) * (((p-1).choose (m-1) : ℕ) : ℚ)) := by
  have h₁ := Nat.add_one_mul_choose_eq p m
  have h₂ := Nat.add_one_mul_choose_eq (p-1) (m-1)
  rw [show p-1+1=p by omega, show m-1+1=m by omega] at h₂
  rw [show p+1=2*(m+1) by omega] at h₁
  have e₁ : (((2*(m+1):ℕ)):ℚ)*(p.choose m : ℚ) =
      ((2*(m+1)).choose (m+1):ℚ)*((m+1:ℕ):ℚ) := by exact_mod_cast h₁
  have e₂ : (p:ℚ)*((p-1).choose (m-1) : ℚ) = (p.choose m:ℚ)*m := by exact_mod_cast h₂
  have hc : (0:ℚ) < ((2*(m+1)).choose (m+1):ℚ) := by exact_mod_cast Nat.choose_pos (by omega : m+1 ≤ 2*(m+1))
  have hd : (0:ℚ) < ((p-1).choose (m-1):ℚ) := by exact_mod_cast Nat.choose_pos (by omega : m-1 ≤ p-1)
  apply (div_eq_div_iff (ne_of_gt hc) (mul_ne_zero (by positivity) hd.ne')).mpr
  rw [show p+1=2*(m+1) by omega]
  linear_combination (((2*(m+1):ℕ)):ℚ)*e₂ + (m:ℚ)*e₁

/-- At p=4n−1 the factor p/C(4n,2n) is p-integral and reduces to −1/4. -/
lemma binomial_ratio_residue (m : ℕ) (hp : p=2*m+1) (hm : Odd m) (hlarge : 10 < p) :
    Residue ((p:ℚ)/((2*(m+1)).choose (m+1):ℚ)) (-1/4 : ZMod p) := by
  have ha : 0 < m := by omega
  have hs : ((2:ZMod p)*m+1) = 0 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
      (show ((2*m+1:ℕ):ZMod p) = 0 by rw [← hp, ZMod.natCast_self])
  have he : Even (m-1) := by obtain ⟨b,hb⟩ := hm; exact ⟨b,by omega⟩
  have hc : (((p-1).choose (m-1):ℕ):ZMod p) = 1 := by
    rw [choose_pred_mod _ (by omega), he.neg_one_pow]
  have hP : ((p+1:ℕ):ZMod p) = 1 := by simp
  have hD := (Residue.natCast (p:=p) (p+1)).mul (Residue.natCast ((p-1).choose (m-1)))
  have hN := (Residue.natCast (p:=p) (m+1)).mul (Residue.natCast m)
  rw [prime_over_central m hp ha]
  have h := hN.div hD (by rw [hP,hc]; norm_num)
  rw [hP,hc] at h
  have h4 : (4:ZMod p) ≠ 0 := by exact_mod_cast cast_ne (p:=p) (j:=4) (by decide) (by omega)
  convert h using 1
  push_cast
  field_simp
  linear_combination -(2*(m:ZMod p)+1)*hs

lemma axis_amplitude_residue (m : ℕ) (hp : p=2*m+1) (hm : Odd m) (hlarge : 10 < p) :
    amplitude (ZMod p) (m+1) = -5120 := by
  have h₄ := half_power_sum (p:=p) m 4 hp (by decide) (by omega) (by decide)
  have h₈ := half_power_sum (p:=p) m 8 hp (by decide) (by omega) (by decide)
  have hs : (2:ZMod p)*((m+1:ℕ):ZMod p) = 1 := by
    have h : ((2*m+1:ℕ):ZMod p) = 0 := by rw [← hp, ZMod.natCast_self]
    push_cast at h ⊢
    linear_combination h
  have h2 : (2:ZMod p) ≠ 0 := by exact_mod_cast cast_ne (p:=p) (j:=2) (by decide) (by omega)
  have hhalf : ((m+1:ℕ):ZMod p) = 1/2 := by apply (eq_div_iff h2).mpr; simpa [mul_comm] using hs
  have hodd : Odd (m+1+1) := by obtain ⟨a,ha⟩ := hm; exact ⟨a+1,by omega⟩
  unfold amplitude moment
  simp only [Nat.add_sub_cancel, h₄, h₈, mul_zero, zero_pow (by decide : 2 ≠ 0),
    sub_zero, zero_div, add_zero, hodd.neg_one_pow, hhalf]
  field_simp
  ring

end ZetaElevenArithmetic

namespace ZetaElevenArithmetic
open Finset
variable {p : ℕ} [Fact p.Prime]

/-- The nonzero residue of p S_n is constant across the prime family p=4n−1. -/
theorem scaled_residue (n : ℕ) (hp : p+1=4*n) (hlarge : 10 < p) :
    Residue ((p:ℚ)*rationalTruncation n) (1280:ZMod p) := by
  let m := 2*n-1
  have he : 2*n=m+1 := by dsimp [m]; omega
  have hp' : p=2*m+1 := by dsimp [m]; omega
  have hodd : Odd m := ⟨n-1, by dsimp [m]; omega⟩
  have hlast := (binomial_ratio_residue m hp' hodd hlarge).mul
    (amplitude_residue (p:=p) (m+1) (by omega) (by omega) (by omega))
  rw [axis_amplitude_residue m hp' hodd hlarge] at hlast
  have h4 : (4:ZMod p) ≠ 0 := by exact_mod_cast cast_ne (p:=p) (j:=4) (by decide) (by omega)
  have heval : (-1/4 : ZMod p)*(-5120) = 1280 := by field_simp; norm_num
  rw [heval] at hlast
  obtain ⟨v,hv⟩ := integral_prefix (p:=p) m (by omega) (by omega)
  have hp0 : Residue (p:ℚ) (0:ZMod p) := by simpa only [ZMod.natCast_self] using Residue.natCast (p:=p) p
  have hadd := (hp0.mul hv).add hlast
  rw [zero_mul,zero_add] at hadd
  unfold rationalTruncation
  rw [he, sum_Icc_succ_top (by omega), mul_add, term_div]
  convert hadd using 1; ring

/-- Raw numerator/denominator form of the same residue, so it can be used
without working in a localization. -/
theorem numerator_congruence (n : ℕ) (hp : p+1=4*n) (hlarge : 10 < p) :
    ((rationalTruncation n).num : ZMod p) = 1280 * (((rationalTruncation n).den / p : ℕ) : ZMod p) := by
  let q := rationalTruncation n
  let d := q.den / p
  have hdp : d*p = q.den := Nat.div_mul_cancel (prime_dvd_truncation n hp hlarge)
  have hq : (p:ℚ)*q*(d:ℚ) = q.num := by
    calc
      _ = q * ((d*p : ℕ) : ℚ) := by push_cast; ring
      _ = q.num := by rw [hdp, Rat.mul_den_eq_num]
  have h := (scaled_residue n hp hlarge).mul (Residue.natCast d)
  change Residue ((p:ℚ)*q*(d:ℚ)) _ at h
  rw [hq] at h
  exact (h.unique (Residue.intCast q.num)).symm

lemma num_nonzero_mod_of_dvd_den (q : ℚ) (h : p ∣ q.den) : (q.num:ZMod p) ≠ 0 := by
  intro hz
  have hz' : (p:ℤ) ∣ q.num := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have ha : p ∣ q.num.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hz'
    simpa using this
  have hg := Nat.dvd_gcd ha h
  rw [q.reduced.gcd_eq_one] at hg
  exact (Fact.out : Nat.Prime p).not_dvd_one hg

/-- Exactly one copy of p persists in the reduced denominator. -/
theorem prime_square_not_dvd (n : ℕ) (hp : p+1=4*n) (hlarge : 10 < p) :
    ¬ p^2 ∣ (rationalTruncation n).den := by
  intro h
  let q := rationalTruncation n
  obtain ⟨b,hb⟩ := h
  have hp0 := (Fact.out : Nat.Prime p).pos
  have he : q.den / p = p * b := by
    dsimp only [q]
    rw [hb,pow_two,mul_assoc,Nat.mul_div_cancel_left _ hp0]
  have hz := numerator_congruence n hp hlarge
  change (q.num:ZMod p) = 1280 * ((q.den/p:ℕ):ZMod p) at hz
  rw [he,Nat.cast_mul,ZMod.natCast_self,zero_mul,mul_zero] at hz
  exact num_nonzero_mod_of_dvd_den q (prime_dvd_truncation n hp hlarge) hz

end ZetaElevenArithmetic
