import OMAStatements.S_mo_409340
import Mathlib

namespace MagicHourglass

open OMA.S_mo_409340

def sextic (v : ℚ) := v^6 - 6*v^5 + 3*v^4 + 16*v^3 - 9*v^2 - 10*v + 1

def octic (v : ℚ) := (v^2 - 2) * sextic v

def revOctic (s : ℚ) := 1 - 12*s + 4*s^2 + 224*s^3 - 240*s^4 -
    1344*s^5 + 1216*s^6 + 2560*s^7 - 512*s^8

theorem quotient_of_point {x y : ℚ} (h0 : x ≠ 0) (h1 : x ≠ 1)
    (hm : x ≠ -1) (hy : y^2 = polynomial x) :
    ∃ v w r : ℚ, w^2 = octic v ∧ r^2 = v^2 - 2 ∧ v ≠ 3/2 := by
  let b := 2*x*(x-1)
  let u := 3*x^2 - 2*x + 1
  let d := x^2 + 2*x - 1
  have hb : b ≠ 0 := by unfold b; exact mul_ne_zero (mul_ne_zero (by norm_num) h0) (sub_ne_zero.mpr h1)
  have h : (d/b)^2 = (u/b)^2 - 2 := by
    field_simp
    unfold u d b
    ring
  refine ⟨u/b, d/b * (y/b^3), d/b, ?_, h, ?_⟩
  · rw [octic, mul_pow, ← h, div_pow y, hy]
    congr 1
    unfold sextic
    field_simp
    unfold u b polynomial
    ring
  · intro hc
    field_simp at hc
    unfold u b at hc
    exact hm (by linarith)

theorem two_centres (h : type_of% @OMA.S_mo_409340.main) :
    ∃ s w r : ℚ, w^2 = revOctic s ∧ r^2 = 1 - 8*s^2 ∧ s ≠ 0 ∧ s ≠ 1/3 := by
  obtain ⟨x,y,h0,h1,hm,hy⟩ := h
  obtain ⟨v,w,r,hw,hr,hv⟩ := quotient_of_point h0 h1 hm hy
  have hz : v ≠ 0 := by intro e; rw [e] at hr; nlinarith [sq_nonneg r]
  refine ⟨1/(2*v), w/v^4, r/v, ?_, ?_, by simp [hz], ?_⟩
  · rw [div_pow, hw, revOctic, octic, sextic]
    field_simp
    ring
  · rw [div_pow, hr]
    field_simp
    ring
  · intro e
    field_simp at e
    exact hv (by linarith)

theorem odd_den {s r : ℚ} (hr : r^2 = 1 - 8*s^2) : Odd s.den := by
  have hs : IsSquare ((s.den : ℤ)^2 - 8*s.num^2) := by
    rw [← Rat.isSquare_intCast_iff]
    refine ⟨r * s.den, ?_⟩
    push_cast
    rw [← sq, mul_pow, hr]
    have h := Rat.num_div_den s
    have hn : (s.den : ℚ) ≠ 0 := by exact_mod_cast s.den_ne_zero
    rw [(div_eq_iff hn).mp h]
    ring
  obtain ⟨z,hz⟩ := hs
  have h := congrArg (fun a : ℤ => (a : ZMod 16)) hz
  push_cast at h
  rw [← sq] at h
  by_contra hd
  have he := Nat.not_odd_iff_even.mp hd
  have hn := (s.reduced.of_dvd_right (even_iff_two_dvd.mp he)).odd_of_right
  obtain ⟨a,ha⟩ := Int.natAbs_odd.mp hn
  obtain ⟨b,hb⟩ := he
  rw [ha,hb] at h
  push_cast at h
  have heq : ((b : ZMod 16) + b)^2 = 4*b^2 := by ring
  have heq' : 8*(2*(a : ZMod 16)+1)^2 = 8 := by
    have h32 : (32 : ZMod 16) = 0 := by decide
    linear_combination ((a : ZMod 16)^2 + a)*h32
  rw [heq,heq'] at h
  have H : ∀ x y : ZMod 16, 4*x^2 - 8 ≠ y^2 := by decide
  exact H b z h


def centre (e : ℚ) : Prop := e = 0 ∨ e = 1/3

def evenFrac (q : ℚ) : Prop := ∃ m d : ℤ, Odd d ∧ q * d = 2*m

theorem centre_choice {s : ℚ} (hs : Odd s.den) :
    ∃ e, centre e ∧ evenFrac (s-e) := by
  have hd : (s.den : ℚ) ≠ 0 := by exact_mod_cast s.den_ne_zero
  have hn := (div_eq_iff hd).mp (Rat.num_div_den s)
  have ho : Odd (s.den : ℤ) := by exact_mod_cast hs
  rcases Int.even_or_odd s.num with h|h
  · obtain ⟨m,hm⟩ := h
    refine ⟨0, Or.inl rfl, m, s.den, ho, ?_⟩
    push_cast
    rw [sub_zero, ← hn, hm]
    push_cast
    ring
  · obtain ⟨m,hm⟩ := h
    obtain ⟨d,hd'⟩ := ho
    refine ⟨1/3, Or.inr rfl, 3*m+1-d, 3*(s.den : ℤ), Odd.mul (by decide) (by exact_mod_cast hs), ?_⟩
    have hdq : (s.den : ℚ) = 2*d+1 := by exact_mod_cast hd'
    have hmq : (s.num : ℚ) = 2*m+1 := by exact_mod_cast hm
    push_cast
    linear_combination 3*hmq - 3*hn - hdq

theorem local_point (h : type_of% @OMA.S_mo_409340.main) :
    ∃ e t w : ℚ, centre e ∧ evenFrac t ∧ t ≠ 0 ∧
      revOctic (t+e) = revOctic e * w^2 := by
  obtain ⟨s,w,r,hw,hr,h0,h1⟩ := two_centres h
  obtain ⟨e,he,ht⟩ := centre_choice (odd_den hr)
  rcases he with rfl|rfl
  · refine ⟨0,s-0,w,Or.inl rfl,ht,sub_ne_zero.mpr h0,?_⟩
    rw [sub_add_cancel, ← hw, show revOctic 0 = 1 by norm_num [revOctic], one_mul]
  · refine ⟨1/3,s-1/3,w*(81/7),Or.inr rfl,ht,sub_ne_zero.mpr h1,?_⟩
    rw [sub_add_cancel, ← hw, show revOctic (1/3) = (7/81)^2 by norm_num [revOctic]]
    ring

end MagicHourglass
namespace MagicHourglass

open Polynomial

private lemma odd_of_dvd {a b : ℕ} (h : a ∣ b) (hb : Odd b) : Odd a :=
  (Nat.coprime_two_right.mpr hb |>.of_dvd_left h).odd_of_right

def atTwo : Subring ℚ where
  carrier := {x | Odd x.den}
  one_mem' := by simp
  zero_mem' := by simp
  add_mem' {x y} hx hy := odd_of_dvd (Rat.add_den_dvd x y) (Odd.mul hx hy)
  mul_mem' {x y} hx hy := odd_of_dvd (Rat.mul_den_dvd x y) (Odd.mul hx hy)
  neg_mem' {x} hx := by change Odd (-x).den; simpa using (show Odd x.den from hx)

abbrev D := ↥atTwo

lemma int_unit {z : ℤ} (h : Odd z) : IsUnit (z : D) := by
  have hz : (z : ℚ) ≠ 0 := by exact_mod_cast (show z ≠ 0 by rintro rfl; simp at h)
  have hm : (1/(z:ℚ)) ∈ atTwo := by
    change Odd (1/(z:ℚ)).den
    have hs := Rat.den_dvd 1 z
    rw [Rat.divInt_eq_div, Int.cast_one] at hs
    obtain ⟨m,hm⟩ := hs
    have hh : Odd (((1/(z:ℚ)).den : ℤ) * m) := by rw [← hm]; exact h
    exact_mod_cast (Int.odd_mul.mp hh).1
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, hm⟩, ?_⟩
  apply Subtype.ext
  change ((z : D) : ℚ) * (1/(z:ℚ)) = 1
  push_cast
  field_simp

lemma present (x : D) : ∃ m d : ℤ, Odd d ∧ x * d = m := by
  obtain ⟨x,hx⟩ := x
  refine ⟨x.num,x.den,by exact_mod_cast (show Odd x.den from hx), ?_⟩
  apply Subtype.ext
  simp

lemma one_two_unit (x : D) : IsUnit (1+2*x) := by
  obtain ⟨m,d,hd,h⟩ := present x
  have h' : (1+2*x)*d = ((d+2*m : ℤ) : D) := by push_cast; linear_combination 2*h
  have ho : Odd (d+2*m) := hd.add_even (even_two_mul m)
  exact isUnit_of_mul_isUnit_left (y := (d : D)) (h'.symm ▸ int_unit ho)

lemma two_nonunit : ¬ IsUnit (2 : D) := by
  rintro ⟨u,h⟩
  obtain ⟨m,d,hd,he⟩ := present (↑u⁻¹)
  have : (d : D) = 2 * (m : D) := by rw [← he, ← h, ← mul_assoc, Units.mul_inv, one_mul]
  have hi : d = 2 * m := by exact_mod_cast this
  exact (Int.not_even_iff_odd.mpr hd) (hi.symm ▸ even_two_mul m)

lemma dichotomy (x : D) : (2 : D) ∣ x ∨ (2 : D) ∣ x-1 := by
  obtain ⟨m,d,hd,he⟩ := present x
  have aux (a : D) (b : ℤ) (h : a*d = b) (hb : Even b) : (2 : D) ∣ a := by
    rw [← (int_unit hd).dvd_mul_right, h]
    obtain ⟨k,hk⟩ := hb
    rw [hk]
    exact ⟨(k:D), by push_cast; ring⟩
  rcases Int.even_or_odd m with hm|hm
  · exact Or.inl (aux x m he hm)
  · exact Or.inr (aux (x-1) (m-d) (by push_cast; rw [sub_mul, he, one_mul]) (hm.sub_odd hd))

lemma two_is_prime : Prime (2 : D) := by
  refine ⟨by norm_num, two_nonunit, ?_⟩
  intro a b h
  rcases dichotomy a with ha | ⟨u,hu⟩
  · exact Or.inl ha
  right
  have h1 : a = 1+2*u := by linear_combination hu
  exact (one_two_unit u).dvd_mul_left.mp (by rwa [← h1])

lemma finite_two_order {x : D} (hx : x ≠ 0) :
    ∃ n : ℕ, (2 : D)^n ∣ x ∧ ¬ (2 : D)^(n+1) ∣ x := by
  obtain ⟨m,d,hd,h⟩ := present x
  have hm : m ≠ 0 := by
    intro e
    apply hx
    exact (mul_eq_zero.mp (show x*(d:D) = 0 by simpa [e] using h)).resolve_right (int_unit hd).ne_zero
  let k := multiplicity (2:ℤ) m
  obtain ⟨b,hmb,hb⟩ := (Int.finiteMultiplicity_iff.mpr
    ⟨(by norm_num : (2:ℤ).natAbs ≠ 1),hm⟩).exists_eq_pow_mul_and_not_dvd
  have h' : (m : D) = (2:D)^k * (b:D) := by exact_mod_cast hmb
  have hu := int_unit ((Int.not_even_iff_odd).mp (fun hh => hb hh.two_dvd))
  refine ⟨k, ?_, ?_⟩
  · exact (int_unit hd).dvd_mul_right.mp (by rw [h,h']; exact dvd_mul_right _ _)
  · intro h0
    have hh := h0.trans (dvd_mul_right x (d:D))
    rw [h,h',pow_succ] at hh
    exact two_nonunit (isUnit_of_dvd_unit ((mul_dvd_mul_iff_left
      (pow_ne_zero k two_is_prime.ne_zero)).mp hh) hu)

end MagicHourglass
namespace MagicHourglass
open Polynomial

def quartAux {R : Type} [CommRing R] (s : R) :=
  -3*s + s^2 + 56*s^3 -60*s^4 -336*s^5 +304*s^6 +640*s^7 -128*s^8

lemma fe (s : ℚ) : revOctic s = 1 + 4 * quartAux s := by
  unfold revOctic quartAux
  ring

noncomputable def model (e u : D) : D[X] :=
  C u * (quartAux (X+C e) - C (quartAux e))

lemma model_zero (e u : D) : (model e u).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero]
  simp [model,quartAux]

lemma model_eval (e u t : D) :
    (model e u).eval t = u * (quartAux (t+e) - quartAux e) := by
  simp [model,quartAux]

lemma model_deg (e u : D) : (model e u).natDegree ≤ 8 := by
  unfold model quartAux
  compute_degree!

lemma rev_square {x : ℚ} {r : D} (h : x^2 = (r:ℚ)) :
    ∃ w : D, w^2 = r := by
  have ho : Odd (x^2).den := by rw [h]; exact r.property
  rw [Rat.den_pow] at ho
  refine ⟨⟨x,(Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp ho⟩, ?_⟩
  apply Subtype.ext
  exact h

lemma even_root {r : D} (h : ∃ w : D, w^2 = 1+4*r) (hr : (2:D) ∣ r) :
    ∃ z : D, (2:D) ∣ z ∧ z^2+z = r := by
  obtain ⟨w,hw⟩ := h
  have h1 : (2:D) ∣ w-1 := by
    apply two_is_prime.dvd_of_dvd_pow (n := 2)
    exact ⟨1 + 2*r - w, by linear_combination hw⟩
  obtain ⟨z,hz⟩ := h1
  have he : z^2+z = r := by
    rw [show w = 1+2*z by linear_combination hz] at hw
    apply mul_left_cancel₀ (show (4:D) ≠ 0 by norm_num)
    linear_combination hw
  rcases dichotomy z with h|⟨y,hy⟩
  · exact ⟨z,h,he⟩
  · exact ⟨-1-z,⟨-1-y,by linear_combination -hy⟩,by linear_combination he⟩

lemma centre_integral {e : ℚ} (he : centre e) : e ∈ atTwo := by
  rcases he with rfl|rfl
  · exact zero_mem _
  · change Odd (1/3 : ℚ).den
    rw [one_div, Rat.den_inv_of_ne_zero (by norm_num)]
    norm_num
    <;> decide

@[simp] private lemma d_ofNat (n : ℕ) [n.AtLeastTwo] :
    ((ofNat(n) : D) : ℚ) = ofNat(n) := by
  change atTwo.subtype (ofNat(n) : D) = _
  rw [map_ofNat]

theorem reduce_to_model (h : type_of% @OMA.S_mo_409340.main) :
    ∃ e u t z : D, centre (e:ℚ) ∧ (1+4*quartAux e)*u = 1 ∧
    (2 : D) ∣ t ∧ t ≠ 0 ∧ (2:D) ∣ z ∧ z^2 + z = (model e u).eval t := by
  obtain ⟨e,t,w,he,⟨m,d,hd,hmd⟩,ht,hw⟩ := local_point h
  let E : D := ⟨e, centre_integral he⟩
  obtain ⟨r,hr⟩ := isUnit_iff_exists_inv.mp (int_unit hd)
  let T : D := 2*(m*r)
  have hT : (T:ℚ) = t := by
    have h' := congrArg atTwo.subtype hr
    simp only [map_mul, map_intCast, map_one, Subring.subtype_apply] at h'
    change ((2*((m:D)*r) : D) : ℚ) = t
    push_cast
    simp only [d_ofNat]
    linear_combination t*h' - (r:ℚ)*hmd
  have hi : IsUnit (1+4*quartAux E) := by
    convert one_two_unit (2*quartAux E) using 1
    ring
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp hi
  have hq : revOctic e * (u:ℚ) = 1 := by
    rw [fe]
    simpa [quartAux,E] using congrArg atTwo.subtype hu
  have hh : w^2 = ((1+4*(model E u).eval T : D) : ℚ) := by
    have hh' : revOctic (t+e) * (u:ℚ) = w^2 := by rw [hw, mul_right_comm,hq,one_mul]
    rw [fe] at hq hh'
    rw [model_eval]
    have hc (x : D) : ((quartAux x : D) : ℚ) = quartAux (x:ℚ) := by simp [quartAux]
    push_cast
    simp only [d_ofNat]
    rw [hc, hc]
    change w^2 = 1+4*((u:ℚ)*(quartAux ((T:ℚ)+e)-quartAux e))
    rw [hT]
    linear_combination hq - hh'
  have hg : (2 : D) ∣ (model E u).eval T := by
    obtain ⟨P,hP⟩ := X_dvd_iff.mpr (model_zero E u)
    rw [hP,eval_mul,eval_X]
    exact dvd_mul_of_dvd_left ⟨(m:D)*r,rfl⟩ _
  obtain ⟨z,hz,hzz⟩ := even_root (rev_square hh) hg
  refine ⟨E,u,T,z,he,hu,⟨(m:D)*r,rfl⟩,?_,hz,hzz⟩
  intro h0
  exact ht (hT.symm.trans (by rw [h0]; rfl))

end MagicHourglass

namespace MagicHourglass

open Polynomial

-- 有限代数的极大理想收缩后仍极大，所以 2 仍在 Jacobson 根中。
private theorem tr_inverse {R : Type} [CommRing R]
    (hu : ∀ x : R, IsUnit (1 + 2*x)) {W L : R[X]}
    (hw : W.Monic) (hl : (2 : R[X]) ∣ L - 1) :
    ∃ A : R[X], W ∣ L*A - 1 := by
  letI : Module.Finite R (AdjoinRoot W) := hw.finite_adjoinRoot
  have hR : (2 : R) ∈ Ideal.jacobson (⊥ : Ideal R) := by
    apply Ideal.mem_jacobson_bot.mpr
    intro x
    rw [add_comm]
    exact hu x
  have hW : (2 : AdjoinRoot W) ∈ Ideal.jacobson (⊥ : Ideal (AdjoinRoot W)) := by
    rw [Ideal.jacobson, Ideal.mem_sInf] at hR ⊢
    intro I hI
    letI : I.IsMaximal := hI.2
    have hc : (2 : R) ∈ I.comap (algebraMap R (AdjoinRoot W)) :=
      @hR (I.comap (algebraMap R (AdjoinRoot W)))
        ⟨bot_le, Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := R) I⟩
    change algebraMap R (AdjoinRoot W) (2 : R) ∈ I at hc
    rwa [map_ofNat] at hc
  obtain ⟨B, hB⟩ := hl
  have hL : IsUnit (AdjoinRoot.mk W L) := by
    apply Ideal.isUnit_of_sub_one_mem_jacobson_bot
    have he := congrArg (AdjoinRoot.mk W) hB
    rw [map_sub, map_one, map_mul, map_ofNat] at he
    rw [he]
    exact Ideal.mul_mem_right _ _ hW
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hL
  obtain ⟨A, hA⟩ := AdjoinRoot.mk_surjective b
  refine ⟨A, AdjoinRoot.mk_eq_mk.mp ?_⟩
  rw [map_mul, map_one, hA, hb]

-- 以 1 + Y(0) 的逆元修正 Y，同时令常数项归零并增加一个 X 因子。
private theorem tr_step {R : Type} [CommRing R] {G Y P : R[X]}
    (hg : G.coeff 0 = 0) (hy : IsUnit (1 + Y.coeff 0))
    (hp : P ∣ Y^2 + Y - G) :
    ∃ T : R[X], T.coeff 0 = 0 ∧ X * P ∣ T^2 + T - G := by
  obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp hy
  let T := Y - (Y^2 + Y - G) * C a
  have ht : T.coeff 0 = 0 := by
    simp only [T, sq, coeff_sub, coeff_add, mul_coeff_zero, coeff_C_zero, hg]
    calc
      _ = Y.coeff 0 * (1 - (1 + Y.coeff 0) * a) := by ring
      _ = 0 := by rw [ha, sub_self, mul_zero]
  have hx : X ∣ 1 - (1 + Y + T) * C a := by
    rw [X_dvd_iff, coeff_sub, coeff_one_zero, mul_coeff_zero, coeff_C_zero,
      coeff_add, ht, add_zero, coeff_add, coeff_one_zero, ha, sub_self]
  refine ⟨T, ht, ?_⟩
  have heq : T^2 + T - G = (1 - (1 + Y + T) * C a) * (Y^2 + Y - G) := by
    dsimp only [T]
    ring
  rw [heq]
  exact mul_dvd_mul hx hp

theorem transfer {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (hu : ∀ x : R, IsUnit (1 + 2*x))
    (G Z M W U V L : R[X]) (k : R)
    (hg : G.coeff 0 = 0) (hz : Z.coeff 0 = 0)
    (hm : M ≠ 0) (hw : W.Monic) (hw3 : W.natDegree = 3)
    (hw2 : (2 : R) ∣ W.coeff 0)
    (hl : (2 : R[X]) ∣ L - 1)
    (he : M ∣ Z^2 + Z - G)
    (hlm : U + V * (1 + 2*Z) = M*L)
    (huw : U^2 - (1+4*G)*V^2 = C k * M * W^2) :
    ∃ Z' : R[X], Z'.coeff 0 = 0 ∧ X^3 * W ∣ Z'^2 + Z' - G := by
  obtain ⟨A, hA⟩ := tr_inverse hu hw hl
  obtain ⟨D, hD⟩ := he
  have hn : M*L^2 - 2*L*(1+2*Z)*V + 4*D*V^2 = C k * W^2 := by
    apply mul_left_cancel₀ hm
    calc
      _ = (M*L - V*(1+2*Z))^2 - ((1+2*Z)^2 - 4*(M*D))*V^2 := by ring
      _ = M * (C k * W^2) := by
        rw [← hlm, add_sub_cancel_right, ← hD,
          show (1+2*Z)^2 - 4*(Z^2 + Z - G) = 1+4*G by ring, huw]
        ring
  let Y := Z - 2*(D*V*A)
  have hy : IsUnit (1 + Y.coeff 0) := by
    simp only [Y, coeff_sub, hz, mul_coeff_zero, coeff_ofNat_zero]
    rw [zero_sub, ← mul_neg]
    exact hu _
  have hp : W ∣ Y^2 + Y - G := by
    have hfactor : Y^2 + Y - G =
        D * (A^2 * (C k * W^2) - (L*A - 1) * (M*(L*A + 1) - 2*(1+2*Z)*V*A)) := by
      calc
        _ = (Z^2 + Z - G) - 2*(1+2*Z)*D*V*A + 4*D^2*V^2*A^2 := by
          dsimp only [Y]
          ring
        _ = _ := by
          rw [hD, ← hn]
          ring
    rw [hfactor]
    apply dvd_mul_of_dvd_right
    apply dvd_sub
    · apply dvd_mul_of_dvd_right
      apply dvd_mul_of_dvd_right
      exact dvd_pow_self W two_ne_zero
    · exact dvd_mul_of_dvd_left hA _
  obtain ⟨Y₁, h₁, hp₁⟩ := tr_step hg hy hp
  obtain ⟨Y₂, h₂, hp₂⟩ := tr_step (Y := Y₁) hg (by simp [h₁]) hp₁
  obtain ⟨Y₃, h₃, hp₃⟩ := tr_step (Y := Y₂) hg (by simp [h₂]) hp₂
  refine ⟨Y₃, h₃, ?_⟩
  rw [show (X : R[X])^3 * W = X * (X * (X * W)) by ring]
  exact hp₃

end MagicHourglass
namespace MagicHourglass
open Polynomial

structure Stage (G A Z : D[X]) (n : ℕ) : Prop where
  mon : A.Monic
  deg : A.natDegree = 3
  small : (2:D[X])^n ∣ A - X^3
  exactVal : ¬ (2:D)^(n+1) ∣ A.coeff 2
  zero : Z.coeff 0 = 0
  root : X^3 * A ∣ Z^2 + Z - G

lemma seed {G : D[X]} (hg : G.coeff 0 = 0) {t z : D} (ht : (2:D) ∣ t)
    (ht0 : t ≠ 0) (hz : (2:D) ∣ z) (he : z^2 + z = G.eval t) :
    ∃ n : ℕ, 0 < n ∧ ∃ A Z, Stage G A Z n := by
  obtain ⟨n,hn,hn'⟩ := finite_two_order ht0
  have hp : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact hn' (by simpa using ht))
  have h0 : X-C t ∣ (C z)^2 + C z - G := by
    rw [dvd_iff_isRoot]
    simp [IsRoot, he]
  obtain ⟨r,hr⟩ := hz
  obtain ⟨Y₁,h₁,p₁⟩ := tr_step hg (by rw [coeff_C_zero,hr]; exact one_two_unit _) h0
  obtain ⟨Y₂,h₂,p₂⟩ := tr_step hg (by rw [h₁,add_zero]; exact isUnit_one) p₁
  obtain ⟨Y₃,h₃,p₃⟩ := tr_step hg (by rw [h₂,add_zero]; exact isUnit_one) p₂
  obtain ⟨Y₄,h₄,p₄⟩ := tr_step hg (by rw [h₃,add_zero]; exact isUnit_one) p₃
  obtain ⟨Y₅,h₅,p₅⟩ := tr_step hg (by rw [h₄,add_zero]; exact isUnit_one) p₄
  refine ⟨n,hp, X^2 * (X-C t), Y₅, (monic_X.pow 2).mul (monic_X_sub_C _), ?_, ?_, ?_, h₅, ?_⟩
  · rw [natDegree_mul (by simp) (X_sub_C_ne_zero _),natDegree_X_pow,natDegree_X_sub_C]
  · obtain ⟨b,hb⟩ := hn
    refine ⟨-C b * X^2, ?_⟩
    rw [hb,map_mul,map_pow,map_ofNat]
    ring
  · rw [coeff_X_pow_mul,coeff_sub,coeff_X_zero,coeff_C_zero,zero_sub,dvd_neg]
    exact hn'
  · convert p₅ using 1
    ring

end MagicHourglass

namespace MagicHourglass

open Polynomial

private theorem sel_cramer {R : Type} [CommRing R]
    (a b c d e f g h i u v w : R)
    (hd : IsUnit (a * (e*i - f*h) - b * (d*i - f*g) + c * (d*h - e*g))) :
    ∃ x y z : R, x*a + y*b + z*c = u ∧
      x*d + y*e + z*f = v ∧ x*g + y*h + z*i = w := by
  obtain ⟨r, hr⟩ := hd.exists_left_inv
  refine ⟨r * (u * (e*i - f*h) - b * (v*i - f*w) + c * (v*h - e*w)),
          r * (a * (v*i - f*w) - u * (d*i - f*g) + c * (d*w - v*g)),
          r * (a * (e*w - v*h) - b * (d*w - v*g) + u * (d*h - e*g)),
          ?_, ?_, ?_⟩
  · calc
      _ = r * (a * (e*i - f*h) - b * (d*i - f*g) + c * (d*h - e*g)) * u := by ring
      _ = u := by rw [hr, one_mul]
  · calc
      _ = r * (a * (e*i - f*h) - b * (d*i - f*g) + c * (d*h - e*g)) * v := by ring
      _ = v := by rw [hr, one_mul]
  · calc
      _ = r * (a * (e*i - f*h) - b * (d*i - f*g) + c * (d*h - e*g)) * w := by ring
      _ = w := by rw [hr, one_mul]

private theorem sel_solve {R : Type} [CommRing R]
    (hu : ∀ x : R, IsUnit (1 + 2*x))
    (a b c d e f g h i u v w : R) :
    ∃ x y z : R, x*(1 + 2*a) + y*(2*b) + z*(2*c) = u ∧
      x*(2*d) + y*(1 + 2*e) + z*(2*f) = v ∧
      x*(2*g) + y*(2*h) + z*(1 + 2*i) = w := by
  apply sel_cramer
  convert hu (a * ((1 + 2*e)*(1 + 2*i) - 2*f*(2*h)) + e + i + 2*(e*i - f*h)
    - b * (2*d*(1 + 2*i) - 2*f*(2*g)) + c * (2*d*(2*h) - (1 + 2*e)*(2*g))) using 1 <;> ring

private theorem sel_mod_C {R : Type} [CommRing R] (a : R) (p q : R[X]) :
    (C a * p) %ₘ q = C a * (p %ₘ q) := by
  simpa only [smul_eq_C_mul] using (smul_modByMonic (q := q) a p)

theorem selectV {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (hu : ∀ x : R, IsUnit (1 + 2*x))
    (M S J P T : R[X])
    (hm : M.Monic) (hm6 : M.natDegree = 6)
    (hj : J.Monic) (hj8 : J.natDegree = 8)
    (hs : (2 : R[X]) ∣ S - 1)
    (hp : (2 : R[X]) ∣ P - 1) :
    ∃ V : R[X], V.natDegree ≤ 2 ∧
      ∀ i : ℕ, 4 ≤ i → i ≤ 6 →
        T.coeff i = ((reflect 6 (V*S %ₘ M) * P) %ₘ J).coeff i := by
  let F : R[X] → R[X] := fun V => (reflect 6 (V*S %ₘ M) * P) %ₘ J
  have hadd (V W : R[X]) : F (V + W) = F V + F W := by
    unfold F
    rw [add_mul, add_modByMonic, reflect_add, add_mul, add_modByMonic]
  have hmul (a : R) (V : R[X]) : F (C a * V) = C a * F V := by
    unfold F
    rw [mul_assoc, sel_mod_C, reflect_C_mul, mul_assoc, sel_mod_C]
  obtain ⟨s, hs'⟩ := hs
  obtain ⟨p, hp'⟩ := hp
  have hcol (n : ℕ) (hn : n ≤ 2) :
      ∃ A : R[X], F (X ^ n) = X ^ (6 - n) + C (2 : R) * A := by
    have hm' : (X : R[X]) ^ n %ₘ M = X ^ n := by
      apply (modByMonic_eq_self_iff hm).mpr
      apply degree_lt_degree
      rw [natDegree_X_pow, hm6]
      omega
    have hj' : (X : R[X]) ^ (6 - n) %ₘ J = X ^ (6 - n) := by
      apply (modByMonic_eq_self_iff hj).mpr
      apply degree_lt_degree
      rw [natDegree_X_pow, hj8]
      omega
    have hS : X ^ n * S = X ^ n + C (2 : R) * (X ^ n * s) := by
      rw [C_ofNat, sub_eq_iff_eq_add.mp hs']
      ring
    have hP (Q : R[X]) : (X ^ (6 - n) + C (2 : R) * Q) * P =
        X ^ (6 - n) + C (2 : R) * (X ^ (6 - n) * p + Q * P) := by
      rw [C_ofNat, sub_eq_iff_eq_add.mp hp']
      ring
    refine ⟨(X ^ (6 - n) * p + reflect 6 ((X ^ n * s) %ₘ M) * P) %ₘ J, ?_⟩
    unfold F
    rw [hS, add_modByMonic, hm', sel_mod_C, reflect_add, reflect_monomial,
      revAt_le (show n ≤ 6 by omega), reflect_C_mul, hP, add_modByMonic, hj', sel_mod_C]
  obtain ⟨A, hA⟩ := hcol 0 (by decide)
  obtain ⟨B, hB⟩ := hcol 1 (by decide)
  obtain ⟨D, hD⟩ := hcol 2 (by decide)
  obtain ⟨x, y, z, h6, h5, h4⟩ := sel_solve hu
    (A.coeff 6) (B.coeff 6) (D.coeff 6)
    (A.coeff 5) (B.coeff 5) (D.coeff 5)
    (A.coeff 4) (B.coeff 4) (D.coeff 4)
    (T.coeff 6) (T.coeff 5) (T.coeff 4)
  refine ⟨C x * X ^ 0 + C y * X ^ 1 + C z * X ^ 2, ?_, ?_⟩
  · apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · exact (natDegree_C_mul_le _ _).trans (by simp)
      · exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  · intro i hi hi'
    change T.coeff i = (F (C x * X ^ 0 + C y * X ^ 1 + C z * X ^ 2)).coeff i
    rw [hadd, hadd, hmul, hmul, hmul, hA, hB, hD]
    rcases (show i = 6 ∨ i = 5 ∨ i = 4 by omega) with rfl | rfl | rfl
    · simpa [coeff_X_pow] using h6.symm
    · simpa [coeff_X_pow] using h5.symm
    · simpa [coeff_X_pow] using h4.symm

end MagicHourglass

namespace MagicHourglass

open Polynomial

private theorem rf_sq {R : Type} [CommRing R] {F : R[X]} {n : ℕ}
    (h : F.natDegree ≤ n) :
    reflect (n + n) (F^2) = (reflect n F)^2 := by
  rw [pow_two, pow_two]
  exact reflect_mul F F h h

theorem reflect_equation {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (M H U V J B P : R[X]) (m : R)
    (hm : M.Monic) (hm6 : M.natDegree = 6)
    (hh : H.natDegree ≤ 8) (hj : J = reflect 8 H)
    (hu6 : U.natDegree ≤ 6) (hv2 : V.natDegree ≤ 2)
    (hmd : M ∣ U^2 - H*V^2)
    (hroot : J ∣ C m * reflect 6 M * P^2 - 1)
    (hb : J ∣ reflect 6 U * P - B) :
    J ∣ C m * B^2 - reflect 6 ((U^2 - H*V^2) /ₘ M) := by
  have hv4 : (V^2).natDegree ≤ 4 := natDegree_pow_le_of_le 2 hv2
  have hn : (U^2 - H*V^2).natDegree ≤ 12 :=
    (natDegree_sub_le _ _).trans
      (max_le (natDegree_pow_le_of_le 2 hu6) (natDegree_mul_le_of_le hh hv4))
  obtain ⟨Q, hQ⟩ := hmd
  rw [hQ, mul_divByMonic_cancel_left Q hm]
  have hq : Q.natDegree ≤ 6 := by
    rw [← mul_divByMonic_cancel_left Q hm, ← hQ, natDegree_divByMonic _ hm, hm6]
    omega
  have he : (reflect 6 U)^2 - J * (reflect 2 V)^2 = reflect 6 M * reflect 6 Q := by
    calc
      _ = reflect 12 (U^2 - H*V^2) := by
        rw [reflect_sub, ← rf_sq hu6, ← rf_sq hv2, hj, ← reflect_mul H (V^2) hh hv4]
      _ = reflect 12 (M * Q) := by rw [hQ]
      _ = _ := reflect_mul M Q hm6.le hq
  obtain ⟨a, ha⟩ := hroot
  obtain ⟨b, hb'⟩ := hb
  refine ⟨C m * P^2 * (reflect 2 V)^2 + a * reflect 6 Q -
    C m * (reflect 6 U * P + B) * b, ?_⟩
  linear_combination C m * P^2 * he + reflect 6 Q * ha - C m * (reflect 6 U * P + B) * hb'

end MagicHourglass

namespace MagicHourglass

open Polynomial

private theorem rel_coeff_ne {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (hu : ∀ x : R, IsUnit (1 + 2*x))
    {J P : R[X]} {b : R} (hj4 : (4 : R[X]) ∣ J - X^8)
    (hb : IsUnit b) (hp : P.coeff 0 = 2*b) :
    ((X^7 * P) %ₘ J).coeff 7 ≠ 0 := by
  obtain ⟨K, hK⟩ := hj4
  have hprod (D : R[X]) : (J * D).coeff 7 = 4 * (K * D).coeff 7 := by
    rw [sub_eq_iff_eq_add.mp hK, add_mul, mul_assoc, coeff_add, coeff_ofNat_mul,
      coeff_X_pow_mul', if_neg (by decide : ¬ (8 : ℕ) ≤ 7), add_zero]
  rw [modByMonic_eq_sub_mul_div, coeff_sub, hprod, coeff_X_pow_mul',
    if_pos (le_refl 7), Nat.sub_self, hp]
  let c := (K * ((X^7 * P) /ₘ J)).coeff 7
  obtain ⟨d, hd⟩ := hb.exists_right_inv
  have he : 2*b - 4*c = 2*b * (1 + 2*(-(d*c))) := by
    calc
      _ = 2*b - 4*(b*d)*c := by rw [hd, mul_one]
      _ = _ := by ring
  change 2*b - 4*c ≠ 0
  rw [he]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hb.ne_zero) (hu _).ne_zero

private theorem rel_elim {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (hu : ∀ x : R, IsUnit (1 + 2*x))
    {J B P : R[X]} {m : R} (hj8 : J.Monic) (hjn : J.natDegree = 8)
    (hj4 : (4 : R[X]) ∣ J - X^8)
    (hmi : IsUnit m) (hbi : IsUnit (B.coeff 0))
    (hb : B.natDegree ≤ 7) (hz : ∀ i : ℕ, 4 ≤ i → i ≤ 6 → B.coeff i = 0)
    (hp : P.natDegree ≤ 6) (hc : J ∣ C m * B^2 - P) :
    B.natDegree ≤ 3 ∧ C m * B^2 = P := by
  have hsmall (F : R[X]) (hf : F.natDegree ≤ 6) : F %ₘ J = F :=
    (modByMonic_eq_self_iff hj8).mpr (degree_lt_degree (by omega))
  have hmod := modByMonic_eq_of_dvd_sub hj8 hc
  rw [hsmall P hp] at hmod
  let W := B - C (B.coeff 7) * X^7
  have hw : W.natDegree ≤ 3 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    dsimp only [W]
    rw [coeff_sub, coeff_C_mul_X_pow]
    by_cases h : i = 7
    · rw [if_pos h, h, sub_self]
    rw [if_neg h, sub_zero]
    by_cases h6 : i ≤ 6
    · exact hz i hi h6
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hw0 : (B + W).coeff 0 = 2 * B.coeff 0 := by
    simp [W, coeff_C_mul_X_pow, two_mul]
  have hne := rel_coeff_ne hu hj4 hbi hw0
  have hs : (C m * W^2).natDegree ≤ 6 :=
    (natDegree_C_mul_le _ _).trans (natDegree_pow_le_of_le 2 hw)
  -- 平方差提出七次项，剩下的因子在取余后仍有非零的七次系数。
  have hsplit : C m * B^2 = C m * W^2 +
      C (m * B.coeff 7) * (X^7 * (B + W)) := by
    rw [map_mul]
    dsimp only [W]
    ring
  have h7 : B.coeff 7 = 0 := by
    have hscale (a : R) (F : R[X]) : (C a * F) %ₘ J = C a * (F %ₘ J) := by
      rw [← smul_eq_C_mul, smul_modByMonic, smul_eq_C_mul]
    have he := hmod
    rw [hsplit, add_modByMonic, hsmall _ hs, hscale] at he
    have he7 := congrArg (fun F : R[X] => F.coeff 7) he
    simp only [coeff_add,
      coeff_eq_zero_of_natDegree_lt (show (C m * W^2).natDegree < 7 by omega),
      coeff_eq_zero_of_natDegree_lt (show P.natDegree < 7 by omega), zero_add] at he7
    rw [coeff_C_mul] at he7
    exact (mul_eq_zero_iff_left hmi.ne_zero).mp ((mul_eq_zero_iff_right hne).mp he7)
  have hb3 : B.natDegree ≤ 3 := by simpa [W, h7] using hw
  have hb6 : (C m * B^2).natDegree ≤ 6 :=
    (natDegree_C_mul_le _ _).trans (natDegree_pow_le_of_le 2 hb3)
  rw [hsmall _ hb6] at hmod
  exact ⟨hb3, hmod⟩

theorem relation {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (hu : ∀ x : R, IsUnit (1 + 2*x))
    (M H U V J B : R[X]) (m : R)
    (hm : M.Monic) (hm6 : M.natDegree = 6)
    (hh : H.natDegree ≤ 8) (hj : J = reflect 8 H)
    (hj8 : J.Monic) (hjn : J.natDegree = 8)
    (hj4 : (4 : R[X]) ∣ J - X^8)
    (hu6 : U.natDegree ≤ 6) (hv2 : V.natDegree ≤ 2)
    (hmd : M ∣ U^2 - H*V^2)
    (hmi : IsUnit m) (hbi : IsUnit (B.coeff 0))
    (hb : B.natDegree ≤ 7) (hz : ∀ i : ℕ, 4 ≤ i → i ≤ 6 → B.coeff i = 0)
    (hc : J ∣ C m * B^2 - reflect 6 ((U^2 - H*V^2) /ₘ M)) :
    B.natDegree ≤ 3 ∧ U^2 - H*V^2 = C m * M * (reflect 3 B)^2 := by
  let Q := (U^2 - H*V^2) /ₘ M
  have hn : (U^2 - H*V^2).natDegree ≤ 12 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_pow_le_of_le 2 hu6
    · exact natDegree_mul_le_of_le hh (natDegree_pow_le_of_le 2 hv2)
  have hq : Q.natDegree ≤ 6 := by
    dsimp only [Q]
    rw [natDegree_divByMonic _ hm, hm6]
    omega
  have hr : (reflect 6 Q).natDegree ≤ 6 :=
    natDegree_reflect_le.trans (max_le le_rfl hq)
  obtain ⟨hb3, he⟩ := rel_elim hu hj8 hjn hj4 hmi hbi hb hz hr hc
  refine ⟨hb3, ?_⟩
  have hrev : reflect 6 (B^2) = (reflect 3 B)^2 := by
    rw [pow_two, pow_two]
    exact reflect_mul B B hb3 hb3
  have hQ : Q = C m * (reflect 3 B)^2 := by
    calc
      Q = reflect 6 (reflect 6 Q) := reflect_reflect.symm
      _ = _ := by rw [← he, reflect_C_mul, hrev]
  have hfac := modByMonic_add_div (U^2 - H*V^2) M
  rw [(modByMonic_eq_zero_iff_dvd hm).mpr hmd, zero_add] at hfac
  calc
    _ = M * Q := hfac.symm
    _ = _ := by rw [hQ]; ring

end MagicHourglass
namespace MagicHourglass

open Polynomial

private lemma of_mod_two {a : D} (h : (2:D) ∣ a-1) : IsUnit a := by
  obtain ⟨x,hx⟩ := h
  rw [show a = 1+2*x by linear_combination hx]
  exact one_two_unit x

private lemma jet_monic {n : ℕ} {p : D[X]} (hp : p.natDegree ≤ n)
    (hn : p.coeff n = 1) : p.Monic ∧ p.natDegree = n := by
  have hle : n ≤ p.natDegree := le_natDegree_of_ne_zero (by rw [hn]; exact one_ne_zero)
  have he := le_antisymm hp hle
  exact ⟨by rw [Monic,leadingCoeff,he,hn],he⟩

private lemma j_monic (G : D[X]) (hg : G.coeff 0 = 0) (hgd : G.natDegree ≤ 8) :
    (1+4*G).natDegree ≤ 8 ∧ (reflect 8 (1+4*G)).Monic ∧
    (reflect 8 (1+4*G)).natDegree = 8 ∧ (4:D[X]) ∣ reflect 8 (1+4*G) - X^8 := by
  have hd : (1+4*G).natDegree ≤ 8 := by
    apply (natDegree_add_le _ _).trans
    apply max_le (by simp)
    exact (natDegree_mul_le ..).trans (by simpa using hgd)
  have he : (reflect 8 (1+4*G)).coeff 8 = 1 := by
    rw [coeff_reflect,revAt_le le_rfl,Nat.sub_self,coeff_add,mul_coeff_zero,hg]
    simp
  obtain ⟨hm,hn⟩ := jet_monic (natDegree_reflect_le.trans (max_le le_rfl hd)) he
  refine ⟨hd,hm,hn,reflect 8 G,?_⟩
  rw [reflect_add,reflect_one,← C_ofNat,reflect_C_mul]
  ring

private lemma jet_make {M J Q : D[X]} {q : D} (hm : C (2*q) ∣ M-X^6)
    (hj : J.Monic) (hjn : J.natDegree = 8) (hq : Q.natDegree ≤ 7) :
    ∃ T, (reflect 6 M * (1 + C q * Q)) %ₘ J = 1 + C q * T ∧
       (2:D[X]) ∣ T-Q := by
  obtain ⟨K,hK⟩ := hm
  let F := (reflect 6 K * (1 + C q * Q)) %ₘ J
  have hM : reflect 6 M = 1 + C (2*q) * reflect 6 K := by
    rw [show M = X^6 + C (2*q)*K by linear_combination hK,
      reflect_add,reflect_monomial,revAt_le le_rfl,reflect_C_mul]
    simp
  have he : reflect 6 M * (1 + C q * Q) =
      1 + C q * Q + C q * (C 2 * (reflect 6 K * (1+C q*Q))) := by
    rw [hM,map_mul]
    ring
  have h0 : (1:D[X]) %ₘ J = 1 := (modByMonic_eq_self_iff hj).mpr
    (degree_lt_degree (by rw [hjn,natDegree_one]; decide))
  have h1 : Q %ₘ J = Q := (modByMonic_eq_self_iff hj).mpr (degree_lt_degree (by omega))
  refine ⟨Q+2*F,?_,F,by ring⟩
  unfold F
  rw [he,add_modByMonic,add_modByMonic,sel_mod_C,sel_mod_C,sel_mod_C,h0,h1,C_ofNat]
  ring

private lemma jet_choice (M S J Q : D[X]) (q : D)
    (hm : M.Monic) (hm6 : M.natDegree = 6) (hj : J.Monic) (hjn : J.natDegree = 8)
    (hM : C (2*q) ∣ M-X^6)
    (hs : (2:D[X]) ∣ S-1) (hq : (2:D) ∣ q)
    (hd : Q.natDegree ≤ 7) (hQ : IsUnit (Q.coeff 1)) :
    let P := 1 + C q * Q
    ∃ V U L B : D[X], V.natDegree ≤ 2 ∧ U.natDegree ≤ 6 ∧
      U+V*S = M*L ∧ (2:D[X]) ∣ L-1 ∧ B.natDegree ≤ 7 ∧
      (∀ i : ℕ, 4 ≤ i → i ≤ 6 → B.coeff i = 0) ∧
      J ∣ reflect 6 U * P - B ∧ IsUnit (B.coeff 0) ∧ C q ∣ B-1 ∧
      ∃ u : D, IsUnit u ∧ B.coeff 1 = q*u := by
  intro P
  obtain ⟨T,ht,ht2⟩ := jet_make hM hj hjn hd
  have hp : (2:D[X]) ∣ P - 1 := by
    rw [show P-1 = C q * Q by unfold P; ring]
    exact dvd_mul_of_dvd_left (by simpa only [C_ofNat] using _root_.map_dvd C hq) _
  obtain ⟨v,hv,hsys⟩ := selectV one_two_unit M S J P T hm hm6 hj hjn hs hp
  let E := v*S %ₘ M
  let F := reflect 6 E * P %ₘ J
  let V := C q * v
  let U := M - C q * E
  let L := 1 + C q * (v*S /ₘ M)
  let B := 1 + C q * (T-F)
  have hE : E.natDegree ≤ 6 := (natDegree_modByMonic_le (v*S) hm).trans hm6.le
  have hBE : B = (reflect 6 U * P) %ₘ J := by
    unfold U
    rw [reflect_sub, reflect_C_mul,sub_mul, mul_assoc (C q),sub_modByMonic,sel_mod_C]
    change B = (reflect 6 M * (1+C q*Q)) %ₘ J - C q * F
    rw [ht]
    unfold B
    ring
  have hb0 : C q ∣ B-1 := ⟨T-F, by unfold B; ring⟩
  have hq2 : (2:D[X]) ∣ C q := by simpa only [C_ofNat] using _root_.map_dvd C hq
  have hb : IsUnit (B.coeff 0) := by
    apply of_mod_two
    have h : (2:D) ∣ (B-1).coeff 0 := (C_dvd_iff_dvd_coeff 2 (B-1)).mp (by simpa only [C_ofNat] using hq2.trans hb0) 0
    rw [coeff_sub,coeff_one_zero] at h
    exact h
  refine ⟨V,U,L,B,(natDegree_C_mul_le _ _).trans hv,
    (natDegree_sub_le _ _).trans (max_le hm6.le ((natDegree_C_mul_le _ _).trans hE)),
    ?_,?_,?_,?_,?_,hb,hb0,?_⟩
  · dsimp [U,V,L,E]
    linear_combination -C q * modByMonic_add_div (v*S) M
  · refine hq2.trans ⟨v*S /ₘ M, ?_⟩
    unfold L
    ring
  · rw [hBE]
    have h := natDegree_modByMonic_lt (reflect 6 U * P) hj
      (fun h => by rw [h,natDegree_one] at hjn; contradiction)
    omega
  · intro i hi hi'
    have hf : T.coeff i = F.coeff i := hsys i hi hi'
    simp [B,coeff_C_mul, coeff_one,show i ≠ 0 by omega,hf]
  · rw [hBE]
    exact dvd_sub_comm.mp (dvd_modByMonic_sub ..)
  · refine ⟨(T-F).coeff 1,?_,by simp [B,coeff_one]⟩
    have hf : (2:D[X]) ∣ F - reflect 6 v := by
      have hmv : v %ₘ M = v := (modByMonic_eq_self_iff hm).mpr (degree_lt_degree (by omega))
      have hrv : (reflect 6 v) %ₘ J = reflect 6 v := by
        have hx : (reflect 6 v).natDegree ≤ 6 :=
          natDegree_reflect_le.trans (max_le le_rfl (by omega))
        exact (modByMonic_eq_self_iff hj).mpr (degree_lt_degree (by omega))
      obtain ⟨p,hp'⟩ := hp
      obtain ⟨s,hs'⟩ := hs
      have he : E = v+C 2*((v*s)%ₘ M) := by
        unfold E
        rw [show v*S = v+C 2*(v*s) by rw [C_ofNat]; linear_combination v*hs',
          add_modByMonic,hmv,sel_mod_C]
      have h : reflect 6 E * P = reflect 6 v +
          C 2*(reflect 6 v*p + reflect 6 ((v*s)%ₘ M)*P) := by
        rw [he,reflect_add,reflect_C_mul,C_ofNat]
        linear_combination reflect 6 v*hp'
      unfold F
      rw [h,add_modByMonic,hrv,sel_mod_C,C_ofNat]
      exact ⟨_,by rw [add_sub_cancel_left]⟩
    have hF := (C_dvd_iff_dvd_coeff 2 _).mp (by simpa only [C_ofNat] using hf :
      C 2 ∣ F - reflect 6 v) 1
    rw [coeff_sub,coeff_reflect,revAt_le (by decide),coeff_eq_zero_of_natDegree_lt (show v.natDegree < 6-1 by omega),
      sub_zero] at hF
    have ht' := (C_dvd_iff_dvd_coeff 2 _).mp (by simpa only [C_ofNat] using ht2 : C 2 ∣ T-Q) 1
    rw [coeff_sub] at ht'
    obtain ⟨x,hx⟩ := dvd_sub ht' hF
    obtain ⟨a,ha⟩ := hQ.exists_right_inv
    rw [coeff_sub]
    have hh : T.coeff 1 - F.coeff 1 = Q.coeff 1 * (1+2*(a*x)) := by
      linear_combination hx - 2*x*ha
    rw [hh]
    exact hQ.mul (one_two_unit _)

end MagicHourglass
namespace MagicHourglass

open Polynomial

def Branch (G A : D[X]) (k : ℕ) : Prop :=
  ∃ (m : D) (Q : D[X]), IsUnit m ∧ Q.natDegree ≤ 7 ∧ IsUnit (Q.coeff 1) ∧
    reflect 8 (1+4*G) ∣ C m * reflect 6 (X^3*A) * (1 + C ((2:D)^k)*Q)^2 - 1

lemma halve {G A Z : D[X]} {k : ℕ} (hk : 0 < k)
    (hg : G.coeff 0 = 0) (hd : G.natDegree ≤ 8)
    (ha : Stage G A Z (k+1)) (hr : Branch G A k) :
    ∃ A' Z', Stage G A' Z' k := by
  let M := X^3*A
  let H := 1+4*G
  let J := reflect 8 H
  let S := 1+2*Z
  obtain ⟨m,Q,hm,hQ,hQi,hroot⟩ := hr
  let q := (2:D)^k
  let P := 1+C q * Q
  have hM : M.Monic := (monic_X.pow _).mul ha.mon
  have hM6 : M.natDegree = 6 := by
    unfold M
    rw [natDegree_mul (by simp) ha.mon.ne_zero,natDegree_X_pow,ha.deg]
  have hMd : C (2*q) ∣ M-X^6 := by
    obtain ⟨E,hE⟩ := ha.small
    refine ⟨X^3*E,?_⟩
    unfold M q
    rw [map_mul,map_pow,map_ofNat]
    rw [sub_eq_iff_eq_add.mp hE,pow_succ]
    ring
  obtain ⟨hh,hj,hj8,hj4⟩ := j_monic G hg hd
  obtain ⟨V,U,L,B,hv,hu,hlm,hl,hb,hz,hjb,hb0,hbm,b,hbi,hb1⟩ :=
    jet_choice M S J Q q hM hM6 hj hj8 hMd ⟨Z,by unfold S;ring⟩
      (dvd_pow_self _ hk.ne') hQ hQi
  have hmd : M ∣ U^2 - H*V^2 := by
    obtain ⟨a,he⟩ := ha.root
    refine ⟨M*L^2-2*L*V*S+4*V^2*a,?_⟩
    rw [show U = M*L-V*S by linear_combination hlm]
    have he' : S^2 - H = 4*M*a := by
      unfold S H M
      linear_combination 4*he
    linear_combination V^2*he'
  have hc := reflect_equation M H U V J B P m hM hM6 hh rfl hu hv hmd hroot hjb
  obtain ⟨hb3,heq⟩ := relation one_two_unit M H U V J B m hM hM6 hh rfl hj hj8 hj4
    hu hv hmd hm hb0 hb hz hc
  obtain ⟨d,hd'⟩ := hb0.exists_left_inv
  let W := C d * reflect 3 B
  obtain ⟨hw,hw3⟩ := jet_monic (p := W) (n := 3)
    ((natDegree_C_mul_le _ _).trans (natDegree_reflect_le.trans (max_le le_rfl hb3)))
    (by unfold W; rw [coeff_C_mul, coeff_reflect, revAt_le le_rfl,Nat.sub_self,hd'])
  have hW : (2:D[X])^k ∣ W-X^3 := by
    obtain ⟨p,hp⟩ := hbm
    have h0 := congrArg (fun F : D[X] => F.coeff 0) hp
    simp only [coeff_sub,coeff_one_zero,coeff_C_mul] at h0
    have h1 : d-1 = q*(-d*p.coeff 0) := by
      linear_combination hd' - d*h0
    have h2 : C d - 1 = C q*C (-d*p.coeff 0) := by rw [←map_mul,←h1,map_sub,map_one]
    refine ⟨C d * reflect 3 p + C (-d*p.coeff 0)*X^3, ?_⟩
    have h3 : (2:D[X])^k = C q := by unfold q;rw [map_pow,map_ofNat]
    unfold W
    rw [h3,sub_eq_iff_eq_add.mp hp,reflect_add,reflect_C_mul,reflect_one]
    linear_combination X^3*h2
  have hW0 : (2:D) ∣ W.coeff 0 := by
    have h2 := (dvd_pow_self (2:D[X]) hk.ne').trans hW
    have h := (C_dvd_iff_dvd_coeff 2 _).mp (by simpa only [C_ofNat] using h2 : C 2 ∣ W-X^3) 0
    simpa using h
  have heq' : U^2 - H*V^2 = C (m*B.coeff 0^2) * M * W^2 := by
    have he : reflect 3 B = C (B.coeff 0) * W := by
      unfold W
      rw [← mul_assoc,← map_mul,mul_comm (B.coeff 0),hd',map_one,one_mul]
    rw [heq,he,map_mul,map_pow]
    ring
  obtain ⟨Z',hz',hr'⟩ := transfer one_two_unit G Z M W U V L (m*B.coeff 0^2)
    hg ha.zero hM.ne_zero hw hw3 hW0 hl ha.root hlm heq'
  refine ⟨W,Z',hw,hw3,hW,?_,hz',hr'⟩
  have hunit : IsUnit d := isUnit_of_mul_isUnit_left (y := B.coeff 0) (by rw [hd']; exact isUnit_one)
  unfold W
  rw [coeff_C_mul,coeff_reflect,revAt_le (show 2 ≤ 3 by decide)]
  change ¬ (2:D)^(k+1) ∣ d * B.coeff 1
  rw [hb1,hunit.dvd_mul_left,hbi.dvd_mul_right,pow_succ]
  intro h
  have hdv := (mul_dvd_mul_iff_left (pow_ne_zero k two_is_prime.ne_zero)).mp
    (show (2:D)^k * 2 ∣ 2^k * 1 by rwa [mul_one])
  exact two_nonunit (isUnit_iff_dvd_one.mpr hdv)

def Arithmetic : Prop :=
  ∀ (e u : D), centre (e:ℚ) → (1+4*quartAux e)*u = 1 →
    ∀ (k : ℕ) (A Z : D[X]), Stage (model e u) A Z (k+1) →
      0 < k ∧ Branch (model e u) A k

theorem exclude (arith : Arithmetic) : ¬ (type_of% @OMA.S_mo_409340.main) := by
  intro h
  obtain ⟨e,u,t,z,he,hu,ht,ht0,hz,heq⟩ := reduce_to_model h
  obtain ⟨n,hn,A,Z,hA⟩ := seed (model_zero e u) ht ht0 hz heq
  clear heq ht0 hz ht t z
  induction n generalizing A Z with
  | zero => omega
  | succ k ih =>
    obtain ⟨hk,hr⟩ := arith e u he hu k A Z hA
    obtain ⟨A',Z',hA'⟩ := halve hk (model_zero e u) (model_deg e u) hA hr
    exact ih hk A' Z' hA'

end MagicHourglass

namespace MagicHourglass

open Polynomial

noncomputable section

def pol6 : ℤ[X] := X^6 + 4*X^5 - 12*X^3 - 6*X^2 + 4*X + 2
def pol2 : ℤ[X] := X^2 - 2
def rat6 : ℚ[X] := pol6.map (algebraMap ℤ ℚ)
def rat2 : ℚ[X] := pol2.map (algebraMap ℤ ℚ)

private lemma fd_coeff_two (n : ℕ) :
    (2 : ℤ[X]).coeff n = if n = 0 then 2 else 0 := by
  simpa only [apply_ite (Nat.cast : ℕ → ℤ), Nat.cast_ofNat, Nat.cast_zero] using (coeff_natCast_ite (R := ℤ) (m := 2) (n := n))

private lemma fd_top6 : pol6.coeff 6 = 1 := by
  norm_num [pol6, coeff_X_pow, coeff_X, fd_coeff_two]

private lemma fd_top2 : pol2.coeff 2 = 1 := by
  norm_num [pol2, coeff_X_pow, fd_coeff_two]

lemma fd_deg6 : pol6.natDegree = 6 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [fd_top6]; exact one_ne_zero)
  unfold pol6
  compute_degree!

lemma fd_deg2 : pol2.natDegree = 2 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [fd_top2]; exact one_ne_zero)
  unfold pol2
  compute_degree!

lemma fd_monic6 : pol6.Monic := by
  change pol6.coeff pol6.natDegree = 1
  rw [fd_deg6, fd_top6]

lemma fd_monic2 : pol2.Monic := by
  change pol2.coeff pol2.natDegree = 1
  rw [fd_deg2, fd_top2]

private lemma fd_prime : (Ideal.span {(2 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime Int.prime_two.ne_zero).2 Int.prime_two

lemma eis6 : pol6.IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
  refine fd_monic6.isEisensteinAt_of_mem_of_notMem fd_prime.ne_top ?_ ?_
  · intro n hn
    rw [fd_deg6] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [pol6, coeff_X_pow, coeff_X, fd_coeff_two]
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num [pol6, coeff_X_pow, coeff_X]

lemma eis2 : pol2.IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
  refine fd_monic2.isEisensteinAt_of_mem_of_notMem fd_prime.ne_top ?_ ?_
  · intro n hn
    rw [fd_deg2] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [pol2, coeff_X_pow, fd_coeff_two]
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num [pol2, coeff_X_pow]

instance fd_irr6 : Fact (Irreducible rat6) :=
  ⟨(fd_monic6.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
    (eis6.irreducible fd_prime fd_monic6.isPrimitive (by rw [fd_deg6]; decide))⟩

instance fd_irr2 : Fact (Irreducible rat2) :=
  ⟨(fd_monic2.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
    (eis2.irreducible fd_prime fd_monic2.isPrimitive (by rw [fd_deg2]; decide))⟩

abbrev K6 := AdjoinRoot rat6
abbrev K2 := AdjoinRoot rat2

noncomputable def t6 : K6 := AdjoinRoot.root rat6
noncomputable def t2 : K2 := AdjoinRoot.root rat2

lemma fd_qmonic6 : rat6.Monic := fd_monic6.map (algebraMap ℤ ℚ)
lemma fd_qmonic2 : rat2.Monic := fd_monic2.map (algebraMap ℤ ℚ)

noncomputable def pb6 : PowerBasis ℚ K6 := AdjoinRoot.powerBasis fd_qmonic6.ne_zero
noncomputable def pb2 : PowerBasis ℚ K2 := AdjoinRoot.powerBasis fd_qmonic2.ne_zero

lemma gen6 : pb6.gen = t6 := rfl
lemma gen2 : pb2.gen = t2 := rfl

lemma dim6 : Module.finrank ℚ K6 = 6 :=
  pb6.finrank.trans ((fd_monic6.natDegree_map (algebraMap ℤ ℚ)).trans fd_deg6)

lemma dim2 : Module.finrank ℚ K2 = 2 :=
  pb2.finrank.trans ((fd_monic2.natDegree_map (algebraMap ℤ ℚ)).trans fd_deg2)

lemma qmin6 : minpoly ℚ t6 = rat6 :=
  AdjoinRoot.minpoly_powerBasis_gen_of_monic fd_qmonic6

lemma qmin2 : minpoly ℚ t2 = rat2 :=
  AdjoinRoot.minpoly_powerBasis_gen_of_monic fd_qmonic2

private lemma fd_eval {K : Type} [Field K] [Algebra ℚ K] {x : K} {p : ℤ[X]}
    (h : minpoly ℚ x = p.map (algebraMap ℤ ℚ)) : aeval x p = 0 := by
  rw [← aeval_map_algebraMap ℚ, ← h, minpoly.aeval]

lemma int6 : IsIntegral ℤ t6 := ⟨pol6, fd_monic6, fd_eval (p := pol6) qmin6⟩
lemma int2 : IsIntegral ℤ t2 := ⟨pol2, fd_monic2, fd_eval (p := pol2) qmin2⟩

private lemma fd_zmin {K : Type} [Field K] [Algebra ℚ K] {x : K} {p : ℤ[X]}
    (hx : IsIntegral ℤ x) (h : minpoly ℚ x = p.map (algebraMap ℤ ℚ)) :
    minpoly ℤ x = p :=
  Polynomial.map_injective _ (IsFractionRing.injective ℤ ℚ)
    ((minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx).symm.trans h)

lemma zmin6 : minpoly ℤ t6 = pol6 := fd_zmin (p := pol6) int6 qmin6
lemma zmin2 : minpoly ℤ t2 = pol2 := fd_zmin (p := pol2) int2 qmin2

lemma teq6 : t6^6 + 4*t6^5 - 12*t6^3 - 6*t6^2 + 4*t6 + 2 = 0 := by
  simpa only [pol6, map_add, map_sub, map_mul, map_pow, map_ofNat, aeval_X]
    using (fd_eval (p := pol6) qmin6)

lemma teq2 : t2^2 - 2 = 0 := by
  simpa only [pol2, map_sub, map_pow, map_ofNat, aeval_X] using (fd_eval (p := pol2) qmin2)

end

end MagicHourglass

namespace MagicHourglass

open Module NumberField

private theorem mg_cramer {K : Type} [Field K] [NumberField K]
    {ι : Type} [Fintype ι] [DecidableEq ι] (c b : Basis ι ℚ K) (x : K) (i : ι) :
    (c.toMatrix (Function.update (⇑b) i x)).det =
      (c.toMatrix b).det • b.repr x i := by
  rw [Basis.toMatrix_update, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec,
    ← Basis.toMatrix_mulVec_repr b c x, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply]

theorem monogenic_two {K : Type} [Field K] [NumberField K] (b : PowerBasis ℚ K)
    (hint : IsIntegral ℤ b.gen)
    (hei : (minpoly ℤ b.gen).IsEisensteinAt (Ideal.span {(2 : ℤ)}))
    (n s : ℕ) (hs : Squarefree s)
    (hd : Algebra.discr ℚ b.basis = 2 ^ n * (s : ℚ)) :
    ∀ x : K, IsIntegral ℤ x → x ∈ Algebra.adjoin ℤ ({b.gen} : Set K) := by
  classical
  let e := (integralBasis K).indexEquiv b.basis
  let c := (integralBasis K).reindex e
  -- 整数列在整数基下的行列式仍是整数，换列后也适用。
  have hdet (v : Fin b.dim → K) (hv : ∀ j, IsIntegral ℤ (v j)) :
      ∃ d : ℤ, algebraMap ℤ ℚ d = (c.toMatrix v).det := by
    apply IsIntegrallyClosed.isIntegral_iff.mp
    apply IsIntegral.det
    intro i j
    unfold c
    erw [Basis.toMatrix_apply, Basis.repr_reindex_apply,
      ← RingOfIntegers.map_mk (v j) ((mem_integralClosure_iff ℤ K).mpr (hv j)),
      integralBasis_repr_apply]
    exact isIntegral_algebraMap
  have hb (j : Fin b.dim) : IsIntegral ℤ (b.basis j) := by
    rw [b.basis_eq_pow]
    exact hint.pow _
  obtain ⟨d, hd'⟩ := hdet b.basis hb
  have hc : Algebra.discr ℚ c = (NumberField.discr K : ℚ) := by
    unfold c
    rw [Basis.coe_reindex, Algebra.discr_reindex, NumberField.coe_discr]
  have heq : (2 : ℤ) ^ n * (s : ℤ) = d ^ 2 * NumberField.discr K := by
    have h := Algebra.discr_of_matrix_vecMul c (c.toMatrix b.basis)
    rw [Basis.toMatrix_map_vecMul, hd, ← hd', hc] at h
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, Int.cast_mul, Int.cast_pow]
    exact h
  have hdiv : d ∣ (2 : ℤ) ^ n := by
    apply Squarefree.dvd_of_squarefree_of_mul_dvd_mul_left (Int.squarefree_natCast.mpr hs)
    exact ⟨NumberField.discr K, by rw [heq, pow_two]⟩
  intro x hx
  refine mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt
    (B := b) (n := n) Int.prime_two hint hx ?_ hei
  obtain ⟨q, hq⟩ := hdiv
  rw [hq, mul_comm d q, mul_smul]
  refine Subalgebra.smul_mem _ ?_ _
  rw [← algebraMap_smul ℚ d x, hd', ← b.basis.sum_repr x, Finset.smul_sum]
  refine Subalgebra.sum_mem _ fun i _ => ?_
  obtain ⟨a, ha⟩ := hdet (Function.update (⇑b.basis) i x) (by
    intro j
    by_cases hji : j = i
    · rw [hji, Function.update_self]
      exact hx
    · rw [Function.update_of_ne hji]
      exact hb j)
  rw [mg_cramer] at ha
  rw [← smul_assoc, ← ha, algebraMap_smul, b.basis_eq_pow]
  exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _
    (Algebra.self_mem_adjoin_singleton ℤ b.gen) _) _

end MagicHourglass
namespace MagicHourglass
open Polynomial

private theorem norm_cert {K : Type} [Field K] [NumberField K]
    (b : PowerBasis ℚ K) (hd : Module.finrank ℚ K = 6)
    (v : K) (p r : ℚ[X]) (hp : p.Monic) (hp6 : p.natDegree ≤ 6)
    (hv : aeval v p = 0) (hr : aeval v r = b.gen) :
    minpoly ℚ v = p ∧ Algebra.norm ℚ v = p.coeff 0 := by
  have ha : Algebra.adjoin ℚ ({v} : Set K) = ⊤ := by
    apply PowerBasis.adjoin_eq_top_of_gen_mem_adjoin (B := b)
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨r,hr⟩
  have hi := Algebra.IsIntegral.isIntegral (R := ℚ) v
  let B := PowerBasis.ofAdjoinEqTop hi ha
  have he : B.gen = v := PowerBasis.ofAdjoinEqTop_gen hi ha
  have hn := B.finrank.symm.trans hd
  have hmin : minpoly ℚ v = p := by
    apply (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi)
      hp (minpoly.dvd ℚ v hv) _).symm
    rw [← he, B.natDegree_minpoly, hn]
    exact hp6
  refine ⟨hmin,?_⟩
  have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly B
  rw [he,hn,hmin] at h
  norm_num at h
  exact h

set_option maxHeartbeats 1500000 in
private lemma norm_cert6 (v : K6) (p r : ℚ[X]) (hp : p.Monic)
    (hp6 : p.natDegree ≤ 6) (hv : aeval v p = 0)
    (hr : aeval v r = t6) :
    minpoly ℚ v = p ∧ Algebra.norm ℚ v = p.coeff 0 :=
  norm_cert pb6 dim6 v p r hp hp6 hv (hr.trans gen6.symm)

set_option maxHeartbeats 2500000 in
lemma norm6_der :
    minpoly ℚ (6*t6^5 + 20*t6^4 - 36*t6^2 - 12*t6 + 4) = X^6 - 32*X^5 - 3424*X^4 + 12032*X^3 + 675072*X^2 - 5163008 ∧
    Algebra.norm ℚ (6*t6^5 + 20*t6^4 - 36*t6^2 - 12*t6 + 4) = -5163008 := by
  let p : ℚ[X] := X^6 - 32*X^5 - 3424*X^4 + 12032*X^3 + 675072*X^2 - 5163008
  have hm : p.Monic := by
    unfold p
    have h : (X^6 - 32*X^5 - 3424*X^4 + 12032*X^3 + 675072*X^2 - 5163008 : ℚ[X]).natDegree ≤ 6 := by compute_degree!
    apply monic_of_natDegree_le_of_coeff_eq_one 6 h
    norm_num [coeff_X_pow,coeff_X,coeff_one,coeff_ofNat_succ]
  have hdeg : p.natDegree ≤ 6 := by unfold p; compute_degree!
  obtain ⟨he,hn⟩ := norm_cert6 (6*t6^5 + 20*t6^4 - 36*t6^2 - 12*t6 + 4) p (C (1/455845275632128:ℚ) * (122489339*X^5 - 4121499796*X^4 - 391384961200*X^3 + 1400395491712*X^2 + 29702910051840*X - 291234669956096)) hm hdeg
    (by
      unfold p
      simp only [map_add,map_sub,map_mul,map_pow,aeval_X,map_ofNat,map_one,map_neg]
      linear_combination (46656*t6^24 + 746496*t6^23 + 4790016*t6^22 + 14280192*t6^21 + 9963648*t6^20 - 58899456*t6^19 - 163509632*t6^18 - 59722240*t6^17 + 373566976*t6^16 + 566504960*t6^15 - 77668608*t6^14 - 876407296*t6^13 - 745856256*t6^12 + 115701760*t6^11 + 948108800*t6^10 + 1071015936*t6^9 - 71143424*t6^8 - 1175650304*t6^7 - 607517184*t6^6 + 332939264*t6^5 + 318354432*t6^4 + 107878400*t6^3 + 22995968*t6^2 - 35903488*t6 + 2751488)*teq6)
    (by
      simp only [map_add,map_sub,map_mul,map_pow,aeval_X,map_ofNat,map_one,map_neg,aeval_C,
        map_div₀]
      <;> linear_combination ((952477100064*t6^19 + 12064709934144*t6^18 + 57571949159424*t6^17 + 105336911881152*t6^16 - 73423049540736*t6^15 - 589017862791296*t6^14 - 638829439350592*t6^13 + 626151328877824*t6^12 + 1759050221007104*t6^11 + 759736667823232*t6^10 - 1079772572114432*t6^9 - 1841786048097536*t6^8 - 1465670395277184*t6^7 + 718910017892864*t6^6 + 2658697889778944*t6^5 + 845304479226880*t6^4 - 1153308256653568*t6^3 - 547636572734464*t6^2 - 179255293077760*t6 - 87997507131392)/455845275632128)*teq6)
  refine ⟨he, hn.trans ?_⟩
  unfold p
  rw [coeff_zero_eq_eval_zero]
  norm_num


set_option maxHeartbeats 2500000 in
lemma norm6_bad :
    minpoly ℚ (3*t6^5 + 11*t6^4 - 3*t6^3 - 31*t6^2 - 8*t6 + 5) = X^6 - 6*X^5 - 115*X^4 + 616*X^3 + 1279*X^2 - 5042*X - 2521 ∧
    Algebra.norm ℚ (3*t6^5 + 11*t6^4 - 3*t6^3 - 31*t6^2 - 8*t6 + 5) = -2521 := by
  let p : ℚ[X] := X^6 - 6*X^5 - 115*X^4 + 616*X^3 + 1279*X^2 - 5042*X - 2521
  have hm : p.Monic := by
    unfold p
    have h : (X^6 - 6*X^5 - 115*X^4 + 616*X^3 + 1279*X^2 - 5042*X - 2521 : ℚ[X]).natDegree ≤ 6 := by compute_degree!
    apply monic_of_natDegree_le_of_coeff_eq_one 6 h
    norm_num [coeff_X_pow,coeff_X,coeff_one,coeff_ofNat_succ]
  have hdeg : p.natDegree ≤ 6 := by unfold p; compute_degree!
  obtain ⟨he,hn⟩ := norm_cert6 (3*t6^5 + 11*t6^4 - 3*t6^3 - 31*t6^2 - 8*t6 + 5) p (C (1/1485782162:ℚ) * (-387759*X^5 + 3612153*X^4 + 39450205*X^3 - 390656707*X^2 - 271820792*X + 2290247522)) hm hdeg
    (by
      unfold p
      simp only [map_add,map_sub,map_mul,map_pow,aeval_X,map_ofNat,map_one,map_neg]
      linear_combination (729*t6^24 + 13122*t6^23 + 90153*t6^22 + 241488*t6^21 - 244998*t6^20 - 3017916*t6^19 - 5059232*t6^18 + 7973456*t6^17 + 34934872*t6^16 + 15454340*t6^15 - 83731160*t6^14 - 111973088*t6^13 + 61266288*t6^12 + 197447656*t6^11 + 56339910*t6^10 - 118534420*t6^9 - 87422067*t6^8 - 3410326*t6^7 + 12234295*t6^6 + 6097080*t6^5 + 1053438*t6^4 - 767436*t6^3 - 106898*t6^2 + 7964*t6 + 3122)*teq6)
    (by
      simp only [map_add,map_sub,map_mul,map_pow,aeval_X,map_ofNat,map_one,map_neg,aeval_C,
        map_div₀]
      <;> linear_combination ((-94225437*t6^19 - 1350564597*t6^18 - 6794700957*t6^17 - 8623372401*t6^16 + 42283955673*t6^15 + 152857913979*t6^14 + 32241988851*t6^13 - 563183585937*t6^12 - 701997114363*t6^11 + 636870849939*t6^10 + 1628218259154*t6^9 + 296400874764*t6^8 - 1101113198475*t6^7 - 720073807465*t6^6 - 150991084979*t6^5 - 3734359447*t6^4 + 57604555978*t6^3 + 4435012720*t6^2 + 4616430105*t6 - 1429074869)/1485782162)*teq6)
  refine ⟨he, hn.trans ?_⟩
  unfold p
  rw [coeff_zero_eq_eval_zero]
  norm_num


set_option maxHeartbeats 2500000 in
lemma norm6_two :
    minpoly ℚ (t6) = X^6 + 4*X^5 - 12*X^3 - 6*X^2 + 4*X + 2 ∧
    Algebra.norm ℚ (t6) = 2 := by
  let p : ℚ[X] := X^6 + 4*X^5 - 12*X^3 - 6*X^2 + 4*X + 2
  have hm : p.Monic := by
    unfold p
    have h : (X^6 + 4*X^5 - 12*X^3 - 6*X^2 + 4*X + 2 : ℚ[X]).natDegree ≤ 6 := by compute_degree!
    apply monic_of_natDegree_le_of_coeff_eq_one 6 h
    norm_num [coeff_X_pow,coeff_X,coeff_one,coeff_ofNat_succ]
  have hdeg : p.natDegree ≤ 6 := by unfold p; compute_degree!
  obtain ⟨he,hn⟩ := norm_cert6 (t6) p (X) hm hdeg
    (by
      unfold p
      simp only [map_add,map_sub,map_mul,map_pow,aeval_X,map_ofNat,map_one,map_neg]
      linear_combination (1)*teq6)
    (by
      simp only [map_add,map_sub,map_mul,map_pow,aeval_X,map_ofNat,map_one,map_neg,aeval_C,
        map_div₀]
      <;> linear_combination ((0)/1)*teq6)
  refine ⟨he, hn.trans ?_⟩
  unfold p
  rw [coeff_zero_eq_eval_zero]
  norm_num


set_option maxHeartbeats 2500000 in
lemma norm6_sevA :
    minpoly ℚ (t6 - 1) = X^6 + 10*X^5 + 35*X^4 + 48*X^3 + 13*X^2 - 18*X - 7 ∧
    Algebra.norm ℚ (t6 - 1) = -7 := by
  let p : ℚ[X] := X^6 + 10*X^5 + 35*X^4 + 48*X^3 + 13*X^2 - 18*X - 7
  have hm : p.Monic := by
    unfold p
    have h : (X^6 + 10*X^5 + 35*X^4 + 48*X^3 + 13*X^2 - 18*X - 7 : ℚ[X]).natDegree ≤ 6 := by compute_degree!
    apply monic_of_natDegree_le_of_coeff_eq_one 6 h
    norm_num [coeff_X_pow,coeff_X,coeff_one,coeff_ofNat_succ]
  have hdeg : p.natDegree ≤ 6 := by unfold p; compute_degree!
  obtain ⟨he,hn⟩ := norm_cert6 (t6 - 1) p (X + 1) hm hdeg
    (by
      unfold p
      simp only [map_add,map_sub,map_mul,map_pow,aeval_X,map_ofNat,map_one,map_neg]
      linear_combination (1)*teq6)
    (by
      simp only [map_add,map_sub,map_mul,map_pow,aeval_X,map_ofNat,map_one,map_neg,aeval_C,
        map_div₀]
      <;> linear_combination ((0)/1)*teq6)
  refine ⟨he, hn.trans ?_⟩
  unfold p
  rw [coeff_zero_eq_eval_zero]
  norm_num


set_option maxHeartbeats 2500000 in
lemma norm6_sevB :
    minpoly ℚ (2*t6 + 1) = X^6 + 2*X^5 - 25*X^4 - 36*X^3 + 127*X^2 + 66*X - 7 ∧
    Algebra.norm ℚ (2*t6 + 1) = -7 := by
  let p : ℚ[X] := X^6 + 2*X^5 - 25*X^4 - 36*X^3 + 127*X^2 + 66*X - 7
  have hm : p.Monic := by
    unfold p
    have h : (X^6 + 2*X^5 - 25*X^4 - 36*X^3 + 127*X^2 + 66*X - 7 : ℚ[X]).natDegree ≤ 6 := by compute_degree!
    apply monic_of_natDegree_le_of_coeff_eq_one 6 h
    norm_num [coeff_X_pow,coeff_X,coeff_one,coeff_ofNat_succ]
  have hdeg : p.natDegree ≤ 6 := by unfold p; compute_degree!
  obtain ⟨he,hn⟩ := norm_cert6 (2*t6 + 1) p (C (1/2:ℚ) * (X - 1)) hm hdeg
    (by
      unfold p
      simp only [map_add,map_sub,map_mul,map_pow,aeval_X,map_ofNat,map_one,map_neg]
      linear_combination (64)*teq6)
    (by
      simp only [map_add,map_sub,map_mul,map_pow,aeval_X,map_ofNat,map_one,map_neg,aeval_C,
        map_div₀]
      <;> linear_combination ((0)/2)*teq6)
  refine ⟨he, hn.trans ?_⟩
  unfold p
  rw [coeff_zero_eq_eval_zero]
  norm_num


set_option maxHeartbeats 2500000 in
lemma norm6_sevtn :
    minpoly ℚ (t6 + 3) = X^6 - 14*X^5 + 75*X^4 - 192*X^3 + 237*X^2 - 122*X + 17 ∧
    Algebra.norm ℚ (t6 + 3) = 17 := by
  let p : ℚ[X] := X^6 - 14*X^5 + 75*X^4 - 192*X^3 + 237*X^2 - 122*X + 17
  have hm : p.Monic := by
    unfold p
    have h : (X^6 - 14*X^5 + 75*X^4 - 192*X^3 + 237*X^2 - 122*X + 17 : ℚ[X]).natDegree ≤ 6 := by compute_degree!
    apply monic_of_natDegree_le_of_coeff_eq_one 6 h
    norm_num [coeff_X_pow,coeff_X,coeff_one,coeff_ofNat_succ]
  have hdeg : p.natDegree ≤ 6 := by unfold p; compute_degree!
  obtain ⟨he,hn⟩ := norm_cert6 (t6 + 3) p (X - 3) hm hdeg
    (by
      unfold p
      simp only [map_add,map_sub,map_mul,map_pow,aeval_X,map_ofNat,map_one,map_neg]
      linear_combination (1)*teq6)
    (by
      simp only [map_add,map_sub,map_mul,map_pow,aeval_X,map_ofNat,map_one,map_neg,aeval_C,
        map_div₀]
      <;> linear_combination ((0)/1)*teq6)
  refine ⟨he, hn.trans ?_⟩
  unfold p
  rw [coeff_zero_eq_eval_zero]
  norm_num


set_option maxHeartbeats 2500000 in
lemma norm6_twoty :
    minpoly ℚ (t6^2 + t6 - 3) = X^6 + 6*X^5 + 3*X^4 - 32*X^3 - 33*X^2 + 34*X + 23 ∧
    Algebra.norm ℚ (t6^2 + t6 - 3) = 23 := by
  let p : ℚ[X] := X^6 + 6*X^5 + 3*X^4 - 32*X^3 - 33*X^2 + 34*X + 23
  have hm : p.Monic := by
    unfold p
    have h : (X^6 + 6*X^5 + 3*X^4 - 32*X^3 - 33*X^2 + 34*X + 23 : ℚ[X]).natDegree ≤ 6 := by compute_degree!
    apply monic_of_natDegree_le_of_coeff_eq_one 6 h
    norm_num [coeff_X_pow,coeff_X,coeff_one,coeff_ofNat_succ]
  have hdeg : p.natDegree ≤ 6 := by unfold p; compute_degree!
  obtain ⟨he,hn⟩ := norm_cert6 (t6^2 + t6 - 3) p (C (1/11:ℚ) * (-2*X^5 - 9*X^4 + 2*X^3 + 39*X^2 + 13*X - 27)) hm hdeg
    (by
      unfold p
      simp only [map_add,map_sub,map_mul,map_pow,aeval_X,map_ofNat,map_one,map_neg]
      linear_combination (t6^6 + 2*t6^5 - 5*t6^4 - 8*t6^3 + 5*t6^2 + 6*t6 + 1)*teq6)
    (by
      simp only [map_add,map_sub,map_mul,map_pow,aeval_X,map_ofNat,map_one,map_neg,aeval_C,
        map_div₀]
      <;> linear_combination ((-2*t6^4 - 2*t6^3 + 9*t6^2 + 4*t6 - 6)/11)*teq6)
  refine ⟨he, hn.trans ?_⟩
  unfold p
  rw [coeff_zero_eq_eval_zero]
  norm_num


set_option maxHeartbeats 2500000 in
lemma norm6_theta :
    minpoly ℚ (-t6^5 - 4*t6^4 + 11*t6^2 + 4*t6 - 1) = X^6 - 6*X^5 + 3*X^4 + 16*X^3 - 9*X^2 - 10*X + 1 ∧
    Algebra.norm ℚ (-t6^5 - 4*t6^4 + 11*t6^2 + 4*t6 - 1) = 1 := by
  let p : ℚ[X] := X^6 - 6*X^5 + 3*X^4 + 16*X^3 - 9*X^2 - 10*X + 1
  have hm : p.Monic := by
    unfold p
    have h : (X^6 - 6*X^5 + 3*X^4 + 16*X^3 - 9*X^2 - 10*X + 1 : ℚ[X]).natDegree ≤ 6 := by compute_degree!
    apply monic_of_natDegree_le_of_coeff_eq_one 6 h
    norm_num [coeff_X_pow,coeff_X,coeff_one,coeff_ofNat_succ]
  have hdeg : p.natDegree ≤ 6 := by unfold p; compute_degree!
  obtain ⟨he,hn⟩ := norm_cert6 (-t6^5 - 4*t6^4 + 11*t6^2 + 4*t6 - 1) p (C (1/4:ℚ) * (X^5 - 5*X^4 - 2*X^3 + 16*X^2 - 3*X - 11)) hm hdeg
    (by
      unfold p
      simp only [map_add,map_sub,map_mul,map_pow,aeval_X,map_ofNat,map_one,map_neg]
      linear_combination (t6^24 + 20*t6^23 + 160*t6^22 + 586*t6^21 + 398*t6^20 - 4440*t6^19 - 14259*t6^18 - 2912*t6^17 + 62408*t6^16 + 98420*t6^15 - 74958*t6^14 - 316980*t6^13 - 121963*t6^12 + 404964*t6^11 + 400116*t6^10 - 158450*t6^9 - 339310*t6^8 - 53968*t6^7 + 80243*t6^6 + 19360*t6^5 - 8036*t6^4 - 1372*t6^3 + 286*t6^2 + 20*t6 - 2)*teq6)
    (by
      simp only [map_add,map_sub,map_mul,map_pow,aeval_X,map_ofNat,map_one,map_neg,aeval_C,
        map_div₀]
      <;> linear_combination ((-t6^19 - 16*t6^18 - 96*t6^17 - 213*t6^16 + 274*t6^15 + 2226*t6^14 + 2660*t6^13 - 5374*t6^12 - 14904*t6^11 - 1188*t6^10 + 26784*t6^9 + 19084*t6^8 - 16309*t6^7 - 20048*t6^6 - 488*t6^5 + 3773*t6^4 + 302*t6^3 - 150*t6^2 - 38*t6 + 2)/4)*teq6)
  refine ⟨he, hn.trans ?_⟩
  unfold p
  rw [coeff_zero_eq_eval_zero]
  norm_num


end MagicHourglass
namespace MagicHourglass
open Polynomial Module NumberField
open scoped NumberField

theorem d6 : Algebra.discr ℚ pb6.basis = 2^11 * (2521:ℚ) := by
  rw [Algebra.discr_powerBasis_eq_norm,gen6,qmin6,dim6]
  have he : aeval t6 rat6.derivative = 6*t6^5+20*t6^4-36*t6^2-12*t6+4 := by
    simp [rat6,pol6,derivative_sub,derivative_add,derivative_mul,derivative_X_pow,map_ofNat]
    <;> ring
  rw [he,norm6_der.2]
  norm_num

theorem d2 : Algebra.discr ℚ pb2.basis = 2^3 * (1:ℚ) := by
  rw [Algebra.discr_powerBasis_eq_norm,gen2,qmin2,dim2]
  have he : aeval t2 rat2.derivative = 2*t2 := by
    simp [rat2,pol2,derivative_sub,derivative_X_pow]
    <;> norm_num
  have hn : Algebra.norm ℚ t2 = -2 := by
    have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb2
    rw [gen2,qmin2,← pb2.finrank,dim2,coeff_zero_eq_eval_zero] at h
    simpa [rat2,pol2] using h
  rw [he,map_mul,hn,← map_ofNat (algebraMap ℚ K2) 2,Algebra.norm_algebraMap,dim2]
  norm_num

theorem basis6 (x : K6) (h : IsIntegral ℤ x) : x ∈ Algebra.adjoin ℤ ({t6} : Set K6) := by
  have hp : Nat.Prime 2521 := by norm_num
  have a := monogenic_two pb6 (by rw [gen6];exact int6)
    (by erw [gen6,zmin6];exact eis6) 11 2521 hp.squarefree d6 x h
  rwa [gen6] at a

theorem basis2 (x : K2) (h : IsIntegral ℤ x) : x ∈ Algebra.adjoin ℤ ({t2} : Set K2) := by
  have a := monogenic_two pb2 (by rw [gen2];exact int2)
    (by erw [gen2,zmin2];exact eis2) 3 1 squarefree_one d2 x h
  rwa [gen2] at a

private theorem d_bound {K : Type} [Field K] [NumberField K] (b : PowerBasis ℚ K)
    (hint : IsIntegral ℤ b.gen) (N : ℕ) (hN : N ≠ 0)
    (hd : Algebra.discr ℚ b.basis = (N:ℚ)) : (NumberField.discr K).natAbs ≤ N := by
  classical
  let e := (integralBasis K).indexEquiv b.basis
  let c := (integralBasis K).reindex e
  have hdet : ∃ d : ℤ, algebraMap ℤ ℚ d = (c.toMatrix b.basis).det := by
    apply IsIntegrallyClosed.isIntegral_iff.mp
    apply IsIntegral.det
    intro i j
    have hb : IsIntegral ℤ (b.basis j) := by rw [b.basis_eq_pow]; exact hint.pow _
    unfold c
    erw [Basis.toMatrix_apply, Basis.repr_reindex_apply,
      ← RingOfIntegers.map_mk (b.basis j) ((mem_integralClosure_iff ℤ K).mpr hb), integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨d, hd'⟩ := hdet
  have hc : Algebra.discr ℚ c = (NumberField.discr K : ℚ) := by
    unfold c
    rw [Basis.coe_reindex, Algebra.discr_reindex, NumberField.coe_discr]
  have heq : (N:ℤ) = d ^ 2 * NumberField.discr K := by
    have h := Algebra.discr_of_matrix_vecMul c (c.toMatrix b.basis)
    rw [Basis.toMatrix_map_vecMul, hd, ← hd', hc] at h
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_natCast, Int.cast_mul, Int.cast_pow]
    exact h
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero hN)
  have h : NumberField.discr K ∣ (N:ℤ) := ⟨d^2, heq.trans (mul_comm _ _)⟩
  simpa using Int.natAbs_dvd_natAbs.mpr h

theorem disc6_bound : (NumberField.discr K6).natAbs ≤ 5163008 :=
  d_bound pb6 (by rw [gen6];exact int6) _ (by decide) (by rw [d6];norm_num)

theorem disc2_bound : (NumberField.discr K2).natAbs ≤ 8 :=
  d_bound pb2 (by rw [gen2];exact int2) _ (by decide) (by rw [d2];norm_num)

end MagicHourglass
namespace MagicHourglass

open Polynomial NumberField NumberField.InfinitePlace

private noncomputable def rl_f (x : ℝ) : ℝ :=
  x^6 + 4*x^5 - 12*x^3 - 6*x^2 + 4*x + 2

private lemma rl_between (a b : ℝ) (hab : a ≤ b) (hs : rl_f a * rl_f b < 0) :
    ∃ φ : K6 →+* ℝ, a < φ t6 ∧ φ t6 < b := by
  have hc : Continuous rl_f := by unfold rl_f; fun_prop
  have hz : (0 : ℝ) ∈ rl_f '' Set.Ioo a b := by
    rcases mul_neg_iff.mp hs with h | h
    · exact intermediate_value_Ioo' hab hc.continuousOn ⟨h.2, h.1⟩
    · exact intermediate_value_Ioo hab hc.continuousOn h
  obtain ⟨x, hx, hzero⟩ := hz
  have he : rat6.eval₂ (algebraMap ℚ ℝ) x = 0 := by
    rw [← aeval_def, rat6, aeval_map_algebraMap]
    simpa only [pol6, map_add, map_sub, map_mul, map_pow, map_ofNat, aeval_X, rl_f]
      using hzero
  refine ⟨AdjoinRoot.lift (algebraMap ℚ ℝ) x he, ?_⟩
  rw [t6, AdjoinRoot.lift_root]
  exact hx

private lemma rl_six :
    ∃ e : Fin 6 → (K6 →+* ℝ), StrictMono (fun i => e i t6) := by
  -- 将 pid.py 的七个端点按 t = a - 1 平移。
  obtain ⟨e₀, _, h₀⟩ := rl_between (-3) (-5/2) (by norm_num) (by norm_num [rl_f])
  obtain ⟨e₁, l₁, h₁⟩ := rl_between (-5/2) (-2) (by norm_num) (by norm_num [rl_f])
  obtain ⟨e₂, l₂, h₂⟩ := rl_between (-2) (-3/4) (by norm_num) (by norm_num [rl_f])
  obtain ⟨e₃, l₃, h₃⟩ := rl_between (-3/4) 0 (by norm_num) (by norm_num [rl_f])
  obtain ⟨e₄, l₄, h₄⟩ := rl_between 0 1 (by norm_num) (by norm_num [rl_f])
  obtain ⟨e₅, l₅, _⟩ := rl_between 1 2 (by norm_num) (by norm_num [rl_f])
  refine ⟨![e₀, e₁, e₂, e₃, e₄, e₅], ?_⟩
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · exact h₀.trans l₁
  · exact h₁.trans l₂
  · exact h₂.trans l₃
  · exact h₃.trans l₄
  · exact h₄.trans l₅

theorem real6 : NumberField.InfinitePlace.nrComplexPlaces K6 = 0 := by
  classical
  obtain ⟨e, he⟩ := rl_six
  let g : Fin 6 → {φ : K6 →+* ℂ // ComplexEmbedding.IsReal φ} :=
    fun i => ⟨Complex.ofRealHom.comp (e i), by
      apply ComplexEmbedding.isReal_iff.mpr
      exact RingHom.ext fun x => Complex.conj_ofReal (e i x)⟩
  have hg : Function.Injective g := by
    intro i j hij
    apply he.injective
    exact congrArg (fun φ : K6 →+* ℂ => (φ t6).re) (congrArg Subtype.val hij)
  have h := Fintype.card_le_of_injective g hg
  rw [Fintype.card_fin, card_real_embeddings] at h
  have hd := card_add_two_mul_card_eq_rank K6
  rw [dim6] at hd
  omega

end MagicHourglass

namespace MagicHourglass

section

-- 只有未列出的奇数需要计算 IsPrimePow。
set_option maxHeartbeats 600000 in
private theorem sm_cases : ∀ n : Fin 36,
    (n.val % 2 = 0 ∨ n.val = 3 ∨ n.val = 5 ∨ n.val = 7 ∨ n.val = 9 ∨
    n.val = 11 ∨ n.val = 13 ∨ n.val = 17 ∨ n.val = 19 ∨ n.val = 23 ∨
    n.val = 25 ∨ n.val = 27 ∨ n.val = 29 ∨ n.val = 31) ∨ ¬ IsPrimePow n.val := by
  decide +kernel

variable {k : Type} [Field k] (t : k)
    (ht : t^6 + 4*t^5 - 12*t^3 - 6*t^2 + 4*t + 2 = 0)
include ht

-- t = a - 1。逐步计算 t^q 模六次多项式的余式，每步只增加二次或四次。
set_option maxHeartbeats 600000 in
private theorem sm_pow7 :
    t^7 = 16*t^5 + 12*t^4 - 42*t^3 - 28*t^2 + 14*t + 8 := by
  linear_combination (t - 4) * ht

set_option maxHeartbeats 600000 in
private theorem sm_pow9 :
    t^9 = 166*t^5 + 164*t^4 - 514*t^3 - 368*t^2 + 176*t + 104 := by
  linear_combination t^2 * sm_pow7 t ht + (16*t - 52) * ht

set_option maxHeartbeats 600000 in
private theorem sm_pow11 :
    t^11 = 1486*t^5 + 1624*t^4 - 4828*t^3 - 3560*t^2 + 1668*t + 1000 := by
  linear_combination t^2 * sm_pow9 t ht + (166*t - 500) * ht

set_option maxHeartbeats 600000 in
private theorem sm_pow13 :
    t^13 = 12452*t^5 + 14272*t^4 - 41256*t^3 - 30864*t^2 + 14308*t + 8640 := by
  linear_combination t^2 * sm_pow11 t ht + (1486*t - 4320) * ht

set_option maxHeartbeats 600000 in
private theorem sm_pow17 :
    t^17 = 802556*t^5 + 956272*t^4 - 2697336*t^3 - 2042432*t^2 + 938192*t + 569984 := by
  linear_combination t^4 * sm_pow13 t ht + (12452*t^3 - 35536*t^2 + 100888*t - 284992) * ht

set_option maxHeartbeats 600000 in
private theorem sm_pow19 :
    t^19 = 6318472*t^5 + 7588240*t^4 - 21293896*t^3 - 16163952*t^2 + 7410696*t + 4507904 := by
  linear_combination t^2 * sm_pow17 t ht + (802556*t - 2253952) * ht

set_option maxHeartbeats 600000 in
private theorem sm_pow23 :
    t^23 = 385642040*t^5 + 466504480*t^4 - 1302847040*t^3 - 991245920*t^2 + 453650896*t + 276274144 := by
  linear_combination t^4 * sm_pow19 t ht + (6318472*t^3 - 17685648*t^2 + 49448696*t - 138137072) * ht

set_option maxHeartbeats 600000 in
private theorem sm_pow25 :
    t^25 = 3001407680*t^5 + 3636458560*t^4 - 10145261024*t^3 - 7722676096*t^2 + 3532970640*t + 2152127360 := by
  linear_combination t^2 * sm_pow23 t ht + (385642040*t - 1076063680) * ht

set_option maxHeartbeats 600000 in
private theorem sm_pow27 :
    t^27 = 23331427616*t^5 + 28294216064*t^4 - 78888649200*t^3 - 60068536320*t^2 + 27473873280*t + 16738344320 := by
  linear_combination t^2 * sm_pow25 t ht + (3001407680*t - 8369172160) * ht

set_option maxHeartbeats 600000 in
private theorem sm_pow29 :
    t^29 = 181237328400*t^5 + 219908595072*t^4 - 612915493824*t^3 - 466776332544*t^2 + 213463122368*t + 130062988800 := by
  linear_combination t^2 * sm_pow27 t ht + (23331427616*t - 65031494400) * ht

set_option maxHeartbeats 600000 in
private theorem sm_pow31 :
    t^31 = 1407247380288*t^5 + 1708071608256*t^4 - 4759601529568*t^3 - 3625130635968*t^2 + 1657688217312*t + 1010081437056 := by
  linear_combination t^2 * sm_pow29 t ht + (181237328400*t - 505040718528) * ht

-- 对 R = t^q mod P，核验 A*P + B*(R-t) + C*q = D。
-- 直接以域的阶 q 为模数。D = 1 时导出矛盾，其余情形得到目标因子。
set_option maxHeartbeats 600000 in
private theorem sm_q3 (hc : (3 : k) = 0) (hq : t^3 = t) :
    (1 : k) = 0 := by
  linear_combination
    (t^2 - 4*t + 14) * ht +
    (-t^5 + t^3 + t^2 + t) * hq +
    (-15*t^5 - 14*t^4 + 47*t^3 + 33*t^2 - 16*t - 9) * hc

set_option maxHeartbeats 600000 in
private theorem sm_q5 (hc : (5 : k) = 0) (hq : t^5 = t) :
    (1 : k) = 0 := by
  linear_combination
    (-2*t^4 + 9*t^3 - 37*t^2 + 124*t - 397) * ht +
    (2*t^5 - t^4 + t^3 - t) * hq +
    (241*t^5 + 247*t^4 - 778*t^3 - 561*t^2 + 268*t + 159) * hc

set_option maxHeartbeats 600000 in
private theorem sm_q7 (hc : (7 : k) = 0) (hq : t^7 = t) :
    (t - 1)*(2*t + 1) = 0 := by
  rw [sm_pow7 t ht] at hq
  linear_combination
    (-48*t^2 + 156*t - 498) * ht +
    (3*t^3 + 1) * hq +
    (212*t^5 + 219*t^4 - 690*t^3 - 498*t^2 + 238*t + 141) * hc

set_option maxHeartbeats 600000 in
private theorem sm_q9 (hc : (9 : k) = 0) (hq : t^9 = t) :
    (1 : k) = 0 := by
  rw [sm_pow9 t ht] at hq
  linear_combination
    (332*t^4 - 1166*t^3 + 2974*t^2 - 8958*t + 25432) * ht +
    (-2*t^5 + t^4 + 3*t^3 + 2*t^2 + 2*t + 1) * hq +
    (-8077*t^5 - 9409*t^4 + 26940*t^3 + 20254*t^2 - 9355*t - 5663) * hc

set_option maxHeartbeats 600000 in
private theorem sm_q11 (hc : (11 : k) = 0) (hq : t^11 = t) :
    (1 : k) = 0 := by
  rw [sm_pow11 t ht] at hq
  linear_combination
    (7430*t^4 - 29030*t^3 + 88318*t^2 - 252900*t + 722443) * ht +
    (-5*t^5 + 5*t^4 - 3*t^3 - 2*t + 2) * hq +
    (-186145*t^5 - 219685*t^4 + 623840*t^3 + 470916*t^2 - 216846*t - 131535) * hc

set_option maxHeartbeats 600000 in
private theorem sm_q13 (hc : (13 : k) = 0) (hq : t^13 = t) :
    (1 : k) = 0 := by
  rw [sm_pow13 t ht] at hq
  linear_combination
    (-62260*t^4 + 177680*t^3 - 504440*t^2 + 1462316*t - 4119383) * ht +
    (5*t^5 - 3*t^2 - 6) * hq +
    (895932*t^5 + 1071384*t^4 - 3015455*t^3 - 2285842*t^2 + 1049134*t + 637739) * hc

set_option maxHeartbeats 600000 in
private theorem sm_q17 (hc : (17 : k) = 0) (hq : t^17 = t) :
    t + 3 = 0 := by
  rw [sm_pow17 t ht] at hq
  linear_combination
    (-1605112*t^3 + 2902792*t^2 - 7326484*t + 17270176) * ht +
    (2*t^4 + 2*t^3 - t^2 + 4*t + 8) * hq +
    (-3212486*t^5 - 3882366*t^4 + 10848759*t^3 + 8251652*t^2 - 3777247*t - 2300013) * hc

set_option maxHeartbeats 600000 in
private theorem sm_q19 (hc : (19 : k) = 0) (hq : t^19 = t) :
    (1 : k) = 0 := by
  rw [sm_pow19 t ht] at hq
  linear_combination
    (31592360*t^4 - 69472824*t^3 + 149957232*t^2 - 374310432*t + 1018584683) * ht +
    (-5*t^5 - 3*t^4 + 7*t^3 - 7*t^2 + 4*t + 7) * hq +
    (-151777821*t^5 - 184037691*t^4 + 513173839*t^3 + 390731346*t^2 - 178717071*t - 108880247) * hc

set_option maxHeartbeats 600000 in
private theorem sm_q23 (hc : (23 : k) = 0) (hq : t^23 = t) :
    t^2 + t - 3 = 0 := by
  rw [sm_pow23 t ht] at hq
  linear_combination
    (2313852240*t^4 - 9541518400*t^3 + 29702091840*t^2 - 84763014040*t + 237104806890) * ht +
    (-6*t^5 + 8*t^4 - 8*t^3 + 5*t^2 - 2*t - 3) * hq +
    (-28686782792*t^5 - 34792877624*t^4 + 97000224939*t^3 + 73862126397*t^2 - 33781726022*t - 20581773537) * hc

set_option maxHeartbeats 600000 in
private theorem sm_q25 (hc : (25 : k) = 0) (hq : t^25 = t) :
    (1 : k) = 0 := by
  rw [sm_pow25 t ht] at hq
  linear_combination
    (-18008446080*t^4 + 14198140800*t^3 - 48562722816*t^2 + 162332020608*t - 464368500602) * ht +
    (6*t^5 + 12*t^4 + 3*t^3 - 9*t^2 + 4*t - 7) * hq +
    (52598409780*t^5 + 63837598731*t^4 - 177894441721*t^3 - 135489404376*t^2 + 61957289849*t + 37752075709) * hc

set_option maxHeartbeats 600000 in
private theorem sm_q27 (hc : (27 : k) = 0) (hq : t^27 = t) :
    (1 : k) = 0 := by
  rw [sm_pow27 t ht] at hq
  linear_combination
    (-116657138080*t^4 + 465146037696*t^3 - 1343038463632*t^2 + 4022667683232*t - 11162670946971) * ht +
    (5*t^5 - 6*t^4 + 2*t^3 - 12*t^2 - 2*t - 1) * hq +
    (1152824876402*t^5 + 1399321790502*t^4 - 3899148126528*t^3 - 2969810375756*t^2 + 1358011073457*t + 827484453269) * hc

set_option maxHeartbeats 600000 in
private theorem sm_q29 (hc : (29 : k) = 0) (hq : t^29 = t) :
    (1 : k) = 0 := by
  rw [sm_pow29 t ht] at hq
  linear_combination
    (906186642000*t^4 - 4881288861840*t^3 + 12695579600304*t^2 - 35192364587184*t + 97869768529355) * ht +
    (-5*t^5 + 13*t^4 + 5*t^3 - t^2 + t) * hq +
    (-9402353335371*t^5 - 11414969330551*t^4 + 31803214436639*t^3 + 24224603799679*t^2 - 11076703721788*t - 6749639208921) * hc

set_option maxHeartbeats 600000 in
private theorem sm_q31 (hc : (31 : k) = 0) (hq : t^31 = t) :
    (1 : k) = 0 := by
  rw [sm_pow31 t ht] at hq
  linear_combination
    (15479721183168*t^4 - 33279365379840*t^3 + 112419809275936*t^2 - 296316259529312*t + 842399043045397) * ht +
    (-11*t^5 - 7*t^4 - 14*t^3 - 12*t^2 - 12*t + 5) * hq +
    (-75930491916581*t^5 - 92193457369970*t^4 + 256841944895728*t^3 + 195643824737742*t^2 - 89455842482737*t - 54511241718583) * hc

end

theorem small_class {k : Type} [Field k] [Fintype k] (hk : Fintype.card k ≤ 35) (t : k)
    (ht : t^6 + 4*t^5 - 12*t^3 - 6*t^2 + 4*t + 2 = 0) :
    t = 0 ∨ t-1 = 0 ∨ 2*t+1 = 0 ∨ t+3 = 0 ∨ t^2+t-3 = 0 := by
  have hc := FiniteField.cast_card_eq_zero k
  have hq := FiniteField.pow_card t
  have hs := (sm_cases ⟨Fintype.card k, Nat.lt_succ_of_le hk⟩).resolve_right
    (fun h => h (FiniteField.isPrimePow_card k))
  dsimp only at hs
  rcases hs with he | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have hchar : CharP k 2 := ringChar.of_eq (FiniteField.even_card_iff_char_two.mpr he)
    have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
    left
    apply eq_zero_of_pow_eq_zero (n := 6)
    linear_combination ht + (-2*t^5 + 6*t^3 + 3*t^2 - 2*t - 1) * h2
  all_goals rw [h] at hc hq
  · exact (one_ne_zero (sm_q3 t ht hc hq)).elim
  · exact (one_ne_zero (sm_q5 t ht hc hq)).elim
  · rcases mul_eq_zero.mp (sm_q7 t ht hc hq) with h1 | h2
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
  · exact (one_ne_zero (sm_q9 t ht hc hq)).elim
  · exact (one_ne_zero (sm_q11 t ht hc hq)).elim
  · exact (one_ne_zero (sm_q13 t ht hc hq)).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inl (sm_q17 t ht hc hq))))
  · exact (one_ne_zero (sm_q19 t ht hc hq)).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr (sm_q23 t ht hc hq))))
  · exact (one_ne_zero (sm_q25 t ht hc hq)).elim
  · exact (one_ne_zero (sm_q27 t ht hc hq)).elim
  · exact (one_ne_zero (sm_q29 t ht hc hq)).elim
  · exact (one_ne_zero (sm_q31 t ht hc hq)).elim

end MagicHourglass
namespace MagicHourglass
open NumberField Module Ideal
open scoped NumberField

theorem prime_generator {K : Type} [Field K] [NumberField K]
    (I : Ideal (𝓞 K)) (hI : I.IsPrime) (x : 𝓞 K) (hx : x ∈ I)
    (m : ℤ) (hp : m.natAbs.Prime) (hn : Algebra.norm ℚ (x : K) = (m:ℚ)) :
    Submodule.IsPrincipal I := by
  have he : Algebra.norm ℤ x = m := by
    apply Int.cast_injective (α := ℚ)
    exact (Algebra.coe_norm_int x).trans hn
  have hs : absNorm (span ({x} : Set (𝓞 K))) = m.natAbs := by
    rw [absNorm_span_singleton,he]
  have hsp := isPrime_of_irreducible_absNorm
    ((Nat.irreducible_iff_nat_prime _).mpr (hs.symm ▸ hp))
  have hne : span ({x} : Set (𝓞 K)) ≠ ⊥ := by
    intro h
    rw [h,absNorm_bot] at hs
    exact hp.ne_zero hs.symm
  have eq := (hsp.isMaximal hne).eq_of_le hI.ne_top ((span_singleton_le_iff_mem I).mpr hx)
  rw [← eq]
  exact ⟨x,rfl⟩

noncomputable def a6 : 𝓞 K6 := ⟨t6,(mem_integralClosure_iff ℤ _).mpr int6⟩
noncomputable def a2 : 𝓞 K2 := ⟨t2,(mem_integralClosure_iff ℤ _).mpr int2⟩

theorem small_principal (I : Ideal (𝓞 K6)) (hi : I.IsPrime) (hi0 : I ≠ ⊥)
    (hle : absNorm I ≤ 35) : Submodule.IsPrincipal I := by
  classical
  letI : I.IsMaximal := hi.isMaximal hi0
  letI := Ideal.Quotient.field I
  letI := Fintype.ofFinite (𝓞 K6 ⧸ I)
  have hb : Fintype.card (𝓞 K6 ⧸ I) ≤ 35 := by
    rw [← Nat.card_eq_fintype_card]
    exact hle
  let t := Ideal.Quotient.mk I a6
  have ha : a6^6 + 4*a6^5 - 12*a6^3 - 6*a6^2 + 4*a6 + 2 = 0 := by
    apply RingOfIntegers.ext
    simp only [map_add,map_mul,map_sub,map_pow,map_ofNat,map_zero]
    exact teq6
  have ht : t^6 + 4*t^5 - 12*t^3 - 6*t^2 + 4*t + 2 = 0 := by
    simpa only [map_zero,map_add,map_sub,map_mul,map_pow,map_ofNat] using
      congrArg (Ideal.Quotient.mk I) ha
  rcases small_class hb t ht with h|h|h|h|h
  · exact prime_generator I hi _ (Ideal.Quotient.eq_zero_iff_mem.mp h) 2 (by decide)
      (by simpa [a6] using norm6_two.2)
  · refine prime_generator I hi (a6-1) ?_ (-7) (by decide) ?_
    · rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_one]; exact h
    · change Algebra.norm ℚ (algebraMap (𝓞 K6) K6 (a6-1)) = _
      rw [map_sub,map_one]; norm_num; exact norm6_sevA.2
  · refine prime_generator I hi (2*a6+1) ?_ (-7) (by decide) ?_
    · rw [← Ideal.Quotient.eq_zero_iff_mem,map_add,map_mul,map_ofNat,map_one]; exact h
    · change Algebra.norm ℚ (algebraMap (𝓞 K6) K6 (2*a6+1)) = _
      rw [map_add,map_mul,map_ofNat,map_one]; norm_num; exact norm6_sevB.2
  · refine prime_generator I hi (a6+3) ?_ 17 (by decide) ?_
    · rw [← Ideal.Quotient.eq_zero_iff_mem,map_add,map_ofNat]; exact h
    · change Algebra.norm ℚ (algebraMap (𝓞 K6) K6 (a6+3)) = _
      rw [map_add,map_ofNat]; norm_num; exact norm6_sevtn.2
  · refine prime_generator I hi (a6^2+a6-3) ?_ 23 (by decide) ?_
    · rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_add,map_pow,map_ofNat]; exact h
    · change Algebra.norm ℚ (algebraMap (𝓞 K6) K6 (a6^2+a6-3)) = _
      rw [map_sub,map_add,map_pow,map_ofNat]; norm_num; exact norm6_twoty.2

theorem principal6 : IsPrincipalIdealRing (𝓞 K6) := by
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hI hI'
  apply small_principal I hI (nonZeroDivisors.coe_ne_zero I)
  rw [real6,dim6,pow_zero,one_mul] at hI'
  have hD : |(NumberField.discr K6 : ℝ)| ≤ 5163008 := by
    rw [← Int.cast_abs]
    exact_mod_cast (show |NumberField.discr K6| ≤ 5163008 by
      rw [← Int.natCast_natAbs]; exact_mod_cast disc6_bound)
  have hL : Real.sqrt |(NumberField.discr K6 : ℝ)| ≤ 2273 := by
    rw [Real.sqrt_le_iff]
    constructor <;> linarith
  have hb : (↑(absNorm (I : Ideal (𝓞 K6))) : ℝ) < 36 := by
    norm_num [Nat.factorial] at hI'
    linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast hb)
  
theorem principal2 : IsPrincipalIdealRing (𝓞 K2) := by
  apply RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
  have hn : InfinitePlace.nrComplexPlaces K2 ≤ 1 := by
    have h := InfinitePlace.card_add_two_mul_card_eq_rank K2
    rw [dim2] at h
    omega
  have hD : |(NumberField.discr K2 : ℝ)| ≤ 8 := by
    rw [← Int.cast_abs]
    exact_mod_cast (show |NumberField.discr K2| ≤ 8 by
      rw [← Int.natCast_natAbs]; exact_mod_cast disc2_bound)
  rw [dim2]
  have hp := Real.pi_gt_three
  interval_cases h : InfinitePlace.nrComplexPlaces K2 <;>
    norm_num [Nat.factorial] <;> nlinarith

end MagicHourglass

namespace MagicHourglass

open scoped NumberField
open NumberField.Units

private theorem ub_split {G : Type*} [Group G] (u : G) (m : ℤ) :
    ∃ b : Fin 2, ∃ y : G, u ^ m = u ^ b.val * y ^ 2 := by
  let b : Fin 2 := ⟨(m % 2).toNat, by omega⟩
  refine ⟨b, u ^ (m / 2), ?_⟩
  have hm : m = (b.val : ℤ) + (m / 2) * (↑(2 : ℕ) : ℤ) := by
    dsimp [b]
    omega
  calc
    u ^ m = u ^ ((b.val : ℤ) + (m / 2) * (↑(2 : ℕ) : ℤ)) :=
      congrArg (fun k : ℤ => u ^ k) hm
    _ = u ^ b.val * (u ^ (m / 2)) ^ 2 := by
      rw [zpow_add, zpow_mul, zpow_natCast, zpow_natCast]

theorem unit_cover {K : Type} [Field K] [NumberField K] {n : ℕ}
    (hn : Module.finrank ℚ K = n) :
    ∃ f : Fin (2^n) → (𝓞 K)ˣ, ∀ x : (𝓞 K)ˣ, ∃ i y, x = f i * y^2 := by
  classical
  let r := NumberField.Units.rank K
  have hr : r + 1 ≤ n := by
    have hdeg := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
    have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
    change Fintype.card (NumberField.InfinitePlace K) - 1 + 1 ≤ n
    rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K]
    omega
  let I := (Fin r → Fin 2) × Fin 2
  have hcard : Fintype.card I ≤ Fintype.card (Fin (2^n)) := by
    simp only [I, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hr
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := torsion K)
  let rep : I → (𝓞 K)ˣ := fun p =>
    (g : (𝓞 K)ˣ) ^ p.2.val * ∏ i, fundSystem K i ^ (p.1 i).val
  refine ⟨fun i => rep (Function.invFun j i), ?_⟩
  intro x
  obtain ⟨⟨ζ, e⟩, hx, _⟩ := exist_unique_eq_mul_prod K x
  change x = (ζ : (𝓞 K)ˣ) * ∏ i, fundSystem K i ^ e i at hx
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg ζ)
  obtain ⟨a, z, hz⟩ := ub_split (g : (𝓞 K)ˣ) m
  choose b y hy using fun i => ub_split (fundSystem K i) (e i)
  refine ⟨j (b, a), z * ∏ i, y i, ?_⟩
  change x = rep (Function.invFun j (j (b, a))) * (z * ∏ i, y i) ^ 2
  rw [Function.leftInverse_invFun j.injective (b, a)]
  rw [← hm, Subgroup.coe_zpow, hz] at hx
  simp_rw [hy] at hx
  rw [Finset.prod_mul_distrib, Finset.prod_pow, mul_mul_mul_comm, ← mul_pow] at hx
  exact hx

end MagicHourglass

namespace MagicHourglass

variable {R : Type} [CommRing R]

def Exact (p : R) (k : ℕ) (x : R) : Prop :=
  p ^ k ∣ x ∧ ¬ p ^ (k + 1) ∣ x

variable [IsDomain R] {p : R}

private theorem sp_raise_product (hp : Prime p) {j : ℕ} {a b : R}
    (hgap : p ^ (j + 1) ∣ a - b) (hprod : p ^ (2 * j + 1) ∣ a * b) :
    p ^ (2 * j + 1 + 1) ∣ a * b := by
  have hboth : ∀ k : ℕ, k ≤ j + 1 → p ^ k ∣ a ∧ p ^ k ∣ b := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      obtain ⟨ha, hb⟩ := ih (by omega)
      have hdiff : p ^ (k + 1) ∣ a - b := (pow_dvd_pow p hk).trans hgap
      have hmul : p ^ (k + k + 1) ∣ a * b :=
        (pow_dvd_pow p (show k + k + 1 ≤ 2 * j + 1 by omega)).trans hprod
      have hequiv := dvd_iff_dvd_of_dvd_sub hdiff
      rcases succ_dvd_or_succ_dvd_of_succ_sum_dvd_mul hp ha hb hmul with h | h
      · exact ⟨h, hequiv.mp h⟩
      · exact ⟨hequiv.mpr h, h⟩
  obtain ⟨ha, hb⟩ := hboth (j + 1) le_rfl
  rw [show 2 * j + 1 + 1 = (j + 1) + (j + 1) by omega, pow_add]
  exact mul_dvd_mul ha hb

theorem odd_nonsquare (hp : Prime p) {n j : ℕ} (h2 : p ^ n ∣ (2 : R)) (hj : j < n)
    {u v x y : R} (hu : ¬ p ∣ u) (hx : ¬ p ∣ x)
    (hd : Exact p (2 * j + 1) (u - v)) :
    ¬ p ^ (2 * n) ∣ u * x ^ 2 - v * y ^ 2 := by
  intro h
  have hv : ¬ p ∣ v := by
    intro hv'
    exact hu ((dvd_sub_left hv').mp ((dvd_pow_self p (Nat.succ_ne_zero (2 * j))).trans hd.1))
  rw [show u * x ^ 2 - v * y ^ 2 =
      (u - v) * x ^ 2 + v * ((x + y) * (x - y)) by ring] at h
  have hlow := (pow_dvd_pow p (show 2 * j + 1 ≤ 2 * n by omega)).trans h
  have hhigh := (pow_dvd_pow p (show 2 * j + 1 + 1 ≤ 2 * n by omega)).trans h
  have hprod : p ^ (2 * j + 1) ∣ (x + y) * (x - y) :=
    hp.pow_dvd_of_dvd_mul_left _ hv ((dvd_add_right (dvd_mul_of_dvd_left hd.1 (x ^ 2))).mp hlow)
  have hgap : p ^ (j + 1) ∣ (x + y) - (x - y) := by
    rw [show (x + y) - (x - y) = 2 * y by ring]
    exact dvd_mul_of_dvd_left ((pow_dvd_pow p (show j + 1 ≤ n from hj)).trans h2) y
  have hnext := dvd_mul_of_dvd_right (sp_raise_product hp hgap hprod) v
  have hx2 : ¬ p ∣ x ^ 2 := fun hxx => hx (hp.dvd_of_dvd_pow hxx)
  exact hd.2 (hp.pow_dvd_of_dvd_mul_right _ hx2 ((dvd_add_left hnext).mp hhigh))

end MagicHourglass

namespace MagicHourglass

private theorem ur_perturb {R : Type} [CommRing R] {p x y a b : R} {k m : ℕ}
    (hx : Exact p k (x - y)) (hkm : k < m)
    (ha : p ^ m ∣ a - x) (hb : p ^ m ∣ b - y) : Exact p k (a - b) := by
  have hd : p ^ (k + 1) ∣ (a - x) - (b - y) :=
    (pow_dvd_pow p (Nat.succ_le_of_lt hkm)).trans (dvd_sub ha hb)
  rw [show a - b = (x - y) + ((a - x) - (b - y)) by ring]
  exact ⟨dvd_add hx.1 ((pow_dvd_pow p (Nat.le_succ k)).trans hd),
    fun h => hx.2 ((dvd_add_left hd).mp h)⟩

theorem unit_rep {R : Type} [CommRing R] [IsDomain R] {p : R}
    (hp : Prime p) (n : ℕ) (h : ∀ j : ℕ, j < n → ∃ u : Rˣ, Exact p (2*j+1) ((u:R)-1)) :
    ∃ f : Fin (2^n) → Rˣ, (∃ i, f i = 1) ∧ ∀ i j, i ≠ j →
      ∃ k : ℕ, k < n ∧ Exact p (2*k+1) ((f i:R) - f j) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨fun _ => 1, ⟨0, rfl⟩, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  | succ n ih =>
    obtain ⟨f, ⟨i₀, hi₀⟩, hf⟩ := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    obtain ⟨u, hu⟩ := h n (Nat.lt_succ_self n)
    let g (i : Fin (2^n)) (b : Bool) : Rˣ := cond b (f i * u) (f i)
    have hs (i : Fin (2^n)) : Exact p (2*n+1) ((g i true : R) - g i false) := by
      change Exact p (2*n+1) (((f i * u : Rˣ) : R) - f i)
      rw [Units.val_mul, show (f i : R) * u - f i = (f i : R) * ((u : R) - 1) by ring]
      simpa only [Exact, Units.dvd_mul_left] using hu
    have hd (i : Fin (2^n)) (b : Bool) : p ^ (2*n+1) ∣ (g i b : R) - f i := by
      cases b with
      | false => simp [g]
      | true => exact (hs i).1
    let e : Fin (2^(n+1)) ≃ Fin (2^n) × Bool :=
      Fintype.equivOfCardEq (by simp [Fintype.card_prod, pow_succ])
    refine ⟨fun t => g (e t).1 (e t).2, ⟨e.symm (i₀, false), ?_⟩, ?_⟩
    · simp [g, hi₀]
    intro s t hst
    have hne : e s ≠ e t := fun he => hst (e.injective he)
    change ∃ k : ℕ, k < n + 1 ∧ Exact p (2*k+1) ((g (e s).1 (e s).2 : R) - g (e t).1 (e t).2)
    generalize e s = v at hne ⊢
    generalize e t = w at hne ⊢
    obtain ⟨i, b⟩ := v
    obtain ⟨j, c⟩ := w
    change ∃ k : ℕ, k < n + 1 ∧ Exact p (2*k+1) ((g i b : R) - g j c)
    by_cases hij : i = j
    · subst j
      refine ⟨n, Nat.lt_succ_self n, ?_⟩
      cases b <;> cases c
      · exact (hne rfl).elim
      · rw [← neg_sub (g i true : R) (g i false : R)]
        simpa only [Exact, dvd_neg] using hs i
      · exact hs i
      · exact (hne rfl).elim
    · obtain ⟨k, hk, hx⟩ := hf i j hij
      exact ⟨k, Nat.lt_succ_of_lt hk, ur_perturb hx (by omega) (hd i b) (hd j c)⟩

end MagicHourglass
namespace MagicHourglass
open scoped NumberField
private lemma hit_identity {R : Type} [CommRing R] [IsDomain R]
    {x : R} (h : Prime x) {k : ℕ} (u v w : R)
    (hu : u*v = 1) (hw : u - 1 = x^k * (1+x*w)) :
    ∃ u : Rˣ, Exact x k ((u:R)-1) := by
  refine ⟨⟨u,v,hu,(mul_comm _ _).trans hu⟩,?_⟩
  change x^k ∣ u-1 ∧ ¬ x^(k+1) ∣ u-1
  rw [hw,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero k h.ne_zero)]
  refine ⟨dvd_mul_right _ _,fun hd => h.not_unit (isUnit_iff_dvd_one.mpr ?_)⟩
  simpa using dvd_sub hd (dvd_mul_right x w)


set_option maxHeartbeats 1000000 in
theorem hits6 {R : Type} [CommRing R] [IsDomain R] {x : R}
    (h : Prime x) (he : x^6 + 4*x^5 - 12*x^3 - 6*x^2 + 4*x + 2 = 0) :
    ∀ j : ℕ, j < 6 → ∃ u : Rˣ, Exact x (2*j+1) ((u:R)-1) := by
  intro j hj
  interval_cases j
  · apply hit_identity h (x + 1) (-x^5 - 3*x^4 + 3*x^3 + 9*x^2 - 3*x - 1) (0)
    · linear_combination (-1) * he
    · ring
  · apply hit_identity h (-x^3 - 2*x^2 + 1) (-2*x^5 - 8*x^4 - x^3 + 20*x^2 + 12*x + 3) (-x^5 - 3*x^4 + 4*x^3 + 12*x^2 - 6*x - 10)
    · linear_combination (2*x^2 + 4*x + 1) * he
    · linear_combination (x^3 - x^2) * he
  · apply hit_identity h (x^5 + 2*x^4 - 4*x^3 - 4*x^2 + 2*x + 1) (-x^5 - 4*x^4 + 12*x^2 + 6*x - 3) (-49*x^5 - 173*x^4 + 83*x^3 + 556*x^2 + 33*x - 230)
    · linear_combination (-x^4 - 2*x^3 + 4*x^2 + 4*x - 2) * he
    · linear_combination (49*x^5 - 23*x^4 + 9*x^3 - 4*x^2 + x) * he
  · apply hit_identity h (2*x^3 + 4*x^2 - 2*x - 3) (-8*x^5 - 24*x^4 + 22*x^3 + 72*x^2 - 14*x - 19) (-470*x^5 - 1651*x^4 + 822*x^3 + 5312*x^2 + 246*x - 2188)
    · linear_combination (-16*x^2 - 16*x + 28) * he
    · linear_combination (470*x^7 - 229*x^6 + 94*x^5 - 48*x^4 + 18*x^3 - 10*x^2 + 3*x - 2) * he
  · apply hit_identity h (14*x^5 - 24*x^4 - 162*x^3 - 76*x^2 + 60*x + 29) (42162*x^5 + 135680*x^4 - 106094*x^3 - 422988*x^2 + 77780*x + 107837) (-1012*x^5 - 3583*x^4 + 1653*x^3 + 11411*x^2 + 830*x - 4504)
    · linear_combination (590268*x^4 - 1473440*x^3 - 5678120*x^2 + 1235648*x + 1563636) * he
    · linear_combination (1012*x^9 - 465*x^8 + 207*x^7 - 95*x^6 + 42*x^5 - 18*x^4 + 9*x^3 + 2*x + 14) * he
  · apply hit_identity h (2*x^5 + 12*x^4 + 20*x^3 + 4*x^2 - 8*x - 3) (-2*x^5 - 4*x^4 + 12*x^3 + 12*x^2 - 24*x + 5) (-4332*x^5 - 15312*x^4 + 7178*x^3 + 48859*x^2 + 3297*x - 19421)
    · linear_combination (-4*x^4 - 16*x^3 + 32*x - 8) * he
    · linear_combination (4332*x^11 - 2016*x^10 + 886*x^9 - 419*x^8 + 179*x^7 - 87*x^6 + 35*x^5 - 18*x^4 + 6*x^3 - 4*x^2 - 2) * he
set_option maxHeartbeats 1000000 in
theorem hits2 {R : Type} [CommRing R] [IsDomain R] {x : R}
    (h : Prime x) (he : x^2 - 2 = 0) :
    ∀ j : ℕ, j < 2 → ∃ u : Rˣ, Exact x (2*j+1) ((u:R)-1) := by
  intro j hj
  interval_cases j
  · apply hit_identity h (x + 1) (x - 1) (0)
    · linear_combination (1) * he
    · ring
  · apply hit_identity h (-2*x - 3) (2*x - 3) (-x - 1)
    · linear_combination (-4) * he
    · linear_combination (x^3 + x^2 + x + 2) * he

end MagicHourglass

namespace MagicHourglass

open scoped NumberField

theorem unit_finish {K : Type} [Field K] [NumberField K] {n : ℕ}
    (hn : Module.finrank ℚ K = n) {p : 𝓞 K} (hp : Prime p) (h2 : p ^ n ∣ (2 : 𝓞 K))
    (h : ∀ j : ℕ, j < n → ∃ u : (𝓞 K)ˣ, Exact p (2*j+1) ((u : 𝓞 K)-1))
    (u : (𝓞 K)ˣ) (x : 𝓞 K) (hx : (4 : 𝓞 K) ∣ (u : 𝓞 K)*x^2-1) :
    ∃ y : 𝓞 K, (u : 𝓞 K) = y^2 := by
  classical
  obtain ⟨f, ⟨i₀, hi₀⟩, hf⟩ := unit_rep hp n h
  obtain ⟨g, hg⟩ := unit_cover hn
  choose a b hb using fun i => hg (f i)
  have hunit (v : (𝓞 K)ˣ) : ¬ p ∣ (v : 𝓞 K) :=
    fun hd => hp.not_isUnit (isUnit_of_dvd_unit hd v.isUnit)
  have ha : Function.Injective a := by
    intro i j hij
    by_contra hne
    obtain ⟨k, hk, hd⟩ := hf i j hne
    have he : f i * b j ^ 2 = f j * b i ^ 2 := by
      rw [hb i, hb j, hij, mul_right_comm]
    apply odd_nonsquare hp h2 hk (hunit (f i)) (hunit (b j)) (y := (b i : 𝓞 K)) hd
    rw [sub_eq_zero.mpr (show (f i : 𝓞 K) * (b j : 𝓞 K)^2 =
      (f j : 𝓞 K) * (b i : 𝓞 K)^2 from congrArg Units.val he)]
    exact dvd_zero _
  obtain ⟨j, w, hw⟩ := hg u
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective ha j
  let v := (b i)⁻¹ * w
  have hu : (u : 𝓞 K) = (f i : 𝓞 K) * (v : 𝓞 K)^2 := by
    have he : u = f i * v^2 := by
      rw [hw, hb i, hi, show v = (b i)⁻¹ * w from rfl, mul_pow, inv_pow,
        mul_assoc, mul_inv_cancel_left]
    exact congrArg Units.val he
  have hfour : p ^ (2*n) ∣ (4 : 𝓞 K) := by
    rw [Nat.mul_comm, pow_mul, show (4 : 𝓞 K) = 2^2 by norm_num]
    exact pow_dvd_pow_of_dvd h2 2
  have heq : i₀ = i := by
    by_contra hne
    obtain ⟨k, hk, hd⟩ := hf i₀ i hne
    apply odd_nonsquare hp h2 hk (hunit (f i₀)) hp.not_dvd_one
      (y := (v : 𝓞 K) * x) hd
    rw [hi₀, Units.val_one, one_pow, one_mul, mul_pow, ← mul_assoc, ← hu, ← neg_sub]
    exact dvd_neg.mpr (hfour.trans hx)
  exact ⟨v, by rw [hu, ← heq, hi₀, Units.val_one, one_mul]⟩

end MagicHourglass
namespace MagicHourglass

open Polynomial

private lemma clear_odd_denoms (T : D[X]) :
    ∃ (Q : ℤ[X]) (d : ℤ), Odd d ∧ Q.map (algebraMap ℤ D) = C (d : D) * T := by
  induction T using Polynomial.induction_on' with
  | monomial n x =>
    obtain ⟨a,d,hd,h⟩ := present x
    refine ⟨monomial n a, d, hd, ?_⟩
    rw [map_monomial, C_mul_monomial]
    change monomial n (a : D) = monomial n ((d : D) * x)
    rw [mul_comm, h]
  | add p q hp hq =>
    obtain ⟨P,a,ha,hP⟩ := hp
    obtain ⟨Q,b,hb,hQ⟩ := hq
    refine ⟨C b * P + C a * Q, a*b, ha.mul hb, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, map_C,
      hP, hQ, Int.cast_mul, C_mul]
    change C (b : D) * (C (a : D) * p) + C (a : D) * (C (b : D) * q) =
      C (a : D) * C (b : D) * (p + q)
    ring

private lemma four_dvd_int {z : ℤ} (h : (4 : D) ∣ (z : D)) : (4 : ℤ) ∣ z := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨a,d,hd,he⟩ := present x
  have hz : (z : D) * d = 4 * (a : D) := by rw [hx, mul_assoc, he]
  have hi : z * d = 4 * a := by exact_mod_cast hz
  have hc : IsCoprime (2 : ℤ) d := by
    obtain ⟨k,hk⟩ := hd
    exact ⟨-k, 1, by rw [hk]; ring⟩
  have hc4 : IsCoprime (4 : ℤ) d := by
    rw [show (4 : ℤ) = 2 * 2 by norm_num]
    exact hc.mul_left hc
  exact hc4.dvd_of_dvd_mul_right ⟨a, hi⟩

private lemma unit_sign_four {m : D} (hm : IsUnit m) :
    (4 : D) ∣ m - 1 ∨ (4 : D) ∣ -m - 1 := by
  rcases dichotomy m with h | ⟨u,hu⟩
  · exact (two_nonunit (isUnit_of_dvd_unit h hm)).elim
  rcases dichotomy u with ⟨v,hv⟩ | ⟨v,hv⟩
  · exact Or.inl ⟨v, by linear_combination hu + 2 * hv⟩
  · exact Or.inr ⟨-v-1, by linear_combination -hu - 2 * hv⟩

theorem make_primitive (T : D[X]) (h0 : T.coeff 0 = 1) (h4 : (4:D[X]) ∣ T - 1) :
    ∃ (P : ℤ[X]) (m : D), P.IsPrimitive ∧ IsUnit m ∧ (4:D) ∣ m-1 ∧
      (4:ℤ[X]) ∣ P-1 ∧ P.map (algebraMap ℤ D) = C m * T := by
  obtain ⟨Q,d,hd,hQ⟩ := clear_odd_denoms T
  let P := Q.primPart
  let m : D := (P.coeff 0 : D)
  have he := congrArg (Polynomial.map (algebraMap ℤ D)) Q.eq_C_content_mul_primPart
  rw [hQ, Polynomial.map_mul, map_C] at he
  change C (d : D) * T = C (Q.content : D) * P.map (algebraMap ℤ D) at he
  have hd0 := congrArg (fun f : D[X] => f.coeff 0) he
  simp only [coeff_C_mul, h0, mul_one, coeff_map] at hd0
  change (d : D) = (Q.content : D) * m at hd0
  have hu := int_unit hd
  rw [hd0] at hu
  have hm : IsUnit m := isUnit_of_mul_isUnit_right hu
  have hP : P.map (algebraMap ℤ D) = C m * T := by
    apply mul_left_cancel₀ (C_ne_zero.mpr (isUnit_of_mul_isUnit_left hu).ne_zero)
    rw [← he, hd0, C_mul, mul_assoc]
  have lift_four (F : ℤ[X]) (u : D) (hu4 : (4 : D) ∣ u - 1)
      (hf : F.map (algebraMap ℤ D) = C u * T) : (4 : ℤ[X]) ∣ F - 1 := by
    obtain ⟨v,hv⟩ := hu4
    have hC := congrArg (C : D →+* D[X]) hv
    rw [C_sub, C_1, C_mul, C_ofNat] at hC
    obtain ⟨R,hR⟩ := h4
    have hmap : C (4 : D) ∣ (F - 1).map (algebraMap ℤ D) := by
      rw [C_ofNat, Polynomial.map_sub, Polynomial.map_one, hf]
      exact ⟨C u * R + C v, by linear_combination C u * hR + hC⟩
    apply (C_dvd_iff_dvd_coeff (4 : ℤ) (F - 1)).mpr
    intro i
    have hi := (C_dvd_iff_dvd_coeff _ _).mp hmap i
    rw [coeff_map] at hi
    exact four_dvd_int hi
  rcases unit_sign_four hm with h | h
  · exact ⟨P, m, Q.isPrimitive_primPart, hm, h, lift_four P m h hP, hP⟩
  · have hn : (-P).map (algebraMap ℤ D) = C (-m) * T := by
      rw [Polynomial.map_neg, hP, C_neg]; ring
    exact ⟨-P, -m, fun r hr => Q.isPrimitive_primPart r (dvd_neg.mp hr),
      hm.neg, h, lift_four (-P) (-m) h hn, hn⟩

end MagicHourglass

namespace MagicHourglass

open Polynomial

variable {K L : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [Field L] [Algebra K L] [FiniteDimensional K L]

private theorem spec_pow_degree (x : L) :
    spectralNorm K L x ^ (minpoly K x).natDegree = ‖(minpoly K x).coeff 0‖ := by
  have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hd : ((minpoly K x).natDegree : ℝ) ≠ 0 := by
    exact_mod_cast (minpoly.natDegree_pos hx).ne'
  have h := spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow K L x
  rw [one_div, Real.eq_rpow_inv (spectralNorm_nonneg (K := K) x)
    (norm_nonneg ((minpoly K x).coeff 0)) hd, Real.rpow_natCast] at h
  exact h

open IntermediateField in
theorem spec_norm (x : L) :
    ‖Algebra.norm K x‖ = spectralNorm K L x ^ Module.finrank K L := by
  have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  rw [Algebra.norm_eq_norm_adjoin K x, ← adjoin.powerBasis_gen hx,
    Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen hx,
    minpoly_gen, norm_pow, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    ← Module.finrank_mul_finrank K K⟮x⟯ L, adjoin.finrank hx, pow_mul, spec_pow_degree]

theorem spec_coeff (x : L) (i : ℕ) :
    ‖(minpoly K x).coeff i‖ ≤ max 1 ‖(minpoly K x).coeff 0‖ := by
  have hm : (minpoly K x).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  rcases le_total (spectralNorm K L x) 1 with hs | hs
  · exact ((spectralValue_le_one_iff hm).mp hs i).trans (le_max_left _ _)
  obtain hi | hi | hi := lt_trichotomy (minpoly K x).natDegree i
  · rw [coeff_eq_zero_of_natDegree_lt hi, norm_zero]
    exact zero_le_one.trans (le_max_left _ _)
  · rw [← hi, hm.coeff_natDegree, norm_one]
    exact le_max_left _ _
  have ht : spectralValueTerms (minpoly K x) i ≤ spectralNorm K L x :=
    le_ciSup (spectralValueTerms_bddAbove (minpoly K x)) i
  have hd : 0 < ((minpoly K x).natDegree : ℝ) - i :=
    sub_pos.mpr (Nat.cast_lt.mpr hi)
  rw [spectralValueTerms_of_lt_natDegree _ hi, one_div,
    Real.rpow_inv_le_iff_of_pos (norm_nonneg ((minpoly K x).coeff i))
      (spectralNorm_nonneg (K := K) x) hd] at ht
  refine ht.trans (le_trans ?_ (le_max_right _ _))
  rw [← spec_pow_degree (K := K) x, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hs (sub_le_self _ (Nat.cast_nonneg _))

end MagicHourglass

namespace MagicHourglass

open Polynomial

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

noncomputable def gauss (p : K[X]) : ℝ :=
  p.gaussNorm (NormedField.toAbsoluteValue K) 1

omit [CompleteSpace K]

theorem gauss_mul (p q : K[X]) : gauss (p * q) = gauss p * gauss q :=
  Polynomial.gaussNorm_mul (v := NormedField.toAbsoluteValue K)
    (IsUltrametricDist.isNonarchimedean_norm (R := K)) zero_lt_one p q

omit [IsUltrametricDist K] in
theorem gauss_c (a : K) : gauss (C a) = ‖a‖ :=
  Polynomial.gaussNorm_C (NormedField.toAbsoluteValue K) 1 a

omit [IsUltrametricDist K] in
theorem gauss_iff (p : K[X]) (r : ℝ) :
    gauss p = r ↔ (∀ i, ‖p.coeff i‖ ≤ r) ∧ (∃ i, ‖p.coeff i‖ = r) := by
  have hle (i : ℕ) : ‖p.coeff i‖ ≤ gauss p := by
    have h := p.le_gaussNorm (NormedField.toAbsoluteValue K) zero_le_one i
    rw [one_pow, mul_one] at h
    exact h
  obtain ⟨i, hi⟩ := p.exists_eq_gaussNorm (NormedField.toAbsoluteValue K) 1
  rw [one_pow, mul_one] at hi
  have heq : gauss p = ‖p.coeff i‖ := hi
  constructor
  · rintro rfl
    exact ⟨hle, i, heq.symm⟩
  · rintro ⟨hb, j, hj⟩
    exact le_antisymm (heq.le.trans (hb i)) (hj.ge.trans (hle j))

private theorem gauss_taylor_le (p : K[X]) (t : K) (ht : ‖t‖ ≤ 1) :
    gauss (taylor t p) ≤ gauss p := by
  obtain ⟨k, hk⟩ := ((gauss_iff (taylor t p) _).mp rfl).2
  rw [← hk, taylor_coeff, eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty
    Finset.nonempty_range_add_one fun i _ => ?_
  rw [hasseDeriv_coeff, norm_mul, norm_pow]
  refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg t) ht)).trans ?_
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K _)).trans ?_
  exact ((gauss_iff p _).mp rfl).1 (i + k)

theorem gauss_comp (p : K[X]) (t : K) (ht : ‖t‖ ≤ 1) :
    gauss (p.comp (X + C t)) = gauss p := by
  rw [← taylor_apply]
  refine le_antisymm (gauss_taylor_le p t ht) ?_
  have h := gauss_taylor_le (taylor t p) (-t) (by rwa [norm_neg])
  rwa [taylor_taylor, neg_add_cancel, taylor_zero] at h

end MagicHourglass
namespace MagicHourglass
open Polynomial

section
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

def Near (p : K[X]) : Prop :=
  ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] (x : L),
    aeval x p = 0 → spectralNorm K L x < 1 →
    ∃ y : L, spectralNorm K L x = spectralNorm K L y ^ 2

lemma near_irr (p : K[X]) (hi : Irreducible p) (h : Near p) :
    ∃ b : K, ‖p.coeff 0‖ = gauss p * ‖b‖^2 := by
  letI : Fact (Irreducible p) := ⟨hi⟩
  let L := AdjoinRoot p
  let B : PowerBasis K L := AdjoinRoot.powerBasis hi.ne_zero
  letI : FiniteDimensional K L := Module.Finite.of_basis B.basis
  let x := B.gen
  let q := minpoly K x
  have he : p = q * C p.leadingCoeff := by
    unfold q x B
    rw [AdjoinRoot.minpoly_powerBasis_gen, mul_assoc, ← map_mul,
        inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hi.ne_zero), map_one, mul_one]
  have h0 : ‖q.coeff 0‖ = spectralNorm K L x ^ Module.finrank K L := by
    rw [← spec_norm, show x = B.gen from rfl, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly B, norm_mul,
      norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hg : gauss q = max 1 ‖q.coeff 0‖ := by
    apply (gauss_iff _ _).mpr
    refine ⟨spec_coeff x, ?_⟩
    rcases le_total 1 ‖q.coeff 0‖ with hl|hl
    · exact ⟨0,(max_eq_right hl).symm⟩
    · have hm : q.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
      exact ⟨q.natDegree, by rw [hm.coeff_natDegree,norm_one,max_eq_left hl]⟩
  suffices ∃ b : K, ‖q.coeff 0‖ = gauss q * ‖b‖^2 by
    obtain ⟨b,hb⟩ := this
    refine ⟨b, ?_⟩
    conv_lhs => rw [he,coeff_mul_C,norm_mul,hb]
    conv_rhs => lhs; rw [he,gauss_mul,gauss_c]
    ring
  rw [hg,h0]
  by_cases hx : spectralNorm K L x < 1
  · obtain ⟨y,hy⟩ := h L x (by unfold x B; rw [AdjoinRoot.powerBasis_gen,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]) hx
    refine ⟨Algebra.norm K y, ?_⟩
    rw [max_eq_left (pow_le_one₀ (spectralNorm_nonneg _) hx.le), one_mul, spec_norm,hy,
       ← pow_mul, ← pow_mul, Nat.mul_comm]
  · exact ⟨1,by rw [max_eq_right (one_le_pow₀ (le_of_not_gt hx)), norm_one,one_pow,mul_one]⟩

lemma near_norm (p : K[X]) (h : Near p) :
    ∃ b : K, ‖p.coeff 0‖ = gauss p * ‖b‖^2 := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact ⟨0,by simp⟩
  | unit u hu =>
    have hc : C (u.coeff 0) = u := eq_C_of_natDegree_eq_zero
      (natDegree_eq_zero_of_isUnit hu) |>.symm
    exact ⟨1,by rw [←hc,gauss_c,coeff_C_zero,norm_one,one_pow,mul_one]⟩
  | mul a i _ hi ih =>
    obtain ⟨b,hb⟩ := ih (by
      intro L _ _ _ x hx
      exact h L x (by rw [map_mul,hx,mul_zero]))
    obtain ⟨c,hc⟩ := near_irr i hi (by
      intro L _ _ _ x hx
      exact h L x (by rw [map_mul,hx,zero_mul]))
    exact ⟨c*b,by rw [mul_coeff_zero,norm_mul,hc,hb,gauss_mul,norm_mul];ring⟩

end
end MagicHourglass
namespace MagicHourglass
open Polynomial

section
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {R : Type} [CommRing R]
variable {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]

lemma spec_simple (i : R →+* L) (hi : ∀ r, spectralNorm K L (i r) ≤ 1)
    (Q : R[X]) (h0 : Q.coeff 0 = 0) (h1 : spectralNorm K L (i (Q.coeff 1)) = 1)
    (x : L) (hx : spectralNorm K L x < 1) :
    spectralNorm K L (Q.eval₂ i x) = spectralNorm K L x := by
  let v := spectralMulAlgNorm K L
  have hu : IsNonarchimedean v := isNonarchimedean_spectralNorm
  have he (P : R[X]) : v (P.eval₂ i x) ≤ 1 := by
    rw [eval₂_eq_sum_range]
    obtain ⟨j,_,hj⟩ := hu.finset_image_add_of_nonempty (fun n => i (P.coeff n)*x^n)
      (Finset.nonempty_range_add_one (n := P.natDegree))
    refine hj.trans ?_
    rw [map_mul,map_pow]
    exact mul_le_one₀ (hi _) (pow_nonneg (spectralNorm_nonneg _) _) (pow_le_one₀
      (spectralNorm_nonneg _) hx.le)
  have h' : Q = X * (X * Q.divX.divX + C (Q.coeff 1)) := by
    have h := X_mul_divX_add Q.divX
    rw [coeff_divX,zero_add] at h
    rw [h]
    simpa [h0] using (X_mul_divX_add Q).symm
  have hlt : v (x * Q.divX.divX.eval₂ i x) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (spectralNorm_nonneg _) (he _)) hx
  change v (Q.eval₂ i x) = v x
  have h1' : v (i (Q.coeff 1)) = 1 := h1
  conv_lhs => rw [h',eval₂_mul,eval₂_X,eval₂_add,eval₂_mul,eval₂_X,eval₂_C]
  rw [map_mul, hu.add_eq_max_of_ne (hlt.trans_eq h1'.symm).ne, h1',max_eq_right hlt.le,mul_one]

lemma good_norm (i : R →+* K) (hi : ∀ r, ‖i r‖ ≤ 1)
    (P F : R[X]) (t : R) (hF : F.eval t = 0) (hD : ‖i (F.derivative.eval t)‖ = 1)
    (hP : ∃ n, ‖i (P.coeff n)‖ = 1)
    (h : ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
      (x : L), P.eval₂ ((algebraMap K L).comp i) x = 0 →
      ∃ y : L, F.eval₂ ((algebraMap K L).comp i) x = y^2) :
    ∃ b : K, ‖i (P.eval t)‖ = ‖b‖^2 := by
  let p := (P.map i).comp (X+C (i t))
  have hg : gauss p = 1 := by
    unfold p
    rw [gauss_comp _ _ (hi _),gauss_iff]
    simp only [coeff_map]
    exact ⟨fun _ => hi _,hP⟩
  have hc : p.coeff 0 = i (P.eval t) := by
    unfold p
    rw [coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,zero_add,eval_map,eval₂_hom]
  rw [←hc]
  have hn : Near p := by
    intro L _ _ _ x hp hx
    let j := (algebraMap K L).comp i
    unfold p at hp
    rw [aeval_def,eval₂_comp,eval₂_add,eval₂_X,eval₂_C,eval₂_map] at hp
    obtain ⟨y,hy⟩ := h L _ hp
    have hq := spec_simple (K := K) j
      (fun r => by unfold j; rw [RingHom.comp_apply,spectralNorm_extends];exact hi _)
      (taylor t F) ((taylor_coeff_zero _ _).trans hF)
      (by unfold j;rw [taylor_coeff_one,RingHom.comp_apply,spectralNorm_extends,hD]) x hx
    rw [taylor_apply,eval₂_comp,eval₂_add,eval₂_C,eval₂_X] at hq
    change F.eval₂ j (x+j t) = y^2 at hy
    rw [hy] at hq
    refine ⟨y,hq.symm.trans ?_⟩
    exact map_pow (spectralMulAlgNorm K L) y 2
  obtain ⟨b,hb⟩ := near_norm p hn
  exact ⟨b,by rwa [hg,one_mul] at hb⟩

end
end MagicHourglass

namespace MagicHourglass

open scoped NumberField
open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

noncomputable def placeOf {p : 𝓞 K} (hp : Prime p) : HeightOneSpectrum (𝓞 K) where
  asIdeal := Ideal.span {p}
  isPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  ne_bot := mt Ideal.span_singleton_eq_bot.mp hp.ne_zero

noncomputable def placeMap {p : 𝓞 K} (hp : Prime p) :
    𝓞 K →+* (placeOf hp).adicCompletion K :=
  (FinitePlace.embedding (placeOf hp)).comp (algebraMap (𝓞 K) K)

theorem place_le {p : 𝓞 K} (hp : Prime p) (x : 𝓞 K) : ‖placeMap hp x‖ ≤ 1 :=
  FinitePlace.norm_le_one K (placeOf hp) x

theorem place_eq {p : 𝓞 K} (hp : Prime p) (x : 𝓞 K) :
    ‖placeMap hp x‖ = 1 ↔ ¬ p ∣ x := by
  rw [placeMap, RingHom.comp_apply, FinitePlace.norm_eq_one_iff_notMem]
  exact not_congr (Ideal.mem_span_singleton (x := x) (y := p))

theorem place_even {p x : 𝓞 K} (hp : Prime p) (hx : x ≠ 0)
    (h : ∃ b : (placeOf hp).adicCompletion K, ‖placeMap hp x‖ = ‖b‖ ^ 2) :
    Even (multiplicity p x) := by
  obtain ⟨b, hb⟩ := h
  rw [placeMap, RingHom.comp_apply, FinitePlace.norm_embedding_int, FinitePlace.norm_def,
    ← NNReal.coe_pow, NNReal.coe_inj, ← map_pow] at hb
  have hv := (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal (placeOf hp))).injective hb
  have he : emultiplicity (placeOf hp).asIdeal (Ideal.span {x}) = emultiplicity p x := by
    refine ENat.eq_of_forall_natCast_le_iff fun n ↦ ?_
    rw [← pow_dvd_iff_le_emultiplicity, ← pow_dvd_iff_le_emultiplicity, Ideal.dvd_span_singleton]
    change x ∈ (Ideal.span {p}) ^ n ↔ p ^ n ∣ x
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hm : multiplicity (placeOf hp).asIdeal (Ideal.span {x}) = multiplicity p x := by
    unfold multiplicity
    rw [he]
  rw [(placeOf hp).intValuation_eq_exp_neg_multiplicity hx, hm] at hv
  have hl := congrArg WithZero.log hv
  rw [WithZero.log_exp, WithZero.log_pow, two_nsmul] at hl
  rw [Nat.even_iff]
  omega

end MagicHourglass
namespace MagicHourglass

open Polynomial
open scoped NumberField WithZero

theorem even_good {K : Type} [Field K] [NumberField K] (p t : 𝓞 K) (hp : Prime p)
    (P F : ℤ[X]) (hP : P.IsPrimitive) (ht : aeval t F = 0)
    (hd : ¬ p ∣ aeval t F.derivative) (hn : aeval t P ≠ 0)
    (h : ∀ (L : Type) [Field L] [CharZero L] (x : L), aeval x P = 0 →
      ∃ y : L, aeval x F = y^2) :
    Even (multiplicity p (aeval t P)) := by
  let I : Ideal ℤ := Ideal.comap (algebraMap ℤ (𝓞 K)) (placeOf hp).asIdeal
  have hc : ∃ n, P.coeff n ∉ I := by
    by_contra hnone
    have hu : IsUnit (Submodule.IsPrincipal.generator I) := by
      refine hP _ ((C_dvd_iff_dvd_coeff _ P).mpr fun n => ?_)
      apply (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp
      by_contra hmem
      exact hnone ⟨n, hmem⟩
    have hI : I ≠ ⊤ :=
      Ideal.comap_ne_top (algebraMap ℤ (𝓞 K)) (placeOf hp).isPrime.ne_top
    exact hI (I.eq_top_of_isUnit_mem (Submodule.IsPrincipal.generator_mem I) hu)
  obtain ⟨n, hn'⟩ := hc
  letI : NontriviallyNormedField ((placeOf hp).adicCompletion K) :=
    Valued.toNontriviallyNormedField ((placeOf hp).adicCompletion K) ℤᵐ⁰
  letI : IsUltrametricDist ((placeOf hp).adicCompletion K) :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (Valued.isNonarchimedean_norm ((placeOf hp).adicCompletion K) ℤᵐ⁰)
  apply place_even hp hn
  rw [← eval_map_algebraMap P t]
  refine good_norm (placeMap hp) (place_le hp) (P.map (algebraMap ℤ (𝓞 K)))
    (F.map (algebraMap ℤ (𝓞 K))) t ?_ ?_ ?_ ?_
  · rwa [eval_map_algebraMap]
  · rw [derivative_map, eval_map_algebraMap, place_eq]
    exact hd
  · refine ⟨n, ?_⟩
    rw [coeff_map, place_eq]
    change P.coeff n ∉ Ideal.comap (algebraMap ℤ (𝓞 K)) (Ideal.span {p}) at hn'
    rwa [Ideal.mem_comap, Ideal.mem_span_singleton] at hn'
  · intro L _ _ _ x hx
    let j := algebraMap ((placeOf hp).adicCompletion K) L
    let e : K →+* L := j.comp (NumberField.FinitePlace.embedding (placeOf hp))
    letI : CharZero L := charZero_of_injective_ringHom e.injective
    have he : (j.comp (placeMap hp)).comp (algebraMap ℤ (𝓞 K)) = algebraMap ℤ L :=
      Subsingleton.elim _ _
    rw [eval₂_map, he] at hx ⊢
    exact h L x hx

end MagicHourglass

namespace MagicHourglass

open Polynomial

theorem norm_res {K : Type} [Field K] [NumberField K] (B : PowerBasis ℚ K) (P : ℚ[X]) :
    Algebra.norm ℚ (aeval B.gen P) =
      resultant (minpoly ℚ B.gen) P (minpoly ℚ B.gen).natDegree P.natDegree := by
  classical
  let E := AlgebraicClosure ℚ
  have hres := resultant_eq_prod_eval ((minpoly ℚ B.gen).map (algebraMap ℚ E))
    (P.map (algebraMap ℚ E)) P.natDegree natDegree_map_le (IsAlgClosed.splits _)
  rw [natDegree_map, resultant_map_map, leadingCoeff_map,
    (minpoly.monic B.isIntegral_gen).leadingCoeff, map_one, one_pow, one_mul] at hres
  apply (algebraMap ℚ E).injective
  rw [Algebra.norm_eq_prod_embeddings ℚ E, hres]
  trans ∏ x : { x : E // x ∈ (minpoly ℚ B.gen).aroots E },
    (P.map (algebraMap ℚ E)).eval x.val
  · refine Fintype.prod_equiv B.liftEquiv' _ _ ?_
    intro σ
    rw [PowerBasis.liftEquiv'_apply_coe, eval_map_algebraMap, aeval_algHom_apply]
  · rw [Finset.prod_mem_multiset _ _ (P.map (algebraMap ℚ E)).eval,
      Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr]
    · exact nodup_roots (.map (Algebra.IsSeparable.isSeparable ℚ B.gen))
    · intro x
      rfl

end MagicHourglass

namespace MagicHourglass

open Polynomial

theorem res_square (F C' : ℚ[X]) (hd : F.natDegree = 8)
    (h : ∀ (L : Type) [Field L] [CharZero L] (x : L),
      aeval x C' = 0 → ∃ y : L, aeval x F = y ^ 2) :
    ∃ y : ℚ, resultant F C' F.natDegree C'.natDegree = y ^ 2 := by
  revert h
  induction C' using WfDvdMonoid.induction_on_irreducible with
  | zero =>
    intro _
    exact ⟨0, by simp [hd]⟩
  | unit u hu =>
    intro _
    refine ⟨u.coeff 0 ^ 4, ?_⟩
    rw [natDegree_eq_zero_of_isUnit hu, resultant_zero_right_deg, hd, ← pow_mul]
  | mul Q P hQ hP ih =>
    intro h
    obtain ⟨w, hw⟩ := ih fun L _ _ x hx => h L x (by rw [map_mul, hx, mul_zero])
    have aux (K : Type) [Field K] [NumberField K] [A : Algebra ℚ K]
        (B : PowerBasis ℚ K) (hx : aeval B.gen P = 0) :
        ∃ z : ℚ, resultant (minpoly ℚ B.gen) F (minpoly ℚ B.gen).natDegree F.natDegree =
          z ^ 2 := by
      have e : A = DivisionRing.toRatAlgebra (R := K) := Subsingleton.elim _ _
      subst A
      obtain ⟨y, hy⟩ := h K B.gen (by rw [map_mul, hx, zero_mul])
      refine ⟨Algebra.norm ℚ y, ?_⟩
      rw [← norm_res B F, hy, map_pow]
    letI : Fact (Irreducible P) := ⟨hP⟩
    obtain ⟨z, hz⟩ := aux (AdjoinRoot P) (AdjoinRoot.powerBasis hP.ne_zero)
      (by rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
    rw [AdjoinRoot.minpoly_powerBasis_gen, natDegree_mul_leadingCoeff_inv P hP.ne_zero,
      mul_comm P (C _), resultant_C_mul_left, hd] at hz
    have hp : resultant F P F.natDegree P.natDegree = (P.leadingCoeff ^ 4 * z) ^ 2 := by
      rw [resultant_comm, hd, pow_mul, show (-1 : ℚ) ^ 8 = 1 by norm_num, one_pow,
        one_mul, mul_pow, ← pow_mul, show 4 * 2 = 8 by rfl, ← hz, ← mul_assoc,
        ← mul_pow, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hP.ne_zero), one_pow, one_mul]
    refine ⟨(P.leadingCoeff ^ 4 * z) * w, ?_⟩
    rw [natDegree_mul hP.ne_zero hQ, resultant_mul_right F P Q _ le_rfl, hp, hw,
      mul_pow _ w]

end MagicHourglass

namespace MagicHourglass

variable {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

theorem square_class {x r : R} (hx : x ≠ 0) (hr : Prime r ∨ r = 1)
    (h : ∀ p : R, Prime p → ¬ p ∣ r → Even (multiplicity p x)) :
    ∃ (u : Rˣ) (y : R), x = (u : R) * y ^ 2 ∨ x = r * ((u : R) * y ^ 2) := by
  revert hx h
  have wf : WellFounded (DvdNotUnit : R → R → Prop) := wellFounded_dvdNotUnit
  induction x using wf.induction with | _ x ih
  intro hx h
  by_cases hu : IsUnit x
  · obtain ⟨u, rfl⟩ := hu
    exact ⟨u, 1, Or.inl (by simp)⟩
  obtain ⟨p, hi, hpx⟩ := WfDvdMonoid.exists_irreducible_factor hu hx
  have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hi
  by_cases hpr : p ∣ r
  · have hr' : Prime r := hr.resolve_right fun he =>
      hp.not_isUnit (isUnit_iff_dvd_one.mpr (he ▸ hpr))
    obtain ⟨a, rfl⟩ := (hp.associated_of_dvd hr' hpr).symm.dvd.trans hpx
    have ha := right_ne_zero_of_mul hx
    have he : ∀ q : R, Prime q → ¬ q ∣ r → Even (multiplicity q a) := by
      intro q hq hqr
      have ht := h q hq hqr
      rwa [multiplicity_mul hq (.of_prime_left hq hx), multiplicity_eq_zero.mpr hqr,
        zero_add] at ht
    obtain ⟨u, y, hy | hy⟩ := ih a ⟨ha, r, hr'.not_isUnit, mul_comm _ _⟩ ha he
    · exact ⟨u, y, Or.inr (congrArg (r * ·) hy)⟩
    · refine ⟨u, r * y, Or.inl ?_⟩
      rw [hy, mul_pow, pow_two r]
      ac_rfl
  · have hd : p ^ 2 ∣ x := by
      apply pow_dvd_of_le_multiplicity
      have hpos := multiplicity_pos_of_dvd hpx
      obtain ⟨k, hk⟩ := h p hp hpr
      omega
    obtain ⟨a, rfl⟩ := hd
    have ha := right_ne_zero_of_mul hx
    have hn : ¬ IsUnit (p ^ 2) := by
      rw [pow_two]
      exact fun hu' => hp.not_isUnit (isUnit_of_dvd_unit (dvd_mul_right p p) hu')
    have he : ∀ q : R, Prime q → ¬ q ∣ r → Even (multiplicity q a) := by
      intro q hq hqr
      have ht := h q hq hqr
      rw [multiplicity_mul hq (.of_prime_left hq hx), Nat.even_add] at ht
      apply ht.mp
      rw [FiniteMultiplicity.multiplicity_pow hq (.of_prime_left hq hp.ne_zero), two_mul]
      exact ⟨_, rfl⟩
    obtain ⟨u, y, hy | hy⟩ := ih a ⟨ha, p ^ 2, hn, mul_comm _ _⟩ ha he
    · refine ⟨u, p * y, Or.inl ?_⟩
      rw [hy, mul_pow]
      ac_rfl
    · refine ⟨u, p * y, Or.inr ?_⟩
      rw [hy, mul_pow]
      ac_rfl

end MagicHourglass

namespace MagicHourglass

open scoped NumberField

theorem pid_square {K : Type} [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]
    {n : ℕ} (hn : Module.finrank ℚ K = n) {p : 𝓞 K} (hp : Prime p)
    (h2 : p ^ n ∣ (2 : 𝓞 K))
    (hh : ∀ j : ℕ, j < n → ∃ u : (𝓞 K)ˣ, Exact p (2*j+1) ((u : 𝓞 K)-1))
    (x r : 𝓞 K) (hr : Prime r ∨ r = 1) (hx : (4 : 𝓞 K) ∣ x-1)
    (he : ∀ q : 𝓞 K, Prime q → ¬ q ∣ r → Even (multiplicity q x)) :
    (∃ y : 𝓞 K, x = y^2) ∨ ∃ z : ℕ,
      (Algebra.norm ℤ x).natAbs = (Algebra.norm ℤ r).natAbs * z^2 ∧
      (Algebra.norm ℤ x).natAbs ≠ 0 ∧ r ≠ 1 := by
  by_cases h0 : x = 0
  · exact Or.inl ⟨0, by simp [h0]⟩
  obtain ⟨u, y, hy⟩ := square_class h0 hr he
  have hfinish (e : x = (u : 𝓞 K) * y^2) : ∃ w : 𝓞 K, x = w^2 := by
    rw [e] at hx
    obtain ⟨v, hv⟩ := unit_finish hn hp h2 hh u y hx
    exact ⟨v * y, by rw [e, hv, mul_pow]⟩
  rcases hy with e | e
  · exact Or.inl (hfinish e)
  by_cases h1 : r = 1
  · exact Or.inl (hfinish (by simpa only [h1, one_mul] using e))
  refine Or.inr ⟨(Algebra.norm ℤ y).natAbs, ?_,
    Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr h0), h1⟩
  rw [e, map_mul, map_mul, map_pow, Int.natAbs_mul, Int.natAbs_mul,
    Int.natAbs_of_isUnit (u.isUnit.map (Algebra.norm ℤ)), one_mul, Int.natAbs_pow]

theorem norm_prime_obstruction {a b : ℤ} {p z w : ℕ} {t : ℚ} (hp : p.Prime)
    (ha : a.natAbs = p * z^2) (hb : b.natAbs = w^2)
    (ha0 : a.natAbs ≠ 0) (hb0 : b.natAbs ≠ 0) (h : (a : ℚ) * b = t^2) : False := by
  have e : a.natAbs * b.natAbs = p * (z * w)^2 := by
    rw [ha, hb, mul_pow, mul_assoc]
  have hn : z * w ≠ 0 := by
    intro hzw
    exact mul_ne_zero ha0 hb0 (by rw [e, hzw]; simp)
  have he : (p : ℚ) * (↑(z * w) : ℚ)^2 = |t|^2 := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← e, ← Int.natAbs_mul,
      Nat.cast_natAbs, Int.cast_abs, Int.cast_mul, h, abs_pow]
  apply (Nat.prime_iff.mp hp).not_isSquare
  apply Rat.isSquare_natCast_iff.mp
  rw [isSquare_iff_exists_sq]
  refine ⟨|t| / (↑(z * w) : ℚ), ?_⟩
  have hnq : (↑(z * w) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [div_pow, eq_div_iff (pow_ne_zero 2 hnq)]
  exact he

end MagicHourglass
namespace MagicHourglass
open Polynomial NumberField
open scoped NumberField

noncomputable def gZ : ℤ[X] := X^6 - 6*X^5 + 3*X^4 + 16*X^3 - 9*X^2 - 10*X + 1
noncomputable def fZ : ℤ[X] := pol2 * gZ
noncomputable def o6 : 𝓞 K6 := -a6^5 - 4*a6^4 + 11*a6^2 + 4*a6 - 1
noncomputable def r6 : 𝓞 K6 := 3*a6^5 + 11*a6^4 - 3*a6^3 - 31*a6^2 - 8*a6 + 5
lemma coe_o6 : algebraMap (𝓞 K6) K6 o6 = -t6^5 - 4*t6^4 + 11*t6^2 + 4*t6 - 1 := by
  unfold o6
  simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,map_one,map_neg]
  rfl

lemma min_o6 : minpoly ℚ (algebraMap (𝓞 K6) K6 o6) = gZ.map (algebraMap ℤ ℚ) := by
  rw [coe_o6,norm6_theta.1]
  simp only [gZ,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,
    Polynomial.map_X,Polynomial.map_ofNat,Polynomial.map_one]

def RootSquare (P : ℤ[X]) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (x : L), aeval x P = 0 → ∃ y : L, aeval x fZ = y^2
end MagicHourglass
namespace MagicHourglass
open Polynomial NumberField Ideal
open scoped NumberField

lemma oe6 : a6^6+4*a6^5-12*a6^3-6*a6^2+4*a6+2=0 := by
  apply RingOfIntegers.ext
  simp only [map_add,map_mul,map_sub,map_pow,map_ofNat,map_zero]
  exact teq6
lemma oe2 : a2^2-2=0 := by
  apply RingOfIntegers.ext
  simp only [map_sub,map_pow,map_ofNat,map_zero]
  exact teq2

lemma ram_prime {K : Type} [Field K] [NumberField K] {x : 𝓞 K} {z : ℤ}
    (hz : z.natAbs.Prime) (h : Algebra.norm ℚ (algebraMap (𝓞 K) K x) = (z:ℚ)) :
    Prime x := by
  have he : Algebra.norm ℤ x = z := Int.cast_injective (α := ℚ)
    ((Algebra.coe_norm_int x).trans h)
  have hn : x ≠ 0 := Algebra.norm_ne_zero_iff.mp (show Algebra.norm ℤ x ≠ 0 from
    (by rw [he]; exact Int.natAbs_ne_zero.mp hz.ne_zero))
  apply (Ideal.span_singleton_prime hn).mp
  apply Ideal.isPrime_of_irreducible_absNorm
  rw [Ideal.absNorm_span_singleton,he]
  exact (Nat.irreducible_iff_nat_prime _).mpr hz

lemma pa6 : Prime a6 := ram_prime (z := 2) (by decide) (by norm_num; exact norm6_two.2)
lemma pa2 : Prime a2 := by
  apply ram_prime (z := -2) (by decide)
  have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb2
  rw [gen2,qmin2,← pb2.finrank,dim2,coeff_zero_eq_eval_zero] at h
  norm_num [rat2,pol2] at h ⊢
  exact h
lemma nr6 : Algebra.norm ℤ r6 = -2521 := by
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int]
  change Algebra.norm ℚ (algebraMap (𝓞 K6) K6 r6) = _
  unfold r6
  simp only [map_pow,map_add,map_sub,map_mul,map_ofNat]
  norm_num
  exact norm6_bad.2
lemma pr6 : Prime r6 := by
  apply ram_prime (z := -2521) (by norm_num)
  rw [←nr6,Algebra.coe_norm_int]
lemma ram2 : Associated (a2^2) 2 := by rw [sub_eq_zero.mp oe2]
lemma ram6 : Associated (a6^6) 2 := by
  apply associated_of_dvd_dvd
  · exact ⟨76*a6^5+267*a6^4-134*a6^3-863*a6^2-38*a6+365,by
      linear_combination (-76*a6^5 + 37*a6^4 - 14*a6^3 + 7*a6^2 - 2*a6 + 1)*oe6⟩
  · exact ⟨-2*a6^5+6*a6^3+3*a6^2-2*a6-1,by linear_combination oe6⟩

set_option maxHeartbeats 3500000 in
lemma vanish6 : aeval o6 fZ = 0 := by
  simp [-mul_eq_zero,fZ,pol2,gZ,derivative_mul,derivative_sub,derivative_add,derivative_X_pow,map_ofNat,o6,r6]
  <;> linear_combination (a6^34 + 28*a6^33 + 336*a6^32 + 2164*a6^31 + 7110*a6^30 + 2650*a6^29 - 72134*a6^28 - 255168*a6^27 - 124746*a6^26 + 1368636*a6^25 + 3378847*a6^24 - 550130*a6^23 - 14163546*a6^22 - 16921474*a6^21 + 20820400*a6^20 + 63207976*a6^19 + 15758071*a6^18 - 97897450*a6^17 - 96882104*a6^16 + 54381092*a6^15 + 130539660*a6^14 + 27472040*a6^13 - 69882509*a6^12 - 43585046*a6^11 + 8731081*a6^10 + 13122366*a6^9 + 969864*a6^8 - 1598748*a6^7 - 271157*a6^6 + 80968*a6^5 + 18798*a6^4 - 1212*a6^3 - 434*a6^2 - 4*a6 + 2)*oe6

set_option maxHeartbeats 3500000 in
lemma deriv6 : aeval o6 fZ.derivative ∣ a6^19*r6 := by
  refine ⟨3140743*a6^5 + 3847409*a6^4 - 10655543*a6^3 - 8139545*a6^2 + 3713571*a6 + 2266147,?_⟩
  simp [-mul_eq_zero,fZ,pol2,gZ,derivative_mul,derivative_sub,derivative_add,derivative_X_pow,map_ofNat,o6,r6]
  <;> linear_combination (25125944*a6^34 + 633801928*a6^33 + 6683684744*a6^32 + 35804066624*a6^31 + 78672215840*a6^30 - 158750606642*a6^29 - 1412906421766*a6^28 - 2601523092454*a6^27 + 4150537767042*a6^26 + 24288238344182*a6^25 + 21033460109708*a6^24 - 73667427720728*a6^23 - 175273336535780*a6^22 + 26581130413870*a6^21 + 495690748398134*a6^20 + 395812663588134*a6^19 - 627387087309705*a6^18 - 1103446119126401*a6^17 + 120122049657293*a6^16 + 1313018916805367*a6^15 + 593400526559708*a6^14 - 693423390329959*a6^13 - 647390249259868*a6^12 + 76147605593136*a6^11 + 247650120467490*a6^10 + 41184801299414*a6^9 - 40764260283826*a6^8 - 12046370102936*a6^7 + 3045907991788*a6^6 + 1171530789262*a6^5 - 92375514342*a6^4 - 44401091624*a6^3 + 559902264*a6^2 + 507616928*a6)*oe6

set_option maxHeartbeats 3500000 in
lemma vanish2 : aeval a2 fZ = 0 := by
  simp [-mul_eq_zero,fZ,pol2,gZ,derivative_mul,derivative_sub,derivative_add,derivative_X_pow,map_ofNat]
  <;> linear_combination (a2^6 - 6*a2^5 + 3*a2^4 + 16*a2^3 - 9*a2^2 - 10*a2 + 1)*oe2

set_option maxHeartbeats 3500000 in
lemma deriv2 : aeval a2 fZ.derivative ∣ a2^3 := by
  refine ⟨2*a2 + 3,?_⟩
  simp [-mul_eq_zero,fZ,pol2,gZ,derivative_mul,derivative_sub,derivative_add,derivative_X_pow,map_ofNat]
  <;> linear_combination (-16*a2^6 + 60*a2^5 + 82*a2^4 - 178*a2^3 - 136*a2^2 + 77*a2 + 30)*oe2
end MagicHourglass
namespace MagicHourglass
open Polynomial NumberField
open scoped NumberField

set_option maxHeartbeats 2500000 in
lemma theta_basis : ∃ B : PowerBasis ℚ K6, B.gen = algebraMap (𝓞 K6) K6 o6 := by
  have ha : Algebra.adjoin ℚ ({algebraMap (𝓞 K6) K6 o6} : Set K6) = ⊤ := by
    apply PowerBasis.adjoin_eq_top_of_gen_mem_adjoin (B := pb6)
    rw [Algebra.adjoin_singleton_eq_range_aeval, gen6, coe_o6]
    refine ⟨C (1/4 : ℚ) * (X^5 - 5*X^4 - 2*X^3 + 16*X^2 - 3*X - 11), ?_⟩
    change aeval (-t6^5 - 4*t6^4 + 11*t6^2 + 4*t6 - 1) (C (1/4 : ℚ) * (X^5 - 5*X^4 - 2*X^3 + 16*X^2 - 3*X - 11)) = t6
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat, map_one, map_neg,
      aeval_C, map_div₀]
    linear_combination ((-t6^19 - 16*t6^18 - 96*t6^17 - 213*t6^16 + 274*t6^15 +
      2226*t6^14 + 2660*t6^13 - 5374*t6^12 - 14904*t6^11 - 1188*t6^10 +
      26784*t6^9 + 19084*t6^8 - 16309*t6^7 - 20048*t6^6 - 488*t6^5 +
      3773*t6^4 + 302*t6^3 - 150*t6^2 - 38*t6 + 2)/4)*teq6
  have hi := Algebra.IsIntegral.isIntegral (R := ℚ) (algebraMap (𝓞 K6) K6 o6)
  exact ⟨PowerBasis.ofAdjoinEqTop hi ha, PowerBasis.ofAdjoinEqTop_gen hi ha⟩

set_option maxHeartbeats 1500000 in
theorem prod_square (P : ℤ[X]) (hs : RootSquare P) :
    ∃ y : ℚ, ((Algebra.norm ℤ (aeval o6 P) : ℤ) : ℚ) *
      ((Algebra.norm ℤ (aeval a2 P) : ℤ) : ℚ) = y^2 := by
  obtain ⟨B, hB⟩ := theta_basis
  have hm := natDegree_mul (minpoly.monic pb2.isIntegral_gen).ne_zero
    (minpoly.monic B.isIntegral_gen).ne_zero
  have hd : (minpoly ℚ pb2.gen * minpoly ℚ B.gen).natDegree = 8 := by
    rw [hm, pb2.natDegree_minpoly, B.natDegree_minpoly, ← pb2.finrank, ← B.finrank,
      dim2, dim6]
  have hf : minpoly ℚ pb2.gen * minpoly ℚ B.gen = fZ.map (algebraMap ℤ ℚ) := by
    rw [gen2, qmin2, hB, min_o6, rat2, fZ, Polynomial.map_mul]
  obtain ⟨y, hy⟩ := res_square _ (P.map (algebraMap ℤ ℚ)) hd (by
    intro L _ _ x hx
    rw [aeval_map_algebraMap] at hx
    rw [hf, aeval_map_algebraMap]
    exact hs L x hx)
  rw [hm, resultant_mul_left _ _ _ _ le_rfl] at hy
  have aux {K : Type} [Field K] [NumberField K] (b : PowerBasis ℚ K)
      (x : 𝓞 K) (hx : b.gen = algebraMap (𝓞 K) K x) :
      ((Algebra.norm ℤ (aeval x P) : ℤ) : ℚ) =
        resultant (minpoly ℚ b.gen) (P.map (algebraMap ℤ ℚ))
          (minpoly ℚ b.gen).natDegree (P.map (algebraMap ℤ ℚ)).natDegree := by
    refine (Algebra.coe_norm_int (aeval x P)).trans ?_
    change Algebra.norm ℚ (algebraMap (𝓞 K) K (aeval x P)) = _
    rw [← norm_res b, aeval_map_algebraMap, hx, aeval_algebraMap_apply]
  refine ⟨y, ?_⟩
  rw [aux B o6 hB, aux pb2 a2 rfl, mul_comm]
  exact hy

end MagicHourglass
namespace MagicHourglass
open Polynomial NumberField
open scoped NumberField

lemma not_zero_four {K : Type} [Field K] [NumberField K]
    {p x : 𝓞 K} (hp : Prime p) (hp2 : p ∣ 2) (h : (4:𝓞 K) ∣ x-1) : ¬ p ∣ x := by
  intro hd
  have h' := (hp2.trans (show (2:𝓞 K) ∣ 4 from ⟨2,by norm_num⟩)).trans h
  exact hp.not_unit (isUnit_iff_dvd_one.mpr ((dvd_sub_right hd).mp h'))

lemma even_else {K : Type} [Field K] [NumberField K] {p : 𝓞 K}
    (hp : Prime p) (hp2 : p ∣ (2:𝓞 K)) (t r : 𝓞 K) (n : ℕ)
    (ht : aeval t fZ = 0) (hd : aeval t fZ.derivative ∣ p^n*r)
    (P : ℤ[X]) (hP : P.IsPrimitive) (hh : (4:𝓞 K) ∣ aeval t P - 1) (hs : RootSquare P)
    (q : 𝓞 K) (hq : Prime q) (hr : ¬ q ∣ r) :
    Even (multiplicity q (aeval t P)) := by
  have h0 := not_zero_four hp hp2 hh
  by_cases h : q ∣ p
  · have h' : ¬ q ∣ aeval t P := fun hq' => h0 (((hq.irreducible.associated_of_dvd hp.irreducible h).dvd_iff_dvd_left).mp hq')
    rw [multiplicity_eq_zero.mpr h']
    exact ⟨0,rfl⟩
  apply even_good q t hq P fZ hP ht _ (fun e => h0 (e ▸ dvd_zero p)) hs
  intro h'
  exact h (hq.dvd_of_dvd_pow ((hq.dvd_or_dvd (h'.trans hd)).resolve_right hr))

theorem both_square (P : ℤ[X]) (hP : P.IsPrimitive) (hh : (4:ℤ[X]) ∣ P-1)
    (hs : RootSquare P) :
    (∃ x : 𝓞 K6, aeval o6 P = x^2) ∧ (∃ x : 𝓞 K2, aeval a2 P = x^2) := by
  letI : IsPrincipalIdealRing (𝓞 K6) := principal6
  letI : IsPrincipalIdealRing (𝓞 K2) := principal2
  have h6 : (4:𝓞 K6) ∣ aeval o6 P - 1 := by
    simpa only [map_ofNat,map_sub,map_one] using _root_.map_dvd (aeval o6) hh
  have h2 : (4:𝓞 K2) ∣ aeval a2 P - 1 := by
    simpa only [map_ofNat,map_sub,map_one] using _root_.map_dvd (aeval a2) hh
  have h26 := (dvd_pow_self a6 (by decide : 6 ≠ 0)).trans ram6.dvd
  have h22 := (dvd_pow_self a2 (by decide : 2 ≠ 0)).trans ram2.dvd
  have hL := pid_square dim2 pa2 ram2.dvd (hits2 pa2 oe2) _ 1 (.inr rfl) h2
    (even_else pa2 h22 a2 1 3 vanish2 (by rw [mul_one];exact deriv2) P hP h2 hs)
  rcases hL with ⟨y,hy⟩ | ⟨_,_,_,hbad⟩
  · refine ⟨?_,y,hy⟩
    rcases pid_square dim6 pa6 ram6.dvd (hits6 pa6 oe6) _ r6 (.inl pr6) h6
        (even_else pa6 h26 o6 r6 19 vanish6 deriv6 P hP h6 hs) with h|⟨z,hz,h0,_⟩
    · exact h
    obtain ⟨w,hw⟩ := prod_square P hs
    rw [nr6,show (-2521:ℤ).natAbs = 2521 by rfl] at hz
    have hL0 : aeval a2 P ≠ 0 := by
      intro he
      exact not_zero_four pa2 h22 h2 (by rw [he];exact dvd_zero _)
    exact False.elim (norm_prime_obstruction (by norm_num : Nat.Prime 2521) hz
      (show (Algebra.norm ℤ (aeval a2 P)).natAbs = (Algebra.norm ℤ y).natAbs^2 by
        rw [hy,map_pow,Int.natAbs_pow]) h0
      (Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hL0)) hw)
  · exact (hbad rfl).elim

end MagicHourglass

namespace MagicHourglass

variable {R : Type} [CommRing R] [IsDomain R] {p : R}

theorem pick_sign (hp : Prime p) {n : ℕ} (hn : 0 < n)
    (h2 : Associated (p ^ n) (2 : R)) {y z : R} (hz : ¬ p ∣ z) (k : ℕ)
    (h : (2 : R) ^ (k + 2) ∣ y ^ 2 - z ^ 2) :
    ∃ w : R, w ^ 2 = y ^ 2 ∧ (2 : R) ^ (k + 1) ∣ w - z := by
  clear hn
  let t := n * (k + 1)
  have ht : Associated (p ^ t) ((2 : R) ^ (k + 1)) := by
    unfold t
    rw [pow_mul]
    exact h2.pow_pow
  have prod : p ^ n * p ^ t ∣ (y - z) * (y + z) := by
    rw [show (y - z) * (y + z) = y ^ 2 - z ^ 2 by ring]
    apply (h2.mul_mul ht).dvd.trans
    rwa [pow_succ' (2 : R) (k + 1)] at h
  have strip (m : ℕ) (a b : R) (ha : ¬ p ^ (m + 1) ∣ a)
      (hab : p ^ m * p ^ t ∣ a * b) : p ^ t ∣ b := by
    induction m generalizing a with
    | zero =>
      rw [pow_zero, one_mul] at hab
      exact hp.pow_dvd_of_dvd_mul_left t (by simpa using ha) hab
    | succ m ih =>
      by_cases hd : p ∣ a
      · obtain ⟨c, rfl⟩ := hd
        apply ih c
        · intro hc
          apply ha
          rw [pow_succ']
          exact mul_dvd_mul_left p hc
        · rw [pow_succ' p m, mul_assoc, mul_assoc, mul_dvd_mul_iff_left hp.ne_zero] at hab
          exact hab
      · exact hp.pow_dvd_of_dvd_mul_left t hd ((dvd_mul_left _ _).trans hab)
  by_cases hs : p ^ (n + 1) ∣ y + z
  · have hm : ¬ p ^ (n + 1) ∣ y - z := by
      intro hd
      have diff := dvd_sub hs hd
      rw [show y + z - (y - z) = 2 * z by ring, pow_succ] at diff
      apply hz
      exact (mul_dvd_mul_iff_left (pow_ne_zero n hp.ne_zero)).mp
        (diff.trans (mul_dvd_mul_right h2.dvd' z))
    refine ⟨-y, neg_sq y, ?_⟩
    rw [show -y - z = -(y + z) by ring, dvd_neg]
    exact ht.dvd'.trans (strip n _ _ hm prod)
  · refine ⟨y, rfl, ht.dvd'.trans (strip n _ _ hs ?_)⟩
    rwa [mul_comm (y + z)]

theorem sq_residue (hp : Prime p) {n : ℕ} (hn : 0 < n)
    (h2 : Associated (p ^ n) (2 : R)) (hr : ∀ x : R, p ∣ x ∨ p ∣ x - 1)
    {y : R} (h : (4 : R) ∣ y ^ 2 - 1) : (4 : R) * p ∣ y ^ 2 - 1 := by
  obtain ⟨w, hw, hd⟩ := pick_sign hp hn h2 (y := y) (z := 1) hp.not_dvd_one 0
    (by rwa [one_pow, show (2 : R) ^ (0 + 2 : ℕ) = 4 by norm_num])
  change (2 : R) ^ 1 ∣ w - 1 at hd
  rw [pow_one] at hd
  obtain ⟨x, hx⟩ := hd
  have hx' : p ∣ x * (x + 1) := by
    rcases hr (x + 1) with h₁ | h₁
    · exact dvd_mul_of_dvd_right h₁ x
    · rw [add_sub_cancel_right] at h₁
      exact dvd_mul_of_dvd_left h₁ _
  rw [← hw, sub_eq_iff_eq_add.mp hx,
    show (2 * x + 1) ^ 2 - 1 = 4 * (x * (x + 1)) by ring]
  exact mul_dvd_mul_left _ hx'

end MagicHourglass
namespace MagicHourglass

open Polynomial

theorem adjust_m {m : D} (hm : (8 : D) ∣ m - 1) (k : ℕ) :
    ∃ s : ℤ, Odd s ∧ (2 : D)^(k+2) ∣ m * (s : D)^2 - 1 := by
  induction k with
  | zero =>
    obtain ⟨b, hb⟩ := hm
    refine ⟨1, odd_one, 2*b, ?_⟩
    rw [Int.cast_one, one_pow, mul_one, hb]
    norm_num <;> ring
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨1, odd_one, ?_⟩
      rw [Int.cast_one, one_pow, mul_one, show (2 : D)^(Nat.succ 0 + 2) = 8 by norm_num]
      exact hm
    | succ n =>
      obtain ⟨s, hs, a, ha⟩ := ih
      change m * (s : D)^2 - 1 = 2^(n+3) * a at ha
      change ∃ t : ℤ, Odd t ∧ (2 : D)^(n+4) ∣ m * (t : D)^2 - 1
      rw [pow_add] at ha
      rcases dichotomy a with ⟨u, hu⟩ | ⟨u, hu⟩
      · refine ⟨s, hs, u, ?_⟩
        rw [ha, hu, pow_add]
        ring
      · have ho : Odd (1 + (2 : ℤ)^(n+2)) := by
          refine ⟨2 * 2^n, ?_⟩
          rw [pow_add]
          ring
        have he : m * (s : D)^2 - 1 = 8 * 2^n * (2*u+1) := by
          rw [ha, show a = 2*u+1 by linear_combination hu]
          ring
        refine ⟨s * (1 + 2^(n+2)), hs.mul ho,
          u + 1 + 2^n + 4 * 2^n * (2*u+1) * (1 + 2 * 2^n), ?_⟩
        push_cast
        rw [pow_add (2 : D) n 4, pow_add (2 : D) n 2]
        linear_combination (1 + 4 * (2 : D)^n)^2 * he

theorem reflect_pow_two (P : ℤ[X]) (k : ℕ)
    (h : (2 : D[X])^k ∣ P.map (algebraMap ℤ D)) : (2 : ℤ[X])^k ∣ P := by
  rw [← C_ofNat, ← C_pow, C_dvd_iff_dvd_coeff] at h ⊢
  intro i
  have hi := h i
  rw [coeff_map] at hi
  change (2 : D)^k ∣ (P.coeff i : D) at hi
  obtain ⟨x, hx⟩ := hi
  obtain ⟨a, d, hd, he⟩ := present x
  have hz : (P.coeff i : D) * d = 2^k * (a : D) := by rw [hx, mul_assoc, he]
  have hi' : P.coeff i * d = 2^k * a := by exact_mod_cast hz
  have hc : IsCoprime (2 : ℤ) d := by
    obtain ⟨b, hb⟩ := hd
    exact ⟨-b, 1, by rw [hb]; ring⟩
  exact (hc.pow_left (m := k)).dvd_of_dvd_mul_right ⟨a, hi'⟩

end MagicHourglass

namespace MagicHourglass

theorem contract {R : Type} [CommRing R] (B : Subring R) (z : R) (c : R)
    (hc : c ∈ B) (hb : 2*z + c*(2*z)^2 ∈ B)
    (h : ∃ n : ℕ, ∀ i : ℕ, (2:R)^n * z^i ∈ B) : 2*z ∈ B := by
  obtain ⟨n, hn⟩ := h
  -- C 中的元素在乘法下保持 P。
  let P (w : R) := ∀ i : ℕ, (2:R)^n * z^i * w ∈ B
  let C (y : R) := ∀ w : R, P w → P (w * y)
  have ofB {y : R} (hy : y ∈ B) : C y := by
    intro w hw i
    rw [← mul_assoc]
    exact B.mul_mem (hw i) hy
  have hz : C z := by
    intro w hw i
    rw [mul_comm w z, ← mul_assoc, mul_assoc ((2:R)^n), ← pow_succ]
    exact hw (i + 1)
  have cmul {u v : R} (hu : C u) (hv : C v) : C (u * v) := by
    intro w hw
    rw [← mul_assoc]
    exact hv _ (hu w hw)
  have csub {u v : R} (hu : C u) (hv : C v) : C (u - v) := by
    intro w hw i
    rw [mul_sub, mul_sub]
    exact B.sub_mem (hu w hw i) (hv w hw i)
  have htwo : (2:R) ∈ B := by
    rw [← one_add_one_eq_two]
    exact B.add_mem B.one_mem B.one_mem
  -- 将误差写成 2^(j+1) * y，每轮迭代多得到一个因子 2。
  have approx (j : ℕ) : ∃ y : R, C y ∧ 2*z - 2^(j+1)*y ∈ B := by
    induction j with
    | zero =>
      exact ⟨z, hz, by simpa using B.zero_mem⟩
    | succ j ih =>
      obtain ⟨y, hy, hx⟩ := ih
      refine ⟨c*y*(2^j*y - 2*z), cmul (cmul (ofB hc) hy)
        (csub (cmul (ofB (B.pow_mem htwo j)) hy) (cmul (ofB htwo) hz)), ?_⟩
      rw [show 2*z - 2^(j.succ+1)*(c*y*(2^j*y - 2*z)) =
          (2*z + c*(2*z)^2) - c*(2*z - 2^(j+1)*y)^2 by
        rw [pow_succ (2:R) j.succ, pow_succ (2:R) j]
        ring]
      exact B.sub_mem hb (B.mul_mem hc (B.pow_mem hx 2))
  obtain ⟨y, hy, hx⟩ := approx n
  have hP : P 1 := by
    intro i
    simpa using hn i
  have hy' : (2:R)^n*y ∈ B := by simpa using hy 1 hP 0
  have he : (2:R)^(n+1)*y ∈ B := by
    rw [pow_succ', mul_assoc]
    exact B.mul_mem htwo hy'
  simpa using B.add_mem hx he

end MagicHourglass
namespace MagicHourglass
open Polynomial

noncomputable def cubic (k : ℕ) (a b c : D) : D[X] :=
  X^3 + C (2^(k+1):D) * (C a * X^2 + C b * X + C c)

noncomputable def linearTail (a b c : D) : D[X] := C a * X + C b * X^2 + C c * X^3

noncomputable def raw (e : D) (k : ℕ) (a b c : D) : D[X] :=
  let l := 1 - 2*C e*X
  l^4 + C (2^(k+2):D) * (C a * X*l^3 + 2*C b * X^2*l^2 + 4*C c * X^3*l)

noncomputable def denomZ (d : ℤ) : ℤ[X] := 3 - 2*C d*X

end MagicHourglass
namespace MagicHourglass

open Polynomial

variable {R : Type} [CommRing R] [Algebra ℚ R]

private lemma clear_raise (B : Subring R) (hB : ∀ d : D, algebraMap ℚ R (d : ℚ) ∈ B)
    {x : R} {m n : ℕ} (h : m ≤ n) (hx : (2 : R)^m * x ∈ B) :
    (2 : R)^n * x ∈ B := by
  have ht : (2 : R) ∈ B := by
    rw [← map_ofNat (algebraMap ℚ R) 2]
    exact hB 2
  rw [← Nat.sub_add_cancel h, pow_add, mul_assoc]
  exact B.mul_mem (B.pow_mem ht _) hx

theorem bound_pow (B : Subring R) (hB : ∀ d : D, algebraMap ℚ R (d : ℚ) ∈ B)
    (hd : ∀ x : R, ∃ q : ℕ, (2 : R)^q * x ∈ B) (z : R) (hz : IsIntegral ℤ z) :
    ∃ n : ℕ, ∀ i : ℕ, (2 : R)^n * z^i ∈ B := by
  obtain ⟨s, hs⟩ := hz.fg_adjoin_singleton
  choose q hq using hd
  refine ⟨s.sup q, fun i => ?_⟩
  have hi : z^i ∈ Submodule.span ℤ (s : Set R) := by
    rw [hs]
    exact (Algebra.adjoin ℤ {z}).pow_mem (Algebra.subset_adjoin rfl) i
  refine Submodule.span_induction (p := fun x _ => (2 : R)^(s.sup q) * x ∈ B)
    ?_ ?_ ?_ ?_ hi
  · intro x hx
    change x ∈ s at hx
    exact clear_raise B hB (Finset.le_sup (f := q) hx) (hq x)
  · rw [mul_zero]
    exact B.zero_mem
  · intro x y _ _ hx hy
    rw [mul_add]
    exact B.add_mem hx hy
  · intro a x _ hx
    rw [mul_smul_comm]
    exact B.zsmul_mem hx a

private lemma clear_rat (a : ℚ) : ∃ k : ℕ, (2 : ℚ)^k * a ∈ atTwo := by
  obtain ⟨k, m, hm, hd⟩ := Nat.exists_eq_two_pow_mul_odd a.den_ne_zero
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp (int_unit (z := (m : ℤ)) (by exact_mod_cast hm))
  have hu' : (m : ℚ) * (u : ℚ) = 1 := by
    rw [← Int.cast_natCast]
    exact congrArg (fun d : D => (d : ℚ)) hu
  refine ⟨k, ?_⟩
  have he : (2 : ℚ)^k * a = (a.num : ℚ) * (u : ℚ) := by
    rw [← Rat.den_mul_eq_num a, hd, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc
      _ = (2 : ℚ)^k * a * (m * (u : ℚ)) := by rw [hu', mul_one]
      _ = _ := by ring
  rw [he]
  exact atTwo.mul_mem (intCast_mem atTwo a.num) u.property

theorem clear_range (B : Subring R) (hB : ∀ d : D, algebraMap ℚ R (d : ℚ) ∈ B)
    (v : R) (hv : v ∈ B) (hs : Function.Surjective (aeval v : ℚ[X] →ₐ[ℚ] R)) (x : R) :
    ∃ q : ℕ, (2 : R)^q * x ∈ B := by
  obtain ⟨p, rfl⟩ := hs x
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨m, hm⟩ := hp
    obtain ⟨n, hn⟩ := hr
    refine ⟨max m n, ?_⟩
    rw [map_add, mul_add]
    exact B.add_mem (clear_raise B hB (le_max_left m n) hm)
      (clear_raise B hB (le_max_right m n) hn)
  | monomial i a =>
    obtain ⟨k, hk⟩ := clear_rat a
    refine ⟨k, ?_⟩
    rw [aeval_monomial, ← mul_assoc]
    have ha : algebraMap ℚ R ((2 : ℚ)^k * a) ∈ B := hB ⟨_, hk⟩
    rw [map_mul, map_pow, map_ofNat] at ha
    exact B.mul_mem ha (B.pow_mem hv i)

end MagicHourglass
namespace MagicHourglass

open Polynomial

variable {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R] [FiniteDimensional ℚ R]

theorem pair_kernel (v : R) (hs : Function.Surjective (aeval v : ℚ[X] →ₐ[ℚ] R))
    (hd : Module.finrank ℚ R = 8) (J : D[X]) (hm : J.Monic) (hj : J.natDegree = 8)
    (hv : J.eval₂ ((algebraMap ℚ R).comp atTwo.subtype) v = 0)
    (P : D[X]) (hp : P.eval₂ ((algebraMap ℚ R).comp atTwo.subtype) v = 0) : J ∣ P := by
  have htop : Algebra.adjoin ℚ {v} = ⊤ := by
    rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top]
    exact hs
  have hJ : aeval v (J.map atTwo.subtype) = 0 := by
    rw [aeval_def, eval₂_map, hv]
  have hi : IsIntegral ℚ v := ⟨J.map atTwo.subtype, hm.map _, hJ⟩
  have hdeg : (minpoly ℚ v).natDegree = 8 := by
    simpa only [PowerBasis.ofAdjoinEqTop_dim] using
      (PowerBasis.ofAdjoinEqTop hi htop).finrank.symm.trans hd
  have heq : J.map atTwo.subtype = minpoly ℚ v := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) (hm.map _)
      (minpoly.dvd ℚ v hJ) ?_
    exact le_of_eq ((hm.natDegree_map atTwo.subtype).trans (hj.trans hdeg.symm))
  apply (Polynomial.map_dvd_map atTwo.subtype atTwo.subtype_injective hm).mp
  rw [heq]
  apply minpoly.dvd ℚ v
  rw [aeval_def, eval₂_map, hp]

end MagicHourglass

namespace MagicHourglass

open Polynomial

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]

theorem pair_surj (B : PowerBasis ℚ K) (B' : PowerBasis ℚ L)
    (hne : Module.finrank ℚ K ≠ Module.finrank ℚ L) (v : K × L) (e : ℚ)
    (h : v = (2 : K × L) * (B.gen, B'.gen) * (1 + algebraMap ℚ (K × L) e * v)) :
    Function.Surjective (aeval v : ℚ[X] →ₐ[ℚ] K × L) := by
  have component : ∀ {F : Type} [Field F] [NumberField F] (P : PowerBasis ℚ F) (x : F),
      x = 2 * P.gen * (1 + algebraMap ℚ F e * x) →
      Function.Surjective (aeval x : ℚ[X] →ₐ[ℚ] F) ∧
        Module.finrank ℚ F = (minpoly ℚ x).natDegree := by
    intro F _ _ P x hx
    have hd : 1 + algebraMap ℚ F e * x ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hx
      simp [hx] at hz
    have hg : P.gen = x / (2 * (1 + algebraMap ℚ F e * x)) := by
      apply (eq_div_iff (mul_ne_zero two_ne_zero hd)).mpr
      rw [← mul_assoc, mul_comm P.gen, ← hx]
    have ht : Algebra.adjoin ℚ ({x} : Set F) = ⊤ := by
      apply PowerBasis.adjoin_eq_top_of_gen_mem_adjoin (B := P)
      have hm := Algebra.self_mem_adjoin_singleton ℚ x
      rw [hg, div_eq_mul_inv]
      refine mul_mem hm ((Algebra.IsIntegral.isIntegral (R := ℚ) _).inv_mem ?_)
      rw [← one_add_one_eq_two]
      exact mul_mem (add_mem (one_mem _) (one_mem _))
        (add_mem (one_mem _) (mul_mem (Subalgebra.algebraMap_mem _ e) hm))
    constructor
    · rwa [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top] at ht
    · have hi : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
      rw [(PowerBasis.ofAdjoinEqTop hi ht).finrank, PowerBasis.ofAdjoinEqTop_dim]
  rw [← one_add_one_eq_two] at h
  obtain ⟨s₁, d₁⟩ := component B v.1 (by
    rw [← one_add_one_eq_two]
    exact congrArg Prod.fst h)
  obtain ⟨s₂, d₂⟩ := component B' v.2 (by
    rw [← one_add_one_eq_two]
    exact congrArg Prod.snd h)
  have i₁ : Irreducible (minpoly ℚ v.1) :=
    minpoly.irreducible (Algebra.IsIntegral.isIntegral _)
  have i₂ : Irreducible (minpoly ℚ v.2) :=
    minpoly.irreducible (Algebra.IsIntegral.isIntegral _)
  have hc : IsCoprime (minpoly ℚ v.1) (minpoly ℚ v.2) := by
    refine (i₁.isCoprime_or_dvd _).resolve_right fun hd => hne ?_
    rw [d₁, d₂]
    exact le_antisymm (natDegree_le_of_dvd hd i₂.ne_zero)
      (natDegree_le_of_dvd (i₁.dvd_symm i₂ hd) i₁.ne_zero)
  obtain ⟨a, b, hab⟩ := hc
  have h₁ := congrArg (aeval v.1 : ℚ[X] →ₐ[ℚ] K) hab
  have h₂ := congrArg (aeval v.2 : ℚ[X] →ₐ[ℚ] L) hab
  simp only [map_add, map_mul, minpoly.aeval, mul_zero, zero_add, add_zero, map_one] at h₁ h₂
  rintro ⟨y, z⟩
  obtain ⟨p, hp⟩ := s₁ y
  obtain ⟨q, hq⟩ := s₂ z
  refine ⟨p * (b * minpoly ℚ v.2) + q * (a * minpoly ℚ v.1), ?_⟩
  rw [aeval_prod_apply]
  simp only [map_add, map_mul, minpoly.aeval, h₁, h₂, hp, hq, mul_zero, mul_one,
    zero_add, add_zero]

end MagicHourglass
namespace MagicHourglass
open Polynomial
lemma cubic_shape {G A Z : D[X]} {k : ℕ} (h : Stage G A Z (k+1)) :
    ∃ a b c : D, IsUnit a ∧ A = cubic k a b c := by
  have hc (i : ℕ) (hi : i < 3) : (2:D)^(k+1) ∣ A.coeff i := by
    have hd : C ((2:D)^(k+1)) ∣ A-X^3 := by rw [map_pow,map_ofNat]; exact h.small
    have he := (C_dvd_iff_dvd_coeff _ _).mp hd i
    rw [coeff_sub,coeff_X_pow,if_neg (by omega),sub_zero] at he
    exact he
  obtain ⟨a,ha⟩ := hc 2 (by decide)
  obtain ⟨b,hb⟩ := hc 1 (by decide)
  obtain ⟨c,hc'⟩ := hc 0 (by decide)
  refine ⟨a,b,c,?_,?_⟩
  · rcases dichotomy a with h2 | h2
    · exact (h.exactVal (show (2:D)^(k+1+1) ∣ A.coeff 2 from
        (by rw [ha,pow_succ]; exact mul_dvd_mul_left _ h2))).elim
    · exact of_mod_two h2
  · have hm : A.coeff 3 = 1 := h.deg ▸ h.mon.coeff_natDegree
    conv_lhs => rw [A.as_sum_range_C_mul_X_pow,h.deg]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,ha,hb,hc',hm,cubic,map_mul,map_one]
    ring

lemma raw_cong (e a b c : D) (k : ℕ) :
    (8:D[X]) ∣ raw e k a b c - (1 + 4 * (C (2^k*a) * X)) := by
  let v := C e * X
  let l := 1 - 2*v
  refine ⟨-v+3*v^2-4*v^3+2*v^4 + 2^k * (C a * X * (-3*v+6*v^2-4*v^3)
    + C b*X^2*l^2+2*C c*X^3*l),?_⟩
  unfold raw l v
  rw [map_mul,map_pow,map_pow,map_ofNat,pow_add]
  ring

lemma raw_prim (e a b c : D) (k : ℕ) :
    ∃ (P : ℤ[X]) (m : D), P.IsPrimitive ∧ IsUnit m ∧ (4:D) ∣ m-1 ∧
      (4:ℤ[X]) ∣ P-1 ∧ P.map (algebraMap ℤ D) = C m * raw e k a b c := by
  apply make_primitive
  · rw [coeff_zero_eq_eval_zero]
    simp [raw]
  · obtain ⟨p,hp⟩ := raw_cong e a b c k
    exact ⟨2*p + C (2^k*a)*X, by linear_combination hp⟩

lemma bit (a : D) : ∃ i : ℤ, (i = 0 ∨ i = 1) ∧ (2:D) ∣ a - i := by
  rcases dichotomy a with h|h
  · exact ⟨0,.inl rfl,by simpa using h⟩
  · exact ⟨1,.inr rfl,by simpa using h⟩

lemma raw_bit {P : ℤ[X]} {e a b c m z : D} {k : ℕ}
    (hP : P.map (algebraMap ℤ D) = C m * raw e k a b c)
    (hz : m-1 = 4*z) (i j : ℤ) (hi : (2:D) ∣ z-i) (hj : (2:D) ∣ 2^k*a-j) :
    (8:ℤ[X]) ∣ P-(1+4*(C i+C j*X)) := by
  rw [show (8:ℤ[X]) = 2^3 by norm_num]
  apply reflect_pow_two
  obtain ⟨p,hp⟩ := raw_cong e a b c k
  obtain ⟨u,hu⟩ := hi
  obtain ⟨v,hv⟩ := hj
  have he : m = 1 + 4*z := by linear_combination hz
  have h1 : C z = C (i:D) + 2*C u := by rw [sub_eq_iff_eq_add.mp hu, map_add,map_mul,map_ofNat,add_comm]
  have h2 : C (2^k*a) = C (j:D) + 2*C v := by rw [sub_eq_iff_eq_add.mp hv,map_add,map_mul,map_ofNat,add_comm]
  refine ⟨C m*p+C u+C v*X+2*C z*C (2^k*a)*X,?_⟩
  rw [Polynomial.map_sub,hP]
  simp only [Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one,
    Polynomial.map_ofNat,Polynomial.map_X,map_C,algebraMap_int_eq,Int.coe_castRingHom,hP]
  rw [sub_eq_iff_eq_add.mp hp,he,map_add,map_mul,map_one,map_ofNat,h2,h1]
  ring
end MagicHourglass
namespace MagicHourglass
open Polynomial

private lemma rawroot_factor {L : Type} [Field L] (i : D →+* L)
    (e a b c : D) (k : ℕ) (x t : L) (ht : 1 - 2*i e*x = 2*x*t) :
    (raw e k a b c).eval₂ i x = (2*x)^4 * (t * (cubic k a b c).eval₂ i t) := by
  simp only [raw, cubic, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X,
    eval₂_C, eval₂_one, eval₂_ofNat, map_pow, map_ofNat, ht]
  rw [pow_succ (2 : L) (k+1)]
  ring

private lemma rawroot_reverse {L : Type} [Field L] [CharZero L] (x : L) (hx : x ≠ 0) :
    (x⁻¹)^8 * aeval x fZ = 1 + 4*quartAux (1/(2*x)) := by
  simp only [fZ, pol2, gZ, map_mul, map_add, map_sub, map_pow, map_ofNat,
    map_one, aeval_X, quartAux]
  field_simp
  ring

theorem raw_root {e u a b c m : D} {k : ℕ} {Z : D[X]} {P : ℤ[X]}
    (he : centre (e:ℚ)) (hu : (1+4*quartAux e)*u = 1)
    (ha : Stage (model e u) (cubic k a b c) Z (k+1)) (hm : IsUnit m)
    (hP : P.map (algebraMap ℤ D) = C m * raw e k a b c) : RootSquare P := by
  intro L _ _ x hx
  let i : D →+* L := (algebraMap ℚ L).comp atTwo.subtype
  have hi : i.comp (algebraMap ℤ D) = algebraMap ℤ L := Subsingleton.elim _ _
  have hr : (raw e k a b c).eval₂ i x = 0 := by
    have hp : (P.map (algebraMap ℤ D)).eval₂ i x = 0 := by
      rw [eval₂_map, hi, ← aeval_def]
      exact hx
    rw [hP, eval₂_mul, eval₂_C] at hp
    exact (mul_eq_zero.mp hp).resolve_left (hm.map i).ne_zero
  have hx0 : x ≠ 0 := by
    intro h
    simp [h, raw, eval₂_pow] at hr
  have hd : 2*x ≠ 0 := mul_ne_zero (by norm_num) hx0
  let t := 1/(2*x) - i e
  have ht : 1 - 2*i e*x = 2*x*t := by
    unfold t
    rw [mul_sub, mul_div_cancel₀ _ hd]
    ring
  rw [rawroot_factor i e a b c k x t ht] at hr
  have hc := (mul_eq_zero.mp hr).resolve_left (pow_ne_zero 4 hd)
  have hz := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero i t ha.root (by
    rw [eval₂_mul, eval₂_pow, eval₂_X, pow_succ, mul_assoc, hc, mul_zero])
  have hq : (model e u).eval₂ i t = i u * (quartAux (1/(2*x)) - quartAux (i e)) := by
    have ht' : t + i e = 1/(2*x) := sub_add_cancel _ _
    simp only [model, quartAux, eval₂_mul, eval₂_sub, eval₂_add, eval₂_pow,
      eval₂_neg, eval₂_C, eval₂_X, eval₂_ofNat, map_sub, map_add, map_mul,
      map_neg, map_pow, map_ofNat, ht']
  rw [eval₂_sub, eval₂_add, eval₂_pow, hq] at hz
  have hu' : (1+4*quartAux (i e))*i u = 1 := by
    simpa only [quartAux, map_mul, map_sub, map_add, map_neg, map_pow, map_ofNat,
      map_one] using congrArg i hu
  obtain ⟨w, hw⟩ : ∃ w : L, 1+4*quartAux (i e) = w^2 := by
    change ∃ w : L, 1+4*quartAux (algebraMap ℚ L (e:ℚ)) = w^2
    rcases he with he|he
    · exact ⟨1, by rw [he, map_zero]; norm_num [quartAux]⟩
    · exact ⟨7/81, by rw [he, map_div₀, map_one, map_ofNat]; norm_num [quartAux]⟩
  refine ⟨x^4 * (w * (1+2*Z.eval₂ i t)), ?_⟩
  rw [mul_pow, ← pow_mul, show (4:ℕ)*2 = 8 by decide, mul_pow w, ← hw]
  apply mul_left_cancel₀ (pow_ne_zero 8 (inv_ne_zero hx0))
  rw [rawroot_reverse x hx0, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hx0, one_pow, one_mul]
  linear_combination -4*(1+4*quartAux (i e))*hz - 4*(quartAux (1/(2*x))-quartAux (i e))*hu'

end MagicHourglass
namespace MagicHourglass
open Polynomial NumberField
open scoped NumberField

lemma residue_two {K : Type} [Field K] [NumberField K] {p : 𝓞 K}
    (hp : Prime p) (h : (Algebra.norm ℤ p).natAbs = 2) (x : 𝓞 K) :
    p ∣ x ∨ p ∣ x-1 := by
  let I := Ideal.span ({p} : Set (𝓞 K))
  have hI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hcard : Nat.card (𝓞 K ⧸ I) = 2 := by
    change Ideal.absNorm I = 2
    rw [Ideal.absNorm_span_singleton,h]
  obtain ⟨a,_,ha⟩ := (Nat.card_eq_two_iff' (0 : 𝓞 K ⧸ I)).mp hcard
  rw [← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton,
    ← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_one]
  by_cases h : Ideal.Quotient.mk I x = 0
  · exact Or.inl h
  exact Or.inr (sub_eq_zero.mpr ((ha _ h).trans (ha 1 one_ne_zero).symm))

lemma res_bit {K : Type} [Field K] [NumberField K] {p : 𝓞 K} {n : ℕ}
    (hp : Prime p) (hn : 0 < n) (h2 : Associated (p^n) (2:𝓞 K))
    (h : (Algebra.norm ℤ p).natAbs = 2) (P : ℤ[X]) (i j : ℤ)
    (hP : (8:ℤ[X]) ∣ P-(1+4*(C i+C j*X))) (t : 𝓞 K) (hs : ∃ x, aeval t P = x^2) :
    p ∣ (i:𝓞 K) + (j:𝓞 K)*t := by
  obtain ⟨x,hx⟩ := hs
  have he : (8:𝓞 K) ∣ x^2-(1+4*((i:𝓞 K)+(j:𝓞 K)*t)) := by
    simpa only [map_ofNat,map_sub,map_add,map_mul,map_one,aeval_X,aeval_C,hx,algebraMap_int_eq,Int.coe_castRingHom] using
      _root_.map_dvd (aeval t) hP
  obtain ⟨z,hz⟩ := he
  have h4 : (4:𝓞 K) ∣ x^2-1 := ⟨2*z+(i+j*t),by linear_combination hz⟩
  have hp2 := (dvd_pow_self p hn.ne').trans h2.dvd
  obtain ⟨w,hw⟩ := sq_residue hp hn h2 (residue_two hp h) h4
  obtain ⟨u,hu⟩ := hp2
  refine ⟨w-u*z, ?_⟩
  apply mul_left_cancel₀ (show (4:𝓞 K) ≠ 0 by norm_num)
  linear_combination hw - hz - 4*z*hu

lemma force_level {P : ℤ[X]} {e a b c m : D} {k : ℕ}
    (ha : IsUnit a) (hP : P.map (algebraMap ℤ D) = C m * raw e k a b c)
    (hm : (4:D) ∣ m-1)
    (hs : (∃ x : 𝓞 K6, aeval o6 P = x^2) ∧ (∃ x : 𝓞 K2, aeval a2 P = x^2)) :
    0 < k ∧ (8:D) ∣ m-1 := by
  obtain ⟨z,hz⟩ := hm
  obtain ⟨i,hi,hi'⟩ := bit z
  obtain ⟨j,hj,hj'⟩ := bit (2^k*a)
  have hbit := raw_bit hP hz i j hi' hj'
  have n2 : (Algebra.norm ℤ a2).natAbs = 2 := by
    suffices Algebra.norm ℤ a2 = -2 by rw [this];rfl
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_norm_int]
    have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb2
    rw [gen2,qmin2,← pb2.finrank,dim2,coeff_zero_eq_eval_zero] at h
    norm_num [rat2,pol2] at h ⊢
    exact h
  have n6 : (Algebra.norm ℤ a6).natAbs = 2 := by
    suffices Algebra.norm ℤ a6 = 2 by rw [this];rfl
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_norm_int]
    norm_num
    exact norm6_two.2
  have hL := res_bit pa2 (by decide : 0 < 2) ram2 n2 P i j hbit a2 hs.2
  have hK := res_bit pa6 (by decide : 0 < 6) ram6 n6 P i j hbit o6 hs.1
  have hi0 : i = 0 := hi.resolve_right (by
    intro hi1
    rw [hi1,Int.cast_one] at hL
    exact pa2.not_dvd_one ((dvd_add_left (dvd_mul_left _ _)).mp hL))
  subst i
  have hj0 : j = 0 := hj.resolve_right (by
    intro hj1
    rw [hj1,Int.cast_zero,zero_add,Int.cast_one,one_mul] at hK
    have hv : a6 ∣ o6+1 := ⟨-a6^4-4*a6^3+11*a6+4,by unfold o6; ring⟩
    exact pa6.not_dvd_one ((dvd_add_right hK).mp hv))
  subst j
  rw [Int.cast_zero,sub_zero] at hi' hj'
  constructor
  · by_contra! hk
    rw [Nat.eq_zero_of_le_zero hk,pow_zero,one_mul] at hj'
    exact two_nonunit (isUnit_of_dvd_unit hj' ha)
  · obtain ⟨v,hv⟩ := hi'
    exact ⟨v,by rw [hz,hv];ring⟩
end MagicHourglass
namespace MagicHourglass

open Polynomial

private lemma jetroot_reflect (k : ℕ) (a b c : D) :
    reflect 6 (X^3 * cubic k a b c) = 1 + C (2^(k+1) : D) * linearTail a b c := by
  rw [show X^3 * cubic k a b c =
      X^6 + C (2^(k+1) : D) * (C a * X^5 + C b * X^4 + C c * X^3) by
        unfold cubic
        ring]
  simp only [reflect_add, reflect_C_mul, reflect_monomial]
  change X^0 + C (2^(k+1) : D) * (C a * X^1 + C b * X^2 + C c * X^3) = _
  rw [pow_zero, pow_one, linearTail]

private lemma jetroot_even {J F : D[X]} (hj : (4 : D[X]) ∣ J - X^8) (hf : J ∣ F) :
    (2 : D) ∣ F.coeff 1 := by
  obtain ⟨K,hK⟩ := hj
  obtain ⟨T,rfl⟩ := hf
  rw [sub_eq_iff_eq_add.mp hK, add_mul, mul_assoc, coeff_add, coeff_ofNat_mul,
    coeff_X_pow_mul', if_neg (by decide : ¬ (8 : ℕ) ≤ 1), add_zero]
  exact ⟨2 * (K*T).coeff 1, by ring⟩

private lemma jetroot_unit {J q Q : D[X]} {a b c m s t : D}
    (hj : (4 : D[X]) ∣ J - X^8) (ha : IsUnit a) (hm : IsUnit m)
    (hq : J ∣ q + C t * q^2 - (C s + C m * linearTail a b c))
    (hQ : J ∣ (1 + 2*C t*q)*Q + q) : IsUnit (Q.coeff 1) := by
  have hlin : (linearTail a b c).coeff 1 = a := by
    simp [linearTail, coeff_X_pow, coeff_X]
  obtain ⟨x,hx⟩ := jetroot_even hj hq
  rw [coeff_sub, coeff_add, coeff_C_mul, sq q, mul_coeff_one, coeff_add,
    coeff_C, if_neg (by decide : (1 : ℕ) ≠ 0), zero_add, coeff_C_mul, hlin] at hx
  rw [show (1 + 2*C t*q)*Q + q = Q + 2*(C t*(q*Q)) + q by ring] at hQ
  obtain ⟨y,hy⟩ := jetroot_even hj hQ
  rw [coeff_add, coeff_add, coeff_ofNat_mul, coeff_C_mul] at hy
  rcases dichotomy (Q.coeff 1) with ⟨z,hz⟩ | hu
  · apply False.elim
    apply two_nonunit
    refine isUnit_of_dvd_unit ?_ (hm.mul ha)
    refine ⟨y - x - z + t * (q.coeff 0 * q.coeff 1 - (q*Q).coeff 1), ?_⟩
    linear_combination hy - hx - hz
  · exact of_mod_two hu

theorem jet_root (G : D[X]) (hg : G.coeff 0 = 0) (hd : G.natDegree ≤ 8)
    (l : ℕ) (a b c m s : D) (ha : IsUnit a) (hm : IsUnit m)
    (hs : m - 1 = 2^(l+2)*s) (q : D[X])
    (hq : reflect 8 (1+4*G) ∣ q + C (2^l:D)*q^2 - (C s + C m * linearTail a b c)) :
    Branch G (cubic (l+1) a b c) (l+1) := by
  let J := reflect 8 (1+4*G)
  let P := 1 + C (2^(l+1) : D)*q
  let A := C m * reflect 6 (X^3 * cubic (l+1) a b c)
  obtain ⟨_,hj,hj8,hj4⟩ := j_monic G hg hd
  have ht : C (2^(l+1) : D) = 2*C (2^l : D) := by
    rw [pow_succ', map_mul, C_ofNat]
  have hsq : J ∣ P^2 - A := by
    have hu : C (2^(l+2) : D) = 4*C (2^l : D) := by
      rw [pow_succ' _ (l+1), map_mul, C_ofNat, ht]
      ring
    have he := congrArg (C : D →+* D[X]) hs
    rw [map_sub, map_one, map_mul, hu] at he
    obtain ⟨T,hT⟩ := hq
    refine ⟨4*C (2^l : D)*T, ?_⟩
    unfold P A J
    rw [jetroot_reflect, ht, hu]
    linear_combination 4*C (2^l : D)*hT - he
  have hp : (2 : D[X]) ∣ P - 1 := by
    refine ⟨C (2^l : D)*q, ?_⟩
    unfold P
    rw [ht]
    ring
  obtain ⟨V,hV⟩ := tr_inverse one_two_unit hj hp
  let Q := (-q*V) %ₘ J
  have hPQ : J ∣ P*Q + q := by
    obtain ⟨T,hT⟩ := hV
    obtain ⟨U,hU⟩ : J ∣ Q - (-q*V) := dvd_modByMonic_sub (-q*V) J
    refine ⟨P*U - q*T, ?_⟩
    change P*V - 1 = J*T at hT
    linear_combination P*hU - q*hT
  refine ⟨m,Q,hm,?_,?_,?_⟩
  · have h : Q.natDegree < J.natDegree := natDegree_modByMonic_lt (-q*V) hj
      (fun h => by change J.natDegree = 8 at hj8; rw [h,natDegree_one] at hj8; contradiction)
    change J.natDegree = 8 at hj8
    omega
  · apply jetroot_unit hj4 ha hm hq
    unfold P at hPQ
    rwa [ht] at hPQ
  · let W := 1 + C (2^(l+1) : D)*Q
    have hw : J ∣ P*W - 1 := by
      rw [show P*W - 1 = C (2^(l+1) : D)*(P*Q + q) by unfold W P; ring]
      exact dvd_mul_of_dvd_right hPQ _
    change J ∣ A*W^2 - 1
    rw [show A*W^2 - 1 = (P*W - 1)*(P*W + 1) - (P^2 - A)*W^2 by ring]
    exact dvd_sub (dvd_mul_of_dvd_left hw _) (dvd_mul_of_dvd_left hsq _)

end MagicHourglass
namespace MagicHourglass
open Polynomial

theorem j_vanish {K : Type} [Field K] [CharZero K] (i : D →+* K) (e u : D)
    (hu : (1+4*quartAux e)*u = 1) (t v : K) (ht : aeval t fZ = 0)
    (hv : v = 2*t*(1+i e*v)) : (reflect 8 (1+4*model e u)).eval₂ i v = 0 := by
  have ht0 : t ≠ 0 := by
    intro h
    simp only [fZ, pol2, gZ, map_mul, map_add, map_sub, map_pow, map_ofNat,
      map_one, aeval_X] at ht
    norm_num [h] at ht
  have hd : 2*t ≠ 0 := mul_ne_zero (by norm_num) ht0
  have hv0 : v ≠ 0 := by
    intro h
    exact hd (by simpa [h] using hv.symm)
  have hs : v⁻¹ + i e = 1/(2*t) := by
    apply (eq_div_iff hd).mpr
    apply mul_right_cancel₀ hv0
    rw [mul_right_comm, add_mul, inv_mul_cancel₀ hv0, one_mul, mul_comm]
    exact hv.symm
  have hr : 1 + 4*quartAux (1/(2*t)) = 0 := by
    rw [← rawroot_reverse t ht0, ht, mul_zero]
  have hu' : (1+4*quartAux (i e))*i u = 1 := by
    simpa only [quartAux, map_mul, map_sub, map_add, map_neg, map_pow, map_ofNat,
      map_one] using congrArg i hu
  have hq : (model e u).eval₂ i v⁻¹ = i u * (quartAux (1/(2*t)) - quartAux (i e)) := by
    simp only [model, quartAux, eval₂_mul, eval₂_sub, eval₂_add, eval₂_pow,
      eval₂_neg, eval₂_C, eval₂_X, eval₂_ofNat, map_sub, map_add, map_mul,
      map_neg, map_pow, map_ofNat, hs]
  letI : Invertible v⁻¹ := invertibleOfNonzero (inv_ne_zero hv0)
  have href := eval₂_reflect_eq_zero_iff i v⁻¹ 8 (1+4*model e u)
    (j_monic _ (model_zero e u) (model_deg e u)).1
  rw [invOf_eq_inv, inv_inv] at href
  rw [href, eval₂_add, eval₂_one, eval₂_mul, eval₂_ofNat, hq]
  linear_combination i u * hr - hu'

end MagicHourglass
namespace MagicHourglass
open Polynomial
open scoped NumberField

theorem den_power {K : Type} [Field K] [NumberField K] {p : 𝓞 K} {n : ℕ}
    (hp : Prime p) (hn : 0 < n) (h2 : Associated (p^n) (2 : 𝓞 K))
    (t : 𝓞 K) (d : ℤ) (e : D) (hd : (d : D) = 3*e) (k : ℕ) (a b c m : D)
    (hm : (2 : D)^(k+2) ∣ m-1) (P : ℤ[X])
    (hP : P.map (algebraMap ℤ D) = C m * raw e k a b c)
    (hs : ∃ x : 𝓞 K, aeval t P = x^2) :
    ∃ w : 𝓞 K, ((3-2*(d : 𝓞 K)*t)^2 + 2^(k+1)*w)^2 = 81 * aeval t P := by
  have hZ : (2 : ℤ[X])^(k+2) ∣ 81*P - (denomZ d)^4 := by
    apply reflect_pow_two
    let l : D[X] := 1 - 2*C e*X
    have hl : (denomZ d).map (algebraMap ℤ D) = 3*l := by
      simp only [denomZ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat,
        map_C, Polynomial.map_X, algebraMap_int_eq, Int.coe_castRingHom, hd, C_mul, C_ofNat, l]
      ring
    have hr : (2 : D[X])^(k+2) ∣ raw e k a b c - l^4 := by
      simp only [raw, l, C_pow, C_ofNat, add_sub_cancel_left]
      exact dvd_mul_right _ _
    have hm' : (2 : D[X])^(k+2) ∣ C m - 1 := by
      simpa only [C_pow, C_ofNat, map_sub, map_one] using _root_.map_dvd C hm
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat, hP,
      Polynomial.map_pow, hl]
    rw [show 81*(C m * raw e k a b c) - (3*l)^4 =
      81*(C m * (raw e k a b c - l^4) + (C m - 1)*l^4) by ring]
    exact dvd_mul_of_dvd_right
      (dvd_add (dvd_mul_of_dvd_right hr _) (dvd_mul_of_dvd_left hm' _)) _
  obtain ⟨x, hx⟩ := hs
  let u : 𝓞 K := 3 - 2*(d : 𝓞 K)*t
  have he : (2 : 𝓞 K)^(k+2) ∣ 81 * aeval t P - u^4 := by
    simpa only [denomZ, u, map_pow, map_sub, map_mul, map_ofNat, aeval_C, aeval_X,
      algebraMap_int_eq, Int.coe_castRingHom] using _root_.map_dvd (aeval t) hZ
  have hz : ¬ p ∣ u^2 := by
    intro h
    have hp2 := (dvd_pow_self p hn.ne').trans h2.dvd
    apply hp.not_dvd_one
    rw [show (1 : 𝓞 K) = u - 2*(1-(d : 𝓞 K)*t) by unfold u; ring]
    exact dvd_sub (hp.dvd_of_dvd_pow h) (dvd_mul_of_dvd_left hp2 _)
  have hy : (9*x)^2 = 81 * aeval t P := by rw [hx]; ring
  obtain ⟨v, hv, w, hw⟩ := pick_sign hp hn h2 (y := 9*x) hz k
    (by rw [hy, ← pow_mul]; exact he)
  refine ⟨w, ?_⟩
  have hv' : v = u^2 + 2^(k+1)*w := by rw [sub_eq_iff_eq_add.mp hw, add_comm]
  rw [hv'] at hv
  exact hv.trans hy

end MagicHourglass
namespace MagicHourglass
open Polynomial NumberField
open scoped NumberField

noncomputable def mapD (R : Type) [CommRing R] [Algebra ℚ R] : D →+* R :=
  (algebraMap ℚ R).comp atTwo.subtype

noncomputable def corr (e h : D) : D[X] := C h*(1+C e*X)^2

private lemma raw_change {K : Type} [Field K] (i : D →+* K) (e a b c : D)
    (k : ℕ) (t v : K) (hv : v = 2*t*(1+i e*v)) :
    (raw e k a b c).eval₂ i t * (1+i e*v)^4 =
      1+2^(k+1)*(linearTail a b c).eval₂ i v := by
  let l := 1-2*i e*t
  let w := 1+i e*v
  have hl : l*w = 1 := by unfold l w; linear_combination i e*hv
  have hw : 2*t*w = v := hv.symm
  simp only [raw,linearTail,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,
    eval₂_one,eval₂_ofNat,map_pow,map_ofNat]
  calc
    _ = (l*w)^4 + 2^(k+1)*(i a * (2*t*w)*(l*w)^3 + i b*(2*t*w)^2*(l*w)^2 +
        i c*(2*t*w)^3*(l*w)) := by
      unfold l w
      rw [pow_succ (2:K) (k+1)]
      ring
    _ = _ := by rw [hl,hw]; ring

private lemma corr_derivation {K : Type} [Field K] [CharZero K]
    (i : D →+* K) (e a b c m s h : D) (d : ℤ) (l : ℕ)
    (hd : (d:D) = 3*e) (hn : 9*h = 1) (hs : m-1=2^(l+2)*s)
    (t v w : K) (hv : v = 2*t*(1+i e*v))
    (hw : ((3-2*(d:K)*t)^2 + 2^(l+1+1)*w)^2 = 81*(i m*(raw e (l+1) a b c).eval₂ i t)) :
    let q := 2*(w*(corr e h).eval₂ i v)
    q+2^l*q^2 = i s + i m * (linearTail a b c).eval₂ i v := by
  have hd' : (d:K) = 3*i e := by simpa only [map_intCast,map_mul,map_ofNat] using congrArg i hd
  have hn' : 9*i h = 1 := by simpa only [map_mul,map_ofNat,map_one] using congrArg i hn
  have hs' : i m-1=2^(l+2)*i s := by simpa only [map_mul,map_sub,map_pow,map_ofNat,map_one] using congrArg i hs
  have hdv : (3-2*(d:K)*t)*(1+i e*v) = 3 := by
    rw [hd']
    linear_combination 3*i e*hv
  let r := (corr e h).eval₂ i v
  have hr : r = i h * (1+i e*v)^2 := by simp [r,corr,eval₂_pow]
  have hr1 : (3-2*(d:K)*t)^2 * r = 1 := by
    rw [hr,mul_left_comm,←mul_pow,hdv]
    linear_combination hn'
  let q := 2*(w*r)
  have ha : (1+2^(l+1)*q)^2 = i m * (1+2^(l+1+1)*(linearTail a b c).eval₂ i v) := by
    calc
      _ = (((3-2*(d:K)*t)^2 + 2^(l+1+1)*w)*r)^2 := by
        rw [add_mul,hr1]
        unfold q
        ring
      _ = i m * ((raw e (l+1) a b c).eval₂ i t * (1+i e*v)^4) := by
        rw [mul_pow,hw,hr]
        linear_combination (9*i h+1) * (i m * (raw e (l+1) a b c).eval₂ i t) * (1+i e*v)^4 * hn'
      _ = _ := by rw [raw_change i e a b c _ t v hv]
  change q+2^l*q^2 = _
  apply mul_left_cancel₀ (pow_ne_zero (l+2) (two_ne_zero : (2:K)≠0))
  linear_combination ha + hs'

theorem component {K : Type} [Field K] [NumberField K] {p : 𝓞 K} {n : ℕ}
    (hp : Prime p) (hn : 0 < n) (h2 : Associated (p^n) (2:𝓞 K))
    (t : 𝓞 K) (ht : aeval t fZ = 0) (d : ℤ) (e u a b c m s h : D) (l : ℕ)
    (hd : (d:D) = 3*e) (hu : (1+4*quartAux e)*u=1) (hnin : 9*h=1)
    (hs : m-1 = 2^(l+2)*s) (hm : (2:D)^(l+1+2) ∣ m-1) (P : ℤ[X])
    (hP : P.map (algebraMap ℤ D) = C m * raw e (l+1) a b c)
    (hsq : ∃ x : 𝓞 K, aeval t P = x^2) :
    ∃ v w : K, IsIntegral ℤ w ∧ v = 2*(t:K)*(1+mapD K e*v) ∧
      (reflect 8 (1+4*model e u)).eval₂ (mapD K) v = 0 ∧
      let q := 2*(w*(corr e h).eval₂ (mapD K) v)
      q+2^l*q^2 = mapD K s + mapD K m * (linearTail a b c).eval₂ (mapD K) v := by
  let j := algebraMap (𝓞 K) K
  let i := mapD K
  have hp2 := (dvd_pow_self p hn.ne').trans h2.dvd
  have hden : 3-2*(d:𝓞 K)*t ≠ 0 := by
    intro he
    have h3 : p ∣ 3 := (sub_eq_zero.mp he).symm ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp2 _) _
    exact hp.not_dvd_one (by simpa only [show (3:𝓞 K)-2=1 by norm_num] using dvd_sub h3 hp2)
  have hd' : (d:K) = 3*i e := by simpa only [map_intCast,map_mul,map_ofNat] using congrArg i hd
  have hne : (1-2*i e*j t) ≠ 0 := by
    have h' : j (3-2*(d:𝓞 K)*t) ≠ 0 :=
      (map_ne_zero_iff j (IsFractionRing.injective (𝓞 K) K)).mpr hden
    rw [map_sub,map_mul,map_mul,map_ofNat,map_ofNat,map_intCast,hd'] at h'
    intro he
    exact h' (by linear_combination 3*he)
  let v := 2*j t / (1-2*i e*j t)
  have hv : v = 2*j t*(1+i e*v) := by
    have hv' : v * (1-2*i e*j t) = 2*j t := div_mul_cancel₀ _ hne
    linear_combination hv'
  obtain ⟨w,hw⟩ := den_power hp hn h2 t d e hd (l+1) a b c m hm P hP hsq
  refine ⟨v,j w,?_,hv,j_vanish i e u hu (j t) v ?_ hv,?_⟩
  · exact (mem_integralClosure_iff ℤ K).mp w.property
  · rw [aeval_algebraMap_apply,ht,map_zero]
  · apply corr_derivation i e a b c m s h d l hd hnin hs (j t) v (j w) hv
    have h' := congrArg j hw
    simp only [map_pow,map_add,map_mul,map_sub,map_ofNat,map_intCast] at h'
    rw [h']
    have hi : i.comp (algebraMap ℤ D) = algebraMap ℤ K := Subsingleton.elim _ _
    have he : j (aeval t P) = (P.map (algebraMap ℤ D)).eval₂ i (j t) := by
      rw [eval₂_map,hi,←aeval_def,aeval_algebraMap_apply]
    rw [he,hP,eval₂_mul,eval₂_C]

end MagicHourglass
namespace MagicHourglass
open Polynomial
open scoped NumberField

lemma glue_root {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R] [FiniteDimensional ℚ R]
    (v w : R) (hs : Function.Surjective (aeval v : ℚ[X] →ₐ[ℚ] R))
    (hd : Module.finrank ℚ R = 8) (hw : IsIntegral ℤ w)
    (J : D[X]) (hm : J.Monic) (hj : J.natDegree = 8)
    (hv : J.eval₂ (mapD R) v = 0)
    (L H : D[X]) (l : ℕ) (he :
      let q := 2*(w*H.eval₂ (mapD R) v)
      q+2^l*q^2 = L.eval₂ (mapD R) v) :
    ∃ q : D[X], J ∣ q + C (2^l:D)*q^2 - L := by
  let f := eval₂RingHom (mapD R) v
  let B : Subring R := f.range
  have hb (p : D[X]) : f p ∈ B := ⟨p,rfl⟩
  have hb' (d : D) : algebraMap ℚ R (d:ℚ) ∈ B :=
    ⟨C d, by simp only [f,coe_eval₂RingHom,eval₂_C];rfl⟩
  have h2 : (2:R) ∈ B := by
    rw [← map_ofNat (algebraMap ℚ R) 2]
    exact hb' 2
  obtain ⟨n,hn⟩ := bound_pow B hb'
    (clear_range B hb' v ⟨X,by simp [f]⟩ hs) w hw
  have hg : ∃ n : ℕ, ∀ i : ℕ, (2:R)^n * (w*f H)^i ∈ B := by
    refine ⟨n,fun i => ?_⟩
    rw [mul_pow,← mul_assoc]
    exact B.mul_mem (hn i) (B.pow_mem (hb H) i)
  change 2*(w*f H)+2^l*(2*(w*f H))^2 = f L at he
  obtain ⟨q,hq⟩ := contract B (w*f H) (2^l) (B.pow_mem h2 l) (he.symm ▸ hb L) hg
  refine ⟨q,pair_kernel v hs hd J hm hj hv _ ?_⟩
  change f (q+C (2^l:D)*q^2-L) = 0
  have hc : f (C (2^l:D)) = 2^l := by
    simp only [f,coe_eval₂RingHom,eval₂_C,map_pow,map_ofNat]
  change f q = _ at hq
  rw [map_sub,map_add,map_mul,hc,map_pow f,hq,he,sub_self]

lemma eval_pair {A K L : Type} [CommRing A] [CommRing K] [CommRing L]
    (i : A →+* K) (j : A →+* L) (k : A →+* K × L) (hk : ∀ a, k a = (i a,j a))
    (x : K) (y : L) (P : A[X]) :
    P.eval₂ k (x,y) = (P.eval₂ i x, P.eval₂ j y) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add,hp,hq,eval₂_add,eval₂_add];rfl
  | monomial n a =>
    rw [eval₂_monomial,eval₂_monomial,eval₂_monomial,hk]
    rfl

lemma integral_pair {K L : Type} [Field K] [Field L] {x : K} {y : L}
    (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y) : IsIntegral ℤ (x,y) := by
  obtain ⟨p,hp,hx⟩ := hx
  obtain ⟨q,hq,hy⟩ := hy
  refine ⟨p*q,hp.mul hq,?_⟩
  have hi : algebraMap ℤ (K×L) = (algebraMap ℤ K).prod (algebraMap ℤ L) :=
    Subsingleton.elim _ _
  rw [hi, eval_pair (algebraMap ℤ K) (algebraMap ℤ L)
    ((algebraMap ℤ K).prod (algebraMap ℤ L)) (fun _ => rfl)]
  rw [eval₂_mul,eval₂_mul,hx,hy,zero_mul,mul_zero]
  rfl

lemma eval_duo (x : K6) (y : K2) (P : D[X]) :
    P.eval₂ (mapD (K6×K2)) (x,y) = (P.eval₂ (mapD K6) x,P.eval₂ (mapD K2) y) :=
  eval_pair _ _ _ (fun _ => rfl) x y P
end MagicHourglass
namespace MagicHourglass
open Polynomial
open scoped NumberField

private theorem assemble (e u a b c m : D) (l : ℕ) (he : centre (e:ℚ))
    (hu : (1+4*quartAux e)*u = 1) (ha : IsUnit a) (hmu : IsUnit m)
    (hm : (2:D)^(l+1+2) ∣ m-1) (P : ℤ[X])
    (hP : P.map (algebraMap ℤ D) = C m * raw e (l+1) a b c)
    (hsq : (∃ x : 𝓞 K6, aeval o6 P = x^2) ∧ (∃ x : 𝓞 K2, aeval a2 P = x^2)) :
    Branch (model e u) (cubic (l+1) a b c) (l+1) := by
  obtain ⟨d,hd⟩ : ∃ d : ℤ, (d:D) = 3*e := by
    rcases he with he|he
    · exact ⟨0,by apply Subtype.ext;push_cast;rw [he];norm_num⟩
    · exact ⟨1,by apply Subtype.ext;push_cast;rw [he];norm_num⟩
  obtain ⟨h,hn⟩ : ∃ h : D, 9*h = 1 :=
    (show IsUnit (9:D) by simpa using (int_unit (by norm_num : Odd (9:ℤ)))).exists_right_inv
  obtain ⟨s,hs⟩ := (pow_dvd_pow (2:D) (show l+2 ≤ l+1+2 by omega)).trans hm
  let G := model e u
  let J := reflect 8 (1+4*G)
  obtain ⟨x,w,hw,hx,hxJ,hqx⟩ := component pa6 (by decide : 0<6) ram6 o6 vanish6
    d e u a b c m s h l hd hu hn hs hm P hP hsq.1
  obtain ⟨y,z,hz,hy,hyJ,hqy⟩ := component pa2 (by decide : 0<2) ram2 a2 vanish2
    d e u a b c m s h l hd hu hn hs hm P hP hsq.2
  obtain ⟨B,hB⟩ := theta_basis
  have hsurj := pair_surj B pb2 (by rw [dim6,dim2];decide) (x,y) e (by
    rw [hB,gen2]
    exact Prod.ext hx hy)
  have hdim : Module.finrank ℚ (K6×K2) = 8 := by rw [Module.finrank_prod,dim6,dim2]
  obtain ⟨_,hj,hj8,_⟩ := j_monic G (model_zero e u) (model_deg e u)
  have hJ : J.eval₂ (mapD (K6×K2)) (x,y) = 0 := by
    rw [eval_duo]
    exact Prod.ext hxJ hyJ
  let L := C s + C m * linearTail a b c
  obtain ⟨q,hq⟩ := glue_root (x,y) (w,z) hsurj hdim (integral_pair hw hz)
    J hj hj8 hJ L (corr e h) l (by
      dsimp only
      rw [eval_duo,eval_duo]
      unfold L
      simp only [eval₂_add,eval₂_mul,eval₂_C]
      exact Prod.ext hqx hqy)
  exact jet_root G (model_zero e u) (model_deg e u) l a b c m s ha hmu hs q hq

theorem arithmetic_ok : Arithmetic := by
  intro e u he hu k A Z hA
  obtain ⟨a,b,c,ha,rfl⟩ := cubic_shape hA
  obtain ⟨P,m,hprim,hm,h4,h4',hP⟩ := raw_prim e a b c k
  have hsq := both_square P hprim h4' (raw_root he hu hA hm hP)
  obtain ⟨hk,h8⟩ := force_level ha hP h4 hsq
  refine ⟨hk,?_⟩
  cases k with
  | zero => exact (Nat.lt_irrefl _ hk).elim
  | succ l =>
    obtain ⟨s,hs,hs'⟩ := adjust_m h8 (l+1)
    apply assemble e u a b c (m*(s:D)^2) l he hu ha (hm.mul ((int_unit hs).pow 2)) hs'
      (C (s^2) * P)
    · rw [Polynomial.map_mul,map_C,hP]
      simp only [map_mul,map_pow]
      simp only [algebraMap_int_eq,Int.coe_castRingHom]
      ring
    · constructor
      · obtain ⟨x,hx⟩ := hsq.1
        exact ⟨s*x, by rw [map_mul,aeval_C,hx,mul_pow,map_pow];rfl⟩
      · obtain ⟨y,hy⟩ := hsq.2
        exact ⟨s*y, by rw [map_mul,aeval_C,hy,mul_pow,map_pow];rfl⟩

end MagicHourglass

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409340.main) :=
  MagicHourglass.exclude MagicHourglass.arithmetic_ok
