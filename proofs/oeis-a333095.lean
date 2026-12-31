import OMAStatements.S_oeis_a333095
/-! Multiply the periodic kernel (1−X²)/(1+X+X²) by powers of
Δ=(1+X)^p−1−X^p. The result is an antisymmetric polynomial for
positive powers. Pair its reflected coefficients before removing a
factorial. The two falling products agree to third order, and the
factorial loss is absorbed by the power of Δ. -/

open Finset hiding mk
open scoped Polynomial
namespace Ballot333095
open PowerSeries

private lemma binomial (d i : ℕ) : coeff i (((1:ℤ⟦X⟧)+X)^d) = (d.choose i : ℤ) := by
  rw [← Polynomial.coe_X, ← Polynomial.coe_one, ← Polynomial.coe_add, ← Polynomial.coe_pow,
    Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

/-- Only indices divisible by the expansion factor enter the coefficient. -/
private lemma expand_mul (F : ℤ⟦X⟧) (p M d : ℕ) (hp : p ≠ 0) :
    coeff (p*M) ((1+X^p)^d * F) =
      ∑ i ∈ range (M+1), (d.choose i:ℤ)*coeff (p*(M-i)) F := by
  let B := ((1:ℤ⟦X⟧)+X)^d
  have e : expand p hp B = (1+X^p)^d := by simp [B]
  rw [← e,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let f i := coeff i (expand p hp B) * coeff (p*M-i) F
  have inj : Set.InjOn (fun i => p*i) ↑(range (M+1)) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp) h
  trans ∑ i ∈ (range (M+1)).image (fun i => p*i), f i
  · symm
    apply sum_subset
    · exact image_subset_iff.mpr fun i h => mem_range.mpr
        (Nat.lt_succ_of_le (Nat.mul_le_mul_left p (Nat.le_of_lt_succ (mem_range.mp h))))
    intro i hi hn
    have u : ¬p ∣ i := by
      rintro ⟨j,rfl⟩
      have := Nat.le_of_mul_le_mul_left (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.pos_of_ne_zero hp)
      exact hn (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩)
    simp [f,coeff_expand_of_not_dvd p hp B u]
  rw [sum_image inj]
  exact sum_congr rfl fun i _ => by simp only [f,coeff_expand_mul,B,binomial,Nat.mul_sub]

end Ballot333095

namespace Ballot333095
open Polynomial

private noncomputable def Qnum : ℤ[X] := 1 - X ^ 2

private noncomputable def Qden : ℤ[X] := 1 + X + X ^ 2

private noncomputable def delta (p : ℕ) : ℤ[X] := (1 + X) ^ p - 1 - X ^ p

private noncomputable def err (p s : ℕ) : ℤ[X] :=
  (Qnum * delta p ^ s) /ₘ Qden

private lemma degDen : Qden.natDegree = 2 := by unfold Qden; compute_degree!
private lemma monicDen : Qden.Monic := by
  change Qden.coeff Qden.natDegree = 1
  rw [degDen]
  norm_num [Qden,coeff_add,coeff_one,coeff_X,coeff_X_pow]

private lemma degNum : Qnum.natDegree ≤ 2 := by unfold Qnum; compute_degree!

private lemma delta_coeff_zero {p : ℕ} (hp : 0 < p) : (delta p).coeff 0 = 0 := by
  have h : p ≠ 0 := by omega
  simp [delta, coeff_sub, coeff_one_add_X_pow, coeff_one, coeff_X_pow, Ne.symm h]

private lemma degDelta {p : ℕ} (hp : 0 < p) : (delta p).natDegree ≤ p-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rcases eq_or_lt_of_le (show p ≤ i by omega) with e|l
  · subst i; simp [delta,coeff_sub,coeff_one_add_X_pow,coeff_one,coeff_X_pow,hp.ne']
  simp [delta,coeff_sub,coeff_one_add_X_pow,coeff_one,coeff_X_pow,Nat.choose_eq_zero_of_lt l,
    l.ne', (hp.trans l).ne']

private lemma delta_scalar_dvd {p : ℕ} (hp : p.Prime) : C (p : ℤ) ∣ delta p := by
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  by_cases hi0 : i = 0
  · subst i
    rw [delta_coeff_zero hp.pos]
    exact dvd_zero _
  by_cases hip : i < p
  · have hij : i ≠ p := ne_of_lt hip
    have hcoeff : (delta p).coeff i = (p.choose i : ℤ) := by
      simp [delta, coeff_sub, coeff_one_add_X_pow, coeff_one, coeff_X_pow,
        hi0, hij]
    rw [hcoeff]
    exact_mod_cast hp.dvd_choose_self hi0 hip
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (degDelta hp.pos) (by omega))]
    exact dvd_zero _

private lemma delta_den_dvd {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : Qden ∣ delta p := by
  let I : Ideal ℤ[X] := Ideal.span {Qden}
  let π : ℤ[X] →+* ℤ[X] ⧸ I := Ideal.Quotient.mk I
  let x : ℤ[X] ⧸ I := π X
  have hden : π Qden = 0 := Ideal.Quotient.mk_singleton_self Qden
  have hcycl : 1 + x + x ^ 2 = 0 := by
    simpa only [Qden, map_add, map_one, map_pow, x] using hden
  have hx3 : x^3 = 1 := by linear_combination (x-1)*hcycl
  have u : x^p = x^(p%3) := by
    conv_lhs => rw [← Nat.mod_add_div p 3, pow_add, pow_mul, hx3,one_pow,mul_one]
  have hd : ¬3 ∣ p := fun h => ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)
  have v : 1+x^p+(x^p)^2=0 := by
    rw [u]
    rcases show p%3=1 ∨ p%3=2 by omega with e|e
    · rwa [e,pow_one]
    rw [e]
    linear_combination hcycl + x*hx3
  apply (Ideal.Quotient.eq_zero_iff_dvd Qden (delta p)).mp
  change π (delta p) = 0
  simp only [delta,map_sub,map_pow,map_add,map_one]
  change (1+x)^p - 1 - x^p = 0
  rw [eq_neg_of_add_eq_zero_left hcycl,(hp.odd_of_ne_two (by omega)).neg_pow (x^2),← pow_mul,
    Nat.mul_comm 2 p,pow_mul]
  linear_combination -v

private lemma den_mul_err {p s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hs : 0 < s) :
    Qden * err p s = Qnum * delta p ^ s := by
  have hd := dvd_mul_of_dvd_right ((delta_den_dvd hp hp5).trans
    (dvd_pow_self _ hs.ne')) Qnum

  have hmod := (modByMonic_eq_zero_iff_dvd monicDen).2 hd
  simpa only [err, hmod, zero_add] using modByMonic_add_div (Qnum * delta p ^ s) Qden

private lemma err_coeff_dvd {p s : ℕ} (hp : p.Prime) (_hp5 : 5 ≤ p) (_hs : 0 < s)
    (i : ℕ) : (p : ℤ) ^ s ∣ (err p s).coeff i := by
  have hC : C ((p : ℤ) ^ s) ∣ delta p ^ s := by
    simpa only [map_pow] using pow_dvd_pow_of_dvd (delta_scalar_dvd hp) s
  obtain ⟨g, hg⟩ := dvd_mul_of_dvd_right hC Qnum
  let f : ℤ →+* ZMod (p^s) := Int.castRingHom _
  have hz : f ((p:ℤ)^s) = 0 := by
    rw [← Nat.cast_pow,map_natCast,ZMod.natCast_self]
  have hm : (err p s).map f = 0 := by
    rw [err,map_divByMonic f monicDen,hg,Polynomial.map_mul,map_C,hz]
    simp
  rw [← Nat.cast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change f _ = 0
  rw [← coeff_map,hm,coeff_zero]

private lemma err_degree_le {p s : ℕ} (hp : p.Prime) :
    (err p s).natDegree ≤ (p - 1) * s := by
  rw [err, natDegree_divByMonic _ monicDen, degDen]
  have hbound := natDegree_mul_le_of_le degNum
    (natDegree_pow_le_of_le s (degDelta hp.pos))
  rw [Nat.mul_comm s (p - 1)] at hbound
  omega

private lemma err_coeff_hi {p s : ℕ} (hp : p.Prime) (_hp5 : 5 ≤ p) (_hs : 0 < s)
    (i : ℕ) (hi : (p - 1) * s < i) : (err p s).coeff i = 0 :=
  coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (err_degree_le hp) hi)

private lemma qden_reflect : reflect 2 Qden = Qden := by
  have h : reflect 2 (X:ℤ[X]) = X := by
    simpa only [revAt_le (by decide : 1 ≤ 2),show 2-1=1 by decide,pow_one] using
      (reflect_monomial (R:=ℤ) 2 1)
  rw [Qden,reflect_add,reflect_add,reflect_one,h,reflect_monomial,revAt_le le_rfl]
  simp
  ring

private lemma qnum_reflect : reflect 2 Qnum = -Qnum := by
  rw [Qnum,reflect_sub,reflect_one,reflect_monomial,revAt_le le_rfl]
  simp

private lemma delta_reflect (p : ℕ) : reflect p (delta p) = delta p := by
  ext i
  rw [coeff_reflect]
  by_cases hi : i ≤ p
  · rw [revAt_le hi]
    have h0 : p - i = 0 ↔ i = p := by omega
    have hp : p - i = p ↔ i = 0 := by omega
    simp only [delta, coeff_sub, coeff_one_add_X_pow, coeff_one, coeff_X_pow,
      Nat.choose_symm hi, h0, hp]
    ring
  · rw [revAt_eq_self_of_lt (by omega : p < i)]

private lemma delta_pow_degree {p : ℕ} (hp : 0 < p) (s : ℕ) :
    (delta p ^ s).natDegree ≤ p * s := by
  have h := natDegree_pow_le_of_le s ((degDelta hp).trans (Nat.sub_le p 1))
  simpa only [Nat.mul_comm s p] using h

private lemma delta_pow_reflect {p : ℕ} (hp : 0 < p) (s : ℕ) :
    reflect (p * s) (delta p ^ s) = delta p ^ s := by
  induction s with
  | zero => simp [Polynomial.reflect_one]
  | succ s ih =>
    rw [Nat.mul_succ, pow_succ, reflect_mul _ _ (delta_pow_degree hp s)
      ((degDelta hp).trans (Nat.sub_le p 1)), ih, delta_reflect]

private lemma err_reflect {p s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hs : 0 < s) :
    reflect (p * s) (err p s) = -err p s := by
  have hdeg := (err_degree_le (s := s) hp).trans (Nat.mul_le_mul_right s (Nat.sub_le p 1))
  apply mul_left_cancel₀ monicDen.ne_zero
  have h := congrArg (reflect (2+p*s)) (den_mul_err hp hp5 hs)
  rw [reflect_mul _ _ degDen.le hdeg,qden_reflect,
    reflect_mul _ _ degNum (delta_pow_degree hp.pos s),qnum_reflect,
    delta_pow_reflect hp.pos,neg_mul,← den_mul_err hp hp5 hs] at h
  rw [mul_neg,h]

private lemma err_coeff_anti {p s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hs : 0 < s)
    (i : ℕ) (hi : i ≤ p * s) : (err p s).coeff (p * s - i) = -(err p s).coeff i := by
  have h := congrArg (fun P : ℤ[X] => P.coeff i) (err_reflect hp hp5 hs)
  simpa only [coeff_reflect, revAt_le hi, coeff_neg] using h

private lemma degreeSplit {p : ℕ} (hp : 0 < p) (s : ℕ) :
    p * s = (p - 1) * s + s := by
  rw [Nat.sub_mul,one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hp)]

private lemma err_coeff_lo {p s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hs : 0 < s)
    (i : ℕ) (hi : i < s) : (err p s).coeff i = 0 := by
  have h := degreeSplit hp.pos s
  have hanti := err_coeff_anti hp hp5 hs i (by omega)
  rw [err_coeff_hi hp hp5 hs _ (by omega)] at hanti
  omega

end Ballot333095

namespace Ballot333095

/-- Contribution of the term of binomial degree `j + h` to the coefficient
indexed by `M - j`. Negative coefficient indices are treated as zero. -/
private def choice (B M j h : ℕ) : ℤ :=
  if j ≤ M ∧ h ≤ B * M then
    ((M + B * M).choose (j + h) : ℤ) * ((M + B * M - (j + h)).choose (M - j) : ℤ)
  else 0

private lemma choice_eq {B M j h : ℕ} (hj : j ≤ M) :
    choice B M j h =
      ((M + B * M).choose (j + h) : ℤ) * ((M + B * M - (j + h)).choose (M - j) : ℤ) := by
  by_cases hh : h ≤ B * M
  · simp [choice, hj, hh]
  · by_cases hs : j + h ≤ M + B * M
    · have hsmall : M + B * M - (j + h) < M - j := by omega
      simp [choice, hj, hh, Nat.choose_eq_zero_of_lt hsmall]
    · have hlarge : M + B * M < j + h := by omega
      simp [choice, hj, hh, Nat.choose_eq_zero_of_lt hlarge]

private lemma chooseFactorial {B M j h : ℕ}
    (hj : j ≤ M) (hh : h ≤ B * M) :
    (j + h).factorial * ((M + B * M).choose (j + h) * (M + B * M - (j + h)).choose (M - j)) =
      (M + B * M).choose M * M.descFactorial j * (B * M).descFactorial h := by
  have houter := Nat.choose_mul_factorial_mul_factorial
    (n := M + B * M) (k := j + h) (by omega)
  have hinner := Nat.choose_mul_factorial_mul_factorial
    (n := M + B * M - (j + h)) (k := M - j) (by omega)
  rw [show M + B * M - (j + h) - (M - j) = B * M - h by omega] at hinner
  have hsplit := Nat.choose_mul_factorial_mul_factorial (n := M + B * M) (k := M) (by omega)
  rw [show M + B * M - M = B * M by omega] at hsplit
  have hjfac := Nat.factorial_mul_descFactorial hj
  have hhfac := Nat.factorial_mul_descFactorial hh
  apply Nat.mul_right_cancel
    (Nat.mul_pos (Nat.factorial_pos (M - j)) (Nat.factorial_pos (B * M - h)))
  calc
    _ = ((M + B * M).choose (j + h) * (j + h).factorial) *
        ((M + B * M - (j + h)).choose (M - j) * (M - j).factorial *
          (B * M - h).factorial) := by ac_rfl
    _ = (M + B * M).factorial := by rw [hinner, houter]
    _ = (M + B * M).choose M * M.factorial * (B * M).factorial := hsplit.symm
    _ = (M + B * M).choose M * ((M - j).factorial * M.descFactorial j) *
        ((B * M - h).factorial * (B * M).descFactorial h) := by rw [hjfac, hhfac]
    _ = _ := by ac_rfl

private def fall (x : ℤ) (k : ℕ) : ℤ :=
  ∏ i ∈ range k, (x - (i : ℤ))

private lemma fall_nat (n k : ℕ) :
    fall n k = (n.descFactorial k : ℤ) := by
  by_cases hk : k ≤ n
  · simp only [fall, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine prod_congr rfl fun i hi => ?_
    rw [Nat.cast_sub (le_trans (Nat.le_of_lt (mem_range.mp hi)) hk)]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, fall]
    exact prod_eq_zero (i := n) (mem_range.mpr (by omega)) (sub_self _)

private def tailProd (x : ℤ) (k : ℕ) : ℤ :=
  ∏ i ∈ range k, (x - ((i + 1 : ℕ) : ℤ))

private lemma fall_succ (x : ℤ) (k : ℕ) :
    fall x (k + 1) = tailProd x k * x := by
  rw [fall, prod_range_succ']
  simp [tailProd]

private lemma tailProd_mod {m x : ℤ} (k : ℕ) (hx : m ∣ x) :
    tailProd x k ≡ tailProd 0 k [ZMOD m] := by
  unfold tailProd
  refine Int.ModEq.prod fun i _ => ?_
  exact hx.modEq_zero_int.sub (Int.ModEq.refl ((i + 1 : ℕ) : ℤ))

/-- Removing the two leading linear factors leaves products equal modulo `M`. -/
private lemma falling_pair_dvd {B M j h : ℕ} (hj : 0 < j) (hh : 0 < h) :
    (M : ℤ) ^ 3 ∣ fall M j * fall ((B : ℤ) * (M : ℤ)) h -
      fall M h * fall ((B : ℤ) * (M : ℤ)) j := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  have hdouble : (M : ℤ) ∣ (B : ℤ) * (M : ℤ) := dvd_mul_left _ _
  have hj' := (tailProd_mod j (dvd_refl (M : ℤ))).trans (tailProd_mod j hdouble).symm
  have hh' := (tailProd_mod h hdouble).trans (tailProd_mod h (dvd_refl (M : ℤ))).symm
  have htail := hj'.mul hh'
  obtain ⟨c, hc⟩ := htail.symm.dvd
  refine ⟨(B : ℤ) * c, ?_⟩
  simp only [fall_succ]
  linear_combination (B : ℤ) * (M : ℤ) ^ 2 * hc

private lemma factorial_choice (B M j h : ℕ) :
    ((j + h).factorial : ℤ) * choice B M j h =
      ((M + B * M).choose M : ℤ) * fall M j * fall ((B : ℤ) * (M : ℤ)) h := by
  rw [← Nat.cast_mul, fall_nat, fall_nat]
  by_cases hj : j ≤ M
  · by_cases hh : h ≤ B * M
    · simp only [choice, if_pos (And.intro hj hh)]
      exact_mod_cast chooseFactorial hj hh
    · have hzero : (B * M).descFactorial h = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [choice, hj, hh, hzero]
  · have hzero : M.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    simp [choice, hj, hzero]

private lemma factorial_val_le {p s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hs : 3 ≤ s) :
    padicValNat p s.factorial ≤ s - 3 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hv := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (n := s) (by omega)
  have hv' : 4 * padicValNat p s.factorial < s :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : 4 ≤ p - 1)) hv
  omega

/-- Antisymmetric binomial coefficient pairs gain three powers of the
divisibility in `M`, with the factorial loss absorbed by the outer power. -/
private lemma choice_dvd {p e B M j h : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hM : p ^ e ∣ M) (hj : 0 < j) (hh : 0 < h) (hsize : 3 ≤ j + h) :
    (p : ℤ) ^ (3 * (e + 1)) ∣
      (p : ℤ) ^ (j + h) * (choice B M j h - choice B M h j) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let s := j + h
  let a := choice B M j h - choice B M h j
  change (p : ℤ) ^ (3 * (e + 1)) ∣ (p : ℤ) ^ s * a
  by_cases ha : a = 0
  · simp [ha]
  have hcancel : (M : ℤ) ^ 3 ∣ (s.factorial : ℤ) * a := by
    change (M : ℤ) ^ 3 ∣ ((j + h).factorial : ℤ) *
      (choice B M j h - choice B M h j)
    rw [mul_sub, factorial_choice, add_comm j h, factorial_choice]
    rw [mul_assoc,mul_assoc _ (fall _ h),← mul_sub]

    exact dvd_mul_of_dvd_right (falling_pair_dvd (B := B) hj hh) _
  have hM' : (p : ℤ) ^ e ∣ (M : ℤ) := by exact_mod_cast hM
  have hpow : (p : ℤ) ^ (3 * e) ∣ (M : ℤ) ^ 3 := by
    rw [Nat.mul_comm 3 e, pow_mul]
    exact pow_dvd_pow_of_dvd hM' 3
  have hnat : p ^ (3 * e) ∣ s.factorial * a.natAbs := by
    simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] using
      Int.natAbs_dvd_natAbs.mpr (hpow.trans hcancel)

  have haNat : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
  have hval := (padicValNat_dvd_iff_le
    (p := p) (mul_ne_zero s.factorial_ne_zero haNat)).mp hnat
  rw [padicValNat.mul s.factorial_ne_zero haNat] at hval
  have hbound := factorial_val_le hp hp5 (s := s) hsize
  have hfinal : p ^ (3 * (e + 1)) ∣ p ^ s * a.natAbs := by
    apply (padicValNat_dvd_iff_le (p := p) (mul_ne_zero (pow_ne_zero _ hp.ne_zero) haNat)).mpr
    rw [padicValNat.mul (pow_ne_zero _ hp.ne_zero) haNat, padicValNat.prime_pow]
    have hs : 3 ≤ s := hsize
    omega
  rw [← Nat.cast_pow, Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  exact hfinal

open PowerSeries

/-- The integer coefficients of (1-X²)/(1+X+X²). -/
private noncomputable def kernelSeries : ℤ⟦X⟧ :=
  mk fun j => if j = 0 then 1 else if 3 ∣ j then 2 else -1

private lemma kernelSeries_coeff (j : ℕ) :
    kernelSeries.coeff j = if j = 0 then 1 else if 3 ∣ j then 2 else -1 :=
  coeff_mk _ _

private lemma kernelSeries_mul_den : kernelSeries * (Qden : ℤ⟦X⟧) = (Qnum : ℤ⟦X⟧) := by
  have hmul : kernelSeries * (Qden : ℤ⟦X⟧) =
      kernelSeries + kernelSeries * X ^ 1 + kernelSeries * X ^ 2 := by
    simp only [Qden, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_pow,
      Polynomial.coe_X, pow_one, mul_add, mul_one]
  rw [hmul]
  ext n
  simp only [Qnum, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
    Polynomial.coe_X, map_add, map_sub, coeff_one, coeff_X_pow,
    coeff_mul_X_pow', kernelSeries_coeff, Nat.dvd_iff_mod_eq_zero]
  split_ifs <;> omega

private lemma kernelSeries_cartier {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (j : ℕ) :
    kernelSeries.coeff (p * j) = kernelSeries.coeff j := by
  have hnot : ¬3 ∣ p := fun h => ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)
  simp [kernelSeries_coeff,hp.ne_zero,(by decide : Nat.Prime 3).dvd_mul,hnot]

private noncomputable def terms (B p M s : ℕ) : ℤ :=
  ∑ j ∈ Ioo 0 s,
    (err p s).coeff (p * j) * choice B M j (s - j)

private lemma twice_terms {B p M s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hs : 0 < s) :
    2 * terms B p M s =
      ∑ j ∈ Ioo 0 s,
        (err p s).coeff (p * j) * (choice B M j (s - j) - choice B M (s - j) j) := by
  have hreflect :
      (∑ j ∈ Ioo 0 s, (err p s).coeff (p * j) * choice B M (s - j) j) =
        -terms B p M s := by
    rw [terms, ← sum_neg_distrib]
    refine sum_nbij' (fun j => s - j) (fun j => s - j) ?_ ?_ ?_ ?_ ?_
    all_goals
      intro j hj
      have hj0 := (mem_Ioo.mp hj).1
      have hjs := (mem_Ioo.mp hj).2
    · exact mem_Ioo.mpr ⟨by omega, by omega⟩
    · exact mem_Ioo.mpr ⟨by omega, by omega⟩
    · omega
    · omega
    · have hidx : p * s - p * j = p * (s - j) := by rw [Nat.mul_sub_left_distrib]
      have hanti := err_coeff_anti hp hp5 hs (p * j)
        (Nat.mul_le_mul_left p hjs.le)
      rw [hidx] at hanti
      rw [hanti, show s - (s - j) = j by omega]
      ring
  simp_rw [mul_sub]
  rw [sum_sub_distrib, hreflect]
  change 2 * terms B p M s = terms B p M s - -terms B p M s
  ring

private lemma cancel_two {p t : ℕ} {x : ℤ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (h : (p : ℤ) ^ t ∣ 2 * x) : (p : ℤ) ^ t ∣ x := by
  have hc : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun hd => by
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have habs := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_mul] at habs
  change p ^ t ∣ 2 * x.natAbs at habs
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  exact (hc.pow_left t).dvd_of_dvd_mul_left habs

private lemma terms_dvd {B p e M s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hM : p ^ e ∣ M) (hs : 0 < s) :
    (p : ℤ) ^ (3 * (e + 1)) ∣ terms B p M s := by
  apply cancel_two hp hp5
  rw [twice_terms hp hp5 hs]
  apply dvd_sum
  intro j hj
  have hj0 := (mem_Ioo.mp hj).1
  have hjs := (mem_Ioo.mp hj).2
  by_cases hsize : 3 ≤ s
  · obtain ⟨v, hv⟩ := err_coeff_dvd hp hp5 hs (p * j)
    have hdiv := choice_dvd (B := B) hp hp5 hM hj0 (show 0 < s - j by omega)
      (show 3 ≤ j + (s - j) by omega)
    rw [show j + (s - j) = s by omega] at hdiv
    rw [hv, mul_right_comm]
    exact dvd_mul_of_dvd_left hdiv v
  · rw [show s - j = j by omega, sub_self, mul_zero]
    exact dvd_zero _

private lemma coeff_sTerm {B p M s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hs : 0 < s) :
    ((M + B * M).choose s : ℤ) *
      coeff (p * M)
        (((1 : ℤ⟦X⟧) + X ^ p) ^ (M + B * M - s) *
          (err p s : ℤ⟦X⟧)) = terms B p M s := by
  rw [expand_mul _ p M _ hp.ne_zero]
  rw [← sum_range_reflect]
  simp only [Nat.add_sub_cancel, Polynomial.coeff_coe, mul_sum,terms]
  refine sum_congr_of_eq_on_inter ?_ ?_ ?_
  · intro j hj hn
    simp only [mem_range,mem_Ioo] at hj hn
    rw [show M-(M-j) = j by omega]
    by_cases z : j=0
    · simp [z,err_coeff_lo hp hp5 hs 0 hs]
    have e := (Nat.mul_lt_mul_of_pos_right (by omega : p-1 < p) hs).trans_le
      (Nat.mul_le_mul_left p (by omega : s ≤ j))
    simp [err_coeff_hi hp hp5 hs _ e]
  · intro j _ hn
    simp [choice,show ¬j ≤ M by simp at hn; omega]
  · intro j hj hl
    have a := mem_range.mp hj
    have b := mem_Ioo.mp hl
    rw [show M-(M-j)=j by omega,choice_eq (by omega),
      show j+(s-j)=s by omega]
    ring

/-- The integral binomial expansion and reflection prove every adjacent tower congruence. -/
private lemma congruence (B : ℕ) (Q : ℤ⟦X⟧) {p e M : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hM : p ^ e ∣ M)
    (hQ : Q * (Qden : ℤ⟦X⟧) = (Qnum : ℤ⟦X⟧))
    (hCartier : ∀ j, Q.coeff (p * j) = Q.coeff j) :
    (p : ℤ) ^ (3 * (e + 1)) ∣
      coeff (p * M) (((1 : ℤ⟦X⟧) + X) ^ (p * M + B * (p * M)) * Q) -
      coeff M (((1 : ℤ⟦X⟧) + X) ^ (M + B * M) * Q) := by
  let Y : ℤ⟦X⟧ := 1 + X ^ p
  have hpow : ((1 : ℤ⟦X⟧) + X) ^ (p * M + B * (p * M)) =
      ((delta p : ℤ⟦X⟧) + Y) ^ (M + B * M) := by
    rw [show p * M + B * (p * M) = p * (M + B * M) by ring, pow_mul]
    congr 1
    simp only [delta, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
      Polynomial.coe_add, Polynomial.coe_X, Y]
    ring
  have hQden : (Qden : ℤ⟦X⟧) ≠ 0 := by
    intro he
    have hz := congrArg (coeff 0) he
    norm_num [Qden, Polynomial.coeff_add] at hz
  have hpoly (s : ℕ) (hs : 0 < s) :
      (delta p : ℤ⟦X⟧) ^ s * Q = (err p s : ℤ⟦X⟧) := by
    apply mul_right_cancel₀ hQden
    have h := congrArg (fun P : ℤ[X] => (P : ℤ⟦X⟧)) (den_mul_err hp hp5 hs)
    simp only [Polynomial.coe_mul, Polynomial.coe_pow] at h
    rw [mul_assoc, hQ]
    calc
      _ = (Qnum : ℤ⟦X⟧) * (delta p : ℤ⟦X⟧) ^ s := mul_comm _ _
      _ = (Qden : ℤ⟦X⟧) * (err p s : ℤ⟦X⟧) := h.symm
      _ = _ := mul_comm _ _
  let term : ℕ → ℤ := fun s =>
    ((M + B * M).choose s : ℤ) * coeff (p * M)
      (Y ^ (M + B * M - s) * ((delta p : ℤ⟦X⟧) ^ s * Q))
  have hsum :
      coeff (p * M) (((1 : ℤ⟦X⟧) + X) ^ (p * M + B * (p * M)) * Q) =
        ∑ s ∈ range (M + B * M + 1), term s := by
    rw [hpow, add_pow, sum_mul, map_sum]
    refine sum_congr rfl ?_
    intro s _
    rw [show (delta p : ℤ⟦X⟧) ^ s * Y ^ (M + B * M - s) *
        ((M + B * M).choose s : ℤ⟦X⟧) * Q =
        C ((M + B * M).choose s : ℤ) *
          (Y ^ (M + B * M - s) * ((delta p : ℤ⟦X⟧) ^ s * Q)) by
      rw [map_natCast]
      ring]
    exact coeff_C_mul _ _ _
  have hzero : term 0 =
      coeff M (((1 : ℤ⟦X⟧) + X) ^ (M + B * M) * Q) := by
    simp only [term, Nat.choose_zero_right, Nat.cast_one, tsub_zero, pow_zero, one_mul, Y]
    rw [expand_mul Q p M (M + B * M) hp.ne_zero]
    have hone := expand_mul Q 1 M (M + B * M) one_ne_zero
    simp only [one_mul, pow_one] at hone
    rw [hone]
    simp only [hCartier]
  rw [hsum, ← hzero]
  let R := range (M + B * M + 1)
  have h0mem : 0 ∈ R := by simp [R]
  rw [← sum_erase_add _ _ h0mem, add_sub_cancel_right]
  apply dvd_sum
  intro s hs
  have hs0 : 0 < s := Nat.pos_of_ne_zero (ne_of_mem_erase hs)
  rw [show term s = terms B p M s by
    change ((M + B * M).choose s : ℤ) * coeff (p * M)
        (Y ^ (M + B * M - s) * ((delta p : ℤ⟦X⟧) ^ s * Q)) = _
    rw [hpoly s hs0]
    exact coeff_sTerm hp hp5 hs0]
  exact terms_dvd hp hp5 hM hs0

open OMA.S_oeis_a333095

/-- The common integer coefficient in the Catalan prefix formulas. -/
private noncomputable def prefixValue (Q : ℤ⟦X⟧) (r n : ℕ) : ℤ :=
  coeff n (((1 : ℤ⟦X⟧) + X) ^ (r + 2 * n) * Q)

private lemma prefix_step (Q : ℤ⟦X⟧)
    (hQ : Q * (1 + X + X ^ 2) = 1 - X ^ 2) (r n : ℕ) :
    prefixValue Q r (n + 1) - prefixValue Q r n =
      ((r + 2 * n + 1).choose (n + 1) : ℤ) - ((r + 2 * n + 1).choose n : ℤ) := by
  let B : ℤ⟦X⟧ := 1 + X
  have hs :
      B ^ (r + 2 * (n + 1)) * Q - X * (B ^ (r + 2 * n) * Q) =
        B ^ (r + 2 * n + 1) * (1 - X) := by
    rw [show r+2*(n+1)=r+2*n+2 by omega,pow_add B (r+2*n) 2,pow_succ B (r+2*n)]
    unfold B
    linear_combination (1+X)^(r+2*n)*hQ

  have hc := congrArg (coeff (n + 1)) hs
  simpa only [prefixValue, B, mul_sub, mul_one, map_sub, coeff_succ_X_mul, coeff_succ_mul_X,
    binomial] using hc

private lemma ballot_succ (r n : ℕ) :
    catalanPow r (n + 1) =
      ((r + 2 * n + 1).choose (n + 1) : ℚ) - ((r + 2 * n + 1).choose n : ℚ) := by
  have hn := Nat.choose_succ_right_eq (r + 2 * n + 1) n
  rw [show r + 2 * n + 1 - n = r + n + 1 by omega] at hn
  have h :
      ((r + 2 * n + 1).choose (n + 1) : ℚ) * ((n : ℚ) + 1) =
        ((r + 2 * n + 1).choose n : ℚ) * ((r : ℚ) + n + 1) := by
    exact_mod_cast hn
  unfold catalanPow
  rw [show r + 2 * (n + 1) - 1 = r + 2 * n + 1 by omega]
  have hden : (r : ℚ) + ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  apply (div_eq_iff hden).2
  push_cast
  linear_combination -h

/-- Summing the rational ballot coefficients gives the integer transfer coefficient. -/
private lemma prefixSum (Q : ℤ⟦X⟧)
    (hQ : Q * (1 + X + X ^ 2) = 1 - X ^ 2) (r : ℕ) (hr : 0 < r) (n : ℕ) :
    (∑ j ∈ range (n + 1), catalanPow r j) = (prefixValue Q r n : ℚ) := by
  induction n with
  | zero =>
    have hq : constantCoeff Q = 1 := by
      simpa using congrArg (constantCoeff (R := ℤ)) hQ
    have hr' : (r : ℚ) ≠ 0 := by positivity
    simp [prefixValue, catalanPow, hq, hr', coeff_zero_eq_constantCoeff_apply]
  | succ n ih =>
    rw [sum_range_succ, ih]
    have h :
        (prefixValue Q r (n + 1) : ℚ) - (prefixValue Q r n : ℚ) =
          ((r + 2 * n + 1).choose (n + 1) : ℚ) - ((r + 2 * n + 1).choose n : ℚ) := by
      exact_mod_cast prefix_step Q hQ r n
    rw [← ballot_succ] at h
    linarith

private lemma coeff_seq (n : ℕ) (hn : 0 < n) :
    a n = ((coeff n (((1:ℤ⟦X⟧)+X)^(n+4*n)*kernelSeries):ℤ):ℚ) := by
  have hQ : kernelSeries*(1+X+X^2)=1-X^2 := by
    simpa only [Qden,Qnum,Polynomial.coe_add,Polynomial.coe_sub,Polynomial.coe_one,
      Polynomial.coe_X,Polynomial.coe_pow] using kernelSeries_mul_den
  rw [a,if_neg hn.ne',prefixSum kernelSeries hQ _ (by positivity),prefixValue,
    show 3*n+2*n=n+4*n by omega]

end Ballot333095

open Ballot333095 in
theorem OMA.solution : type_of% @OMA.S_oeis_a333095.main := by
  rintro p n (_|s) hp h5 hn hk
  · omega
  have pm : n*p^(s+1)=p*(n*p^s) := by ring
  have pos := hp.pos
  obtain ⟨z,hz⟩ := congruence 4 kernelSeries hp h5 (dvd_mul_left (p^s) n)
    kernelSeries_mul_den (kernelSeries_cartier hp h5)
  refine ⟨z,?_⟩
  rw [coeff_seq _ (by positivity),coeff_seq _ (by positivity),pm,Nat.add_sub_cancel]
  exact_mod_cast hz
