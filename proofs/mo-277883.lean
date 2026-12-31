import OMAStatements.S_mo_277883
import Mathlib

open NumberField Ideal
open scoped nonZeroDivisors
noncomputable section
/- 取 K = ℚ(√−23)，令 ω² − ω + 6 = 0。先用分母为 1 或 2 的近似证明每个理想类
都有一个整理想代表整除 (2)。范数为 2 的理想不可能是主理想，而 (1 + ω) 是其中一个
理想的三次方。由此得到三阶类群。 -/
namespace CThree
open QuadraticAlgebra
local instance factF : Fact (∀ r : ℚ, r ^ 2 ≠ -6 + 1 * r) :=
  ⟨by intro r; nlinarith [sq_nonneg (2*r-1)]⟩
local instance fieldF : NumberField (QuadraticAlgebra ℚ (-6) 1) where
  to_charZero := inferInstance
  to_finiteDimensional := by infer_instance

open Polynomial in
def w : (𝓞 (QuadraticAlgebra ℚ (-6) 1)) := ⟨ω, by
  change IsIntegral ℤ (ω : (QuadraticAlgebra ℚ (-6) 1))
  refine ⟨X ^ 2 - (X - C 6), monic_X_pow_sub ?_, ?_⟩
  · exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt (by simp) (lt_of_le_of_lt degree_C_le (by norm_num)))
  · rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_sub, eval₂_X, eval₂_C]
    ext <;> norm_num [sq]⟩

set_option maxHeartbeats 800000 in
lemma wrel : w * (1-w) = 6 := by
  apply RingOfIntegers.ext
  change (ω : (QuadraticAlgebra ℚ (-6) 1)) * (1 - ω) = algebraMap (𝓞 (QuadraticAlgebra ℚ (-6) 1)) (QuadraticAlgebra ℚ (-6) 1) 6
  rw [map_ofNat]
  ext <;> norm_num

set_option maxHeartbeats 800000 in
lemma nr (x : (𝓞 (QuadraticAlgebra ℚ (-6) 1))) : (absNorm (span {x}) : ℚ) = (x : (QuadraticAlgebra ℚ (-6) 1)).norm := by
  have h : (Algebra.norm ℤ x : ℚ) = (x : (QuadraticAlgebra ℚ (-6) 1)).norm := by
    rw [Algebra.coe_norm_int]
    exact QuadraticAlgebra.det_toLinearMap_eq_norm _
  rw [absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, h]
  exact abs_of_nonneg (by rw [norm_def]; nlinarith [sq_nonneg (2*(x:(QuadraticAlgebra ℚ (-6) 1)).re+(x:(QuadraticAlgebra ℚ (-6) 1)).im), sq_nonneg (x:(QuadraticAlgebra ℚ (-6) 1)).im])

set_option maxHeartbeats 800000 in
lemma noTwo (x : (𝓞 (QuadraticAlgebra ℚ (-6) 1))) : absNorm (span {x}) ≠ 2 := by
  intro hx
  have nt := nr x
  rw [hx, norm_def] at nt
  norm_num at nt
  have it : IsIntegral ℤ (trace (x : (QuadraticAlgebra ℚ (-6) 1))) := by
    apply (isIntegral_algebraMap_iff (algebraMap ℚ (QuadraticAlgebra ℚ (-6) 1)).injective).mp
    erw [algebraMap_trace_eq_add_star]
    exact IsIntegral.add x.2 (map_isIntegral_int (starRingEnd (QuadraticAlgebra ℚ (-6) 1)) x.2)
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp it
  rw [algebraMap_int_eq, Int.coe_castRingHom, trace_def] at ht
  dsimp only at ht
  have hp : (23 * (x:(QuadraticAlgebra ℚ (-6) 1)).im)^2 = ((23 * (8 - t^2) : ℤ) : ℚ) := by
    push_cast
    rw [ht]
    nlinarith
  have hi : IsIntegral ℤ (23 * (x:(QuadraticAlgebra ℚ (-6) 1)).im) := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [hp]
    exact isIntegral_intCast _
  obtain ⟨u, hu⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  rw [algebraMap_int_eq, Int.coe_castRingHom] at hu
  dsimp only at hu
  rw [← hu] at hp
  have he : u^2 = 23 * (8 - t^2) := by exact_mod_cast hp
  have hd := (show Prime (23:ℤ) by norm_num).dvd_of_dvd_pow (show (23:ℤ) ∣ u^2 from ⟨_, he⟩)
  obtain ⟨v, rfl⟩ := hd
  have hv : v = 0 := by nlinarith [sq_nonneg t]
  subst v
  have ht' : -2 ≤ t ∧ t ≤ 2 := by constructor <;> nlinarith
  obtain ⟨_, _⟩ := ht'
  interval_cases t <;> norm_num at he

set_option maxHeartbeats 800000 in
lemma approx (z : (QuadraticAlgebra ℚ (-6) 1)) : ∃ (d q : (𝓞 (QuadraticAlgebra ℚ (-6) 1))), d ∣ 2 ∧ ((d:(QuadraticAlgebra ℚ (-6) 1)) * z - q).norm < 1 := by
  have aux : ∃ (d : (𝓞 (QuadraticAlgebra ℚ (-6) 1))) (b : ℤ), d ∣ 2 ∧ |((d:(QuadraticAlgebra ℚ (-6) 1)) * z).im - b| ≤ 1/3 := by
    let k := round z.im
    have hk : |z.im - k| ≤ 1/2 := abs_sub_round _
    by_cases h : |z.im - k| ≤ 1/3
    · refine ⟨1, k, one_dvd _, ?_⟩
      simpa [RingOfIntegers.coe_eq_algebraMap] using h
    rw [abs_le] at hk
    rw [not_le, lt_abs] at h
    rcases h with h|h
    · refine ⟨2, 2*k+1, dvd_rfl, ?_⟩
      rw [RingOfIntegers.coe_eq_algebraMap, map_ofNat]
      norm_num [abs_le]
      constructor <;> linarith
    · refine ⟨2, 2*k-1, dvd_rfl, ?_⟩
      rw [RingOfIntegers.coe_eq_algebraMap, map_ofNat]
      norm_num [abs_le]
      constructor <;> linarith
  obtain ⟨d,b,hd,hb⟩ := aux
  set y := (d:(QuadraticAlgebra ℚ (-6) 1)) * z
  let a := round (y.re + (y.im - b)/2)
  have ha : |y.re + (y.im - b)/2 - a| ≤ 1/2 := abs_sub_round _
  refine ⟨d, a + b*w, hd, ?_⟩
  have e : ((↑((a:(𝓞 (QuadraticAlgebra ℚ (-6) 1))) + b*w) : (QuadraticAlgebra ℚ (-6) 1))) = (a:(QuadraticAlgebra ℚ (-6) 1)) + (b:(QuadraticAlgebra ℚ (-6) 1))*(ω : (QuadraticAlgebra ℚ (-6) 1)) := by
    change algebraMap (𝓞 (QuadraticAlgebra ℚ (-6) 1)) (QuadraticAlgebra ℚ (-6) 1) _ = _
    rw [map_add, map_mul, map_intCast, map_intCast]
    rfl
  rw [e, norm_def]
  simp only [re_sub, im_sub, re_add, im_add, re_mul, im_mul, re_intCast, im_intCast, omega_re, omega_im]
  simp only [y,re_mul,im_mul] at ha hb
  rw [abs_le] at ha hb
  nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr ha.1),
    mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hb.1)]

set_option maxHeartbeats 800000 in
lemma small (I : Ideal (𝓞 (QuadraticAlgebra ℚ (-6) 1))) (hi : I ≠ 0) :
    ∃ x ∈ I, x ≠ 0 ∧ ∀ y ∈ I, x ∣ 2*y := by
  classical
  have he : ∃ n, ∃ x ∈ I, x ≠ 0 ∧ absNorm (span {x}) = n := by
    obtain ⟨x,hx,h⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
    exact ⟨_,x,hx,h,rfl⟩
  obtain ⟨x,hx,h0,hn⟩ := Nat.find_spec he
  refine ⟨x,hx,h0,fun y hy => ?_⟩
  have hx0 : (x:(QuadraticAlgebra ℚ (-6) 1)) ≠ 0 := by exact_mod_cast h0
  obtain ⟨d,q,⟨c,hc⟩,hq⟩ := approx ((y:(QuadraticAlgebra ℚ (-6) 1)) / x)
  have hs : d*y-q*x = 0 := by
    by_contra hne
    have hl := Nat.find_min' he ⟨_,I.sub_mem (I.mul_mem_left d hy) (I.mul_mem_left q hx),hne,rfl⟩
    rw [← hn, ← Nat.cast_le (α := ℚ), nr, nr] at hl
    have hp : 0 < (x:(QuadraticAlgebra ℚ (-6) 1)).norm := by
      rw [← nr, Nat.cast_pos]
      exact Nat.pos_of_ne_zero (fun e => h0 (span_singleton_eq_bot.mp (absNorm_eq_zero_iff.mp e)))
    have eq : ((↑(d*y-q*x) : (QuadraticAlgebra ℚ (-6) 1))) = ((d:(QuadraticAlgebra ℚ (-6) 1))*((y:(QuadraticAlgebra ℚ (-6) 1))/x) - q) * (x:(QuadraticAlgebra ℚ (-6) 1)) := by
      change algebraMap (𝓞 (QuadraticAlgebra ℚ (-6) 1)) (QuadraticAlgebra ℚ (-6) 1) _ = _
      rw [map_sub,map_mul,map_mul]
      simp only [RingOfIntegers.coe_eq_algebraMap] at hx0 ⊢
      field_simp

    rw [eq, map_mul] at hl
    exact (not_lt.mpr hl) (mul_lt_of_lt_one_left hp hq)
  rw [hc, mul_right_comm, sub_eq_zero.mp hs]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
set_option maxHeartbeats 800000 in
lemma normEq {I J : Ideal (𝓞 (QuadraticAlgebra ℚ (-6) 1))} (h : I ∣ J) (hi : absNorm I ≠ 0)
    (e : absNorm I = absNorm J) : I = J := by
  obtain ⟨L,rfl⟩ := h
  rw [map_mul] at e
  have hl : absNorm L = 1 := mul_left_cancel₀ hi (e.symm.trans (mul_one _).symm)
  rw [absNorm_eq_one_iff.mp hl, ← Ideal.one_eq_top, mul_one]

set_option maxHeartbeats 800000 in
lemma pThree : ∃ P Q : Ideal (𝓞 (QuadraticAlgebra ℚ (-6) 1)), absNorm P = 2 ∧ absNorm Q = 2 ∧
    span {(2:(𝓞 (QuadraticAlgebra ℚ (-6) 1)))} = P * Q ∧ P^3 = span {1+w} := by
  have h8 : absNorm (span {1+w}) = 8 := by
    rw [← Nat.cast_inj (R := ℚ), nr]
    have e : ((↑(1+w) : (QuadraticAlgebra ℚ (-6) 1))) = 1 + ω := by
      change algebraMap (𝓞 (QuadraticAlgebra ℚ (-6) 1)) (QuadraticAlgebra ℚ (-6) 1) _ = _
      rw [map_add, map_one]
      rfl
    rw [e, norm_def]
    norm_num
  have h4 : absNorm (span {(2:(𝓞 (QuadraticAlgebra ℚ (-6) 1)))}) = 4 := by
    simpa using (show absNorm (span {((2:ℕ):(𝓞 (QuadraticAlgebra ℚ (-6) 1)))}) = 4 by
      rw [absNorm_span_natCast, RingOfIntegers.rank, finrank_eq_two]; decide)
  obtain ⟨P,hmax,hle⟩ := (span {1+w}).exists_le_maximal
    (fun h => by rw [h, absNorm_top] at h8; contradiction)
  have hp : Prime P := (Ideal.prime_iff_isPrime (by
    intro h
    rw [h] at hle
    rw [le_bot_iff.mp hle, absNorm_bot] at h8
    contradiction)).mpr hmax.isPrime
  have e : span {1+w} * span {2-w} = span {(2:(𝓞 (QuadraticAlgebra ℚ (-6) 1)))}^3 := by
    rw [span_singleton_mul_span_singleton, span_singleton_pow]
    congr 2
    linear_combination wrel
  have hd := hp.dvd_of_dvd_pow (n := 3)
    (show P ∣ span {(2:(𝓞 (QuadraticAlgebra ℚ (-6) 1)))}^3 by rw [← e]; exact dvd_mul_of_dvd_left (Ideal.dvd_iff_le.mpr hle) _)
  have hnd : ¬ P ∣ span {2-w} := by
    intro h
    have ha := P.add_mem (Ideal.dvd_span_singleton.mp (Ideal.dvd_iff_le.mpr hle))
      (Ideal.dvd_span_singleton.mp h)
    have hb := P.sub_mem ha (Ideal.dvd_span_singleton.mp hd)
    rw [show (1+w)+(2-w)-2 = 1 by ring] at hb
    exact hmax.ne_top (Ideal.eq_top_of_isUnit_mem P hb isUnit_one)
  have ht := hp.pow_dvd_of_dvd_mul_right 3 hnd
    (show P^3 ∣ span {1+w} * span {2-w} by rw [e]; exact pow_dvd_pow_of_dvd hd _)
  have hl := Nat.le_of_dvd (show 0 < absNorm (span {1+w}) by omega) (map_dvd absNorm ht)
  rw [map_pow, h8] at hl
  have hn : absNorm P ≠ 1 := fun h => hmax.ne_top (absNorm_eq_one_iff.mp h)
  have hz : absNorm P ≠ 0 := fun h => hp.ne_zero (absNorm_eq_zero_iff.mp h)
  have h2 : absNorm P = 2 := by
    by_contra h
    have := Nat.pow_le_pow_left (show 3 ≤ absNorm P by omega) 3
    omega
  obtain ⟨Q,hQ⟩ := hd
  rw [hQ,map_mul,h2] at h4
  exact ⟨P,Q,h2,by omega,hQ,normEq ht (by simp [h2]) (by rw [map_pow,h2,h8]; decide)⟩

set_option maxHeartbeats 800000 in
lemma everyClass (g : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-6) 1))) :
    ∃ J : (Ideal (𝓞 (QuadraticAlgebra ℚ (-6) 1)))⁰, ClassGroup.mk0 J = g ∧ (J : Ideal (𝓞 (QuadraticAlgebra ℚ (-6) 1))) ∣ span {(2:(𝓞 (QuadraticAlgebra ℚ (-6) 1)))} := by
  obtain ⟨I,hi⟩ := ClassGroup.mk0_surjective g⁻¹
  have hi0 := mem_nonZeroDivisors_iff_ne_zero.mp I.2
  obtain ⟨x,hx,h0,h⟩ := small I hi0
  obtain ⟨J,hJ⟩ := Ideal.dvd_span_singleton.mpr hx
  have hj : J ≠ 0 := by
    intro e
    rw [e, mul_zero] at hJ
    exact h0 (span_singleton_eq_bot.mp hJ)
  refine ⟨⟨J,mem_nonZeroDivisors_iff_ne_zero.mpr hj⟩,?_,?_⟩
  · rw [← inv_inv g, ← hi]
    exact ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨x,h0,by rw [mul_comm,hJ]⟩
  · apply (mul_dvd_mul_iff_left hi0).mp
    change (I:Ideal (𝓞 (QuadraticAlgebra ℚ (-6) 1))) * J ∣ _
    rw [← hJ, mul_comm]
    apply Ideal.dvd_iff_le.mpr
    apply Ideal.mul_le.mpr
    intro u hu y hy
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hu
    rw [mul_right_comm, mem_span_singleton]
    exact dvd_mul_of_dvd_left (h y hy) _

set_option maxHeartbeats 800000 in
lemma c3 : ∃ g : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-6) 1)), g ≠ 1 ∧ g^3 = 1 ∧
    ∀ h : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-6) 1)), h = 1 ∨ h = g ∨ h = g⁻¹ := by
  obtain ⟨P,Q,hP,hQ,hPQ,hcube⟩ := pThree
  have hn (I : Ideal (𝓞 (QuadraticAlgebra ℚ (-6) 1))) (h : absNorm I = 2) : I ∈ (Ideal (𝓞 (QuadraticAlgebra ℚ (-6) 1)))⁰ :=
    mem_nonZeroDivisors_iff_ne_zero.mpr (by intro e; rw [e,map_zero] at h; contradiction)
  let p : (Ideal (𝓞 (QuadraticAlgebra ℚ (-6) 1)))⁰ := ⟨P,hn P hP⟩
  let q : (Ideal (𝓞 (QuadraticAlgebra ℚ (-6) 1)))⁰ := ⟨Q,hn Q hQ⟩
  refine ⟨ClassGroup.mk0 p, ?_, ?_, ?_⟩
  · intro he
    have := (ClassGroup.mk0_eq_one_iff p.2).mp he
    apply noTwo (Submodule.IsPrincipal.generator (p:Ideal (𝓞 (QuadraticAlgebra ℚ (-6) 1))))
    rw [span_singleton_generator]
    exact hP
  · rw [← map_pow]
    have e : (p^3 : (Ideal (𝓞 (QuadraticAlgebra ℚ (-6) 1)))⁰) = ⟨P^3, pow_mem (hn P hP) 3⟩ := Subtype.ext (SubmonoidClass.coe_pow p 3)
    rw [e,ClassGroup.mk0_eq_one_iff]
    rw [hcube]
    infer_instance
  intro h
  obtain ⟨J,rfl,hJ⟩ := everyClass h
  rw [hPQ] at hJ
  have aux {I L : Ideal (𝓞 (QuadraticAlgebra ℚ (-6) 1))} (e : absNorm L = 2) (hd : I ∣ L) : I = 1 ∨ I = L := by
    have hv := map_dvd absNorm hd
    rw [e] at hv
    rcases (Nat.dvd_prime Nat.prime_two).mp hv with h|h
    · exact Or.inl ((absNorm_eq_one_iff.mp h).trans Ideal.one_eq_top.symm)
    · exact Or.inr (normEq hd (by omega) (h.trans e.symm))
  have eq : ClassGroup.mk0 q = (ClassGroup.mk0 p)⁻¹ :=
    ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨2,by norm_num,by change Q*P = _; rw [mul_comm,hPQ]⟩
  obtain ⟨I,L,hi,hl,he⟩ := exists_dvd_and_dvd_of_dvd_mul hJ
  rcases aux hP hi with rfl'|rfl' <;> rcases aux hQ hl with rfl''|rfl'' <;> rw [rfl', rfl''] at he
  · left
    rw [show J = 1 from Subtype.ext (he.trans (one_mul _)), map_one]
  · exact Or.inr (Or.inr ((congrArg ClassGroup.mk0 (show J = q from Subtype.ext
      (he.trans (one_mul _)))).trans eq))
  · exact Or.inr (Or.inl (congrArg ClassGroup.mk0 (show J = p from Subtype.ext
      (he.trans (mul_one _)))))
  · left
    rw [show J = p*q from Subtype.ext he, map_mul, eq, mul_inv_cancel]

set_option maxHeartbeats 800000 in
theorem class_three : classNumber (QuadraticAlgebra ℚ (-6) 1) = 3 := by
  classical
  obtain ⟨g,h1,h3,h⟩ := c3
  have h2 : g ≠ g⁻¹ := by
    intro e
    have he : g * g = 1 := eq_inv_iff_mul_eq_one.mp e
    rw [pow_succ, sq, he, one_mul] at h3
    contradiction
  have he : (Finset.univ : Finset (ClassGroup (𝓞 (QuadraticAlgebra ℚ (-6) 1)))) = {1,g,g⁻¹} := by
    ext a
    simpa using h a
  rw [classNumber, ← Finset.card_univ, he]
  simp [h1.symm,h2,h1]

end CThree

/- 把元素的相伴类送到其主理想的素理想多重集。不可约元对应于极小的乘积为 1 的块，
transfer 给出分解与分块的保长双射。 -/
namespace Blocks
open UniqueFactorizationMonoid OMA.S_mo_277883

variable {α G : Type} [CommGroup G] (c : α → G)
def bal (s : Multiset α) := (s.map c).prod
@[simp] lemma bal_add (s t : Multiset α) : bal c (s+t) = bal c s * bal c t := by
  simp [bal]
def atom (s : Multiset α) : Prop :=
  s ≠ 0 ∧ bal c s = 1 ∧ ∀ u v, s = u+v → bal c u = 1 → u = 0 ∨ v = 0

def parts (s : Multiset α) : Set (Multiset (Multiset α)) :=
  {z | (∀ b ∈ z, atom c b) ∧ z.sum = s}

section
variable {R : Type} [CommRing R] [IsDedekindDomain R]

def piA : Associates R →* Ideal R where
  toFun a := (associatesEquivIsPrincipal R a).val
  map_one' := associatesEquivIsPrincipal_map_one
  map_mul' := associatesEquivIsPrincipal_mul

set_option maxHeartbeats 800000 in
lemma pinj : Function.Injective (piA (R := R)) :=
  fun _ _ h => (associatesEquivIsPrincipal R).injective (Subtype.ext h)

@[simp] lemma pinz {a : Associates R} : piA a ≠ 0 ↔ a ≠ 0 := by
  have h : piA (0 : Associates R) = 0 := associatesEquivIsPrincipal_map_zero
  rw [← h, Ne, pinj.eq_iff]

def seq (a : Associates R) := normalizedFactors (piA a)
set_option maxHeartbeats 800000 in
lemma recover {a : Associates R} (h : a ≠ 0) : (seq a).prod = piA a :=
  associated_iff_eq.mp (prod_normalizedFactors (pinz.mpr h))

set_option maxHeartbeats 800000 in
lemma seq_mul {a b : Associates R} (h : a ≠ 0) (k : b ≠ 0) :
    seq (a*b) = seq a + seq b := by
  rw [seq,map_mul,normalizedFactors_mul (pinz.mpr h) (pinz.mpr k)]
  rfl

set_option maxHeartbeats 800000 in
lemma seq_unit {a : Associates R} (h : a ≠ 0) : seq a = 0 ↔ IsUnit a := by
  rw [Associates.isUnit_iff_eq_one]
  constructor
  · intro e
    apply pinj
    rw [← recover h,e,Multiset.prod_zero,map_one]
  · rintro rfl
    rw [seq,map_one,normalizedFactors_one]

open scoped Classical in
def cls (I : Ideal R) := if h : I ∈ (Ideal R)⁰ then ClassGroup.mk0 ⟨I,h⟩ else 1

set_option maxHeartbeats 800000 in
lemma class_prod {s : Multiset (Ideal R)} (hs : ∀ i ∈ s, Prime i)
    (h : s.prod ∈ (Ideal R)⁰) : bal cls s = ClassGroup.mk0 ⟨s.prod,h⟩ := by
  induction s using Multiset.induction_on with
  | empty =>
    symm
    simp only [bal,Multiset.map_zero,Multiset.prod_zero] at h ⊢
    rw [ClassGroup.mk0_eq_one_iff,Ideal.one_eq_top]
    infer_instance
  | @cons a s ih =>
    have ha := mem_nonZeroDivisors_iff_ne_zero.mpr (hs a (by simp)).ne_zero
    have ht : ∀ i ∈ s, Prime i := fun i hi => hs i (Multiset.mem_cons_of_mem hi)
    have hd := mem_nonZeroDivisors_iff_ne_zero.mpr (s.prod_ne_zero_of_prime ht)
    simp only [Multiset.prod_cons] at h ⊢
    change bal cls _ = ClassGroup.mk0 (⟨a,ha⟩ * ⟨s.prod,hd⟩ : (Ideal R)⁰)
    rw [map_mul, ← ih ht hd]
    simp [bal,cls,ha]

set_option maxHeartbeats 800000 in
lemma represents {s : Multiset (Ideal R)} (hs : ∀ i ∈ s, Prime i) :
    bal cls s = 1 ↔ ∃ a : Associates R, a ≠ 0 ∧ seq a = s := by
  have hd := mem_nonZeroDivisors_iff_ne_zero.mpr (s.prod_ne_zero_of_prime hs)
  rw [class_prod hs hd, ClassGroup.mk0_eq_one_iff hd]
  constructor
  · intro h
    let a := (associatesEquivIsPrincipal R).symm ⟨s.prod,h⟩
    have e : piA a = s.prod := congrArg Subtype.val ((associatesEquivIsPrincipal R).apply_symm_apply _)
    exact ⟨a, pinz.mp (e.symm ▸ s.prod_ne_zero_of_prime hs), by
      rw [seq,e, normalizedFactors_prod_of_prime hs]⟩
  · rintro ⟨a,ha,rfl⟩
    rw [recover ha]
    exact (associatesEquivIsPrincipal R a).property

set_option maxHeartbeats 800000 in
lemma seq_atom {a : Associates R} (ha : a ≠ 0) : atom cls (seq a) ↔ Irreducible a := by
  have hs : ∀ p ∈ seq a, Prime p := fun p hp => prime_of_normalized_factor p hp
  rw [atom, ne_eq, seq_unit ha, irreducible_iff]
  have he := (represents hs).mpr ⟨a, ha,rfl⟩
  constructor
  · rintro ⟨h,_,hi⟩
    refine ⟨h,fun b d e => ?_⟩
    have hb : b ≠ 0 := left_ne_zero_of_mul (by rwa [← e] : b*d ≠ 0)
    have hd : d ≠ 0 := right_ne_zero_of_mul (by rwa [← e] : b*d ≠ 0)
    rw [← seq_unit hb,← seq_unit hd]
    exact hi _ _ (by rw [e,seq_mul hb hd])
      ((represents (fun p hp => prime_of_normalized_factor p hp)).mpr ⟨b,hb,rfl⟩)
  · rintro ⟨h,hi⟩
    refine ⟨h,he,fun u v e hu => ?_⟩
    rw [e] at hs he
    rw [bal_add, hu,one_mul] at he
    obtain ⟨b,hb,rfl⟩ := (represents (s := u) (fun i hi => hs i (Multiset.mem_add.mpr (.inl hi)))).mp hu
    obtain ⟨d,hd,rfl⟩ := (represents (s := v) (fun i hi => hs i (Multiset.mem_add.mpr (.inr hi)))).mp he
    rw [seq_unit hb, seq_unit hd]
    apply hi
    apply pinj
    rw [← recover ha, e, Multiset.prod_add, recover hb, recover hd,map_mul]

set_option maxHeartbeats 800000 in
lemma seq_prod (M : Multiset (Associates R)) (hm : ∀ a ∈ M, Irreducible a) :
    M.prod ≠ 0 ∧ seq M.prod = (M.map seq).sum := by
  induction M using Multiset.induction_on with
  | empty => simp only [Multiset.prod_zero,seq,map_one,normalizedFactors_one,Multiset.map_zero,Multiset.sum_zero,ne_eq,one_ne_zero,not_false_eq_true,and_self]
  | @cons a M ih =>
    have ha := (hm a (by simp)).ne_zero
    obtain ⟨h,e⟩ := ih (fun b hb => hm b (Multiset.mem_cons_of_mem hb))
    rw [Multiset.prod_cons,seq_mul ha h,e,Multiset.map_cons,Multiset.sum_cons]
    exact ⟨mul_ne_zero ha h,rfl⟩

set_option maxHeartbeats 800000 in
lemma realize {Z : Multiset (Multiset (Ideal R))} (h : ∀ b ∈ Z, atom cls b)
    (hp : ∀ p ∈ Z.sum, Prime p) : ∃ M : Multiset (Associates R),
      (∀ a ∈ M, Irreducible a) ∧ M.map seq = Z := by
  induction Z using Multiset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @cons b Z ih =>
    rw [Multiset.sum_cons] at hp
    have hb := h b (by simp)
    obtain ⟨a,ha,ea⟩ := (represents (s := b) (fun p h => hp p (Multiset.mem_add.mpr (.inl h)))).mp hb.2.1
    obtain ⟨M,hm,em⟩ := ih (fun d hd => h d (Multiset.mem_cons_of_mem hd))
      (fun p h => hp p (Multiset.mem_add.mpr (.inr h)))
    refine ⟨a ::ₘ M, ?_, by rw [Multiset.map_cons,em,ea]⟩
    intro y hy
    rcases Multiset.mem_cons.mp hy with rfl|hy
    · exact (seq_atom ha).mp (ea.symm ▸ hb)
    exact hm y hy

set_option maxHeartbeats 800000 in
lemma transfer {K : Type} [Field K] [NumberField K] (x : 𝓞 K) (hx : x ≠ 0) :
    Set.BijOn (Multiset.map seq) (factorizations x) (parts cls (seq (Associates.mk x))) := by
  have hn := Associates.mk_ne_zero.mpr hx
  refine ⟨?_,?_,?_⟩
  · intro M h
    obtain ⟨hm,e⟩ := h
    refine ⟨?_,(seq_prod M hm).2.symm.trans (congrArg seq e)⟩
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hb
    exact (seq_atom (hm a ha).ne_zero).mpr (hm a ha)
  · intro M hm N hn e
    have elim (L : Multiset (Associates (𝓞 K))) (hl : L ∈ factorizations x) :
        (L.map seq).map Multiset.prod = L.map piA := by
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl (fun a ha => recover (hl.1 a ha).ne_zero)
    apply Multiset.map_injective pinj
    rw [← elim M hm,← elim N hn,e]
  · intro Z hz
    obtain ⟨h,e⟩ := hz
    obtain ⟨M,hm,em⟩ := realize h (by
      rw [e]
      exact fun p hp => prime_of_normalized_factor p hp)
    refine ⟨M,⟨hm,?_⟩,em⟩
    apply pinj
    obtain ⟨hp,he⟩ := seq_prod M hm
    rw [← recover hp,he,em,e,recover hn]
end

open Multiset

set_option maxHeartbeats 800000 in
lemma existsParts (s : Multiset α) (h : bal c s = 1) : (parts c s).Nonempty := by
  by_cases h0 : s = 0
  · subst s; exact ⟨0,by simp [parts]⟩
  by_cases ha : atom c s
  · exact ⟨{s},by simp [parts,ha]⟩
  simp only [atom,h0,ne_eq,not_false_eq_true,h,true_and] at ha
  push Not at ha
  obtain ⟨u,v,e,hu,hu0,hv0⟩ := ha
  have hv : bal c v = 1 := by rwa [e,bal_add,hu,one_mul] at h
  obtain ⟨M,hm,em⟩ := existsParts u hu
  obtain ⟨N,hn,en⟩ := existsParts v hv
  refine ⟨M+N,?_,by rw [sum_add,em,en,e]⟩
  intro b hb
  exact (mem_add.mp hb).elim (hm b) (hn b)
termination_by s.card
decreasing_by
  all_goals
    rw [e,card_add]
    have hu' := card_pos.mpr hu0
    have hv' := card_pos.mpr hv0
    omega

set_option maxHeartbeats 800000 in
lemma simpleAtom {b : Multiset α} (hb : b.card ≤ 3) (hp : 0 < b.card)
    (hn : ∀ a ∈ b, c a ≠ 1) (h : bal c b = 1) : atom c b := by
  refine ⟨card_pos.mp hp,h,?_⟩
  intro u v e hu
  rw [e,bal_add,hu,one_mul] at h
  have no1 (t : Multiset α) (ht : t ≤ b) (he : bal c t = 1) : t.card ≠ 1 := by
    intro h1
    obtain ⟨x,rfl⟩ := card_eq_one.mp h1
    exact hn x (mem_of_le ht (by simp)) (by simpa [bal] using he)
  have eu := no1 u (Multiset.le_iff_exists_add.mpr ⟨_,e⟩) hu
  have ev := no1 v (Multiset.le_iff_exists_add.mpr ⟨u, e.trans (add_comm _ _)⟩) h
  rw [e,card_add] at hb
  rw [← card_eq_zero, ← card_eq_zero]
  omega

def uniform (s : Multiset α) :=
  ∀ M ∈ parts c s, ∀ N ∈ parts c s, M.card = N.card

set_option maxHeartbeats 800000 in
lemma restrict {s u v : Multiset α} (hu : uniform c s) (hs : bal c s = 1)
    (he : s = u+v) (hb : bal c u = 1) : uniform c u := by
  rw [he,bal_add,hb,one_mul] at hs
  obtain ⟨Z,hz,ez⟩ := existsParts c v hs
  have addZ (M) (hm : M ∈ parts c u) : M + Z ∈ parts c s := by
    refine ⟨fun b h => (mem_add.mp h).elim (hm.1 b) (hz b),?_⟩
    rw [sum_add,hm.2,ez,he]
  intro M hm N hn
  simpa using hu _ (addZ M hm) _ (addZ N hn)

set_option maxHeartbeats 800000 in
lemma twoSizes {s : Multiset α} (hu : uniform c s) (hs : bal c s = 1)
    (g : G) (hg : g ≠ 1) (hc : g^3 = 1)
    (a b d x y z : α) (r : Multiset α)
    (he : s = ({a,b,d} + {x,y,z} : Multiset α) + r)
    (ha : c a = g) (hb : c b = g) (hd : c d = g)
    (hx : c x = g⁻¹) (hy : c y = g⁻¹) (hz : c z = g⁻¹) : False := by
  have ht : atom c {a,b,d} := by
    apply simpleAtom <;> simp [bal,ha,hb,hd,hg]
    simpa [pow_succ',sq] using hc
  have ht' : atom c {x,y,z} := by
    apply simpleAtom <;> simp [bal,hx,hy,hz,hg]
    simpa [pow_succ',sq] using (show (g⁻¹)^3 = 1 by rw [inv_pow,hc,inv_one])
  have pair (i j) (hi : c i = g) (hj : c j = g⁻¹) : atom c {i,j} := by
    apply simpleAtom <;> simp [bal,hi,hj,hg]
  have h := restrict c hu hs he (by rw [bal_add,ht.2.1, ht'.2.1,one_mul])
  have h1 : ({ {a,b,d}, {x,y,z} } : Multiset (Multiset α)) ∈ parts c ({a,b,d} + {x,y,z}) := by
    simp [parts]
    exact ⟨ht,ht'⟩
  have h2 : ({ {a,x}, {b,y}, {d,z} } : Multiset (Multiset α)) ∈ parts c ({a,b,d} + {x,y,z}) := by
    refine ⟨by simp; exact ⟨pair a x ha hx,pair b y hb hy,pair d z hd hz⟩,?_⟩
    simp
    simp only [← singleton_add]
    ac_rfl
  have := h _ h1 _ h2
  simp at this

set_option maxHeartbeats 800000 in
lemma member_sum {x : α} {M : Multiset (Multiset α)} (h : x ∈ M.sum) :
    ∃ b ∈ M, x ∈ b := by
  induction M using Multiset.induction_on with
  | empty => simp at h
  | @cons b M ih =>
    rw [sum_cons,mem_add] at h
    rcases h with h|h
    · exact ⟨b,mem_cons_self _ _,h⟩
    obtain ⟨t,ht,hx⟩ := ih h
    exact ⟨t,mem_cons_of_mem ht,hx⟩

set_option maxHeartbeats 800000 in
lemma forced {s t b : Multiset α} (e : s = b+t) (hb : atom c b)
    (hf : ∀ M ∈ parts c s, b ∈ M) : (parts c s).ncard = (parts c t).ncard := by
  symm
  apply Set.BijOn.ncard_eq (f := fun M => b ::ₘ M)
  refine ⟨?_,fun M _ N _ h => (cons_inj_right _).mp h,?_⟩
  · intro M hm
    refine ⟨?_,by rw [sum_cons,hm.2,e]⟩
    intro u hu
    rcases mem_cons.mp hu with rfl|hu
    · exact hb
    exact hm.1 _ hu
  · intro M hm
    obtain ⟨Z,rfl⟩ := exists_cons_of_mem (hf M hm)
    refine ⟨Z,⟨fun d hd => hm.1 d (mem_cons_of_mem hd),?_⟩,rfl⟩
    exact add_left_cancel ((sum_cons _ _).symm.trans (hm.2.trans e))

set_option maxHeartbeats 800000 in
lemma removeOne (a : α) (ha : c a = 1) (t : Multiset α) :
    (parts c (a ::ₘ t)).ncard = (parts c t).ncard := by
  have hb : atom c {a} := by
    refine ⟨by simp,by simp [bal,ha],fun u v e _ => ?_⟩
    have he := congrArg card e
    rw [card_add,card_singleton] at he
    rw [← card_eq_zero,← card_eq_zero]
    omega
  apply forced c (singleton_add a t).symm hb
  intro M hm
  obtain ⟨b,hb',ha'⟩ := member_sum (x := a) (M := M) (by rw [hm.2]; simp)
  obtain ⟨v,rfl⟩ := exists_cons_of_mem ha'
  have hv := ((hm.1 _ hb').2.2 {a} v (singleton_add _ _).symm hb.2.1).resolve_left hb.1
  simpa [hv] using hb'

set_option maxHeartbeats 800000 in
lemma strip {s : Multiset α} (hu : uniform c s) (hs : bal c s = 1) :
    ∃ t, (parts c t).ncard = (parts c s).ncard ∧ uniform c t ∧ bal c t = 1 ∧
    ∀ a ∈ t, c a ≠ 1 := by
  by_cases h : ∀ a ∈ s, c a ≠ 1
  · exact ⟨s,rfl,hu,hs,h⟩
  push Not at h
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨t,eq⟩ := exists_cons_of_mem ha
  have ht : bal c t = 1 := by simpa [eq,bal,he] using hs
  have ht' := restrict c hu hs (eq.trans (by rw [← singleton_add,add_comm])) ht
  obtain ⟨z,hz,hh⟩ := strip ht' ht
  exact ⟨z,hz.trans (by rw [eq,removeOne c a he]),hh⟩
termination_by s.card
decreasing_by rw [eq,card_cons]; omega

set_option maxHeartbeats 800000 in
omit [CommGroup G] in
lemma take3 {s : Multiset α} (n : 3 ≤ s.card) {g : G} (h : ∀ a ∈ s, c a = g) :
    ∃ a b d r, s = ({a,b,d} : Multiset α) + r ∧ c a = g ∧ c b = g ∧ c d = g := by
  obtain ⟨a,ha⟩ := card_pos_iff_exists_mem.mp (show 0 < s.card by omega)
  obtain ⟨t,rfl⟩ := exists_cons_of_mem ha
  rw [card_cons] at n
  obtain ⟨b,hb⟩ := card_pos_iff_exists_mem.mp (show 0 < t.card by omega)
  obtain ⟨u,rfl⟩ := exists_cons_of_mem hb
  rw [card_cons] at n
  obtain ⟨d,hd⟩ := card_pos_iff_exists_mem.mp (show 0 < u.card by omega)
  obtain ⟨r,rfl⟩ := exists_cons_of_mem hd
  exact ⟨a,b,d,r,by simp,h _ (by simp),h _ (by simp),h _ (by simp)⟩

/- 去掉主素理想后，剩下的两类若各有至少三个素理想，就可分成两个三元组或三对，
与等长矛盾。因此可交换两类的角色，使第二类的重数之和至多为 2。 -/
def CountingClaim : Prop :=
  ∀ (β H : Type) [CommGroup H] (f : β → H) (g : H), g ≠ 1 → g^3 = 1 →
    ∀ u v : Multiset β, (∀ a ∈ u, f a = g) → (∀ b ∈ v, f b = g⁻¹) →
    v.card ≤ 2 → bal f (u+v) = 1 → (parts f (u+v)).ncard ≠ 571

set_option maxHeartbeats 800000 in
lemma excluded (hc : CountingClaim) {s : Multiset α} (hu : uniform c s) (hs : bal c s = 1)
    (g : G) (hg : g ≠ 1) (h3 : g^3 = 1) (all : ∀ h : G, h = 1 ∨ h = g ∨ h = g⁻¹) :
    (parts c s).ncard ≠ 571 := by
  classical
  obtain ⟨t,he,htu,htb,ht⟩ := strip c hu hs
  rw [← he]
  let u := t.filter (fun a => c a = g)
  let v := t.filter (fun a => ¬ c a = g)
  have e : t = u+v := (filter_add_not _ _).symm
  have h1 : ∀ a ∈ u, c a = g := fun _ ha => (mem_filter.mp ha).2
  have h2 : ∀ a ∈ v, c a = g⁻¹ := fun a ha =>
    ((all _).resolve_left (ht a (mem_filter.mp ha).1)).resolve_left (mem_filter.mp ha).2
  by_cases hv : v.card ≤ 2
  · rw [e] at htb ⊢
    exact hc _ _ c g hg h3 u v h1 h2 hv htb
  by_cases hn : u.card ≤ 2
  · rw [e,add_comm] at htb ⊢
    exact hc _ _ c g⁻¹ (by simpa) (by rw [inv_pow,h3,inv_one]) v u h2
      (by rw [inv_inv]; exact h1) hn htb
  obtain ⟨a,b,d,r,er,ha,hb,hd⟩ := take3 c (by omega : 3 ≤ u.card) h1
  obtain ⟨x,y,z,l,el,hx,hy,hz⟩ := take3 c (by omega : 3 ≤ v.card) h2
  exact (twoSizes c htu htb g hg h3 a b d x y z (r+l)
    (by rw [e,er,el]; ac_rfl) ha hb hd hx hy hz).elim

open CThree


set_option maxHeartbeats 800000 in
theorem reduce (hc : CountingClaim) : ¬ (type_of% @OMA.S_mo_277883.main) := by
  intro H
  let instF := CThree.factF
  let instK := CThree.fieldF
  obtain ⟨x,hx,_,hn,hu⟩ := H (QuadraticAlgebra ℚ (-6) 1)
    (by rw [CThree.class_three]; decide) 571 (by decide)
  have bij := transfer x hx
  have hs : bal cls (seq (Associates.mk x)) = 1 :=
    (represents (fun p hp => prime_of_normalized_factor p hp)).mpr
      ⟨_,Associates.mk_ne_zero.mpr hx,rfl⟩
  have h : uniform cls (seq (Associates.mk x)) := by
    intro M hm N hn
    obtain ⟨U,hU,rfl⟩ := bij.surjOn hm
    obtain ⟨V,hV,rfl⟩ := bij.surjOn hn
    simpa using hu _ hU _ hV
  obtain ⟨g,hg,h3,hall⟩ := CThree.c3
  exact excluded cls hc h hs g hg h3 hall (bij.ncard_eq.symm.trans hn)
end Blocks

namespace Blocks
open Multiset
variable {α G : Type} [CommGroup G] (c : α → G)

set_option maxHeartbeats 800000 in
lemma monochrome {s : Multiset α} {g : G} (h : ∀ a ∈ s, c a = g) :
    bal c s = g^s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [bal]
  | @cons a s ih =>
    specialize ih (fun x hx => h x (mem_cons_of_mem hx))
    simp only [bal,map_cons,prod_cons,card_cons,pow_succ',h a (mem_cons_self _ _)] at ih ⊢
    rw [ih]

set_option maxHeartbeats 800000 in
lemma atomWeight {g : G} (hg : g ≠ 1) (hc : g^3 = 1) {u v : Multiset α}
    (hu : ∀ a ∈ u, c a = g) (hv : ∀ a ∈ v, c a = g⁻¹) (hv2 : v.card ≤ 2) :
    atom c (u+v) ↔ u.card + 2*v.card = 3 := by
  have he : g⁻¹ = g^2 := by
    apply inv_eq_of_mul_eq_one_right
    rwa [← pow_succ']
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have ho : orderOf g = 3 := orderOf_eq_prime hc hg
  have hbal : bal c (u+v) = 1 ↔ 3 ∣ (u.card + 2*v.card) := by
    rw [bal_add,monochrome c hu,monochrome c hv,he,← pow_mul,← pow_add,
      ← orderOf_dvd_iff_pow_eq_one,ho]
  constructor
  · intro h
    have hd := hbal.mp h.2.1
    have hp := card_pos.mpr h.1
    rw [card_add] at hp
    by_cases h3 : 3 ≤ u.card
    · obtain ⟨a,b,d,r,e,ha,hb,hd⟩ := take3 c h3 hu
      have h0 := h.2.2 {a,b,d} (r+v) (by rw [e,add_assoc]) (by
        simp [bal,ha,hb,hd]
        simpa [pow_succ',sq] using hc)
      have heq := h0.resolve_left (by simp)
      have ht := congrArg card heq
      rw [card_zero,card_add] at ht
      rw [e]
      simp
      omega
    by_cases h2 : u.card = 2 ∧ v.card = 2
    · obtain ⟨a,b,eu⟩ := card_eq_two.mp h2.1
      obtain ⟨d,e,ev⟩ := card_eq_two.mp h2.2
      have ha := hu a (by simp [eu])
      have hd := hv d (by simp [ev])
      have hh := h.2.2 {a,d} {b,e} (by
        rw [eu,ev]
        simp only [insert_eq_cons,← singleton_add]
        ac_rfl) (by simp [bal,ha,hd])
      simp at hh
    omega
  · intro e
    apply simpleAtom
    · rw [card_add]; omega
    · rw [card_add]; omega
    · intro a ha
      rcases mem_add.mp ha with h|h
      · rwa [hu a h]
      · simpa [hv a h] using hg
    · rw [hbal,e]

/- 第一类的符号权重为 1，第二类的标记符号权重为 2。此时每块总权重恰好为 3。 -/
def groups (p : α → Prop) [DecidablePred p] (s : Multiset α) :
    Set (Multiset (Multiset α)) :=
  {M | (∀ b ∈ M, b.card + (b.filter p).card = 3) ∧ M.sum = s}

def No571 : Prop := ∀ (β : Type) (p : β → Prop) [DecidablePred p] (s : Multiset β),
  (s.filter p).card ≤ 2 → (groups p s).ncard ≠ 571

set_option maxHeartbeats 800000 in
lemma counting_of_groups (h : No571) : CountingClaim := by
  classical
  intro β H _ f g hg hc u v hu hv hv2 _
  let p := fun a => f a = g⁻¹
  have hne : g ≠ g⁻¹ := by
    intro e
    rw [pow_succ, sq, eq_inv_iff_mul_eq_one.mp e,one_mul] at hc
    exact hg hc
  have e : (u+v).filter p = v := by
    have eu : u.filter p = 0 := filter_eq_nil.mpr (fun a ha => by dsimp [p]; rw [hu a ha]; exact hne)
    have ev : v.filter p = v := filter_eq_self.mpr hv
    rw [filter_add,eu,ev,zero_add]
  have es : parts f (u+v) = groups p (u+v) := by
    ext M
    simp only [parts,groups,Set.mem_ofPred_eq]
    apply and_congr_left
    intro em
    apply forall_congr'
    intro b
    apply forall_congr'
    intro hb
    have hb' : b ≤ u+v := by
      obtain ⟨Z,rfl⟩ := exists_cons_of_mem hb
      exact Multiset.le_iff_exists_add.mpr ⟨Z.sum,em.symm.trans (sum_cons _ _)⟩
    let a := b.filter (fun y => ¬ p y)
    let d := b.filter p
    have ha : ∀ x ∈ a, f x = g := by
      intro x hx
      obtain ⟨hx,hn⟩ := mem_filter.mp hx
      exact (mem_add.mp (mem_of_le hb' hx)).elim (hu x) (fun h => (hn (hv x h)).elim)
    have hd : ∀ x ∈ d, f x = g⁻¹ := fun x hx => (mem_filter.mp hx).2
    have hdc : d.card ≤ 2 :=
      (card_le_card (filter_le_filter p hb')).trans (e.symm ▸ hv2)
    have eb : a+d = b := (add_comm a d).trans (filter_add_not p b)
    have hiff := atomWeight f hg hc ha hd hdc
    rw [eb] at hiff
    rw [hiff]
    have hh := congrArg card eb
    rw [card_add] at hh
    change a.card + 2*d.card = 3 ↔ b.card + d.card = 3
    omega
  rw [es]
  exact h β p _ (by rwa [e])
end Blocks

namespace Blocks
open Multiset
variable {α : Type} (p : α → Prop) [DecidablePred p]

set_option maxHeartbeats 800000 in
lemma size_groups {s : Multiset α} {M : Multiset (Multiset α)} (h : M ∈ groups p s) :
    s.card + (s.filter p).card = 3*M.card := by
  obtain ⟨h,rfl⟩ := h
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons b M ih =>
    have hb := h b (mem_cons_self _ _)
    specialize ih (fun x hx => h x (mem_cons_of_mem hx))
    rw [sum_cons,card_add,filter_add,card_add,card_cons]
    omega

set_option maxHeartbeats 800000 in
lemma count_bound [DecidableEq α] (a : α) {M : Multiset (Multiset α)}
    (h : ∀ b ∈ M, b.card + (b.filter p).card = 3)
    (hn : replicate 3 a ∉ M) : M.sum.count a + (M.sum.filter p).card ≤ 2*M.card
    ∨ p a := by
  by_cases hp : p a
  · exact Or.inr hp
  left
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons b M ih =>
    have hb := h b (mem_cons_self _ _)
    rw [mem_cons,not_or] at hn
    specialize ih (fun x hx => h x (mem_cons_of_mem hx)) hn.2
    have hf : 2*(b.filter p).card ≤ 3 := by have := card_le_card (filter_le p b); omega
    have hle : b.count a + (b.filter p).card ≤ b.card := by
      have he := congrArg card (filter_add_not p b)
      rw [card_add] at he
      have hc : b.count a ≤ (b.filter (fun y => ¬ p y)).card := by
        have hm := count_le_card a (b.filter (fun y => ¬ p y))
        simpa [count_filter,hp] using hm
      omega
    have hm : b.count a ≤ 2 := by
      by_contra! hg
      exact hn.1 (eq_of_le_of_card_le (le_count_iff_replicate_le.mp hg)
        (by rw [card_replicate]; omega))
    rw [sum_cons,count_add,filter_add,card_add,card_cons]
    omega

set_option maxHeartbeats 800000 in
lemma removeForced [DecidableEq α] {s : Multiset α} (a : α) (ha : ¬ p a) (t : Multiset α)
    (e : s = replicate 3 a + t) (h : 2*s.card < 3*s.count a + (s.filter p).card) :
    (groups p s).ncard = (groups p t).ncard := by
  symm
  apply Set.BijOn.ncard_eq (f := fun M => replicate 3 a ::ₘ M)
  refine ⟨?_,fun _ _ _ _ h => (cons_inj_right _).mp h,?_⟩
  · intro M hm
    refine ⟨?_,by rw [sum_cons,hm.2,e]⟩
    intro b hb
    rcases mem_cons.mp hb with rfl|hb
    · simp [replicate_succ,ha]
    exact hm.1 _ hb
  intro M hm
  have hf : replicate 3 a ∈ M := by
    by_contra hn
    have h' := (count_bound p a hm.1 hn).resolve_right ha
    rw [hm.2] at h'
    have := size_groups p hm
    omega
  obtain ⟨Z,rfl⟩ := exists_cons_of_mem hf
  exact ⟨Z,⟨fun d hd => hm.1 d (mem_cons_of_mem hd),
    add_left_cancel ((sum_cons _ _).symm.trans (hm.2.trans e))⟩,rfl⟩
end Blocks

/- 以下先对任意表 T 证明 passed T 足以排除 571，再由内核验证一个具体的表。
表的两个参数分别是标记符号和普通符号的重数列表，各自按降序排列。 -/
namespace Cert
open Multiset Blocks
abbrev Vec := List ℕ

def normV (ns : Vec) := (ns.filter (· != 0)).insertionSort (· ≥ ·)

/- 若普通符号的最大重数超过其余普通符号总数的两倍加标记数，就必含该符号的纯三元组。
每次删去三个直至达到上界，分组数不变。 -/
def trim (m : Vec) : Vec → Vec
  | [] => []
  | x :: xs =>
    let y := min x (2 * xs.sum + m.sum)
    if y = 0 then [] else y :: xs

abbrev Table := Vec → Vec → ℕ
def readT (T : Table) (m a : Vec) := T m (trim m a)

def ask (T : Table) (j : ℕ) (v : Vec) :=
  readT T (normV (v.take j)) (normV (v.drop j))

def gen : Vec → ℕ → List Vec
  | [], k => if k = 0 then [[]] else []
  | w :: ws, k =>
    (List.range (k / w + 1)).flatMap fun i =>
      (gen ws (k - i*w)).map (i :: ·)

def pats : Vec → List Vec
  | [] => []
  | w :: ws => (gen (w :: ws) (3-w)).map fun v =>
      match v with
      | [] => []
      | n :: t => (n+1) :: t

def fits : Vec → Vec → Bool
  | [], _ => true
  | _ :: _, [] => false
  | n :: ns, x :: xs => decide (n ≤ x) && fits ns xs

/- 固定第一列的符号，枚举含它的所有块。hit 计数至少用到列表中一个块的分组。
先计尾列表命中的分组，再加上包含首块且未命中尾列表的分组，详见 taken_step。 -/
def hit (T : Table) (j : ℕ) : List Vec → Vec → ℕ
  | [], _ => 0
  | b :: bs, s =>
    if s.headD 0 = 0 then 0 else
    hit T j bs s + if fits b s then
      let r := List.zipWith (· - ·) s b
      ask T j r - hit T j bs r
    else 0

def evaluateV (T : Table) (m a : Vec) :=
  let s := m ++ a.reverse
  if s.isEmpty then 1 else
    hit T m.length (pats (List.replicate m.length 2 ++ List.replicate a.length 1)) s

/- 逆转一次删除最大重数符号的操作。添回后，该重数要么超过原最大值，要么与之相等。 -/
def grow : Vec → List Vec
  | [] => [[1]]
  | x :: xs =>
    ((x+1) :: xs) ::
      if x = 1 then [1 :: x :: xs] else
      if x-1 ∈ xs then [x :: x :: xs.erase (x-1)] else []

def kids (a : Vec) := ((grow a).flatMap grow).flatMap grow

/- l 是纯普通三元组的个数。超过重数上界的情形由 oversized 单独处理。
若分组数超过 571，给每个分组添同一个块的单射允许剪枝。深度用尽时返回 false，
所以检查成功也验证了没有漏掉更深的候选。 -/
def visit (T : Table) (m : Vec) : ℕ → ℕ → Vec → Bool
  | 0, _, _ => false
  | r+1, l, a =>
    if 2*l + m.sum < a.headD 0 then true else
    let n := evaluateV T m a
    if 571 < n then true else
    decide (n < 571) && (readT T m a == n) &&
      (kids a).all (visit T m r (l+1))

def passed (T : Table) :=
  visit T [] 81 0 [] &&
  visit T [1] 81 0 [1] &&
  visit T [2] 81 0 [2] && visit T [2] 81 0 [1,1] &&
  visit T [1,1] 81 0 [2] && visit T [1,1] 81 0 [1,1]

variable {α : Type} [DecidableEq α]

def enc (xs : List α) (s : Multiset α) : Vec := xs.map (fun x => s.count x)
def hist (s : Multiset α) := s.dedup.map (fun x => s.count x)
def prof (s : Multiset α) := (hist s).sort (· ≥ ·)

lemma prof_eq (s : Multiset α) : (↑(prof s) : Multiset ℕ) = hist s := sort_eq ..
lemma ordered (s : Multiset α) : (prof s).Pairwise (· ≥ ·) := pairwise_sort ..
lemma mem_prof {s : Multiset α} {n : ℕ} :
    n ∈ prof s ↔ ∃ x ∈ s, s.count x = n := by
  rw [← mem_coe, prof_eq, hist, mem_map]
  simp

lemma mass (s : Multiset α) : (prof s).sum = s.card := by
  rw [← Multiset.sum_coe, prof_eq]
  exact toFinset_sum_count_eq s

lemma positive {s : Multiset α} {n : ℕ} (h : n ∈ prof s) : 0 < n := by
  obtain ⟨x,hx,rfl⟩ := mem_prof.mp h
  exact count_pos.mpr hx

lemma prof_nil {s : Multiset α} : prof s = [] ↔ s = 0 := by
  constructor
  · intro h
    have := mass s
    rw [h,List.sum_nil] at this
    exact card_eq_zero.mp this.symm
  · rintro rfl
    simp [prof,hist]

lemma order_labels (f : α → ℕ) (s : Multiset α) (ns : Vec)
    (e : s.map f = ↑ns) : ∃ xs : List α, ↑xs = s ∧ xs.map f = ns := by
  induction ns generalizing s with
  | nil =>
    rw [coe_nil,map_eq_zero] at e
    exact ⟨[],e.symm,rfl⟩
  | cons n ns ih =>
    obtain ⟨a,ha,h,he⟩ := (map_eq_cons f s ↑ns n).mpr e
    obtain ⟨xs,hxs,eq⟩ := ih _ he
    exact ⟨a :: xs,by rw [← cons_coe,hxs,cons_erase ha],by rw [List.map_cons,h,eq]⟩

lemma labels (s : Multiset α) :
    ∃ xs : List α, xs.Nodup ∧ (∀ a, a ∈ xs ↔ a ∈ s) ∧ enc xs s = prof s := by
  obtain ⟨xs,he,hh⟩ := order_labels (fun x => s.count x) s.dedup (prof s) (prof_eq s).symm
  exact ⟨xs,by rw [← coe_nodup,he]; exact nodup_dedup _,
    fun a => by rw [← mem_coe,he,mem_dedup],hh⟩

lemma norm_enc {xs : List α} {s : Multiset α} (hd : xs.Nodup)
    (hs : ∀ x ∈ s, x ∈ xs) : normV (enc xs s) = prof s := by
  have e : (↑(xs.filter fun x => s.count x != 0) : Multiset α) = s.dedup := by
    apply (Multiset.Nodup.ext (coe_nodup.mpr (hd.filter _)) (nodup_dedup _)).mpr
    intro x
    simp; exact hs x
  unfold normV
  refine List.Perm.eq_of_pairwise' (r := (· ≥ ·)) (List.pairwise_insertionSort _ _) (ordered s) ?_
  apply (List.perm_insertionSort _ _).trans
  apply coe_eq_coe.mp
  rw [prof_eq,hist,← e,map_coe,enc,List.filter_map]
  rfl

variable (p : α → Prop) [DecidablePred p]

def marks (s : Multiset α) := s.filter p
def plain (s : Multiset α) := s.filter (fun x => ¬ p x)
def value (T : Table) (s : Multiset α) := readT T (prof (marks p s)) (prof (plain p s))
def wt (s : Multiset α) := s.card + (marks p s).card
def weight (a : α) : ℕ := if p a then 2 else 1

omit [DecidableEq α] in
lemma splitS (s : Multiset α) : marks p s + plain p s = s := filter_add_not _ _
omit [DecidableEq α] in
lemma wt_add (s t : Multiset α) : wt p (s+t) = wt p s + wt p t := by
  simp only [wt,marks,filter_add,card_add]
  omega

lemma cols {xs : List α} {s : Multiset α} (h : ∀ x ∈ xs, p x) :
    enc xs s = enc xs (marks p s) := by
  apply List.map_congr_left
  intro a ha
  exact (count_filter_of_pos (h a ha)).symm

omit [DecidableEq α] in
lemma weights_const {xs : List α} {n : ℕ} (h : ∀ x ∈ xs, weight p x = n) :
    xs.map (weight p) = List.replicate xs.length n := by
  rw [List.map_congr_left h]
  simp

lemma layout (T : Table) (s : Multiset α) :
    let m := prof (marks p s)
    let a := prof (plain p s)
    ∃ xs : List α, xs.Nodup ∧ (∀ x, x ∈ xs ↔ x ∈ s) ∧
      enc xs s = m ++ a.reverse ∧
      xs.map (weight p) = List.replicate m.length 2 ++ List.replicate a.length 1 ∧
      ∀ t ≤ s, ask T m.length (enc xs t) = value p T t := by
  dsimp only
  obtain ⟨ys,hy,ey,dy⟩ := labels (marks p s)
  obtain ⟨zs,hz,ez,dz⟩ := labels (plain p s)
  have hy' (x) (h : x ∈ ys) : p x := (mem_filter.mp ((ey x).mp h)).2
  have hz' (x) (h : x ∈ zs) : ¬ p x := (mem_filter.mp ((ez x).mp h)).2
  have ly : (prof (marks p s)).length = ys.length := by rw [← dy,enc,List.length_map]
  have lz : (prof (plain p s)).length = zs.length := by rw [← dz,enc,List.length_map]
  refine ⟨ys ++ zs.reverse,List.nodup_append.mpr ⟨hy,(List.nodup_reverse.mpr hz),?_⟩,?_,?_,?_,?_⟩
  · intro x h y k eq; subst y; exact hz' x (List.mem_reverse.mp k) (hy' x h)
  · intro x
    rw [List.mem_append,List.mem_reverse,ey,ez,← mem_add,splitS]
  · rw [show enc (ys ++ zs.reverse) s = enc ys s ++ (enc zs s).reverse by
      simp only [enc,List.map_append,List.map_reverse],cols p hy',cols (fun x => ¬ p x) hz',dy]
    exact congrArg (fun v => prof (marks p s) ++ v.reverse) dz
  · rw [List.map_append,weights_const p (n := 2) (xs := ys)
       (fun x h => by simp [weight,hy' x h]),
       weights_const p (n := 1) (xs := zs.reverse)
       (fun x h => by simp [weight,hz' x (List.mem_reverse.mp h)]),ly,lz,List.length_reverse]
  · intro t ht
    rw [ask,ly,show enc (ys ++ zs.reverse) t = enc ys t ++ enc zs.reverse t by
      simp only [enc,List.map_append]]
    have el : (enc ys t).length = ys.length := List.length_map _
    rw [← el,List.take_left,List.drop_left,cols p hy',
      cols (fun x => ¬ p x) (xs := zs.reverse) (fun x h => hz' x (List.mem_reverse.mp h)),
      norm_enc hy, norm_enc (List.nodup_reverse.mpr hz)]
    · rfl
    · exact fun x h => List.mem_reverse.mpr ((ez x).mpr (mem_of_le (filter_le_filter _ ht) h))
    · exact fun x h => (ey x).mpr (mem_of_le (filter_le_filter _ ht) h)

def dotV : Vec → Vec → ℕ
  | i :: is, w :: ws => i*w + dotV is ws
  | _, _ => 0

lemma gen_spec (ws ns : Vec) (k : ℕ) (hw : ∀ w ∈ ws, 0 < w) :
    ns ∈ gen ws k ↔ ns.length = ws.length ∧ dotV ns ws = k := by
  induction ws generalizing ns k with
  | nil =>
    cases ns <;> by_cases h : k = 0 <;> simp [gen,dotV,h,Ne.symm]
  | cons w ws ih =>
    have hw' := hw w (by simp)
    cases ns with
    | nil => simp [gen]
    | cons n ns =>
      simp only [gen,List.mem_flatMap,List.mem_range,List.mem_map,List.cons.injEq,
        List.length_cons,Nat.succ.injEq,dotV]
      constructor
      · rintro ⟨i,hi,t,ht,rfl,rfl⟩
        obtain ⟨h1,h2⟩ := (ih _ _ (fun a ha => hw a (by simp [ha]))).mp ht
        have := (Nat.le_div_iff_mul_le hw').mp (show i ≤ k / w by omega)
        exact ⟨h1,by omega⟩
      · rintro ⟨h1,h2⟩
        exact ⟨n,Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hw').mpr (by omega)),
          ns,(ih _ _ (fun a ha => hw a (by simp [ha]))).mpr ⟨h1,by omega⟩,rfl,rfl⟩

lemma gen_nodup (ws : Vec) (k : ℕ) : (gen ws k).Nodup := by
  induction ws generalizing k with
  | nil => simp only [gen]; split <;> simp
  | cons w ws ih =>
    rw [gen,List.nodup_flatMap]
    refine ⟨fun i _ => (ih _).map (fun a b e => (List.cons.inj e).2),?_⟩
    apply List.nodup_range.imp
    intro i j hij t hi hj
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨b,_,e⟩ := List.mem_map.mp hj
    exact hij (List.cons.inj e).1.symm

lemma pats_nodup (ws : Vec) : (pats ws).Nodup := by
  cases ws with
  | nil => simp [pats]
  | cons w ws =>
    rw [pats]
    apply (gen_nodup _ _).map
    intro a b h
    cases a <;> cases b <;> simp_all

lemma pats_spec (ws ns : Vec) (hw : ∀ w ∈ ws, 0 < w ∧ w ≤ 2) :
    ns ∈ pats ws ↔ ns.length = ws.length ∧ dotV ns ws = 3 ∧ 0 < ns.headD 0 := by
  cases ws with
  | nil => cases ns <;> simp [pats,dotV]
  | cons w ws =>
    have hw' := (hw w (by simp)).2
    rw [pats,List.mem_map]
    constructor
    · rintro ⟨t,h,rfl⟩
      obtain ⟨hl,he⟩ := (gen_spec _ _ _ (fun x hx => (hw x hx).1)).mp h
      cases t with
      | nil => simp at hl
      | cons n t =>
        simp only [List.length_cons,dotV,Nat.succ_mul,List.headD_cons] at *
        omega
    · rintro ⟨hl,he,hp⟩
      cases ns with
      | nil => simp at hp
      | cons n ns =>
        cases n with
        | zero => simp at hp
        | succ n =>
          refine ⟨n :: ns,(gen_spec _ _ _ (fun x hx => (hw x hx).1)).mpr ⟨hl,?_⟩,rfl⟩
          simp only [dotV,Nat.succ_mul] at *
          omega

def supp (xs : List α) (s : Multiset α) := ∀ x ∈ s, x ∈ xs

lemma realizeV (xs : List α) (hd : xs.Nodup) (ns : Vec) (h : ns.length = xs.length) :
    ∃ s : Multiset α, supp xs s ∧ enc xs s = ns := by
  induction xs generalizing ns with
  | nil =>
    simp only [List.length_nil,List.length_eq_zero_iff] at h
    exact ⟨0,by simp [supp],h.symm⟩
  | cons x xs ih =>
    cases ns with
    | nil => simp at h
    | cons n ns =>
      obtain ⟨hne,hd⟩ := List.nodup_cons.mp hd
      obtain ⟨s,hs,es⟩ := ih hd ns (by simpa using h)
      refine ⟨replicate n x + s,?_,?_⟩
      · intro a ha
        rcases mem_add.mp ha with ha | ha
        · exact List.mem_cons.mpr (.inl (eq_of_mem_replicate ha))
        exact List.mem_cons.mpr (.inr (hs a ha))
      · have hx : s.count x = 0 := count_eq_zero.mpr (fun ha => hne (hs x ha))
        rw [enc,List.map_cons,count_add,count_replicate_self,hx,add_zero,← es]
        congr 1
        apply List.map_congr_left
        intro a ha
        have hax : a ≠ x := by rintro rfl; contradiction
        simp [count_replicate,hax.symm]

lemma fits_enc {xs : List α} {b s : Multiset α} (hb : supp xs b) :
    fits (enc xs b) (enc xs s) = true ↔ b ≤ s := by
  have aux (ys : List α) :
      fits (enc ys b) (enc ys s) = true ↔ ∀ x ∈ ys, b.count x ≤ s.count x := by
    induction ys with
    | nil => simp [enc,fits]
    | cons y ys ih => simp [enc,fits] at ih ⊢; simp [ih]
  rw [aux, le_iff_count]
  exact ⟨fun h x => if hx : x ∈ b then h _ (hb x hx) else
    by rw [count_eq_zero.mpr hx]; omega,fun h x _ => h x⟩

lemma enc_inj {xs : List α} {b s : Multiset α} (hb : supp xs b) (hs : supp xs s)
    (h : enc xs b = enc xs s) : b = s := by
  apply le_antisymm
  · rw [← fits_enc hb,h, fits_enc hs]
  · rw [← fits_enc hs,h, fits_enc hs]

lemma enc_sub (xs : List α) (s b : Multiset α) :
    List.zipWith (· - ·) (enc xs s) (enc xs b) = enc xs (s-b) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [enc,List.map_cons,List.zipWith_cons_cons,count_sub] at *
    rw [ih]

lemma dot_enc (xs : List α) (hd : xs.Nodup) (s : Multiset α) (hs : supp xs s) :
    dotV (enc xs s) (xs.map (weight p)) = wt p s := by
  have form (ys : List α) :
      dotV (enc ys s) (ys.map (weight p)) =
        (ys.map (fun a => s.count a + (marks p s).count a)).sum := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [enc,List.map_cons,List.sum_cons,dotV] at *
      rw [ih]
      by_cases hy : p y <;> simp [marks,weight,count_filter,hy]
      omega
  rw [form]
  let U : Finset α := ⟨xs,coe_nodup.mpr hd⟩
  change (∑ x ∈ U, (s.count x + (marks p s).count x)) = _
  rw [Finset.sum_add_distrib,Multiset.sum_count_eq_card (s := U) (m := s) hs,
    Multiset.sum_count_eq_card (s := U) (m := marks p s) (fun x h => hs x (mem_filter.mp h).1)]
  rfl

def taken (xs : List α) (bs : List Vec) (s : Multiset α) :=
  {M ∈ groups p s | ∃ b ∈ M, enc xs b ∈ bs}

omit [DecidableEq α] in
lemma b_le {s : Multiset α} {M : Multiset (Multiset α)} (h : M ∈ groups p s)
    {b} (hb : b ∈ M) : b ≤ s := by
  obtain ⟨Z,rfl⟩ := exists_cons_of_mem hb
  exact Multiset.le_iff_exists_add.mpr ⟨Z.sum,h.2.symm.trans (sum_cons _ _)⟩

omit [DecidableEq α] in
lemma extendG {s b t : Multiset α} (e : s = b+t) (h : wt p b = 3) :
    Set.MapsTo (fun M => b ::ₘ M) (groups p t) (groups p s) := by
  intro M hM
  refine ⟨?_,by rw [sum_cons,hM.2,e]⟩
  intro a ha
  rcases mem_cons.mp ha with rfl|ha
  · exact h
  exact hM.1 _ ha

def low (s : Multiset α) := (groups p s).Finite ∧ (groups p s).ncard ≤ 571

lemma smaller {s b t : Multiset α} (e : s = b+t) (h : wt p b = 3)
    (hl : low p s) : low p t := by
  have hi : Function.Injective (fun M : Multiset (Multiset α) => b ::ₘ M) :=
    fun _ _ hh => (cons_inj_right _).mp hh
  have hm := extendG p e h
  exact ⟨hl.1.of_injOn hm hi.injOn,(Set.ncard_le_ncard_of_injOn _ hm hi.injOn hl.1).trans hl.2⟩

lemma taken_step {xs : List α} {b s : Multiset α} {bs : List Vec}
    (hs : supp xs s) (hl : low p s) (hb : supp xs b) (hw : wt p b = 3)
    (hn : enc xs b ∉ bs) :
    (taken p xs (enc xs b :: bs) s).ncard =
      (taken p xs bs s).ncard + if b ≤ s then
       (groups p (s-b)).ncard - (taken p xs bs (s-b)).ncard else 0 := by
  let A := taken p xs (enc xs b :: bs) s
  let B := taken p xs bs s
  have sub : B ⊆ A := by
    rintro M ⟨hm,d,hd,h⟩
    exact ⟨hm,d,hd,List.mem_cons.mpr (.inr h)⟩
  have bf : B.Finite := hl.1.subset fun _ h => h.1
  have getB (M) (h : M ∈ A \ B) : b ∈ M := by
    obtain ⟨⟨hm,d,hd,hd'⟩,h2⟩ := h
    rcases List.mem_cons.mp hd' with he|he
    · have hd0 : supp xs d := fun x hx => hs _ (mem_of_le (b_le p hm hd) hx)
      rwa [← enc_inj hd0 hb he]
    exact (h2 ⟨hm,d,hd,he⟩).elim
  have add := Set.ncard_sdiff_add_ncard_of_subset sub (hl.1.subset (show A ⊆ groups p s from fun _ h => h.1))
  change A.ncard = B.ncard + _
  rw [← add,add_comm]
  congr 1
  split
  next h =>
    have e := (add_tsub_cancel_of_le h).symm
    have lt := smaller p e hw hl
    rw [← Set.ncard_sdiff (show taken p xs bs (s-b) ⊆ groups p (s-b) from fun _ h => h.1)
        (lt.1.subset (fun _ h => h.1))]
    symm
    apply Set.BijOn.ncard_eq (f := fun M => b ::ₘ M)
    refine ⟨?_,fun _ _ _ _ eq => (cons_inj_right _).mp eq,?_⟩
    · rintro M ⟨hm,hnot⟩
      refine ⟨⟨extendG p e hw hm,b,mem_cons_self _ _,List.mem_cons_self⟩,?_⟩
      rintro ⟨_,d,hd,he⟩
      rcases mem_cons.mp hd with rfl|hd
      · contradiction
      exact hnot ⟨hm,d,hd,he⟩
    · intro M hM
      obtain ⟨N,rfl⟩ := exists_cons_of_mem (getB M hM)
      have hg := hM.1.1
      refine ⟨N,⟨⟨fun a ha => hg.1 _ (mem_cons_of_mem ha),?_⟩,?_⟩,rfl⟩
      · exact add_left_cancel ((sum_cons _ _).symm.trans (hg.2.trans e))
      · rintro ⟨_,d,hd,he⟩
        exact hM.2 ⟨hg,d,mem_cons_of_mem hd,he⟩
  next h =>
    have : A \ B = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun M hM => h (b_le p hM.1.1 (getB M hM)))
    rw [this,Set.ncard_empty]

lemma pattern {xs : List α} (hd : xs.Nodup) {x : α} {ys : List α}
    (e : xs = x :: ys) {b : Multiset α} (hb : supp xs b) :
    enc xs b ∈ pats (xs.map (weight p)) ↔ wt p b = 3 ∧ x ∈ b := by
  rw [pats_spec, dot_enc p xs hd b hb]
  · simp [enc,e,count_pos]
  · intro w hw
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hw
    unfold weight
    split <;> decide

set_option maxHeartbeats 800000 in
lemma hit_correct (T : Table) (j : ℕ) (x : α) (ys : List α)
    (hd : (x :: ys).Nodup) (bs : List Vec) (hn : bs.Nodup)
    (hp : ∀ v ∈ bs, v ∈ pats ((x :: ys).map (weight p)))
    (s : Multiset α) (hs : supp (x :: ys) s) (hl : low p s)
    (ih : ∀ t < s, low p t → 3 ∣ wt p t → ask T j (enc (x :: ys) t) = (groups p t).ncard)
    (hw : 3 ∣ wt p s) :
    hit T j bs (enc (x :: ys) s) = (taken p (x :: ys) bs s).ncard := by
  induction bs generalizing s with
  | nil => simp [hit,taken]
  | cons v bs recH =>
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hn
    have hv := hp v List.mem_cons_self
    have hvlen := ((pats_spec _ _ (by
      intro w h
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
      unfold weight
      split <;> decide)).mp hv).1
    rw [List.length_map] at hvlen
    obtain ⟨b,hb,rfl⟩ := realizeV _ hd v hvlen
    obtain ⟨hwt,hx⟩ := (pattern p hd rfl hb).mp hv
    have hp' := fun v h => hp v (List.mem_cons.mpr (.inr h))
    rw [hit]
    split
    next hz =>
      have hx0 : x ∉ s := count_eq_zero.mp hz
      have ht : taken p (x :: ys) (enc (x :: ys) b :: bs) s = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro M ⟨hm,d,hd',he⟩
        have hle := b_le p hm hd'
        have suppd : supp (x :: ys) d := fun a ha => hs a (mem_of_le hle ha)
        exact hx0 (mem_of_le hle (((pattern p hd rfl suppd).mp (hp _ he)).2))
      rw [ht,Set.ncard_empty]
    next =>
      rw [taken_step p hs hl hb hwt hne,recH hnd hp' s hs hl ih hw]
      simp only [fits_enc hb]
      split
      next h =>
        have e : s = b + (s-b) := (add_tsub_cancel_of_le h).symm
        have hlt : s-b < s := by
          conv => rhs; rw [e,add_comm]
          exact lt_add_of_pos_right _ (pos_iff_ne_zero.mpr (by intro he; simp [he] at hx))
        have hl' := smaller p e hwt hl
        have hw' : 3 ∣ wt p (s-b) := by
          rw [e,wt_add,hwt] at hw
          omega
        rw [enc_sub,ih _ hlt hl' hw',recH hnd hp' _ (fun a ha => hs a (mem_of_le hlt.le ha)) hl'
          (fun t ht => ih t (ht.trans hlt)) hw']
      next => rfl

lemma evaluate_correct (T : Table) (s : Multiset α) (hl : low p s) (hw : 3 ∣ wt p s)
    (ih : ∀ t < s, low p t → 3 ∣ wt p t → value p T t = (groups p t).ncard) :
    evaluateV T (prof (marks p s)) (prof (plain p s)) = (groups p s).ncard := by
  obtain ⟨xs,hd,he,hs,hws,hq⟩ := layout p T s
  unfold evaluateV
  dsimp only
  rw [← hs,← hws]
  cases xs with
  | nil =>
    have hz : s = 0 := eq_zero_of_forall_notMem (fun x h => by simpa using (he x).mpr h)
    subst s
    have e : groups p 0 = {0} := by
      ext M
      constructor
      · intro hm
        have := size_groups p hm
        simp at this
        simpa using this
      · rintro (rfl : M = 0)
        simp [groups]
    rw [e,Set.ncard_singleton]
    rfl
  | cons x ys =>
    have hx : x ∈ s := (he x).mp List.mem_cons_self
    have e : taken p (x :: ys) (pats ((x :: ys).map (weight p))) s = groups p s := by
      refine Set.Subset.antisymm (fun _ h => h.1) ?_
      intro M hm
      obtain ⟨b,hb,hxb⟩ := member_sum (M := M) (x := x) (by rwa [hm.2])
      have hb' : supp (x :: ys) b := fun a ha => (he a).mpr (mem_of_le (b_le p hm hb) ha)
      exact ⟨hm,b,hb,(pattern p hd rfl hb').mpr ⟨hm.1 b hb,hxb⟩⟩
    rw [if_neg (by simp [enc]), hit_correct p T _ x ys hd _ (pats_nodup _) (fun _ h => h)
      s (fun x h => (he x).mpr h) hl (fun t ht l w => (hq t ht.le).trans (ih t ht l w)) hw,e]

lemma peelHist {x : α} {t : Multiset α} (hx : x ∉ t) {n : ℕ} (hn : 0 < n) :
    hist (replicate n x + t) = n ::ₘ hist t := by
  have e : (replicate n x + t).dedup = x ::ₘ t.dedup := by
    apply (Multiset.Nodup.ext (nodup_dedup _) (nodup_cons.mpr
      ⟨by simpa using hx,nodup_dedup _⟩)).mpr
    intro y
    simp [mem_replicate,hn.ne']
  rw [hist,e,map_cons,count_add,count_replicate_self,count_eq_zero.mpr hx,add_zero]
  congr 1
  apply Multiset.map_congr rfl
  intro y hy
  have hxy : x ≠ y := by rintro rfl; exact hx (mem_dedup.mp hy)
  simp [count_replicate,hxy]

lemma peelProf {x : α} {t : Multiset α} (hx : x ∉ t) {n : ℕ} (hn : 0 < n)
    (ht : ∀ a, t.count a ≤ n) : prof (replicate n x + t) = n :: prof t := by
  rw [prof,peelHist hx hn,sort_cons]
  · rfl
  intro b hb
  obtain ⟨a,_,rfl⟩ := mem_map.mp hb
  exact ht a

lemma top_exists (s : Multiset α) (hs : 0 < s.card) :
    ∃ x ∈ s, ∀ y, s.count y ≤ s.count x := by
  have hne := prof_nil.not.mpr (card_pos.mp hs)
  obtain ⟨n,t,he⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨x,hx,ex⟩ := mem_prof.mp (show n ∈ prof s by simp [he])
  refine ⟨x,hx,?_⟩
  intro y
  by_cases hy : y ∈ s
  · have hi := (mem_prof (s := s)).mpr ⟨y,hy,rfl⟩
    have hd := ordered s
    rw [he,List.pairwise_cons] at hd
    rw [he,List.mem_cons] at hi
    rw [ex]
    exact hi.elim le_of_eq (hd.1 _)
  simp [hy]

lemma separate (x : α) (s : Multiset α) :
    ∃ t, x ∉ t ∧ s = replicate (s.count x) x + t := by
  refine ⟨s.filter (fun y => ¬ x = y),by simp,?_⟩
  rw [← Multiset.filter_eq,filter_add_not]

lemma lift_grow {x : α} {t : Multiset α} (hx : x ∉ t) (n : ℕ)
    (ht : ∀ a, t.count a ≤ n+1) :
    (n+1) :: prof t ∈ grow (prof (replicate n x + t)) := by
  by_cases h : ∀ a, t.count a ≤ n
  · cases n with
    | zero =>
      have he : t = 0 := le_zero_iff.mp (le_iff_count.mpr (by simpa using h))
      simp [he,prof,hist,grow]
    | succ n =>
      rw [peelProf hx (by omega) h,grow]
      exact List.mem_cons_self
  push Not at h
  obtain ⟨y,hy⟩ := h
  have e : t.count y = n+1 := by have := ht y; omega
  have hy' := count_pos.mp (show 0 < t.count y by omega)
  obtain ⟨u,huy,eu⟩ := separate y t
  rw [e] at eu
  have sub : u ≤ t := Multiset.le_iff_exists_add.mpr ⟨_,eu.trans (add_comm _ _)⟩
  have et : prof t = (n+1) :: prof u := by
    rw [eu,peelProf huy (by omega) (fun a => (count_le_of_le a sub).trans (ht a))]
  cases n with
  | zero => simp [et,grow]
  | succ n =>
    let v := replicate (n+1) x + u
    have tx : x ∉ u := fun h => hx (mem_of_le sub h)
    have ne : x ≠ y := by rintro rfl; contradiction
    have vy : y ∉ v := by simp [v,mem_replicate,huy,ne.symm]
    have ev : replicate (n+1) x + t = replicate (n+1+1) y + v := by
      rw [eu]; unfold v; ac_rfl
    have cv (a) : v.count a ≤ n+1+1 := by
      by_cases ha : x = a
      · subst a; simp [v,tx]
      · simp only [v,count_add,count_replicate,if_neg ha,zero_add]
        exact (count_le_of_le a sub).trans (ht a)
    have eh : (↑(prof v) : Multiset ℕ) = (n+1) ::ₘ hist u := by
      rw [prof_eq]; exact peelHist tx (by omega)
    have hv : n+1 ∈ prof v := by rw [← mem_coe,eh]; simp
    have erase : (prof v).erase (n+1) = prof u := by
      apply List.Perm.eq_of_pairwise' ((ordered v).sublist List.erase_sublist) (ordered u)
      apply coe_eq_coe.mp
      rw [← coe_erase,eh,erase_cons_head,prof_eq]
    rw [et,ev,peelProf vy (by omega) cv,grow]
    simp [hv,erase]

lemma down {s : Multiset α} (hs : 0 < s.card) :
    ∃ x t, s = x ::ₘ t ∧ (∀ y, s.count y ≤ s.count x) ∧ prof s ∈ grow (prof t) := by
  obtain ⟨x,hx,hm⟩ := top_exists s hs
  obtain ⟨t,ht,e⟩ := separate x s
  obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero (count_ne_zero.mpr hx)
  rw [en] at e
  have sub : t ≤ s := Multiset.le_iff_exists_add.mpr ⟨_,e.trans (add_comm _ _)⟩
  have hh (a) := (count_le_of_le a sub).trans ((hm a).trans_eq en)
  refine ⟨x,replicate n x + t,by rw [e,replicate_succ,cons_add],hm,?_⟩
  rw [e,peelProf ht (by omega) hh]
  exact lift_grow ht n hh

lemma count_pair (t : Multiset α) (a x : α) (h : x ≠ a) :
    t.count a + t.count x ≤ t.card := by
  have e := congrArg card (filter_add_not (x = ·) t)
  rw [card_add,← count_eq_card_filter_eq] at e
  have hl := count_le_card a (t.filter (fun y => ¬ x = y))
  rw [count_filter_of_pos (by exact h)] at hl
  omega

set_option maxHeartbeats 600000 in
lemma down3 (s : Multiset α) (l k : ℕ) (hs : s.card = 3*(l+1)+k)
    (hm : ∀ a, s.count a ≤ 2*(l+1)+k) :
    ∃ b t, s = b + t ∧ b.card = 3 ∧ t.card = 3*l+k ∧
      (∀ a, t.count a ≤ 2*l+k) ∧ prof s ∈ kids (prof t) := by
  obtain ⟨x,u,ex,hx,gx⟩ := down (s := s) (by omega)
  rw [ex,card_cons] at hs
  obtain ⟨y,v,ey,hy,gy⟩ := down (s := u) (by omega)
  rw [ey,card_cons] at hs
  obtain ⟨z,t,ez,hz,gz⟩ := down (s := v) (by omega)
  rw [ez,card_cons] at hs
  refine ⟨{x,y,z},t,by rw [ex,ey,ez]; simp,by simp,by omega,?_,
    List.mem_flatMap.mpr ⟨_,List.mem_flatMap.mpr ⟨_,gz,gy⟩,gx⟩⟩
  intro a
  by_cases hza : z = a
  · subst z
    by_cases hya : y = a
    · subst y
      by_cases hxa : x = a
      · subst x
        specialize hm a
        rw [ex,ey,ez,count_cons_self,count_cons_self,count_cons_self] at hm
        omega
      · have := count_pair t a x hxa
        specialize hx a
        simp only [ex,ey,ez,count_cons_self,count_cons_of_ne hxa,count_cons_of_ne (Ne.symm hxa)] at hx
        omega
    · have := count_pair t a y hya
      specialize hy a
      simp only [ey,ez,count_cons_self,count_cons_of_ne hya,count_cons_of_ne (Ne.symm hya)] at hy
      omega
  · have := count_pair t a z hza
    specialize hz a
    simp only [ez,count_cons_self,count_cons_of_ne (Ne.symm hza)] at hz
    omega

lemma smallProf {s : Multiset α} (h : s.card ≤ 2) :
    (s.card = 0 ∧ prof s = []) ∨ (s.card = 1 ∧ prof s = [1]) ∨
    (s.card = 2 ∧ (prof s = [2] ∨ prof s = [1,1])) := by
  have hm := mass s
  have hp : ∀ a ∈ prof s, 0 < a := fun _ ha => positive ha
  generalize prof s = v at *
  cases v with
  | nil => simp at hm; simp [hm.symm]
  | cons a t =>
    simp only [List.forall_mem_cons,List.sum_cons] at hm hp
    cases t with
    | nil =>
      simp only [List.sum_nil] at hm
      rcases hp with ⟨ha,_⟩
      rcases (show a = 1 ∨ a = 2 by omega) with rfl|rfl <;> simp <;> omega
    | cons b u =>
      simp only [List.forall_mem_cons,List.sum_cons] at hm hp
      obtain ⟨ha,hb,h⟩ := hp
      have hu : u = [] := by
        cases u with
        | nil => rfl
        | cons c v =>
          have := h c List.mem_cons_self
          rw [List.sum_cons] at hm
          omega
      exact .inr (.inr ⟨by omega,.inr (by rw [show a = 1 by omega,show b = 1 by omega,hu])⟩)

lemma root {T : Table} (ok : passed T = true) (u v : Multiset α)
    (hk : v.card ≤ 2) (hs : u.card = v.card) :
    visit T (prof v) 81 0 (prof u) = true := by
  simp only [passed,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := ok
  rcases smallProf hk with ⟨h,hv⟩|⟨h,hv⟩|⟨h,hv|hv⟩ <;>
    rcases smallProf (hs.trans_le hk) with ⟨h',hu⟩|⟨h',hu⟩|⟨h',hu|hu⟩ <;>
    first | omega | (rw [hv,hu]; assumption)

def bounded (s : Multiset α) (l : ℕ) :=
  (plain p s).card = 3*l + (marks p s).card ∧
  ∀ a, (plain p s).count a ≤ 2*l + (marks p s).card

/- 对原多重集作强归纳。只要分组数至多为 571，就同时证明表值正确、分组数严格小于
571，以及满足上界时所有子节点都已通过检查。每次查表都对应一个更小的多重集。 -/
def Good (T : Table) (s : Multiset α) :=
  value p T s = (groups p s).ncard ∧ (groups p s).ncard < 571 ∧
  ∀ l, bounded p s l → ∀ d ∈ kids (prof (plain p s)),
    visit T (prof (marks p s)) (80-l) (l+1) d = true

lemma stripPlain (s b u : Multiset α) (e : plain p s = b + u) :
    ∃ t, s = b + t ∧ plain p t = u ∧ marks p t = marks p s ∧ wt p b = b.card := by
  have zero : (plain p s).filter p = 0 :=
    filter_eq_nil.mpr (fun _ h => (mem_filter.mp h).2)
  rw [e,filter_add,add_eq_zero] at zero
  refine ⟨marks p s + u,?_,?_,?_,by simp [wt,marks,zero.1]⟩
  · have := splitS p s
    rw [e] at this
    exact this.symm.trans (by ac_rfl)
  · have hv : (marks p s).filter (fun x => ¬ p x) = 0 :=
      filter_eq_nil.mpr (fun _ h => not_not.mpr (mem_filter.mp h).2)
    rw [plain,filter_add,hv,zero_add,filter_eq_self]
    exact filter_eq_nil.mp zero.2
  · change (marks p s + u).filter p = _
    rw [filter_add,zero.2,add_zero,filter_eq_self]
    exact fun _ h => (mem_filter.mp h).2

omit [DecidableEq α] in
lemma shrink {s b t : Multiset α} (e : s = b + t) (h : wt p b = 3) :
    t < s := by
  have hb : b ≠ 0 := by intro he; simp [he,wt,marks] at h
  rw [e,add_comm]
  exact lt_add_of_pos_right _ (pos_iff_ne_zero.mpr hb)

omit [DecidableEq α] in
lemma mark_le {s t : Multiset α} (ht : t ≤ s) :
    (marks p t).card ≤ (marks p s).card := card_le_card (filter_le_filter p ht)

lemma reach {T : Table} (ok : passed T = true) (s : Multiset α)
    (hl : low p s) (hk : (marks p s).card ≤ 2) (hw : 3 ∣ wt p s)
    (ih : ∀ t < s, low p t → 3 ∣ wt p t → Good p T t)
    (l : ℕ) (hb : bounded p s l) :
    visit T (prof (marks p s)) (81-l) l (prof (plain p s)) = true := by
  cases l with
  | zero => exact root ok _ _ hk (by simpa using hb.1)
  | succ l =>
    obtain ⟨b,u,eu,hb3,hu,hc,hg⟩ := down3 _ l _ hb.1 hb.2
    obtain ⟨t,e,et,em,hwt⟩ := stripPlain p s b u eu
    rw [hb3] at hwt
    have ht : 3 ∣ wt p t := by rw [e,wt_add,hwt] at hw; omega
    have hh := (ih t (shrink p e hwt) (smaller p e hwt hl) ht).2.2 l
    rw [bounded,et,em] at hh
    rw [show 81-(l+1) = 80-l by omega]
    exact hh ⟨hu,hc⟩ _ hg

lemma capped {T : Table} (ok : passed T = true) (s : Multiset α)
    (hl : low p s) (hk : (marks p s).card ≤ 2) (hw : 3 ∣ wt p s)
    (ih : ∀ t < s, low p t → 3 ∣ wt p t → Good p T t)
    (l : ℕ) (hb : bounded p s l) : Good p T s := by
  have hr := reach p ok s hl hk hw ih l hb
  have hhead : (prof (plain p s)).headD 0 ≤ 2*l+(prof (marks p s)).sum := by
    rw [mass]
    cases he : prof (plain p s) with
    | nil => simp
    | cons a t =>
      obtain ⟨x,_,hx⟩ := mem_prof.mp (show a ∈ prof (plain p s) by simp [he])
      exact hx ▸ hb.2 x
  have heval := evaluate_correct p T s hl hw (fun t ht h w => (ih t ht h w).1)
  cases he : 81-l with
  | zero => rw [he,visit] at hr; contradiction
  | succ r =>
    rw [he,visit,if_neg (not_lt.mpr hhead)] at hr
    simp only [heval,if_neg (not_lt.mpr hl.2),Bool.and_eq_true,decide_eq_true_eq,
      beq_iff_eq,List.all_eq_true] at hr
    refine ⟨hr.1.2,hr.1.1,?_⟩
    intro i hi
    have eq : i = l := by have := hi.1; have := hb.1; omega
    rw [eq,show 80-l = r by omega]
    exact hr.2

lemma trim_large (m : Vec) {x : α} {r : Multiset α} (hx : x ∉ r)
    (n : ℕ) (hn : 2*r.card + m.sum ≤ n) :
    trim m (prof (replicate n x + r)) =
      (if 2*r.card + m.sum = 0 then [] else (2*r.card + m.sum) :: prof r) := by
  by_cases h : n = 0
  · have h0 : r = 0 := card_eq_zero.mp (by omega)
    have hm : m.sum = 0 := by omega
    simp [h,h0,hm,prof,hist,trim]
  rw [peelProf hx (by omega) (fun a => (count_le_card a r).trans (by omega)),trim,mass,min_eq_right hn]

lemma oversized {T : Table} (s : Multiset α)
    (hl : low p s) (hw : 3 ∣ wt p s)
    (ih : ∀ t < s, low p t → 3 ∣ wt p t → Good p T t)
    (l : ℕ) (hs : (plain p s).card = 3*l + (marks p s).card)
    (x : α) (hx : 2*l + (marks p s).card < (plain p s).count x) : Good p T s := by
  have hxp : ¬p x := (mem_filter.mp (count_pos.mp
    (show 0 < (plain p s).count x by omega))).2
  let n := (plain p s).count x - 3
  obtain ⟨r,hr,er⟩ := separate x (plain p s)
  have hsize := congrArg card er
  rw [card_add,card_replicate] at hsize
  have he : (plain p s).count x = 3+n := by dsimp [n]; omega
  have hn : 2*r.card + (prof (marks p s)).sum ≤ n := by rw [mass]; omega
  have exp : plain p s = replicate 3 x + (replicate n x + r) := by
    rw [he,replicate_add,add_assoc] at er
    exact er
  obtain ⟨t,e,et,em,hw3⟩ := stripPlain p s _ _ exp
  rw [card_replicate] at hw3
  have hd : 3 ∣ wt p t := by rw [e,wt_add,hw3] at hw; omega
  obtain ⟨hv,hi,_⟩ := ih t (shrink p e hw3) (smaller p e hw3 hl) hd
  have eq : (groups p s).ncard = (groups p t).ncard := by
    apply removeForced p x hxp t e
    have ha := congrArg card (splitS p s)
    rw [card_add] at ha
    have hc : (plain p s).count x = s.count x := count_filter_of_pos hxp
    change 2*s.card < 3*s.count x + (marks p s).card
    omega
  refine ⟨?_,by omega,?_⟩
  · rw [eq,← hv,value,value,et,em,er,he,readT,readT,
      trim_large _ hr (3+n) (by omega),trim_large _ hr _ hn]
  · intro i h
    have := h.1
    have := h.2 x
    omega

theorem good_of_passed {T : Table} (ok : passed T = true)
    (s : Multiset α) (hk : (marks p s).card ≤ 2)
    (hl : low p s) (hw : 3 ∣ wt p s) : Good p T s := by
  induction s using Multiset.strongInductionOn with
  | _ s ih =>
    have ih' (t) (ht : t < s) := ih t ht ((mark_le p ht.le).trans hk)
    have ha := congrArg card (splitS p s)
    rw [card_add] at ha
    obtain ⟨l,hs⟩ : ∃ l, (plain p s).card = 3*l + (marks p s).card := by
      refine ⟨((plain p s).card - (marks p s).card) / 3,?_⟩
      unfold wt at hw
      omega
    by_cases h : ∀ x, (plain p s).count x ≤ 2*l + (marks p s).card
    · exact capped p ok s hl hk hw ih' l ⟨hs,h⟩
    push Not at h
    obtain ⟨x,hx⟩ := h
    exact oversized p s hl hw ih' l hs x hx


/- 每个偏移量占 10 位，每个计数占 16 位。db 只提供候选数值。good_of_passed 对任意
表成立，因而无需假设寻址函数单射或预先相信任何表项。 -/
def offsets : ℕ := 0x40000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000008000000000800000000000000002000000000100000000000000100001000010000000000000000000000000000000000000402000000000000000000000000000000000000000100000000000040000800000000000000000000000000000000000000000000000000020000000000000000080000400000000000100000000000000000800000000000000000000000000000000000010000000000000000000000000000000000000000000000080000400000000000000000004010000000000000000000000000000000100000000004000000000000000000000300001000020000000800000000000000000000020000000000000000000000000000000000000000000000000000001000020000100000000000000100000000000000000000000010000000000000000000100000000000000000000000000000000000008000000300c000000000000000000000000000000000000000000000000000100000000000000300000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000008000000000000000030000000000000000000100000000000000000000000010000000800000000000000000000000000000400000000000000c0000000000000000000000000020000000000000010080000000000000000000000000000000300000000000000000002000000000000000000000000000000000000000000400000000000000000000000000100000008000000000000000000000100000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000400000000000000000000000000100002000000000100000000000000400000000000000000000004000000000000000000000000002000000000000002000010000000000000000000000000000000000000000000000000000001000010000100000000000000000002000000000000000000000080000000000000000000400000000000000000000000000000000004000000000400000000000100800000000000000000000010000000000000000000000000000000000000800000000000000000000010040000000000000000000000008000000000c000000000000000000000000000000000000000000000000000000000000000000000000000050080000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000001000000000100000000000000100000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000010000000000000000000000000000000000000000004000000000000000000000200400000000100000400000000000000000000000000000000000000040000000000000000000000004000000200c0000000000000000000000000000000000000000000000000000004000040000000000000000000000000000000000002000000000000000000000000000400008000000200800000000000000000000000000000000000000000000000000000000000003000000040200000000000000000000000000000000000000000000000000000000000200002000000000000000000000000000400004000000000000000000000000002000020000000001000020080000000000000000000000000000000000000000000000000c00004020000000000004000000000000000000000000000000000000000000000000040000c0000400000000000000000000000000000000000000000000000008000000000400004000000000000000000000000000000000000000000000000000000400000000000000002000000000000000000000000000000000000000000000000000000000000000010000100000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000001000010040000000000000000000000000010000000000000000000000001000000000000000000000100000400000000000000000000000000000000000000000000000000000000100c00004000000000000000000000000000000000000000001000000000000000000000000000c0000000000000000000002000000000000000000000000000400000000000000000000010000200000000000080000000000000000000000000000000000000000000000100001000000000000000000000000000000000000000000000000010040000001008000000200000000000000000000000000000000000000000040000000000000040000000000000040000400000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000040000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000300002000000000000000000000000200000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000c00004000000000000000000000000000000020000000002000000000000000000000040000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000100000000000000201000008000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000200001000000000000002004000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000400000000000000000000000000000000000000000000000000000000000000008000000000000004000000000000004000000000001000000000000002000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001008000000000000000000000000000000010000000000000020000000000000010000000000000000000000000000000000000c0000000000000000000000000000040000000000040000000008000000000000400000000000000000000000000000000000010000000001000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000010000000000000000000000000000000080000000000000000000001000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000080000000000010000000000008000000000000000000000000000000000000100000000000000000000004000000000000000000000000400000010000000002000000000000000000000000000000000000000000000000020000000000008000000000000000000000200000000000000000001000000000000000000000000000000000030000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000400000000000000000004010000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100400000000000000000000000000000000000000000100000000000000000000000000040000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000400000010000000000004000000000000000000000000000000000000000000000000000000000000000040000400000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000400004000000000000000000000000000000040000000000000000000000000000000040000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000040000000000000000000000000000000000000000000000000000008000000200000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000040000000000010000000c0000000000000000000000000010000000000000000000000000000000000000400000000000000000000000000000401000000000000000004000000000000004000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000001000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000080000000008000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000004000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000010000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000400000000000000800000040000000000000000000000000000000000100000000000000000000000000000000400000000000000000000000040000001000000000000000000000000000000000000000000000000010000000000000000000000000000000000000001000000040000000000000000000000000000000000000000000000000001004000000000000000000000000c01000000000000000000000000000000000000040100400000000000000000000000000000000000000000000002000000000100c000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000008010000000000000000000000000000000000000000000000000000000000000000000000000010000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000001000000000000400000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000801004000000000000000000000000000000000000000000000000000000000000000000000402000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000100000000000040100002000000000000000000000000000000000000040000000004000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000400000000000100000004000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000001000000000000000000000080000000000000000000400000000000000000004000000000800000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000c000000000000000000000000000000000000000000000010000101c00000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000400000000040200000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000100000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000400000000000000000010000000000000000000000000000000000000000000008000000000000000000000000000000000040000002000000000000000000000000000001004010000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000040000000000000000000000000000000000000000010000000000000000000000000000000000000000000000040000400000000000000000000010000000000000000040000000000000000000000000000000000000000000000000000004000000000000000040140200000000000000000000000000040000000000000000000000000000000000000000000000000000000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000c00000000000000000000000000000000000000000000000000000040000000000000000000000000000080000400004000000000000000010000000000000000000000000000010000000001008000000000000000000000000000000000000000002000000000100001000000000000000000020000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000004000000100000000000000000400000000000000000000000000000000000000000100000004000000000000000020000000000004000000000000000000000100000000000000000400000010000000000000000000000000000000000000000000010000000c0000000000000040000000000000000100000008000000000000000010000000000000000040000001000000000000000000000000000000000000000000000004000000000000000000000000000004000000000000000000000000001000000000000400000000000000000000000000100000000000000000400000000000000000000000040000000000000000000000000000000000000004000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000001004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000008000000000000000020000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000004000000000000000000000000000000000080000000000000000000000000000000000000000000080100001000000000000000000000000000000000000000001000000000000000402000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000001000000000000000000000000100000000010000000000000000000000000000000080000001000000000000000000000040000000000000000000000004000000000000000000000000000004000040000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000010000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000010000000c0000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000040000000004000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000400000000000000000000000040000400000000000000000000000000000000000000080000001000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000010000000002000000000000000000000000000000000000000000000000000000000000000000000000001000000000100000000000000100000000000000000000000000000000000000000000000400000000000000000000000040000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000100000000000000500000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000040000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200c0000000000000000000001000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100400000000000000000010000000000000000000000000001000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000010040000c00000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000010040000000004000000000000000000000000000000000000200000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000040000001000000000000000000000000000000000000000000000000010040000000004000000000000000000000000000000000000000400000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000004000000000400000000000000000000000000200000000000000000002000010000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000400000000000000000000000000100000000000000000400000000000000000000000000000000000000000000000004000000000000000010000000000000000000000000000010000000000000000000000400000010040000000000000000000000004010000000002000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000040000000000000000000000000000000000400004000000000000000000000000000000000000000000000000000100001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000020000000000000000000000000000020000000000000000000000400000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000001000000000000000000000000300000008000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000100800000000000000000000000000000000004000000000000000000000000000004020000000000000000000000400000000000000000000000000000000000000000000000000000140000800004000000000c00000000100100000000000000000400000000000000000000000000000000000000000000000000000000100000000000000000000000020000000000000000000000000004000000000000000000000000000000000000000000000000000000000008000000000003000000000000400000000000000000000000000000000000000000000000004000000000000000000000000800000000000000000000000040000000000000000000000000010000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000001000000000000000000000000100000000010000000000000000040000000004000000000000000010000000000000000000000001000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000801000000000000000000000000000000000000000000000004000000000000000000000000000000010000000000000000000000000000000000000000000000000000400000000000000000000000000000000000010000000000000000000000002000000040000002004000000000000000000000000000000000000000000000010080000000000000000100400000000080000000000000040000000000000000000000004000000000001000000000000000000000000000000000000000200000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000001000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000010000000000000000000000000000000000000000000000000000001004010000100000000000000000000000050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100002000000000000000000000000000000000000000000000000010000000000000000000000001008030080000000000010000000400000000000000000000000000000000000000000000000000010000000000000000000000401000000000000000000000000000800000000000000000000010000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000004000000200000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000001000000000000000000000040000000004000000000000000000000000000000000000000000000010000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000010000000000000020000000000000000000000400000000000000000000000000000000000000000000000000000000100000000000000000000000000000200000000000000000000000000000000001000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000400000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000004000000000000000000000000000008000000000000000000000000000000000080000000000000000000000000000000000800000000000000000000000000000000004000000000000000020000000000000000000000000000000000100000000000000000001000000000000000000010000000000000000000100000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000010000000002000000000000000000000000000000000000000000000000000000000000000020000000003000000000100000000000000000000000000000000000000000000100000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000100000000000000000001000000000000000008000000000000000000000000000000000000000000000000040000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000400000010000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000040000000000000000000001000000000000000000000040000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000400000010000100000000010000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000100001000000040000001000000000000000004000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000c0000400000000000000000000000000000000000000000000000000000000000000000000000000402000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000001000010000000000000000000000000004000000000000000000000000000000000000100000000000000000000000000000000000008000000000000000000000000000000000000000000000010000000000004000000000000000000000000000000000000000000000000040000000000000000000000000010000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000010000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000100000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000300000000000080000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000004000000000000000000000000400000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000004000000000000000000000000001000000000000000000000000100000000000000000000000000000000000000000000000000000000000000001000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000401000000000000001000010000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000004000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001004010000000000000000000000000000000000000000000000000000000000000000200400000000000000000000000000000400000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000040000800000000000000000000000000000000000000000000000000000040000000000000000000000000000000000400000000000100000000000000000000000000000200000008000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000010000000001000000000000000000000000000000000000000000001000000000000400000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000100001000000000000000000000000000000000000000000000000000000100000000000000000000004000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040100000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000040000000000000080000000000000000000000000000000000000000000000000000000000000000003000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000003000000000000000000000000000000000000000000000000010000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000040000000000000000000000000000000000000000010000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004020000000000000000000000000000000000000000000000040000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000040100000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000004000000000000000000000000000000000040000000000000000000001000000000000000000000000000c000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000010000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000100000000010000000002000000000000001000000000000000000000000000000004000000000000000000000100000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000400000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000004000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000040000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000100000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300001000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000400000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000040000000000000000000000000000000000000000000000000000000010000000000000000040000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000010000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000004030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000400000000000000000000000000000000000020000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000010000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000c00000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000040000000004000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000100000004000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000010000000000000000000000000000020000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000040000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000200000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000400000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000020000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000100000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000400000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000100000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000040000000008000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000040200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000010000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000040000000000000000000000000010000000000000000000000000000000000000000000010000000000000000040000000000000000000000000000000000000000000000000000004000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def cells : ℕ := 0x2e60000000001df0000000001530000000000000000000000000000016800000000000000000000000000e000000000000000ea01f600ae01cb000000000000000000dd000000dc01f901b600520000000000000000000000000000008d00a3000001270000014b01cd01340000000000000000010400000000000001e100000000000000000000013f009b0000013f037c0000010400000000000000150000000000000000000001a301ec009700000000000000710083005f0212003b000001c900000000000000000000000001e1000001a9016d000000000000000000000000017100d1000000000000000000000000000001790000084100fb0102000001fb17c00000000000000000000000000207009b018d0000021b01140000000000000000009400680144000001a80000000002050000000000000000004600570000000001e60000000000000000000000a5000000aa01710198011f0000000000000000001a0027009d0000000000000000020c00000000000003920000008f000002e902210000014e00e400000000000800000000013000000184000000000000000000000000000000cf0177006c01490000000001b40000000000300131003100000108000002250000000000000000000001470093020f01830000000000000000000000000000000000980000015b000000000000020b0233024301e70051006600000000023000eb010d000003e200000000000000a90000000001970000013100000000001c02230197007500450000000000000000022a00000000000000000000000000a4022e000001c703550095018900000000000000000000001b019800000000000000000000000000000000017a0000000000fc00000000000000ea0000000000ae011300000000000000000000020d01ea039e00cd0000000000a50000001f00000000000000000000000000e90000016c00000000000000000000000000000000005a000000ba000000000000005500000027000000000000000001b1013a01d100880000041c000000000000023c0052000000000000008d00000000000000000189000000000000023700000000018101ed008f012c000000c6002c0198001a01a90000000000000191000000000000000000000000011400000000000000000000000000000000011a0000000000000000000000000000000000b40238019401520000016700660000000000c0058901aa000501770203000000000000000000000000000001e6005f000000d4033b00000000000001530000000000000000000001bf096f0000021c0000000002230000000000590154000000cc010f00a3008d0078000000000007000000000000023e0000000001a00000000000000000000000320000000001b700be0000000000000172000000000000000001fb012a0000000000000000013000e500000000011f01c70000000000000000000000000000000000c000b900000000018e017a0000016d0000000000000000017c000000e600000000000001950000000000000062014500e8000001dd00000000017d000000000000002b0000000000000000000000000122000d000000000036000000ec007a020f00b101e30000000000000000000000000000024101ad000001bc00000000000000000000000000e501c2000003f700000000028d00000000000001cc00000000013c00000000000000000000000000000120000000b101ba038f013a021d0000000000000000000000c9000001af01b400000000000000000000000000000000006b000000000000000000000000000000000000019c00f60000021701a2019e0000000000000032002b00af000002e500fa000000000000015b000000000000000001000459000000b5024600000074000000000020000000000000003801d50000017e00000000000000de010f000001ca015600000c8501ca000000000035018d000300000000014c000000000000000000000000000001560000020000c70000000000000000000700000000000000cf000001ca00000000021300000000024600b1006900790000000001ea011a004d0000000001fa0000000000fe0000023c0245000001b6000000000036007400a00000007b000000000000000000c400000000000000000000010800a500000000000000b10194000000000024000000550000004a01eb000000000000000000000000000002fd01cf00000000013f0000001c011d0000000000e3000001580000000000000000000001f400fc021600000000000000db0023000000000d430132000000d2023e0102000001df0000000000000000000000000000000000830000010e02700000006a01a40035010f011800000000000000000000012201c5000000000000000000000000008c011801d30000000000e9000000000251000000000000000000000000019001d4013b00a51ea000ce006f02190021005301fe000000500000000001d90000000001d100000000015a00000000000001ba0000000000000000016200000000000000000000000000000000023d000000ec00bc006801da00000000000000cc01c500060000022501ee00000000000000000163021501fd0000008b0000012c000000000000000001dd0000000000000000000000000000000001cb0000000000000000015b0097000001f0014c01060095000000000000001601440000000000000000000001f5013d00000000000000c20000007d00000000020e01570000000001ff000000050000000001fd000a0171000000000000000000eb00000168012a01d8000000000000000000000000000000000000000000fa00000205019a0000018a0000000000000000020601f7006d00000000000000000000000001490fdc008f023001440000000000000000020d00a70000004f00490000000000000000000001970000000000000000009c000001740000024a011900000000000000180000001b0039000001af0000000002130000000000000000000000f60000021b06580000000000000000000000000000015a0000001301860000019a0000000000000000000000c0016c01e60000015f021d000000040000000000000000010501be022a0279000000000000000000000000000001fa009800360000000000000000000000000091000000000156000001a50234021c005206230115002c00bf019400a50112021900000000023c0000000000000000000001900000000001240000009d0000000000000047000000000000022e0078001700000000000001ea00000000016102250056000001de00440000003901a90000002000b60018019700000000000000000000000000000000027e0109010300000000000004da0000000000000000010d00000000021801e300000000000000000000006b00a70000014a012600640000000002100000022300be01620000000000000000000000000000000000c50058000000c0000000000000000001310000000000000000000001a000000000000000c5019e000002270000004f000000af00000000009001860000000000050000000003450000022c00000000018b0000014c00000000011a0028021801a6000000000000000000000000021e075e03710000000001190000022700000154000000000000000001120000000000000000000000000000000001f4000000b4000001720000007b00000042013900000000000001680000000001c900000000000000000000005b00d3000000d501af004f02110000015d000000000000002500000000000000000000021f022e0142000000d0000000d1002400000000009f005d00fb00000000000000000000000002300000000001a7000002460000000000000000000001b100000000000000000000000000000000000000750145012c000000000000000000d501df00000114000000000051000000000000019c000000000000000000bd00000194000000e30000000000000000000000000000006000000000014b00000000000000000000016000e40000000001eb009d017f000000d900000155002c00000000000000000000000000000000000000e10000000000e7000000a501bc000000000251000000000019000000000005000001c100000000000000f10000000001e7016201ba0000000002ca0000025c00000000000000000000013c000001ac0000000000000000000000000000009700b801df000001ea0000000002d4000000c4014d00a6000001b000000000000000000000007e00600000006e000000000000000001cd0000000000000000000000ed0000021b0000027a0199000001e000000031002900c4006b01b100000000000000000000000000000000010200f100000000000000000000000000000000001e000000000001003d01d7000000000000000001350000000000ca01bf020c012c017f0000000700480000000000000000014901c302d70000031b000000000000000000000000000000cc000000000000000000000000000000c70000000001c600000000000000000000018c000000cc007900f6012800000014030a000000000000021500f000b80000023f0000000001a900000000003201ae0015007d000000000000000000cf00000000000000000000000000000169000001bc01ef006e0000003c0000000000c3005c0000004701eb000000000000000000000000000001c200000000014700000000000000a60000011b0000000001530000021b028800000000000000000000006c000000de0015013101b9000000000225000000000000000001d6000000000000000000000000000000d80000008100000115000000370000000001b6000000000000000000000000000001b100cf01a70000000000000000008900000128000000ed01e40000000000000012000000000000000001090000000001dd017a00000000014a0000006c000001fb00000000000000000000022500000000000000000000015f00000000017400000000000000000000015a000000000000000000000000000000000000000000ec000001e500890000004a016200000000000001f501e00000023a0000000000000000002c000000860000012e007900d800000000000001e700000000000000400000000000000000029700000147000000000000008f0026015200000102006901140000022b0015000000000000000000000000000001fc01af0000000000000000000000000209022400000000000000ad000000000000007d017e0174000c00000000000000dc01f500000000015e0000005900000000000000000000000000000000000000f80000020b0121000000f10000000000000000000001e4008b000000000000000000000000016200880000014100000000000000a302100000000000000166004a00000000000000000000000000000000000000000000005201700000022a010e00000000000000000000003c000000000000006402170000000000f500000000019d01f600000213000000000000000000e50000000000000015000000120186000000000000000002cb00000000022a00c201f500f20208004a0000000000000000014f013401000000022b00000000000000000070000000000000009b000000000000000000000000000000000000014e00690000000000000000022f0000003500ad005000e7009001b100000000000000000110000000000000010a010c01820000000000000000000000000000000000450000009300000230007d000000000000000000000000022e00cd021b0000019901750008005600000000001f000001c50195031c0000034c0000000000000000000000000000000001090000000000000000000000b50000010600000000024500000000000000000212000000d7000000a8013c015600000018034d00000211000000000000015500000000000000000246005401a0022300200000000000c3000001810000013d000000000000000000000188016e0000018801ff009d0214003e00000000004800cf00b700000000008e0000000000000005000000000000021f0000007001920000000000dd024b00a600000000000001a1000000000000000000000000000000000000011c0020013b00000237000002390000000b000001080000000000000000000000000000000000000000000000b200a00179004e00000000002000000000000000000000000000000000025301af0000000000000000000000d30000000001bf020f016100000000000005d0002600000000000000000238238c019c00000000016f000000cf0015000000950000000000000000022b0000001200000221000000af01ac000001910000000000000000000001aa01b50000000000000000000000000000000000000000012d000000900000004c01870000000000000229000000000000000000000000005f00500000000000b90000017401960000000000000000000000000000000000640000024a02ee025800000000000000000000000000dd000001f10072017c012d000001820381002b0000009d005c0000014d000000000000000000000000000000db0000000000000000000000000000000000000018000001430030006401c30000002700e1020a00000000000001b000610000000000000000000000000000000000000000013a0000015c0000013800000000000001f50000000000be0000000000000000000000000000000000bd0000000001ad000000a9000000000000000001750000006f000000de000000000000000001060000000000e1005d0000021700000000018e000000000000002d0000006f000000000000000000b5000000f90000000001d10203005a11da0000000d00000000020a0000000000000000004a0000003c01d70000000000b20000036f000000ea01b3002e0000013400950000000001d700000151019800000145000000000000000000000055007c0000000001f100d0000000000198000000000000000000000000000001be000000000000000000000108003e00d100ac007800fe02050000000000000000018f00000000000001110000023100000197000000000000000000000000007c000001040000005600d5000000000000000e000000000000024b000001af000001c6006201030000000000a3005c032c01e800000000000000000000000000000000000000000000014c0000000000000000000000000000014c0000000000000000000000000000000000df000000df014d000001c5001b000000000000000000000000000001c900000000000000000000000002220000007d0000000001180000022f000001c20000008b0038012c023f017100000000020b00cd0000003f00000000008300da00000130000001a400eb0000000000000011017000000000000000ef002401e50000011e000000f3000000620000000001f601030000000000000000005800020000000000270144016200000000000000000000000000000151000000000000000000000000010d000000000000000000eb01ec006b00000000003701840000000001ce007f014800000000000001b6000000000000000000800098012c000000bb0000000001ec000000000000000000420000000000000000000001b9000000000185001e0150008302b6000700f900000000000002300000003200460000000000000000020101ab0000000000000000000000000000020100000000000000000000012c0000000000000174000d00950000000001a7000000000004000001520023000000e10000000000000069000000000000000000f40000020d00000000000000c3000000000000008f00000000000003090000000000000000000000000000013a0000000000790143020d019f046d015d0049009a01af005c00000000000000000000000000000000000001640112006e00fd000000d50000000000000000003c000000000000006b021a003200e3021a000000370067018a02090000000001500160010000000000000000170000000001840188000001640000000000000000000000000000000000f800000000000000000000000000ec00fa00000000022800ad0000000000000077018400000000009d0000013a000000000000000000000000007d0000014200000000000000000225000000000000004d000000b10000000000000000011e00fb000000cf02100200016c000000000000001a037101fb00000000000000400000009d0000007d0230000000460000000300000000010a020e0000017d00df0000000001b2000001510000000000000190000000000102000000000086000000000000021b010c0000000002130000000000000000000000fd0000023d00000000000000000128004101e000a700a700c5023f015e00000000000000000225000000000113000000000000018f023400000000000000000000000000c2000001940090000001430000000000000020000000000261019a01bf0000021f006d00000000000000b6018c00b70243008600000000000000000000000001fd0100021000000000019800000000015300000000000000000000019a00000000000000000000000000e400000000015d011d0000001d00000000000000840000000000000000024c0000000000000000000000000000000000af00000000017c0000000000000000000000000148005a0190000000f20216023a0000000000000000000000e400cd000001c801b800dd0160000000000000002601b200000000018400370000016005e10000014d0000000000c5000001490000000000000000000000000000001300000000014c002401af000000000000000000000000014c01a0000000000000000000000000010500000000000002cd012b008401690000005001ce0000000000000000000000af0000000001bc0000000000000000001600b30123019400d5000000000000000000000023000001ec0066000000000000000001c700000000018d00d201f0002300a000080173018e0000000002340000002800000061000000e601cd009c01c100000000000003a3000000000000000000ae00000000000000000000015a000000000038003101c40000000001c0000000000000003601a4002b009e00000121000000000000000000000000000000000136000000000000000001d50000000000000000000000c20885000000000000000000000000000000b501a601b50000007e01580000000001bb00000031006f000000ad00e70000014000000000016900000000000001970000020c0188017e000001153c28077e00000000006f000000e10000000000bd0000022a00000000000001ec006d0000000001af0175010f0000000000000000004c019e003601d500000000000000000000000000000000007a02240000013a000002c700000000000001eb0057013e0000000000b1000000000000009a019100000000000000d1000001a60000000000000000000000000000000001b2000000000000000000000000000000eb0075000001020000000001fb00fd019d00000000021b02230169021c00000000000000230000000000000000000000770113010f000000d50000005000000000000e0000011f000000000000010f01cf0000005600000000000000540000000001e40000000000000000008b000000000000000000000150000000000000000000000000029f0000014300000000000000000000000000000144015c000000db00de01ce001b000000000000000001ec00000000000001b800000000000000000000000000000000007800000117000000a60000000001c9000000000000003b0000027201c901f800000000007500000000000000c701ad0006013100e4002300000000000000000000027c0028000000000000000001eb00000000000000c6000000000000000001ef0000000000000000075e00e700000000016900080163001e000000000000008f0000000000000145000000000000000000000000008f000000e7000000000000000001f00000000000000000000002540000000000830000021e010600000000000000ed016502f00126000001cb00cd013e000001eb000000000000004200000087021200000000000001a3000001a700000000000001470000012e00ea000000000000000000000000003300000153000000590205000000000000000000000000000001f800000000000000000000024000000000000f0000009c0173014a021e0062024900000000000000000000000000cd00e801c10000000000000000000000ee019800ee020c00000000000000000000000000000000000000910000011f000001cf000000000000000000000027012f000000bd01bd02050237013b0000000000470000009f02770000016401d300ff0000000000000000024a0151000000eb00000000000000000000000000380000006d008401d3021b011d0002000000000000000001fd003200b20000000001690000000000000091000000000000000001800000000000000000000000000000000000000c3b00fc0000000001ef000001be00000000000000f100000222008001680000000001d5000000000037009c00e900000144000000000000000001f900000132001e01ba000002100000021500000000000000000048000000b10000016a000000000126023500000000001b00000071000004d900000206011e00a8000000000000000000a000000077022f000000000000000000000000020a00b0020000000000018400000000000000000000006f0000018a022400b301a10000000000c0019e0000000000000000010e0000022100000000000000000000000000000000023200000000000000000000002a0120000000a400e4016300000231000000fd023400000226023e0217005000000000002c021d00000000000000000000000000bd000001a000000000014400000000000000210124000000000000000002270036006d000003630000000000b000000000023f000000000000008d000e00a90000000000000000019c021e000002eb0000000000000000000001910000000000000000000001a3015a021a000000eb0000011c00240000011d000000000000005602590000023c00a100000000000000000000000001bd000000a90000017c0096000000000000000000000000015d005c0000000001cf015d0000007a000001cc00d701bd00c3000801ca0226000001590000000000000000002402de0053000000000000000000000000000001500000000000000000006a0000000000000000000000000000000001740000002701b100000000000000990000000000000000019500000000010f000000000000000000000000000001280000000000000000000000000000000000000000024000b402240000000000000000000000f5000000ab0000018f01dd017000000000000000000000021800660000000000d10000000001d8000901ef000000000000000001e8000002dd01650000000000000000000000000062015900000000000000a6000000000000019c000000000000000000000000019800000000000000000000003d00a801c3002d0000006900ad0000000000000000000000000128011b01c500000000000000000000000001ce0130010400000000000000000000000000000000000000c402410187020f000000000000000000000000000e0000019c00d501ef000001650239000000000000006c02eb00ed0000000001e2000001790000000000000000000001fa00fe0268000000000000000000000000006b0000000000ef000000bf01e0000000000000000b0000003700c600000000011301b80000000000000000000000470017000001d20000000001270000000000000000000000000000013f0000000000000000000000000000000001360000000001780000000001ec00000000003d000000d10000000001b0000000190000000000000000000001a3000000000000000000000000000000000000007000000103000002110000023f01a6000000000000003300750200000000000000012b0146000000000211006e000001130122048800d0000000000000000d0000000000eb000000000000000001d5000000000000012c00000000000001de00b502230000000000e001a90000000000000000000401520000000000000000000001e8000000000138000000000000000001a80000003701560000012100db0000000001d30000000000000000022f024c0297000000770000000000310000000000000155010a000000000113000000000000000001ca000000000000003b022e00000000000000000000008402260048013a0000012b022a0000000000d702fa0000000000000000002a02440000000001ef0048009f000000000149000000000000000001e700000000000000000251016b0297000800f501630030002b000000000000005e00000081000000000000000000d80000000000000000000000000000000000e2000001f00000000000000000000000000000000000000086000002f600a0007d0000000001e900e3011d000901b600000000000001e5000000000154004003150000008e015d0000000000e100ed0000018900000000000001370000000000000000000000000000000000300000017c006c005d02060000000000a20000000000000156000001ed0000000001540000000000000000000000000000017000000000000001bd0000000001b600000000000000ed022700000000000000000000000000fc00e6020701ee01630000000000000000000000000000062b009100000000012a0000020601ce021e000000000000012101d100000098000001f700000000000000420000015e00a101240140000000000109000000000263006100000000000000000000000001ed0000000000000000004e008a00af0069021a0000013c00000000000000000104002a01f0000001c80170000000880000000000000000017b01160000000000000000000000000000000000000000000000ff022b01fe00000000000000000000000000e802620218021b0000023a018c01b3000800000000009a0000014a019f01ed00000000020a000000000000000000000000000002420200000000f200000000000000ae00000000017801e60129000000000000001c018d003900d600000000012c0000020f00000000000000000fdc009c01200000022b000000000000000000000009000000000000000001880000000000680000000000000000000001820000018302cc00000201006f0000004100000000010e00c4022b02920025000000000000000000000000022300000000000000000000000000000000009f01c7000001640000000000000245023d01a90000005300770000000000000016013801bf000000740227000000b50000000001a40000013f0000000000000000001f011b00460000000000000000022e0000000000000000000000a200b5023900000000000000fa01b40000000c000000000000019e001d00000000000000000288000000000000018700000000047500000000003a018d00000000015f011a0000000000000000000000000238025302d00000022800a7000000330000000000000178000000a200000000017800000000000000000000000000000000005d000000bb000000000000009800000057016700000000000001c400000000014d007300000000004501a002d7005600000000014b008f0000000000000000000000000000000002440000000000000025013f0177002f00fb01f60055003001b00000003e006d0115000000000000018800000000011600000000000000000000000000000000012300000000000000000000000000000000000002b9000000b700ce01680000000000a100ee026502040000018600000000005a0000000000000000000000000064000000d800000000015501370144010b000000000000000001d80000000001510000000000000000000000600182000000cf000000aa000000aa00000000000801680000000000000000000001a200000000000000000000003b0000006601c00000022f00000000000000000000000001410229012d0000000000000000000001020188012901fe01a200000000000000000000000000000000000000c5000000000192021e000002300000000000000000018e000000c7022b00000000006e00000068003a00ef0162028f000001e0000000000184000002c00074002c000001e000000000000000000000007800000064009a000f00f502fd000000bc01a000000000000a00000000003a00e8000001ca01bf0b13000000000000000000000000012501cc00000000000000000000000000000000000000000000014100d5000000000000000000000000012c000000f502460000000001ae0000000c00570000000000cf000001b601f400000000000000000000000000000000006c0000000000000000000000000000000000000000010000000220000001a90000000000000217003400e60000000001430000000000190000000000000000010f01390000000000c50000000001a8000002240022004700000000000001da0000007a00000000000000000000000001d6018d00000000021400a20000004500000000000000d10152000000000000000000000000000000000000000000c80000009f00000000000000de000000d700a3000001d400000000024a00000000000000000079007b000000000025014301ec0000023d00f400350000010b000000000000000001c6000000000000003a013d0000007d000000590000004f000000000000000000000000011d0000000000000000010801bd00000000002901110004004e01f104880000000000000000000000000000000001dc0000000001400000000001be0008019700d5000001600016000000000000000000000000023f00000000000000dd0000000000000000019a00000000000000db000001ec000000000000000000000000000000000087000001100000000000a800000061019300000110022a000000000000000001d9000000000096003c000001e100910000000001e8000000ed000000000000000000000000000000000018000001d50000017c000000000074006e0033005b0206000000790130000000000000000001e000d70000015c00000000000000000000000000000000016b000000000000000000000000000000000000000000eb00f001dc000000000162006d00f6021c00dd0000000001fe00630000000000000000000000000000009000d6013100000000018a01e1017c000000000000000000000000000000a601e40000000000a501850154009f0000000001510000010e00b1000000000017017900000000000000000000000001f7000000000000000002170088008300600046000000000000000000000000000000000000000001750000008d000000000107017301e0036f020d000000000133000000000000000000000000000000ff0000020a02290000000000000000000000190000020a00f900000000000000fa000005e10000009601650000014c00000000000000000215000000000085004a0074000000003c280000000000000000000000e400a704b9017f000000000126000000000000001b004a0116010b00ad01cb000000000217000000000000000000900130000002260000000000000000000000000009000000000014018b01e5000000b8000000000000000000000000017800fb0000000001cc0000000e0065019000000000010c01f80232000000000000000000000000000000000210009900000000000000000000019e0000009900000000016100000000000000aa024100000000005500f100000000015800000000001d000000000000007a0000000001a10000000001350000000000000000004a00650000000000000079023300000000000000000000000000000193023100000473022400df0000004700000000002100de001d019e0000000001a30000000000000000017a000000000104017301be000000000121019300f401a40115000000000000024a0000000000000000010f007900aa00000036014e02420000000001890051006b00000170000000000000000000000000015d00000148005c000000c300000000006e0132024a0038000000000000000001b70000013b0000010f01c6000000000055005f000500b001160000009504170000000000000000000000000000023a00000000018c000001e80000000001c3002f01ae00210000000800000000000000170246000000000000011c0186000001f0000001b90000000000000000011c000000000000000000000000000000000000000000b800000175000000b40000006701bc0000000000070179000000000000000000000000000000f200610000000000db023201b0000000000162000000ed01220000000001c10000000000000000022f000000000000005a000000d80000000000a90084014a0000000801a0000000000200023f038f000001aa000000000000000000000000000001bb000000000000000001e7000000000000000000000000013000000000000000c800fc02310000011f00000000006b0000000001ab0000000000000000011600c30000019a000001d2000001e80000000000000000017c000000000000000000000000002101870062018600ed0000042c01f2018900b70000000000000189002e00000000000000000000000000000000000000000000009300f4037f00b3005000580000000000000000001a000002420000000001c5015400000000010b00000498021b021b01c5000000000000000000000014000000000000000101420000000000000000000000000000000000000000012900000000000001ae0000000000000000016700cb000001b90000000000000137000000000094007000860000021c000000000000002d000000000000011400f9000002280000000001a7000000ef049d003400560131006c00cb0000024c0000039d000000000000010401370422040300000000000000000000000000000022000000000000003f01dd0177000000000000000000000000000001cc0000020001e40000000000740000000400b7000001500000000000000000000000000000000000000000022700ce0000000003d5000000000209000000d00000000001d2000000000000000000000000000000fb007c00f7016b00000000002100000000000000a2000000ff0000000000c7000001bc00000000003702ad00750081000000000000000000d10000000000000000000001a0000001980000000002320119000000490000000000e9005f0000004e01f201b90000000000000000000004b901d0000000000149000000000000016a0000015400000000015c000001890000000000000000018101e10000000000e10041015701ba0000000002170000000000d2000001e50000000000000000000000000000016900000086000001190000008e000001b8005701cf00000000000000000000000001c801cd011e00000000000000000090012b01b7005f00d600f40000000000000013000000000000006e00000000000001df020800d6000001e10075002c00540204000e00a1000000000000024b0000000000000000000001620000000001d5000000000000000000000164000000000000000000000000000000000000000000f1000001e900b90000000001de000006810009016501f2002c0000000003d8000000000145021a008c00000000013500000000000003d101ee024c0000000000410000008900000000000000000000000000000000009900e5015b028d008c010d0162000001bf00170000000000000000012f0000000001ff0000000000000000007f000001e2021300000189000000000000000000060000000000000000017900000000010800ff02440a7001ed016a0072013900000000001f01f50110000000000000058c00fe00000212020f000002310000000000000000008c01f9007b0000000000000000000000000000009000e6014b00000000000000bc021b00000000009b0198004c0000000000000000000002130000000000000000009c009b017f0000011e007000000000000000190000003e0000000000000000021c00000000010e00000000024e02280000021f000000000000002400000000000000000000018c001601e90000000000000000000002320000016c0150000000f303b1027500000000000000000168000001080000023500000000000000000000009f00000000009d0000000000000000000000000000000000000000015b0000000000000000023f015300550054005c022f00af00e8000000000000000000000000000002420000013b019700000125000000d00000000000000000004a00000000023902360081000000000000000000000139000000000228005701f601760000007f0000002400cb01ae0000019d00000000000000000000000000000000000000000000010b000000000000000000000000019b010f03050000000000000000000001aa000000000101000000ac017b015800000023000000000000009000000000016500000151000000000000000001af00d400590000004600c800000000000001410000000000000000000001a3019800000000023e014b0215004900000000005000f400bc07da01cd0096025a000000000006000000000000022e0000000001940000000001b8000001c000000000000001aa0000001b000000000000000001ba00000120007100470160000002390000000000000000000001130000000a00000000000000000000000000000000000000b70000017e00af00000223007703a20000000000000169000000000259000001d4000000000000005b000000db01c4009400f20000016900000000000000000027000000ae000000000000023a021e066d01c701f000da0036001300a200c2000001be00000000025000000000000002310000000001b0000001ec00000000000000000000000001b5000000000000004f0000000000000000000000000132000000000000000001fb00000000000000000000003600b30000000000000000015f0000000000c000000000019e000000000000000000000000000000000065000000000000000000000000000001f80000000000e8000001fc0189009201770000041101dc002e00380000000001f90000000000000000000001060000000000ec006100000000021500000000000000000000001b000000000000003101c80000010101fd025400000000001a01bc007800000000000000000120000000000000000000000141000002310000024a00000000000000000000000000b500bf000000000000000000000000000000c501b7000001b8000000c00000000001a600c5012300000072000000000000000000000000000000000000000000ef0000022800000000019f000000000031002f01210072000000000000000000b6000001100000000000f20234088500a6039d00000000003000000000001e00000000004b0000004101de000000000000000000000000016a01c1000000000135000000000000006e0000000000000000014d00000000000000000000000000a600000000000000d30000000000000263000000000000000000c8000001cc00000000000000000000000001a800000172007c01000101000000250000000001900000000000c7000000000248000001ad00f500d600000000000001be0082000001050000000000da0000000000310000000000000000000000820204000001c70089000000de006301cf0049000901f00000000000000000000000000000079901c200000000014f0000000000000000000000000000015600000000000000000000021a01b700000106000000e30189000001c80025000000000000009b000000fd000001da018a0000000000000000000000fd0000008300000000011e00000230000001c7000000000000000046000000000001b1024701690000000000000000008c00fd0114013700f501e103600000000003d100130000000000000000000000b501e800000201001602290000006f00000000020000230000000000000000000000030000000000000167016600000000000000000000000000ad015c0000000000000000000000000000000000000000000000f101f200ca000000000091014c000000000000000001e20000000001d901b900000000000000000087000001350000010d0000004f01f600000000000000000044013d00000000000002d002290000000000000090018b003a015d00e1010701f20000016602530015000000330000000000000000020502010000000000000000000000000000020c0000000000000000000000000000000001f2017a000f00000000000002110000000000000000015f003e00c900000000000000000000000000000000000000fb0000021600000000000000000196000000000000009100000000000000000000000000000000000000000146000000000095018a021b000001f7004c003f0000009b02ad00000000000000310000000000000000000000ad01770000011000000000000000000000000000400000000000000220006d000000000000000000000026007d02160000000000000000012f000000000000001a00000000018b0243000001ef00000000000000000000000000fb000000fa0000000000cc0000000000000253010300000234007500c300000000000000ef01b30000000000a00000013b000000000000007400000000000000000151000000000000000002380000005200460159012200b501b000000000000001200111000000000000023f01850000000000000000003a00000000000000000047000000a00000008402370000000000000004000000000179021c00000000017f0000000a00870000004900200000019903380000000000000000000000aa0000000000000000010f000000000214011b000000000000000001070000000000000000000000000000013f0000018a00ac011201620053002e00000000000002270000019501560000000000000000024b00000000000000000054000000c90000019700000000014a000000560000002100cb000000000000020c00b30221008f0000000001f000ee00c0000b0000009100000000000000000000000000000000022000000000019b000000f00000000000000000000000a201a4000000000000000000000000010600000000019501220000002500000123000000a60000000001090000000000000000000000000000010a0000000000b500000000018300000000000000000000000000000000005b00000176024e025600000000000000000000010600d7000001d101f30400016b000000000000002800000000000000000000000000000244002702830000000000d4000000000096000000000000000000000000001500000000016e019101b4000000000000000000000000000001ac0000002200000000000000000000000000000000007c0131000000de0000009f00000000000000000000000000b00000000001de0000000000000000000000bb019e00a0012400000000009b0016000000000000006801a1000000000000035d0000000000000000000000df003f00fd01ff018302240000019202560000002c000000630000000000000000021100000000000000d6000000dc00000000022b000000000000000000000019000000000000003501ca000000000221000000000000010e004401b100dd00000122012d0000000000000000000000000000013e016b00000000000000000000000000000000000000c40000000000000000000000000000000000be000001b3009700af019a00000000020f000000450073000002ec00e90000000000000062000000000000000000cc00000221000001920000000000000000000000000074026200000000000000c128be00000000000000000000008100000000000001b0013d00000000022800ad00510000003e01dd0000000003f70000000000000000014101b300000000013c0000010e000000000000000002190147000000f500c5003c00000000011501bf00000000000000d5000001a80000000000000000000000000000000001c200000000000000000000000000580197007a01660107000000000000000001a1011200000000000002490237000000000198004100000000000001790000007f000001140000022b00dd000000000000000f0000000000000000000001d100a1000000000000005d0168005f0000036b01ed000000000000000000000000008d000000000000015400000000000000000000000000000000014e0000000000000000000004980000000001a000e3012001d300b100370000150e0000006e0000024c0000000001cb0000000000000000000000000000002b007f0000011f000000000000000001d1006f00000000003c000002410000020e00fc00000094000000e500fc0084020e000d013c000000f100000000000000bb0012013c000000000c3b0000000001ef0000014100000112000000000163007401fa00000000000000000000000000000009019e002d0168000000000000000000af0000000001510169000000000000000000000000000000000124000000ee000001f80070015500000230000000000000000001ce008400000253000000000000000000000080010d0000013101a302050000000001f800170000000000450000000000000000000000000278002d02c50000014800000158000000c800fb000000000000008d00000036015a000001730000005a020a00000000000000000000007500000204000000000000000000000000019000000010017a0115000d00e80000000000000000000000000000003b000001e100e9008b00000000000000000000000000f6021701390000000000e500000000000000000000000000940000000003ac0124000000000000000000000000013d0000011300000257021601bb0000000d004b01f500a2000000000000021e01000000000001e6000000bf016800000000000000000000000000000000003e000000000085007202220000022a0000000000f0039e02180047020b0000016a0147000000000000000000180000018801b0019f000000000185000000000000000000000000000000ff0000000000000000000000000000000000fb00000230000001a700000000022600a30000004a00a00000014700d200000000008b000001fa0000006701430000006a00000000022b00c9000000000000004e000000b70000016b00000000012b0000000000000000000000840000000002070026014a04c900000000018e006000a7008101ab023700000000000000000000000000000181020f00000187012600000000000000000000000000590194018a00c601de00000047013301ca00000000000001120005016b022400000000000000000000000000fd0000024300000000000000000000006401d1000000aa01ac016900000000000000000239011d00000000000000000000000000450237000000000000019e0000000000c6000001a700000000014e0000000000a40023000000000000000000000000022a00b70000006e019801f100bd00000000008700000000000000000000000f0000000000000000000001a0039d000000000000000000000000019c000000000000000007990000000001ac0000012801190122003d00000000007d007d013102a00000000000000000010c000001ef0000000000000000000000b00000018500000000000000000000000000000000005e000000000000014500000094022b021b00b4010800cf000d005601d7006401670000000002350000002700000054000001fe000001a00000000000000196019f000000c700d000000000000000000000000000000014003401b901a5002901b700000000000000b8000000000000017b01a20000000000000000000000000000000000000000012f00a800980000005e018d0000002e000000000000000000b60255000000000000000000000114000000b4019b021501e5000000000000000000000000000000690000000000d200000000029c000002e5000000d20000002901fb000000fe01780000000001520029000002220066017800000000000000a8000000000000000000890000000000e700000000000000000000022200000000004001d501ca003400000000000000460000004f01a4010c01560000012a01e400000000009f000000000000000001390149000000000115000000000000000000000000000000c7000001880000011b00000000000000000000000001ab01230000000001e102580000001200660071000000f10000000002270000017b0000000001ba017f0027021300000000017f0000000000000000020e00720000000000f2000000c6022e000000000000000c00000049010000000000015f01ba0000001e000000000000005001db01d80210000001a30000000000000000000000000000000001420000000000000000000000000000000001400000000001b200000000023900e40000004e000000d6000000e001b4000000a00000000000000000000001b5000000000000000001ea000000000000012200760197010a0214012c0000000001ad0000000001dc00340086021f00000000003b0156054300000000007800c5011c00000000022600db000000000000000f01a8000001b000000000019b02e601d8006f0245000000000001000001e802180000000000000000014801d40000000000000000000901570195000000000000000000000000000001440000000000000000000000000000020a000001eb00e1000001da002200000000000000000000007f000001b9007800000000000000000000000001c2007800000000011d00d700000000000001d5000000000000003d00000000000000000000000000cc00ae007c01c806900008013a0000000000e700000000000000000176002c0000000000000000000001f4000000000000000000000000000001f30000000000000a320000000001b60169012a017400420009000000000000008b014d0000000000000000000000d9000000000000000001b300000000000000ea000001fa0000000000000000000000000000000000000088000000000173000000000000018d01110243012a000000000000006d01f5000002010000000000440000009000000048000000000200022d036900000000014c0110000000000000000000000000000003540035000001aa02210061020c0000000000bf000000000000018d000001fa0000000001550000000000000000015400110000017800bb000000850000010600000000000000000000000000ef000000000000000000ef01190096022a02140214022500000000000000000000000000000000009500000000012c000002af0000000000000000002f01310000000001380000020b0000027800000047000000a6017b000000000000010d0000000001660000009d015200ef016c00000000000001ee00000000000000380000008f0040007102220000000000000002000001340007006201ff00cc01e5017200000000000000000000000001840156000000000000000000000000000001b10000000000000103000002000000028d00000000000000f202280188012c00000000000002010000001500770132009f0000014f0000022d00000000020e00000000024100000000000002370219013f00000000000000000000000000b60000017d000001310000000000000000001d0000010d000000000176000002110023000000000000000000a701eb0079023401bb00000000000000000000000002000000018c000000000000000000000000000000000000018d000001ba00000000024b012b000000510000000000ed011303310230000001140000000000000000000002360000000000000000000000000000016d00a601550000016c0000000001c30000000000000087000a005400000000021d005001610000000000000000012000c00000000001af0000014c0000000001c8002f002201c000000000000001d5023200910000000000580000000000b300000000024400000000015201dd0000000f00000000000c01a3001e000000000000000000000000000000000193000000000000000000000000023700000000021f01210000002f0000000f00000000000000c200000000023e00a80000000000000000000001e3000000aa0000000001830262000000000000000000000000000000600000000000000000000000d80000008401f3000c00c4000001d500000000015e0000020d00240308023e0059009f00000000000000900000000000000000000000000000000000000000000000000000000001b8000001b7003001900042002a00000000009701690001000001c001960000000001170000000000000000000000000000004d012b0000022700000000000000000000000000000000000000ba00000186000000000000028e0118000000000000019401ac0076000003db00760268000000000068000000db000000000000025a015602b9000002240000000001ef00000000016700000000000000000000006601ac00d00168000000af000000c6000000000000019d0000000000000000000001a3000000000000000000000042000000d601c8009a000001e60000000000000000000000000000013000000000000000000000011e000000000133023300000000000000000000000000000000000000c90000000001950000000000000000000000000000019f0000016f000000000000000000000000006e017e03ea00f5000001e10000000001890000000000ad013a01c701fd00000000000000000000000000000000006d000000fc0000000000c60000000c0000000c000000000071015c00ee01e6000001c2000000000000000000000048015f01d600000000000000000000000000000000000000000000014500000000000000000000000000000137020a01300000000000dc021b00000017008600d5016800cc024b01bc022e000000000000000000000000000001a40000000001150000000000000000000000700263000001090000022700bb01b300000000000000000036011800000000018900000000002700000000000000000000011c0000000000d3000000000000000000fc0023011400000000000001de077e000000000000000000000000000001e101bf0000000000000172000000530000000000f9000501580000000001ce000000000000000001390000000003560000000000000000000001c200de01c70118000001dd02060000000000000000000000000000007d000000000062016b0000000000000000014c0000011700000000001f000001d4000000000000003e003d0000007e00000000000000b900000000007e0224000000000130000000d800000000014c01e500000000002d000000000000005001f700f3000000000000000000000000000001e901610000000000000000025f0000000b0244003f0167001e0000001900c3000000000000000000000000000000df0000000001490000020000000000000000e4000001f800000000029202320000000000000000008a000001110000000000e202190086001000000000011f000000000037000001ec00000000004102ee036d000000950000001d0000000000ef01fe000000000000000001380000000000000000000000000000000000310000007700000062020d000000a001810001000001e0000001ee00000000015e000000000000000000000000000000000174000000000000021601f600000000000000000000000000f3000001dd000000000000011d000000e70000003a020d007d0000000000cd07650121000000000095000001350000000002a4000001e300000000000000000000000000b6000001fb0000000000000000000000a60000033501540000011500cb0000001801ad00c602040000000000000000000001f90000004c000002300218009100e5006b0220000000000000023300000000003001f00000000001780000000000000000012101af0000017d02410000000000000000000000310000000000000000010400000000020e0000000000000000000000000000021c019b0000000000000000000000000000009c017f000001530000000000000000021c0000000000ba004b00000000000002010000000000000000000001e900b100000188000000000131001000000000001d01a9007a01810000010d00000000021a000000000000009f0133016500000230000000000000000000000000000b0000000000000000019000000000000000000000005c0000000001840000000001b502310000000000930112036900e201d00000023900b000000000000000000000000000000225009a000000000000000000000000000000a100000000016b00000000000000000000000000000057012000000000019b0000024f002a000000000000009c00b6000001b00000000001450000000000000020014a004c00000000000001410238000000000000000000000000020401c2023d00000000000001ae000000540000000000000104002101a4000001e300000000000000000000018700000000010500000000004300570216000002420000011d000000000000000000000000000000000000022800ac0000006b01740000000000000000000000a20000017d0000003600000000000000000000000000000060000000c50000000000dd0000000000a601e600000000000001cc0000014f0000000001ec0000000000d0005a0000013d011101e8009900000000008500000000000000000000024700000000018d0000027800000034025b0049002501b60000002000e601f3000000a900000000000000170000011e000000000000021a00000000000000000125000000000000000003720000000000000118000000bc00000000017700e40000150e0239000000000010018900ca00420000000000000000038e035d00660000000000e0000000000000000001660000000000000000000001dc000000000000000002300000000000000062000000dd0000000000b100a701990000000901fe00000040000000000000000001ac0000000000000000003c000001c4015d0000000000000000000000000000000000000000000001340000000000000000011f00000246012a00710000008400000000000000ef013100000000000000c80000019f00000000000000000000000000000000018f010000000000000000000000000000000069000000f5000000d001f700b601910000034301bb00f4002f0000000000000000000000000000000000000000000002e900ff000000c000000222000000000000003d004b015a00000000000001c90000000000000124000000000000000001d00000000000000000003e00000000000004110002014700000000000000000000000000000000012c000001bf00000000000000000000000f00880227018000d2000001c100000000000000000000000000c3000000710000000000000000000000000000000000c600000104000002330000000001b40000000000000037007e01a20000012700000072002f00000000005a000002cd01660115000000c60000000003010000000000000025000000000000004001e200a200000000000000c000000000034501d803bc0000024100b80000009e0000000500f501f30157000c003100000000000000000000000000000000000000cf000000000000000000f10000000000d800ee027601dd00000000000000000000000000000125007f000001aa000002c2002c00000000000000a80000010d000000000000000001cd00000075003b018700000084000000000000000000d200000000000000000000011f00000000000001be000001da000000000000002a010e00600053019101f901f700000000000000000000000001de00000000014a0000000000000000000000000000000001640000000000000000000000000000000000000000000000e4017c00000000000000000000000000dc000001f3003e00000000000000000000000000000000008a011c00a600000100000001b900c7000000000000011000000000000001de023501f200000000003d03490096012c02320288012d00f900000124003d000000000000000000000000000003b101e0028b0000007c02620052005e0091020c0022010902270000000001930000000001e0000000000165000000000230000000000000012d0000016e00000000000000000000000000000000000000fe00f501ec0000006b00000000025200f70000000000000203004b00e0000000c00000000000000000009200000000013b0000019a0000000001f3000000000000000000000000000001e50000000000000000000000a2000000000162000000ac011701ac0000021a001900000047000000000000000000000202009a00000318023a008c00000230021d0000000000000000000000000007000000000000017d0100000000000000000000000000009d0175000000890000000000000000014100000000000000e201040000021800000000000000000000000000000000020d0151000000000000000000000000020f0097000001540000007f019d00d3022500000000012401c9004e000000000000000000000000000000000000012c00a80000018c00000000012c0000005a001c019a0067003f0000016701340000022000000000012501740000000000000000022a000000000000004a000000000000000000000000001801920000000000230000000000000000017901d3011e0000000000000000001500a40000005e0000010f0000023e0000000000000000000000c90000009f02110000025b000000000000000000000284009900000167000000000000000000000000000001bf005702ad00b0013d00000108003a000000000000000000000000014b01aa0000013800000000000000000000004e00870000000000000083023c000000000000012b000000130000000002350000024b010f021500a6002701250107000f01a4001e00000000000000000000000000000000000000000000010d000000000000014400000000011301180000022a00d300000000000000c7000000000128003e00af01b701590000002d00000000020400b30000000001740000000000000000000000d1000001a8005e0000000000cc000001c2007301430000000000000000000001bc000000000000000001f00000004e00bb00000057011700bf0000020a009d000000000000000700000000018e023c0000000001960000000000000000000000310000000001b30000000000000000000000000000000000000000012301830000023a00000000000000000000011d0000000000000000000000000000000000000000000000bc018b018201170000000000dd0000000000000000017b000000000000000001f70000014000000061000000e201c7037201470000017001e7006c00000000002801c2000000000000023c028e016f00000000005a00a500e30054000000ad01280000000001c1000800000000000002410000000001b30000024200000000000000000000013a01bf000000000000000000000000000000000000013701140000000000000000026500000143000001200180005200f7014800310186000000000000000000c6000001a50217020000000000021400000000000000000066000000000000000000000000000000000000000000f20000020501be00ae01940000021102340030004e00000000000000000000000001060000000002f200a200fb02c1000000b5000000000000000000000000001d000002420000000001cd00000000000000000000000000b301c8008e0000000000000000014f0000000000000223014700c6000000000000000000000000000000000000000001a700c000000000023600000000000002bc00cd0000000001c2000000d600ff00000000014e01d50000007400000000000001c1000000000000000001a1000000fc000002370000000001af000000000035008301db007401b3000000000000000000000126000001b40000010704ce00000000000000000053000000000023019f000000000000004501e400000000000000000000000001da01ce00000089013600000000001800c00000007401990000015500000000000000000000000000ca0000057e000000d50000000000000000000000000000000000d101d901610000000000000000000000000000000001d50080014d010301da0044000000000000007e00000100000000000000013b01c10000000000000037001f00b50087000000000000000000de0000000001870000000000000000000000000251017401c800ab011600680051023501f8001102a0000000000000000000000000000000a501d10000000001510000000001aa00000000019d0000015f000001c700000000000000000000000000e7003f021a01c1005701ca00000000000000bd006a0000000001ea017c000000000000000001110000000000000088000000000123046c00a201cb00650240785000000000000000000000000001ca00000000000000000000011f00940000013c01e6021c00fd000000000000001400000000011000000000000001ea000000000000007d0000007a000000330209000000ff000000000000000000000000000000000189016a0000000000000000000000000167008a0000000000000000000000000000000000000000000000f601f701290000000000e4000000000000000001f500500190000001fb02fb04d901f300000000008e0230013d0000015d0000000001fe007f000000000000004500000000000000000331000d017200000000009b0168004600af0141011400000000000001ee00180013000000000000000004bc02090251000000000000000000800000000002170000000000000000000000060000000000000010017f00000000015902720000000000000000016b0057010a000000000163000001ea00000000014000000102021e0258000000000296000000000000000001fa0092000000000000000000000000000000000090000001510000000001cc01c50228024b004f00e50053000003f20000000000e1000001730000000000000000000000b1018800000121000000000253000000000000004300b1000000000225006e00000000000000000000020a02220091000100000000003c015d000000000000001b000000170192000000000000000000000000000001ed016d01f4000000fb0000000000000000000000000000010b00000000023f00d7017000000000017301e1000000a3019a0000000a003602080000020b000001db0000020e015f00000000000000000249000000560094021d000000b802000000000000000121000000000000000000fc019c0442000001260000005900000000000001c6004d000000a100000089023e0000000000000000000000000000022a000000cd01800000000000db0027008901cd0000000001a100000000000000000000000000000000000000000112000000000000000000000000000000000111000000000000000000db00000000000000b001e602f0015700000165004c00000000008f0228014e0000016700000000000000000000000000000000005a0af0000000cf0000019800000000014f000001a300000000000001a400000004000001d0022200ae0000023a0051012300c700120000009b006e01c4000000060251000000000000022f00000000019e0000021600000000024700000000000001ae0000000000000000000002000000007d012601ca00650000000000000000000000c6000000000114018f00000000000000000000000000000000000000bb00000000018900d00000009e000001c900000000000000000000000000000000000000000000000000e00126022f0de401d8022d00000175000000000000002a000001f1000000000000000000000000000000000000004100e1238c001800a4013d00000000000000000000001600000231018e000001b800000000000000000000000000a101b70000000000000000000000000000000000000000000001370000012c0000000000000000000a00000000006701350000000001fe00000000026d0000000000c2000001a7016f0000000000000000000000000000006a0010000000000000000000000000000000000000000000eb0000020c01540191000000000216002f001900780064029a000000000000025c0000000000000000000000ef00aa00000000023c0000000000000000001d00e300000000003701d0000001920278000000000000000001be0059011c00000000017d02770000002400000002000000000145029a0000000002df000005a5000000000206000000c60000007900000000000000000000000000c7000001bf0000000001d90000000000000130005800760000000000ea00ef0000000001b500000000000000f0000002340000000001a500000000000000000032016e0078000000000000000000c3000000000000000000000000009400000000008500550169000000000000000000540000004501e40000000000000000000000000231006901c100000000013e000000000092000000000000000001500000000000d801a5000001eb018b002300000000001000d8004601a90000000000000000000000c801bf000001d1000000000000000000000247009a0259007f01e6010b000000000030000001a3000000000000020c000002500000000001af005a00000000016801ec00000086000001170000000000e4000000000061001000000000000000000000000001d3000000f00000009901ff0068000d004901f6000000000000000000000000000000000a32000001570000000000000000000000000000000001580284000000000000000000000000000001f200e8015d096f01d70051000000000000009e016c0002000001ff01dd00000000000000000000000000000000008500000126000000000267000001d8000000000000003d0000000000000000021700000000012d082a029c008e000000000145000000fc00780000000000de0014000001de00000000011a01f200f8000000000000000000000070000000000204000000000000003e000000040000000001cf00d5016d000000000000000000ce00000000015d01a1000000000000000000000000000000000000000000f4000001ff00ff000000d30000000000000000000001e30085000000000277020b0000000000000088012c0000013b00c3023d000000000203000000000000004700000000000000000000000000000000000000000000004e0167001c017e010b00000000000000000000000000380000019200000000020f0000000000000000000000b6000002100000000000000494000000000000000000000000001101800000000000000000000000000000015f015f007d00ea00ef020000000000000000000000000000fe017e0221000000000000000000000000013c0000001500960000000000000000000000000000000000000000014a0000016100000226017202380089001e004f000000a40000002d0000026300000000000000000000017d00ca000001110060000000000000000001bd0043000000000000022800760000000000000000000000000000012a02180000016b019400000000002900000000001d000002bc019000000000000000000000000000000000010c000001010000000000000000000000000000000001040000023d000001e100000000000001840000005b00a4000000fd0149000000000000000000000000043201530000000000000000023f014800000000005301c500bc01c80000000000000000012f00000000000000000187009500000000000000710175020800000000004802d400ac00dc0089023f00330000012f00040000000000cb0256021e00000000018900bc000000000000007f00000000019d0000000000000000003b019c01f5000000000000011600150000022600000000000000000000000001080000000002250000027e0000000000000000000000af0000016e01c300420000001a023d00000000030e015600000089000000000250000000000055020e0000000000ce000001ac000000000156000000000000002400000000000000aa00000000022c0101000000a3022e00c800130000000000940000000000000000000000000000000002200000000001a4000000000000000000000000000001a7000000000000000000000000000001f70000000000000127005400000000000000ab01880003000001e1000000000000000000000000000001210000000000b70000018d00000000000000000000000000000000005f000000000000023e0257000000000000013600da0000000001e20059008101740000000001e10000002a00000000000000000000014400000000000000000000000000d8000000000000000000000076000401140017000001d300f7002a01bc00000000000000d500000000000001b201ae0000000000000000000000000000000000000000013600000122000000fa000000000000000000ba000000c700b70000000000000000000000000000013100bc000001a60000000000000000000000000000006c0223000000000000000000000000000000000000000000e00050020c000001ba01890000000000c7002d000000000069019500000000000000a9000000000000000000c80000000004390000000000000000000000000000000000410000003901d1000000000000000000000246008f01b2018a012b02010113000000000000000000000000000001410189000000000000000000000000000000000000000000ca000000000000000000000000000000be0086000001b90167000000000000025600000020009a007500f400e30000000002670000017c0000000000000000010e022a000000c50195001f000000000000000000780000000000f3000000cb000000000000000000320000000001370000000001a901bb0000002e01ea0168000000570000003f01e3000000000000000000f200000000017300000000014500000000000000000000000000000000014a0000000001e900000000000001d50000005e0000000000da010901b70000000001e4000000000000000001c6000000000000000000000000000000650220007c00000110000002150000000001b200000000000000000096023c000000000086017f0000000000000081035a00000123000000e5006b0000004a00000011000001140265000000000000000001db00e70000000000ad02690061000001f200000000000001fd01a0004300020000000000000016015b0000000001120000000000ba00000000014f000000000000065800000000000000000000000000e7000001e000520000002600e7006100000383000001cd0129004e00000000000000000000022e007f000000000126000000000000000001df00920000003f024206b600000000000000000000010d025700a90017008400000147000000f5004301a901310000001200000000002d000000000000000001f8000000000000000000000000000001fe0000000000000000000000000000000000000000000b016f00000000000000b501a3000002020152000000000000000000000000000000bb00000000000000f100000203000000000000000000000000000000000000008a0000000000000000000000000000013b00000136000000c5000000890203000002fb00000132004700000091000000000000000000000000003c000000000000015f0000010100fd000000a20000000001700039000001d4000000630212000000f600db0000000000f501c2000002070000000000000000000000000000000000140000017f013c00000109000000000000000001a20090004c000000f10000000000000000000000000135000000f8000002200000012d000000000000003f000000000098012d038903e20000000000000000028f000000000140000001f001780000021e000000000010004c000000aa01970000000000000000010f00000000000000d7016b049a00a30000000000000000000000000000003f0000009200000078022900000003003401aa0000057e01b1009c020d0134020c0174000000000000000000000000018d019000000000000000000000000000000000000000000000010605a502010000000000000000013300fc000000000237000000000000000000b9000000a800a4015300f901f40000000000b8000002100000000000f6014400000000013002300029000000000000004e0000000000bd00000180013901380000000000000000001e0000013f0000000001bc0000021300310000000000a900b0000000dc0084023d000000000000022f00e4000001d7021001330000018f000000000000000000000000000000000197020501ec000000000000021f0000005f000000000118011500000234000001f9000000000000001b01c60248000000000000000000000000007b0000000000ac0173020c000000000000000000000000000000000055000000000239009601890000000000000000000000ca0000000001b800a6015700000000000000000024000000000000000000ca023501130000000000dc0000000000c2038f00000000000000000000020500000011000000000000000001a8000001310000019601b6000000000000019f00000000000000000000000000000000000000000127017200610000002f010e022800000000000000a901ec0087000000000000000000000249000000b200000183018d000000000000000000a60000000000000062000000000000015f0000011200000000000000d1001a000001e4016e004f00e10000014b0000002800000000005b00000000000001b00000029200000000000000c80000000000000000000000000000000000140442000000320000002e01bd0000000000be01bb0000021b022101a30048000001180000000000000000000000000000000001330000000000000000000000000000000000000000000000bc000000000000000000000000013f00b4000001a1014b00000090000000000000000001430000006c00dd01110000000000000000000000000000000000000000020400000156017b00b80000000000000000006b00000000000000ba00b3024e00e002770000012901d10081000000000000000001a40000000000000000004702680141003501d000000000000000000000011a006c01a5019b0000013200000000000000000000013801d50000013c0000000001a2000000000000004e00000000000000cd000004170197000000000000000000000000010701af0000021901c50000000000000000001a00a50073019800fa0000000000000000018d00000000000000e2000002180000018000000000000000000000008a00750000010100a6000000ce000000000000000d0000000000a201d70000015201c40003003b000000000000005301f3019401df000000000000000002250000000000000000000000000149000000000000000000000000021f01420000000000000000000000000114001000b5015f00da010e021801c1007600f500000000000000000000000001b70000018c00000000014500000000000000770000011102260000022c012a01bb0000000000000037014702200000000001cc00430000003400000000007900b5000001270000000000e000000000000f01e2002e022d000000000130000001e200b60074022e000000000000000001ee01ec0073000000000000025400000060000000000006011f015d00000c85020e000000000000000001450000000000000000000000000000008500000000000000e5000001e500000000000000000000000000000000007e00000000009a019100000000011100000000000001220000000000ce000001e10000000000000000004000000000000001f4000001390000000001050000000000000141000000e9000000000000020b000001ee0030000000000000005101fc0150000000000000000000000000000001f50000000000000000000001b400000000000c0237016e006c00000035013400000000000001c200000000009d00e0000000000000000000000000000000ec01ad000e020300000000000000000000000000000000008d0000000001b50000000000000000000000000000012d00000000005900fa01fd0000009c00000045000000000098000000000000023000f0025c000000000000014f016200000000000000000000000000000000003700000078000000670214013d00c301d000000000023f005001fc000000000000015f000000000000000000120000017c00cd0000000000000000000000000000002e00000000000000f6000001c60000000000000140000000f1000001d0021b00960000000000000000015300000000009900000138000000000000000001e400000000000001320000000001b700000211000000000000004802dd00ac00000155011a030200ce00e401a8000001df015d00000000000000000000021101fa00000288000000000000009800540075022800000000000000000092018f01de01ff000001b4017b0000000000000000013a0037024300000187000001dc000000000000005c000000000000010800000000000002110000000000000000000000f20000022d023400000000013a000000a2002400c300e3007500000159000000000000000002210000000000e90000000000000000021b000000000000000000ce000000ba0000018f00000000013b000000000000001f0000000001f4021d016a038902820047000000000288000000ac02180079023a000000000000000000000000000c021b000000000000019400000000027700000000000000000000018f00000000000000000187000000bd0000023c01210118023f001300000000000000000000000000000000023901a800000000000001ad00000005000000a8019e00000174000002c100000000000000000059014a03860000000001da0069000000350000000000c1017d00c2000001bd0000000001530000000000230263003b004d000001930000021d023c00a5007e00660000000000b40000000000000000000000000278000000000010000000100129002301aa00000221000000000000000000000194000002070276000000000000000000000000000000000124000000360000000000000000000000000000023f00ae0000000001990000000001f20000000000ab00a001890000000000000174000000000000000000000063000000c6000000000158000000000122000000000000000001df016201c5000000000211000000000000005e000000000000009b016b000000000000013800000000000000000000005d0000000000000000003a000000370071002c01bd000001c4015600000000000001f40000019600000000012000000000001100000000000000000000012e00000000000000000000000000000000002e000000bf000001e401780000000000000000000000000000019801110062000000000164011600000000006b0000000000e40000000000e4000001680000000000000000019b01f5000001680000000000000000000000000069000000e00000000000b800c701e30000000a000000000057000000000000000001ae000000000000014b0045000000f401cd000000b1000000000000000000000000000000000000013700000000000000000000000001340000021f0000009b0000000000000162000000000000000000cd000001a3000000000000000000000000003101a1022d0000021a000001690000000000000000006f000000fc0000000001fa00e7019802e000000030018e01ec01ff02150000000000000091026c000000000000006e00000108000000cb0000000000000000000c01c500b3022700000207002401cc000000000000013b004700000000000001da0000000000000000006700000000000001c70000014c0000000000000269000000000000000001380000024300000000027e000000e40029004b01ce008f00d8016901c800000000000000000000000000ed007201a40000000000000000000000000000000000710000010e01e9023c0000000001bf00000000000000390000020f0000017c0000000000530000000000000090000000000124000000d6000000000000000000000000002701f00000000000a201e70000000000000000000000000000000001e400000000000001ff000000c50000000001310006015d00160000000000000000000000000000049e0000000000d0000000000000000002200000000000e00000000001e70000000000000000000000000000014c0081010601e6008b000000360000000000cb02060000011a000001900000000001dd00000000003f027900000086003f00000000000000da00d600a5000002700000013400000000000000f600000282000000000000002f00120131005701ff0230023400000000000000000000000001eb00000000014b00000000000000000000000c020c0000016c004b0000001f013e000000fd0000000000000000000000e6019f00000000000000000000000000e500a202000000000001ec000000000000000000000000008e0000011e0000016d000000000131000000120000012000000068000001f2000002150000000000420000009b000000000000018300fd0000000001860000000000000000002300000000000001e10000005a000000000000008100660214025a017200000000000002230000001a01ef000000000167000000160000000000000000000000000177000000000000000000000000000000000000019a00f9000001ee0000000000000149010e000000e7000002130067012600000181014b000000000061009700000000014001ab01be0000000001f7000000000000000000000000000001fe00000000000000000000000000aa00000167000000c8011f01f300000000001a0131005d000000000000000000f00204030900000000000000970114006c022600c000000000000000000000000000000000000000000181000000000000000000000000000001800000009f00000000000000560170000000000000000001090000021d00000000000000000000000000000000022002750000000000000000000000000000009e0000015c00000000000000e9022d017201b6004101f8004f026700000000001101140000000000000000000000b300000197000000000139000000000000001f00cb0000000000000000003c0224002f000000000000000000a1000000000235000000000000006e021b000c024d01f000000000001901970000000000000000000002c100000185000000000000000000000000008a00ff000000a602040116000000000000000000000000000000000000022700a00000000000000000000000000000000000a10000017200000000000000000000000000000000005a02220000018a00000000005b0000016d00a204a500b60000000001bb00000149000000000000000000200051021900000000000000000084000000000000000000000000000000000241001200000275000000c800000028013f001701ab002300000000000000790000000000000000018800000000010e00000000000000000000000000000120000000000000000000000000000000670000000000a600b201ef022b0000000000000000000000d500000000018201a30000000000000000000000000000006200cf0077000a000000f80114014400ec000000000000000001d3000000000151000000000000000000000000005d013900c00000028800a20000000000000000000000000000000000000000019700bb000000000000000000380000006101bb0000003001830000000000000000000000000000012601a50000000000000000000000000000012700ba000000000000000000000000000000000000000000c00000018501780000000000820000000000150000018c008201600000000002190000000003bd0067000000e8000001c80197000001750000000000000000000001df0041000000000000000000000000000000630000000000ea000000b701890000024d01f5000a00000022008a00000000000001b600000000013f0000000000000000000001c90000000000940000000000000000000000000000013b00000000000000000000000000000000012b0000006b01390000013a019b0000002a00c6002600cc0000000001ab00000000000000000000000000000190000001110000000000000000000001ba00000069000000fb0000020c024d0200019e000000000189003200620000000000f3000000ff000003ac00000000000000000108011c000000c30000000000000000000001c6001e007d00000000000001d1000000000000000000000000000001d300a20000000000000076017d00000000000000000003014d000000000000000000000000000000000000002d00000000000000000000000000bd0000000000d40000000001cb000000ea0000020301d502b6008600000076010d00000019017409e601e900000000000000000108000002440000000001bd00000000003800d9000000750000000000440000004300000000000000000000011a0000000000c80000039000720000000000270217000000000000004701ea000000000000000004590000000001db00000000000000000119012a005500b80007023a015c0014000000000000000000000000000000000000000000d7000000000000000000000000000000da0000000001e50000000000000000000000000000008302310132019201040000006300000000018b00b20004010f000000000000000001d4000000000000003c01a80000008b000000000000000000e000000000000000000000012000000000000000000000000000ca014b002a006b0058027e001801ff0000000000830001

def mix (v : ℕ) : Vec → ℕ
  | [] => v
  | x :: xs => mix (v * 179 + x) xs

def db (m a : Vec) :=
  let h := mix (m.sum + m.length * 200) a * 12345678901347 % 18446744073709551557
  let d := (offsets >>> (10 * (h % 16384))) % 1024
  (cells >>> (16 * ((h / 16384 + d) % 16384))) % 65536

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 10000 in
theorem passed_db : passed db = true := by decide +kernel
end Cert

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277883.main) := by
  classical
  apply Blocks.reduce
  apply Blocks.counting_of_groups
  intro β q _ s hk he
  have hp : 0 < (Blocks.groups q s).ncard := by omega
  have hf := Set.finite_of_ncard_pos hp
  obtain ⟨M,hM⟩ := (Set.ncard_pos hf).mp hp
  have hw : 3 ∣ Cert.wt q s := ⟨M.card,Blocks.size_groups q hM⟩
  have := (Cert.good_of_passed q Cert.passed_db s hk ⟨hf,he.le⟩ hw).2.1
  omega
