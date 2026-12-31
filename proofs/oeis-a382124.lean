import OMAStatements.S_oeis_a382124
import Mathlib


namespace OMA.P_oeis_a382124

open PowerSeries Finset

private def G (c : ℕ → ℤ) :=
  ∀ p k n : ℕ, p.Prime → 0 < n →
    c (p ^ (k+1) * n) ≡ c (p ^ k * n) [ZMOD (p : ℤ) ^ (k+1)]

private noncomputable def L (b : ℕ → ℤ) : ℚ⟦X⟧ := mk fun i => (b (i+1) : ℚ)

-- Removing one Euler factor preserves every Gauss congruence.
private lemma factor (d : ℕ) :
    G (fun i => if d+1 ∣ i then ((d+1 : ℕ) : ℤ) else 0) ∧
    d⁄dX ℚ (1-X^(d+1)) =
      - L (fun i => if d+1 ∣ i then ((d+1 : ℕ) : ℤ) else 0) * (1-X^(d+1)) := by
  constructor
  · intro p k n hp hn
    rw [pow_succ' p,mul_assoc]
    dsimp only
    split_ifs with ha hb hb
    · rfl
    · obtain ⟨t,ht⟩ := ha
      have h : ¬p ∣ t := by
        rintro ⟨u,rfl⟩
        apply hb
        refine ⟨u,mul_left_cancel₀ hp.ne_zero ?_⟩
        rw [ht,mul_left_comm]
      rw [Int.modEq_iff_dvd,zero_sub,dvd_neg,← Nat.cast_pow,Int.natCast_dvd_natCast]
      apply ((hp.coprime_iff_not_dvd.mpr h).pow_left (k+1)).dvd_of_dvd_mul_right
      rw [← ht,← mul_assoc,← pow_succ']
      exact dvd_mul_right _ _
    · exact (ha (dvd_mul_of_dvd_right hb p)).elim
    · rfl
  · rw [map_sub, Derivation.map_one_eq_zero, derivative_pow, derivative_X, mul_one]
    rw [zero_sub,neg_mul,neg_inj,mul_sub,mul_one]
    ext i
    rw [← map_natCast (C (R := ℚ)),coeff_C_mul,coeff_X_pow,map_sub,coeff_mul_X_pow']
    simp only [L,coeff_mk]
    rcases lt_trichotomy i d with h|rfl|h
    · simp [h.ne,Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (Nat.succ_lt_succ h),
        show ¬d+1 ≤ i by omega]
    · simp
    · have e : d+1 ∣ i-(d+1)+1 ↔ d+1 ∣ i+1 := by
        rw [← Nat.dvd_add_self_left (m := d+1) (n := i-(d+1)+1),show d+1+(i-(d+1)+1) = i+1 by omega]
      simp [h.ne',show d+1 ≤ i by omega,e]

private noncomputable def F (a : ℕ → ℚ) (u : ℤ⟦X⟧ˣ) : ℚ⟦X⟧ :=
  mk a * PowerSeries.map (Int.castRingHom ℚ) (u : ℤ⟦X⟧)

private def Sol (f : ℚ⟦X⟧) (b : ℕ → ℤ) :=
  constantCoeff f = 1 ∧ d⁄dX ℚ f = L b * f

-- Multiply by (1 - X^(d+1))^z. The equivalence at one step treats both signs.
private lemma adjust (a : ℕ → ℚ) (u : ℤ⟦X⟧ˣ) (b : ℕ → ℤ)
    (hs : Sol (F a u) b) (d : ℕ) (z : ℤ) :
    ∃ v : ℤ⟦X⟧ˣ, Sol (F a v) (fun i => b i - z * (if d+1 ∣ i then ((d+1 : ℕ) : ℤ) else 0)) := by
  let w (i : ℕ) : ℤ := if d+1 ∣ i then ((d+1 : ℕ) : ℤ) else 0
  let P : ℚ⟦X⟧ := 1-X^(d+1)
  have cp : constantCoeff P = 1 := by simp [P]
  have np : P ≠ 0 := fun h => by simp [h] at cp
  have hu : IsUnit (1-X^(d+1) : ℤ⟦X⟧) := isUnit_iff_constantCoeff.mpr (by simp)
  let v (i : ℤ) := u * hu.unit ^ i
  let c (i : ℤ) (j : ℕ) := b j - i * w j
  let T (i : ℤ) := Sol (F a (v i)) (c i)
  have step (i : ℤ) : T (i+1) ↔ T i := by
    have e : F a (v (i+1)) = F a (v i) * P := by
      simp [F,v,zpow_add,P,mul_assoc]
    have l : L (c (i+1)) = L (c i) - L w := by
      ext j
      simp [L,c,add_mul,sub_sub]
    have h : d⁄dX ℚ P = -L w * P := (factor d).2
    simp only [T, Sol, e, map_mul, cp, mul_one, l]
    rw [← sub_eq_zero (a := d⁄dX ℚ _), show
        d⁄dX ℚ (F a (v i)*P) - (L (c i)-L w)*(F a (v i)*P) =
        (d⁄dX ℚ (F a (v i)) - L (c i) * F a (v i))*P by
          rw [Derivation.leibniz,h]; simp only [smul_eq_mul]; ring,
        mul_eq_zero,or_iff_left np,sub_eq_zero]
  refine ⟨v z, show T z from ?_⟩
  induction z using Int.induction_on with
  | zero => simpa [T,c,v] using hs
  | succ i ih => exact (step i).mpr ih
  | pred i ih => exact (step _).mp (by simpa using ih)

private lemma lead {f b} (hs : Sol f b) (n : ℕ) (h : ∀ i < n, b (i+1) = 0) :
    coeff (n+1) f * (n+1) = (b (n+1) : ℚ) := by
  rw [← coeff_derivative,hs.2,coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (L b)*coeff j f),
    sum_range_succ,sum_eq_zero,zero_add,Nat.sub_self,coeff_zero_eq_constantCoeff,hs.1,mul_one,L,coeff_mk]
  exact fun i hi => by simp [L,h i (mem_range.mp hi)]

private lemma baseSol (a : ℕ → ℚ) (c : ℕ → ℤ) (ha : a 0 = 1)
    (hr : ∀ n, a (n+1) = (∑ i ∈ range (n+1), (c (i+1) : ℚ)*a (n-i)) / (n+1)) :
    Sol (F a 1) c := by
  simp only [F,Units.val_one,map_one,mul_one]
  refine ⟨by rw [← coeff_zero_eq_constantCoeff,coeff_mk,ha],?_⟩
  ext n
  rw [coeff_derivative,coeff_mk,hr,div_mul_cancel₀ _ (by positivity),coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (L c)*coeff j (mk a))]
  simp only [L, coeff_mk]

private lemma recover {a : ℕ → ℚ} {u : ℤ⟦X⟧ˣ} {b} (hs : Sol (F a u) b)
    (n : ℕ) (h : ∀ i < n, b (i+1) = 0) : ∃ z : ℤ, a n = z := by
  let v := (↑(u⁻¹) : ℤ⟦X⟧)
  let φ := PowerSeries.map (Int.castRingHom ℚ)
  have e : F a u * φ v = mk a := by
    simp only [F,φ,v,mul_assoc,← map_mul,Units.mul_inv,map_one,mul_one]
  refine ⟨coeff n v,?_⟩
  rw [← coeff_mk n a,← e,coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (F a u)*coeff j (φ v)),
    sum_range_succ',Nat.sub_zero,coeff_zero_eq_constantCoeff,hs.1,one_mul,sum_eq_zero,zero_add]
  · simp [φ,coeff_map]
  intro i hi
  have t := mem_range.mp hi
  have hh := lead hs i (fun j hj => h j (hj.trans t))
  rw [h i t,Int.cast_zero,mul_eq_zero,or_iff_left (by positivity)] at hh
  rw [hh,zero_mul]

private lemma divG {b} (hg : G b) (d : ℕ) (h : ∀ i < d, b (i+1) = 0) :
    ((d+1 : ℕ) : ℤ) ∣ b (d+1) := by
  rw [Int.natCast_dvd,Nat.dvd_iff_prime_pow_dvd_dvd]
  rintro p (_|k) hp ⟨n,hn⟩
  · simp
  have hn' : 0 < n := Nat.pos_of_ne_zero (fun e => by simp [e] at hn)
  have ht : 0 < p^k*n := mul_pos (pow_pos hp.pos _) hn'
  have hl : p^k*n < d+1 := by
    rw [hn,pow_succ',mul_assoc]
    exact lt_mul_of_one_lt_left ht hp.one_lt
  have e := hg p k n hp hn'
  have hz : b (p^k*n) = 0 := by
    simpa [Nat.sub_add_cancel ht] using h (p^k*n-1) (by omega)
  rw [← hn,hz] at e
  rwa [← Int.natCast_dvd,Nat.cast_pow,← Int.modEq_zero_iff_dvd]

-- Strip the Euler factors in increasing degree. After n steps
-- the remaining series is 1 modulo X^(n+1).
private lemma integral (a : ℕ → ℚ) (c : ℕ → ℤ) (hs : Sol (F a 1) c)
    (hc : G c) (n : ℕ) : ∃ z : ℤ, a n = (z : ℚ) := by
  suffices ∃ u b, Sol (F a u) b ∧ G b ∧ ∀ i < n, b (i+1) = 0 by
    obtain ⟨u,b,hf,_,h⟩ := this
    exact recover hf n h
  induction n with
  | zero => exact ⟨1,c,hs,hc,by simp⟩
  | succ d ih =>
    obtain ⟨u,b,hf,hg,h⟩ := ih
    obtain ⟨z,hz⟩ := divG hg d h
    obtain ⟨v,hv⟩ := adjust a u b hf d z
    refine ⟨v,_,hv,?_,?_⟩
    · intro p k n hp hn
      exact (hg p k n hp hn).sub (((factor d).1 p k n hp hn).mul_left z)
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h'|rfl
    · simp [h i h', Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (Nat.succ_lt_succ h')]
    · simp [hz,mul_comm]

open OMA.S_oeis_a382124

private def s (n : ℕ) : ℤ := sigma n
private def T (p k : ℕ) := ∑ i ∈ range (k+1), (p : ℤ)^i

private lemma step (p k) : T p (k+1) = T p k + (p : ℤ)^(k+1) :=
  sum_range_succ _ _

private lemma part {p : ℕ} (hp : p.Prime) (k m : ℕ) (hm : ¬ p ∣ m) :
    s (p^k*m) = T p k * s m := by
  have e (i) : sigma i = ArithmeticFunction.sigma 1 i := by simp [sigma,ArithmeticFunction.sigma_apply]
  simp only [s,e,ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
    ((hp.coprime_iff_not_dvd.mpr hm).pow_left k),ArithmeticFunction.sigma_apply_prime_pow hp]
  simp [T]

private lemma twice (k : ℕ) : T 2 (k+2) = T 2 k + 3*2^(k+1) := by
  rw [step,step 2 k]
  push_cast
  rw [pow_succ (2 : ℤ) (k+1)]
  ring

private lemma third (n) : 3 ∣ s n * s (2*n) := by
  by_cases h : n = 0
  · simp [h,s,sigma]
  obtain ⟨k,m,hm,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h 2 (by decide)
  rw [← mul_assoc,← pow_succ',part Nat.prime_two _ _ hm,part Nat.prime_two _ _ hm,
    mul_mul_mul_comm]
  apply dvd_mul_of_dvd_left
  clear h
  induction k with
  | zero => norm_num [T,sum_range_succ]
  | succ k ih =>
    rw [twice,mul_add,mul_comm _ (T 2 k)]
    exact dvd_add ih (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

private lemma good (c : ℕ → ℤ) (hc : ∀ n, s n * s (2*n) = 3*c n) : G c := by
  intro p k n hp hn
  obtain ⟨e,m,hm,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  let i := k+e
  rw [← mul_assoc,← pow_add,← mul_assoc,← pow_add,show k+1+e = i+1 by omega]
  by_cases h : p = 2
  · subst p
    have a (j) : 3*c (2^j*m) = T 2 j*T 2 (j+1)*s m^2 := by
      rw [← hc,← mul_assoc,← pow_succ',part hp _ _ hm,part hp _ _ hm]
      ring
    rw [Int.modEq_iff_dvd]
    refine ⟨-(2^e*T 2 (i+1)*s m^2),mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by decide) ?_⟩
    change 3 * (c (2^i*m) - c (2^(i+1)*m)) = _
    rw [mul_sub,a,a,twice,show i+1=k+1+e by omega,pow_add]
    simp [i]
    ring
  have a (j) : c (p^j*m) = T p j ^ 2 * c m := by
    apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by decide)
    have h2 : ¬p ∣ 2*m := fun hd => ((hp.dvd_mul.mp hd).elim
      (fun d => h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d)) hm)
    rw [← hc,mul_left_comm 2,part hp _ _ hm,part hp _ _ h2]
    linear_combination T p j ^ 2 * hc m
  rw [a,a]
  apply Int.ModEq.mul_right
  apply Int.ModEq.pow
  change T p (i+1) ≡ T p i [ZMOD _]
  rw [step,Int.modEq_iff_dvd,sub_add_cancel_left,dvd_neg]
  exact pow_dvd_pow _ (by omega)

private lemma cube (A : ℤ⟦X⟧) (n : ℕ) :
    coeff n A % 3 = coeff (3*n) (A^3) % 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let B := PowerSeries.map (Int.castRingHom (ZMod 3)) A
  have h : PowerSeries.map (frobenius (ZMod 3) 3) (expand 3 (by decide) B) = B^3 :=
    MvPowerSeries.map_frobenius_expand 3 (by decide)
  apply (ZMod.intCast_eq_intCast_iff _ _ 3).mp
  change Int.castRingHom (ZMod 3) _ = Int.castRingHom (ZMod 3) _
  rw [← coeff_map,← coeff_map,map_pow]
  change coeff n B = coeff (3*n) (B^3)
  rw [← h,coeff_map (frobenius (ZMod 3) 3),coeff_expand_mul,ZMod.frobenius_zmod]
  rfl

end OMA.P_oeis_a382124

open OMA.P_oeis_a382124 OMA.S_oeis_a382124 PowerSeries Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a382124.main := by
  choose c hc using third
  have e (j) : ((sigma j*sigma (2*j) : ℕ) : ℚ) = 3*c j := by
    have h := hc j
    unfold s at h
    exact_mod_cast h
  have hs : Sol (F a382124 1) c := by
    refine baseSol _ _ (by simp [a382124,expLogSeq]) fun n => ?_
    unfold a382124
    rw [expLogSeq]
    simp only [e,Nat.cast_add,Nat.cast_one,mul_div_cancel_left₀ _ (by norm_num : (3:ℚ) ≠ 0)]
  choose z hz using integral _ _ hs (good c hc)
  let A := PowerSeries.mk z
  have ha : mk a382124 = PowerSeries.map (Int.castRingHom ℚ) A := by
    ext i
    simp [A,coeff_map,hz]
  have hd : d⁄dX ℚ (mk a382124) = L c * mk a382124 := by simpa [F] using hs.2
  have h3 : d⁄dX ℚ (mk a382124 ^ 3) = (3 * L c) * mk a382124 ^ 3 := by
    rw [derivative_pow,hd]
    norm_num
    ring
  have hb (n) : a382125 n = coeff n (mk a382124 ^ 3) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => simp [coeff_zero_eq_constantCoeff,constantCoeff_mk,a382124,a382125,expLogSeq]
      | succ n =>
        rw [a382125,expLogSeq,div_eq_iff (by positivity)]
        rw [Nat.cast_add,Nat.cast_one]
        rw [← coeff_derivative,h3,mul_assoc,← map_ofNat (C (R := ℚ)),coeff_C_mul,coeff_mul,
          Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (L c)*coeff j (mk a382124 ^ 3)),
          mul_sum]
        apply sum_congr rfl
        intro i _
        rw [← ih (n-i) (by omega),e,L,coeff_mk,mul_assoc]
        rfl
  intro n
  rw [hz,hb,ha,← map_pow,coeff_map]
  simpa [A] using cube A n
