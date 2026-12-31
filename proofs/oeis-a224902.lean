import OMAStatements.S_oeis_a224902
import Mathlib


namespace OMA.P_oeis_a224902

open PowerSeries
open Finset hiding mk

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

open OMA.S_oeis_a224902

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

private lemma parity (m : ℕ) (hm : ¬ 2 ∣ m) : s (m^4) ≡ 1 [ZMOD 2] := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp at hm
  | one => simp [s,sigma]
  | coprime a b _ _ hab ha hb =>
    have e (i) : sigma i = ArithmeticFunction.sigma 1 i := by simp [sigma,ArithmeticFunction.sigma_apply]
    have h := (ha (fun d => hm (dvd_mul_of_dvd_left d _))).mul
      (hb (fun d => hm (dvd_mul_of_dvd_right d _)))
    simpa only [mul_pow,s,e,ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      ((hab.pow_left 4).pow_right 4),Nat.cast_mul,one_mul] using h
  | prime_pow p k hp hk =>
    have h2 : ¬2 ∣ p := fun d => hm (dvd_pow d hk.ne')
    have hd : (p : ℤ) ≡ 1 [ZMOD 2] := by
      rw [Int.ModEq,Int.emod_eq_of_lt (by decide : (0:ℤ) ≤ 1) (by decide : (1:ℤ) < 2)]
      omega
    rw [← pow_mul,← mul_one (p^(k*4)),part hp _ _ hp.not_dvd_one,show s 1 = 1 by decide,mul_one]
    have a (j : ℕ) : T p j ≡ (j : ℤ)+1 [ZMOD 2] := by
      induction j with
      | zero => simp [T]
      | succ j ih => simpa [step] using ih.add (hd.pow (j+1))
    exact (a _).trans (by rw [Int.ModEq];push_cast;omega)

private lemma weight (e m : ℕ) (hm : ¬2 ∣ m) :
    (w224902 (2^e*m) : ℤ) = 2*16^e*s (m^4) := by
  have h4 : ¬2 ∣ m^4 := fun d => hm (Nat.prime_two.dvd_of_dvd_pow d)
  have h : s (2*(2^e*m)^4) - s ((2^e*m)^4) = 2*16^e*s (m^4) := by
    rw [mul_pow,← pow_mul,← mul_assoc,← pow_succ',part Nat.prime_two _ _ h4,
      part Nat.prime_two _ _ h4,step,pow_succ,mul_comm e 4,pow_mul]
    push_cast
    ring
  unfold s at h
  have h0 : (0:ℤ) ≤ 2*16^e*(sigma (m^4) : ℤ) := by positivity
  rw [w224902,Nat.cast_sub (by omega)]
  exact h

-- Cumulative weights along n, n/2, ... are 2 modulo 4.
private def b (n : ℕ) : ℤ :=
  let e := n.factorization 2
  (T 16 e * s ((n/2^e)^4) - 1) / 2

private lemma bp (e m : ℕ) (hm : ¬2 ∣ m) :
    2*b (2^e*m) + 1 = T 16 e * s (m^4) := by
  have f : (2^e*m).factorization 2 = e := by
    rw [Nat.factorization_mul (by positivity) (by rintro rfl; simp at hm),
      Nat.prime_two.factorization_pow,Finsupp.add_apply,Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hm,add_zero]
  have t : T 16 e ≡ 1 [ZMOD 2] := by
    clear f
    induction e with
    | zero => simp [T]
    | succ e ih =>
      rw [step]
      have z : (16:ℤ)^(e+1) ≡ 0 [ZMOD 2] :=
        Int.modEq_zero_iff_dvd.mpr (dvd_pow (by decide) (by omega))
      norm_num
      simpa using ih.add z
  have he := t.mul (parity m hm)
  rw [Int.ModEq,one_mul] at he
  simp only [b,f,Nat.mul_div_cancel_left _ (by positivity : 0 < 2^e)]
  omega

private lemma sg (p k m : ℕ) (hp : p.Prime) (hm : 0 < m) :
    s ((p^(k+1)*m)^4) ≡ s ((p^k*m)^4) [ZMOD (p : ℤ)^(k+1)] := by
  obtain ⟨e,u,hu,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  have hv : ¬ p ∣ u^4 := fun d => hu (hp.dvd_of_dvd_pow d)
  have t (j : ℕ) : T p (k+j) ≡ T p k [ZMOD (p : ℤ)^(k+1)] := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← add_assoc,step]
      refine Int.ModEq.trans ?_ ih
      rw [Int.modEq_iff_dvd,sub_add_cancel_left,dvd_neg]
      exact pow_dvd_pow _ (by omega)
  have a (j) : s ((p^j*(p^e*u))^4) = T p ((j+e)*4) * s (u^4) := by
    rw [← mul_assoc,← pow_add,mul_pow,← pow_mul,part hp _ _ hv]
  rw [a,a]
  apply Int.ModEq.mul_right
  convert (t (3*k+4*e+4)).trans (t (3*k+4*e)).symm using 2 <;> omega

private lemma gb : G b := by
  intro p k n hp hn
  obtain ⟨e,m,hm,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 2 (by decide)
  by_cases h : p = 2
  · subst p
    rw [← mul_assoc,← pow_add,← mul_assoc,← pow_add,show k+1+e=k+e+1 by omega]
    have f := bp (k+e+1) m hm
    rw [step,add_mul,← bp (k+e) m hm] at f
    have d : (2:ℤ)^(k+1+1) ∣ 16^(k+e+1)*s (m^4) := by
      apply dvd_mul_of_dvd_left
      rw [show (16:ℤ) = 2^4 by decide,← pow_mul]
      exact pow_dvd_pow _ (by omega)
    rw [pow_succ'] at d
    obtain ⟨v,hv⟩ := d
    rw [Int.modEq_iff_dvd]
    push_cast
    refine ⟨-v,?_⟩
    rw [mul_neg]
    push_cast at f
    rw [hv,mul_assoc] at f
    omega
  have u : ¬2 ∣ p := fun d => h ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp d).symm
  have a (j) : 2*b (p^j*(2^e*m)) + 1 = T 16 e * s ((p^j*m)^4) := by
    rw [mul_left_comm, bp e _ (Nat.prime_two.not_dvd_mul
      (fun d => u (Nat.prime_two.dvd_of_dvd_pow d)) hm)]
  have hm' : 0 < m := Nat.pos_of_ne_zero (fun t => by simp [t] at hm)
  have t := (sg p k m hp hm').mul_left (T 16 e)
  rw [← a,← a,Int.modEq_iff_dvd,add_sub_add_right_eq_sub,← mul_sub] at t
  have cp : IsCoprime (p : ℤ) 2 := by
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr (Nat.prime_two.coprime_iff_not_dvd.mpr u).symm
  exact Int.modEq_iff_dvd.mpr (cp.pow_left.dvd_of_dvd_mul_left t)

private noncomputable def J (u : ℕ → ℤ) := X * L u
private def w (i : ℕ) : ℤ := w224902 i
private def o (_ : ℕ) : ℤ := 1
private def t (i) := 2*b i + 1

private lemma cj (u : ℕ → ℤ) (n : ℕ) (hn : 0 < n) : coeff n (J u) = (u n : ℚ) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [J,coeff_succ_X_mul,L,coeff_mk]

private lemma sumJ : J w = 2*(J t - expand 2 (by decide) (J t)) := by
  ext n
  by_cases hn : n = 0
  · simp [hn,coeff_zero_eq_constantCoeff,J]
  obtain ⟨e,m,hm,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 2 (by decide)
  have mp : 0 < m := Nat.pos_of_ne_zero (fun h => by simp [h] at hm)
  rw [cj _ _ (by positivity),w,weight e m hm,← map_ofNat (C (R := ℚ)),
    coeff_C_mul,map_sub,cj _ _ (by positivity)]
  cases e with
  | zero =>
    rw [pow_zero (2:ℕ),one_mul,coeff_expand_of_not_dvd _ _ _ hm,t,show 2*b m+1 = s (m^4) by
      simpa [T] using bp 0 m hm]
    norm_num
  | succ e =>
    rw [t,bp _ _ hm,pow_succ' (2:ℕ),mul_assoc (2:ℕ),coeff_expand_mul,cj _ _ (by positivity),t,bp _ _ hm,step]
    push_cast
    ring

private lemma eqJ :
    J w - 2*J o + 4*expand 2 (by decide) (J b) = -2*expand 2 (by decide) (J o) + 4*J b := by
  have h : J t = 2*J b + J o := by
    ext n
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff,J]
    | succ n =>
      rw [map_add,← map_ofNat (C (R := ℚ)),coeff_C_mul,cj _ _ (by omega),cj _ _ (by omega),
        cj _ _ (by omega)]
      simp [t,o]
  rw [sumJ,h,map_add,map_mul,map_ofNat]
  ring

private noncomputable def D (f : ℚ⟦X⟧) := X * d⁄dX ℚ f

private lemma de (f : ℚ⟦X⟧) : D (expand 2 (by decide) f) = 2*expand 2 (by decide) (D f) := by
  rw [D,expand_apply,derivative_subst (.X_pow (by decide : 2 ≠ 0)),← expand_apply 2 (by decide),
    D,map_mul,expand_X,derivative_pow,derivative_X]
  norm_num
  ring

private lemma dm (f g : ℚ⟦X⟧) : D (f*g) = f*D g + D f*g := by
  simp only [D,Derivation.leibniz,smul_eq_mul]
  ring

private lemma dp (f : ℚ⟦X⟧) (k : ℕ) : D (f^(k+1)) = (k+1)*f^k*D f := by
  rw [D,derivative_pow,Nat.add_sub_cancel,D]
  push_cast
  ring

private lemma uniq {f g c : ℚ⟦X⟧} (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (df : D f = c*f) (dg : D g = c*g) : f = g := by
  obtain ⟨u,rfl⟩ := (isUnit_iff_constantCoeff.mpr (by simp [hg]) : IsUnit g)
  suffices f * ↑(u⁻¹) = 1 by
    simpa [mul_assoc] using congrArg (fun z : ℚ⟦X⟧ => z * u) this
  apply derivative.ext
  · rw [Derivation.map_one_eq_zero]
    apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
    rw [mul_zero,← D,dm,df,D,derivative_inv]
    have h : (↑u : ℚ⟦X⟧) * ↑(u⁻¹) = 1 := u.mul_inv
    unfold D at dg
    linear_combination -f*(↑(u⁻¹) : ℚ⟦X⟧)^2 * dg - c*f*↑(u⁻¹)*h
  · rw [← u.mul_inv,map_mul,map_mul,hg,hf]

-- Clear the denominators in A = (1+X)/(1-X) · Q⁴/Q(X²)².
private lemma relation {A Q : ℚ⟦X⟧} (ha : Sol A w) (hq : Sol Q b) :
    ((1-X) * expand 2 (by decide) Q)^2 * A = (1-X^2) * Q^4 := by
  let P : ℚ⟦X⟧ := 1-X
  have hp : D P = -J o * P := by
    have h : d⁄dX ℚ P = -L o * P := by
      unfold o
      simpa [P] using (factor 0).2
    rw [D,h,J]
    ring
  have hd {f u} (h : Sol f u) : D f = J u * f := by rw [D,h.2,J,mul_assoc]
  rw [show (1-X^2 : ℚ⟦X⟧) = expand 2 (by decide) P by simp [P]]
  change (P * expand 2 (by decide) Q)^2 * A = expand 2 (by decide) P * Q^4
  apply uniq (c := -2*expand 2 (by decide) (J o) + 4*J b)
  · simp [P,ha.1,hq.1]
  · simp [P,hq.1]
  · rw [dm,dp _ 1,dm,hp,de,hd hq,hd ha,← eqJ,map_mul]
    push_cast
    ring
  · rw [dm,dp _ 3,de,hp,map_mul,map_neg,hd hq]
    push_cast
    ring

private lemma fourth (q : ℤ⟦X⟧) : ∃ r : ℤ⟦X⟧, q^4 = expand 2 (by decide) q ^ 2 + 4*r := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let φ := PowerSeries.map (Int.castRingHom (ZMod 2))
  have h : φ (q^2 - expand 2 (by decide) q) = 0 := by
    have he : PowerSeries.map (frobenius (ZMod 2) 2) (expand 2 (by decide) (φ q)) = (φ q)^2 :=
      MvPowerSeries.map_frobenius_expand 2 (by decide)
    rw [map_sub,map_pow,← he,ZMod.frobenius_zmod]
    simp [φ]
  have hd (i : ℕ) : 2 ∣ coeff i (q^2 - expand 2 (by decide) q) := by
    have t := congrArg (coeff i) h
    simp only [φ,coeff_map,Int.coe_castRingHom,map_zero] at t
    simpa only [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_ofNat] using t
  choose z hz using hd
  have e : q^2 = expand 2 (by decide) q + 2*mk z := by
    rw [add_comm,← sub_eq_iff_eq_add,← map_ofNat (C (R := ℤ))]
    apply PowerSeries.ext
    intro i
    rw [coeff_C_mul,coeff_mk,hz]
  refine ⟨mk z * (expand 2 (by decide) q + mk z),?_⟩
  rw [show (4:ℕ) = 2*2 by rfl,pow_mul,e]
  ring

private noncomputable abbrev liftZ := PowerSeries.map (Int.castRingHom ℚ)
private noncomputable def O : ℚ⟦X⟧ := mk fun i => if i = 0 then 1 else 2

private lemma residue (q : ℤ⟦X⟧) (hq : constantCoeff q = 1) (A : ℚ⟦X⟧)
    (h : ((1-X) * expand 2 (by decide) (liftZ q))^2 * A = (1-X^2) * liftZ q ^ 4) :
    ∃ u : ℤ⟦X⟧, A = O + 4 * liftZ u := by
  have ho : (1-X)*O = 1+X := by
    rw [sub_mul,one_mul]
    ext i
    cases i with
    | zero => simp [coeff_zero_eq_constantCoeff,O]
    | succ i =>
      rw [map_sub,coeff_succ_X_mul]
      cases i <;> norm_num [O,coeff_X,coeff_one]
  obtain ⟨r,hr⟩ := fourth q
  have ht : liftZ q ^ 4 = expand 2 (by decide) (liftZ q)^2 + 4*liftZ r := by
    rw [← map_pow,hr]
    simp only [liftZ,map_add,map_mul,map_pow,map_ofNat,map_expand]
  let d := ((1-X)* expand 2 (by decide) q)^2
  obtain ⟨v,hv⟩ := (isUnit_iff_constantCoeff.mpr (by simp [d,hq]) : IsUnit d)
  have e : liftZ v = ((1-X)*expand 2 (by decide) (liftZ q))^2 := by rw [hv]; simp [liftZ,d]
  refine ⟨(↑(v⁻¹) : ℤ⟦X⟧) * ((1-X^2)*r),?_⟩
  apply (v.isUnit.map liftZ).mul_right_inj.mp
  rw [mul_add,mul_left_comm (liftZ v) 4,← map_mul,← mul_assoc (v : ℤ⟦X⟧),v.mul_inv,one_mul,e,h,ht]
  simp only [liftZ,map_mul,map_sub,map_one,map_pow,map_X]
  linear_combination -(1-X)*(expand 2 (by decide) (liftZ q))^2 * ho

private lemma positive (n : ℕ) : 0 ≤ a224902 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [a224902,expLogSeq]
    | succ n =>
      rw [a224902,expLogSeq]
      apply div_nonneg _ (by positivity)
      exact sum_nonneg fun i _ => mul_nonneg (by positivity) (ih (n-i) (by omega))

end OMA.P_oeis_a224902

open OMA.P_oeis_a224902 OMA.S_oeis_a224902 PowerSeries in
open Finset hiding mk in
theorem OMA.solution : type_of% @OMA.S_oeis_a224902.main := by
  have sol (u : ℕ → ℤ) : Sol (F (expLogSeq fun i => (u i : ℚ)) 1) u := by
    refine baseSol _ _ (by simp [expLogSeq]) fun n => ?_
    rw [expLogSeq,Nat.cast_add,Nat.cast_one]
  choose z hz using integral _ _ (sol b) gb
  let q := PowerSeries.mk z
  have he : F (expLogSeq fun i => (b i : ℚ)) 1 = liftZ q := by
    simp only [F,Units.val_one,map_one,mul_one]
    ext i
    simp [q,liftZ,coeff_map,hz]
  have hq : constantCoeff q = 1 := by
    have h := hz 0
    rw [expLogSeq] at h
    rw [← coeff_zero_eq_constantCoeff,show q = mk z by rfl,coeff_mk]
    exact_mod_cast h.symm
  have hb := sol b
  rw [he] at hb
  have ha : Sol (mk a224902) w := by
    unfold a224902
    simpa [F,w] using sol w
  obtain ⟨u,hu⟩ := residue q hq _ (relation ha hb)
  intro n hn
  have a : a224902 n = 2+4*((coeff n u : ℤ) : ℚ) := by
    rw [← coeff_mk n a224902,hu,map_add,← map_ofNat (C (R := ℚ)) (n := 4),coeff_C_mul]
    simp [O,liftZ,coeff_map,show n ≠ 0 by omega]
  have p := positive n
  rw [a] at p
  have h : (0 : ℤ) ≤ 2+4*coeff n u := by exact_mod_cast p
  refine ⟨(2+4*coeff n u).toNat,?_,by omega⟩
  rw [a,← Int.cast_natCast,Int.toNat_of_nonneg h]
  push_cast
  rfl
