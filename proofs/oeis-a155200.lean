import OMAStatements.S_oeis_a155200
import Mathlib


namespace OMA.P_oeis_a155200

open PowerSeries Finset

private def G (c : ℕ → ℤ) :=
  ∀ p k n : ℕ, p.Prime → 0 < n →
    c (p ^ (k+1) * n) ≡ c (p ^ k * n) [ZMOD (p : ℤ) ^ (k+1)]

private lemma liftPower {p : ℕ} (hp : p.Prime) (x : ℤ) (k : ℕ) :
    x ^ (p ^ (k+1)) ≡ x ^ (p ^ k) [ZMOD (p : ℤ) ^ (k+1)] := by
  have : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero =>
    rw [pow_zero, pow_one, pow_one, pow_one, Int.modEq_iff_dvd,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [ZMod.pow_card]
  | succ k ih =>
    rw [Int.modEq_iff_dvd] at *
    let a := x ^ (p ^ k)
    let b := x ^ (p ^ (k+1))
    have h : (p : ℤ) ^ (k+2) ∣ (a-b+b)^p - b^p := by
      apply hp.dvd_add_pow_sub_pow_of_dvd
      · exact (pow_dvd_pow _ (show k+2 ≤ (k+1)*p by nlinarith [hp.two_le])).trans
          (by rw [pow_mul]; exact pow_dvd_pow_of_dvd ih p)
      · rw [pow_succ']
        exact mul_dvd_mul_left _ ih
    rw [sub_add_cancel] at h
    simpa only [a,b,← pow_mul,← pow_succ] using h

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

open OMA.S_oeis_a155200

private lemma sqGauss : G (fun n => 2^(n^2)) := by
  intro p k n hp hn
  let x := (2:ℤ)^(n^2)
  simp only [mul_pow, mul_comm _ (n^2),pow_mul]
  have e := (liftPower hp x k).pow (p^(k+1))
  have f := (liftPower hp x k).pow (p^k)
  rw [← pow_mul x (p^k),mul_comm (p^k),pow_mul] at e
  simpa only [x,sq,pow_mul] using e.trans f

-- The k=0 summand is odd and all the others are even.
private def c : ℕ → ℕ
  | 0 => 1
  | n+1 => ∑ k ∈ range (n+1), n.descFactorial k * 2^(k*(k+1)) * c (n-k)

private lemma scale (n : ℕ) :
    Odd (c n) ∧ (n.factorial : ℚ) * a n = 2^n * (c n : ℚ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [a,c]
    | succ n =>
      rw [a,c]
      constructor
      · rw [sum_range_succ']
        apply Even.add_odd
        · rw [even_iff_two_dvd]
          exact dvd_sum fun i _ => dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (dvd_pow_self _ (by positivity)) _) _
        · simpa using (ih n (by omega)).1
      rw [Nat.factorial_succ,Nat.cast_mul,mul_comm _ (n.factorial : ℚ),mul_assoc,
        mul_comm _ (_ / _),div_mul_cancel₀ _ (by positivity),mul_sum,Nat.cast_sum,mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have h := Nat.le_of_lt_succ (mem_range.mp hk)
      rw [← Nat.factorial_mul_descFactorial h]
      push_cast
      have he : (k+1)^2 = k*(k+1)+(k+1) := by ring
      have eq : (2:ℚ)^(n+1) = 2^(k+1)*2^(n-k) := by
        rw [← pow_add,show k+1+(n-k) = n+1 by omega]
      rw [eq,he,pow_add]
      linear_combination (n.descFactorial k : ℚ)*2^(k*(k+1))*2^(k+1)*(ih (n-k) (by omega)).2

end OMA.P_oeis_a155200

open OMA.P_oeis_a155200 OMA.S_oeis_a155200 PowerSeries Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a155200.main := by
  intro n
  have hsol : Sol (F a 1) (fun i => 2^(i^2)) := by
    apply baseSol _ _ (by rw [a])
    intro j
    rw [a]
    push_cast
    rfl
  obtain ⟨z,hz⟩ := integral a _ hsol sqGauss n
  obtain ⟨hc,he⟩ := scale n
  have hc0 := hc.pos
  rw [hz] at he
  have hz' : 0 < z := by
    have h : 0 < (n.factorial : ℚ) * (z : ℚ) := by rw [he]; positivity
    exact_mod_cast pos_of_mul_pos_right h (by positivity)
  have ez : (z.toNat : ℚ) = (z : ℚ) := by rw [← Int.cast_natCast, Int.toNat_of_nonneg hz'.le]
  have ht : n.factorial*z.toNat = 2^n*c n := by
    apply Nat.cast_injective (R := ℚ)
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ez] using he
  have hpos : 0 < z.toNat := by omega
  obtain ⟨k,m,hm,hk⟩ := Nat.exists_eq_two_pow_mul_odd hpos.ne'
  have val (j t : ℕ) (ho : Odd t) : padicValNat 2 (2^j*t) = j := by
    have ht0 := ho.pos
    rw [padicValNat.mul (by positivity) ht0.ne',padicValNat.pow,padicValNat.self (by decide),
      padicValNat.eq_zero_iff.mpr (.inr (.inr (by rw [Nat.odd_iff] at ho; omega)))]
    simp
  have h := congrArg (padicValNat 2) ht
  rw [padicValNat.mul (Nat.factorial_ne_zero _) hpos.ne',hk,val k m hm,val n _ hc] at h
  have hl := sub_one_mul_padicValNat_factorial (p := 2) n
  norm_num at hl
  have hd := Nat.digit_sum_le 2 n
  refine ⟨m,hm,?_⟩
  rw [hz,← show k = (Nat.digits 2 n).sum by omega,← hk]
  exact ez.symm
