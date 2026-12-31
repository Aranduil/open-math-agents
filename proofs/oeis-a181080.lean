import OMAStatements.S_oeis_a181080


namespace OMA.P_oeis_a181080

section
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
end

open Finset
private lemma raiseP {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) {a b : R}
    (h : (p:R) ∣ a-b) (k : ℕ) : (p:R)^(k+1) ∣ a^(p^k)-b^(p^k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ p, pow_mul, pow_mul]
    let x := a^(p^k)
    let y := b^(p^k)
    have e : (p:R)^(k+2) ∣ (x-y+y)^p - y^p := by
      apply hp.dvd_add_pow_sub_pow_of_dvd
      · exact (pow_dvd_pow _ (show k+2 ≤ (k+1)*p by nlinarith [hp.two_le])).trans
          (by rw [pow_mul]; exact pow_dvd_pow_of_dvd ih p)
      · rw [pow_succ']
        exact mul_dvd_mul_left _ ih
    rwa [sub_add_cancel] at e

-- Raising a polynomial congruence modulo p lifts it one power at a time.
open Polynomial in
private lemma chooseP {p : ℕ} (hp : p.Prime) {i k : ℕ} (h : p^k ∣ i) (j : ℕ) :
    (p:ℤ)^(k+1) ∣ (i.choose j:ℤ) - (p*i).choose (p*j) := by
  have e : (p : ℤ[X]) ∣ (X^p+1) - (X+1)^p := by
    rw [add_pow_prime_eq' hp,one_pow]
    simp only [← sub_sub,sub_self,zero_sub,dvd_neg]
    exact dvd_mul_right _ _
  have w : (p : ℤ[X])^(k+1) ∣ expand ℤ p ((X+1)^i) - (X+1)^(p*i) := by
    obtain ⟨r,rfl⟩ := h
    rw [map_pow,map_add,expand_X,map_one,pow_mul,(pow_mul _ p _),pow_mul]
    exact (raiseP hp e k).trans (sub_dvd_pow_sub_pow _ _ r)
  obtain ⟨u,hu⟩ := w
  have v := congrArg (fun f : ℤ[X] => f.coeff (p*j)) hu
  rw [← map_natCast (Polynomial.C (R:=ℤ)),← map_pow] at v
  exact ⟨u.coeff (p*j),by
    simpa only [coeff_sub,coeff_expand_mul' hp.pos,coeff_X_add_one_pow,coeff_C_mul] using v⟩

private lemma changeP {p k i : ℕ} (hp : p.Prime) (hi : p^k ∣ i) {a b : ℤ}
    (h : (p:ℤ)^(k+1) ∣ a-b) : (p:ℤ)^(k+1) ∣ a^i-b^(p*i) := by
  apply Int.modEq_iff_dvd.mp
  refine ((Int.modEq_iff_dvd.mpr h).pow _).trans ?_
  have : Fact p.Prime := ⟨hp⟩
  have e : (p:ℤ) ∣ a-a^p := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [ZMod.pow_card]
  obtain ⟨r,rfl⟩ := hi
  rw [← mul_assoc,pow_mul a _ r,pow_mul a _ r,pow_mul a p]
  exact (Int.modEq_iff_dvd.mpr (raiseP hp e k)).pow r

open PowerSeries

private lemma transfer {p k s i m u : ℕ} (hp : p.Prime) (hu : ¬p ∣ u) (hi : i = p^s*u)
    (hm : p^k ∣ m) {x y : ℤ} (e : (i:ℤ)*x = m*y) (hy : (p:ℤ)^(s+1) ∣ y) :
    (p:ℤ)^(k+1) ∣ x := by
  have hc := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr
    (show ¬(p:ℤ) ∣ u by exact_mod_cast hu)
  apply hc.pow_left.dvd_of_dvd_mul_left
  have t := mul_dvd_mul (Int.natCast_dvd_natCast.mpr hm) hy
  rw [← e,hi,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,mul_assoc,← pow_add,
    show k+(s+1) = s+(k+1) by omega,pow_add] at t
  exact (mul_dvd_mul_iff_left (pow_ne_zero s (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0))).mp t

private def A (i j : ℕ) : ℤ := i.choose j
private def W (i j : ℕ) := 2*A i j - A (i-1) j
private def J (i j : ℕ) := i-j
private def B (i j : ℕ) := W i j*A i j^(J i j)

private lemma ratio {i : ℕ} (hi : 0 < i) (j : ℕ) :
    (i:ℤ)*W i j = ((i+j:ℕ):ℤ)*A i j := by
  cases i with
  | zero => omega
  | succ i =>
    cases j with
    | zero => simp [W,A]
    | succ j =>
      have h := congrArg (Nat.cast (R:=ℤ)) (Nat.add_one_mul_choose_eq i j)
      simp only [W,A,Nat.add_sub_cancel,Nat.choose_succ_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_one] at h ⊢
      linear_combination h

private lemma stepB {p k i j : ℕ} (hp : p.Prime) (hi : 0 < i) (hm : p^k ∣ i+j) :
    (p:ℤ)^(k+1) ∣ B i j - B (p*i) (p*j) := by
  obtain ⟨s,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hi.ne' p hp.ne_one
  have v : p^s ∣ i := ⟨u,he⟩
  have e : (i:ℤ)*(W i j-W (p*i) (p*j)) =
      ((i+j:ℕ):ℤ)*(A i j-A (p*i) (p*j)) := by
    have h := ratio (mul_pos hp.pos hi) (p*j)
    rw [← mul_add] at h
    push_cast only [Nat.cast_mul] at h
    rw [mul_assoc,mul_assoc] at h
    linear_combination ratio hi j - mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0) h
  have t : (p:ℤ)^(s+1) ∣ A i j-A (p*i) (p*j) := chooseP hp v j
  have w := transfer hp hu he hm e t
  let d := min s k
  have pJ : p^d ∣ J i j := by
    have x := (pow_dvd_pow p (min_le_left s k)).trans v
    have y := (pow_dvd_pow p (min_le_right s k)).trans hm
    exact Nat.dvd_sub x ((Nat.dvd_add_right x).mp y)
  have a := changeP hp pJ ((pow_dvd_pow _ (Nat.succ_le_succ (min_le_left s k))).trans t)
  have z : W i j*A i j^(J i j)-W (p*i) (p*j)*A (p*i) (p*j)^(J (p*i) (p*j)) =
      W i j*(A i j^(J i j)-A (p*i) (p*j)^(p*J i j)) +
      (W i j-W (p*i) (p*j))*A (p*i) (p*j)^(p*J i j) := by simp only [J,Nat.mul_sub];ring
  rw [B,B,z]
  refine dvd_add ?_ (dvd_mul_of_dvd_left w _)
  rcases le_total k s with h|h
  · rw [show d = k from min_eq_right h] at a
    exact dvd_mul_of_dvd_right a _
  rw [show d = s from min_eq_left h] at a
  exact transfer hp hu he hm (by rw [← mul_assoc,ratio hi,mul_assoc]) (dvd_mul_of_dvd_right a (A i j))

private def rowSum (m : ℕ) := ∑ i ∈ Icc 1 m, B i (m-i)

private lemma gauss : G rowSum := by
  intro p k n hp hn
  rw [pow_succ' p,mul_assoc]
  let m := p^k*n
  have hm : p^k ∣ m := dvd_mul_right _ _
  have sub : (Icc 1 m).image (p*·) ⊆ Icc 1 (p*m) := by
    intro i hi
    obtain ⟨u,h,rfl⟩ := mem_image.mp hi
    exact mem_Icc.mpr ⟨mul_pos hp.pos (mem_Icc.mp h).1,
      Nat.mul_le_mul_left p (mem_Icc.mp h).2⟩
  change rowSum (p*m) ≡ rowSum m [ZMOD (p:ℤ)^(k+1)]
  have h := sum_sdiff sub (f := fun i => B i (p*m-i))
  rw [sum_image (fun _ _ _ _ e => mul_left_cancel₀ hp.ne_zero e),add_comm] at h
  rw [Int.modEq_iff_dvd,rowSum,rowSum,← h,← sub_sub,← sum_sub_distrib]
  apply dvd_sub
  · apply dvd_sum
    intro i hi
    obtain ⟨hi,le⟩ := mem_Icc.mp hi
    rw [← Nat.mul_sub]
    exact stepB hp hi (by rwa [Nat.add_sub_of_le le])
  apply dvd_sum
  intro i hi
  obtain ⟨t,u⟩ := mem_sdiff.mp hi
  obtain ⟨hi,le⟩ := mem_Icc.mp t
  have hn : ¬p ∣ i := by
    rintro ⟨j,rfl⟩
    exact u (mem_image.mpr ⟨j,mem_Icc.mpr ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at hi),
      le_of_mul_le_mul_left le hp.pos⟩,rfl⟩)
  unfold B
  apply dvd_mul_of_dvd_left
  apply ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr
    (show ¬(p:ℤ) ∣ i by exact_mod_cast hn)).pow_left.dvd_of_dvd_mul_left
  rw [ratio hi,Nat.add_sub_of_le le,← Nat.cast_pow]
  apply dvd_mul_of_dvd_left
  rw [Int.natCast_dvd_natCast,pow_succ']
  exact mul_dvd_mul_left p hm

open OMA.S_oeis_a181080

private lemma row (N m : ℕ) (hm : m ≤ N) :
    (m:ℚ) * coeff m (logSeriesTrunc N) = (rowSum m:ℚ) := by
  rw [logSeriesTrunc,map_sum,mul_sum,rowSum,Int.cast_sum,
    ← sum_subset (Icc_subset_Icc_right hm)]
  · refine sum_congr rfl fun i hi => ?_
    obtain ⟨t,u⟩ := mem_Icc.mp hi
    rw [coeff_C_mul,coeff_mul_X_pow',if_pos u,map_sum]
    simp only [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
    simp only [sum_ite_eq,mem_range]
    have z : (if m-i < i+1 then ((i.choose (m-i):ℕ):ℚ)^(i-(m-i)+1) else 0) =
        (A i (m-i):ℚ)^(J i (m-i)+1) := by
      split
      · simp [A,J]
      · simp [A,J,Nat.choose_eq_zero_of_lt (show i < m-i by omega)]
    rw [z,B,Int.cast_mul,Int.cast_pow,pow_succ]
    have r := ratio t (m-i)
    rw [Nat.add_sub_of_le u] at r
    have h := congrArg (Int.cast (R:=ℚ)) r
    push_cast at h
    have ne : (i:ℚ) ≠ 0 := by positivity
    field_simp
    linear_combination -(A i (m-i):ℚ)^(J i (m-i))*h
  intro i hi h
  simp only [mem_Icc] at hi h
  rw [coeff_C_mul,coeff_mul_X_pow',if_neg (by omega),mul_zero,mul_zero]

end OMA.P_oeis_a181080

open OMA.P_oeis_a181080 OMA.S_oeis_a181080 PowerSeries Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a181080.main := by
  refine integral _ _ (baseSol _ _ (by rw [a181080]) ?_) gauss
  intro n
  rw [a181080,sum_range,one_div,inv_mul_eq_div]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [row _ _ (by have := j.isLt; omega)]
  · simp
