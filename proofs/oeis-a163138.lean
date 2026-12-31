import OMAStatements.S_oeis_a163138


namespace OMA.P_oeis_a163138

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

private def stable (s : ℕ → ℤ⟦X⟧) : Prop :=
  ∀ p, Nat.Prime p → ∀ i, PowerSeries.map (Int.castRingHom (ZMod p)) (s (p*i)) =
    PowerSeries.map (Int.castRingHom (ZMod p)) (s i)

variable (s : ℕ → ℤ⟦X⟧)

private noncomputable def A (i j : ℕ) := coeff j (s i ^ i)
private noncomputable def B (i j : ℕ) :=
  A s i j + coeff j (X * (s i)^(i-1) * d⁄dX ℤ (s i))

private lemma ratio (i j : ℕ) : (i:ℤ)*B s i j = ((i+j:ℕ):ℤ)*A s i j := by
  have h : X*d⁄dX ℤ (s i ^ i) = C (i:ℤ)*(X * (s i)^(i-1) * d⁄dX ℤ (s i)) := by
    rw [derivative_pow,map_natCast]; ring
  have t := congrArg (coeff j) h
  rw [coeff_C_mul] at t
  rw [B,mul_add,← t,A,Nat.cast_add,add_mul]
  cases j <;> simp only [coeff_zero_X_mul,coeff_succ_X_mul,coeff_derivative,Nat.cast_succ,Nat.cast_zero,zero_mul,mul_comm]

private lemma stepB (hs : stable s) {p k i j : ℕ} (hp : p.Prime) (hi : 0 < i)
    (hm : p^k ∣ i+j) : (p:ℤ)^(k+1) ∣ B s i j - B s (p*i) (p*j) := by
  obtain ⟨d,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hi.ne' p hp.ne_one
  have : Fact p.Prime := ⟨hp⟩
  let f := expand p hp.ne_zero (s i) - s (p*i)^p
  have e : PowerSeries.map (Int.castRingHom (ZMod p)) f = 0 := by
    dsimp only [f]
    rw [map_sub,map_expand,map_pow,hs p hp,sub_eq_zero]
    have t := MvPowerSeries.map_frobenius_expand p hp.ne_zero
      (f:=PowerSeries.map (Int.castRingHom (ZMod p)) (s i))
    rw [ZMod.frobenius_zmod,MvPowerSeries.map_id] at t
    exact t
  have t (n) : (p:ℤ) ∣ coeff n f := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [coeff_map] using congrArg (coeff n) e
  choose g hg using t
  have hv : (p:ℤ⟦X⟧) ∣ f := by
    refine ⟨mk g,?_⟩
    ext n
    rw [← map_natCast (C (R:=ℤ)),coeff_C_mul,coeff_mk,hg]
  have h : (p:ℤ⟦X⟧)^(d+1) ∣ expand p hp.ne_zero (s i^i) - s (p*i)^(p*i) := by
    rw [map_pow,pow_mul _ p]
    have t := raiseP hp (show (p:ℤ⟦X⟧) ∣ expand p hp.ne_zero (s i) - s (p*i)^p from hv) d
    have r := t.trans (sub_dvd_pow_sub_pow _ _ u)
    rwa [← pow_mul _ (p^d) u,← pow_mul _ (p^d) u,← he] at r
  have v : (p:ℤ)^(d+1) ∣ A s i j - A s (p*i) (p*j) := by
    obtain ⟨w,hw⟩ := h
    have l := congrArg (coeff (p*j)) hw
    rw [map_sub,coeff_expand_mul,← map_natCast (C (R:=ℤ)),← map_pow,coeff_C_mul] at l
    exact ⟨_,l⟩
  apply transfer hp hu he hm _ v
  have g := ratio s (p*i) (p*j)
  rw [← mul_add,Nat.cast_mul,Nat.cast_mul,mul_assoc,mul_assoc] at g
  linear_combination ratio s i j - mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0) g

private noncomputable def rowSum (m : ℕ) := ∑ i ∈ Icc 1 m, B s i (m-i)

private lemma gauss (hs : stable s) : G (rowSum s) := by
  intro p k n hp hn
  rw [pow_succ' p,mul_assoc]
  let m := p^k*n
  have hm : p^k ∣ m := dvd_mul_right _ _
  have sub : (Icc 1 m).image (p*·) ⊆ Icc 1 (p*m) := by
    intro i hi
    obtain ⟨u,h,rfl⟩ := mem_image.mp hi
    exact mem_Icc.mpr ⟨mul_pos hp.pos (mem_Icc.mp h).1,
      Nat.mul_le_mul_left p (mem_Icc.mp h).2⟩
  change rowSum s (p*m) ≡ rowSum s m [ZMOD (p:ℤ)^(k+1)]
  have h := sum_sdiff sub (f := fun i => B s i (p*m-i))
  rw [sum_image (fun _ _ _ _ e => mul_left_cancel₀ hp.ne_zero e),add_comm] at h
  rw [Int.modEq_iff_dvd,rowSum,rowSum,← h,← sub_sub,← sum_sub_distrib]
  apply dvd_sub
  · apply dvd_sum
    intro i hi
    obtain ⟨hi,le⟩ := mem_Icc.mp hi
    rw [← Nat.mul_sub]
    exact stepB s hs hp hi (by rwa [Nat.add_sub_of_le le])
  apply dvd_sum
  intro i hi
  obtain ⟨t,u⟩ := mem_sdiff.mp hi
  obtain ⟨hi,le⟩ := mem_Icc.mp t
  have hn : ¬p ∣ i := by
    rintro ⟨j,rfl⟩
    exact u (mem_image.mpr ⟨j,mem_Icc.mpr ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at hi),
      le_of_mul_le_mul_left le hp.pos⟩,rfl⟩)
  apply ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr
    (show ¬(p:ℤ) ∣ i by exact_mod_cast hn)).pow_left.dvd_of_dvd_mul_left
  rw [ratio s,Nat.add_sub_of_le le,← Nat.cast_pow]
  apply dvd_mul_of_dvd_left
  rw [Int.natCast_dvd_natCast,pow_succ']
  exact mul_dvd_mul_left p hm

private def recA (c : ℕ → ℤ) : ℕ → ℚ
  | 0 => 1
  | n+1 => (∑ i ∈ range (n+1), (c (i+1) : ℚ)*recA c (n-i)) / (n+1)

private lemma past {f g : ℚ⟦X⟧} {j : ℕ} (h : ∀ k ≤ j, coeff k f = coeff k g) (i : ℕ) :
    coeff j (f^i) = coeff j (g^i) := by
  have d : X^(j+1) ∣ f-g := X_pow_dvd_iff.mpr fun k hk => by
    rw [map_sub,h k (by omega),sub_self]
  have t := X_pow_dvd_iff.mp (d.trans (sub_dvd_pow_sub_pow _ _ i)) j (by omega)
  rwa [map_sub,sub_eq_zero] at t

open OMA.S_oeis_a163138

private noncomputable def H (q : ℤ) (z : ℕ → ℤ) (i : ℕ) : ℤ⟦X⟧ := C (q^i) + mk z

private lemma row (q : ℤ) (z : ℕ → ℤ) (f : ℚ⟦X⟧) (N m : ℕ) (hm : m ≤ N)
    (hz : ∀ j < N, coeff j f = (z j:ℚ)) :
    (m:ℚ)*coeff m (logSeriesTrunc q f N) = (rowSum (H q z) m:ℚ) := by
  rw [logSeriesTrunc,map_sum,mul_sum,rowSum,Int.cast_sum,← sum_subset (Icc_subset_Icc_right hm)]
  · refine sum_congr rfl fun i hi => ?_
    obtain ⟨t,u⟩ := mem_Icc.mp hi
    let φ := PowerSeries.map (Int.castRingHom ℚ)
    have e : coeff (m-i) ((C ((q:ℚ)^i)+f)^i) = coeff (m-i) ((φ (H q z i))^i) := by
      refine past (fun j hj => ?_) i
      simp only [φ,H,map_add,map_C,map_pow,coeff_map,coeff_mk,hz j (by omega),Int.coe_castRingHom]
    rw [coeff_C_mul,coeff_mul_X_pow',if_pos u,e,← map_pow]
    have r := ratio (H q z) i (m-i)
    rw [Nat.add_sub_of_le u] at r
    have h := congrArg (Int.cast (R:=ℚ)) r
    simp only [φ,coeff_map,Int.coe_castRingHom]
    push_cast at h
    have ne : (i:ℚ) ≠ 0 := by positivity
    field_simp
    exact h.symm
  intro i hi h
  simp only [mem_Icc] at hi h
  rw [coeff_C_mul,coeff_mul_X_pow',if_neg (by omega),mul_zero,mul_zero]

end OMA.P_oeis_a163138

open OMA.P_oeis_a163138 OMA.S_oeis_a163138 PowerSeries Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a163138.main := by
  intro q n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have prev (j) : ∃ z : ℤ, j < n → a163138 q j = z := by
      by_cases h : j < n
      · obtain ⟨z,hz⟩ := ih j h
        exact ⟨z,fun _ => hz⟩
      exact ⟨0,fun e => (h e).elim⟩
    choose z hz using prev
    let c := rowSum (H q z)
    have eq (j) (hj : j ≤ n) : a163138 q j = recA c j := by
      induction j using Nat.strong_induction_on with
      | h j step =>
        cases j with
        | zero => rw [a163138,recA]
        | succ j =>
          rw [a163138,recA,sum_range]
          rw [Nat.cast_succ]
          congr 1
          refine sum_congr rfl fun i _ => ?_
          have hi := i.isLt
          rw [row q z _ _ _ (by omega) (fun k hk => by rw [coeff_mk,if_pos hk,hz k (by omega)]),
            step (j-i.val) (by omega) (by omega)]
    rw [eq n le_rfl]
    apply integral _ c (baseSol _ _ (by rw [recA]) (fun i => by rw [recA]))
    apply gauss
    intro p hp i
    have : Fact p.Prime := ⟨hp⟩
    simp only [H,map_add,map_C,Int.coe_castRingHom,Int.cast_pow,pow_mul,ZMod.pow_card]
