import OMAStatements.S_oeis_a384819


namespace OMA.P_oeis_a384819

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

private lemma divF {a u b} (hi : ∀ i, ∃ z : ℤ, a i = (z : ℚ)) (hs : Sol (F a u) b)
    (d : ℕ) (h : ∀ i < d, b (i+1) = 0) : ((d+1 : ℕ) : ℤ) ∣ b (d+1) := by
  choose t ht using hi
  let φ := PowerSeries.map (Int.castRingHom ℚ)
  have e : mk a = φ (mk t) := by ext i; simp [φ,coeff_map,ht]
  have he := lead hs d h
  rw [F,e,← map_mul,coeff_map] at he
  refine ⟨coeff (d+1) (mk t * (u : ℤ⟦X⟧)),?_⟩
  apply Int.cast_injective (α := ℚ)
  simpa [mul_comm] using he.symm

-- At each stage the residual logarithmic derivative starts one degree later.
private lemma need (a : ℕ → ℚ) (c : ℕ → ℤ) (hs : Sol (F a 1) c)
    (hi : ∀ i, ∃ z : ℤ, a i = (z : ℚ)) : G c := by
  intro p k n hp hn
  have step (d : ℕ) : ∃ u b, Sol (F a u) b ∧ G (fun i => c i - b i) ∧
      ∀ i < d, b (i+1) = 0 := by
    induction d with
    | zero => exact ⟨1,c,hs,by simp [G],by simp⟩
    | succ d ih =>
      obtain ⟨u,b,hf,hg,h⟩ := ih
      obtain ⟨z,hz⟩ := divF hi hf d h
      obtain ⟨v,hv⟩ := adjust a u b hf d z
      refine ⟨v,_,hv,?_,?_⟩
      · intro q i j hq hj
        simpa only [← sub_add] using
          (hg q i j hq hj).add (((factor d).1 q i j hq hj).mul_left z)
      intro i h'
      rcases Nat.lt_succ_iff_lt_or_eq.mp h' with t|rfl
      · simp [h i t,Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (Nat.succ_lt_succ t)]
      · simp [hz,mul_comm]
  have hp0 := hp.pos
  obtain ⟨u,b,_,hg,h⟩ := step (p^(k+1)*n+p^k*n)
  have hb (j : ℕ) (hj : 0 < j) (hl : j ≤ p^(k+1)*n+p^k*n) : b j = 0 := by
    simpa [Nat.sub_add_cancel hj] using h (j-1) (by omega)
  simpa [hb _ (show 0 < p^(k+1)*n by positivity) (by omega),
    hb _ (show 0 < p^k*n by positivity) (by omega)] using hg p k n hp hn



end OMA.P_oeis_a384819

open OMA.P_oeis_a384819 OMA.S_oeis_a384819 PowerSeries Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a384819.main := by
  intro a ha h p n hp hn
  let b (i : ℕ) := (i:ℤ)^2 - a i
  have g : G b := by
    refine need (expLogCoeffs b) _ (baseSol _ _ (by rw [expLogCoeffs]) ?_) ?_
    · intro i
      rw [expLogCoeffs,sum_range]
      simp only [Nat.cast_add,Nat.cast_one]
    simpa only [isIntegerSeries,expLogSeries,coeff_mk,b] using h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have e := g p k 1 hp Nat.one_pos
    simp only [b,mul_one,Nat.cast_pow] at e
    have r : ((p:ℤ)^k)^2 - a (p^k) ≡ -((p:ℤ)-1) [ZMOD (p:ℤ)^(k+1)] := by
      cases k with
      | zero =>
        have : a 1 = 0 := by have := ha 1 le_rfl; omega
        rw [pow_zero,pow_zero,this,Int.modEq_iff_dvd]
        exact ⟨-1,by push_cast;ring⟩
      | succ k =>
        rw [ih k (by omega),Nat.cast_sub hp.one_le,Nat.cast_one]
        have t : (p:ℤ)^(k+2) ∣ ((p:ℤ)^(k+1))^2 := by
          rw [← pow_mul]
          exact pow_dvd_pow _ (by omega)
        simpa using t.modEq_zero_int.sub_right ((p:ℤ)-1)
    have v := (dvd_pow_self ((p:ℤ)^(k+1)) (by decide : 2 ≠ 0)).modEq_zero_int.sub (e.trans r)
    have u : (a (p^(k+1)) : ℤ) ≡ ↑p-1 [ZMOD ((p^(k+1):ℕ):ℤ)] := by simpa using v
    have w := hp.one_le
    have t : p ≤ p^(k+1) := Nat.le_self_pow (by omega) p
    have y := ha (p^(k+1)) (by omega)
    rw [Int.ModEq,Int.emod_eq_of_lt (by omega) (by omega),
      Int.emod_eq_of_lt (by omega) (by omega)] at u
    omega
