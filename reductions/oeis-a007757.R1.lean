import OMAStatements.S_oeis_a007757

-- Reduction oeis-a007757.R1 of A007757: Dwork-Kontsevich sequence evaluated at 2*n.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a007757_R1

open PowerSeries OMA.S_oeis_a007757

-- Ordinary primes can remain exceptional only at the two residues modulo p².
def H1 : Prop :=
  ∀ p N : ℕ, p.Prime → 7 ≤ p → p ≤ N → Even N →
    padicValRat p (harmonic (p-1)) = 2 → p^2 ∣ N^2-1 →
    padicValRat p (harmonic N - 1) ≤ 3

-- Wolstenholme primes require a residue test unless H_(p-1) already
-- vanishes modulo p^4.
def H2 : Prop :=
  ∀ p N : ℕ, p.Prime → 7 ≤ p → p ≤ N → Even N →
    3 ≤ padicValRat p (harmonic (p-1)) →
    (p ∣ N^2-1 ∨ 4 ≤ padicValRat p (harmonic (p-1))) →
    padicValRat p (harmonic N - 1) ≤ 3

-- The valuation criterion below uses signed Euler factors in place of a
-- formal logarithm. Its application follows the Dwork congruences of
-- C. Krattenthaler and T. Rivoal, arXiv:0709.1432v3, Theorem 4 and
-- Sections 11 and 12. The extra power in unitApprox narrows the
-- possible obstruction to the two harmonic tests above.

lemma vadd {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : 0 ≤ padicValRat p x) (hy : 0 ≤ padicValRat p y) :
    0 ≤ padicValRat p (x + y) := by
  by_cases h : x + y = 0
  · simp [h]
  exact (le_min hx hy).trans (padicValRat.min_le_padicValRat_add h)

lemma vsub {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : 0 ≤ padicValRat p x) (hy : 0 ≤ padicValRat p y) :
    0 ≤ padicValRat p (x - y) := by
  rw [sub_eq_add_neg]
  exact vadd hx (by rwa [padicValRat.neg])

lemma vint (p : ℕ) {x : ℚ} (h : ∃ z : ℤ, x = z) : 0 ≤ padicValRat p x := by
  obtain ⟨z,rfl⟩ := h
  rw [padicValRat.of_int]
  exact Int.natCast_nonneg _

lemma vall {x : ℚ} (h : ∀ p : ℕ, p.Prime → 0 ≤ padicValRat p x) :
    ∃ z : ℤ, x = z := by
  refine ⟨x.num, (Rat.coe_int_num_of_den_eq_one ?_).symm⟩
  by_contra hd
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd
  have hn : ¬ p ∣ x.num.natAbs := fun hn => hp.not_dvd_one
    (x.reduced ▸ Nat.dvd_gcd hn hpd)
  have : Fact p.Prime := ⟨hp⟩
  have hv := h p hp
  have hdv : 1 ≤ padicValNat p x.den :=
    (padicValNat_dvd_iff_le x.den_ne_zero).mp (by simpa using hpd)
  rw [padicValRat_def, padicValInt, padicValNat.eq_zero_of_not_dvd hn] at hv
  omega

lemma loopDerivative (m : ℕ) :
    derivative ℚ (PowerSeries.mk fun j => if m ∣ j then (m : ℚ) / j else 0) *
      (1 - X ^ m) = derivative ℚ (X ^ m) := by
  have hl (k : ℕ) : coeff k (derivative ℚ (PowerSeries.mk fun j =>
      if m ∣ j then (m : ℚ) / j else 0)) =
      if m ∣ k + 1 then (m : ℚ) else 0 := by
    rw [coeff_derivative, coeff_mk, Nat.cast_add, Nat.cast_one]
    split
    · exact div_mul_cancel₀ _ (by positivity)
    · simp
  ext k
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', hl, hl,
    coeff_derivative, coeff_X_pow]
  by_cases h : m ≤ k
  · have he : m ∣ k - m + 1 ↔ m ∣ k + 1 := by
      rw [show k + 1 = (k - m + 1) + m by omega, Nat.dvd_add_self_right]
    simp [h,he,show k + 1 ≠ m by omega]
  · by_cases he : k + 1 = m
    · simp [← he]
    · have hnd : ¬ m ∣ k+1 := fun hd => by
        have := Nat.le_of_dvd (by omega : 0 < k + 1) hd
        omega
      simp [h,he,hnd]

lemma loopVal (m p n : ℕ) (hm : 0 < m) (hp : p.Prime) :
    let l : PowerSeries ℚ := PowerSeries.mk fun j => if m ∣ j then (m : ℚ) / j else 0
    0 ≤ padicValRat p (coeff n l - if p ∣ n then coeff (n / p) l / p else 0) := by
  have : Fact p.Prime := ⟨hp⟩
  dsimp only
  rw [coeff_mk, coeff_mk]
  by_cases hd : p ∣ n ∧ m ∣ n / p
  · have hmn := hd.2.trans (Nat.div_dvd_of_dvd hd.1)
    rw [if_pos hmn, if_pos hd.1, if_pos hd.2, div_div,
      ← Nat.cast_mul, Nat.div_mul_cancel hd.1]
    simp
  have hz : (if p ∣ n then (if m ∣ n / p then (m : ℚ) / ↑(n / p) else 0) / ↑p else 0) = 0 := by
    split_ifs with hp' hm'
    · exact (hd ⟨hp',hm'⟩).elim
    · simp
    · rfl
  rw [hz, sub_zero]
  split
  next h =>
    obtain ⟨k,rfl⟩ := h
    have hk : ¬ p ∣ k := by
      rintro ⟨u, rfl⟩
      have hle : m * (p * u) = p * (m * u) := by ring
      apply hd
      rw [hle, Nat.mul_div_cancel_left _ hp.pos]
      exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
    rw [Nat.cast_mul, ← div_div, div_self (by positivity),
      one_div, padicValRat.inv, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hk]
    simp
  · simp

lemma loopODE (m : ℕ) (hm : 0 < m) (f g : PowerSeries ℚ) :
    let l : PowerSeries ℚ := PowerSeries.mk fun j => if m ∣ j then (m : ℚ) / j else 0
    derivative ℚ g = g * derivative ℚ f ↔
      derivative ℚ (g * (1 - X ^ m)) = (g * (1 - X ^ m)) * derivative ℚ (f - l) := by
  intro l
  have hn : (1 - X ^ m : PowerSeries ℚ) ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    simp [hm.ne'] at hc
  have hl : derivative ℚ l * (1 - X ^ m) = derivative ℚ (X ^ m) := loopDerivative m
  rw [Derivation.leibniz, map_sub, map_sub, Derivation.map_one_eq_zero, smul_eq_mul,
    smul_eq_mul, ← hl, ← mul_left_inj' hn]
  constructor
  · intro he
    linear_combination he
  · intro he
    linear_combination he

lemma loopBelow (g : PowerSeries ℚ) (m n : ℕ) (hm : 0 < m) :
    (∀ i < n, ∃ z : ℤ, coeff i g = (z : ℚ)) ↔
      (∀ i < n, ∃ z : ℤ, coeff i (g * (1 - X ^ m)) = (z : ℚ)) := by
  simp only [mul_sub, mul_one, map_sub, coeff_mul_X_pow']
  constructor
  · intro h i hi
    split
    · obtain ⟨a,ha⟩ := h i hi
      obtain ⟨b,hb⟩ := h (i-m) (by omega)
      exact ⟨a-b,by rw [ha,hb,Int.cast_sub]⟩
    · simpa using h i hi
  · intro h i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      obtain ⟨a,ha⟩ := h i hi
      split at ha
      · obtain ⟨b,hb⟩ := ih (i-m) (by omega) (by omega)
        exact ⟨a+b,by rw [Int.cast_add,← ha,← hb,sub_add_cancel]⟩
      · exact ⟨a,by simpa using ha⟩

lemma loopTest (f g : PowerSeries ℚ) (m p n : ℕ) (hm : 0 < m) (hp : p.Prime)
    (hmn : m < n) (hi : ∀ i < n, ∃ z : ℤ, coeff i g = (z : ℚ)) :
    let l : PowerSeries ℚ := PowerSeries.mk fun j => if m ∣ j then (m : ℚ) / j else 0
    let u := fun (f g : PowerSeries ℚ) => coeff n g -
      (coeff n f - if p ∣ n then coeff (n/p) f / p else 0)
    0 ≤ padicValRat p (u f g) ↔ 0 ≤ padicValRat p (u (f-l) (g * (1 - X ^ m))) := by
  intro l u
  have : Fact p.Prime := ⟨hp⟩
  have hv : 0 ≤ padicValRat p
      ((coeff n l - if p ∣ n then coeff (n/p) l / p else 0) - coeff (n-m) g) :=
    vsub (loopVal m p n hm hp) (vint p (hi (n-m) (by omega)))
  have he : u (f-l) (g * (1 - X ^ m)) = u f g +
      ((coeff n l - if p ∣ n then coeff (n/p) l / p else 0) - coeff (n-m) g) := by
    dsimp only [u]
    rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', if_pos hmn.le, map_sub]
    split <;> first | ring1 | rw [map_sub]; ring
  rw [he]
  exact ⟨fun h => vadd h hv, fun h => by simpa using vsub h hv⟩

lemma coeff_eq_gap {f g : PowerSeries ℚ} (hd : derivative ℚ g = g * derivative ℚ f)
    (hc : coeff 0 g = 1) (n : ℕ) (hn : 0 < n)
    (hz : ∀ i, 0 < i → i < n → coeff i g = 0) : coeff n g = coeff n f := by
  obtain _ | n := n
  · omega
  have he := congrArg (coeff n) hd
  rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i g * coeff j (derivative ℚ f)), Finset.sum_eq_single_of_mem 0
      (Finset.mem_range.mpr (Nat.succ_pos _))] at he
  · rw [hc,one_mul,Nat.sub_zero,coeff_derivative] at he
    exact mul_right_cancel₀ (by positivity : (n : ℚ) + 1 ≠ 0) he
  · intro i hi hi'
    rw [hz i (by omega) (Finset.mem_range.mp hi), zero_mul]

-- Remove Euler factors successively. The two directions cover signed multiplicities.
set_option maxHeartbeats 800000 in
lemma localDifference (f g : PowerSeries ℚ) (p n : ℕ) (hp : p.Prime) (hn : 0 < n)
    (hd : derivative ℚ g = g * derivative ℚ f)
    (hc : coeff 0 g = 1) (hi : ∀ i < n, ∃ z : ℤ, coeff i g = (z : ℚ)) :
    0 ≤ padicValRat p (coeff n g - (coeff n f -
      if p ∣ n then coeff (n/p) f / p else 0)) := by
  suffices ∀ m, m ≤ n → 0 < m → ∀ f g : PowerSeries ℚ,
      derivative ℚ g = g * derivative ℚ f → coeff 0 g = 1 →
      (∀ i < n, ∃ z : ℤ, coeff i g = (z : ℚ)) →
      (∀ i, 0 < i → i < m → coeff i g = 0) →
      0 ≤ padicValRat p (coeff n g - (coeff n f -
        if p ∣ n then coeff (n/p) f / p else 0)) by
    exact this 1 hn (by decide) f g hd hc hi (by intros; omega)
  clear hd hc hi f g
  intro m hmn
  induction hmn using Nat.decreasingInduction with
  | self =>
    intro _ f g hd hc _ hz
    rw [coeff_eq_gap hd hc n hn hz]
    split
    next h =>
      have hlt := Nat.div_lt_self hn hp.one_lt
      have hpos := Nat.div_pos (Nat.le_of_dvd hn h) hp.pos
      have he := coeff_eq_gap hd hc (n/p) hpos (fun i u v => hz i u (by omega))
      rw [← he, hz _ hpos hlt]
      simp
    · simp
  | of_succ m hmn ih =>
    intro hm
    let l : PowerSeries ℚ := PowerSeries.mk fun j => if m ∣ j then (m : ℚ) / j else 0
    let r : PowerSeries ℚ := 1 - X ^ m
    have hr : constantCoeff r = 1 := by simp [r,hm.ne']
    have he (g : PowerSeries ℚ) (i : ℕ) (hi : i < m) : coeff i (g*r) = coeff i g := by
      simp [r,mul_sub,coeff_mul_X_pow',not_le.mpr hi]
    have hem (g : PowerSeries ℚ) : coeff m (g*r) = coeff m g - coeff 0 g := by
      simp only [r,mul_sub,mul_one,map_sub,coeff_mul_X_pow',le_refl,if_true,Nat.sub_self]
    suffices ∀ z : ℤ, ∀ f g : PowerSeries ℚ,
        derivative ℚ g = g * derivative ℚ f → coeff 0 g = 1 →
        (∀ i < n, ∃ a : ℤ, coeff i g = (a : ℚ)) →
        (∀ i, 0 < i → i < m → coeff i g = 0) → coeff m g = z →
        0 ≤ padicValRat p (coeff n g - (coeff n f -
          if p ∣ n then coeff (n/p) f / p else 0)) by
      intro f g hd hc hi hz
      obtain ⟨z,hz'⟩ := hi m hmn
      exact this z f g hd hc hi hz hz'
    intro z
    induction z using Int.induction_on with
    | zero =>
      intro f g hd hc hi hz hf
      apply ih (by omega) f g hd hc hi
      intro i u v
      by_cases him : i = m
      · simpa [him] using hf
      exact hz i u (by omega)
    | succ a ha =>
      intro f g hd hc hi hz hf
      apply (loopTest f g m p n hm hp hmn hi).mpr
      apply ha (f-l) (g*r) ((loopODE m hm f g).mp hd) (by rw [he g 0 hm, hc])
        ((loopBelow g m n hm).mp hi)
      · intro i u v
        rw [he _ _ v, hz i u v]
      · rw [hem,hf,hc]
        push_cast
        ring
    | pred a ha =>
      intro f g hd hc hi hz hf
      let b := g * r⁻¹
      have hb : b * r = g := by
        rw [show b = g * r⁻¹ from rfl,mul_assoc,PowerSeries.inv_mul_cancel r
          (by rw [hr]; exact one_ne_zero),mul_one]
      have hc' : coeff 0 b = 1 := by rw [← he b 0 hm,hb,hc]
      have hi' := (loopBelow b m n hm).mpr (by change ∀ i < n, ∃ z : ℤ, coeff i (b*r) = (z : ℚ); rwa [hb])
      have ht := (loopTest (f+l) b m p n hm hp hmn hi').mp
      change 0 ≤ padicValRat p _ → 0 ≤ padicValRat p
        (coeff n (b*r) - (coeff n (f+l-l) - if p ∣ n then coeff (n/p) (f+l-l) / p else 0)) at ht
      rw [hb,add_sub_cancel_right] at ht
      apply ht
      apply ha (f+l) b _ hc' hi'
      · intro i u v
        rw [← he b i v,hb,hz i u v]
      · rw [← hb,hem,hc'] at hf
        push_cast at hf ⊢
        linarith
      · apply (loopODE m hm (f+l) b).mpr
        change derivative ℚ (b*r) = b*r * derivative ℚ (f+l-l)
        rwa [hb,add_sub_cancel_right]

-- Integrality of previous coefficients makes the local difference integral.
-- Strong induction and the intersection over all primes give the converse.
lemma expTest (f : PowerSeries ℚ) (hf : constantCoeff f = 0) :
    (∀ n : ℕ, ∃ z : ℤ, coeff n ((PowerSeries.exp ℚ).subst f : PowerSeries ℚ) = (z : ℚ)) ↔
    ∀ (p : ℕ), p.Prime → ∀ n : ℕ, 0 < n →
      0 ≤ padicValRat p (coeff n f - if p ∣ n then coeff (n/p) f / p else 0) := by
  let g : PowerSeries ℚ := (PowerSeries.exp ℚ).subst f
  have hs : HasSubst f := HasSubst.of_constantCoeff_zero hf
  have hd : derivative ℚ g = g * derivative ℚ f := by
    rw [show g = (PowerSeries.exp ℚ).subst f from rfl, derivative_subst hs, derivative_exp]
  have hc : coeff 0 g = 1 := by
    have he : constantCoeff ((PowerSeries.exp ℚ - 1).subst f : PowerSeries ℚ) = 0 :=
      PowerSeries.constantCoeff_subst_eq_zero hf _ (by simp)
    have hone : (1 : PowerSeries ℚ).subst f = 1 := by
      rw [← PowerSeries.coe_substAlgHom hs, map_one]
    rw [PowerSeries.subst_sub hs, hone, map_sub, map_one, sub_eq_zero] at he
    rw [coeff_zero_eq_constantCoeff]
    exact he
  constructor
  · intro h p hp n hn
    have : Fact p.Prime := ⟨hp⟩
    have hv := localDifference f g p n hp hn hd hc (fun i _ => h i)
    have hq : 0 ≤ padicValRat p (coeff n g) := vint p (h n)
    simpa using vsub hq hv
  · intro h n
    change ∃ z : ℤ, coeff n g = (z : ℚ)
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · exact ⟨1,by rw [hn,hc,Int.cast_one]⟩
      apply vall
      intro p hp
      have : Fact p.Prime := ⟨hp⟩
      have hv := localDifference f g p n hp (by omega) hd hc ih
      simpa using vadd hv (h p hp n (by omega))

lemma expTestScaled (f : PowerSeries ℚ) (hf : constantCoeff f = 0) (t : ℚ) (ht : t ≠ 0) :
    (∀ n : ℕ, ∃ z : ℤ, coeff n ((PowerSeries.exp ℚ).subst (t⁻¹ • f) : PowerSeries ℚ) = (z : ℚ)) ↔
    ∀ (p : ℕ), p.Prime → ∀ n : ℕ, 0 < n →
      let d := coeff n f - if p ∣ n then coeff (n/p) f / p else 0
      d ≠ 0 → padicValRat p t ≤ padicValRat p d := by
  rw [expTest _ (by simp [hf])]
  refine forall_congr' fun p => forall_congr' fun hp => forall_congr' fun n =>
    forall_congr' fun hn => ?_
  have : Fact p.Prime := ⟨hp⟩
  let d := coeff n f - if p ∣ n then coeff (n/p) f / p else 0
  have he : coeff n (t⁻¹ • f) - (if p ∣ n then coeff (n/p) (t⁻¹ • f) / p else 0)
      = d / t := by
    simp only [d,coeff_smul,smul_eq_mul]
    split <;> ring
  rw [he]
  change 0 ≤ padicValRat p (d/t) ↔ (d ≠ 0 → _)
  by_cases hd : d = 0
  · simp [hd]
  rw [padicValRat.div hd ht,sub_nonneg]
  exact ⟨fun h _ => h,fun h => h hd⟩

-- Clear the unit denominators in the exponential criterion.

lemma aConst (N : ℕ) : constantCoeff (A N) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, A, coeff_mk]
  simp

lemma bConst (N : ℕ) : constantCoeff (B N) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, B, coeff_mk]
  simp

lemma fConst (N : ℕ) : constantCoeff (B N * (A N)⁻¹) = 0 := by
  simp [bConst]

lemma vplus {p : ℕ} [Fact p.Prime] {r : ℤ} {x y : ℚ}
    (hx : x ≠ 0 → r ≤ padicValRat p x) (hy : y ≠ 0 → r ≤ padicValRat p y)
    (h : x+y ≠ 0) : r ≤ padicValRat p (x + y) := by
  by_cases h1 : x = 0
  · subst x
    simpa using hy (by simpa using h)
  by_cases h2 : y = 0
  · subst y
    simpa using hx h1
  exact (le_min (hx h1) (hy h2)).trans (padicValRat.min_le_padicValRat_add h)

lemma vsum {p : ℕ} [Fact p.Prime] {r : ℤ} {ι : Type} (s : Finset ι) (f : ι → ℚ)
    (hv : ∀ i ∈ s, f i ≠ 0 → r ≤ padicValRat p (f i)) :
    ∑ i ∈ s, f i ≠ 0 → r ≤ padicValRat p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact vplus (hv a (by simp)) (ih (fun i hi => hv i (by simp [hi])))

lemma vprodSeries {p : ℕ} [Fact p.Prime] {r : ℤ} {f g : PowerSeries ℚ}
    (hf : ∀ i, coeff i f ≠ 0 → r ≤ padicValRat p (coeff i f))
    (hg : ∀ i, 0 ≤ padicValRat p (coeff i g)) (n : ℕ) :
    coeff n (f*g) ≠ 0 → r ≤ padicValRat p (coeff n (f*g)) := by
  rw [coeff_mul]
  apply vsum
  intro x _ hx
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hx
  rw [padicValRat.mul h₁ h₂]
  exact le_add_of_le_of_nonneg (hf x.1 h₁) (hg x.2)

lemma vintSeriesMul {p : ℕ} [Fact p.Prime] {f g : PowerSeries ℚ}
    (hf : ∀ i, 0 ≤ padicValRat p (coeff i f)) (hg : ∀ i, 0 ≤ padicValRat p (coeff i g))
    (n : ℕ) : 0 ≤ padicValRat p (coeff n (f*g)) := by
  by_cases h : coeff n (f*g) = 0
  · simp [h]
  exact vprodSeries (fun i _ => hf i) hg n h

lemma vintSeriesInv {p : ℕ} [Fact p.Prime] {g : PowerSeries ℚ}
    (hc : constantCoeff g = 1) (hg : ∀ i, 0 ≤ padicValRat p (coeff i g))
    (n : ℕ) : 0 ≤ padicValRat p (coeff n g⁻¹) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 0
    · simp [h,coeff_zero_eq_constantCoeff,hc]
    rw [coeff_inv,if_neg h,hc,inv_one,neg_one_mul,padicValRat.neg]
    apply le_of_not_gt
    intro hlt
    apply (not_le_of_gt hlt)
    refine vsum _ _ ?_ (fun hz => by rw [hz,padicValRat.zero] at hlt; omega)
    intro x _ hx
    split at hx
    next he =>
      obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hx
      rw [if_pos he,padicValRat.mul h₁ h₂]
      exact add_nonneg (hg x.1) (ih x.2 he)
    · contradiction

lemma vA (N p i : ℕ) : 0 ≤ padicValRat p (coeff i (A N)) := by
  have hd : i.factorial ^ N ∣ (N*i).factorial := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [pow_succ, Nat.succ_mul]
      exact dvd_trans (Nat.mul_dvd_mul ih (dvd_refl i.factorial))
        (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
  rw [A,coeff_mk, ← Nat.cast_pow, ← Rat.natCast_div _ _ hd,padicValRat.of_nat]
  exact Int.natCast_nonneg _

lemma vExpand {p : ℕ} (hp : p.Prime) {f : PowerSeries ℚ}
    (hf : ∀ i, 0 ≤ padicValRat p (coeff i f)) (n : ℕ) :
    0 ≤ padicValRat p (coeff n (expand p hp.ne_zero f)) := by
  rw [coeff_expand]
  split
  · exact hf _
  · simp

lemma criterion (N t : ℕ) (ht : 0 < t) :
    IntegralAt N t ↔ ∀ (p : ℕ) (hp : p.Prime) (n : ℕ),
      let s := B N * expand p hp.ne_zero (A N) -
        (p : ℚ)⁻¹ • (expand p hp.ne_zero (B N) * A N)
      coeff n s ≠ 0 → padicValRat p (t : ℚ) ≤ padicValRat p (coeff n s) := by
  rw [IntegralAt,expTestScaled _ (fConst N) _ (by positivity)]
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  have : Fact p.Prime := ⟨hp⟩
  let E : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := expand p hp.ne_zero
  let F := B N * (A N)⁻¹
  let s := B N * E (A N) - (p : ℚ)⁻¹ • (E (B N) * A N)
  let D := F - (p : ℚ)⁻¹ • E F
  let u := A N * E (A N)
  have ha : F * A N = B N := by
    rw [show F = B N * (A N)⁻¹ from rfl,mul_assoc,PowerSeries.inv_mul_cancel _
      (by rw [aConst]; exact one_ne_zero),mul_one]
  have he : D*u = s := by
    dsimp only [D,u,s]
    rw [sub_mul,smul_mul_assoc,← mul_assoc,ha,mul_comm (A N),
      ← mul_assoc,← map_mul,ha]
  have hu : constantCoeff u = 1 := by
    rw [show u = A N * E (A N) from rfl,map_mul,aConst,one_mul,
      ← coeff_zero_eq_constantCoeff]
    dsimp only [E]
    simp [coeff_expand,coeff_zero_eq_constantCoeff,aConst]
  have hv : ∀ i, 0 ≤ padicValRat p (coeff i u) :=
    vintSeriesMul (vA N p) (vExpand hp (vA N p))
  have hd (n : ℕ) : coeff n D =
      coeff n F - if p ∣ n then coeff (n / p) F / p else 0 := by
    dsimp only [D,E]
    rw [map_sub,coeff_smul,smul_eq_mul,coeff_expand]
    split <;> ring
  constructor
  · intro h n
    change coeff n s ≠ 0 → padicValRat p (t : ℚ) ≤ padicValRat p (coeff n s)
    rw [← he]
    apply vprodSeries _ hv
    intro i
    rw [hd]
    by_cases hi : i = 0
    · simp [hi,coeff_zero_eq_constantCoeff,F,fConst]
    exact h i (by omega)
  · intro h n _
    have hd' : s * u⁻¹ = D := by
      rw [← he,mul_assoc,PowerSeries.mul_inv_cancel u (by rw [hu]; exact one_ne_zero),mul_one]
    have hx := vprodSeries (f := s) (p := p) (r := padicValRat p (t : ℚ)) h
      (vintSeriesInv hu hv) n
    rw [hd', hd] at hx
    exact hx

lemma expandCoeffLow (p : ℕ) (hp : p.Prime) (f g : PowerSeries ℚ) (n : ℕ) (hn : n ≤ p) :
    coeff n (expand p hp.ne_zero f * g) =
      constantCoeff f * coeff n g + (if n = p then coeff 1 f * constantCoeff g else 0) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (expand p hp.ne_zero f) * coeff j g)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos n))]
  rw [coeff_expand,if_pos (dvd_zero _), Nat.zero_div,coeff_zero_eq_constantCoeff,Nat.sub_zero]
  congr 1
  split
  next h =>
    subst n
    rw [Finset.sum_eq_single_of_mem p (by simp [hp.ne_zero])]
    · rw [coeff_expand,if_pos (dvd_refl _),Nat.div_self hp.pos,Nat.sub_self,coeff_zero_eq_constantCoeff]
    · intro i hi hip
      obtain ⟨hi0,hi⟩ := Finset.mem_erase.mp hi
      have := Finset.mem_range.mp hi
      rw [coeff_expand,if_neg (fun h => by
        have := Nat.le_of_dvd (by omega : 0 < i) h
        omega),zero_mul]
  next h =>
    apply Finset.sum_eq_zero
    intro i hi
    obtain ⟨hi0,hi⟩ := Finset.mem_erase.mp hi
    have := Finset.mem_range.mp hi
    rw [coeff_expand,if_neg (fun h => by
      have := Nat.le_of_dvd (by omega : 0 < i) h
      omega), zero_mul]

lemma lowBound (N t p : ℕ) (hp : p.Prime) (ht : 0 < t) (hi : IntegralAt N t)
    (n : ℕ) (hn : n ≤ p) :
    let d := coeff n (B N) - if n = p then coeff 1 (B N) / p else 0
    d ≠ 0 → padicValRat p (t : ℚ) ≤ padicValRat p d := by
  have h := (criterion N t ht).mp hi p hp n
  dsimp only at h
  rw [map_sub,mul_comm (B N),expandCoeffLow p hp _ _ n hn,
      coeff_smul,smul_eq_mul,expandCoeffLow p hp _ _ n hn,aConst,bConst] at h
  split_ifs at h ⊢ <;> simp_all only [one_mul, mul_one, zero_mul, mul_zero, add_zero,
    zero_add, mul_comm (p : ℚ)⁻¹, div_eq_mul_inv] <;> exact h

lemma vsmaller {p : ℕ} [Fact p.Prime] {x y : ℚ} (hx : x ≠ 0)
    (hy : y ≠ 0 → padicValRat p x < padicValRat p y) :
    x+y ≠ 0 ∧ padicValRat p (x+y) = padicValRat p x := by
  by_cases h : y = 0
  · simpa [h] using hx
  have hne : x + y ≠ 0 := by
    intro hxy
    have he : x = -y := eq_neg_of_add_eq_zero_left hxy
    have := hy h
    rw [he, padicValRat.neg] at this
    omega
  exact ⟨hne,(padicValRat.add_eq_min hne hx h (hy h).ne).trans (min_eq_left (hy h).le)⟩

-- At the first index j with p ≤ Nj, the harmonic interval contains
-- exactly one multiple of p. It cancels the single p from (Nj)!.
lemma largeWitness (N p n : ℕ) (hp : p.Prime) (hn : n < p) (hl : p ≤ N*n)
    (hu : N*n < 2*p) :
    coeff n (B N) ≠ 0 ∧ padicValRat p (coeff n (B N)) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let s := Finset.Icc (n+1) (N*n)
  have hmem : p ∈ s := Finset.mem_Icc.mpr ⟨hn,hl⟩
  have hx : padicValRat p (1/(p : ℚ)) = -1 := by
    rw [one_div,padicValRat.inv,padicValRat.self hp.one_lt]
  have hv : ∀ k ∈ s.erase p, 1 / (k : ℚ) ≠ 0 → 0 ≤ padicValRat p (1/(k : ℚ)) := by
    intro k hk _
    obtain ⟨hne,hk⟩ := Finset.mem_erase.mp hk
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hk
    have hnd : ¬p ∣ k := by
      rintro ⟨a,rfl⟩
      rcases a with _|_|a
      · simp at hlo
      · simp at hne
      · have he : 2*p ≤ p*(a+1+1) := by nlinarith
        omega
    rw [one_div,padicValRat.inv,padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hnd]
    simp
  have hs := vsmaller (p := p) (by exact one_div_ne_zero hpq : 1/(p : ℚ) ≠ 0)
    (y := ∑ k ∈ s.erase p, 1 / (k : ℚ))
    (fun h => by rw [hx]; exact lt_of_lt_of_le (by decide : (-1 : ℤ) < 0) (vsum _ _ hv h))
  rw [Finset.add_sum_erase s (fun k : ℕ => 1/(k : ℚ)) hmem,hx] at hs
  have hnf : padicValNat p n.factorial = 0 :=
    padicValNat.eq_zero_of_not_dvd (fun h => hn.not_ge (hp.dvd_factorial.mp h))
  have hpf : padicValNat p (N*n).factorial = 1 := by
    have hr : N*n-p < p := by omega
    have he := padicValNat_factorial_mul_add 1 hr
    rw [mul_one,Nat.add_sub_of_le hl] at he
    rw [he,show p.factorial = (p*1).factorial by simp,padicValNat_factorial_mul]
    simp [padicValNat.eq_zero_of_not_dvd hp.not_dvd_one]
  have hc : ((N*n).factorial : ℚ) ≠ 0 := by positivity
  have hd : ((n.factorial : ℚ)^N) ≠ 0 := by positivity
  rw [B,coeff_mk]
  refine ⟨mul_ne_zero (div_ne_zero hc hd) hs.1,?_⟩
  rw [padicValRat.mul (div_ne_zero hc hd) hs.1,padicValRat.div hc hd,
      padicValRat.pow,padicValRat.of_nat,padicValRat.of_nat,hpf,hnf,hs.2]
  simp

lemma largePrime (N t p : ℕ) (hN : 2 ≤ N) (ht : 0 < t) (hi : IntegralAt N t)
    (hp : p.Prime) (hlt : N < p) : ¬p ∣ t := by
  have : Fact p.Prime := ⟨hp⟩
  let n := (p-1)/N + 1
  have hpos : 0 < N := by omega
  have hn : n < p := by
    have := Nat.div_lt_self (by omega : 0 < p-1) (show 1 < N from hN)
    unfold n
    omega
  have hl : p ≤ N*n := by
    have := Nat.mod_lt (p-1) hpos
    have he := Nat.div_add_mod (p-1) N
    unfold n
    rw [Nat.mul_add,mul_one]
    omega
  have hu : N*n < 2*p := by
    have := Nat.mul_div_le (p-1) N
    unfold n
    rw [Nat.mul_add,mul_one]
    omega
  obtain ⟨hne,hv⟩ := largeWitness N p n hp hn hl hu
  have h := lowBound N t p hp ht hi n hn.le
  simp only [if_neg hn.ne,sub_zero,hne,ne_eq,not_false_eq_true,forall_const,hv,padicValRat.of_nat] at h
  intro hpt
  have h1 : 1 ≤ padicValNat p t := (padicValNat_dvd_iff_le ht.ne').mp (by simpa using hpt)
  omega

lemma harmDiff (a b : ℕ) (h : a ≤ b) :
    (∑ i ∈ Finset.Icc (a+1) b, (1 : ℚ) / i) = harmonic b - harmonic a := by
  have he (k : ℕ) : (∑ i ∈ Finset.range (k+1), (1 : ℚ) / i) = harmonic k := by
    rw [Finset.sum_range_succ',harmonic]
    simp [one_div]
  rw [← he b,← he a,← Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ h)]
  have hs : Finset.Ico (a+1) (b+1) = Finset.Icc (a+1) b := by
    ext; simp
  rw [hs]

lemma harmPos (N : ℕ) (hN : 2 ≤ N) : 0 < harmonic N - 1 := by
  rw [show (1 : ℚ) = harmonic 1 by norm_num [harmonic],← harmDiff 1 N (by omega)]
  apply Finset.sum_pos _ ⟨2,Finset.mem_Icc.mpr ⟨by decide,hN⟩⟩
  intro i hi
  have : 0 < i := by have := (Finset.mem_Icc.mp hi).1; omega
  positivity

lemma bOne (N : ℕ) (hN : 2 ≤ N) :
    coeff 1 (B N) = (N.factorial : ℚ) * (harmonic N - 1) := by
  rw [B,coeff_mk,mul_one,harmDiff 1 N (by omega)]
  norm_num [harmonic]

lemma firstBound (N t p : ℕ) (hp : p.Prime) (ht : 0 < t) (hN : 2 ≤ N)
    (hi : IntegralAt N t) : padicValRat p (t : ℚ) ≤
      padicValRat p (N.factorial : ℚ) + padicValRat p (harmonic N - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have h := lowBound N t p hp ht hi 1 hp.one_lt.le
  dsimp only at h
  rw [if_neg hp.one_lt.ne,sub_zero,bOne N hN] at h
  have hx := (harmPos N hN).ne'
  have hy : (N.factorial : ℚ) ≠ 0 := by positivity
  rw [← padicValRat.mul hy hx]
  exact h (mul_ne_zero hy hx)

lemma firstIntegral (N p : ℕ) (hp : p.Prime) (hN : 2 ≤ N) :
    0 ≤ padicValRat p (N.factorial : ℚ) + padicValRat p (harmonic N - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hx := (harmPos N hN).ne'
  have hy : (N.factorial : ℚ) ≠ 0 := by positivity
  rw [← padicValRat.mul hy hx]
  have hz := mul_ne_zero hy hx
  rw [show (1 : ℚ) = harmonic 1 by norm_num [harmonic], ← harmDiff 1 N (by omega),
      Finset.mul_sum] at hz ⊢
  refine vsum _ _ ?_ hz
  intro i hi _
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
  rw [← mul_div_assoc,mul_one,← Rat.natCast_div _ _ (Nat.dvd_factorial (by omega) hu),
    padicValRat.of_nat]
  exact Int.natCast_nonneg _

lemma vpProduct (p : ℕ) (hp : p.Prime) (s : Finset ℕ) (w : ℕ → ℤ)
    (hs : ∀ q ∈ s, Nat.Prime q) :
    padicValRat p (∏ q ∈ s, (q : ℚ) ^ w q) = if p ∈ s then w p else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha' := hs a (by simp)
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (by simp [hq])
    have hv : 0 < ∏ q ∈ s, (q : ℚ) ^ w q :=
      Finset.prod_pos (fun q hq => zpow_pos (by exact_mod_cast (hs' q hq).pos) _)
    rw [Finset.prod_insert ha,padicValRat.mul (zpow_ne_zero _ (by exact_mod_cast ha'.ne_zero))
        hv.ne', padicValRat.zpow, ih hs']
    by_cases he : p = a
    · subst a
      simp [ha,padicValRat.self hp.one_lt]
    · have hd := mt (Nat.prime_dvd_prime_iff_eq hp ha').mp he
      simp [he,padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hd]

lemma omPos (N : ℕ) : 0 < Om N := by
  apply Finset.prod_pos
  intro q hq
  exact zpow_pos (by exact_mod_cast (Finset.mem_filter.mp hq).2.pos) _

lemma vpGoal (N p : ℕ) (hp : p.Prime) :
    padicValRat p (Om N * (N.factorial : ℚ)) =
      padicValRat p (N.factorial : ℚ) +
      if p ≤ N then min (2 + om p N) (padicValRat p (harmonic N - 1)) else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValRat.mul (omPos N).ne' (by positivity), add_comm, Om,
      vpProduct p hp _ _ (fun q hq => (Finset.mem_filter.mp hq).2)]
  simp [hp]

lemma goalNat (N : ℕ) (hN : 2 ≤ N) :
    ∃ t : ℕ, 0 < t ∧ (t : ℚ) = Om N * (N.factorial : ℚ) := by
  have hv : ∀ p : ℕ, p.Prime → 0 ≤ padicValRat p (Om N * (N.factorial : ℚ)) := by
    intro p hp
    rw [vpGoal N p hp]
    have hf : 0 ≤ padicValRat p (N.factorial : ℚ) := by
      rw [padicValRat.of_nat]
      omega
    have hw : 0 ≤ om p N := by unfold om; split <;> decide
    have hh := firstIntegral N p hp hN
    split <;> omega
  obtain ⟨z,hz⟩ := vall hv
  have hq : 0 < (z : ℚ) := by rw [← hz]; exact mul_pos (omPos N) (by positivity)
  have hi : 0 < z := by exact_mod_cast hq
  exact ⟨z.toNat,by omega,by rw [hz,← Int.cast_natCast,Int.toNat_of_nonneg hi.le]⟩

lemma lucasRatio (N p : ℕ) (hp : p.Prime) :
    ∃ k : ℕ, (N*p).factorial = p.factorial^N * N.factorial * k ∧ k ≡ 1 [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  induction N with
  | zero => exact ⟨1,by simp,Nat.ModEq.refl _⟩
  | succ N ih =>
    obtain ⟨k,hk,hk'⟩ := ih
    let c := (N*p + (p-1)).choose (p-1)
    have hc : c ≡ 1 [MOD p] := by
      have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)
        (n := p*N + (p-1)) (k := p-1)
      have hl : p-1 < p := Nat.sub_lt hp.pos (by decide)
      rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hl,Nat.mul_add_div hp.pos,
        Nat.div_eq_of_lt hl,Nat.choose_self,Nat.choose_zero_right,one_mul,mul_comm p N] at h
      exact h
    refine ⟨k*c,?_,by simpa using hk'.mul hc⟩
    have hch : (N*p+p).choose p = (N+1) * c := by
      have h := Nat.add_one_mul_choose_eq (N*p+(p-1)) (p-1)
      rw [Nat.add_assoc, Nat.sub_add_cancel hp.pos] at h
      apply Nat.eq_of_mul_eq_mul_right hp.pos
      rw [← h]
      dsimp only [c]
      ring
    have he := Nat.choose_mul_factorial_mul_factorial (show p ≤ N*p+p by omega)
    rw [Nat.add_sub_cancel,hch,hk] at he
    rw [Nat.succ_mul,← he,pow_succ,Nat.factorial_succ]
    ring

lemma apRatio (N p : ℕ) (hp : p.Prime) :
    ∃ d : ℕ, coeff p (A N) = (N.factorial : ℚ) * (1 + (p : ℚ) * d) := by
  obtain ⟨k,hk,hc⟩ := lucasRatio N p hp
  have hkn : k ≠ 0 := by
    intro he
    rw [he,mul_zero] at hk
    exact (Nat.factorial_ne_zero _) hk
  obtain ⟨d,hd⟩ := (Nat.modEq_iff_dvd' (by omega : 1 ≤ k)).mp hc.symm
  have he : k = 1+p*d := by omega
  refine ⟨d,?_⟩
  rw [A,coeff_mk,hk,he]
  push_cast
  have : (p.factorial : ℚ) ≠ 0 := by positivity
  field_simp

lemma deficit (N p : ℕ) (hp : p.Prime) (hN : 2 ≤ N) :
    ∃ d : ℕ, coeff p (B N) - coeff 1 (B N) / p =
      (N.factorial : ℚ) * (1 + (p : ℚ)*d) *
        (harmonic (N*p) - harmonic p - (harmonic N - 1) / p) +
        (N.factorial : ℚ)*d*(harmonic N - 1) := by
  obtain ⟨d,hd⟩ := apRatio N p hp
  refine ⟨d,?_⟩
  have hle : p ≤ N*p := by nlinarith
  have hq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [bOne N hN,B,coeff_mk,harmDiff _ _ hle]
  rw [A,coeff_mk] at hd
  rw [hd]
  field_simp
  ring

lemma vpUnit (p d : ℕ) (hp : p.Prime) : padicValRat p (1 + (p : ℚ)*d) = 0 := by
  have hd : ¬p ∣ 1+p*d := fun h => hp.not_dvd_one
    ((Nat.dvd_add_iff_left (dvd_mul_right p d)).mpr h)
  rw [← Nat.cast_mul,← Nat.cast_one (R := ℚ),← Nat.cast_add,padicValRat.of_nat,
    padicValNat.eq_zero_of_not_dvd hd,Int.natCast_zero]

-- Contract the digits in the resulting finite sums.

lemma vmul {p : ℕ} [Fact p.Prime] {r s : ℤ} {x y : ℚ}
    (hx : x ≠ 0 → r ≤ padicValRat p x) (hy : y ≠ 0 → s ≤ padicValRat p y)
    (h : x*y ≠ 0) : r+s ≤ padicValRat p (x*y) := by
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp h
  rw [padicValRat.mul ha hb]
  exact add_le_add (hx ha) (hy hb)

lemma vtimes {p : ℕ} [Fact p.Prime] {r : ℤ} {x y : ℚ}
    (hx : x ≠ 0 → r ≤ padicValRat p x) (hy : 0 ≤ padicValRat p y)
    (h : x*y ≠ 0) : r ≤ padicValRat p (x*y) := by
  simpa using vmul hx (fun _ => hy) h

lemma vsep {p : ℕ} [Fact p.Prime] {r : ℤ} {x y : ℚ}
    (hx : x ≠ 0 → r ≤ padicValRat p x) (hy : y ≠ 0 → r ≤ padicValRat p y) :
    x-y ≠ 0 → r ≤ padicValRat p (x-y) := by
  rw [sub_eq_add_neg]
  exact vplus hx (by simpa [padicValRat.neg] using hy)

lemma vnonnegMul {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : 0 ≤ padicValRat p x) (hy : 0 ≤ padicValRat p y) :
    0 ≤ padicValRat p (x*y) := by
  by_cases h : x*y = 0
  · simp [h]
  exact vtimes (fun _ => hx) hy h

lemma sumDigits (R p : ℕ) (hp : p.Prime) (f : ℕ → ℚ) :
    ∑ i ∈ Finset.range (R*p), f i =
    ∑ i ∈ Finset.range R, ∑ a ∈ Finset.range p, f (p*i+a) := by
  rw [← Finset.sum_product (f := fun x => f (p*x.1+x.2))]
  refine Finset.sum_bij' (fun j _ => (j/p,j%p)) (fun x _ => p*x.1+x.2) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hp.pos).mpr
      (Finset.mem_range.mp hj)), Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)⟩
  · rintro ⟨i,a⟩ ha
    simp only [Finset.mem_product,Finset.mem_range] at ha ⊢
    nlinarith [Nat.mul_le_mul_left p ha.1]
  · intro j _
    exact Nat.div_add_mod j p
  · rintro ⟨i,a⟩ ha
    have hlt := Finset.mem_range.mp (Finset.mem_product.mp ha).2
    simp only [Nat.mul_add_div hp.pos, Nat.mul_add_mod,Nat.div_eq_of_lt hlt,Nat.mod_eq_of_lt hlt,add_zero]
  · intro j _
    rw [Nat.div_add_mod]

lemma kernelBase (p : ℕ) (_hp : p.Prime) (D : ℕ → ℕ → ℚ) (l : ℤ)
    (ha : ∀ x y, D x y = -D y x)
    (hl : ∀ x y s k : ℕ, D (x+p^s*k) y - D x y ≠ 0 →
      l + (s : ℤ) ≤ padicValRat p (D (x+p^s*k) y - D x y))
    (x y : ℕ) : D x y ≠ 0 → l ≤ padicValRat p (D x y) := by
  have h (a b : ℕ) (hab : b ≤ a) :
      D a b ≠ 0 → l ≤ padicValRat p (D a b) := by
    have hbb : D b b = 0 := by linarith [ha b b]
    simpa [hbb,Nat.add_sub_of_le hab] using hl b b 0 (a-b)
  rcases le_total y x with hxy | hxy
  · exact h x y hxy
  · rw [ha]
    simpa [padicValRat.neg] using h y x hxy

-- For fixed digit sum d the next kernel is still antisymmetric. The shift
-- gains one factor of p from the scaled arguments and from the ratios g.
lemma kernelStep (p : ℕ) (hp : p.Prime) (g : ℕ → ℕ → ℚ)
    (hg : ∀ a < p, ∀ x, 0 ≤ padicValRat p (g a x))
    (hg' : ∀ a < p, ∀ x s k : ℕ, g a (x+p^s*k) - g a x ≠ 0 →
      (s : ℤ)+1 ≤ padicValRat p (g a (x+p^s*k) - g a x))
    (D : ℕ → ℕ → ℚ) (l : ℤ)
    (ha : ∀ x y, D x y = -D y x)
    (hl : ∀ x y s k : ℕ, D (x+p^s*k) y - D x y ≠ 0 →
      l + (s : ℤ) ≤ padicValRat p (D (x+p^s*k) y - D x y)) (d : ℕ) :
    let T := fun x y : ℕ => ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range p,
      if a+b = d then D (p*x+a) (p*y+b) * (g a x * g b y) else 0
    (∀ x y, T x y = -T y x) ∧ (∀ x y s k : ℕ, T (x+p^s*k) y - T x y ≠ 0 →
      l+1+(s : ℤ) ≤ padicValRat p (T (x+p^s*k) y - T x y)) := by
  have : Fact p.Prime := ⟨hp⟩
  intro T
  constructor
  · intro x y
    dsimp only [T]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [add_comm a b,ha (p*x+a)]
    split <;> ring
  · intro x y s k
    dsimp only [T]
    rw [← Finset.sum_sub_distrib]
    apply vsum
    intro a h₁
    rw [← Finset.sum_sub_distrib]
    apply vsum
    intro b h₂
    split
    next h =>
      have ha' := Finset.mem_range.mp h₁
      have hb' := Finset.mem_range.mp h₂
      let u := x+p^s*k
      let X := D (p*x+a) (p*y+b)
      let Y := D (p*u+a) (p*y+b)
      have hdiff : Y-X ≠ 0 → l+1+(s : ℤ) ≤ padicValRat p (Y-X) := by
        dsimp only [X,Y,u]
        rw [show p*(x+p^s*k)+a = p*x+a+p^(s+1)*k by rw [pow_succ]; ring,
          show l+1+(s : ℤ) = l+↑(s+1 : ℕ) by push_cast; ring]
        exact hl _ _ _ _
      have ht : Y * (g a u * g b y) - X * (g a x * g b y) =
          (Y-X)*(g a u * g b y) + X * (g a u - g a x) * g b y := by ring
      rw [ht]
      refine vplus (vtimes hdiff (vnonnegMul (hg a ha' u) (hg b hb' y))) ?_
      apply vtimes _ (hg b hb' y)
      rw [show l+1+(s : ℤ) = l+((s : ℤ)+1) by ring]
      exact vmul (kernelBase p hp D l ha hl _ _) (hg' a ha' x s k)
    · simp

lemma rectDigits (p : ℕ) (hp : p.Prime) (a h W : ℕ → ℚ) (g D : ℕ → ℕ → ℚ)
    (hag : ∀ b < p, ∀ x, a (p*x+b) = a x * g b x) (R : ℕ) :
    let T := fun d : ℕ => fun x y : ℕ => ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range p,
      if a+b = d then D (p*x+a) (p*y+b) * (g a x * g b y) else 0
    (∑ x ∈ Finset.range (R*p), ∑ y ∈ Finset.range (R*p),
      W (x+y) * a x * a y * D x y * h (x/p)) =
    ∑ d ∈ Finset.range (2*p), ∑ x ∈ Finset.range R, ∑ y ∈ Finset.range R,
      W (p*(x+y)+d) * a x * a y * T d x y * h x := by
  intro T
  rw [sumDigits R p hp, Finset.sum_comm (s := Finset.range (2*p))]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [sumDigits R p hp]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range (2*p))]
  apply Finset.sum_congr rfl
  intro y _
  dsimp only [T]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.range (2*p))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm (s := Finset.range (2*p))]
  apply Finset.sum_congr rfl
  intro j hj
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  rw [Finset.sum_eq_single_of_mem (i+j) (Finset.mem_range.mpr (by omega))]
  · rw [if_pos rfl,hag i hi' x,hag j hj' y,Nat.mul_add_div hp.pos,
        Nat.div_eq_of_lt hi',add_zero,
        show p*x+i+(p*y+j) = p*(x+y)+(i+j) by ring]
    ring
  · intro d _ hd
    simp [Ne.symm hd]

lemma vDouble (p : ℕ) (hp : p.Prime) (r : ℤ) (R : ℕ) (f : ℕ → ℕ → ℚ)
    (hf : ∀ x y, f x y ≠ 0 → r ≤ padicValRat p (f x y)) :
    let S := ∑ x ∈ Finset.range R, ∑ y ∈ Finset.range R, f x y
    S ≠ 0 → r ≤ padicValRat p S := by
  have : Fact p.Prime := ⟨hp⟩
  exact vsum _ _ (fun x _ => vsum _ _ (fun y _ => hf x y))

-- Contraction of one base-p digit in a weighted antisymmetric sum.
set_option maxHeartbeats 800000 in
lemma antiSum (p : ℕ) (hp : p.Prime) (a h : ℕ → ℚ) (g : ℕ → ℕ → ℚ) (r : ℤ)
    (hai : ∀ x, 0 ≤ padicValRat p (a x))
    (hag : ∀ b < p, ∀ x, a (p*x+b) = a x * g b x)
    (hg : ∀ a < p, ∀ x, 0 ≤ padicValRat p (g a x))
    (hg' : ∀ a < p, ∀ x s k : ℕ, g a (x+p^s*k) - g a x ≠ 0 →
      (s : ℤ)+1 ≤ padicValRat p (g a (x+p^s*k) - g a x))
    (herr : ∀ x, a x * (h x - h (x/p) / p) ≠ 0 →
      r ≤ padicValRat p (a x * (h x - h (x/p) / p)))
    (m : ℕ) (W : ℕ → ℚ) (hw : ∀ x, 0 ≤ padicValRat p (W x))
    (D : ℕ → ℕ → ℚ) (l : ℤ)
    (ha : ∀ x y, D x y = -D y x)
    (hl : ∀ x y s k : ℕ, D (x+p^s*k) y - D x y ≠ 0 →
      l + (s : ℤ) ≤ padicValRat p (D (x+p^s*k) y - D x y)) :
    let S := ∑ x ∈ Finset.range (p^m), ∑ y ∈ Finset.range (p^m),
      W (x+y) * a x * a y * D x y * h x
    S ≠ 0 → r+l ≤ padicValRat p S := by
  have : Fact p.Prime := ⟨hp⟩
  induction m generalizing W D l with
  | zero =>
    have he : D 0 0 = 0 := by linarith [ha 0 0]
    simp [he]
  | succ m ih =>
    let R := p^m
    let T := fun d : ℕ => fun x y : ℕ => ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range p,
      if a+b = d then D (p*x+a) (p*y+b) * (g a x * g b y) else 0
    let e := ∑ x ∈ Finset.range (R*p), ∑ y ∈ Finset.range (R*p),
      W (x+y) * a x * a y * D x y * (h x - h (x/p)/p)
    let z := ∑ x ∈ Finset.range (R*p), ∑ y ∈ Finset.range (R*p),
      W (x+y) * a x * a y * D x y * h (x/p)
    have he : e ≠ 0 → r+l ≤ padicValRat p e := by
      apply vDouble p hp
      intro x y
      rw [show W (x+y) * a x * a y * D x y * (h x - h (x/p)/p) =
        (a x * (h x - h (x/p)/p) * D x y) * (W (x+y)*a y) by ring]
      exact vtimes (vmul (herr x) (kernelBase p hp D l ha hl x y))
        (vnonnegMul (hw _) (hai _))
    have hz : z ≠ 0 → r+(l+1) ≤ padicValRat p z := by
      dsimp only [z]
      rw [rectDigits p hp a h W g D hag R]
      apply vsum
      intro d _
      obtain ⟨h1,h2⟩ := kernelStep p hp g hg hg' D l ha hl d
      exact ih (fun n => W (p*n+d)) (fun n => hw _) (T d) (l+1) h1 h2
    have hz' : z / p ≠ 0 → r+l ≤ padicValRat p (z / p) := by
      intro hn
      have hx := (div_ne_zero_iff.mp hn).1
      rw [padicValRat.div hx (div_ne_zero_iff.mp hn).2,padicValRat.self hp.one_lt]
      have := hz hx
      omega
    have heq : (∑ x ∈ Finset.range (p^(m+1)), ∑ y ∈ Finset.range (p^(m+1)),
      W (x+y) * a x * a y * D x y * h x) = e + z/p := by
      dsimp only [e,z,R]
      rw [pow_succ,Finset.sum_div,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_div,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intros
      ring
    dsimp only
    rw [heq]
    exact vplus he hz'

lemma squareSum (R n : ℕ) (hn : n < R) (f : ℕ → ℕ → ℚ) :
    (∑ y ∈ Finset.range (n+1), f (n-y) y) =
      ∑ x ∈ Finset.range R, ∑ y ∈ Finset.range R, if x+y=n then f x y else 0 := by
  rw [← Finset.sum_product (f := fun z => if z.1+z.2=n then f z.1 z.2 else 0),
    ← Finset.sum_filter]
  refine Finset.sum_bij' (fun y _ => (n-y,y)) (fun z _ => z.2) ?_ ?_ ?_ ?_ ?_
  · simp only [Finset.mem_range,Finset.mem_filter,Finset.mem_product]; intros; omega
  · simp only [Finset.mem_range,Finset.mem_filter,Finset.mem_product]; intros; omega
  · intros; rfl
  · rintro ⟨x,y⟩ h
    simp only [Finset.mem_range,Finset.mem_filter,Finset.mem_product,Prod.mk.injEq] at h ⊢
    exact ⟨by omega, trivial⟩
  · intros; rfl

lemma expandedRect (p : ℕ) (hp : p.Prime) (f g : PowerSeries ℚ) (n R : ℕ) (hn : n/p < R) :
    coeff n (expand p hp.ne_zero f * g) =
    ∑ x ∈ Finset.range R, ∑ y ∈ Finset.range R,
      if x+y=n/p then coeff y f * coeff (p*x+n%p) g else 0 := by
  rw [← squareSum R (n/p) hn (fun x y => coeff y f * coeff (p*x+n%p) g),
      coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (expand p hp.ne_zero f) * coeff j g)]
  simp only [coeff_expand,ite_mul,zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun i _ => i/p) (fun j _ => p*j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff] at hi ⊢
    exact Nat.div_le_div_right hi.1
  · intro j hj
    simp only [Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff] at hj ⊢
    exact ⟨(by rw [mul_comm]; exact Nat.mul_le_of_le_div _ _ _ hj),dvd_mul_right _ _⟩
  · intro i hi
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hi).2
  · intro j _
    exact Nat.mul_div_cancel_left j hp.pos
  · intro i hi
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hi
    have h₃ : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp h₁)
    rw [Nat.mul_sub, Nat.mul_div_cancel' h₂,show p*(n/p)-i+n%p = n-i by
      have hmod := Nat.div_add_mod n p
      have := Nat.mul_le_mul_left p (Nat.div_le_div_right (c:=p) h₃)
      rw [Nat.mul_div_cancel' h₂] at this
      omega]

set_option maxHeartbeats 600000 in
lemma digitSum (p : ℕ) (hp : p.Prime) (a h : ℕ → ℚ) (g : ℕ → ℕ → ℚ) (r : ℤ)
    (hai : ∀ x, 0 ≤ padicValRat p (a x))
    (hag : ∀ b < p, ∀ x, a (p*x+b) = a x * g b x)
    (hg : ∀ a < p, ∀ x, 0 ≤ padicValRat p (g a x))
    (hg' : ∀ a < p, ∀ x s k : ℕ, g a (x+p^s*k) - g a x ≠ 0 →
      (s : ℤ)+1 ≤ padicValRat p (g a (x+p^s*k) - g a x))
    (herr : ∀ x, a x * (h x - h (x/p) / p) ≠ 0 →
      r ≤ padicValRat p (a x * (h x - h (x/p) / p)))
    (m i : ℕ) (hi : i < p) (W : ℕ → ℚ) (hw : ∀ x, 0 ≤ padicValRat p (W x)) :
    let S := ∑ x ∈ Finset.range (p^m), ∑ y ∈ Finset.range (p^m),
      W (x+y) * a y * a (p*x+i) * (h (p*x+i) - h y / p)
    S ≠ 0 → r ≤ padicValRat p S := by
  have : Fact p.Prime := ⟨hp⟩
  let D := fun x y : ℕ => g i x - g i y
  let e := ∑ x ∈ Finset.range (p^m), ∑ y ∈ Finset.range (p^m),
      (a (p*x+i) * (h (p*x+i) - h x / p)) * (W (x+y) * a y)
  let z := ∑ x ∈ Finset.range (p^m), ∑ y ∈ Finset.range (p^m),
      W (x+y) * a x * a y * D x y * h x
  have he : e ≠ 0 → r ≤ padicValRat p e := by
    apply vDouble p hp
    intro x y
    have ht := herr (p*x+i)
    rw [Nat.mul_add_div hp.pos,Nat.div_eq_of_lt hi,add_zero] at ht
    exact vtimes ht (vnonnegMul (hw _) (hai _))
  have hz : z ≠ 0 → r+1 ≤ padicValRat p z := by
    apply antiSum p hp a h g r hai hag hg hg' herr m W hw D 1
    · intro x y
      dsimp only [D]
      ring
    · intro x y s k
      dsimp only [D]
      rw [sub_sub_sub_cancel_right,add_comm (1 : ℤ)]
      exact hg' i hi x s k
  have hz' : z / p ≠ 0 → r ≤ padicValRat p (z / p) := by
    intro hn
    have hx := (div_ne_zero_iff.mp hn).1
    rw [padicValRat.div hx (div_ne_zero_iff.mp hn).2,padicValRat.self hp.one_lt]
    have := hz hx
    omega
  let Q := fun x y => W (x+y) * a x * a y * g i x * h y
  let t := ∑ x ∈ Finset.range (p^m), ∑ y ∈ Finset.range (p^m), Q x y
  have hswap : t = ∑ x ∈ Finset.range (p^m), ∑ y ∈ Finset.range (p^m), Q y x :=
    Finset.sum_comm
  intro S
  have hS : S = e + z/p := by
    calc
      S = e + z/p + (∑ x ∈ Finset.range (p^m), ∑ y ∈ Finset.range (p^m), Q y x)/p - t/p := by
        dsimp only [S,e,z,t]
        simp only [Finset.sum_div,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        dsimp only [Q,D]
        rw [hag i hi, add_comm y x]
        ring
      _ = e + z/p := by rw [← hswap,add_sub_cancel_right]
  rw [hS]
  exact vplus he hz'

lemma digitBound (p : ℕ) (hp : p.Prime) (a h : ℕ → ℚ) (g : ℕ → ℕ → ℚ) (r : ℤ)
    (hai : ∀ x, 0 ≤ padicValRat p (a x))
    (hag : ∀ b < p, ∀ x, a (p*x+b) = a x * g b x)
    (hg : ∀ a < p, ∀ x, 0 ≤ padicValRat p (g a x))
    (hg' : ∀ a < p, ∀ x s k : ℕ, g a (x+p^s*k) - g a x ≠ 0 →
      (s : ℤ)+1 ≤ padicValRat p (g a (x+p^s*k) - g a x))
    (herr : ∀ x, a x * (h x - h (x/p) / p) ≠ 0 →
      r ≤ padicValRat p (a x * (h x - h (x/p) / p)))
    (F G : PowerSeries ℚ) (hf : ∀ j, coeff j F = a j)
    (hh : ∀ j, coeff j G = a j * h j) (n : ℕ) :
    let s := G * expand p hp.ne_zero F - (p : ℚ)⁻¹ • (expand p hp.ne_zero G * F)
    coeff n s ≠ 0 → r ≤ padicValRat p (coeff n s) := by
  let W := fun j : ℕ => if j = n/p then (1 : ℚ) else 0
  have hw : ∀ j, 0 ≤ padicValRat p (W j) := by intro j; unfold W; split <;> simp
  have hsum := digitSum p hp a h g r hai hag hg hg' herr (n/p) (n%p) (Nat.mod_lt n hp.pos) W hw
  have hn : n/p < p^(n/p) := Nat.lt_pow_self hp.one_lt
  intro s
  have he : coeff n s =
      ∑ x ∈ Finset.range (p^(n/p)), ∑ y ∈ Finset.range (p^(n/p)),
        W (x+y) * a y * a (p*x+n%p) * (h (p*x+n%p) - h y / p) := by
    dsimp only [s]
    rw [map_sub,coeff_smul,smul_eq_mul,mul_comm G,expandedRect p hp F G _ _ hn,
       expandedRect p hp G F _ _ hn]
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib,hf,hh]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    dsimp only [W]
    split <;> ring
  rw [he]
  exact hsum

-- Ratios of multinomial coefficients have a gain of one power of p.

lemma consecutiveBlocks (f : ℕ → ℕ) (d P : ℕ) (hp : 0 < P)
    (h : ∀ x, f (x+P) ≡ f x [MOD d]) (x : ℕ) :
    (∏ j ∈ Finset.range P, f (x+j)) ≡ (∏ j ∈ Finset.range P, f j) [MOD d] := by
  induction x with
  | zero => simp; exact Nat.ModEq.refl _
  | succ x ih =>
    apply Nat.ModEq.trans _ ih
    let k := P-1
    have hk : P = k+1 := by omega
    conv_lhs => rw [hk,Finset.prod_range_succ]
    conv_rhs => rw [hk,Finset.prod_range_succ']
    have he : x+1+k = x+P := by omega
    rw [he,add_zero]
    apply Nat.ModEq.mul _ (h x)
    apply Nat.ModEq.prod
    intro j _
    rw [show x+1+j=x+(j+1) by omega]

lemma blockPeriod (f : ℕ → ℕ) (d P : ℕ) (hp : 0 < P)
    (h : ∀ x, f (x+P) ≡ f x [MOD d]) (x k : ℕ) :
    (∏ j ∈ Finset.range (x+P*k), f j) ≡
      (∏ j ∈ Finset.range x, f j) * (∏ j ∈ Finset.range P, f j)^k [MOD d] := by
  induction k with
  | zero => simp; exact Nat.ModEq.refl _
  | succ k ih =>
    rw [Nat.mul_succ,← add_assoc, Finset.prod_range_add f (x+P*k) P,pow_succ,← mul_assoc]
    exact ih.mul (consecutiveBlocks f d P hp h _)

lemma noPrimeProd (p : ℕ) (hp : p.Prime) (f : ℕ → ℕ) (s : Finset ℕ)
    (h : ∀ j ∈ s, ¬p ∣ f j) : ¬p ∣ ∏ j ∈ s, f j := by
  induction s using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,hp.dvd_mul]
    exact not_or.mpr ⟨h a (by simp), ih (fun j hj => h j (by simp [hj]))⟩

lemma digitFactorial (p : ℕ) (hp : p.Prime) :
    ∃ U : ℕ → ℕ → ℕ, (∀ i x, (p*x+i).factorial = x.factorial * p^x * U i x) ∧
    (∀ i < p, ∀ x, ¬p ∣ U i x) ∧
    (∀ s : ℕ, ∃ c : ℕ, ∀ i x k, U i (x+p^s*k) ≡ U i x * c^k [MOD p^(s+1)]) := by
  let V := fun i x : ℕ => ∏ j ∈ Finset.range i, (p*x+j+1)
  let B := V (p-1)
  let L := fun x : ℕ => ∏ j ∈ Finset.range x, B j
  have hV (x i : ℕ) : (p*x+i).factorial = (p*x).factorial * V i x := by
    rw [Nat.factorial_eq_prod_range_add_one,Finset.prod_range_add,Nat.factorial_eq_prod_range_add_one]
  have hL (x : ℕ) : (p*x).factorial = x.factorial * p^x * L x := by
    induction x with
    | zero => simp [L]
    | succ x ih =>
      have he : p*(x+1) = p*x+(p-1)+1 := by rw [Nat.mul_succ]; have := hp.pos; omega
      rw [he,Nat.factorial_succ,hV,ih,← he,Nat.factorial_succ,pow_succ]
      dsimp only [L,B]
      rw [Finset.prod_range_succ]
      ring
  have hn (i : ℕ) (hi : i < p) (x : ℕ) : ¬p ∣ V i x := by
    apply noPrimeProd p hp
    intro j hj
    rw [add_assoc,← Nat.dvd_add_iff_right (dvd_mul_right p x)]
    exact fun hd => by have := Nat.le_of_dvd (Nat.succ_pos j) hd; have := Finset.mem_range.mp hj; omega
  refine ⟨fun i x => L x * V i x,?_,?_,?_⟩
  · intro i x
    rw [hV,hL,mul_assoc]
  · intro i hi x
    rw [hp.dvd_mul]
    exact not_or.mpr ⟨noPrimeProd p hp B _ (fun j _ =>
      hn (p-1) (Nat.sub_lt hp.pos (by decide)) j),hn i hi x⟩
  · intro s
    have hvp (i x k : ℕ) : V i (x+p^s*k) ≡ V i x [MOD p^(s+1)] := by
      apply Nat.ModEq.prod
      intro j _
      have h : p*(x+p^s*k) ≡ p*x [MOD p^(s+1)] := by
        rw [show p*(x+p^s*k) = p*x+p^(s+1)*k by rw [pow_succ];ring]
        exact Nat.ModEq.symm ((Nat.modEq_iff_dvd' (by omega)).mpr
          (by rw [Nat.add_sub_cancel_left]; exact dvd_mul_right _ _))
      exact (h.add_right _).add_right _
    have hb (x : ℕ) : B (x+p^s) ≡ B x [MOD p^(s+1)] := by
      simpa only [B,mul_one] using hvp (p-1) x 1
    refine ⟨L (p^s),?_⟩
    intro i x k
    rw [mul_right_comm (L x)]
    exact (blockPeriod B _ _ (pow_pos hp.pos s) hb x k).mul (hvp i x k)

lemma crossVal (p s a b c d : ℕ) (hp : p.Prime) (hb : ¬ p ∣ b) (hd : ¬ p ∣ d)
    (he : a*d ≡ c*b [MOD p^(s+1)]) (hn : (a : ℚ)/b - (c : ℚ)/d ≠ 0) :
    (s : ℤ)+1 ≤ padicValRat p ((a : ℚ)/b - (c : ℚ)/d) := by
  have : Fact p.Prime := ⟨hp⟩
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 from fun h => hb (h ▸ dvd_zero _))
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 from fun h => hd (h ▸ dvd_zero _))
  let m : ℤ := ↑(a*d)-↑(c*b)
  have hm : (a : ℚ)/b - (c : ℚ)/d = (m : ℚ) / (b*d : ℚ) := by
    dsimp only [m]
    push_cast
    field_simp
  rw [hm] at hn ⊢
  have hn' := (div_ne_zero_iff.mp hn).1
  have hmn : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by exact_mod_cast hn')
  have hm' : p^(s+1) ∣ m.natAbs := by
    have h := Int.natAbs_dvd_natAbs.mpr (Nat.modEq_iff_dvd.mp he.symm)
    exact h
  have hl := (padicValNat_dvd_iff_le hmn).mp hm'
  rw [padicValRat.div hn' (mul_ne_zero hb0 hd0),padicValRat.mul hb0 hd0,
    padicValRat.of_nat,padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hb,
    padicValNat.eq_zero_of_not_dvd hd,padicValRat.of_int,padicValInt]
  omega

lemma makeRatio (N p : ℕ) (hp : p.Prime) :
    let a := fun j : ℕ => ((N*j).factorial : ℚ)/(j.factorial : ℚ)^N
    ∃ g : ℕ → ℕ → ℚ, (∀ b < p, ∀ x, a (p*x+b) = a x * g b x) ∧
    (∀ b < p, ∀ x, 0 ≤ padicValRat p (g b x)) ∧
    (∀ b < p, ∀ x s k : ℕ, g b (x+p^s*k) - g b x ≠ 0 →
      (s : ℤ)+1 ≤ padicValRat p (g b (x+p^s*k) - g b x)) := by
  intro a
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨U,hu,hn,hper⟩ := digitFactorial p hp
  have hd (i : ℕ) (hi : i < p) (x : ℕ) : ¬ p ∣ U i x ^ N :=
    fun h => hn i hi x (hp.dvd_of_dvd_pow h)
  have hq (i : ℕ) (hi : i < p) (x : ℕ) : (U i x : ℚ) ≠ 0 := by
    exact_mod_cast (show U i x ≠ 0 from fun h => hn i hi x (h ▸ dvd_zero _))
  refine ⟨fun i x => (U (N*i) (N*x) : ℚ) / ↑(U i x ^ N),?_,?_,?_⟩
  · intro i hi x
    dsimp only [a]
    rw [show N*(p*x+i) = p*(N*x)+N*i by ring,hu,hu]
    push_cast
    rw [mul_comm N x,pow_mul,mul_pow,mul_pow]
    have h₁ := hq i hi x
    have h₂ := hp.pos
    field_simp
  · intro i hi x
    have he : ((U i x ^ N : ℕ) : ℚ) ≠ 0 := by
      rw [Nat.cast_pow]
      exact pow_ne_zero _ (hq i hi x)
    by_cases hz : (U (N*i) (N*x) : ℚ) = 0
    · simp [hz]
    rw [padicValRat.div hz he,padicValRat.of_nat,padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd (hd i hi x)]
    omega
  · intro i hi x s k
    apply crossVal p s _ _ _ _ hp (hd i hi _) (hd i hi _)
    obtain ⟨c,hc⟩ := hper s
    rw [show N*(x+p^s*k) = N*x+p^s*(k*N) by ring]
    apply ((hc (N*i) (N*x) (k*N)).mul_right (U i x ^ N)).trans
    apply Nat.ModEq.symm
    apply ((Nat.ModEq.pow N (hc i x k)).mul_left _).trans
    rw [mul_pow,pow_mul]
    exact Nat.ModEq.of_dvd (dvd_refl _) (by ring_nf; exact Nat.ModEq.refl _)

-- Reciprocal sums and a fourth-order refinement for p at least seven.

lemma valNatUnit (p k : ℕ) (_hp : p.Prime) (hk : 0 < k) (hl : k < p) :
    padicValRat p (k : ℚ) = 0 := by
  rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd
    (fun h => hl.not_ge (Nat.le_of_dvd hk h)),Int.natCast_zero]

lemma doublePerm (p : ℕ) (hp : p.Prime) (hl : 2 < p) (f : ℕ → ℚ) :
    (∑ j ∈ Finset.Icc 1 (p-1), f ((2*j)%p)) = ∑ j ∈ Finset.Icc 1 (p-1), f j := by
  let s := Finset.Icc 1 (p-1)
  let g := fun j : ℕ => (2*j)%p
  have hn : ¬p ∣ 2 := fun h => hl.not_ge (Nat.le_of_dvd (by decide) h)
  have hinj : Set.InjOn g (↑s) := by
    intro i hi j hj he
    have h₁ := Finset.mem_Icc.mp hi
    have h₂ := Finset.mem_Icc.mp hj
    exact (Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr hn)
      (show 2*i ≡ 2*j [MOD p] from he)).eq_of_lt_of_lt (by omega) (by omega)
  have hs : s.image g = s := by
    refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_image_of_injOn hinj).ge
    intro b hb
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    have hj' := Finset.mem_Icc.mp hj
    have hd : ¬p ∣ 2*j := mt hp.dvd_mul.mp (not_or.mpr ⟨hn,
      fun h => by have := Nat.le_of_dvd hj'.1 h; omega⟩)
    have h1 := mt Nat.dvd_of_mod_eq_zero hd
    have h2 := Nat.mod_lt (2*j) hp.pos
    apply Finset.mem_Icc.mpr
    dsimp [g]
    omega
  rw [← Finset.sum_image (f:=f) hinj,hs]

lemma reciprocalPower (p k : ℕ) (hp : p.Prime) (hl : 2 < p) (hk : ¬p ∣ 2^k-1) :
    let s := ∑ j ∈ Finset.Icc 1 (p-1), 1 / (j : ℚ)^k
    s ≠ 0 → 1 ≤ padicValRat p s := by
  have : Fact p.Prime := ⟨hp⟩
  let f := fun j : ℕ => 1 / (j : ℚ)^k
  have he := vsum (p:=p) (r:=1) (Finset.Icc 1 (p-1))
      (fun j => (2 : ℚ)^k * f ((2*j)%p) - f j) (by
    intro j hj
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hj
    have hn : ¬p ∣ j := fun h => by have := Nat.le_of_dvd ha h; omega
    have hm : ¬p ∣ (2*j)%p := by
      intro h
      have hz := Nat.eq_zero_of_dvd_of_lt h (Nat.mod_lt _ hp.pos)
      exact (hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hz)).elim
        (fun hd => hl.not_ge (Nat.le_of_dvd (by decide) hd)) hn
    have h₁ : ¬p ∣ ((2*j)%p)^k := fun h => hm (hp.dvd_of_dvd_pow h)
    have h₂ : ¬p ∣ j^k := fun h => hn (hp.dvd_of_dvd_pow h)
    have hc : 2^k * j^k ≡ 1*((2*j)%p)^k [MOD p^(0+1)] := by
      rw [one_mul,← mul_pow,pow_one]
      exact (Nat.mod_modEq _ _).symm.pow _
    have hv := crossVal p 0 _ _ _ _ hp h₁ h₂ hc
    simpa [f,div_eq_mul_inv] using hv)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,doublePerm p hp hl f] at he
  have hpos : 1 ≤ 2^k := Nat.one_le_two_pow
  have hz : ((↑(2^k-1 : ℕ)) : ℚ) = (2 : ℚ)^k - 1 := by
    rw [Nat.cast_sub hpos]
    push_cast
    rfl
  intro s hs
  have hd : 2^k-1 ≠ 0 := fun h => hk (h ▸ dvd_zero _)
  have hq : ((↑(2^k-1 : ℕ)) : ℚ) ≠ 0 := by exact_mod_cast hd
  have hEq : (2 : ℚ)^k*s-s = ((↑(2^k-1 : ℕ)) : ℚ)*s := by rw [hz];ring
  change (2 : ℚ)^k * s - s ≠ 0 → 1 ≤ padicValRat p ((2 : ℚ)^k * s - s) at he
  rw [hEq] at he
  have hh := he (mul_ne_zero hq hs)
  rwa [padicValRat.mul hq hs,padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hk,
       Int.natCast_zero,zero_add] at hh

lemma reflectSum (p : ℕ) (f : ℕ → ℚ) :
    (∑ j ∈ Finset.Icc 1 (p-1), f (p-j)) = ∑ j ∈ Finset.Icc 1 (p-1), f j := by
  refine Finset.sum_bij' (fun j _ => p-j) (fun j _ => p-j) ?_ ?_ ?_ ?_ (by intros; rfl)
  all_goals simp only [Finset.mem_Icc]; intros; omega

lemma harmonicSquare (p : ℕ) (hp : p.Prime) (hl : 5 ≤ p) :
    2 ≤ padicValRat p (harmonic (p-1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let f := fun j : ℕ => (j : ℚ)⁻¹
  let s := Finset.Icc 1 (p-1)
  let u := ∑ j ∈ s, 1 / (j : ℚ)^2
  have he : u ≠ 0 → 1 ≤ padicValRat p u := by
    apply reciprocalPower p 2 hp (by omega)
    exact fun h => by have := Nat.le_of_dvd (by decide : 0 < 2^2-1) h; omega
  have hu : (p : ℚ)*u ≠ 0 → 2 ≤ padicValRat p ((p : ℚ)*u) := by
    intro h
    have h₁ := (mul_ne_zero_iff.mp h).2
    rw [padicValRat.mul hq h₁,padicValRat.self hp.one_lt]
    have := he h₁
    omega
  have hv := vsum (p:=p) (r:=2) s
      (fun j => f j + f (p-j) + p * (1 / (j : ℚ)^2)) (by
    intro j hj _
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hj
    have hx : 0 < p-j := by omega
    have h₁ : (j : ℚ) ≠ 0 := by positivity
    have h₂ : ((p-j : ℕ) : ℚ) ≠ 0 := by positivity
    have hr : (j : ℚ) + ↑(p-j) = p := by rw [← Nat.cast_add,Nat.add_sub_of_le (by omega)]
    have heq : f j + f (p-j) + p * (1/(j : ℚ)^2) =
        (p : ℚ)^2 / ((j : ℚ)^2 * ↑(p-j)) := by
      dsimp only [f]
      field_simp
      rw [← hr]
      ring
    rw [heq,padicValRat.div (pow_ne_zero _ hq) (by positivity),
        padicValRat.mul (by positivity) h₂,padicValRat.pow,padicValRat.pow,
        valNatUnit p j hp ha (by omega),valNatUnit p (p-j) hp hx (by omega),
        padicValRat.self hp.one_lt]
    norm_num)
  dsimp only [s] at hv
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib, reflectSum p f, ← two_mul,
    ← Finset.mul_sum] at hv
  have ht : 2 * harmonic (p-1) ≠ 0 → 2 ≤ padicValRat p (2*harmonic (p-1)) := by
    rw [harmonic_eq_sum_Icc]
    simpa only [u,s,f,add_sub_cancel_right] using vsep hv hu
  have hh := (harmonic_pos (by omega : p-1 ≠ 0)).ne'
  have hc : padicValRat p 2 = 0 := by
    simpa using valNatUnit p 2 hp (by decide) (by omega)
  have hm := ht (mul_ne_zero (by norm_num) hh)
  rwa [padicValRat.mul (by norm_num) hh,hc,zero_add] at hm

lemma pairedFractions (a x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hx' : a*(x+y)+x ≠ 0) (hy' : a*(x+y)+y ≠ 0) :
    (1/(a*(x+y)+x) - (2*a+1) * (1/x)) + (1/(a*(x+y)+y) - (2*a+1) * (1/y)) =
      -((2*a+1)*a*(a+1)) * (x+y)^3 / ((a*(x+y)+x)*(a*(x+y)+y)*x*y) := by
  field_simp
  ring

lemma vBlockUnit (p i k : ℕ) (hk : 0 < k) (hl : k < p) :
    padicValRat p ((i : ℚ)*p + k) = 0 := by
  have hd : ¬p ∣ i*p+k := fun h =>
    hl.not_ge (Nat.le_of_dvd hk ((Nat.dvd_add_iff_right (dvd_mul_left p i)).mpr h))
  rw [← Nat.cast_mul,← Nat.cast_add,padicValRat.of_nat,
    padicValNat.eq_zero_of_not_dvd hd,Int.natCast_zero]

lemma denCongr (p i j : ℕ) (hj : j < p) :
    (i*p+j)*(i*p+(p-j))*j*(p-j) ≡ j^4 [MOD p] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_add,
      Nat.cast_mul,Nat.cast_sub hj.le,ZMod.natCast_self,Nat.cast_pow]
  ring

lemma denEstimate (p i : ℕ) (hp : p.Prime) (hl : 7 ≤ p) :
    let d := fun j : ℕ => (i*p+j)*(i*p+(p-j))*j*(p-j)
    let s := ∑ j ∈ Finset.Icc 1 (p-1), (1 : ℚ) / d j
    s ≠ 0 → 1 ≤ padicValRat p s := by
  have : Fact p.Prime := ⟨hp⟩
  intro d
  have hk : ¬p ∣ 2^4 - 1 := by
    rw [show 2^4-1 = 3*5 by decide, hp.dvd_mul]
    exact not_or.mpr ⟨fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega,
      fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega⟩
  have he := vsum (p:=p) (r:=1) (Finset.Icc 1 (p-1))
      (fun j => 1 / (d j : ℚ) - 1 / (j : ℚ)^4) (by
    intro j hj
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hj
    have hn : ¬p ∣ j^4 := fun h => by
      have := Nat.le_of_dvd ha (hp.dvd_of_dvd_pow h)
      omega
    have hh : d j ≡ j^4 [MOD p] := denCongr p i j (by omega)
    have hm : ¬p ∣ d j := fun h => hn (Nat.modEq_zero_iff_dvd.mp
      (hh.symm.trans (Nat.modEq_zero_iff_dvd.mpr h)))
    have hc : 1 * j^4 ≡ 1*d j [MOD p^(0+1)] := by simpa using hh.symm
    have hv := crossVal p 0 _ _ _ _ hp hm hn hc
    simpa using hv)
  rw [Finset.sum_sub_distrib] at he
  simpa only [sub_add_cancel] using vplus he (reciprocalPower p 4 hp (by omega) hk)

lemma sumPaired (p i : ℕ) (hp : p.Prime) (hodd : 2 < p) :
    let u := (∑ j ∈ Finset.Icc 1 (p-1), 1 / ((i : ℚ) * p + j)) -
      (2*(i : ℚ)+1) * harmonic (p-1)
    u ≠ 0 → (if 7 ≤ p then (4 : ℤ) else 3) ≤ padicValRat p u := by
  have : Fact p.Prime := ⟨hp⟩
  let s := Finset.Icc 1 (p-1)
  let f := fun j : ℕ => 1/((i : ℚ)*p+j) - (2*(i : ℚ)+1) * (1/(j : ℚ))
  let d := fun j : ℕ => (i*p+j)*(i*p+(p-j))*j*(p-j)
  let c := -((2*(i : ℚ)+1)*i*(i+1)) * (p : ℚ)^3
  let z := ∑ j ∈ s, 1 / (d j : ℚ)
  have hj : (∑ j ∈ s, f j) =
      (∑ j ∈ Finset.Icc 1 (p-1), 1 / ((i : ℚ) * p + j)) -
      (2*(i : ℚ)+1) * harmonic (p-1) := by
    simp only [f,s,Finset.sum_sub_distrib,harmonic_eq_sum_Icc, Finset.mul_sum,one_div]
  have hz : z ≠ 0 → (if 7 ≤ p then (1 : ℤ) else 0) ≤ padicValRat p z := by
    split
    next hl => exact denEstimate p i hp hl
    · apply vsum
      intro j h _
      obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp h
      have hn : 0 < p-j := by omega
      dsimp only [d]
      rw [one_div,padicValRat.inv,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,
          Nat.cast_add,Nat.cast_mul,padicValRat.mul (by positivity) (by positivity),
          padicValRat.mul (by positivity) (by positivity),padicValRat.mul (by positivity) (by positivity),
          vBlockUnit p i j h₁ (by omega),vBlockUnit p i (p-j) hn (by omega),
          valNatUnit p j hp h₁ (by omega),valNatUnit p (p-j) hp hn (by omega)]
      simp
  have hc : c ≠ 0 → 3 ≤ padicValRat p c := by
    intro hn
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hn
    dsimp only [c]
    rw [padicValRat.mul h1 h2,padicValRat.pow,padicValRat.self hp.one_lt,padicValRat.neg]
    have hx : 0 ≤ padicValRat p ((2*(i : ℚ)+1)*i*(i+1)) := by
      apply vint
      exact ⟨(2*(i : ℤ)+1)*i*(i+1),by norm_cast⟩
    omega
  intro u hu
  have he : 2*u = c*z := by
    have he' : u = ∑ j ∈ s, f j := hj.symm
    rw [he',two_mul]
    conv_lhs => rhs; rw [← reflectSum p f]
    dsimp only [s,z]
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j h
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp h
    have hpos : 0 < p-j := by omega
    have hpk : (j : ℚ) + ↑(p-j) = p := by rw [← Nat.cast_add,Nat.add_sub_of_le (by omega)]
    have hx := pairedFractions (i : ℚ) j (p-j : ℕ) (by positivity) (by positivity)
      (by positivity) (by positivity)
    rw [hpk] at hx
    dsimp only [f,d,c]
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
        Nat.cast_add,Nat.cast_add,Nat.cast_mul]
    rw [hx]
    ring
  have h2 : padicValRat p 2 = 0 := by simpa using valNatUnit p 2 hp (by decide) hodd
  have hv := vmul hc hz (he ▸ mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) hu : c*z ≠ 0)
  rw [← he,padicValRat.mul (by norm_num) hu,h2,zero_add] at hv
  split at * <;> omega

lemma blockShift (p i : ℕ) (hp : p.Prime) :
    harmonic ((i+1)*p) - harmonic (i*p) =
      (∑ j ∈ Finset.Icc 1 (p-1), 1 / ((i : ℚ)*p+j)) + 1 / ((((i : ℚ)+1)*p)) := by
  have hp' := hp.pos
  rw [Nat.add_mul,one_mul,← harmDiff (i*p) _ (by omega),
      show i*p+p = (i*p+(p-1))+1 by omega, Finset.sum_Icc_succ_top (by omega)]
  congr 1
  · refine Finset.sum_bij' (fun j _ => j-i*p) (fun j _ => i*p+j) ?_ ?_ ?_ ?_ ?_
    · simp only [Finset.mem_Icc]; intros; omega
    · simp only [Finset.mem_Icc]; intros; omega
    · simp only [Finset.mem_Icc]; intros; omega
    · intros; omega
    · intro j hj
      have := Finset.mem_Icc.mp hj
      rw [Nat.cast_sub (by omega),Nat.cast_mul]
      ring
  · rw [show i*p+(p-1)+1 = (i+1)*p by rw [Nat.add_mul]; omega]
    push_cast
    rfl

lemma harmonicApprox (p i : ℕ) (hp : p.Prime) (hodd : 2 < p) :
    let d := harmonic (i*p) - harmonic i / p - (i : ℚ)^2 * harmonic (p-1)
    d ≠ 0 → (if 7 ≤ p then (4 : ℤ) else 3) ≤ padicValRat p d := by
  have : Fact p.Prime := ⟨hp⟩
  induction i with
  | zero => simp
  | succ i ih =>
    have hv := vplus ih (sumPaired p i hp hodd)
    have he : harmonic ((i+1)*p) - harmonic (i+1) / p - ((↑(i+1 : ℕ)) : ℚ)^2 * harmonic (p-1)
        = harmonic (i*p) - harmonic i / p - (i : ℚ)^2 * harmonic (p-1) +
          ((∑ j ∈ Finset.Icc 1 (p-1), 1 / ((i : ℚ)*p+j)) - (2*(i : ℚ)+1) * harmonic (p-1)) := by
      rw [sub_eq_iff_eq_add.mp (blockShift p i hp),harmonic_succ i, Nat.cast_add, Nat.cast_one,
        ← div_div, one_div]
      ring
    dsimp only
    rw [he]
    exact hv

lemma unitApprox (p N : ℕ) (hp : p.Prime) (hodd : 2 < p) :
    let u := harmonic (N*p) - harmonic p - (harmonic N - 1) / p
    let d := u - ((N : ℚ)^2-1)*harmonic (p-1)
    d ≠ 0 → (if 7 ≤ p then (4 : ℤ) else 3) ≤ padicValRat p d := by
  have hv := harmonicApprox p N hp hodd
  have he : harmonic p = harmonic (p-1) + 1/(p : ℚ) := by
    have h := harmonic_succ (p-1)
    rw [Nat.sub_add_cancel hp.pos] at h
    simpa using h
  dsimp only
  rw [show harmonic (N*p) - harmonic p - (harmonic N - 1) / p -
      ((N : ℚ)^2-1)*harmonic (p-1) =
      harmonic (N*p) - harmonic N / p - (N : ℚ)^2 * harmonic (p-1) by rw [he]; ring]
  exact hv

lemma ordinaryUnit (N p : ℕ) (hN : 2 ≤ N) (hp : p.Prime) (hodd : 2 < p)
    (hw : om p N = 0) :
    let u := harmonic (N*p) - harmonic p - (harmonic N - 1) / p
    u ≠ 0 ∧ padicValRat p u ≤ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : ¬ (IsWolstenholmePrime p ∨ p ∣ N-1 ∨ p ∣ N+1) := by
    unfold om at hw
    split at hw <;> simp_all
  have h₁ : ¬ p ∣ N-1 := fun h => hn (.inr (.inl h))
  have h₂ : ¬ p ∣ N+1 := fun h => hn (.inr (.inr h))
  have h₃ : padicValRat p (harmonic (p-1)) < 3 :=
    lt_of_not_ge fun h => hn (.inl ⟨hp,h⟩)
  have hx : (N : ℚ)^2-1 = ↑(N-1 : ℕ) * (↑(N+1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]; ring
  have hnx : (N : ℚ)^2-1 ≠ 0 := by
    rw [hx]
    have : 0 < N-1 := by omega
    positivity
  have hvx : padicValRat p ((N : ℚ)^2-1) = 0 := by
    rw [hx,← Nat.cast_mul,padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd
      (by rw [hp.dvd_mul]; tauto : ¬ p ∣ (N-1)*(N+1))]
    rfl
  have hy := (harmonic_pos (by omega : p-1 ≠ 0)).ne'
  let u := harmonic (N*p) - harmonic p - (harmonic N - 1) / p
  let x := ((N : ℚ)^2-1)*harmonic (p-1)
  have hv : padicValRat p x < 3 := by
    dsimp only [x]
    rw [padicValRat.mul hnx hy,hvx,zero_add]
    exact h₃
  have hs := vsmaller (p:=p) (x:=x) (y:=u-x) (mul_ne_zero hnx hy)
      (fun h => lt_of_lt_of_le hv (le_trans (by split <;> decide) (unitApprox p N hp hodd h)))
  rw [add_sub_cancel] at hs
  exact ⟨hs.1,by rw [hs.2]; omega⟩

lemma unitPositive (N p : ℕ) (hp : p.Prime) (hN : 2 ≤ N) :
    0 < harmonic (N*p) - harmonic p - (harmonic N - 1) / p := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h := blockShift p 1 hp
    rw [one_mul] at h
    have he : harmonic 2 - 1 = 1/2 := by norm_num [harmonic,Finset.sum_range_succ]
    rw [h,he,← div_div,show (↑(1 : ℕ) : ℚ) + 1 = 2 by norm_num,add_sub_cancel_right]
    refine Finset.sum_pos ?_ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl,by have := hp.one_lt; omega⟩⟩
    intro i hi
    have := (Finset.mem_Icc.mp hi).1
    positivity
  | succ N hN ih =>
    have hh := blockShift p N hp
    rw [← div_div] at hh
    have h : 0 ≤ ∑ j ∈ Finset.Icc 1 (p-1), 1 / ((N : ℚ)*p+j) := by positivity
    rw [harmonic_succ N,Nat.cast_add,Nat.cast_one,← one_div,add_sub_right_comm,add_div]
    linarith

lemma twoNotHigh (N : ℕ) (hN : 2 ≤ N) : padicValRat 2 (harmonic N - 1) < 0 := by
  have hx : padicValRat 2 (harmonic N) < 0 := by
    rw [padicValRat_two_harmonic]
    have := Nat.log_pos (by decide : 1 < 2) hN
    omega
  have hs := vsmaller (p:=2) (y:=(-1 : ℚ)) (harmonic_pos (by omega : N ≠ 0)).ne'
    (fun _ => by simpa using hx)
  rw [sub_eq_add_neg,hs.2]
  exact hx

-- When degree one allows too much, compare degrees p and one.
-- The term involving the difference of factorial ratios has higher valuation.
lemma capBound (excep : ∀ N p : ℕ, 2 ≤ N → Even N → p.Prime → 2 < p → p ≤ N →
      om p N = 1 → 4 ≤ padicValRat p (harmonic N - 1) →
      padicValRat p (harmonic (N*p) - harmonic p - (harmonic N - 1) / p) ≤ 3)
    (N t p : ℕ) (hp : p.Prime) (ht : 0 < t) (hN : 2 ≤ N) (he : Even N)
    (hle : p ≤ N) (hi : IntegralAt N t) :
    padicValRat p (t : ℚ) ≤ padicValRat p (N.factorial : ℚ) + (2 + om p N) := by
  have : Fact p.Prime := ⟨hp⟩
  have hw : om p N = 0 ∨ om p N = 1 := by unfold om; split <;> simp
  by_cases h : padicValRat p (harmonic N - 1) ≤ 2 + om p N
  · exact (firstBound N t p hp ht hN hi).trans (by omega)
  have ho : 2 < p := by
    have := hp.two_le
    by_contra h₂
    have hp2 : p = 2 := by omega
    rw [hp2] at h hw
    have := twoNotHigh N hN
    omega
  let u := harmonic (N*p) - harmonic p - (harmonic N - 1) / p
  have hu : padicValRat p u ≤ 2 + om p N := by
    rcases hw with h0 | h1
    · rw [h0,add_zero]; exact (ordinaryUnit N p hN hp ho h0).2
    · rw [h1]; exact excep N p hN he hp ho hle h1 (by omega)
  have hb := lowBound N t p hp ht hi p le_rfl
  dsimp only at hb
  obtain ⟨d,hd⟩ := deficit N p hp hN
  rw [if_pos rfl,hd] at hb
  let x := (N.factorial : ℚ) * (1 + (p : ℚ)*d) * u
  let y := (N.factorial : ℚ)*d*(harmonic N - 1)
  have hx : u ≠ 0 := (unitPositive N p hp hN).ne'
  have hvx : padicValRat p x ≤ padicValRat p (N.factorial : ℚ) + (2+om p N) := by
    dsimp only [x]
    rw [padicValRat.mul (by positivity) hx,padicValRat.mul (by positivity) (by positivity),
      vpUnit p d hp,add_zero]
    omega
  have hxy : x ≠ 0 := mul_ne_zero (by positivity) hx
  have hs : x + y ≠ 0 ∧ padicValRat p (x+y) = padicValRat p x := by
    apply vsmaller hxy
    intro hny
    obtain ⟨hnd,hnh⟩ := mul_ne_zero_iff.mp hny
    obtain ⟨hnf,hnd'⟩ := mul_ne_zero_iff.mp hnd
    dsimp only [y]
    rw [padicValRat.mul hnd hnh,padicValRat.mul hnf hnd',padicValRat.of_nat (n:=d)]
    omega
  exact (hb hs.1).trans (hs.2.le.trans hvx)

lemma maxFromCap (excep : ∀ N p : ℕ, 2 ≤ N → Even N → p.Prime → 2 < p → p ≤ N →
      om p N = 1 → 4 ≤ padicValRat p (harmonic N - 1) →
      padicValRat p (harmonic (N*p) - harmonic p - (harmonic N - 1) / p) ≤ 3)
    (N u : ℕ) (hN : 2 ≤ N) (he : Even N) (hu : 0 < u)
    (hval : (u : ℚ) = Om N * (N.factorial : ℚ)) (hi : IntegralAt N u) :
    (b N : ℚ) = Om N * (N.factorial : ℚ) := by
  have hu' : IsGreatest {t : ℕ | 0 < t ∧ IntegralAt N t} u := by
    refine ⟨⟨hu,hi⟩,?_⟩
    rintro t ⟨ht,h⟩
    apply Nat.le_of_dvd hu
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hpk
    have : Fact p.Prime := ⟨hp⟩
    rw [padicValNat_dvd_iff_le ht.ne'] at hpk
    rw [padicValNat_dvd_iff_le hu.ne']
    by_cases hle : p ≤ N
    · have hv : padicValRat p (t : ℚ) ≤ padicValRat p (u : ℚ) := by
        rw [hval,vpGoal N p hp,if_pos hle]
        have h₁ := firstBound N t p hp ht hN h
        have h₂ := capBound excep N t p hp ht hN he hle h
        omega
      rw [padicValRat.of_nat,padicValRat.of_nat] at hv
      omega
    · rw [padicValNat.eq_zero_of_not_dvd (largePrime N t p hN ht h hp (by omega))] at hpk
      omega
  rw [b,hu'.csSup_eq,hval]

-- The integer part of N/p controls the denominators in the digit error.

lemma vRemainder (p n : ℕ) (hp : p.Prime) :
    0 ≤ padicValRat p (harmonic n - harmonic (n/p) / p) := by
  have : Fact p.Prime := ⟨hp⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ n]
    by_cases hd : p ∣ n+1
    · have he := Nat.succ_div_of_dvd hd
      have hm : ((↑(n+1 : ℕ)) : ℚ) = ↑(n/p+1 : ℕ) * (p : ℚ) := by
        exact_mod_cast (by rw [← he, Nat.div_mul_cancel hd] : n+1=(n/p+1)*p)
      rw [he,harmonic_succ,hm,add_div,← one_div,div_mul_eq_div_div,one_div,add_sub_add_right_eq_sub]
      exact ih
    · have he := Nat.succ_div_of_not_dvd hd
      rw [he,add_sub_right_comm]
      exact vadd ih (by rw [padicValRat.inv,padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hd]; simp)

lemma harmonicParent (p n : ℕ) (hp : p.Prime) (hle : p ≤ n)
    (h : 0 ≤ padicValRat p (harmonic n)) : 1 ≤ padicValRat p (harmonic (n/p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hq := (harmonic_pos (Nat.div_pos hle hp.pos).ne').ne'
  have hv := vsub h (vRemainder p n hp)
  rw [sub_sub_cancel,padicValRat.div hq (by exact_mod_cast hp.ne_zero),
    padicValRat.self hp.one_lt] at hv
  omega

lemma vHarmParent (p n : ℕ) (hp : p.Prime) (hle : p ≤ n)
    (h : 0 ≤ padicValRat p (harmonic n-1)) : 1 ≤ padicValRat p (harmonic (n/p)) := by
  have : Fact p.Prime := ⟨hp⟩
  apply harmonicParent p n hp hle
  simpa using vadd h (by simp : 0 ≤ padicValRat p (1 : ℚ))

set_option maxHeartbeats 800000 in
lemma threeTree (N : ℕ) (h : 1 ≤ padicValRat 3 (harmonic N)) :
    N = 2 ∨ N = 7 ∨ N = 22 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hn : 3 ≤ N
    · have ht := ih (N/3) (Nat.div_lt_self (by omega) (by decide))
        (harmonicParent 3 N (by decide) hn (by omega))
      have hs : N = 6 ∨ N = 7 ∨ N = 8 ∨ N = 21 ∨ N = 22 ∨ N = 23 ∨
          N = 66 ∨ N = 67 ∨ N = 68 := by omega
      rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        first | omega | exact (absurd h (by decide +kernel))
    · interval_cases N <;> first | omega | exact (absurd h (by decide +kernel))

set_option maxHeartbeats 800000 in
lemma threeBound (N : ℕ) (hn : 3 ≤ N) : padicValRat 3 (harmonic N - 1) ≤ 1 := by
  by_contra h
  have ht := threeTree _ (vHarmParent 3 N (by decide) hn (by omega))
  have hs : N = 6 ∨ N = 7 ∨ N = 8 ∨ N = 21 ∨ N = 22 ∨ N = 23 ∨
      N = 66 ∨ N = 67 ∨ N = 68 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact h (by decide +kernel)

lemma smallQuotient (p N : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hle : p ≤ N)
    (h : N/p ≤ 3) : padicValRat p (harmonic N - 1) ≤ 0 := by
  by_contra hh
  have hx := vHarmParent p N hp hle (by omega)
  have ne : (harmonic (N/p)).num.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (by
      rw [Ne, Rat.num_eq_zero]
      exact (harmonic_pos (Nat.div_pos hle hp.pos).ne').ne')
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValRat_def,padicValInt] at hx
  have hv : p ∣ (harmonic (N/p)).num.natAbs := by
    have he := (padicValNat_dvd_iff_le (p:=p) ne).mpr (show 1 ≤ padicValNat p (harmonic (N/p)).num.natAbs by omega)
    simpa using he
  have hs : N/p = 1 ∨ N/p = 2 ∨ N/p = 3 := by have := Nat.div_pos hle hp.pos; omega
  rcases hs with he|he|he
  · rw [he,show (harmonic 1).num.natAbs = 1 by decide +kernel] at hv
    exact hp.not_dvd_one hv
  · rw [he,show (harmonic 2).num.natAbs = 3 by decide +kernel] at hv
    have := Nat.le_of_dvd (by decide : 0 < 3) hv
    omega
  · rw [he,show (harmonic 3).num.natAbs = 11 by decide +kernel] at hv
    have hp11 := ((Nat.dvd_prime (by decide : Nat.Prime 11)).mp hv).resolve_left hp.ne_one
    subst p
    have hl : 33 ≤ N := by omega
    have hu : N ≤ 43 := by omega
    interval_cases N <;> exact hh (by decide +kernel)

lemma factValRec (p n : ℕ) (hp : p.Prime) :
    padicValNat p n.factorial = padicValNat p (n/p).factorial + n/p := by
  have : Fact p.Prime := ⟨hp⟩
  have h := padicValNat_factorial_mul_add (n/p) (Nat.mod_lt n hp.pos)
  rwa [Nat.div_add_mod,padicValNat_factorial_mul] at h

lemma facMono (p n m : ℕ) (hp : p.Prime) (h : n ≤ m) :
    padicValNat p n.factorial ≤ padicValNat p m.factorial := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← padicValNat_dvd_iff_le (Nat.factorial_ne_zero m)]
  exact dvd_trans ((padicValNat_dvd_iff_le (Nat.factorial_ne_zero n)).mpr le_rfl)
    (Nat.factorial_dvd_factorial h)

lemma factorialGap (p a b i : ℕ) (hp : p.Prime) (h₁ : a < i) (h₂ : i ≤ a+b) :
    padicValNat p a.factorial + padicValNat p i ≤ padicValNat p (a+b).factorial := by
  have : Fact p.Prime := ⟨hp⟩
  obtain _|i := i
  · omega
  apply le_trans _ (facMono p (i+1) (a+b) hp h₂)
  rw [Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
  have := facMono p a i hp (by omega)
  omega

set_option maxHeartbeats 1600000 in
lemma fiveTree (N : ℕ) (h : 1 ≤ padicValRat 5 (harmonic N)) :
    N = 4 ∨ N = 20 ∨ N = 24 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hn : 5 ≤ N
    · have ht := ih (N/5) (Nat.div_lt_self (by omega) (by decide))
        (harmonicParent 5 N (by decide) hn (by omega))
      rcases ht with he|he|he
      · have hl : 20 ≤ N := by omega
        have hu : N ≤ 24 := by omega
        interval_cases N <;> first | omega | exact (absurd h (by decide +kernel))
      · have hl : 100 ≤ N := by omega
        have hu : N ≤ 104 := by omega
        interval_cases N <;> exact (absurd h (by decide +kernel))
      · have hl : 120 ≤ N := by omega
        have hu : N ≤ 124 := by omega
        interval_cases N <;> exact (absurd h (by decide +kernel))
    · interval_cases N <;> first | omega | exact (absurd h (by decide +kernel))

set_option maxHeartbeats 1600000 in
lemma fiveBound (N : ℕ) (hn : 5 ≤ N) : padicValRat 5 (harmonic N - 1) ≤ 1 := by
  by_contra h
  have ht := fiveTree _ (vHarmParent 5 N (by decide) hn (by omega))
  rcases ht with he|he|he
  · have hl : 20 ≤ N := by omega
    have hu : N ≤ 24 := by omega
    interval_cases N <;> exact h (by decide +kernel)
  · have hl : 100 ≤ N := by omega
    have hu : N ≤ 104 := by omega
    interval_cases N <;> exact h (by decide +kernel)
  · have hl : 120 ≤ N := by omega
    have hu : N ≤ 124 := by omega
    interval_cases N <;> exact h (by decide +kernel)

lemma slopeBound (N p : ℕ) (hN : 2 ≤ N) (hp : p.Prime) (hle : p ≤ N) :
    let r : ℤ := padicValNat p N.factorial
    let w := min (2+om p N) (padicValRat p (harmonic N - 1))
    r+w ≤ r+↑(N/p)-1 ∧ (2 < p → r+w ≤ 2*↑(N/p)-1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hq := Nat.div_pos hle hp.pos
  have hw : om p N ≤ 1 := by unfold om; split <;> decide
  have hh := sub_one_mul_padicValNat_factorial_lt_of_ne_zero (p:=p) hq.ne'
  have hn := factValRec p N hp
  have hp2 := hp.two_le
  have hb := padicValNat_factorial_lt_of_ne_zero p hq.ne'
  dsimp only
  by_cases he : p = 2
  · subst p; have := twoNotHigh N hN; omega
  by_cases he3 : p = 3
  · subst p
    by_cases heq : N/3 = 1
    · have h : padicValRat 3 (harmonic N - 1) < 0 := by
        by_contra! h'
        have hk := vHarmParent 3 N hp hle h'
        rw [heq] at hk
        exact absurd hk (by decide +kernel)
      omega
    have := threeBound N hle
    omega
  have hp5 : 5 ≤ p := by
    have : p ≠ 4 := fun ha => by subst p; exact absurd hp (by decide)
    omega
  by_cases hq' : N/p ≤ 3
  · have := smallQuotient p N hp hp5 hle hq'
    omega
  have hm := Nat.mul_le_mul_right (padicValNat p (N/p).factorial)
    (show 4 ≤ p - 1 by omega)
  omega

lemma aVal (p N j : ℕ) (hp : p.Prime) :
    padicValRat p (coeff j (A N)) =
      (padicValNat p (N*j).factorial : ℤ) - ↑N * ↑(padicValNat p j.factorial) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [A,coeff_mk,padicValRat.div (by positivity) (by positivity),
    padicValRat.pow,padicValRat.of_nat,padicValRat.of_nat]

lemma aRec (p N j : ℕ) (hp : p.Prime) :
    let q := (N*(j%p))/p
    let b := j/p
    padicValRat p (coeff j (A N)) = padicValRat p (coeff b (A N)) +
      (q : ℤ) + (padicValNat p (N*b+q).factorial - (padicValNat p (N*b).factorial : ℤ)) := by
  have hm : (N*j)/p = N*(j/p)+(N*(j%p))/p := by
    rw [← Nat.mul_add_div hp.pos,show p*(N*(j/p))+N*(j%p) = N*j by
      rw [mul_left_comm p,← mul_add,Nat.div_add_mod]]
  dsimp only
  rw [aVal p N j hp,aVal p N (j/p) hp,factValRec p (N*j) hp,factValRec p j hp,hm]
  push_cast
  ring

lemma aValMin (p N j : ℕ) (hp : p.Prime) (hj : 0 < j) :
    (padicValNat p N.factorial : ℤ) ≤ padicValRat p (coeff j (A N)) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hl : j < p
    · have hn : ¬p ∣ j.factorial := mt hp.dvd_factorial.mp hl.not_ge
      rw [aVal p N j hp,padicValNat.eq_zero_of_not_dvd hn]
      have := facMono p N (N*j) hp (Nat.le_mul_of_pos_right N hj)
      omega
    · have hv := ih _ (Nat.div_lt_self hj hp.one_lt) (Nat.div_pos (by omega) hp.pos)
      have := facMono p (N*(j/p)) (N*(j/p)+N*(j%p)/p) hp (Nat.le_add_right _ _)
      rw [aRec p N j hp]
      have hz := Int.natCast_nonneg (N*(j%p)/p)
      omega

lemma carryThreshold (p N j : ℕ) (hp : p.Prime) (hN : 2 ≤ N) (hj : 2 ≤ j)
    (ha : j%p ≠ 0) :
    let q := N*(j%p)/p
    let b := j/p
    let t := padicValRat p (Om N * (N.factorial : ℚ))
    t ≤ padicValRat p (coeff b (A N)) + q ∧
    (0 < q → t ≤ padicValRat p (coeff b (A N)) + q - 1) := by
  let q := N*(j%p)/p
  have hq : 0 ≤ (q : ℤ) := Int.natCast_nonneg _
  have hi := vA N p (j/p)
  dsimp only
  rw [vpGoal N p hp,padicValRat.of_nat]
  split
  next hle =>
    have hs := slopeBound N p hN hp hle
    have he : (padicValNat p N.factorial : ℤ) +
        min (2+om p N) (padicValRat p (harmonic N-1)) ≤
        padicValRat p (coeff (j/p) (A N)) + (q : ℤ) - 1 := by
      by_cases hb : j/p = 0
      · have hl : j < p := (Nat.div_eq_zero_iff_lt hp.pos).mp hb
        have h2 : 2*(N/p) ≤ q := by
          apply (Nat.le_div_iff_mul_le hp.pos).mpr
          rw [Nat.mod_eq_of_lt hl,mul_assoc]
          nlinarith [Nat.div_mul_le_self N p]
        have h := hs.2 (by omega)
        omega
      · have h1 := aValMin p N (j/p) hp (Nat.pos_of_ne_zero hb)
        have h2 : N/p ≤ q := Nat.div_le_div_right (Nat.le_mul_of_pos_right N (Nat.pos_of_ne_zero ha))
        have h := hs.1
        omega
    exact ⟨le_trans he (by omega),fun _ => he⟩
  next hlt =>
    rw [padicValNat.eq_zero_of_not_dvd (mt hp.dvd_factorial.mp hlt)]
    change _ ≤ _ + (q : ℤ) ∧ (0 < q → _)
    constructor
    · omega
    · intro h
      have := Int.natCast_pos.mpr h
      omega

lemma liftCarry (p N j : ℕ) (hp : p.Prime) (hN : 2 ≤ N) (hj : 2 ≤ j)
    (ha : j%p ≠ 0) :
    let t := padicValRat p (Om N * (N.factorial : ℚ))
    let h := fun m : ℕ => harmonic (N*m) - harmonic m
    let e := coeff j (A N) * (h j - h (j/p) / p)
    e ≠ 0 → t ≤ padicValRat p e := by
  have : Fact p.Prime := ⟨hp⟩
  intro t h e
  let q := N*(j%p)/p
  let b := j/p
  let a := coeff j (A N)
  have ht := carryThreshold p N j hp hN hj ha
  have hv : padicValRat p a = padicValRat p (coeff b (A N)) +
      (q : ℤ) + (padicValNat p (N*b+q).factorial - (padicValNat p (N*b).factorial : ℤ)) :=
    aRec p N j hp
  have hmin : t ≤ padicValRat p a := by
    have hf := facMono p (N*b) (N*b+q) hp (Nat.le_add_right _ _)
    have hk : t ≤ padicValRat p (coeff b (A N)) + q := ht.1
    omega
  have hm : N*j/p = N*b+q := by
    dsimp only [q,b]
    rw [← Nat.mul_add_div hp.pos,show p*(N*(j/p))+N*(j%p) = N*j by
      rw [mul_left_comm p,← mul_add,Nat.div_add_mod]]
  let d := (harmonic (N*j) - harmonic (N*j/p)/p) - (harmonic j - harmonic (j/p)/p)
  have hd : 0 ≤ padicValRat p d := vsub (vRemainder p _ hp) (vRemainder p _ hp)
  have he : e = a*d + ∑ i ∈ Finset.Icc (N*b+1) (N*b+q), a * (1 / (i : ℚ) / p) := by
    rw [← Finset.mul_sum,← Finset.sum_div,harmDiff _ _ (Nat.le_add_right _ _),← hm]
    dsimp only [a,e,d,h,b]
    ring
  rw [he]
  refine vplus (vtimes (fun _ => hmin) hd) ?_
  apply vsum
  intro i hi hn
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hi
  have hip : 0 < i := by omega
  have hq : 0 < q := by omega
  have h₃ : t ≤ padicValRat p (coeff b (A N)) + q - 1 := ht.2 hq
  have hgap := factorialGap p (N*b) q i hp h₁ h₂
  have hpp := hp.pos
  rw [padicValRat.mul (mul_ne_zero_iff.mp hn).1 (mul_ne_zero_iff.mp hn).2,
    padicValRat.div (by positivity) (by positivity),one_div,padicValRat.inv,
    padicValRat.of_nat,padicValRat.self hp.one_lt]
  omega

lemma plusMinusDvd (p N : ℕ) (h : p ∣ N-1 ∨ p ∣ N+1) : p ∣ N^2-1 := by
  by_cases hn : 1 ≤ N
  · rw [show N^2-1 = (N-1)*(N+1) by
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
      rw [hk, Nat.add_sub_cancel_left]
      exact Nat.sub_eq_of_eq_add (by ring)]
    exact h.elim (fun hh => dvd_mul_of_dvd_left hh _) (fun hh => dvd_mul_of_dvd_right hh _)
  · have : N = 0 := by omega
    simp [this]

lemma leadingBound (p N : ℕ) (hp : p.Prime) (hN : 2 ≤ N) (ho : 2 < p) :
    (if p ≤ N then min (2+om p N) (padicValRat p (harmonic N-1)) else 0) ≤
      padicValRat p (((N : ℚ)^2-1)*harmonic (p-1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : 1 < N^2 := by nlinarith
  have hs : (N : ℚ)^2-1 = ↑(N^2-1 : ℕ) := by
    rw [Nat.cast_sub hn.le,Nat.cast_pow,Nat.cast_one]
  have hv : ((N^2-1 : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (by omega : N^2-1 ≠ 0)
  rw [hs,padicValRat.mul hv (harmonic_pos (by omega)).ne',padicValRat.of_nat]
  by_cases h3 : p = 3
  · subst p
    have he : padicValRat 3 (harmonic (3-1)) = 1 := by decide +kernel
    split
    next h =>
      have := threeBound N h
      omega
    · omega
  have h5 : 5 ≤ p := by
    have : p ≠ 4 := fun h => by rw [h] at hp; exact absurd hp (by decide)
    omega
  have h := harmonicSquare p hp h5
  split
  · unfold om
    split
    next hh =>
      rcases hh with h₁|h₁
      · have := h₁.2
        omega
      · have hv : 1 ≤ padicValNat p (N^2-1) :=
          (padicValNat_dvd_iff_le (by omega : N^2-1 ≠ 0)).mp
            (by simpa using plusMinusDvd p N h₁)
        omega
    · omega
  · omega

lemma multipleBound (p N b : ℕ) (hp : p.Prime) (hN : 2 ≤ N) :
    let w := if p ≤ N then min (2+om p N) (padicValRat p (harmonic N-1)) else 0
    let u := harmonic (N*(b*p)) - harmonic (b*p) - (harmonic (N*b) - harmonic b) / p
    u ≠ 0 → w ≤ padicValRat p u := by
  have : Fact p.Prime := ⟨hp⟩
  intro w u
  by_cases h : p = 2
  · have hw : w ≤ 0 := by dsimp only [w]; rw [h,if_pos hN]; have := twoNotHigh N hN; omega
    have hv := vsub (vRemainder p (N*(b*p)) hp) (vRemainder p (b*p) hp)
    rw [← mul_assoc, Nat.mul_div_cancel _ hp.pos,Nat.mul_div_cancel _ hp.pos] at hv
    intro _
    apply hw.trans
    rw [show u = harmonic (N*b*p) - harmonic (N*b)/p - (harmonic (b*p) - harmonic b/p) by
      unfold u; rw [← mul_assoc]; ring]
    exact hv
  have ho : 2 < p := by have := hp.two_le; omega
  have hw : w ≤ 3 := by
    have : om p N ≤ 1 := by unfold om; split <;> decide
    dsimp only [w]; split <;> omega
  have he := vsep (harmonicApprox p (N*b) hp ho) (harmonicApprox p b hp ho)
  let y := ((N : ℚ)^2-1)*harmonic (p-1)*(b : ℚ)^2
  have hy : y ≠ 0 → w ≤ padicValRat p y := by
    apply vtimes (fun _ => leadingBound p N hp hN ho)
    rw [padicValRat.pow,padicValRat.of_nat]
    positivity
  let x := (harmonic (N*b*p) - harmonic (N*b)/p - (↑(N*b : ℕ) : ℚ)^2 * harmonic (p-1)) -
    (harmonic (b*p) - harmonic b/p - (b : ℚ)^2 * harmonic (p-1))
  have hx : x ≠ 0 → w ≤ padicValRat p x := fun h => hw.trans (le_trans (by split <;> decide) (he h))
  have huu : u = x+y := by
    dsimp only [u,x,y]
    rw [← mul_assoc,Nat.cast_mul]
    ring
  rw [huu]
  exact vplus hx hy

lemma allDigits (N p : ℕ) (hN : 2 ≤ N) (hp : p.Prime) (j : ℕ) :
    let h := fun m : ℕ => harmonic (N*m) - harmonic m
    let e := coeff j (A N) * (h j - h (j/p) / p)
    e ≠ 0 → padicValRat p (Om N * (N.factorial : ℚ)) ≤ padicValRat p e := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hj : 2 ≤ j
  · by_cases ha : j%p = 0
    · obtain ⟨b,rfl⟩ := Nat.dvd_of_mod_eq_zero ha
      rw [mul_comm p b, Nat.mul_div_cancel _ hp.pos, vpGoal N p hp, padicValRat.of_nat]
      have hb := aValMin p N (b*p) hp (by rw [mul_comm]; omega)
      exact vmul (fun _ => hb) (multipleBound p N b hp hN)
    exact liftCarry p N j hp hN hj ha
  rw [vpGoal N p hp]
  interval_cases j
  · simp
  · simp only [Nat.div_eq_of_lt hp.one_lt,mul_one,mul_zero,harmonic_zero,show harmonic 1 = 1 by norm_num [harmonic],sub_zero,
        zero_div,A,coeff_mk, Nat.factorial_one,Nat.cast_one,one_pow,div_one]
    intro hz
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hz
    rw [padicValRat.mul ha hb]
    split
    · omega
    next h =>
      have h0 := firstIntegral N p hp hN
      rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd
          (mt hp.dvd_factorial.mp h)] at h0
      omega

-- Combine the unconditional digit estimate and the two sparse obstructions.

lemma attainable (N : ℕ) (hN : 2 ≤ N) :
    ∃ t : ℕ, 0 < t ∧ (t : ℚ) = Om N * (N.factorial : ℚ) ∧ IntegralAt N t := by
  obtain ⟨t,ht,hval⟩ := goalNat N hN
  refine ⟨t,ht,hval,?_⟩
  rw [criterion N t ht]
  intro p hp m
  rw [hval]
  let u := fun j : ℕ => ((N*j).factorial : ℚ)/(j.factorial : ℚ)^N
  let h := fun j : ℕ => harmonic (N*j) - harmonic j
  have ha (j : ℕ) : coeff j (A N) = u j := by rw [A,coeff_mk]
  have hb (j : ℕ) : coeff j (B N) = u j * h j := by
    rw [B,coeff_mk,harmDiff j _ (by nlinarith)]
  obtain ⟨g,hag,hg,hg'⟩ := makeRatio N p hp
  apply digitBound p hp u h g _ _ hag hg hg' _ (A N) (B N) ha hb m
  · intro j
    rw [← ha]
    exact vA N p j
  · intro j
    rw [← ha]
    exact allDigits N p hN hp j

-- The only way the degree-p test can miss the required upper bound
-- is if both H_N - 1 and (N^2 - 1) H_(p-1) vanish modulo p^4.
lemma sparseBound (h₁ : ∀ p N : ℕ, p.Prime → 7 ≤ p → p ≤ N → Even N →
    padicValRat p (harmonic (p-1)) = 2 → p^2 ∣ N^2-1 →
    padicValRat p (harmonic N - 1) ≤ 3)
    (h₂ : ∀ p N : ℕ, p.Prime → 7 ≤ p → p ≤ N → Even N →
    3 ≤ padicValRat p (harmonic (p-1)) →
    (p ∣ N^2-1 ∨ 4 ≤ padicValRat p (harmonic (p-1))) →
    padicValRat p (harmonic N - 1) ≤ 3) :
    ∀ N p : ℕ, 2 ≤ N → Even N → p.Prime → 2 < p → p ≤ N →
      om p N = 1 → 4 ≤ padicValRat p (harmonic N - 1) →
      padicValRat p (harmonic (N*p) - harmonic p - (harmonic N - 1) / p) ≤ 3 := by
  intro N p hN he hp ho hle _ hh
  have : Fact p.Prime := ⟨hp⟩
  have hl : 7 ≤ p := by
    by_contra h
    have hs : p = 3 ∨ p = 5 := by
      interval_cases p <;> first | omega | exact absurd hp (by decide)
    rcases hs with hp3|hp5
    · subst p; have := threeBound N hle; omega
    · subst p; have := fiveBound N hle; omega
  have hn : 1 < N^2 := by nlinarith
  have hs : (N : ℚ)^2-1 = ↑(N^2-1 : ℕ) := by
    rw [Nat.cast_sub hn.le,Nat.cast_pow,Nat.cast_one]
  have hv : ((N^2-1 : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (by omega : N^2-1 ≠ 0)
  have hy := (harmonic_pos (by omega : p-1 ≠ 0)).ne'
  let x := ((N : ℚ)^2-1)*harmonic (p-1)
  have hx : x ≠ 0 := mul_ne_zero (hs ▸ hv) hy
  have hxv : padicValRat p x < 4 := by
    dsimp only [x]
    rw [hs,padicValRat.mul hv hy,padicValRat.of_nat]
    have hW := harmonicSquare p hp (by omega)
    by_contra h
    by_cases hw : 3 ≤ padicValRat p (harmonic (p-1))
    · have h3 : p ∣ N^2-1 ∨ 4 ≤ padicValRat p (harmonic (p-1)) := by
        by_cases hd : p ∣ N^2-1
        · exact Or.inl hd
        rw [padicValNat.eq_zero_of_not_dvd hd] at h
        exact Or.inr (by omega)
      have := h₂ p N hp hl hle he hw h3
      omega
    · have hd : p^2 ∣ N^2-1 := (padicValNat_dvd_iff_le (by omega : N^2-1 ≠ 0)).mpr (by omega)
      have := h₁ p N hp hl hle he (by omega) hd
      omega
  let u := harmonic (N*p) - harmonic p - (harmonic N - 1) / p
  have hu : u-x ≠ 0 → 4 ≤ padicValRat p (u-x) := by
    have ht := unitApprox p N hp ho
    rw [if_pos hl] at ht
    exact ht
  have hu' := (vsmaller (p:=p) hx (y:=u-x) (fun h => hxv.trans_le (hu h))).2
  rw [add_sub_cancel] at hu'
  exact hu'.le.trans (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a007757.main := by
  intro h₁ h₂ n hn
  have hN : 2 ≤ 2*n := by omega
  obtain ⟨t,ht,hval,hi⟩ := attainable (2*n) hN
  exact maxFromCap (sparseBound h₁ h₂) (2*n) t hN (even_two_mul n) ht hval hi

end OMA.R_oeis_a007757_R1
