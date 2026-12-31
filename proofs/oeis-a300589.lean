import OMAStatements.S_oeis_a300589
import Mathlib.Tactic.FieldSimp
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Credit: @HBreitkreutz
-- Credit: @matteson (shorter proof #140415)
-- Credit: @StarrySky123123 (Euler derivative and coefficient simplification)
-- Source: https://oeis.org/A300617 (Paul D. Hanna)
-- Source: https://oeis.org/A300589 (Paul D. Hanna)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/38473 (truncation)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/377156 (A300617)
namespace OMA.A300589Proof

open OMA.S_oeis_a300589 (truncation expCoeff)
open PowerSeries

noncomputable def expMultiple (g : PowerSeries ℚ) (n : ℕ) : PowerSeries ℚ :=
  subst (C (n : ℚ) * g) (PowerSeries.exp ℚ)

variable {R : Type*} [CommRing R]

/-- The Euler derivative multiplies the coefficient in degree n by n. -/
noncomputable def D (f : R⟦X⟧) : R⟦X⟧ :=
  X * derivative R f

lemma cd (f : R⟦X⟧) (n : ℕ) :
    coeff n (D f) = (n : R) * coeff n f := by
  cases n <;> simp [D, coeff_succ_X_mul, coeff_derivative, mul_comm]

lemma dm (f g : R⟦X⟧) :
    D (f * g) = D f * g + f * D g := by
  simp only [D, Derivation.leibniz, smul_eq_mul]
  ring

lemma ez (g : ℚ⟦X⟧) (hg : constantCoeff g = 0) (n : ℕ) :
    coeff 0 (expMultiple g n) = 1 := by
  have ht : constantCoeff (C (n : ℚ) * g) = 0 := by simp [hg]
  unfold expMultiple
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero ht), finsum_eq_single _ 0]
  · simp
  · intro d hd
    simp [coeff_zero_eq_constantCoeff_apply, map_pow, hg, hd]

lemma de (g : ℚ⟦X⟧) (hg : constantCoeff g = 0) (n : ℕ) :
    D (expMultiple g n) = C (n : ℚ) * (D g * expMultiple g n) := by
  have hs : HasSubst (C (n : ℚ) * g) := HasSubst.of_constantCoeff_zero' (by simp [hg])
  unfold D expMultiple
  rw [derivative_subst hs, derivative_exp, Derivation.leibniz, derivative_C]
  simp only [smul_eq_mul, mul_zero, add_zero]
  ring

/-- Formal integration by parts at a fixed positive degree. -/
lemma parts (f e q : ℚ⟦X⟧) (n : ℕ)
    (he : D e = C (n : ℚ) * (q * e)) :
    coeff n (D f * e) = (n : ℚ) * coeff n (f * (1 - q) * e) := by
  have h := cd (f * e) n
  rw [dm, map_add, he,
    mul_left_comm f (C _), ← mul_assoc f,
    coeff_C_mul] at h
  rw [show f * (1 - q) * e = f * e - f * q * e by ring, map_sub]
  linear_combination h

/-- Over any domain, arbitrary weights with nonzero constant terms suffice.
The lowest nonzero coefficient cannot disappear in the corresponding product. -/
lemma diagonal_vanish [IsDomain R] (f : R⟦X⟧) (e : ℕ → R⟦X⟧)
    (he : ∀ n, coeff 0 (e n) ≠ 0) (hf : ∀ n, coeff n (f * e n) = 0) :
    f = 0 := by
  by_contra h
  let n := f.order.toNat
  have hz : (e n).order = ↑(0 : ℕ) :=
    order_eq_nat.mpr ⟨he n, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have ht : (f * e n).order = ↑n := by
    rw [order_mul, hz, Nat.cast_zero, add_zero]
    exact (ENat.natCast_toNat_eq_self.mpr (order_eq_top.not.mpr h)).symm
  exact (order_eq_nat.mp ht).1 (hf n)

/-- The defining expMultiple identities force the second differential equation,
given the first one. -/
lemma flow (g v : ℚ⟦X⟧) (hg : constantCoeff g = 0)
    (hx : (1 - D g) * v = X)
    (hsource : ∀ n : ℕ, 0 < n → coeff n (expMultiple g n) =
      (n : ℚ) ^ 2 * coeff (n - 1) (expMultiple g n)) :
    D v = (1 - D g) * g := by
  apply sub_eq_zero.mp
  apply diagonal_vanish _ (expMultiple g) (fun n => by rw [ez g hg]; exact one_ne_zero)
  rintro (_|k)
  · simp [D,hg]
  · have he := de g hg (k+1)
    have hv := parts v _ _ _ he
    have hd := cd (expMultiple g (k+1)) (k+1)
    rw [he,coeff_C_mul] at hd
    have hn : ((k+1:ℕ):ℚ) ≠ 0 := by positivity
    rw [mul_comm v,hx,coeff_succ_X_mul] at hv
    rw [sub_mul,map_sub,sub_eq_zero,mul_comm (1-D g) g]
    apply mul_left_cancel₀ hn
    rw [← parts g _ _ _ he,mul_left_cancel₀ hn hd,hv,hsource _ (by omega),Nat.add_sub_cancel]
    ring

abbrev Z : Subring ℚ := (Int.castRingHom ℚ).range

lemma prodZ (f h : ℚ⟦X⟧)
    (hf : ∀ i, coeff i f ∈ Z) (hh : ∀ j, coeff j h ∈ Z) (n : ℕ) :
    coeff n (f * h) ∈ Z := by
  rw [coeff_mul]
  exact Z.sum_mem fun ⟨i, j⟩ _ => Z.mul_mem (hf i) (hh j)

lemma lower (f h : ℚ⟦X⟧) (n : ℕ)
    (f0 : coeff 0 f = 0) (h0 : coeff 0 h = 0)
    (hf : ∀ i < n, coeff i f ∈ Z) (hh : ∀ j < n, coeff j h ∈ Z) :
    coeff n (f * h) ∈ Z := by
  rw [coeff_mul]
  apply Z.sum_mem
  rintro ⟨i, j⟩ hij
  have hsum : i + j = n := by simpa using hij
  change coeff i f * coeff j h ∈ Z
  by_cases hi : i = 0
  · simp [hi, f0]
  by_cases hj : j = 0
  · simp [hj, h0]
  exact Z.mul_mem (hf _ (by omega)) (hh _ (by omega))

lemma whole (g v : ℚ⟦X⟧) (hg : constantCoeff g = 0)
    (hx : (1 - D g) * v = X) (hv : D v = (1 - D g) * g) :
    ∀ n, coeff n v ∈ Z ∧ coeff n g ∈ Z := by
  have hg0 : coeff 0 g = 0 := by simpa using hg
  have h0 := congrArg constantCoeff hx
  have hv0 : coeff 0 v = 0 := by simpa [D, coeff_zero_eq_constantCoeff] using h0
  have hq0 : coeff 0 (D g) = 0 := by simp [cd]
  have vr : v = X + D g * v := by linear_combination hx
  have gr : g = D v + D g * g := by linear_combination -hv
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have dq : ∀ j < n, coeff j (D g) ∈ Z := by
      intro j hj
      rw [cd]
      exact Z.mul_mem (natCast_mem Z j) (ih j hj).2
    have vi : coeff n v ∈ Z := by
      rw [congrArg (coeff n) vr, map_add]
      exact Z.add_mem (by simp [coeff_X];split <;> simp) (lower _ _ n hq0 hv0 dq fun j hj => (ih j hj).1)
    refine ⟨vi, ?_⟩
    rw [congrArg (coeff n) gr, map_add, cd]
    exact Z.add_mem (Z.mul_mem (natCast_mem Z n) vi)
      (lower _ _ n hq0 hg0 dq fun j hj => (ih j hj).2)

/-- For every rational series satisfying the OEIS expMultiple identity,
each positive-degree coefficient is an integral multiple of its triangular number. -/
theorem source_integrality (g : PowerSeries ℚ) (hg : constantCoeff g = 0)
    (hs : ∀ n : ℕ, 0 < n → coeff n (expMultiple g n) =
      (n : ℚ) ^ 2 * coeff (n - 1) (expMultiple g n)) :
    ∀ n : ℕ, 0 < n → ∃ b : ℤ, coeff n g / ((n : ℚ) * (n+1) / 2) = (b : ℚ) := by
  let v := X * (1-D g)⁻¹
  have hx : (1-D g)*v = X := by
    unfold v
    rw [mul_left_comm, PowerSeries.mul_inv_cancel _ (by simp [D]),mul_one]
  have hv := flow g v hg hx hs
  have z := whole g v hg hx hv
  intro n hn
  have z₁ := fun j => (z j).1
  have z₂ := fun j => (z j).2
  -- The two Euler derivatives have the same coefficients, shifted by one.
  have e := congrArg (coeff n) (show D (g*g+v+v) = g+g by
    have add (a b : ℚ⟦X⟧) : D (a+b) = D a + D b := by simp [D,mul_add]
    rw [add,add,dm,hv];ring)
  have d := congrArg (coeff (n+1)) (show D (v*v) = X*(g+g) by
    rw [dm,hv,← hx];ring)
  rw [cd,map_add (coeff n) g g] at e
  rw [cd,coeff_succ_X_mul,map_add] at d
  push_cast at d
  obtain ⟨b,hb⟩ := Z.sub_mem (Z.add_mem (Z.add_mem (prodZ g g z₂ z₂ n) (z₁ n)) (z₁ n))
    (prodZ v v z₁ z₁ (n+1))
  change (b : ℚ) = coeff n (g*g) + coeff n v + coeff n v - coeff (n+1) (v*v) at hb
  rw [← map_add,← map_add] at hb
  refine ⟨b,(div_eq_iff (by positivity : (n : ℚ) * (n+1) / 2 ≠ 0)).mpr ?_⟩
  rw [hb]
  linear_combination (n/2:ℚ)*d - ((n:ℚ)+1)/2*e

noncomputable def series : ℚ⟦X⟧ :=
  mk fun k => (truncation k).coeff k

lemma unchanged (n j : ℕ) (hj : j ≠ n + 1) :
    (truncation (n + 1)).coeff j = (truncation n).coeff j := by
  simp [truncation, Polynomial.coeff_monomial, Ne.symm hj]

lemma above_degree (n j : ℕ) (hj : n < j) : (truncation n).coeff j = 0 := by
  induction n with
  | zero => simp [truncation]
  | succ n ih =>
    rw [unchanged _ _ (by omega)]
    exact ih (by omega)

lemma agrees (j n : ℕ) (hj : j ≤ n) :
    coeff j series = coeff j (truncation n : ℚ⟦X⟧) := by
  induction n, hj using Nat.le_induction with
  | base => simp [series]
  | succ n hj ih => rw [ih, Polynomial.coeff_coe, Polynomial.coeff_coe, unchanged _ _ (by omega)]

lemma series_zero : constantCoeff series = 0 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp [series, truncation]

variable {f g : ℚ⟦X⟧}

/-- Comparing a single exponential coefficient takes no explicit factorial expansion.
The terms in the sum depend only on lower degrees of f. -/
lemma exp_row (hf : constantCoeff f = 0) (j k : ℕ) :
    (k : ℚ) * coeff k (expMultiple f j) =
      (j : ℚ) *
        ((∑ i ∈ Finset.range k,
          (i : ℚ) * coeff i f * coeff (k-i) (expMultiple f j)) +
          (k : ℚ) * coeff k f) := by
  rw [← cd, de f hf, coeff_C_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i m => coeff i (D f) * coeff m (expMultiple f j)),
    Finset.sum_range_succ]
  simp only [cd, Nat.sub_self, ez f hf, mul_one]

lemma exp_difference (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (j k : ℕ) (h : ∀ i < k, coeff i f = coeff i g) :
    coeff k (expMultiple f j) - coeff k (expMultiple g j) =
      (j : ℚ) * (coeff k f - coeff k g) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      rw [ez f hf, ez g hg, coeff_zero_eq_constantCoeff, hf, hg]
      ring
    have he (i : ℕ) (hi : i < k) :
        coeff i (expMultiple f j) = coeff i (expMultiple g j) := by
      apply sub_eq_zero.mp
      rw [ih i hi (fun a ha => h a (by omega)), h i hi, sub_self, mul_zero]
    have sums :
        (∑ i ∈ Finset.range k,
          (i : ℚ) * coeff i f * coeff (k-i) (expMultiple f j)) =
        ∑ i ∈ Finset.range k,
          (i : ℚ) * coeff i g * coeff (k-i) (expMultiple g j) := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hi0 : i = 0
      · simp [hi0]
      rw [h i (Finset.mem_range.mp hi), he (k-i) (by omega)]
    have h₁ := exp_row hf j k
    rw [sums] at h₁
    apply mul_left_cancel₀ (show (k : ℚ) ≠ 0 by exact_mod_cast hk)
    linear_combination h₁ - exp_row hg j k

/-- The formal exponential is a finite coefficient sum in each degree. -/
lemma exponential_coeff (a : ℚ⟦X⟧) (ha : constantCoeff a = 0) (n k : ℕ) :
    coeff k (expMultiple a n) =
      ∑ i ∈ Finset.range (k + 1), (n : ℚ) ^ i / (i.factorial : ℚ) * coeff k (a ^ i) := by
  let t := C (n : ℚ) * a
  have ht : constantCoeff t = 0 := by simp [t, ha]
  have hs : HasSubst t := HasSubst.of_constantCoeff_zero ht
  change coeff k (subst t (PowerSeries.exp ℚ)) = _
  rw [coeff_subst' hs, finsum_eq_sum_of_support_subset _ (s := Finset.range (k + 1)) ?_]
  · apply Finset.sum_congr rfl
    intro i _
    dsimp only [t]
    rw [coeff_exp, mul_pow, ← map_pow, coeff_C_mul]
    simp only [Algebra.algebraMap_self_apply, smul_eq_mul]
    ring
  · intro i hi
    apply Finset.mem_range.mpr
    by_contra! h
    have lt : (k : ℕ∞) < (i : ℕ∞) := by exact_mod_cast (show k < i by omega)
    have hz : coeff k (t ^ i) = 0 :=
      coeff_of_lt_order k (lt.trans_le (le_order_pow_of_constantCoeff_eq_zero i ht))
    exact hi (by simp [hz])

lemma exp_poly (p : Polynomial ℚ) (h : constantCoeff (p : ℚ⟦X⟧) = 0)
    (n j : ℕ) : coeff j (expMultiple (p : ℚ⟦X⟧) n) = expCoeff p n j := by
  rw [exponential_coeff _ h]
  simp only [expCoeff, ← Polynomial.coe_pow, Polynomial.coeff_coe]

/-- The first coefficient at which a truncation can differ contributes linearly.
Lower coefficients of the two exponentials coincide, regardless of later terms. -/
lemma defining (n : ℕ) (hn : 0 < n) :
    coeff n (expMultiple series n) = (n : ℚ)^2 * coeff (n-1) (expMultiple series n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let p := truncation k
  have hp : constantCoeff (p : ℚ⟦X⟧) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, ← agrees 0 k (Nat.zero_le k),
      coeff_zero_eq_constantCoeff, series_zero]
  have low := exp_difference series_zero hp (k+1) k (fun i hi => agrees i k hi.le)
  have top := exp_difference series_zero hp (k+1) (k+1)
    (fun i hi => agrees i k (by omega))
  rw [agrees k k le_rfl, sub_self, mul_zero, sub_eq_zero, exp_poly p hp] at low
  rw [exp_poly p hp, Polynomial.coeff_coe,
    show p.coeff (k+1) = 0 from above_degree k _ (by omega), sub_zero] at top
  have hc : coeff (k+1) series =
      (((k+1 : ℕ) : ℚ)^2 * expCoeff p (k+1) k - expCoeff p (k+1) (k+1)) /
        ((k+1 : ℕ) : ℚ) := by
    simp [p, series, truncation, above_degree k (k+1) (Nat.lt_succ_self k)]
  rw [eq_div_iff (by positivity : ((k+1 : ℕ) : ℚ) ≠ 0)] at hc
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, low]
  linear_combination top + hc

end OMA.A300589Proof

open OMA.A300589Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a300589.main := by
  intro n hn
  simpa only [series, PowerSeries.coeff_mk] using
    source_integrality series series_zero defining n hn
