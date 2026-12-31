import OMAStatements.S_oeis_a397591

/- The derivative normalization and the Catalan candidate follow the proof of
   Linear Exponents and the Parity of OEIS A397591 in trureturing.
   https://github.com/the-omega-institute/trureturing/blob/687878cf845802aba2692eeb304cb960d1306431/D5/S1/Recurrence/LinearRows/LinearExponentDyadicSupport.lean
   Here the Euler derivative keeps the normalization in a single degree, and
   uniqueness is applied directly to the reduction of the given integer series. -/

-- Source: https://oeis.org/A397591
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/515b0d1a03f00bf578cb30b077893210844a2697/proofs/oeis-a397591.lean
-- See also Lien-Hung Su, Parity and Asymptotic Laws for Implicit and
-- Reflected Integer Sequences, https://doi.org/10.5281/zenodo.23760779

namespace Proof_S_oeis_a397591

open PowerSeries
open scoped BigOperators

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]

private def geom (e : ℕ) : PowerSeries R := mk fun i => (e : R) ^ i

private theorem geom_const (e : ℕ) : constantCoeff (geom (R := R) e) = 1 := by
  simp [geom]

private theorem geom_mul (e : ℕ) : (1 - C (e : R) * X) * geom e = 1 := by
  ext i
  cases i with
  | zero => simp [geom]
  | succ i =>
    rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_succ_X_mul]
    simp [geom, pow_succ, mul_comm]

private theorem geom_deriv (e : ℕ) :
    derivative R (geom e) = C (e : R) * (geom e) ^ 2 := by
  have h := congrArg (derivative R) (geom_mul (R := R) e)
  simp only [Derivation.map_sub, Derivation.leibniz, derivative_one, derivative_C,
    derivative_X, smul_eq_mul, mul_zero, mul_one, zero_sub] at h
  linear_combination
    geom (R := R) e * h - derivative R (geom e) * geom_mul (R := R) e

private def euler (F : PowerSeries R) : PowerSeries R := X * derivative R F

private theorem coeff_euler (n : ℕ) (F : PowerSeries R) :
    coeff n (euler F) = (n : R) * coeff n F := by
  cases n with
  | zero => simp [euler]
  | succ n => rw [euler, coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

private def factor (F G : PowerSeries R) : PowerSeries R :=
  F - euler F - X * (F * G)

private def row (F : PowerSeries R) (n : ℕ) : R :=
  coeff n (F ^ (n + 1) * geom (n + 1))

private def residual (F : PowerSeries R) (n : ℕ) : R :=
  coeff n ((F ^ n * geom (n + 1)) * factor F (geom (n + 1)))

-- The integer row is divisible by its exponent before reduction modulo two.
private theorem row_eq (F : PowerSeries R) (n : ℕ) :
    row F n = ((n : R) + 1) * residual F n := by
  let G : PowerSeries R := geom (n + 1)
  have hderiv : euler (F ^ (n + 1) * G) =
      C ((n : R) + 1) * ((F ^ n * G) * (euler F + X * (F * G))) := by
    simp only [G, euler, Derivation.leibniz, derivative_pow, geom_deriv,
      Nat.add_sub_cancel, smul_eq_mul, Nat.cast_add, Nat.cast_one, map_add, map_one,
      map_natCast]
    rw [pow_succ]
    ring
  have hr := congrArg (coeff n) hderiv
  rw [coeff_euler, coeff_C_mul] at hr
  have hn : residual F n = row F n -
      coeff n ((F ^ n * G) * (euler F + X * (F * G))) := by
    rw [residual, row, ← map_sub]
    congr 1
    rw [factor, pow_succ]
    ring
  change (n : R) * row F n = _ at hr
  rw [hn]
  linear_combination -hr

private theorem geom_map (f : R →+* S) (e : ℕ) :
    (geom (R := R) e).map f = geom e := by
  ext n
  simp [geom]

private theorem euler_map (f : R →+* S) (F : PowerSeries R) :
    (euler F).map f = euler (F.map f) := by
  ext n
  simp [coeff_euler]

private theorem residual_map (f : R →+* S) (F : PowerSeries R) (n : ℕ) :
    residual (F.map f) n = f (residual F n) := by
  simp only [residual, factor, ← geom_map f, ← euler_map f, ← map_X f,
    ← map_pow, ← map_mul, ← map_sub, coeff_map]

private abbrev Agree (n : ℕ) (F H : PowerSeries R) := X ^ n ∣ F - H

private theorem agree_iff {n : ℕ} {F H : PowerSeries R} :
    Agree n F H ↔ ∀ k < n, coeff k F = coeff k H := by
  simp [Agree, X_pow_dvd_iff, map_sub, sub_eq_zero]

private theorem leading_mul {n : ℕ} {F : PowerSeries R} (h : X ^ n ∣ F)
    (G : PowerSeries R) : coeff n (F * G) = coeff n F * constantCoeff G := by
  obtain ⟨H, rfl⟩ := h
  rw [mul_assoc, coeff_X_pow_mul', coeff_X_pow_mul']
  simp

-- Before the first changed coefficient, both F-H and its Euler derivative
-- vanish. Factoring the difference of powers once gives the multiplier n
-- at that coefficient. The Euler term cancels this n, leaving 1.
private theorem residual_diff {n : ℕ} {F H : PowerSeries R}
    (h : Agree n F H) (hF : constantCoeff F = 1) (hH : constantCoeff H = 1) :
    residual F n - residual H n = coeff n F - coeff n H := by
  let G : PowerSeries R := geom (n + 1)
  let L := ∑ i ∈ Finset.range n, F ^ i * H ^ (n - 1 - i)
  have he : X ^ n ∣ euler (F - H) := by
    refine X_pow_dvd_iff.mpr fun k hk => ?_
    rw [coeff_euler, X_pow_dvd_iff.mp h k hk, mul_zero]
  have split :
      F ^ n * G * factor F G - H ^ n * G * factor H G =
      (F - H) * (L * G * factor F G + H ^ n * G * (1 - X * G)) -
        euler (F - H) * (H ^ n * G) := by
    have hg : L * (F - H) = F ^ n - H ^ n := geom_sum₂_mul F H n
    unfold factor euler
    rw [Derivation.map_sub]
    linear_combination -(G * (F - X * derivative R F - X * (F * G))) * hg
  rw [residual, residual, ← map_sub, split, map_sub, leading_mul h, leading_mul he,
    coeff_euler]
  simp [L, G, factor, euler, geom_const, hF, hH]
  ring

private theorem residual_unique {F H : PowerSeries R}
    (hF : constantCoeff F = 1) (hH : constantCoeff H = 1)
    (h₁ : ∀ n, 0 < n → residual F n = 0)
    (h₂ : ∀ n, 0 < n → residual H n = 0) : F = H := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [coeff_zero_eq_constantCoeff, hF, hH]
    · exact sub_eq_zero.mp (by simpa [h₁ n hn, h₂ n hn] using (residual_diff (agree_iff.mpr ih) hF hH).symm)

abbrev F₂ := ZMod 2

private local instance : CharP (PowerSeries F₂) 2 :=
  CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (by
    simpa only [map_ofNat, map_zero] using
      congrArg (C (R := F₂)) (show (2 : F₂) = 0 by decide))

private theorem sq_expand (F : PowerSeries F₂) : F ^ 2 = expand 2 (by decide) F := by
  have h := MvPowerSeries.map_frobenius_expand (σ := Unit) (R := F₂) 2 (by decide) (f := F)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at h
  exact h.symm

private theorem sq_even (F : PowerSeries F₂) (n : ℕ) :
    coeff (2 * n) (F ^ 2) = coeff n F := by
  rw [sq_expand, coeff_expand_mul]

private theorem sq_odd (F : PowerSeries F₂) (n : ℕ) :
    coeff (2 * n + 1) (F ^ 2) = 0 := by
  rw [sq_expand, coeff_expand_of_not_dvd]
  omega

private theorem X_sq_even (F : PowerSeries F₂) (n : ℕ) :
    coeff (2 * n) (X * F ^ 2) = 0 := by
  cases n with
  | zero => simp
  | succ n => rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, coeff_succ_X_mul, sq_odd]

-- Construct the characteristic-two Catalan solution directly from its
-- intended support. Squaring doubles degrees, so the equation follows by
-- removing a final factor of two from the index plus one.
def U : PowerSeries F₂ := by
  classical
  exact mk fun n => if ∃ k : ℕ, n + 1 = 2 ^ k then 1 else 0

theorem U_support (n : ℕ) : coeff n U = 1 ↔ ∃ k : ℕ, n + 1 = 2 ^ k := by
  simp [U]

private theorem U_const : constantCoeff U = 1 := by
  simpa using (U_support 0).mpr ⟨0, rfl⟩

private theorem U_eq : U = 1 + X * U ^ 2 := by
  have test : ∀ a b : F₂, a = b ↔ (a = 1 ↔ b = 1) := by decide
  ext n
  cases n with
  | zero => simp [U_const]
  | succ n =>
    rw [map_add, coeff_one, if_neg (by omega : n + 1 ≠ 0), zero_add, coeff_succ_X_mul]
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [sq_even, test, U_support, U_support]
      constructor
      · rintro ⟨_ | k, h⟩
        · simp at h
        · rw [pow_succ] at h
          exact ⟨k, by omega⟩
      · rintro ⟨k, h⟩
        exact ⟨k + 1, by rw [pow_succ, ← h]; omega⟩
    · rw [sq_odd, test, U_support]
      simp only [zero_ne_one, iff_false]
      rintro ⟨_ | k, h⟩
      · simp at h
      · rw [pow_succ] at h
        omega

private def E : PowerSeries F₂ := 1 + X
private def T : PowerSeries F₂ := 1 + X * U
private def B : PowerSeries F₂ := E ^ 2 * U

private theorem BT : B * T = E ^ 2 := by
  dsimp [B, T]
  linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) E ^ 2 * U_eq

private theorem B_const : constantCoeff B = 1 := by
  simp [B, E, U_const]

private theorem B_split : B = E ^ 2 + X * (E * U) ^ 2 := by
  unfold B
  linear_combination E ^ 2 * U_eq

private theorem EU_split : E * U = T ^ 2 + X * (1 + U) ^ 2 := by
  dsimp [E, T]
  simp only [CharTwo.add_sq, one_pow, mul_pow]
  linear_combination (1 + X) * U_eq

private theorem pow_even (F : PowerSeries F₂) (n : ℕ) : F ^ (2 * n) = (F ^ n) ^ 2 := by
  rw [← pow_mul, Nat.mul_comm]

-- The even diagonal reduces to the diagonal at half its degree.
private theorem diagonal (m : ℕ) (hm : 0 < m) : coeff m (B ^ m * T) = 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' m
    · have hT : T = T ^ 2 + X := by
        simp only [T, CharTwo.add_sq, one_pow, mul_pow]
        linear_combination X * U_eq
      rw [pow_even, hT, mul_add, ← mul_pow, mul_comm ((B ^ r) ^ 2) X,
        map_add, sq_even, X_sq_even, add_zero]
      exact ih r (by omega) (by omega)
    · have hp : B ^ (2 * r + 1) * T = (B ^ r * E) ^ 2 := by
        rw [pow_succ, mul_assoc, BT, pow_even, mul_pow]
      rw [hp, sq_odd]

private theorem residual_even (m : ℕ) (hm : 0 < m) : residual B (2 * m) = 0 := by
  have hc : ((2 * m + 1 : ℕ) : F₂) = 1 := by
    simp [Nat.cast_add, Nat.cast_mul, CharTwo.two_eq_zero]
  have hE : E * geom (R := F₂) (2 * m + 1) = 1 := by
    simpa only [E, hc, map_one, one_mul, CharTwo.sub_eq_add] using
      geom_mul (R := F₂) (2 * m + 1)
  have hB : B * geom (R := F₂) (2 * m + 1) = E * U := by
    unfold B
    linear_combination E * U * hE
  have hr : row B (2 * m) = 0 := by
    rw [row, pow_succ, mul_assoc, hB, EU_split]
    have hp : B ^ (2 * m) * (T ^ 2 + X * (1 + U) ^ 2) =
        (B ^ m * T) ^ 2 + X * (B ^ m * (1 + U)) ^ 2 := by
      rw [pow_even]
      ring
    rw [hp, map_add, sq_even, X_sq_even, add_zero, diagonal m hm]
  have h := row_eq B (2 * m)
  rw [← Nat.cast_add_one, hc, one_mul, hr] at h
  exact h.symm

private theorem residual_odd (m : ℕ) : residual B (2 * m + 1) = 0 := by
  have hc : ((2 * m + 1 + 1 : ℕ) : F₂) = 0 := by
    simp [Nat.cast_add, Nat.cast_mul, CharTwo.two_eq_zero, CharTwo.add_self_eq_zero]
  have hg : geom (R := F₂) (2 * m + 1 + 1) = 1 := by
    simpa only [hc, map_zero, zero_mul, sub_zero, one_mul] using
      geom_mul (R := F₂) (2 * m + 1 + 1)
  have hd : derivative F₂ B = (E * U) ^ 2 := by
    rw [B_split, Derivation.map_add, Derivation.leibniz, derivative_pow, derivative_pow]
    simp [smul_eq_mul, CharTwo.two_eq_zero]
  have hf : factor B 1 = E ^ 2 + X * B := by
    rw [factor, euler, hd, mul_one, CharTwo.sub_eq_add, CharTwo.sub_eq_add]
    linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) B_split
  have hp : B * factor B 1 = (E ^ 2) ^ 2 := by
    rw [hf, B]
    linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) E ^ 4 * U_eq
  rw [residual, hg, mul_one, pow_succ, mul_assoc, hp, pow_even, ← mul_pow, sq_odd]

private theorem B_residual (n : ℕ) (hn : 0 < n) : residual B n = 0 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact residual_even m (by omega)
  · exact residual_odd m

private theorem B_coeff (n : ℕ) (hn : 3 < n) :
    coeff n B = coeff n U + coeff (n - 2) U := by
  rw [B, E, CharTwo.add_sq, one_pow, add_mul, one_mul, map_add,
    coeff_X_pow_mul', if_pos (by omega : 2 ≤ n)]

private theorem large_power {k t : ℕ} (ht : 2 < t) (h : t = 2 ^ k) : 1 < k := by
  by_contra! hk
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  omega

private theorem sum_eq_one (a b : F₂) :
    ¬ (a = 1 ∧ b = 1) → (a + b = 1 ↔ a = 1 ∨ b = 1) := by
  revert a b
  decide

private theorem B_support (n : ℕ) (hn : 3 < n) :
    coeff n B = 1 ↔ ∃ k : ℕ, 1 < k ∧ (n + 1 = 2 ^ k ∨ n = 2 ^ k + 1) := by
  have hdis : ¬ (coeff n U = 1 ∧ coeff (n - 2) U = 1) := by
    rintro ⟨ha, hb⟩
    obtain ⟨i, hi⟩ := (U_support n).mp ha
    obtain ⟨j, hj⟩ := (U_support (n - 2)).mp hb
    have ha : 4 ∣ 2 ^ i := pow_dvd_pow 2 (large_power (by omega) hi)
    have hb : 4 ∣ 2 ^ j := pow_dvd_pow 2 (large_power (by omega) hj)
    rw [← hi] at ha
    rw [← hj] at hb
    omega
  rw [B_coeff n hn, sum_eq_one _ _ hdis, U_support, U_support]
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · exact ⟨k, large_power (by omega) hk, Or.inl hk⟩
    · exact ⟨k, large_power (by omega) hk, Or.inr (by omega)⟩
  · rintro ⟨k, _, hk | hk⟩
    · exact Or.inl ⟨k, hk⟩
    · exact Or.inr ⟨k, by omega⟩

/-- The full series identity over the two-element field, including low degrees. -/
theorem reduced (A : PowerSeries ℤ) (hA : OMA.S_oeis_a397591.IsA397591 A) :
    (1 - A).map (Int.castRingHom F₂) = (1 + X) ^ 2 * U := by
  let F : PowerSeries ℤ := 1 - A
  let f := Int.castRingHom F₂
  have hF : constantCoeff F = 1 := by simp [F, hA.1]
  have hres (i : ℕ) (hi : 0 < i) : residual F i = 0 := by
    have hrow : row F i = 0 := by
      rw [row, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simpa only [F, geom, coeff_mk, Nat.add_sub_cancel, mul_comm] using hA.2 (i + 1) (by omega)
    rw [row_eq] at hrow
    exact (mul_eq_zero.mp hrow).resolve_left (by positivity)
  change F.map f = B
  apply residual_unique _ B_const _ B_residual
  · rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, hF, map_one]
  · intro i hi
    rw [residual_map, hres i hi, map_zero]

end

end Proof_S_oeis_a397591

open PowerSeries Proof_S_oeis_a397591

theorem OMA.solution : type_of% @OMA.S_oeis_a397591.main := by
  intro A hA n hn
  have hcoeff := congrArg (coeff n) (reduced A hA)
  simp only [coeff_map, map_sub, coeff_one, if_neg (by omega : n ≠ 0), map_zero,
    zero_sub, CharTwo.neg_eq] at hcoeff
  change ((coeff n A : ℤ) : F₂) = coeff n B at hcoeff
  rw [← ZMod.intCast_eq_one_iff_odd, hcoeff]
  exact B_support n hn
