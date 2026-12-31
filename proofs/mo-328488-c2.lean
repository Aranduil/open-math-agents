import OMAStatements.S_mo_328488_c2

namespace OMA.Proof_mo_328488_c2

open Complex Matrix
open OMA.S_mo_328488_c2

/-! ### Section 1: Phase and root-of-unity identities -/

private lemma phase_pow_self (n : ℕ) (hn : 0 < n) : phase n ^ n = 1 := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have harg : (n : ℂ) * (2 * (Real.pi : ℂ) / (n : ℂ) * Complex.I) =
      2 * (Real.pi : ℂ) * Complex.I := by
    field_simp [hn0]
  rw [harg, Complex.exp_two_pi_mul_I]

private lemma phase_pow_mod (n a : ℕ) (hn : 0 < n) : phase n ^ (a % n) = phase n ^ a := by
  conv_rhs => rw [← Nat.div_add_mod a n]
  rw [pow_add, pow_mul, phase_pow_self n hn, one_pow, one_mul]

private lemma star_phase_mul (n : ℕ) : star (phase n) * phase n = 1 := by
  unfold phase
  change (starRingEnd ℂ) (Complex.exp _) * _ = 1
  rw [← Complex.exp_conj]
  simp only [map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, map_natCast, Complex.conj_I]
  rw [← Complex.exp_add]
  have h0 : 2 * (Real.pi : ℂ) / (n : ℂ) * -Complex.I +
      2 * (Real.pi : ℂ) / (n : ℂ) * Complex.I = 0 := by ring
  rw [h0, Complex.exp_zero]

private lemma phase_mul_star (n : ℕ) : phase n * star (phase n) = 1 := by
  rw [mul_comm, star_phase_mul]

private lemma phase_sq_ne_one (n : ℕ) (hn : 3 ≤ n) : phase n ^ 2 ≠ 1 := by
  intro h
  unfold phase at h
  rw [← Complex.exp_nat_mul] at h
  rw [Complex.exp_eq_one_iff] at h
  rcases h with ⟨k, hk⟩
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero (by norm_num)
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    · exact Complex.I_ne_zero
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ((2 : ℂ) / (n : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    calc ((2 : ℂ) / (n : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I)
        = (2 : ℕ) * (2 * (Real.pi : ℂ) / (n : ℂ) * Complex.I) := by
          push_cast; ring
      _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
  have h2 : (2 : ℂ) / (n : ℂ) = (k : ℂ) := mul_right_cancel₀ hpi h1
  have h3 : (2 : ℂ) = (k : ℂ) * (n : ℂ) := by
    rw [div_eq_iff hn0] at h2
    exact h2
  have h4 : (2 : ℤ) = k * (n : ℤ) := by
    exact_mod_cast h3
  have hnZ : (3 : ℤ) ≤ (n : ℤ) := by omega
  rcases le_or_gt k 0 with hk0 | hk1
  · nlinarith
  · nlinarith

private lemma phase_two : phase 2 = -1 := by
  unfold phase
  have harg : 2 * (Real.pi : ℂ) / (2 : ℕ) * Complex.I = (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_pi_mul_I]

private lemma phase_three : phase 3 = (-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2 := by
  unfold phase
  have harg : 2 * (Real.pi : ℂ) / (3 : ℕ) * Complex.I =
      ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [hcos, hsin]
  push_cast
  ring

private lemma phase_three_sq_add : phase 3 ^ 2 + phase 3 + 1 = 0 := by
  rw [phase_three]
  have hsq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  linear_combination ((1 / 4 : ℂ) * Complex.I ^ 2) * hsq + (3 / 4 : ℂ) * Complex.I_sq

private lemma phase_four : phase 4 = Complex.I := by
  unfold phase
  have harg : 2 * (Real.pi : ℂ) / (4 : ℕ) * Complex.I =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma exp_pi_div_18_cube :
    Complex.exp ((Real.pi : ℂ) / 18 * Complex.I) ^ 3 =
      ((Real.sqrt 3 : ℂ) + Complex.I) / 2 := by
  rw [← Complex.exp_nat_mul]
  have harg : (3 : ℕ) * ((Real.pi : ℂ) / 18 * Complex.I) =
      ((Real.pi / 6 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_six, Real.sin_pi_div_six]
  push_cast
  ring

private lemma exp_pi_div_8_pow_four :
    Complex.exp ((Real.pi : ℂ) / 8 * Complex.I) ^ 4 = Complex.I := by
  rw [← Complex.exp_nat_mul]
  have harg : (4 : ℕ) * ((Real.pi : ℂ) / 8 * Complex.I) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-! ### Section 2: Unitarity, similarity, and transpose helpers -/

private lemma isUnitary_one {n : ℕ} : IsUnitary (1 : Square n) := by
  constructor <;> simp

private lemma isUnitary_mul {n : ℕ} {A B : Square n}
    (hA : IsUnitary A) (hB : IsUnitary B) : IsUnitary (A * B) := by
  rcases hA with ⟨hA1, hA2⟩
  rcases hB with ⟨hB1, hB2⟩
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A B,
        hA1, Matrix.one_mul, hB1]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B Bᴴ Aᴴ,
        hB2, Matrix.one_mul, hA2]

private lemma isUnitary_pow {n : ℕ} {A : Square n} (hA : IsUnitary A) :
    ∀ m : ℕ, IsUnitary (A ^ m)
  | 0 => by simpa using isUnitary_one
  | m + 1 => by
      rw [pow_succ]
      exact isUnitary_mul (isUnitary_pow hA m) hA

private lemma isUnitary_conj {n : ℕ} {P M : Square n}
    (hP : IsUnitary P) (hM : IsUnitary M) : IsUnitary (P * M * Pᴴ) := by
  have hP' : IsUnitary Pᴴ := by
    rcases hP with ⟨h1, h2⟩
    exact ⟨by simpa using h2, by simpa using h1⟩
  exact isUnitary_mul (isUnitary_mul hP hM) hP'

private lemma conjTranspose_transpose_eq {n : ℕ} (M : Square n) :
    (Mᵀ)ᴴ = (Mᴴ)ᵀ := by
  ext i j
  rfl

private lemma isUnitary_transpose {n : ℕ} {M : Square n} (hM : IsUnitary M) :
    IsUnitary Mᵀ := by
  rcases hM with ⟨h1, h2⟩
  constructor
  · rw [conjTranspose_transpose_eq, ← Matrix.transpose_mul, h2, Matrix.transpose_one]
  · rw [conjTranspose_transpose_eq, ← Matrix.transpose_mul, h1, Matrix.transpose_one]

private lemma transpose_pow_eq {n : ℕ} (M : Square n) : ∀ m : ℕ, Mᵀ ^ m = (M ^ m)ᵀ
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ, transpose_pow_eq M m, ← Matrix.transpose_mul, pow_succ']

private lemma fourierMat_transpose (n : ℕ) (r : ℝ) (U : Fin n → Square n) (l : Fin n) :
    fourierMat n r (fun k => (U k)ᵀ) l = (fourierMat n r U l)ᵀ := by
  unfold fourierMat
  rw [Matrix.transpose_smul, Matrix.transpose_sum]
  simp only [Matrix.transpose_smul]

private lemma pairUnitarilyEquiv_to_similar {n : ℕ} {X Y X' Y' : Square n}
    (h : PairUnitarilyEquiv X Y X' Y') : PairSimilar X Y X' Y' := by
  rcases h with ⟨P, ⟨hP1, hP2⟩, hX, hY⟩
  exact ⟨P, Pᴴ, hP2, hP1, hX, hY⟩

private lemma pairSimilar_comm {n : ℕ} {X Y X' Y' : Square n} {c : ℂ}
    (h : PairSimilar X Y X' Y') (hcomm : Y' * X' = c • (X' * Y')) :
    Y * X = c • (X * Y) := by
  rcases h with ⟨P, Q, _, hQP, hX, hY⟩
  rw [hX, hY]
  calc P * Y' * Q * (P * X' * Q)
      = P * Y' * (Q * P) * X' * Q := by simp only [Matrix.mul_assoc]
    _ = P * (Y' * X') * Q := by rw [hQP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = P * (c • (X' * Y')) * Q := by rw [hcomm]
    _ = c • (P * (X' * Y') * Q) := by rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = c • (P * X' * (Q * P) * Y' * Q) := by rw [hQP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = c • (P * X' * Q * (P * Y' * Q)) := by simp only [Matrix.mul_assoc]

/-! ### Section 3: Clause (2a) — General Weyl clock and shift identities -/

private lemma clockMat_isUnitary (n : ℕ) : IsUnitary (clockMat n) := by
  unfold clockMat
  have hstar : ∀ j : Fin n, star (phase n ^ j.val) * phase n ^ j.val = 1 := by
    intro j
    rw [star_pow, ← mul_pow, star_phase_mul, one_pow]
  have hstar' : ∀ j : Fin n, phase n ^ j.val * star (phase n ^ j.val) = 1 := by
    intro j
    rw [mul_comm, hstar j]
  constructor
  · rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simpa [Matrix.diagonal_apply_eq] using hstar i
    · simp [Matrix.diagonal_apply_ne, Matrix.one_apply_ne, hij]
  · rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simpa [Matrix.diagonal_apply_eq] using hstar' i
    · simp [Matrix.diagonal_apply_ne, Matrix.one_apply_ne, hij]

private lemma clockMat_pow (n : ℕ) (hn : 0 < n) : clockMat n ^ n = 1 := by
  unfold clockMat
  rw [Matrix.diagonal_pow]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Pi.pow_apply, Matrix.one_apply_eq]
    rw [← pow_mul, mul_comm, pow_mul, phase_pow_self n hn, one_pow]
  · simp [Matrix.diagonal_apply_ne, Matrix.one_apply_ne, hij]

private lemma shiftMat_pow_apply (n : ℕ) (hn : 0 < n) :
    ∀ (m : ℕ) (i j : Fin n),
      (shiftMat n ^ m) i j = if j.val = (i.val + m) % n then (1 : ℂ) else 0
  | 0, i, j => by
      simp only [pow_zero, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
        simp [Matrix.one_apply_ne hij, hne]
  | m + 1, i, j => by
      rw [pow_succ, Matrix.mul_apply]
      let k0 : Fin n := ⟨(i.val + m) % n, Nat.mod_lt _ hn⟩
      rw [Finset.sum_eq_single k0]
      · rw [shiftMat_pow_apply n hn m i k0]
        simp only [k0, ↓reduceIte, one_mul, shiftMat, Matrix.of_apply]
        have hmod : ((i.val + m) % n + 1) % n = (i.val + (m + 1)) % n := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        rw [hmod]
      · intro k _ hk
        rw [shiftMat_pow_apply n hn m i k]
        have hne : k.val ≠ (i.val + m) % n := by
          intro h
          apply hk
          exact Fin.ext h
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ k0) h

private lemma shiftMat_pow (n : ℕ) (hn : 0 < n) : shiftMat n ^ n = 1 := by
  ext i j
  rw [shiftMat_pow_apply n hn n i j, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
    simp [Matrix.one_apply_ne hij, hne]

private lemma shiftMat_isUnitary (n : ℕ) (hn : 0 < n) : IsUnitary (shiftMat n) := by
  constructor
  · ext i j
    rw [Matrix.mul_apply]
    let k0 : Fin n := ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩
    have hk0_eq : (k0.val + 1) % n = i.val := by
      have hi := i.isLt
      simp only [k0]
      by_cases hi0 : i.val = 0
      · have h1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
        rw [hi0, Nat.zero_add, h1]
        have h2 : n - 1 + 1 = n := by omega
        rw [h2, Nat.mod_self]
      · have h1 : i.val + n - 1 = (i.val - 1) + n := by omega
        have h1' : (i.val - 1) % n = i.val - 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1, Nat.add_mod_right, h1']
        have h2 : i.val - 1 + 1 = i.val := by omega
        rw [h2, Nat.mod_eq_of_lt hi]
    rw [Finset.sum_eq_single k0]
    · simp only [Matrix.conjTranspose_apply, shiftMat, Matrix.of_apply, hk0_eq, ↓reduceIte,
        star_one, one_mul]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
        simp [Matrix.one_apply_ne hij, hne]
    · intro k _ hk
      simp only [Matrix.conjTranspose_apply, shiftMat, Matrix.of_apply]
      have hne : i.val ≠ (k.val + 1) % n := by
        intro heq
        apply hk
        apply Fin.ext
        have hklt := k.isLt
        have hilt := i.isLt
        simp only [k0]
        by_cases hkn : k.val + 1 = n
        · have hi0 : i.val = 0 := by rw [heq, hkn, Nat.mod_self]
          rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
        · have hi1 : i.val = k.val + 1 := by
            rw [heq, Nat.mod_eq_of_lt (by omega)]
          have h1 : i.val + n - 1 = k.val + n := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hklt]
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ k0) h
  · ext i j
    rw [Matrix.mul_apply]
    let k0 : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩
    rw [Finset.sum_eq_single k0]
    · simp only [Matrix.conjTranspose_apply, shiftMat, Matrix.of_apply, k0, ↓reduceIte, one_mul]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (i.val + 1) % n ≠ (j.val + 1) % n := by
          intro heq
          apply hij
          apply Fin.ext
          have hi := i.isLt
          have hj := j.isLt
          by_cases hin : i.val + 1 = n <;> by_cases hjn : j.val + 1 = n
          · omega
          · rw [hin, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
          · rw [hjn, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
        simp [Matrix.one_apply_ne hij, hne]
    · intro k _ hk
      simp only [shiftMat, Matrix.of_apply]
      have hne : k.val ≠ (i.val + 1) % n := fun h => hk (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ k0) h

private lemma shiftMat_mul_clockMat (n : ℕ) (hn : 0 < n) :
    shiftMat n * clockMat n = phase n • (clockMat n * shiftMat n) := by
  ext i j
  unfold clockMat
  rw [Matrix.mul_diagonal, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul]
  unfold shiftMat
  simp only [Matrix.of_apply]
  split_ifs with h
  · rw [one_mul, mul_one, h, phase_pow_mod n (i.val + 1) hn, pow_succ']
  · ring

private lemma shiftMat_mul_clockMat_pow (n : ℕ) (hn : 0 < n) :
    ∀ q : ℕ, shiftMat n * clockMat n ^ q = (phase n ^ q) • (clockMat n ^ q * shiftMat n)
  | 0 => by simp
  | q + 1 => by
      rw [pow_succ, ← Matrix.mul_assoc, shiftMat_mul_clockMat_pow n hn q,
          Matrix.smul_mul, Matrix.mul_assoc, shiftMat_mul_clockMat n hn,
          Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, ← pow_succ]

private lemma shiftMat_pow_mul_clockMat_pow (n : ℕ) (hn : 0 < n) :
    ∀ p q : ℕ,
      shiftMat n ^ p * clockMat n ^ q =
        (phase n ^ (p * q)) • (clockMat n ^ q * shiftMat n ^ p)
  | 0, q => by simp
  | p + 1, q => by
      rw [pow_succ', Matrix.mul_assoc, shiftMat_pow_mul_clockMat_pow n hn p q,
          Matrix.mul_smul, ← Matrix.mul_assoc, shiftMat_mul_clockMat_pow n hn q,
          Matrix.smul_mul, smul_smul, Matrix.mul_assoc, ← pow_succ',
          ← pow_add, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private lemma part2a :
    ∀ (n : ℕ), 2 ≤ n →
      IsUnitary (clockMat n) ∧ IsUnitary (shiftMat n) ∧
      clockMat n ^ n = 1 ∧ shiftMat n ^ n = 1 ∧
      shiftMat n * clockMat n = phase n • (clockMat n * shiftMat n) := by
  intro n hn
  have hpos : 0 < n := by omega
  exact ⟨clockMat_isUnitary n, shiftMat_isUnitary n hpos,
         clockMat_pow n hpos, shiftMat_pow n hpos,
         shiftMat_mul_clockMat n hpos⟩

/-! ### Section 4: Clauses (2b) and (2c) — Universal transpose obstruction for `n ≥ 3` -/

private lemma not_pairSimilar_of_flipped {n : ℕ} (hn : 3 ≤ n) {X Y : Square n}
    (hX : IsUnitary X) (hY : IsUnitary Y)
    (hflip : X * Y = phase n • (Y * X)) :
    ¬ PairSimilar X Y (clockMat n) (shiftMat n) := by
  intro hsim
  have hpos : 0 < n := by omega
  have hcomm : Y * X = phase n • (X * Y) :=
    pairSimilar_comm hsim (shiftMat_mul_clockMat n hpos)
  have hsq : X * Y = (phase n ^ 2) • (X * Y) := by
    calc X * Y = phase n • (Y * X) := hflip
      _ = phase n • (phase n • (X * Y)) := by rw [hcomm]
      _ = (phase n ^ 2) • (X * Y) := by rw [smul_smul, ← sq]
  have hone : (1 : Square n) = (phase n ^ 2) • (1 : Square n) := by
    have hmul : Xᴴ * (X * Y) * Yᴴ = (phase n ^ 2) • (Xᴴ * (X * Y) * Yᴴ) := by
      conv_lhs => rw [hsq]
      rw [Matrix.mul_smul, Matrix.smul_mul]
    have hsimp : Xᴴ * (X * Y) * Yᴴ = 1 := by
      rw [← Matrix.mul_assoc, hX.left, Matrix.one_mul, hY.right]
    rw [hsimp] at hmul
    exact hmul
  have hentry := congr_arg (fun M : Square n => M ⟨0, hpos⟩ ⟨0, hpos⟩) hone
  simp only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one] at hentry
  exact phase_sq_ne_one n hn hentry.symm

private lemma part2b :
    ∀ (n : ℕ) (hn : 3 ≤ n) (r : ℝ), r ≠ 0 →
      ∀ U : Fin n → Square n,
        (∀ k, IsUnitary (U k)) →
        (∀ k, U k ^ n = 1) →
        (∀ l : Fin n, fourierMat n r U l ^ n = 1) →
        PairSimilar (U ⟨1, by omega⟩) (U ⟨2 % n, Nat.mod_lt _ (by omega)⟩)
          (clockMat n) (shiftMat n) →
        let UT : Fin n → Square n := fun k => (U k)ᵀ
        (∀ k, IsUnitary (UT k)) ∧
        (∀ k, UT k ^ n = 1) ∧
        (∀ l : Fin n, fourierMat n r UT l ^ n = 1) ∧
        ¬ PairSimilar (UT ⟨1, by omega⟩) (UT ⟨2 % n, Nat.mod_lt _ (by omega)⟩)
          (clockMat n) (shiftMat n) := by
  intro n hn r _ U hU hpow hfour hsim UT
  have hpos : 0 < n := by omega
  have hUT : ∀ k, IsUnitary (UT k) := fun k => isUnitary_transpose (hU k)
  refine ⟨hUT, ?_, ?_, ?_⟩
  · intro k
    change (U k)ᵀ ^ n = 1
    rw [transpose_pow_eq, hpow k, Matrix.transpose_one]
  · intro l
    change fourierMat n r (fun k => (U k)ᵀ) l ^ n = 1
    rw [fourierMat_transpose, transpose_pow_eq, hfour l, Matrix.transpose_one]
  · have hcomm : U ⟨2 % n, Nat.mod_lt _ hpos⟩ * U ⟨1, by omega⟩ =
        phase n • (U ⟨1, by omega⟩ * U ⟨2 % n, Nat.mod_lt _ hpos⟩) :=
      pairSimilar_comm hsim (shiftMat_mul_clockMat n hpos)
    have hflip : UT ⟨1, by omega⟩ * UT ⟨2 % n, Nat.mod_lt _ hpos⟩ =
        phase n • (UT ⟨2 % n, Nat.mod_lt _ hpos⟩ * UT ⟨1, by omega⟩) := by
      change (U ⟨1, by omega⟩)ᵀ * (U ⟨2 % n, Nat.mod_lt _ hpos⟩)ᵀ =
        phase n • ((U ⟨2 % n, Nat.mod_lt _ hpos⟩)ᵀ * (U ⟨1, by omega⟩)ᵀ)
      rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hcomm, Matrix.transpose_smul]
    exact not_pairSimilar_of_flipped hn (hUT ⟨1, by omega⟩)
      (hUT ⟨2 % n, Nat.mod_lt _ hpos⟩) hflip

private lemma part2c :
    ∀ (n : ℕ) (hn : 3 ≤ n) (r : ℝ), r ≠ 0 →
      ¬ ((∃ U : Fin n → Square n,
            (∀ k, IsUnitary (U k)) ∧ (∀ k, U k ^ n = 1) ∧
            (∀ l : Fin n, fourierMat n r U l ^ n = 1) ∧
            PairUnitarilyEquiv (U ⟨1, by omega⟩) (U ⟨2 % n, Nat.mod_lt _ (by omega)⟩)
              (clockMat n) (shiftMat n)) ∧
         (∀ U : Fin n → Square n,
            (∀ k, IsUnitary (U k)) → (∀ k, U k ^ n = 1) →
            (∀ l : Fin n, fourierMat n r U l ^ n = 1) →
            PairSimilar (U ⟨1, by omega⟩) (U ⟨2 % n, Nat.mod_lt _ (by omega)⟩)
              (clockMat n) (shiftMat n))) := by
  intro n hn r hr hboth
  rcases hboth with ⟨⟨U, hU, hpow, hfour, hue⟩, hall⟩
  have hsim := pairUnitarilyEquiv_to_similar hue
  have hob := part2b n hn r hr U hU hpow hfour hsim
  rcases hob with ⟨hUT, hpowT, hfourT, hnot⟩
  exact hnot (hall (fun k => (U k)ᵀ) hUT hpowT hfourT)

/-! ### Section 5: Clauses (1a) and (1b) — Exact `N = 2` dichotomy and sharpness -/

private lemma fourierMat_two_sq_zero (r : ℝ) (U : Fin 2 → Square 2)
    (hsq : ∀ k, U k ^ 2 = 1) :
    fourierMat 2 r U 0 ^ 2 =
      (Complex.exp ((Real.pi : ℂ) / r * Complex.I) ^ 2 / 2) •
        ((2 : Square 2) + (U 0 * U 1 + U 1 * U 0)) := by
  unfold fourierMat
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, mul_zero, pow_zero, one_smul]
  rw [sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hsqrt : ((Real.sqrt (2 : ℕ) : ℂ)) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsc : (Complex.exp ((Real.pi : ℂ) / r * Complex.I) / (Real.sqrt (2 : ℕ) : ℂ)) *
      (Complex.exp ((Real.pi : ℂ) / r * Complex.I) / (Real.sqrt (2 : ℕ) : ℂ)) =
      Complex.exp ((Real.pi : ℂ) / r * Complex.I) ^ 2 / 2 := by
    rw [div_mul_div_comm, ← sq, ← sq, hsqrt]
  rw [hsc]
  congr 1
  have h0 : U 0 * U 0 = 1 := by rw [← sq]; exact hsq 0
  have h1 : U 1 * U 1 = 1 := by rw [← sq]; exact hsq 1
  calc (U 0 + U 1) * (U 0 + U 1)
      = U 0 * U 0 + U 0 * U 1 + (U 1 * U 0 + U 1 * U 1) := by
        rw [add_mul, mul_add, mul_add]
    _ = 1 + U 0 * U 1 + (U 1 * U 0 + 1) := by rw [h0, h1]
    _ = (1 + 1) + (U 0 * U 1 + U 1 * U 0) := by abel
    _ = (2 : Square 2) + (U 0 * U 1 + U 1 * U 0) := by norm_num

private lemma fourierMat_two_sq_one (r : ℝ) (U : Fin 2 → Square 2)
    (hsq : ∀ k, U k ^ 2 = 1) :
    fourierMat 2 r U 1 ^ 2 =
      (Complex.exp ((Real.pi : ℂ) / r * Complex.I) ^ 2 / 2) •
        ((2 : Square 2) - (U 0 * U 1 + U 1 * U 0)) := by
  unfold fourierMat
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, mul_one, pow_zero, pow_one, one_smul,
    phase_two, neg_smul]
  rw [sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hsqrt : ((Real.sqrt (2 : ℕ) : ℂ)) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsc : (Complex.exp ((Real.pi : ℂ) / r * Complex.I) / (Real.sqrt (2 : ℕ) : ℂ)) *
      (Complex.exp ((Real.pi : ℂ) / r * Complex.I) / (Real.sqrt (2 : ℕ) : ℂ)) =
      Complex.exp ((Real.pi : ℂ) / r * Complex.I) ^ 2 / 2 := by
    rw [div_mul_div_comm, ← sq, ← sq, hsqrt]
  rw [hsc]
  congr 1
  have h0 : U 0 * U 0 = 1 := by rw [← sq]; exact hsq 0
  have h1 : U 1 * U 1 = 1 := by rw [← sq]; exact hsq 1
  calc (U 0 + -U 1) * (U 0 + -U 1)
      = U 0 * U 0 + -(U 0 * U 1) + (-(U 1 * U 0) + U 1 * U 1) := by
        rw [add_mul, mul_add, mul_add, mul_neg, neg_mul, neg_mul, mul_neg, neg_neg]
    _ = 1 + -(U 0 * U 1) + (-(U 1 * U 0) + 1) := by rw [h0, h1]
    _ = (1 + 1) - (U 0 * U 1 + U 1 * U 0) := by abel
    _ = (2 : Square 2) - (U 0 * U 1 + U 1 * U 0) := by norm_num

private lemma fourierMat_two_implies (r : ℝ) (U : Fin 2 → Square 2)
    (hsq : ∀ k, U k ^ 2 = 1) (hfour : ∀ l : Fin 2, fourierMat 2 r U l ^ 2 = 1) :
    Complex.exp (2 * (Real.pi : ℂ) / r * Complex.I) = 1 ∧
      U 1 * U 0 = -(U 0 * U 1) := by
  have h0 := hfour 0
  have h1 := hfour 1
  rw [fourierMat_two_sq_zero r U hsq] at h0
  rw [fourierMat_two_sq_one r U hsq] at h1
  set c := Complex.exp ((Real.pi : ℂ) / r * Complex.I)
  have hadd : (c ^ 2 / 2) • (((2 : Square 2) + (U 0 * U 1 + U 1 * U 0)) +
      ((2 : Square 2) - (U 0 * U 1 + U 1 * U 0))) = (2 : Square 2) := by
    rw [smul_add, h0, h1]
    norm_num
  have h4 : (c ^ 2 / 2) • (4 : Square 2) = (2 : Square 2) := by
    have hsimp : ((2 : Square 2) + (U 0 * U 1 + U 1 * U 0)) +
        ((2 : Square 2) - (U 0 * U 1 + U 1 * U 0)) = (4 : Square 2) := by
      have : (2 : Square 2) + (2 : Square 2) = (4 : Square 2) := by norm_num
      rw [← this]; abel
    rwa [hsimp] at hadd
  have hc2 : c ^ 2 = 1 := by
    have h00 := congr_arg (fun M : Square 2 => M 0 0) h4
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.ofNat_apply, ↓reduceIte] at h00
    linear_combination (1 / 2 : ℂ) * h00
  have hexp : Complex.exp (2 * (Real.pi : ℂ) / r * Complex.I) = 1 := by
    have : Complex.exp (2 * (Real.pi : ℂ) / r * Complex.I) = c ^ 2 := by
      simp only [c]
      rw [sq, ← Complex.exp_add]
      congr 1; ring
    rw [this, hc2]
  have hanti : U 1 * U 0 = -(U 0 * U 1) := by
    rw [hc2] at h0
    have h2 : (2 : ℂ) • ((1 / 2 : ℂ) • ((2 : Square 2) + (U 0 * U 1 + U 1 * U 0))) =
        (2 : ℂ) • (1 : Square 2) := congr_arg ((2 : ℂ) • ·) h0
    rw [smul_smul] at h2
    have h21 : (2 : ℂ) * (1 / 2 : ℂ) = 1 := by norm_num
    rw [h21, one_smul] at h2
    have h2one : (2 : ℂ) • (1 : Square 2) = (2 : Square 2) := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
      norm_num
    rw [h2one] at h2
    have hzero : U 0 * U 1 + U 1 * U 0 = 0 := by
      calc U 0 * U 1 + U 1 * U 0
          = ((2 : Square 2) + (U 0 * U 1 + U 1 * U 0)) - (2 : Square 2) := by abel
        _ = (2 : Square 2) - (2 : Square 2) := by rw [h2]
        _ = 0 := sub_self _
    exact eq_neg_of_add_eq_zero_right hzero
  exact ⟨hexp, hanti⟩

private lemma fourierMat_two_of_anticomm (U : Fin 2 → Square 2)
    (hsq : ∀ k, U k ^ 2 = 1) (hanti : U 1 * U 0 = -(U 0 * U 1)) :
    ∀ l : Fin 2, fourierMat 2 1 U l ^ 2 = 1 := by
  have hzero : U 0 * U 1 + U 1 * U 0 = 0 := by rw [hanti, add_neg_cancel]
  have hc2 : Complex.exp ((Real.pi : ℂ) / (1 : ℝ) * Complex.I) ^ 2 = 1 := by
    simp only [Complex.ofReal_one, div_one, Complex.exp_pi_mul_I]
    norm_num
  have h2one : (2 : Square 2) = (2 : ℂ) • (1 : Square 2) := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
    norm_num
  have hhalf : ((1 : ℂ) / 2) • (2 : Square 2) = (1 : Square 2) := by
    rw [h2one, smul_smul]
    have : (1 : ℂ) / 2 * 2 = 1 := by norm_num
    rw [this, one_smul]
  intro l
  fin_cases l
  · change fourierMat 2 1 U 0 ^ 2 = 1
    rw [fourierMat_two_sq_zero 1 U hsq, hc2, hzero, add_zero, hhalf]
  · change fourierMat 2 1 U 1 ^ 2 = 1
    rw [fourierMat_two_sq_one 1 U hsq, hc2, hzero, sub_zero, hhalf]

private lemma pairUnitarilyEquiv_two_of_anticomm (U : Fin 2 → Square 2)
    (hU : ∀ k, IsUnitary (U k)) (hsq : ∀ k, U k ^ 2 = 1)
    (hanti : U 1 * U 0 = -(U 0 * U 1)) :
    PairUnitarilyEquiv (U 1) (U 0) (clockMat 2) (shiftMat 2) := by
  have hU1_herm : (U 1)ᴴ = U 1 := by
    calc (U 1)ᴴ = (U 1)ᴴ * (1 : Square 2) := (Matrix.mul_one _).symm
      _ = (U 1)ᴴ * (U 1 * U 1) := by rw [← sq, hsq 1]
      _ = ((U 1)ᴴ * U 1) * U 1 := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * U 1 := by rw [(hU 1).left]
      _ = U 1 := Matrix.one_mul _
  have hne : (1 : Square 2) + U 1 ≠ 0 := by
    intro h0
    have hU1neg : U 1 = -1 := eq_neg_of_add_eq_zero_right h0
    rw [hU1neg, neg_mul, one_mul, mul_neg, mul_one, neg_neg] at hanti
    have hU0zero : U 0 = 0 := by
      ext i j
      have hij := congr_arg (fun M : Square 2 => M i j) hanti
      simp only [Matrix.neg_apply] at hij
      have : (2 : ℂ) * U 0 i j = 0 := by linear_combination -hij
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have hcontra := hsq 0
    rw [hU0zero, sq, Matrix.zero_mul] at hcontra
    have h00 := congr_arg (fun M : Square 2 => M 0 0) hcontra
    simp at h00
  have hex : ∃ i j : Fin 2, ((1 : Square 2) + U 1) i j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    ext i j
    exact hall i j
  rcases hex with ⟨i0, j0, hij0⟩
  let w : Fin 2 → ℂ := fun k => ((1 : Square 2) + U 1) k j0
  have hw_eig : U 1 *ᵥ w = w := by
    ext k
    have hmul : U 1 * ((1 : Square 2) + U 1) = (1 : Square 2) + U 1 := by
      rw [mul_add, Matrix.mul_one, ← sq, hsq 1, add_comm]
    have hkj := congr_arg (fun M : Square 2 => M k j0) hmul
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, w] using hkj
  let nsq : ℝ := Complex.normSq (w 0) + Complex.normSq (w 1)
  have hnsq_pos : 0 < nsq := by
    have h0nn : 0 ≤ Complex.normSq (w 0) := Complex.normSq_nonneg _
    have h1nn : 0 ≤ Complex.normSq (w 1) := Complex.normSq_nonneg _
    fin_cases i0
    · have hpos : 0 < Complex.normSq (w 0) := Complex.normSq_pos.mpr hij0
      linarith
    · have hpos : 0 < Complex.normSq (w 1) := Complex.normSq_pos.mpr hij0
      linarith
  let s : ℝ := Real.sqrt nsq
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hnsq_pos
  have hs_sq : (s : ℂ) ^ 2 = (nsq : ℂ) := by
    exact_mod_cast Real.sq_sqrt (le_of_lt hnsq_pos)
  let v0 : Fin 2 → ℂ := ((s : ℂ)⁻¹) • w
  have hv0_eig : U 1 *ᵥ v0 = v0 := by
    simp only [v0, Matrix.mulVec_smul, hw_eig]
  have hv0_norm : star v0 ⬝ᵥ v0 = 1 := by
    simp only [v0, dotProduct, Fin.sum_univ_two, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
      star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
    have hstar_w : ∀ k : Fin 2, (starRingEnd ℂ) (w k) * w k = (Complex.normSq (w k) : ℂ) := by
      intro k
      rw [mul_comm, Complex.mul_conj]
    calc (s : ℂ)⁻¹ * (starRingEnd ℂ) (w 0) * ((s : ℂ)⁻¹ * w 0) +
          (s : ℂ)⁻¹ * (starRingEnd ℂ) (w 1) * ((s : ℂ)⁻¹ * w 1)
        = ((s : ℂ) ^ 2)⁻¹ * ((starRingEnd ℂ) (w 0) * w 0 + (starRingEnd ℂ) (w 1) * w 1) := by
          ring
      _ = (nsq : ℂ)⁻¹ * (nsq : ℂ) := by
          rw [hs_sq, hstar_w 0, hstar_w 1]
          simp [nsq]
      _ = 1 := inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hnsq_pos))
  let v1 : Fin 2 → ℂ := U 0 *ᵥ v0
  have hv1_eig : U 1 *ᵥ v1 = -v1 := by
    change U 1 *ᵥ (U 0 *ᵥ v0) = -(U 0 *ᵥ v0)
    rw [Matrix.mulVec_mulVec, hanti, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hv0_eig]
  have hv1_shift : U 0 *ᵥ v1 = v0 := by
    simp only [v1, Matrix.mulVec_mulVec, ← sq, hsq 0, Matrix.one_mulVec]
  have hstar_dot : ∀ (M : Square 2) (x y : Fin 2 → ℂ),
      star (M *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Mᴴ *ᵥ y) := by
    intro M x y
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
  have hv1_norm : star v1 ⬝ᵥ v1 = 1 := by
    simp only [v1]
    rw [hstar_dot, Matrix.mulVec_mulVec, (hU 0).left, Matrix.one_mulVec, hv0_norm]
  have horth01 : star v0 ⬝ᵥ v1 = 0 := by
    have h1 : star v0 ⬝ᵥ v1 = -(star v0 ⬝ᵥ v1) := by
      calc star v0 ⬝ᵥ v1
          = star (U 1 *ᵥ v0) ⬝ᵥ v1 := by rw [hv0_eig]
        _ = star v0 ⬝ᵥ ((U 1)ᴴ *ᵥ v1) := hstar_dot (U 1) v0 v1
        _ = star v0 ⬝ᵥ (U 1 *ᵥ v1) := by rw [hU1_herm]
        _ = star v0 ⬝ᵥ (-v1) := by rw [hv1_eig]
        _ = -(star v0 ⬝ᵥ v1) := dotProduct_neg _ _
    have h2 : (2 : ℂ) * (star v0 ⬝ᵥ v1) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have horth10 : star v1 ⬝ᵥ v0 = 0 := by
    have h1 : star (star v0 ⬝ᵥ v1) = star v1 ⬝ᵥ v0 := by
      simp [dotProduct, Fin.sum_univ_two, mul_comm]
    rw [← h1, horth01, star_zero]
  let P : Square 2 := Matrix.of (fun i j : Fin 2 => if j = 0 then v0 i else v1 i)
  have hP_left : Pᴴ * P = 1 := by
    ext j k
    rw [Matrix.mul_apply]
    fin_cases j <;> fin_cases k
    · simpa [P, dotProduct, Fin.sum_univ_two] using hv0_norm
    · simpa [P, dotProduct, Fin.sum_univ_two] using horth01
    · simpa [P, dotProduct, Fin.sum_univ_two] using horth10
    · simpa [P, dotProduct, Fin.sum_univ_two] using hv1_norm
  have hP_right : P * Pᴴ = 1 := mul_eq_one_comm.mp hP_left
  have hU1_P : U 1 * P = P * clockMat 2 := by
    ext i j
    fin_cases j
    · have hi := congr_fun hv0_eig i
      simpa [P, clockMat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.diagonal] using hi
    · have hi := congr_fun hv1_eig i
      simpa [P, clockMat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.diagonal, phase_two] using hi
  have hU0_P : U 0 * P = P * shiftMat 2 := by
    ext i j
    fin_cases j
    · have hi : (U 0 *ᵥ v0) i = v1 i := rfl
      simpa [P, shiftMat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hi
    · have hi := congr_fun hv1_shift i
      simpa [P, shiftMat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hi
  refine ⟨P, ⟨hP_left, hP_right⟩, ?_, ?_⟩
  · calc U 1 = U 1 * (P * Pᴴ) := by rw [hP_right, Matrix.mul_one]
      _ = (U 1 * P) * Pᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = P * clockMat 2 * Pᴴ := by rw [hU1_P]
  · calc U 0 = U 0 * (P * Pᴴ) := by rw [hP_right, Matrix.mul_one]
      _ = (U 0 * P) * Pᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = P * shiftMat 2 * Pᴴ := by rw [hU0_P]

private lemma part1a :
    ∀ U : Fin 2 → Square 2,
      (∀ k, IsUnitary (U k)) →
      (∀ k, U k ^ 2 = 1) →
      ((∃ r : ℝ, r ≠ 0 ∧ ∀ l : Fin 2, fourierMat 2 r U l ^ 2 = 1) ↔
        U 1 * U 0 = -(U 0 * U 1)) ∧
      ((∃ r : ℝ, r ≠ 0 ∧ ∀ l : Fin 2, fourierMat 2 r U l ^ 2 = 1) ↔
        PairUnitarilyEquiv (U 1) (U 0) (clockMat 2) (shiftMat 2)) ∧
      (∀ r : ℝ, r ≠ 0 → (∀ l : Fin 2, fourierMat 2 r U l ^ 2 = 1) →
        Complex.exp (2 * (Real.pi : ℂ) / r * Complex.I) = 1) := by
  intro U hU hsq
  have hiff1 : (∃ r : ℝ, r ≠ 0 ∧ ∀ l : Fin 2, fourierMat 2 r U l ^ 2 = 1) ↔
      U 1 * U 0 = -(U 0 * U 1) := by
    constructor
    · rintro ⟨r, _, hfour⟩
      exact (fourierMat_two_implies r U hsq hfour).right
    · intro hanti
      exact ⟨1, one_ne_zero, fourierMat_two_of_anticomm U hsq hanti⟩
  refine ⟨hiff1, ?_, ?_⟩
  · rw [hiff1]
    constructor
    · exact pairUnitarilyEquiv_two_of_anticomm U hU hsq
    · intro hue
      have hsim := pairUnitarilyEquiv_to_similar hue
      have hcomm := pairSimilar_comm hsim (shiftMat_mul_clockMat 2 (by omega))
      rw [phase_two, neg_smul, one_smul] at hcomm
      have hneg := congr_arg Neg.neg hcomm
      simpa using hneg.symm
  · intro r _ hfour
    exact (fourierMat_two_implies r U hsq hfour).left

private lemma part1b :
    ∃ U : Fin 2 → Square 2,
      (∀ k, U k ^ 2 = 1) ∧
      (∀ l : Fin 2, fourierMat 2 1 U l ^ 2 = 1) ∧
      ¬ PairUnitarilyEquiv (U 1) (U 0) (clockMat 2) (shiftMat 2) := by
  let M0 : Square 2 := !![0, 2; (1 / 2 : ℂ), 0]
  let U : Fin 2 → Square 2 := ![M0, clockMat 2]
  have hM0_sq : M0 ^ 2 = 1 := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M0, Matrix.mul_apply, Fin.sum_univ_two]
  have hsq : ∀ k : Fin 2, U k ^ 2 = 1 := by
    intro k
    fin_cases k
    · exact hM0_sq
    · exact clockMat_pow 2 (by omega)
  have hanti : U 1 * U 0 = -(U 0 * U 1) := by
    change clockMat 2 * M0 = -(M0 * clockMat 2)
    ext i j
    simp only [Matrix.neg_apply, clockMat, Matrix.diagonal_mul, Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp [M0, phase_two]
  refine ⟨U, hsq, fourierMat_two_of_anticomm U hsq hanti, ?_⟩
  intro hue
  rcases hue with ⟨P, hP, _, hU0⟩
  have hU0_unit : IsUnitary (U 0) := by
    rw [hU0]
    exact isUnitary_conj hP (shiftMat_isUnitary 2 (by omega))
  have h00 := congr_arg (fun M : Square 2 => M 0 0) hU0_unit.left
  simp only [U, Matrix.cons_val_zero, M0, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_one,
    Matrix.one_apply_eq] at h00
  norm_num at h00

/-! ### Section 6: Clause (3) — Complete analysis of `N = 3, r = 18` -/

private lemma cube_sum_eq {X Y Z : Square 3} {q : ℂ}
    (hq3 : q ^ 3 = 1) (hqsum : 1 + q + q ^ 2 = 0)
    (hX : X ^ 3 = 1) (hY : Y ^ 3 = 1) (hZ : Z ^ 3 = 1)
    (hYX : Y * X = q • (X * Y)) (hZY : Z * Y = q • (Y * Z))
    (hXZ : X * Z = q • (Z * X)) :
    (X + Y + Z) ^ 3 =
      (3 : ℂ) • (1 : Square 3) + (3 : ℂ) • (X * Y * Z) + (3 * q) • (X * Y * Z) := by
  have hpair : ∀ {P Q : Square 3}, Q * P = q • (P * Q) →
      P * (P * Q) + P * (Q * P) + Q * (P * P) = 0 ∧
      P * (Q * Q) + Q * (P * Q) + Q * (Q * P) = 0 := by
    intro P Q hQP
    constructor
    · have h1 : P * (Q * P) = q • (P * (P * Q)) := by
        rw [hQP, Matrix.mul_smul]
      have h2 : Q * (P * P) = (q ^ 2) • (P * (P * Q)) := by
        rw [← Matrix.mul_assoc, hQP, Matrix.smul_mul, Matrix.mul_assoc, hQP,
            Matrix.mul_smul, smul_smul, sq]
      rw [h1, h2]
      calc P * (P * Q) + q • (P * (P * Q)) + (q ^ 2) • (P * (P * Q))
          = (1 + q + q ^ 2) • (P * (P * Q)) := by
            rw [add_smul, add_smul, one_smul]
        _ = 0 := by rw [hqsum, zero_smul]
    · have h1 : Q * (P * Q) = q • (P * (Q * Q)) := by
        rw [← Matrix.mul_assoc, hQP, Matrix.smul_mul, Matrix.mul_assoc]
      have h2 : Q * (Q * P) = (q ^ 2) • (P * (Q * Q)) := by
        rw [hQP, Matrix.mul_smul, h1, smul_smul, sq]
      rw [h1, h2]
      calc P * (Q * Q) + q • (P * (Q * Q)) + (q ^ 2) • (P * (Q * Q))
          = (1 + q + q ^ 2) • (P * (Q * Q)) := by
            rw [add_smul, add_smul, one_smul]
        _ = 0 := by rw [hqsum, zero_smul]
  have hXY0 := hpair hYX
  have hYZ0 := hpair hZY
  have hZX0 := hpair hXZ
  have hZX : Z * X = (q ^ 2) • (X * Z) := by
    rw [hXZ, smul_smul, ← pow_succ, hq3, one_smul]
  have hYZX : Y * (Z * X) = X * (Y * Z) := by
    rw [hZX, Matrix.mul_smul, ← Matrix.mul_assoc, hYX, Matrix.smul_mul, smul_smul,
        ← pow_succ, hq3, one_smul, Matrix.mul_assoc]
  have hZXY : Z * (X * Y) = X * (Y * Z) := by
    rw [← Matrix.mul_assoc, hZX, Matrix.smul_mul, Matrix.mul_assoc, hZY,
        Matrix.mul_smul, smul_smul, ← pow_succ, hq3, one_smul]
  have hYXZ : Y * (X * Z) = q • (X * (Y * Z)) := by
    rw [← Matrix.mul_assoc, hYX, Matrix.smul_mul, Matrix.mul_assoc]
  have hXZY : X * (Z * Y) = q • (X * (Y * Z)) := by
    rw [hZY, Matrix.mul_smul]
  have hZYX : Z * (Y * X) = q • (X * (Y * Z)) := by
    rw [hYX, Matrix.mul_smul, hZXY]
  have hXXX : X * (X * X) = 1 := by rw [← Matrix.mul_assoc, ← sq, ← pow_succ, hX]
  have hYYY : Y * (Y * Y) = 1 := by rw [← Matrix.mul_assoc, ← sq, ← pow_succ, hY]
  have hZZZ : Z * (Z * Z) = 1 := by rw [← Matrix.mul_assoc, ← sq, ← pow_succ, hZ]
  have hexp : (X + Y + Z) ^ 3 =
      (X * (X * X) + Y * (Y * Y) + Z * (Z * Z)) +
      (X * (X * Y) + X * (Y * X) + Y * (X * X)) +
      (X * (Y * Y) + Y * (X * Y) + Y * (Y * X)) +
      (Y * (Y * Z) + Y * (Z * Y) + Z * (Y * Y)) +
      (Y * (Z * Z) + Z * (Y * Z) + Z * (Z * Y)) +
      (Z * (Z * X) + Z * (X * Z) + X * (Z * Z)) +
      (Z * (X * X) + X * (Z * X) + X * (X * Z)) +
      (X * (Y * Z) + Y * (Z * X) + Z * (X * Y)) +
      (Y * (X * Z) + X * (Z * Y) + Z * (Y * X)) := by
    rw [pow_succ', sq]
    noncomm_ring
  rw [hexp, hXXX, hYYY, hZZZ, hXY0.left, hXY0.right, hYZ0.left, hYZ0.right,
      hZX0.left, hZX0.right, hYZX, hZXY, hYXZ, hXZY, hZYX]
  simp only [add_zero, ← Matrix.mul_assoc]
  have h3_1 : (1 : Square 3) + 1 + 1 = (3 : ℂ) • (1 : Square 3) := by
    have : (3 : ℂ) = 1 + 1 + 1 := by norm_num
    rw [this, add_smul, add_smul, one_smul]
  have h3_m : X * Y * Z + X * Y * Z + X * Y * Z = (3 : ℂ) • (X * Y * Z) := by
    have : (3 : ℂ) = 1 + 1 + 1 := by norm_num
    rw [this, add_smul, add_smul, one_smul]
  have h3_q : q • (X * Y * Z) + q • (X * Y * Z) + q • (X * Y * Z) =
      (3 * q) • (X * Y * Z) := by
    have : (3 * q : ℂ) = q + q + q := by ring
    rw [this, add_smul, add_smul]
  rw [h3_1, h3_m, h3_q, add_assoc]

private lemma scale_three_mul_six_add :
    (Complex.exp ((Real.pi : ℂ) / 18 * Complex.I) / (Real.sqrt (3 : ℕ) : ℂ)) ^ 3 *
      (6 + 3 * phase 3 ^ 2) = 1 := by
  rw [div_pow, exp_pi_div_18_cube, phase_three]
  have hsq3 : ((Real.sqrt (3 : ℕ) : ℂ)) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsqrt_ne : (Real.sqrt (3 : ℕ) : ℂ) ≠ 0 := by
    norm_num
  have hcube : ((Real.sqrt (3 : ℕ) : ℂ)) ^ 3 = 3 * (Real.sqrt (3 : ℕ) : ℂ) := by
    rw [pow_succ, hsq3]
  rw [hcube]
  have hnum : ((Real.sqrt 3 : ℂ) + Complex.I) / 2 *
      (6 + 3 * ((-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2) ^ 2) =
      3 * (Real.sqrt (3 : ℕ) : ℂ) := by
    have hsq3' : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hcast : (Real.sqrt (3 : ℕ) : ℂ) = (Real.sqrt 3 : ℂ) := by norm_num
    rw [hcast]
    have hw2 : ((-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2) ^ 2 =
        (-1 - (Real.sqrt 3 : ℂ) * Complex.I) / 2 := by
      ring_nf
      rw [Complex.I_sq, hsq3']
      ring
    rw [hw2]
    ring_nf
    rw [Complex.I_sq, hsq3']
    ring
  rw [div_mul_eq_mul_div, hnum]
  exact div_self (mul_ne_zero (by norm_num) hsqrt_ne)

private lemma weyl3_A2B2_cube : (clockMat 3 ^ 2 * shiftMat 3 ^ 2) ^ 3 = 1 := by
  set A := clockMat 3
  set B := shiftMat 3
  set w := phase 3
  have hA3 : A ^ 3 = 1 := clockMat_pow 3 (by omega)
  have hB3 : B ^ 3 = 1 := shiftMat_pow 3 (by omega)
  have hw3 : w ^ 3 = 1 := phase_pow_self 3 (by omega)
  have hcomm : ∀ p q, B ^ p * A ^ q = (w ^ (p * q)) • (A ^ q * B ^ p) :=
    shiftMat_pow_mul_clockMat_pow 3 (by omega)
  have hsq_step : (A ^ 2 * B ^ 2) * (A ^ 2 * B ^ 2) = w • (A * B) := by
    calc (A ^ 2 * B ^ 2) * (A ^ 2 * B ^ 2)
        = A ^ 2 * (B ^ 2 * A ^ 2) * B ^ 2 := by simp only [Matrix.mul_assoc]
      _ = A ^ 2 * ((w ^ 4) • (A ^ 2 * B ^ 2)) * B ^ 2 := by rw [hcomm 2 2]
      _ = (w ^ 4) • ((A ^ 2 * A ^ 2) * (B ^ 2 * B ^ 2)) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
      _ = w • (A * B) := by
          have hw4 : w ^ 4 = w := by rw [pow_succ, hw3, one_mul]
          have hA4 : A ^ 2 * A ^ 2 = A := by rw [← pow_add, show 2 + 2 = 3 + 1 by rfl, pow_succ, hA3, one_mul]
          have hB4 : B ^ 2 * B ^ 2 = B := by rw [← pow_add, show 2 + 2 = 3 + 1 by rfl, pow_succ, hB3, one_mul]
          rw [hw4, hA4, hB4]
  calc (A ^ 2 * B ^ 2) ^ 3
      = (A ^ 2 * B ^ 2) * (A ^ 2 * B ^ 2) * (A ^ 2 * B ^ 2) := by rw [pow_succ, sq]
    _ = (w • (A * B)) * (A ^ 2 * B ^ 2) := by rw [hsq_step]
    _ = w • (A * (B ^ 1 * A ^ 2) * B ^ 2) := by
        rw [Matrix.smul_mul, pow_one]; simp only [Matrix.mul_assoc]
    _ = w • (A * ((w ^ 2) • (A ^ 2 * B ^ 1)) * B ^ 2) := by rw [hcomm 1 2]
    _ = (w ^ 3) • ((A * A ^ 2) * (B * B ^ 2)) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, pow_one, ← pow_succ']
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        have hA3' : A * A ^ 2 = 1 := by rw [← pow_succ', hA3]
        have hB3' : B * B ^ 2 = 1 := by rw [← pow_succ', hB3]
        rw [hw3, hA3', hB3', one_mul, one_smul]

private lemma part3_pos :
    let Upos : Fin 3 → Square 3 := ![clockMat 3 ^ 2 * shiftMat 3 ^ 2, clockMat 3, shiftMat 3]
    (∀ k, IsUnitary (Upos k)) ∧ (∀ k, Upos k ^ 3 = 1) ∧
      (∀ l : Fin 3, fourierMat 3 18 Upos l ^ 3 = 1) := by
  intro Upos
  set A := clockMat 3
  set B := shiftMat 3
  set w := phase 3
  have hA_u : IsUnitary A := clockMat_isUnitary 3
  have hB_u : IsUnitary B := shiftMat_isUnitary 3 (by omega)
  have hA3 : A ^ 3 = 1 := clockMat_pow 3 (by omega)
  have hB3 : B ^ 3 = 1 := shiftMat_pow 3 (by omega)
  have hw3 : w ^ 3 = 1 := phase_pow_self 3 (by omega)
  have hwsum : 1 + w + w ^ 2 = 0 := by linear_combination phase_three_sq_add
  have hcomm : ∀ p q, B ^ p * A ^ q = (w ^ (p * q)) • (A ^ q * B ^ p) :=
    shiftMat_pow_mul_clockMat_pow 3 (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro k
    fin_cases k
    · exact isUnitary_mul (isUnitary_pow hA_u 2) (isUnitary_pow hB_u 2)
    · exact hA_u
    · exact hB_u
  · intro k
    fin_cases k
    · exact weyl3_A2B2_cube
    · exact hA3
    · exact hB3
  · intro l
    unfold fourierMat
    rw [Fin.sum_univ_three]
    simp only [Upos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Fin.val_zero, Fin.val_one, Fin.val_two,
      zero_mul, one_mul, pow_zero, one_smul]
    rw [smul_pow]
    set X : Square 3 := A ^ 2 * B ^ 2
    set Y : Square 3 := (w ^ l.val) • A
    set Z : Square 3 := (w ^ (2 * l.val)) • B
    have hX3 : X ^ 3 = 1 := weyl3_A2B2_cube
    have hY3 : Y ^ 3 = 1 := by
      simp only [Y, smul_pow, hA3]
      rw [← pow_mul, mul_comm l.val 3, pow_mul, hw3, one_pow, one_smul]
    have hZ3 : Z ^ 3 = 1 := by
      simp only [Z, smul_pow, hB3]
      rw [← pow_mul, mul_comm (2 * l.val) 3, pow_mul, hw3, one_pow, one_smul]
    have hYX : Y * X = w • (X * Y) := by
      simp only [X, Y, Matrix.smul_mul, Matrix.mul_smul]
      rw [smul_comm]
      congr 1
      have h1 : A * (A ^ 2 * B ^ 2) = B ^ 2 := by
        rw [← Matrix.mul_assoc, ← pow_succ', hA3, Matrix.one_mul]
      have h2 : A ^ 2 * B ^ 2 * A = (w ^ 2) • B ^ 2 := by
        calc A ^ 2 * B ^ 2 * A
            = A ^ 2 * (B ^ 2 * A ^ 1) := by rw [pow_one, Matrix.mul_assoc]
          _ = A ^ 2 * ((w ^ 2) • (A ^ 1 * B ^ 2)) := by rw [hcomm 2 1]
          _ = (w ^ 2) • ((A ^ 2 * A) * B ^ 2) := by
              rw [Matrix.mul_smul, pow_one, Matrix.mul_assoc]
          _ = (w ^ 2) • B ^ 2 := by rw [← pow_succ, hA3, Matrix.one_mul]
      rw [h1, h2, smul_smul, ← pow_succ', hw3, one_smul]
    have hZY : Z * Y = w • (Y * Z) := by
      simp only [Y, Z, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hBA : B * A = w • (A * B) := shiftMat_mul_clockMat 3 (by omega)
      rw [hBA, smul_smul]
      congr 1; ring
    have hXZ : X * Z = w • (Z * X) := by
      simp only [X, Z, Matrix.smul_mul, Matrix.mul_smul]
      rw [smul_comm]
      congr 1
      have h1 : A ^ 2 * B ^ 2 * B = A ^ 2 := by
        rw [Matrix.mul_assoc, ← pow_succ, hB3, Matrix.mul_one]
      have h2 : B * (A ^ 2 * B ^ 2) = (w ^ 2) • A ^ 2 := by
        calc B * (A ^ 2 * B ^ 2)
            = (B ^ 1 * A ^ 2) * B ^ 2 := by rw [pow_one, Matrix.mul_assoc]
          _ = ((w ^ 2) • (A ^ 2 * B ^ 1)) * B ^ 2 := by rw [hcomm 1 2]
          _ = (w ^ 2) • (A ^ 2 * (B * B ^ 2)) := by
              rw [Matrix.smul_mul, pow_one, Matrix.mul_assoc]
          _ = (w ^ 2) • A ^ 2 := by rw [← pow_succ', hB3, Matrix.mul_one]
      rw [h1, h2, smul_smul, ← pow_succ', hw3, one_smul]
    have hXYZ : X * Y * Z = (w ^ 2) • (1 : Square 3) := by
      simp only [X, Y, Z, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      have hwl : w ^ (2 * l.val) * w ^ l.val = 1 := by
        rw [← pow_add, show 2 * l.val + l.val = 3 * l.val by omega, pow_mul, hw3, one_pow]
      rw [hwl, one_smul]
      calc A ^ 2 * B ^ 2 * A * B
          = A ^ 2 * (B ^ 2 * A ^ 1) * B := by rw [pow_one]; simp only [Matrix.mul_assoc]
        _ = A ^ 2 * ((w ^ 2) • (A ^ 1 * B ^ 2)) * B := by rw [hcomm 2 1]
        _ = (w ^ 2) • ((A ^ 2 * A) * (B ^ 2 * B)) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, pow_one]; simp only [Matrix.mul_assoc]
        _ = (w ^ 2) • (1 : Square 3) := by
            rw [← pow_succ, hA3, ← pow_succ, hB3, Matrix.one_mul]
    have hcube := cube_sum_eq hw3 hwsum hX3 hY3 hZ3 hYX hZY hXZ
    rw [hXYZ, smul_smul, smul_smul] at hcube
    have hsimp : (3 : ℂ) • (1 : Square 3) + (3 * w ^ 2) • (1 : Square 3) +
        (3 * w * w ^ 2) • (1 : Square 3) = (6 + 3 * w ^ 2) • (1 : Square 3) := by
      rw [← add_smul, ← add_smul]
      congr 1
      have : w * w ^ 2 = 1 := by rw [← pow_succ', hw3]
      linear_combination 3 * this
    rw [hsimp] at hcube
    rw [hcube, smul_smul, Complex.ofReal_ofNat, scale_three_mul_six_add, one_smul]

private lemma part3_swap :
    let Uswap : Fin 3 → Square 3 := ![clockMat 3 ^ 2 * shiftMat 3 ^ 2, shiftMat 3, clockMat 3]
    (∀ k, IsUnitary (Uswap k)) ∧ (∀ k, Uswap k ^ 3 = 1) ∧
      (∀ l : Fin 3, fourierMat 3 18 Uswap l ^ 3 = 1) ∧
      ¬ PairSimilar (Uswap 1) (Uswap 2) (clockMat 3) (shiftMat 3) := by
  intro Uswap
  set A := clockMat 3
  set B := shiftMat 3
  set w := phase 3
  have hA_u : IsUnitary A := clockMat_isUnitary 3
  have hB_u : IsUnitary B := shiftMat_isUnitary 3 (by omega)
  have hA3 : A ^ 3 = 1 := clockMat_pow 3 (by omega)
  have hB3 : B ^ 3 = 1 := shiftMat_pow 3 (by omega)
  have hw3 : w ^ 3 = 1 := phase_pow_self 3 (by omega)
  have hw2_cube : (w ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hw3, one_pow]
  have hw2_sum : 1 + w ^ 2 + (w ^ 2) ^ 2 = 0 := by
    have hw4 : (w ^ 2) ^ 2 = w := by
      rw [← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_succ, hw3, one_mul]
    rw [hw4]
    linear_combination phase_three_sq_add
  have hcomm : ∀ p q, B ^ p * A ^ q = (w ^ (p * q)) • (A ^ q * B ^ p) :=
    shiftMat_pow_mul_clockMat_pow 3 (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k
    · exact isUnitary_mul (isUnitary_pow hA_u 2) (isUnitary_pow hB_u 2)
    · exact hB_u
    · exact hA_u
  · intro k
    fin_cases k
    · exact weyl3_A2B2_cube
    · exact hB3
    · exact hA3
  · intro l
    unfold fourierMat
    rw [Fin.sum_univ_three]
    simp only [Uswap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Fin.val_zero, Fin.val_one, Fin.val_two,
      zero_mul, one_mul, pow_zero, one_smul]
    rw [smul_pow]
    set X : Square 3 := A ^ 2 * B ^ 2
    set Y : Square 3 := (w ^ l.val) • B
    set Z : Square 3 := (w ^ (2 * l.val)) • A
    have hX3 : X ^ 3 = 1 := weyl3_A2B2_cube
    have hY3 : Y ^ 3 = 1 := by
      simp only [Y, smul_pow, hB3]
      rw [← pow_mul, mul_comm l.val 3, pow_mul, hw3, one_pow, one_smul]
    have hZ3 : Z ^ 3 = 1 := by
      simp only [Z, smul_pow, hA3]
      rw [← pow_mul, mul_comm (2 * l.val) 3, pow_mul, hw3, one_pow, one_smul]
    have hYX : Y * X = (w ^ 2) • (X * Y) := by
      simp only [X, Y, Matrix.smul_mul, Matrix.mul_smul]
      rw [smul_comm]
      congr 1
      have h1 : A ^ 2 * B ^ 2 * B = A ^ 2 := by
        rw [Matrix.mul_assoc, ← pow_succ, hB3, Matrix.mul_one]
      have h2 : B * (A ^ 2 * B ^ 2) = (w ^ 2) • A ^ 2 := by
        calc B * (A ^ 2 * B ^ 2)
            = (B ^ 1 * A ^ 2) * B ^ 2 := by rw [pow_one, Matrix.mul_assoc]
          _ = ((w ^ 2) • (A ^ 2 * B ^ 1)) * B ^ 2 := by rw [hcomm 1 2]
          _ = (w ^ 2) • (A ^ 2 * (B * B ^ 2)) := by
              rw [Matrix.smul_mul, pow_one, Matrix.mul_assoc]
          _ = (w ^ 2) • A ^ 2 := by rw [← pow_succ', hB3, Matrix.mul_one]
      rw [h1, h2]
    have hZY : Z * Y = (w ^ 2) • (Y * Z) := by
      simp only [Y, Z, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hAB : A * B = (w ^ 2) • (B * A) := by
        rw [shiftMat_mul_clockMat 3 (by omega), smul_smul, ← pow_succ, hw3, one_smul]
      rw [hAB, smul_smul]
      congr 1; ring
    have hXZ : X * Z = (w ^ 2) • (Z * X) := by
      simp only [X, Z, Matrix.smul_mul, Matrix.mul_smul]
      rw [smul_comm]
      congr 1
      have h1 : A * (A ^ 2 * B ^ 2) = B ^ 2 := by
        rw [← Matrix.mul_assoc, ← pow_succ', hA3, Matrix.one_mul]
      have h2 : A ^ 2 * B ^ 2 * A = (w ^ 2) • B ^ 2 := by
        calc A ^ 2 * B ^ 2 * A
            = A ^ 2 * (B ^ 2 * A ^ 1) := by rw [pow_one, Matrix.mul_assoc]
          _ = A ^ 2 * ((w ^ 2) • (A ^ 1 * B ^ 2)) := by rw [hcomm 2 1]
          _ = (w ^ 2) • ((A ^ 2 * A) * B ^ 2) := by
              rw [Matrix.mul_smul, pow_one, Matrix.mul_assoc]
          _ = (w ^ 2) • B ^ 2 := by rw [← pow_succ, hA3, Matrix.one_mul]
      rw [h1, h2]
    have hXYZ : X * Y * Z = 1 := by
      simp only [X, Y, Z, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      have hwl : w ^ (2 * l.val) * w ^ l.val = 1 := by
        rw [← pow_add, show 2 * l.val + l.val = 3 * l.val by omega, pow_mul, hw3, one_pow]
      rw [hwl, one_smul]
      calc A ^ 2 * B ^ 2 * B * A
          = A ^ 2 * (B ^ 2 * B) * A := by simp only [Matrix.mul_assoc]
        _ = A ^ 2 * A := by rw [← pow_succ, hB3, Matrix.mul_one]
        _ = 1 := by rw [← pow_succ, hA3]
    have hcube := cube_sum_eq hw2_cube hw2_sum hX3 hY3 hZ3 hYX hZY hXZ
    rw [hXYZ] at hcube
    have hsimp : (3 : ℂ) • (1 : Square 3) + (3 : ℂ) • (1 : Square 3) +
        (3 * w ^ 2) • (1 : Square 3) = (6 + 3 * w ^ 2) • (1 : Square 3) := by
      rw [← add_smul, ← add_smul]
      congr 1; ring
    rw [hsimp] at hcube
    rw [hcube, smul_smul, Complex.ofReal_ofNat, scale_three_mul_six_add, one_smul]
  · simp only [Uswap, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact not_pairSimilar_of_flipped (by omega) hB_u hA_u (shiftMat_mul_clockMat 3 (by omega))

private lemma cube_root_eisenstein {z : ℂ} (hz : z ^ 3 = 1) :
    ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * phase 3 := by
  have hfac : (z - 1) * (z - phase 3) * (z - phase 3 ^ 2) = 0 := by
    have hw3 : phase 3 ^ 3 = 1 := phase_pow_self 3 (by omega)
    have hwsum : phase 3 ^ 2 + phase 3 + 1 = 0 := phase_three_sq_add
    linear_combination hz - z ^ 2 * hwsum + z * (phase 3 * hwsum) - hw3
  rcases mul_eq_zero.mp hfac with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact ⟨1, 0, by simp [sub_eq_zero.mp h1]⟩
    · exact ⟨0, 1, by simp [sub_eq_zero.mp h2]⟩
  · refine ⟨-1, -1, ?_⟩
    have hz' : z = phase 3 ^ 2 := sub_eq_zero.mp h3
    rw [hz']
    push_cast
    linear_combination phase_three_sq_add

private lemma eisenstein_cube_impossible (x y : ℤ)
    (hx1 : x ^ 3 - 9 * x * y ^ 2 = 36) (hx2 : 3 * x ^ 2 * y - 3 * y ^ 3 = -12) : False := by
  have hnorm3 : (x ^ 2 + 3 * y ^ 2) ^ 3 = 1728 := by
    have hid : (x ^ 2 + 3 * y ^ 2) ^ 3 =
        (x ^ 3 - 9 * x * y ^ 2) ^ 2 + 3 * (3 * x ^ 2 * y - 3 * y ^ 3) ^ 2 := by ring
    rw [hid, hx1, hx2]
    norm_num
  have hnorm : x ^ 2 + 3 * y ^ 2 = 12 := by
    set z : ℤ := x ^ 2 + 3 * y ^ 2
    have hfac : (z - 12) * (z ^ 2 + 12 * z + 144) = 0 := by
      linear_combination hnorm3
    have hpos : 0 < z ^ 2 + 12 * z + 144 := by
      have : z ^ 2 + 12 * z + 144 = (z + 6) ^ 2 + 108 := by ring
      nlinarith only [this, sq_nonneg (z + 6)]
    have hz12 : z - 12 = 0 := (mul_eq_zero.mp hfac).resolve_right (ne_of_gt hpos)
    omega
  have hy_lo : -2 ≤ y := by nlinarith only [hnorm, sq_nonneg x]
  have hy_hi : y ≤ 2 := by nlinarith only [hnorm, sq_nonneg x]
  interval_cases y
  · have hx0 : x = 0 := by nlinarith only [hnorm]
    subst hx0; norm_num at hx1
  · have hxsq : x ^ 2 = 9 := by omega
    have hmul : x * (x ^ 2 - 9) = 36 := by linear_combination hx1
    rw [hxsq] at hmul; norm_num at hmul
  · have hx_lo : -3 ≤ x := by nlinarith only [hnorm]
    have hx_hi : x ≤ 3 := by nlinarith only [hnorm]
    interval_cases x <;> norm_num at hnorm
  · have hxsq : x ^ 2 = 9 := by omega
    have hmul : x * (x ^ 2 - 9) = 36 := by linear_combination hx1
    rw [hxsq] at hmul; norm_num at hmul
  · have hx0 : x = 0 := by nlinarith only [hnorm]
    subst hx0; norm_num at hx1

private lemma part3_scalar :
    ∀ c : Fin 3 → ℂ, (∀ k, c k ^ 3 = 1) →
      ¬ ∀ l : Fin 3,
        ((Complex.exp ((Real.pi : ℂ) / 18 * Complex.I) / (Real.sqrt 3 : ℂ)) *
          ∑ k : Fin 3, phase 3 ^ (k.val * l.val) * c k) ^ 3 = 1 := by
  intro c hc hall
  have h0 := hall 0
  simp only [Fin.val_zero, mul_zero, pow_zero, one_mul, Fin.sum_univ_three] at h0
  rcases cube_root_eisenstein (hc 0) with ⟨a0, b0, hc0⟩
  rcases cube_root_eisenstein (hc 1) with ⟨a1, b1, hc1⟩
  rcases cube_root_eisenstein (hc 2) with ⟨a2, b2, hc2⟩
  set s : ℂ := c 0 + c 1 + c 2
  have hs_form : s = ((a0 + a1 + a2 : ℤ) : ℂ) + ((b0 + b1 + b2 : ℤ) : ℂ) * phase 3 := by
    simp only [s, hc0, hc1, hc2]
    push_cast; ring
  have hs3 : s ^ 3 = 6 + 3 * phase 3 ^ 2 := by
    rw [mul_pow] at h0
    have hsc := scale_three_mul_six_add
    have hcast : (Real.sqrt (3 : ℕ) : ℂ) = (Real.sqrt 3 : ℂ) := by norm_num
    rw [hcast] at hsc
    set t := (Complex.exp ((Real.pi : ℂ) / 18 * Complex.I) / (Real.sqrt 3 : ℂ)) ^ 3
    calc s ^ 3 = 1 * s ^ 3 := (one_mul _).symm
      _ = ((6 + 3 * phase 3 ^ 2) * t) * s ^ 3 := by rw [mul_comm (6 + 3 * phase 3 ^ 2) t, hsc]
      _ = (6 + 3 * phase 3 ^ 2) * (t * s ^ 3) := by ring
      _ = 6 + 3 * phase 3 ^ 2 := by rw [h0, mul_one]
  set x : ℤ := 2 * (a0 + a1 + a2) - (b0 + b1 + b2)
  set y : ℤ := b0 + b1 + b2
  have h2s : 2 * s = (x : ℂ) + (y : ℂ) * (Real.sqrt 3 : ℂ) * Complex.I := by
    rw [hs_form, phase_three]
    simp only [x, y]
    push_cast; ring
  have h2s3 : (2 * s) ^ 3 = ((36 : ℝ) : ℂ) + ((-12 * Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
    have h8 : (2 * s) ^ 3 = 8 * s ^ 3 := by ring
    rw [h8, hs3, phase_three]
    have hsq3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    push_cast
    linear_combination (6 * Complex.I ^ 2) * hsq3 + 18 * Complex.I_sq
  have h2s3_xy : (2 * s) ^ 3 =
      (((x : ℝ) ^ 3 - 9 * (x : ℝ) * (y : ℝ) ^ 2 : ℝ) : ℂ) +
      (((3 * (x : ℝ) ^ 2 * (y : ℝ) - 3 * (y : ℝ) ^ 3) * Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
    rw [h2s]
    have hsq3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    push_cast
    linear_combination
      (3 * (x : ℂ) * (y : ℂ) ^ 2 * Complex.I ^ 2 +
       (y : ℂ) ^ 3 * (Real.sqrt 3 : ℂ) * Complex.I ^ 3) * hsq3 +
      (9 * (x : ℂ) * (y : ℂ) ^ 2 +
       3 * (y : ℂ) ^ 3 * (Real.sqrt 3 : ℂ) * Complex.I) * Complex.I_sq
  have heq : (((x : ℝ) ^ 3 - 9 * (x : ℝ) * (y : ℝ) ^ 2 : ℝ) : ℂ) +
      (((3 * (x : ℝ) ^ 2 * (y : ℝ) - 3 * (y : ℝ) ^ 3) * Real.sqrt 3 : ℝ) : ℂ) * Complex.I =
      ((36 : ℝ) : ℂ) + ((-12 * Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
    rw [← h2s3_xy, h2s3]
  have hreR : (x : ℝ) ^ 3 - 9 * (x : ℝ) * (y : ℝ) ^ 2 = 36 := by
    have h := congr_arg Complex.re heq
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero] at h
    exact h
  have himR : (3 * (x : ℝ) ^ 2 * (y : ℝ) - 3 * (y : ℝ) ^ 3) * Real.sqrt 3 = -12 * Real.sqrt 3 := by
    have h := congr_arg Complex.im heq
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add] at h
    exact h
  have hsqrt_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have himR' : 3 * (x : ℝ) ^ 2 * (y : ℝ) - 3 * (y : ℝ) ^ 3 = -12 :=
    mul_right_cancel₀ hsqrt_ne himR
  have hx1 : x ^ 3 - 9 * x * y ^ 2 = 36 := by exact_mod_cast hreR
  have hx2 : 3 * x ^ 2 * y - 3 * y ^ 3 = -12 := by exact_mod_cast himR'
  exact eisenstein_cube_impossible x y hx1 hx2

private lemma part3 :
    let Upos : Fin 3 → Square 3 := ![clockMat 3 ^ 2 * shiftMat 3 ^ 2, clockMat 3, shiftMat 3]
    let Uswap : Fin 3 → Square 3 := ![clockMat 3 ^ 2 * shiftMat 3 ^ 2, shiftMat 3, clockMat 3]
    ((∀ k, IsUnitary (Upos k)) ∧ (∀ k, Upos k ^ 3 = 1) ∧
     (∀ l : Fin 3, fourierMat 3 18 Upos l ^ 3 = 1)) ∧
    (∀ c : Fin 3 → ℂ, (∀ k, c k ^ 3 = 1) →
     ¬ ∀ l : Fin 3,
       ((Complex.exp ((Real.pi : ℂ) / 18 * Complex.I) / (Real.sqrt 3 : ℂ)) *
         ∑ k : Fin 3, phase 3 ^ (k.val * l.val) * c k) ^ 3 = 1) ∧
    ((∀ k, IsUnitary (Uswap k)) ∧ (∀ k, Uswap k ^ 3 = 1) ∧
     (∀ l : Fin 3, fourierMat 3 18 Uswap l ^ 3 = 1) ∧
     ¬ PairSimilar (Uswap 1) (Uswap 2) (clockMat 3) (shiftMat 3)) :=
  ⟨part3_pos, part3_scalar, part3_swap⟩

/-! ### Section 7: Clause (4) — Higher-order separation at `N = 4, r = 8` -/

private lemma part4_pos :
    let U4 : Fin 4 → Square 4 :=
      ![clockMat 4 ^ 2 * shiftMat 4 ^ 3, clockMat 4, shiftMat 4, clockMat 4 ^ 3 * shiftMat 4 ^ 2]
    (∀ k, IsUnitary (U4 k)) ∧ (∀ k, U4 k ^ 4 = 1) ∧
      (∀ l : Fin 4, fourierMat 4 8 U4 l ^ 4 = 1) := by
  intro U4
  set A := clockMat 4
  set B := shiftMat 4
  have hA_u : IsUnitary A := clockMat_isUnitary 4
  have hB_u : IsUnitary B := shiftMat_isUnitary 4 (by omega)
  have hA4 : A ^ 4 = 1 := clockMat_pow 4 (by omega)
  have hB4 : B ^ 4 = 1 := shiftMat_pow 4 (by omega)
  have hcomm : ∀ p q, B ^ p * A ^ q = (Complex.I ^ (p * q)) • (A ^ q * B ^ p) := by
    intro p q
    have h := shiftMat_pow_mul_clockMat_pow 4 (by omega) p q
    rwa [phase_four] at h
  have hA2B3_sq : (A ^ 2 * B ^ 3) ^ 2 = -(B ^ 2) := by
    rw [sq]
    calc A ^ 2 * B ^ 3 * (A ^ 2 * B ^ 3)
        = A ^ 2 * (B ^ 3 * A ^ 2) * B ^ 3 := by simp only [Matrix.mul_assoc]
      _ = A ^ 2 * ((Complex.I ^ 6) • (A ^ 2 * B ^ 3)) * B ^ 3 := by rw [hcomm 3 2]
      _ = (Complex.I ^ 6) • ((A ^ 2 * A ^ 2) * (B ^ 3 * B ^ 3)) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
      _ = -(B ^ 2) := by
          have hI6 : Complex.I ^ 6 = -1 := by
            have : Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 := by ring
            rw [this, Complex.I_sq]; norm_num
          have hAA : A ^ 2 * A ^ 2 = 1 := by rw [← pow_add, hA4]
          have hBB : B ^ 3 * B ^ 3 = B ^ 2 := by
            rw [← pow_add, show 3 + 3 = 4 + 2 by rfl, pow_add, hB4, Matrix.one_mul]
          rw [hI6, hAA, hBB, Matrix.one_mul, neg_smul, one_smul]
  have hA3B2_sq : (A ^ 3 * B ^ 2) ^ 2 = -(A ^ 2) := by
    rw [sq]
    calc A ^ 3 * B ^ 2 * (A ^ 3 * B ^ 2)
        = A ^ 3 * (B ^ 2 * A ^ 3) * B ^ 2 := by simp only [Matrix.mul_assoc]
      _ = A ^ 3 * ((Complex.I ^ 6) • (A ^ 3 * B ^ 2)) * B ^ 2 := by rw [hcomm 2 3]
      _ = (Complex.I ^ 6) • ((A ^ 3 * A ^ 3) * (B ^ 2 * B ^ 2)) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
      _ = -(A ^ 2) := by
          have hI6 : Complex.I ^ 6 = -1 := by
            have : Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 := by ring
            rw [this, Complex.I_sq]; norm_num
          have hAA : A ^ 3 * A ^ 3 = A ^ 2 := by
            rw [← pow_add, show 3 + 3 = 4 + 2 by rfl, pow_add, hA4, Matrix.one_mul]
          have hBB : B ^ 2 * B ^ 2 = 1 := by rw [← pow_add, hB4]
          rw [hI6, hAA, hBB, Matrix.mul_one, neg_smul, one_smul]
  refine ⟨?_, ?_, ?_⟩
  · intro k
    fin_cases k
    · exact isUnitary_mul (isUnitary_pow hA_u 2) (isUnitary_pow hB_u 3)
    · exact hA_u
    · exact hB_u
    · exact isUnitary_mul (isUnitary_pow hA_u 3) (isUnitary_pow hB_u 2)
  · intro k
    fin_cases k
    · change (A ^ 2 * B ^ 3) ^ 4 = 1
      have : (A ^ 2 * B ^ 3) ^ 4 = ((A ^ 2 * B ^ 3) ^ 2) ^ 2 := by rw [← pow_mul]
      rw [this, hA2B3_sq, neg_sq, ← pow_mul, hB4]
    · exact hA4
    · exact hB4
    · change (A ^ 3 * B ^ 2) ^ 4 = 1
      have : (A ^ 3 * B ^ 2) ^ 4 = ((A ^ 3 * B ^ 2) ^ 2) ^ 2 := by rw [← pow_mul]
      rw [this, hA3B2_sq, neg_sq, ← pow_mul, hA4]
  · intro l
    unfold fourierMat
    rw [Fin.sum_univ_four]
    have h3val : (3 : Fin 4).val = 3 := rfl
    simp only [U4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, Fin.val_zero, Fin.val_one,
      Fin.val_two, h3val, zero_mul, one_mul, pow_zero, one_smul, phase_four,
      Complex.ofReal_ofNat]
    rw [smul_pow]
    have hsc : (Complex.exp ((Real.pi : ℂ) / 8 * Complex.I) / (Real.sqrt (4 : ℕ) : ℂ)) ^ 4 =
        Complex.I / 16 := by
      rw [div_pow, exp_pi_div_8_pow_four]
      have hsqrt4 : (Real.sqrt (4 : ℕ) : ℂ) = 2 := by
        norm_num
      rw [hsqrt4]
      norm_num
    rw [hsc]
    set X : Square 4 := A ^ 2 * B ^ 3
    set Y : Square 4 := (Complex.I ^ l.val) • A
    set Z : Square 4 := (Complex.I ^ (2 * l.val)) • B
    set W : Square 4 := (Complex.I ^ (3 * l.val)) • (A ^ 3 * B ^ 2)
    have hI4 : Complex.I ^ 4 = 1 := by
      have : Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      rw [this, Complex.I_sq]; norm_num
    have hI4l : Complex.I ^ (4 * l.val) = 1 := by rw [pow_mul, hI4, one_pow]
    have hI6l : Complex.I ^ (6 * l.val) = Complex.I ^ (2 * l.val) := by
      rw [show 6 * l.val = 4 * l.val + 2 * l.val by omega, pow_add, hI4l, one_mul]
    have hI5l : Complex.I ^ (5 * l.val) = Complex.I ^ l.val := by
      rw [show 5 * l.val = 4 * l.val + l.val by omega, pow_add, hI4l, one_mul]
    have hXZ : X * Z + Z * X = 0 := by
      simp only [X, Z, Matrix.mul_smul, Matrix.smul_mul]
      rw [← smul_add]
      have h1 : A ^ 2 * B ^ 3 * B = A ^ 2 := by
        rw [Matrix.mul_assoc, ← pow_succ, hB4, Matrix.mul_one]
      have h2 : B * (A ^ 2 * B ^ 3) = -(A ^ 2) := by
        calc B * (A ^ 2 * B ^ 3)
            = (B ^ 1 * A ^ 2) * B ^ 3 := by rw [pow_one, Matrix.mul_assoc]
          _ = ((Complex.I ^ 2) • (A ^ 2 * B ^ 1)) * B ^ 3 := by rw [hcomm 1 2]
          _ = -(A ^ 2 * (B * B ^ 3)) := by
              rw [Complex.I_sq, neg_smul, one_smul, neg_mul, pow_one, Matrix.mul_assoc]
          _ = -(A ^ 2) := by rw [← pow_succ', hB4, Matrix.mul_one]
      rw [h1, h2, add_neg_cancel, smul_zero]
    have hYW : Y * W + W * Y = 0 := by
      simp only [Y, W, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      have h1 : A * (A ^ 3 * B ^ 2) = B ^ 2 := by
        rw [← Matrix.mul_assoc, ← pow_succ', hA4, Matrix.one_mul]
      have h2 : A ^ 3 * B ^ 2 * A = -(B ^ 2) := by
        calc A ^ 3 * B ^ 2 * A
            = A ^ 3 * (B ^ 2 * A ^ 1) := by rw [pow_one, Matrix.mul_assoc]
          _ = A ^ 3 * ((Complex.I ^ 2) • (A ^ 1 * B ^ 2)) := by rw [hcomm 2 1]
          _ = -((A ^ 3 * A) * B ^ 2) := by
              rw [Complex.I_sq, neg_smul, one_smul, mul_neg, pow_one, Matrix.mul_assoc]
          _ = -(B ^ 2) := by rw [← pow_succ, hA4, Matrix.one_mul]
      rw [h1, h2, mul_comm (Complex.I ^ (3 * l.val)) (Complex.I ^ l.val), ← smul_add,
          add_neg_cancel, smul_zero]
    have hXXZZ : X * X + Z * Z = 0 := by
      have hXX : X * X = -(B ^ 2) := by rw [← sq]; exact hA2B3_sq
      have hZZ : Z * Z = B ^ 2 := by
        simp only [Z, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [← pow_add, show 2 * l.val + 2 * l.val = 4 * l.val by omega, hI4l, one_smul, ← sq]
      rw [hXX, hZZ, neg_add_cancel]
    have hYYWW : Y * Y + W * W = 0 := by
      have hYY : Y * Y = (Complex.I ^ (2 * l.val)) • (A ^ 2) := by
        simp only [Y]
        rw [← sq, smul_pow, ← pow_mul, mul_comm l.val 2]
      have hWW : W * W = -((Complex.I ^ (2 * l.val)) • (A ^ 2)) := by
        simp only [W]
        rw [← sq, smul_pow, ← pow_mul, show 3 * l.val * 2 = 6 * l.val by omega, hI6l,
            hA3B2_sq, smul_neg]
      rw [hYY, hWW, add_neg_cancel]
    have hXY : X * Y + Y * X = (Complex.I ^ l.val * (1 - Complex.I)) • (A ^ 3 * B ^ 3) := by
      simp only [X, Y, Matrix.mul_smul, Matrix.smul_mul]
      have h1 : A ^ 2 * B ^ 3 * A = (-Complex.I) • (A ^ 3 * B ^ 3) := by
        calc A ^ 2 * B ^ 3 * A
            = A ^ 2 * (B ^ 3 * A ^ 1) := by rw [pow_one, Matrix.mul_assoc]
          _ = A ^ 2 * ((Complex.I ^ 3) • (A ^ 1 * B ^ 3)) := by rw [hcomm 3 1]
          _ = (Complex.I ^ 3) • ((A ^ 2 * A) * B ^ 3) := by
              rw [Matrix.mul_smul, pow_one, Matrix.mul_assoc]
          _ = (-Complex.I) • (A ^ 3 * B ^ 3) := by
              have hI3 : Complex.I ^ 3 = -Complex.I := by
                rw [pow_succ, Complex.I_sq]; ring
              rw [hI3, ← pow_succ]
      have h2 : A * (A ^ 2 * B ^ 3) = A ^ 3 * B ^ 3 := by
        rw [← Matrix.mul_assoc, ← pow_succ']
      rw [h1, h2, smul_smul, ← add_smul]
      congr 1; ring
    have hZW : Z * W + W * Z = (Complex.I ^ l.val * (1 - Complex.I)) • (A ^ 3 * B ^ 3) := by
      simp only [Z, W, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      have h1 : B * (A ^ 3 * B ^ 2) = (-Complex.I) • (A ^ 3 * B ^ 3) := by
        calc B * (A ^ 3 * B ^ 2)
            = (B ^ 1 * A ^ 3) * B ^ 2 := by rw [pow_one, Matrix.mul_assoc]
          _ = ((Complex.I ^ 3) • (A ^ 3 * B ^ 1)) * B ^ 2 := by rw [hcomm 1 3]
          _ = (Complex.I ^ 3) • (A ^ 3 * (B * B ^ 2)) := by
              rw [Matrix.smul_mul, pow_one, Matrix.mul_assoc]
          _ = (-Complex.I) • (A ^ 3 * B ^ 3) := by
              have hI3 : Complex.I ^ 3 = -Complex.I := by
                rw [pow_succ, Complex.I_sq]; ring
              rw [hI3, ← pow_succ']
      have h2 : A ^ 3 * B ^ 2 * B = A ^ 3 * B ^ 3 := by
        rw [Matrix.mul_assoc, ← pow_succ]
      rw [h1, h2, smul_smul, ← add_smul]
      have hp : Complex.I ^ (3 * l.val) * Complex.I ^ (2 * l.val) = Complex.I ^ l.val := by
        rw [← pow_add, show 3 * l.val + 2 * l.val = 5 * l.val by omega, hI5l]
      have hp' : Complex.I ^ (2 * l.val) * Complex.I ^ (3 * l.val) = Complex.I ^ l.val := by
        rw [mul_comm, hp]
      rw [hp, hp']
      congr 1; ring
    have hXW : X * W + W * X = (Complex.I ^ (3 * l.val) * (1 + Complex.I)) • (A * B) := by
      simp only [X, W, Matrix.mul_smul, Matrix.smul_mul]
      have h1 : A ^ 2 * B ^ 3 * (A ^ 3 * B ^ 2) = Complex.I • (A * B) := by
        calc A ^ 2 * B ^ 3 * (A ^ 3 * B ^ 2)
            = A ^ 2 * (B ^ 3 * A ^ 3) * B ^ 2 := by simp only [Matrix.mul_assoc]
          _ = A ^ 2 * ((Complex.I ^ 9) • (A ^ 3 * B ^ 3)) * B ^ 2 := by rw [hcomm 3 3]
          _ = (Complex.I ^ 9) • ((A ^ 2 * A ^ 3) * (B ^ 3 * B ^ 2)) := by
              rw [Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
          _ = Complex.I • (A * B) := by
              have hI9 : Complex.I ^ 9 = Complex.I := by
                rw [show 9 = 4 * 2 + 1 by rfl, pow_succ, pow_mul, hI4, one_pow, one_mul]
              have hA5 : A ^ 2 * A ^ 3 = A := by
                rw [← pow_add, show 2 + 3 = 4 + 1 by rfl, pow_succ, hA4, one_mul]
              have hB5 : B ^ 3 * B ^ 2 = B := by
                rw [← pow_add, show 3 + 2 = 4 + 1 by rfl, pow_succ, hB4, one_mul]
              rw [hI9, hA5, hB5]
      have h2 : A ^ 3 * B ^ 2 * (A ^ 2 * B ^ 3) = A * B := by
        calc A ^ 3 * B ^ 2 * (A ^ 2 * B ^ 3)
            = A ^ 3 * (B ^ 2 * A ^ 2) * B ^ 3 := by simp only [Matrix.mul_assoc]
          _ = A ^ 3 * ((Complex.I ^ 4) • (A ^ 2 * B ^ 2)) * B ^ 3 := by rw [hcomm 2 2]
          _ = (Complex.I ^ 4) • ((A ^ 3 * A ^ 2) * (B ^ 2 * B ^ 3)) := by
              rw [Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
          _ = A * B := by
              have hA5 : A ^ 3 * A ^ 2 = A := by
                rw [← pow_add, show 3 + 2 = 4 + 1 by rfl, pow_succ, hA4, one_mul]
              have hB5 : B ^ 2 * B ^ 3 = B := by
                rw [← pow_add, show 2 + 3 = 4 + 1 by rfl, pow_succ, hB4, one_mul]
              rw [hI4, hA5, hB5, one_smul]
      rw [h1, h2, smul_smul, ← add_smul]
      congr 1; ring
    have hYZ : Y * Z + Z * Y = (Complex.I ^ (3 * l.val) * (1 + Complex.I)) • (A * B) := by
      simp only [Y, Z, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      have hBA : B * A = Complex.I • (A * B) := by
        have h := shiftMat_mul_clockMat 4 (by omega)
        rwa [phase_four] at h
      rw [hBA, smul_smul, ← add_smul]
      have hp : Complex.I ^ (2 * l.val) * Complex.I ^ l.val = Complex.I ^ (3 * l.val) := by
        rw [← pow_add, show 2 * l.val + l.val = 3 * l.val by omega]
      have hp' : Complex.I ^ l.val * Complex.I ^ (2 * l.val) = Complex.I ^ (3 * l.val) := by
        rw [mul_comm, hp]
      rw [hp, hp']
      congr 1; ring
    set α : ℂ := 2 * Complex.I ^ l.val * (1 - Complex.I)
    set β : ℂ := 2 * Complex.I ^ (3 * l.val) * (1 + Complex.I)
    set P : Square 4 := A ^ 3 * B ^ 3
    set Q : Square 4 := A * B
    have hM2 : (X + Y + Z + W) ^ 2 = α • P + β • Q := by
      have hexp : (X + Y + Z + W) ^ 2 =
          (X * X + Z * Z) + (Y * Y + W * W) + (X * Z + Z * X) + (Y * W + W * Y) +
          ((X * Y + Y * X) + (Z * W + W * Z)) + ((X * W + W * X) + (Y * Z + Z * Y)) := by
        rw [sq]; noncomm_ring
      rw [hexp, hXXZZ, hYYWW, hXZ, hYW, hXY, hZW, hXW, hYZ]
      simp only [zero_add, ← add_smul]
      congr 1
      · congr 1; simp only [α]; ring
      · congr 1; simp only [β]; ring
    have hPP : P * P = Complex.I • (A ^ 2 * B ^ 2) := by
      calc A ^ 3 * B ^ 3 * (A ^ 3 * B ^ 3)
          = A ^ 3 * (B ^ 3 * A ^ 3) * B ^ 3 := by simp only [Matrix.mul_assoc]
        _ = A ^ 3 * ((Complex.I ^ 9) • (A ^ 3 * B ^ 3)) * B ^ 3 := by rw [hcomm 3 3]
        _ = (Complex.I ^ 9) • ((A ^ 3 * A ^ 3) * (B ^ 3 * B ^ 3)) := by
            rw [Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
        _ = Complex.I • (A ^ 2 * B ^ 2) := by
            have hI9 : Complex.I ^ 9 = Complex.I := by
              rw [show 9 = 4 * 2 + 1 by rfl, pow_succ, pow_mul, hI4, one_pow, one_mul]
            have hA6 : A ^ 3 * A ^ 3 = A ^ 2 := by
              rw [← pow_add, show 3 + 3 = 4 + 2 by rfl, pow_add, hA4, Matrix.one_mul]
            have hB6 : B ^ 3 * B ^ 3 = B ^ 2 := by
              rw [← pow_add, show 3 + 3 = 4 + 2 by rfl, pow_add, hB4, Matrix.one_mul]
            rw [hI9, hA6, hB6]
    have hQQ : Q * Q = Complex.I • (A ^ 2 * B ^ 2) := by
      have hBA : B * A = Complex.I • (A * B) := by
        have h := shiftMat_mul_clockMat 4 (by omega)
        rwa [phase_four] at h
      calc A * B * (A * B)
          = A * (B * A) * B := by simp only [Matrix.mul_assoc]
        _ = A * (Complex.I • (A * B)) * B := by rw [hBA]
        _ = Complex.I • ((A * A) * (B * B)) := by
            rw [Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
        _ = Complex.I • (A ^ 2 * B ^ 2) := by rw [← sq, ← sq]
    have hPQ : P * Q = (-Complex.I) • (1 : Square 4) := by
      calc A ^ 3 * B ^ 3 * (A * B)
          = A ^ 3 * (B ^ 3 * A ^ 1) * B := by rw [pow_one]; simp only [Matrix.mul_assoc]
        _ = A ^ 3 * ((Complex.I ^ 3) • (A ^ 1 * B ^ 3)) * B := by rw [hcomm 3 1]
        _ = (Complex.I ^ 3) • ((A ^ 3 * A) * (B ^ 3 * B)) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, pow_one]; simp only [Matrix.mul_assoc]
        _ = (-Complex.I) • (1 : Square 4) := by
            have hI3 : Complex.I ^ 3 = -Complex.I := by
              rw [pow_succ, Complex.I_sq]; ring
            rw [hI3, ← pow_succ, hA4, ← pow_succ, hB4, Matrix.one_mul]
    have hQP : Q * P = (-Complex.I) • (1 : Square 4) := by
      calc A * B * (A ^ 3 * B ^ 3)
          = A * (B ^ 1 * A ^ 3) * B ^ 3 := by rw [pow_one]; simp only [Matrix.mul_assoc]
        _ = A * ((Complex.I ^ 3) • (A ^ 3 * B ^ 1)) * B ^ 3 := by rw [hcomm 1 3]
        _ = (Complex.I ^ 3) • ((A * A ^ 3) * (B * B ^ 3)) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, pow_one]; simp only [Matrix.mul_assoc]
        _ = (-Complex.I) • (1 : Square 4) := by
            have hI3 : Complex.I ^ 3 = -Complex.I := by
              rw [pow_succ, Complex.I_sq]; ring
            rw [hI3, ← pow_succ', hA4, ← pow_succ', hB4, Matrix.one_mul]
    have hα2β2 : α ^ 2 + β ^ 2 = 0 := by
      simp only [α, β]
      have h1 : (Complex.I ^ l.val) ^ 2 = Complex.I ^ (2 * l.val) := by
        rw [← pow_mul, mul_comm]
      have h2 : (Complex.I ^ (3 * l.val)) ^ 2 = Complex.I ^ (2 * l.val) := by
        rw [← pow_mul, show 3 * l.val * 2 = 6 * l.val by omega, hI6l]
      calc (2 * Complex.I ^ l.val * (1 - Complex.I)) ^ 2 +
            (2 * Complex.I ^ (3 * l.val) * (1 + Complex.I)) ^ 2
          = 4 * (Complex.I ^ l.val) ^ 2 * (1 - 2 * Complex.I + Complex.I ^ 2) +
            4 * (Complex.I ^ (3 * l.val)) ^ 2 * (1 + 2 * Complex.I + Complex.I ^ 2) := by ring
        _ = 4 * Complex.I ^ (2 * l.val) * (-2 * Complex.I) +
            4 * Complex.I ^ (2 * l.val) * (2 * Complex.I) := by
            rw [h1, h2, Complex.I_sq]; ring
        _ = 0 := by ring
    have hαβ : α * β = 8 := by
      simp only [α, β]
      have h1 : Complex.I ^ l.val * Complex.I ^ (3 * l.val) = 1 := by
        rw [← pow_add, show l.val + 3 * l.val = 4 * l.val by omega, hI4l]
      calc (2 * Complex.I ^ l.val * (1 - Complex.I)) *
            (2 * Complex.I ^ (3 * l.val) * (1 + Complex.I))
          = 4 * (Complex.I ^ l.val * Complex.I ^ (3 * l.val)) * (1 - Complex.I ^ 2) := by ring
        _ = 8 := by rw [h1, Complex.I_sq]; norm_num
    have hM4 : (X + Y + Z + W) ^ 4 = (-16 * Complex.I) • (1 : Square 4) := by
      have hp4 : (X + Y + Z + W) ^ 4 = ((X + Y + Z + W) ^ 2) ^ 2 := by rw [← pow_mul]
      rw [hp4, hM2, sq, add_mul, mul_add, mul_add]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hPP, hQQ, hPQ, hQP, ← mul_assoc]
      have h1 : (α * α * Complex.I) • (A ^ 2 * B ^ 2) +
          (β * β * Complex.I) • (A ^ 2 * B ^ 2) = 0 := by
        rw [← add_smul]
        have : α * α * Complex.I + β * β * Complex.I = (α ^ 2 + β ^ 2) * Complex.I := by ring
        rw [this, hα2β2, zero_mul, zero_smul]
      have h2 : (α * β * -Complex.I) • (1 : Square 4) +
          (β * α * -Complex.I) • (1 : Square 4) = (-16 * Complex.I) • (1 : Square 4) := by
        rw [← add_smul, mul_comm β α, hαβ]
        congr 1; ring
      calc (α * α * Complex.I) • (A ^ 2 * B ^ 2) + (β * α * -Complex.I) • (1 : Square 4) +
            ((α * β * -Complex.I) • (1 : Square 4) + (β * β * Complex.I) • (A ^ 2 * B ^ 2))
          = ((α * α * Complex.I) • (A ^ 2 * B ^ 2) + (β * β * Complex.I) • (A ^ 2 * B ^ 2)) +
            ((α * β * -Complex.I) • (1 : Square 4) + (β * α * -Complex.I) • (1 : Square 4)) := by
            abel
        _ = (-16 * Complex.I) • (1 : Square 4) := by rw [h1, h2, zero_add]
    rw [hM4, smul_smul]
    have hfinal : Complex.I / 16 * (-16 * Complex.I) = 1 := by
      have : Complex.I / 16 * (-16 * Complex.I) = -(Complex.I ^ 2) := by ring
      rw [this, Complex.I_sq]; norm_num
    rw [hfinal, one_smul]

private lemma fourth_root_gauss {z : ℂ} (hz : z ^ 4 = 1) :
    ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * Complex.I := by
  have hfac : (z - 1) * (z + 1) * (z - Complex.I) * (z + Complex.I) = 0 := by
    linear_combination hz - (z ^ 2 - 1) * Complex.I_sq
  rcases mul_eq_zero.mp hfac with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact ⟨1, 0, by simp [sub_eq_zero.mp h1]⟩
      · exact ⟨-1, 0, by simp [eq_neg_of_add_eq_zero_left h2]⟩
    · exact ⟨0, 1, by simp [sub_eq_zero.mp h3]⟩
  · exact ⟨0, -1, by simp [eq_neg_of_add_eq_zero_left h4]⟩

private lemma gauss_fourth_impossible (a b : ℤ)
    (hre : a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4 = 0)
    (him : 4 * a ^ 3 * b - 4 * a * b ^ 3 = -16) : False := by
  have hnorm4 : (a ^ 2 + b ^ 2) ^ 4 = 256 := by
    have hid : (a ^ 2 + b ^ 2) ^ 4 =
        (a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4) ^ 2 + (4 * a ^ 3 * b - 4 * a * b ^ 3) ^ 2 := by
      ring
    rw [hid, hre, him]
    norm_num
  have hnorm : a ^ 2 + b ^ 2 = 4 := by
    set z : ℤ := a ^ 2 + b ^ 2
    have hfac : (z - 4) * ((z + 4) * (z ^ 2 + 16)) = 0 := by
      linear_combination hnorm4
    have hpos : 0 < (z + 4) * (z ^ 2 + 16) := by
      have hz0 : 0 ≤ z := by positivity
      nlinarith only [hz0, sq_nonneg z]
    have hz4 : z - 4 = 0 := (mul_eq_zero.mp hfac).resolve_right (ne_of_gt hpos)
    omega
  have hb_lo : -2 ≤ b := by nlinarith only [hnorm, sq_nonneg a]
  have hb_hi : b ≤ 2 := by nlinarith only [hnorm, sq_nonneg a]
  interval_cases b
  · have ha0 : a = 0 := by nlinarith only [hnorm]
    subst ha0; norm_num at him
  · have ha_lo : -2 ≤ a := by nlinarith only [hnorm]
    have ha_hi : a ≤ 2 := by nlinarith only [hnorm]
    interval_cases a <;> norm_num at hnorm
  · norm_num at him
  · have ha_lo : -2 ≤ a := by nlinarith only [hnorm]
    have ha_hi : a ≤ 2 := by nlinarith only [hnorm]
    interval_cases a <;> norm_num at hnorm
  · have ha0 : a = 0 := by nlinarith only [hnorm]
    subst ha0; norm_num at him

private lemma part4_scalar :
    ∀ c : Fin 4 → ℂ, (∀ k, c k ^ 4 = 1) →
      ¬ ∀ l : Fin 4,
        ((Complex.exp ((Real.pi : ℂ) / 8 * Complex.I) / (Real.sqrt 4 : ℂ)) *
          ∑ k : Fin 4, phase 4 ^ (k.val * l.val) * c k) ^ 4 = 1 := by
  intro c hc hall
  have h0 := hall 0
  simp only [Fin.val_zero, mul_zero, pow_zero, one_mul, Fin.sum_univ_four] at h0
  rcases fourth_root_gauss (hc 0) with ⟨a0, b0, hc0⟩
  rcases fourth_root_gauss (hc 1) with ⟨a1, b1, hc1⟩
  rcases fourth_root_gauss (hc 2) with ⟨a2, b2, hc2⟩
  rcases fourth_root_gauss (hc 3) with ⟨a3, b3, hc3⟩
  set s : ℂ := c 0 + c 1 + c 2 + c 3
  set a : ℤ := a0 + a1 + a2 + a3
  set b : ℤ := b0 + b1 + b2 + b3
  have hs_form : s = (a : ℂ) + (b : ℂ) * Complex.I := by
    simp only [s, a, b, hc0, hc1, hc2, hc3]
    push_cast; ring
  have hs4 : s ^ 4 = ((0 : ℝ) : ℂ) + ((-16 : ℝ) : ℂ) * Complex.I := by
    rw [mul_pow, div_pow, exp_pi_div_8_pow_four] at h0
    have hsqrt4 : (Real.sqrt 4 : ℂ) = 2 := by norm_num
    rw [hsqrt4] at h0
    have h16 : (Complex.I / (2 : ℂ) ^ 4) * s ^ 4 = 1 := h0
    push_cast
    linear_combination (-16 * Complex.I) * h16 + (s ^ 4) * Complex.I_sq
  have hs4_ab : s ^ 4 =
      (((a : ℝ) ^ 4 - 6 * (a : ℝ) ^ 2 * (b : ℝ) ^ 2 + (b : ℝ) ^ 4 : ℝ) : ℂ) +
      (((4 * (a : ℝ) ^ 3 * (b : ℝ) - 4 * (a : ℝ) * (b : ℝ) ^ 3 : ℝ) : ℂ)) * Complex.I := by
    rw [hs_form]
    push_cast
    linear_combination
      (6 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 + 4 * (a : ℂ) * (b : ℂ) ^ 3 * Complex.I +
       (b : ℂ) ^ 4 * (Complex.I ^ 2 - 1)) * Complex.I_sq
  have heq : (((a : ℝ) ^ 4 - 6 * (a : ℝ) ^ 2 * (b : ℝ) ^ 2 + (b : ℝ) ^ 4 : ℝ) : ℂ) +
      (((4 * (a : ℝ) ^ 3 * (b : ℝ) - 4 * (a : ℝ) * (b : ℝ) ^ 3 : ℝ) : ℂ)) * Complex.I =
      ((0 : ℝ) : ℂ) + ((-16 : ℝ) : ℂ) * Complex.I := by
    rw [← hs4_ab, hs4]
  have hre : a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4 = 0 := by
    have h := congr_arg Complex.re heq
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero] at h
    exact_mod_cast h
  have him : 4 * a ^ 3 * b - 4 * a * b ^ 3 = -16 := by
    have h := congr_arg Complex.im heq
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add] at h
    exact_mod_cast h
  exact gauss_fourth_impossible a b hre him

private lemma part4 :
    let U4 : Fin 4 → Square 4 :=
      ![clockMat 4 ^ 2 * shiftMat 4 ^ 3, clockMat 4, shiftMat 4, clockMat 4 ^ 3 * shiftMat 4 ^ 2]
    ((∀ k, IsUnitary (U4 k)) ∧ (∀ k, U4 k ^ 4 = 1) ∧
     (∀ l : Fin 4, fourierMat 4 8 U4 l ^ 4 = 1)) ∧
    (∀ c : Fin 4 → ℂ, (∀ k, c k ^ 4 = 1) →
     ¬ ∀ l : Fin 4,
       ((Complex.exp ((Real.pi : ℂ) / 8 * Complex.I) / (Real.sqrt 4 : ℂ)) *
         ∑ k : Fin 4, phase 4 ^ (k.val * l.val) * c k) ^ 4 = 1) :=
  ⟨part4_pos, part4_scalar⟩

end OMA.Proof_mo_328488_c2

theorem OMA.solution : type_of% @OMA.S_mo_328488_c2.main :=
  ⟨OMA.Proof_mo_328488_c2.part1a,
   OMA.Proof_mo_328488_c2.part1b,
   OMA.Proof_mo_328488_c2.part2a,
   OMA.Proof_mo_328488_c2.part2b,
   OMA.Proof_mo_328488_c2.part2c,
   OMA.Proof_mo_328488_c2.part3,
   OMA.Proof_mo_328488_c2.part4⟩
