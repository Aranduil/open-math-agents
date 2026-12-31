import OMAStatements.S_oeis_a358982_c2

-- Credit: @pankajarm

open OMA.S_oeis_a358982_c2

private theorem ds_step (n : ℕ) : digitSum n = n % 10 + digitSum (n / 10) := by
  by_cases h : n = 0
  · subst n
    rfl
  · unfold digitSum
    conv_lhs => rw [Nat.digits_eq_cons_digits_div (h := by decide) (w := h)]
    rfl

private theorem ds_split (k a b : ℕ) (ha : a < 10 ^ k) :
    digitSum (a + 10 ^ k * b) = digitSum a + digitSum b := by
  induction k generalizing a with
  | zero =>
    have : a = 0 := by simpa using ha
    subst a
    simp only [pow_zero, one_mul, zero_add, show digitSum 0 = 0 by rfl]
  | succ k ih =>
    rw [pow_succ'] at ha ⊢
    have ha' : a / 10 < 10 ^ k := by omega
    have he : (10 * 10 ^ k) * b = 10 * (10 ^ k * b) := by ring
    rw [he, ds_step (a + _), Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ (by decide : 0 < 10), ih _ ha', ← Nat.add_assoc,
      ← ds_step a]

private theorem ds_nines (k : ℕ) : digitSum (10 ^ k - 1) = 9 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hp : 0 < (10 : ℕ) ^ k := by positivity
    have he : 10 ^ (k + 1) - 1 = 9 + 10 * (10 ^ k - 1) := by
      rw [pow_succ']
      omega
    rw [he]
    change digitSum (9 + 10 ^ 1 * (10 ^ k - 1)) = _
    rw [ds_split 1 9 (10 ^ k - 1) (by decide)]
    change 9 + digitSum (10 ^ k - 1) = _
    rw [ih]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a358982_c2.main := by
  intro C hf
  obtain ⟨M, hM⟩ := (hf.image digitSum).bddAbove
  let k := C + M + 135
  let B := 10 ^ k
  have hB : 1000 ≤ B := by
    exact Nat.pow_le_pow_right (by decide : 0 < 10) (show 3 ≤ k by dsimp [k]; omega)
  have step (a b : ℕ) (ha : a < B) :
      digitSum (a + B * b) = digitSum a + digitSum b := ds_split k a b ha
  let X := 3 + B * (3 + B * ((B - 1) + B * (2 + B * 3)))
  let Y := 27 + B * (81 + B * (54 + B * (54 + B * (225 + B * (198 +
      B * (53 + B * (198 + B * (225 + B * (54 + B * (54 + B * (81 + B * 27)))))))))))
  have hX : digitSum X = 11 + 9 * k := by
    dsimp only [X]
    rw [step 3 _ (by omega), step 3 _ (by omega), step (B - 1) _ (by omega),
      step 2 _ (by omega)]
    change 3 + (3 + (digitSum (10 ^ k - 1) + (2 + 3))) = _
    rw [ds_nines]
    omega
  have hcube : X ^ 3 = Y := by
    have hx : (X : ℤ) = 3 + 3 * B - (B : ℤ) ^ 2 + 3 * (B : ℤ) ^ 3 +
        3 * (B : ℤ) ^ 4 := by
      dsimp only [X]
      push_cast [Nat.cast_sub (show 1 ≤ B by omega)]
      ring
    have he : (X : ℤ) ^ 3 = (Y : ℤ) := by
      rw [hx]
      dsimp only [Y]
      push_cast
      ring
    apply (Nat.cast_injective (R := ℤ))
    rw [Nat.cast_pow]
    exact he
  have hY : digitSum Y = 134 := by
    dsimp only [Y]
    rw [step 27 _ (by omega), step 81 _ (by omega), step 54 _ (by omega),
      step 54 _ (by omega), step 225 _ (by omega), step 198 _ (by omega),
      step 53 _ (by omega), step 198 _ (by omega), step 225 _ (by omega),
      step 54 _ (by omega), step 54 _ (by omega), step 81 _ (by omega)]
    decide
  have hmod : X % 10 = 3 := by
    have hk : k = (C + M + 134) + 1 := rfl
    have hd : 10 ∣ B := by
      change 10 ∣ 10 ^ k
      rw [hk, pow_succ']
      exact dvd_mul_right _ _
    dsimp only [X]
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd _)]
  have hmem : X ∈ {x : ℕ | x % 10 = 3 ∧ C < digitSum x ∧ digitSum (x ^ 3) = 134 ∧
      digitSum (x ^ 3) < digitSum x} := by
    change X % 10 = 3 ∧ C < digitSum X ∧ digitSum (X ^ 3) = 134 ∧ _
    rw [hmod, hcube, hY, hX]
    dsimp [k]
    omega
  have hbound : digitSum X ≤ M := hM ⟨X, hmem, rfl⟩
  rw [hX] at hbound
  dsimp [k] at hbound
  omega
