import OMAStatements.S_oeis_a002742

-- Credit: KoaOkano with OpenAI Codex.
open Finset PowerSeries OMA.S_oeis_a002742

private def W (j : ℕ) : ℕ := if j = 0 then 0 else if j % 2 = 1 then 2 * j.factorial else 2 * (j - 1).factorial
private def B (n : ℕ) : ℕ := ∑ j ∈ range (n + 1), n.choose j * W j

private lemma shifted (n m : ℕ) : ∃ z : ℤ, a (n + m) - (-1 : ℚ) ^ m * a n = (m : ℚ) * z := by
  have bform (k : ℕ) : a k = -(-1 : ℚ) ^ k * (B k : ℚ) := by
    rw [a, egf, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
    simp only [coeff_mk, B, Nat.cast_sum, Nat.cast_mul, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hjn : j ≤ k := by simpa using mem_range.mp hj
    have cw : (j.factorial : ℚ) * coeff j G = -(-1 : ℚ) ^ j * (W j : ℚ) := by
      cases j with
      | zero => norm_num [G, W]
      | succ i =>
        by_cases ho : (i + 1) % 2 = 1
        · simp [G, W, ho, (Nat.odd_iff.mpr ho).neg_one_pow, mul_comm]
        · have : (i : ℚ) + 1 ≠ 0 := by positivity
          have he : Even (i + 1) := Nat.even_iff.mpr (by omega)
          simp [G, W, ho, he.neg_one_pow, Nat.factorial_succ]; field_simp
    have fac : (k.factorial : ℚ) = (k.choose j : ℚ) * j.factorial * (k - j).factorial := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hjn).symm
    have sign : (-1 : ℚ) ^ k = (-1 : ℚ) ^ j * (-1 : ℚ) ^ (k - j) := by rw [← pow_add, Nat.add_sub_of_le hjn]
    calc _ = (k.choose j : ℚ) * ((j.factorial : ℚ) * coeff j G) * (-1 : ℚ) ^ (k - j) := by
          rw [fac]
          have : ((k - j).factorial : ℚ) ≠ 0 := by positivity
          field_simp
      _ = _ := by rw [cw, sign]; ring
  have per : B (n + m) ≡ B n [MOD m] := by
    rw [show B n = ∑ j ∈ range (n + m + 1), n.choose j * W j from sum_subset (range_mono (by omega)) fun j _ hj => by
      rw [Nat.choose_eq_zero_of_lt (by simpa using hj), zero_mul]]
    refine Nat.ModEq.sum fun j _ => ?_
    rw [Nat.add_comm n m, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_mul]
    let f (i : ℕ) := m.choose i * n.choose (j - i) * W j
    have oz : ∀ i ∈ range (j + 1), i ≠ 0 → f i ≡ 0 [MOD m] := fun i hi hpos => Nat.modEq_zero_iff_dvd.mpr <| by
      have dw : i ∣ W j := by
        have hij : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
        have hj0 : j ≠ 0 := by omega
        by_cases ho : j % 2 = 1
        · simpa [W, hj0, ho] using dvd_mul_of_dvd_right (Nat.dvd_factorial (Nat.pos_of_ne_zero hpos) hij) 2
        rw [W, if_neg hj0, if_neg ho]
        by_cases heq : i = j
        · subst i; obtain ⟨q, hq⟩ := Nat.dvd_factorial (show 0 < j / 2 by omega) (show j / 2 ≤ j - 1 by omega)
          exact ⟨q, by rw [hq, ← mul_assoc, show 2 * (j / 2) = j by omega]⟩
        · exact dvd_mul_of_dvd_right (Nat.dvd_factorial (Nat.pos_of_ne_zero hpos) (by omega)) 2
      obtain ⟨q, hq⟩ := dw
      cases i with
      | zero => contradiction
      | succ t =>
        cases m with
        | zero => simp [f]
        | succ u =>
          refine ⟨u.choose t * n.choose (j - (t + 1)) * q, ?_⟩
          dsimp [f]; rw [hq, show (u + 1).choose (t + 1) * n.choose (j - (t + 1)) * ((t + 1) * q) =
            ((u + 1).choose (t + 1) * (t + 1)) * n.choose (j - (t + 1)) * q by ring, ← Nat.add_one_mul_choose_eq]; ring
    simpa [f] using Nat.sum_modEq_single (a := 0) (by simp) oz
  obtain ⟨q, hq⟩ := per.symm.dvd
  have diff : (B (n + m) : ℚ) - (B n : ℚ) = (m : ℚ) * (q : ℚ) := by exact_mod_cast hq
  refine ⟨-(-1 : ℤ) ^ (n + m) * q, ?_⟩
  simp only [bform, Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_one, pow_add]
  linear_combination -((-1 : ℚ) ^ n * (-1 : ℚ) ^ m) * diff

theorem OMA.solution : type_of% @OMA.S_oeis_a002742.main :=
  ⟨fun k n _ _ => by simpa [pow_mul] using shifted n (2 * k),
   fun k n _ _ => by simpa [pow_add, pow_mul, Nat.add_assoc] using shifted n (2 * k + 1)⟩
