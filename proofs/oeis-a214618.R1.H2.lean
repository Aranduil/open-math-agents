import OMAReductions.R_oeis_a214618_R1
import Mathlib

/-!
# Proof of `oeis-a214618.R1.H2`

Derives the Fermat–Catalan conjecture (finitely many values `z^r = x^p + y^q`
with pairwise coprime positive `x, y, z` and `1/p + 1/q + 1/r < 1`) from the
abc conjecture at `ε = 1 / 84`, via the sharp bound `1/p + 1/q + 1/r ≤ 41/42`.
-/

private lemma sum_inv_le (p q r : ℕ) (h : (1 / p + 1 / q + 1 / r : ℚ) < 1) :
    (1 / p + 1 / q + 1 / r : ℚ) ≤ 41 / 42 := by
  by_cases hpq : q < p
  · linarith [sum_inv_le q p r (by linarith)]
  by_cases hqr : r < q
  · linarith [sum_inv_le p r q (by linarith)]
  have key : ∀ n a : ℕ, 0 < n → n ≤ a → (a : ℚ)⁻¹ ≤ (n : ℚ)⁻¹ := fun n a hn ha =>
    inv_anti₀ (mod_cast hn) (mod_cast ha)
  simp only [one_div] at h ⊢
  rcases lt_or_ge q 5 with h5 | h5
  · rcases le_or_gt 7 r with h7 | h7
    · have := key 7 r (by omega) h7
      have : 0 < r := by omega
      have : (0 : ℚ) < (r : ℚ)⁻¹ := by positivity
      interval_cases q <;> interval_cases p <;> norm_num at h ⊢ <;> linarith
    · revert h
      interval_cases r <;> interval_cases q <;> interval_cases p <;> norm_num
  · have := key 5 q (by omega) h5
    have := key 5 r (by omega) (by omega)
    rcases lt_or_ge p 2 with h2 | h2
    · have : (0 : ℚ) ≤ (q : ℚ)⁻¹ + (r : ℚ)⁻¹ := by positivity
      interval_cases p <;> norm_num at h ⊢ <;> linarith
    · linarith [key 2 p two_pos h2]
termination_by 3 * p + 2 * q + r

theorem OMA.solution : OMA.R_oeis_a214618_R1.H2 := by
  intro habc
  obtain ⟨K, hK⟩ := habc (1 / 84) (by norm_num)
  refine (Set.finite_Iic ⌊K ^ (83 : ℝ)⌋₊).subset ?_
  rintro m ⟨x, y, z, p, q, r, hx, hy, hz, hp, hq, hr, hxy, hyz, hxz, hsum, heq, rfl⟩
  have hzr : 0 < z ^ r := pow_pos hz r
  have hpair : ({x ^ p, y ^ q, z ^ r} : Set ℕ).Pairwise Nat.Coprime := by
    simp [Set.pairwise_insert_of_symm]
    exact ⟨fun _ => hyz.pow q r, fun _ => hxy.pow p q, fun _ => hxz.pow p r⟩
  have hrad : (∏ w ∈ (x ^ p * y ^ q * z ^ r).primeFactors, w) ≤ x * y * z := by
    rw [show (x ^ p * y ^ q * z ^ r).primeFactors = (x * y * z).primeFactors by
      simp [Nat.primeFactors_mul, Nat.primeFactors_pow, hx.ne', hy.ne', hz.ne', hp.ne', hq.ne', hr.ne']]
    exact Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)
  have habc_lt := hK _ _ _ (pow_pos hx p) (pow_pos hy q) hzr hpair heq
  set Z : ℝ := ((z ^ r : ℕ) : ℝ) with hZ
  have hZ1 : 1 ≤ Z := Nat.one_le_cast.2 hzr
  have hZ0 : 0 < Z := by positivity
  have hle : ∀ a n : ℕ, 0 < n → a ^ n ≤ z ^ r → (a : ℝ) ≤ Z ^ (1 / n : ℝ) := fun a n hn h => by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) hZ0.le (by positivity), Real.rpow_natCast, hZ]
    exact_mod_cast h
  have hxyz : (x : ℝ) * y * z ≤ Z ^ (41 / 42 : ℝ) := by
    calc (x : ℝ) * y * z ≤ Z ^ (1 / p : ℝ) * Z ^ (1 / q : ℝ) * Z ^ (1 / r : ℝ) := by
          gcongr <;> apply hle <;> omega
      _ ≤ _ := by
          rw [← Real.rpow_add hZ0, ← Real.rpow_add hZ0]
          exact Real.rpow_le_rpow_of_exponent_le hZ1
            (by simpa using (Rat.cast_le (K := ℝ)).2 (sum_inv_le p q r hsum))
  have hK0 : 0 < K := pos_of_mul_pos_left (hZ0.trans habc_lt) (by positivity)
  have h83 : Z ^ (83 : ℝ)⁻¹ < K := by
    refine (Real.rpow_le_rpow_of_exponent_le hZ1
      (show (83 : ℝ)⁻¹ ≤ 1 - 41 / 42 * (1 + 1 / 84) by norm_num)).trans_lt ?_
    rw [Real.rpow_sub hZ0, Real.rpow_one, div_lt_iff₀ (by positivity), Real.rpow_mul hZ0.le]
    refine habc_lt.trans_le ?_
    gcongr
    exact le_trans (mod_cast hrad) hxyz
  rw [Real.rpow_inv_lt_iff_of_pos hZ0.le hK0.le (by norm_num)] at h83
  exact Nat.le_floor h83.le
