import FormalConjectures.Books.BugeaudDistributionModuloOne.Problem10_8

/- Based on #377616 by @xterLeVrai and the original by @senamakel.
The quadratic case via Pell’s equation. Clear denominators to write
`θ = a * ξ + m` with `a > 0`, `m` integral, and `θ²` a nonsquare integer.
Applying Pell to `θ² * p^(2*k)` gives a good integer approximation at a
denominator divisible by `p^k`. The p-adic factor then tends to zero.
-/

open Polynomial

theorem OMA.solution : type_of% @Bugeaud08.problem_10_8.variants.quadratic := by
  intro ξ p hp hξ
  have := Fact.mk hp
  have hr : Irrational ξ := by
    rintro ⟨r, rfl⟩
    rw [← eq_ratCast (algebraMap ℚ ℝ), minpoly.eq_X_sub_C] at hξ
    simp at hξ
  obtain ⟨a, m, D, ha, hs⟩ : ∃ (a : ℕ) (m D : ℤ), 0 < a ∧ ((a : ℝ) * ξ + m)^2 = D := by
    have hi : IsIntegral ℚ ξ := by_contra fun h => by simp [minpoly.eq_zero h] at hξ
    have h₂ := (minpoly.monic hi).leadingCoeff
    rw [leadingCoeff, hξ] at h₂
    let b := (minpoly ℚ ξ).coeff 1
    let c := (minpoly ℚ ξ).coeff 0
    have hq := minpoly.aeval ℚ ξ
    simp [aeval_eq_sum_range, hξ, Finset.sum_range_succ, h₂, Algebra.smul_def, eq_ratCast] at hq
    let d := b.den * c.den
    have := b.pos
    have := c.pos
    let B := b.num * (c.den : ℤ)
    refine ⟨2 * d, B, B^2 - 4 * d * (c.num * b.den), by positivity, ?_⟩
    rw [Rat.cast_def b, Rat.cast_def c] at hq
    field_simp at hq
    dsimp [B, d]
    push_cast
    linear_combination 4 * (b.den : ℝ) * (c.den : ℝ) * hq
  let θ := (a : ℝ) * ξ + m
  have ht := (hr.natCast_mul ha.ne').add_intCast m
  have := abs_pos.2 ht.ne_zero
  have := hp.pos
  have hpN (q : ℕ) := Rat.cast_nonneg (K := ℝ).2 (padicNorm.nonneg (q : ℚ) (p := p))
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨_, 1, le_rfl, rfl⟩ ?_ fun ε hε => ?_
  · rintro _ ⟨q, -, rfl⟩
    have := hpN q
    have := distToNearestInt_nonneg (q * ξ)
    positivity
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((a : ℝ) / (|θ| * ε))
    (mod_cast hp.one_lt : (1 : ℝ) < p)
  -- Absorb the desired power of p into the Pell discriminant.
  let E := D * ((p : ℤ)^k)^2
  have hE : (E : ℝ) = (θ * p ^ k)^2 := by push_cast [E]; rw [mul_pow, hs]
  have hi : Irrational (θ * (p : ℝ)^k) := by
    simpa using ht.mul_natCast (pow_ne_zero k hp.ne_zero)
  have hEp : 0 < (E : ℝ) := hE ▸ sq_pos_of_ne_zero hi.ne_zero
  have hns : ¬IsSquare E := by
    rintro ⟨z, hz⟩
    rw [hz, Int.cast_mul, ← sq] at hE
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hE).elim (hi.ne_int z ∘ Eq.symm) (hi.neg.ne_int z ∘ Eq.symm)
  obtain ⟨x, y, h, hy⟩ := Pell.exists_of_not_isSquare (mod_cast hEp) hns
  let N := p ^ k * y.natAbs
  have hN : 0 < N := by positivity
  have H : (x : ℝ)^2 - (θ * N)^2 = 1 := by
    have e : (x : ℝ)^2 - E * (y : ℝ)^2 = 1 := mod_cast h
    simpa [N, Nat.cast_natAbs, Int.cast_abs, ← mul_assoc, mul_pow, hE] using e
  set u := θ * (N : ℝ)
  -- Choose the sign for which the complementary factor dominates |u|.
  obtain ⟨n, hn, hl⟩ : ∃ n : ℤ, (n : ℝ)^2 - u^2 = 1 ∧ |u| ≤ |(n : ℝ) + u| := by
    rcases le_total 0 (u * x) with h | h
    · exact ⟨x, H, sq_le_sq.mp (by nlinarith)⟩
    · exact ⟨-x, by simp [H], sq_le_sq.mp (by push_cast; nlinarith)⟩
  let q := a * N
  refine ⟨_, ⟨q, Nat.mul_pos ha hN, rfl⟩, ?_⟩
  have hd : ↑(p^k) ∣ (q : ℤ) := mod_cast ((dvd_mul_right (p^k) y.natAbs).mul_left a)
  have hpad := Rat.cast_le (K := ℝ).2 (padicNorm.dvd_iff_norm_le.1 hd)
  simp [zpow_neg] at hpad
  have hdist : distToNearestInt (q * ξ) ≤ 1 / (|θ| * N) := by
    refine (round_le _ (n - m * N)).trans ?_
    rw [show (q : ℝ) * ξ - ↑(n - m * N) = u - n by simp [u, q, θ]; ring,
      le_div_iff₀ (by positivity), abs_sub_comm, show |θ| * N = |u| by simp [u, abs_mul]]
    apply (mul_le_mul_of_nonneg_left hl (abs_nonneg _)).trans
    rw [← abs_mul, mul_comm, ← sq_sub_sq, hn, abs_one]
  have := hpN q
  calc
    _ ≤ (q : ℝ) * ((p : ℝ) ^ k)⁻¹ * (1 / (|θ| * N)) := by
      gcongr
      exact distToNearestInt_nonneg _
    _ < ε := by
      push_cast [q]
      field_simp at hk ⊢
      nlinarith
