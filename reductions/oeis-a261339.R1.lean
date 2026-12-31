import OMAStatements.S_oeis_a261339

/-!
# A261339: integers and proper fractions

Sun's conjecture says every positive rational is `m/n` with `m, n ∈ S`.  Write a
positive rational in lowest terms as `a/b`.  A representation `m/n = a/b` is in
particular one with `m = ka`, `n = kb`.  The target splits by the denominator:

* `H1`: `b = 1`.  For every `n > 0` some `k ∈ S` has `kn ∈ S`.  This is exactly
  the statement that A261339 is well defined.
* `H2`: `b ≥ 2`.  For coprime `a ≥ 1`, `b ≥ 2` some `k` has `ka ∈ S` and `kb ∈ S`.

The glue writes `r = num/den`, using that `num > 0` for `r > 0` and that
`num, den` are coprime, and builds `m, n` in each case.

Both parts are far out of reach.  Membership in `S` requires `m + 1`, `m² + 1`
and `m² + p_m²` to be prime simultaneously, so already the infinitude of `S`
contains Landau's `n² + 1` problem.
-/

namespace OMA.R_oeis_a261339_R1

open OMA.S_oeis_a261339

/-- Integer case: A261339 is well defined. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ∃ k ∈ S, k * n ∈ S

/-- Proper-fraction case. -/
def H2 : Prop := ∀ a b : ℕ, 0 < a → 2 ≤ b → Nat.Coprime a b → ∃ k : ℕ, k * a ∈ S ∧ k * b ∈ S

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261339.main := by
  intro h1 h2 r hr
  have hnum : 0 < r.num := Rat.num_pos.mpr hr
  set a := r.num.natAbs with ha
  have ha0 : 0 < a := Int.natAbs_pos.mpr hnum.ne'
  have hacast : ((a : ℤ) : ℚ) = (r.num : ℚ) := by
    rw [ha, Int.natAbs_of_nonneg hnum.le]
  have hr_eq : r = (a : ℚ) / (r.den : ℚ) := by
    have h := (Rat.num_div_den r).symm
    have hc : ((a : ℕ) : ℚ) = (r.num : ℚ) := by exact_mod_cast hacast
    rw [hc]
    exact h
  rcases Nat.lt_or_ge r.den 2 with hd | hd
  · have hden : r.den = 1 := by have := r.den_pos; omega
    obtain ⟨k, hk, hka⟩ := h1 a ha0
    have hk0 : 0 < k := hk.1
    refine ⟨k * a, hka, k, hk, ?_⟩
    conv_lhs => rw [hr_eq]
    rw [hden]
    push_cast
    field_simp
  · obtain ⟨k, hka, hkb⟩ := h2 a r.den ha0 hd r.reduced
    have hk0 : (k : ℚ) ≠ 0 := by
      have : 0 < k * a := hka.1
      exact_mod_cast (Nat.pos_of_mul_pos_right this).ne'
    refine ⟨k * a, hka, k * r.den, hkb, ?_⟩
    conv_lhs => rw [hr_eq]
    push_cast
    rw [mul_div_mul_left _ _ hk0]

end OMA.R_oeis_a261339_R1
