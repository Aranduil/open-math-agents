import OMAStatements.S_oeis_a256707

/-!
# A256707: part 1 is the case `m = 9` of part 2's form

The two sets look different, but they coincide: `A = B 9`.

* `A ⊆ B 9`: if `3x ± 1` are twin primes, take the centre `3x`.  Then
  `⌊3x / 9⌋ = ⌊x / 3⌋`.
* `B 9 ⊆ A`: if `y ± 1` are twin primes with `3 ∣ y`, write `y = 3x`.  If
  `3 ∤ y`, one of `y ± 1` is a multiple of `3`, hence equals `3`.  Then
  `y = 4` (`y = 2` fails, as `1` is not prime), and `⌊4/9⌋ = 0`, which lies in
  `A` via `x = 2` (`5, 7`).

So the target splits uniformly in Sun's second form:

* `H1`: the statement for `B 9`.  This is Sun's part 1.
* `H2`: the statement for `B m`, `m > 10`.  This is Sun's part 2.

The glue proves `A = B 9`.  Sun's part 2 starts at `m = 11`, so the case
`m = 9` is singled out, and `m = 10` is left out of both.
-/

namespace OMA.R_oeis_a256707_R1

open OMA.S_oeis_a256707

private theorem A_eq_B9 : A = B 9 := by
  ext a
  constructor
  · rintro ⟨x, h1, h2, rfl⟩
    refine ⟨3 * x, h1, h2, ?_⟩
    rw [show (9 : ℕ) = 3 * 3 by norm_num, Nat.mul_div_mul_left x 3 (by norm_num)]
  · rintro ⟨y, h1, h2, rfl⟩
    by_cases hy : 3 ∣ y
    · obtain ⟨x, rfl⟩ := hy
      refine ⟨x, h1, h2, ?_⟩
      rw [show (9 : ℕ) = 3 * 3 by norm_num, Nat.mul_div_mul_left x 3 (by norm_num)]
    · have hy4 : y = 4 := by
        have hmod : y % 3 = 1 ∨ y % 3 = 2 := by omega
        rcases hmod with h | h
        · have hd : 3 ∣ y - 1 := by omega
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h1).mp hd
          omega
        · have hd : 3 ∣ y + 1 := by omega
          have h3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h2).mp hd
          have : y = 2 := by omega
          subst this
          exact absurd h1 (by norm_num)
      subst hy4
      exact ⟨2, by norm_num, by norm_num, by norm_num⟩

/-- Sun's part 1, written for `B 9`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ∃ a ∈ B 9, ∃ b ∈ B 9, a ≠ b ∧ n = a + b

/-- Sun's part 2. -/
def H2 : Prop := ∀ m : ℕ, 10 < m → ∀ n : ℕ, 0 < n → ∃ a ∈ B m, ∃ b ∈ B m, a ≠ b ∧ n = a + b

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256707.main := by
  intro h1 h2
  refine ⟨?_, h2⟩
  rw [A_eq_B9]
  exact h1

end OMA.R_oeis_a256707_R1
