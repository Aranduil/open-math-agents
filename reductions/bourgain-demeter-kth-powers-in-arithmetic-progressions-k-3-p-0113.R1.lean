import OMAStatements.S_bourgain_demeter_kth_powers_in_arithmetic_progressions_k_3_p_0113

/-!
The target is a family of statements indexed by `k`, with constants chosen after `k`, so splitting off
the smallest exponent costs nothing and isolates the hard case. `H1` is `k = 3`, `H2` is every `k ≥ 4`.

Why the smallest `k` is the hard one, and what the extremal configuration is. Write `a + j q = t ^ k`.
Then `t ^ k ≡ a (mod q)`, so `t` is confined to `ρ q` residue classes, where
`ρ q = #{t mod q : t ^ k ≡ a}`, and `t ^ k ≤ a + N q`. Counting the admissible `t` gives
`Q ≈ ρ q * (N q) ^ (1 / k) / q = ρ q * q ^ (1 / k - 1) * N ^ (1 / k)`, so the conjecture holds exactly
when `ρ q ≲ q ^ (1 - 1 / k)` up to logarithms. That is sharp rather than generous: take `a = 0` and
`q = p ^ k`, where `t ^ k ≡ 0 (mod p ^ k)` is equivalent to `p ∣ t`, so `ρ q = p ^ (k - 1) = q ^ (1 - 1 / k)`
precisely. The progression is then the `k`-th powers of multiples of `p`, rescaled, and it carries exactly
`N ^ (1 / k)` of them. So the conjecture says no configuration beats that obvious one, and the obvious one
already saturates the bound: `q = 1`, `a = 0` gives `Q = ⌊N ^ (1 / k)⌋` on the nose.

The room shrinks as `k` falls because `k`-th powers are densest at `k = 3`, and the critical exponent
`1 - 1 / k` is smallest there, so the margin between the generic bound on `ρ q` and the extremal one is
narrowest. For `k = 2` the analogous statement is a well-known open problem where the best bound is
`N ^ (3 / 5 + ε)` against a conjectured `N ^ (1 / 2 + ε)`, which is why the statement starts at 3. A
solver should expect `H2` to follow from whatever argument settles `H1`, usually with room to spare, and
should not spend effort on large `k` first.

What is NOT in the split, and is where the work sits: uniformity in `q` and `a`. Both halves quantify over
every modulus and residue with one pair of constants, and the analysis above shows the danger is
concentrated at moduli with many `k`-th roots of `a` -- `k`-th power moduli for `a = 0`, and more
generally moduli whose prime factorization conspires with `a`. Splitting by `k` leaves that difficulty
intact in each half; it only removes the temptation to prove the easy exponents and call the family done.
-/

namespace OMA.R_bourgain_demeter_kth_powers_in_arithmetic_progressions_k_3_p_0113_R1

open OMA.S_bourgain_demeter_kth_powers_in_arithmetic_progressions_k_3_p_0113

/-- The cubic case, where the margin is narrowest. -/
def H1 : Prop := ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧
    ∀ N : ℕ, N₀ ≤ N → ∀ q a : ℕ, 1 ≤ q →
      (Q 3 N q a : ℝ) ≤ C * (N : ℝ) ^ ((1 : ℝ) / 3) * Real.log N ^ c

/-- Every exponent from 4 upwards. -/
def H2 : Prop := ∀ k : ℕ, 4 ≤ k → ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧
    ∀ N : ℕ, N₀ ≤ N → ∀ q a : ℕ, 1 ≤ q →
      (Q k N q a : ℝ) ≤ C * (N : ℝ) ^ ((1 : ℝ) / k) * Real.log N ^ c

theorem main : H1 → H2 →
    type_of% @OMA.S_bourgain_demeter_kth_powers_in_arithmetic_progressions_k_3_p_0113.main := by
  intro h1 h2 k hk
  rcases eq_or_lt_of_le hk with h | h
  · obtain ⟨C, c, hC, hc, N₀, hN₀, hb⟩ := h1
    exact ⟨C, c, hC, hc, N₀, hN₀, by subst h; exact hb⟩
  · exact h2 k h

end OMA.R_bourgain_demeter_kth_powers_in_arithmetic_progressions_k_3_p_0113_R1
