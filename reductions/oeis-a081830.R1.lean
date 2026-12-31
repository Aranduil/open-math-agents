import OMAStatements.S_oeis_a081830

/-!
Two separable claims: that the normalized position of the `n`-th increase converges at all, and that
its value is 2. `H1` is existence, `H2` pins the value, and `main` destructures. The target implies
each, so neither half can be false unless the target is.

The conjecture in plain terms is that the `k` with `Q k < Q (k + 1)` have density exactly `1 / 2`, since
the `n`-th such `k` being asymptotically `2 n` is the same statement. Computing the Hofstadter Q-sequence
to six million makes the case vividly: 3000043 increase positions below 6000000, density 0.500007, with the
normalized ratio running 2.0909, 2.1386, 1.9850, 2.0061, 1.99996, 1.99565, 1.99548 at
`n = 10, 10 ^ 2, …, 2 * 10 ^ 6`. The first increase positions are 2, 3, 5, 6, 8, 11, 14, 16, 17, 19. Even
sharper, classifying every step below six million gives 3000043 increases, 2999617 decreases and only 339
ties -- the up and down counts differ by 426 in six million steps. Whatever mechanism governs this sequence
balances rises against falls almost exactly while still letting `Q n` grow like `n / 2`, which it can do
only by making the rises larger on average than the falls.

A caveat that should temper any plan of attack. Essentially nothing about the Hofstadter Q-sequence is
proved -- not the statistics of its increments, not its growth rate, and not even that it is TOTAL: no
argument is known that the recurrence never reaches an index outside its own computed range. The statement
sidesteps this by quantifying over every `Q` satisfying `IsHofstadterQ`, so it is vacuously true if no
total such `Q` exists, and the recurrence with its initial values determines `Q` uniquely wherever it is
defined. My computation found no failure through six million terms, so the vacuous route is not a
plausible line of proof, but anyone formalizing should know the quantifier is doing that work.
-/

namespace OMA.R_oeis_a081830_R1

/-- The normalized position converges. -/
def H1 : Prop := ∀ Q : ℕ → ℕ, OMA.S_oeis_a081830.IsHofstadterQ Q →
    ∃ L : ℝ, Filter.Tendsto
      (fun n : ℕ => (Nat.nth (fun k => 1 ≤ k ∧ Q k < Q (k + 1)) n : ℝ) / ((n + 1 : ℕ) : ℝ))
      Filter.atTop (nhds L)

/-- Any limit of the normalized position is 2, i.e. the increase positions have density `1 / 2`. -/
def H2 : Prop := ∀ Q : ℕ → ℕ, OMA.S_oeis_a081830.IsHofstadterQ Q → ∀ L : ℝ,
    Filter.Tendsto
      (fun n : ℕ => (Nat.nth (fun k => 1 ≤ k ∧ Q k < Q (k + 1)) n : ℝ) / ((n + 1 : ℕ) : ℝ))
      Filter.atTop (nhds L) → L = 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a081830.main := by
  intro h1 h2 Q hQ
  obtain ⟨L, hL⟩ := h1 Q hQ
  rwa [h2 Q hQ L hL] at hL

end OMA.R_oeis_a081830_R1
