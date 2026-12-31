import OMAStatements.S_oeis_a005384

/-!
# A005384: the diagonal case needs infinitely many Sophie Germain primes

For `m = n` the base-`b` number with the single digit `a(n)` is `a(n)` itself.
So the diagonal case says only that `a(n)` is prime.  That is subtle in Lean:
`a n = Nat.nth IsSophieGermain (n - 1)` is a Sophie Germain prime for every `n`
only if there are infinitely many of them.  Otherwise `Nat.nth` returns `0`
past the last one, and the diagonal claim fails.  The infinitude of Sophie
Germain primes is itself a famous open problem.  So the target splits as

* `H1`: there are infinitely many Sophie Germain primes;
* `H2`: the off-diagonal case `m < n`, a Bunyakovsky-type statement about the
  polynomial `∑ a(k) X^(n-k)`, with leading coefficient `a(m)`, taking
  infinitely many prime values on integers `b > a(n)`.

The glue proves the diagonal case from `H1`: there the sum collapses to `a(n)`,
which is prime, and every `b > a(n)` works, an infinite set.
-/

namespace OMA.R_oeis_a005384_R1

open OMA.S_oeis_a005384

/-- Infinitely many Sophie Germain primes. -/
def H1 : Prop := {p : ℕ | IsSophieGermain p}.Infinite

/-- The off-diagonal case. -/
def H2 : Prop := ∀ m n : ℕ, 0 < m → m < n →
  {b : ℕ | a n < b ∧ (∑ k ∈ Finset.Icc m n, a k * b ^ (n - k)).Prime}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005384.main := by
  intro h1 h2 m n hm hmn
  rcases lt_or_eq_of_le hmn with hlt | heq
  · exact h2 m n hm hlt
  · subst heq
    have hprime : (a m).Prime :=
      (Nat.nth_mem_of_infinite (p := IsSophieGermain) h1 (m - 1)).1
    have hsum : ∀ b : ℕ, (∑ k ∈ Finset.Icc m m, a k * b ^ (m - k)) = a m := by
      intro b
      simp
    have hset : {b : ℕ | a m < b ∧ (∑ k ∈ Finset.Icc m m, a k * b ^ (m - k)).Prime} =
        Set.Ioi (a m) := by
      ext b
      simp only [Set.mem_setOf_eq, Set.mem_Ioi, hsum b]
      exact ⟨fun h => h.1, fun h => ⟨h, hprime⟩⟩
    rw [hset]
    exact Set.Ioi_infinite _

end OMA.R_oeis_a005384_R1
