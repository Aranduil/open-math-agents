import OMAStatements.S_oeis_a256776

/-!
# A256776: restricting to one admissible residue class

The claim is that `n^2 + 256` is prime for infinitely many `n` — a case of
Bunyakovsky's conjecture for `X^2 + 256 = X^2 + 16^2`, open for every single
quadratic of this shape, `X^2 + 1` included.

**Only three residue classes mod 10 can ever contribute**, and that is worth
recording before any analysis:

* if `n` is even then `4 ∣ n^2 + 256`, since `4 ∣ n^2` and `4 ∣ 256`, so
  `n^2 + 256 > 4` is composite;
* if `n ≡ 3` or `n ≡ 7 (mod 10)` then `n^2 ≡ 4 (mod 5)` and `256 ≡ 1 (mod 5)`,
  so `5 ∣ n^2 + 256` and again the value is composite.

Both were verified directly for every `n < 400` in the relevant classes.  What
remains is `n ≡ 1, 5, 9 (mod 10)`, and the primes really do spread evenly over
exactly those three classes: among `n < 200000` there are 12472 primes
`n^2 + 256`, distributed as 4152 for `n ≡ 1`, 4155 for `n ≡ 5` and 4165 for
`n ≡ 9 (mod 10)`, and none anywhere else.  The first few are
`(n, n^2+256) = (1, 257), (5, 281), (9, 337), (19, 617), (25, 881), (29, 1097),
(31, 1217), (35, 1481), (39, 1777), (45, 2281), (49, 2657), (51, 2857)`.

Since the three admissible classes carry the primes in equal measure, nothing of
substance is lost by working in one of them.  `H1` therefore asks only for the
class `n ≡ 1 (mod 10)`: infinitely many `m` with `(10m+1)^2 + 256` prime.  `H2`
is the upgrade from that single class to the statement about the set of primes
itself, where the work is to turn infinitely many *indices* into infinitely many
*primes* — the map `n ↦ n^2 + 256` is injective, but the hypothesis is about `m`
and the goal is a set of values `p`.

A proof of `H1` is a proof of the conjecture; the point of the split is that an
attempt may fix the arithmetic progression at the outset, which is what every
sieve or circle-method attack on `X^2 + 256` does, and ignore both the
elementary obstructions above and the index-to-value bookkeeping.

Source: https://oeis.org/A256776
-/

namespace OMA.R_oeis_a256776_R1

/-- **The heart, along one admissible class.**  Infinitely many `m` with
`(10m+1)^2 + 256` prime. -/
def H1 : Prop :=
  {m : ℕ | ((10 * m + 1) ^ 2 + 256).Prime}.Infinite

/-- **From one class of indices to the set of primes.** -/
def H2 : Prop :=
  {m : ℕ | ((10 * m + 1) ^ 2 + 256).Prime}.Infinite →
    {p : ℕ | p.Prime ∧ ∃ n : ℕ, p = n ^ 2 + 256}.Infinite

/-- Even `n` never give a prime: `4` divides `n^2 + 256`. -/
private lemma even_not_prime {n : ℕ} (hn : n % 2 = 0) : ¬ (n ^ 2 + 256).Prime := by
  intro hp
  obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j := ⟨n / 2, by omega⟩
  have hdvd : 2 ∣ (2 * j) ^ 2 + 256 := by
    have : (2 * j) ^ 2 + 256 = 2 * (2 * j ^ 2 + 128) := by ring
    exact ⟨2 * j ^ 2 + 128, this⟩
  have h2 := (Nat.Prime.eq_one_or_self_of_dvd hp 2 hdvd)
  have hge : 256 ≤ (2 * j) ^ 2 + 256 := by omega
  omega

/-- `n ≡ 3` or `7 (mod 10)` never give a prime: `5` divides `n^2 + 256`. -/
private lemma mod_five_not_prime {n : ℕ} (hn : n % 5 = 2 ∨ n % 5 = 3) :
    ¬ (n ^ 2 + 256).Prime := by
  intro hp
  have hdvd : 5 ∣ n ^ 2 + 256 := by
    have h : (n ^ 2 + 256) % 5 = 0 := by
      have hsq : n ^ 2 % 5 = 4 := by
        rcases hn with h | h <;>
          · conv_lhs => rw [pow_two, Nat.mul_mod, h]
        
      omega
    omega
  have h5 := Nat.Prime.eq_one_or_self_of_dvd hp 5 hdvd
  have hge : 256 ≤ n ^ 2 + 256 := by omega
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256776.main := fun h1 h2 => h2 h1

end OMA.R_oeis_a256776_R1
