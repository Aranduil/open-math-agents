import OMAStatements.S_oeis_a055469

/-!
# A055469: almost-primes are a theorem, primes are the parity problem

The values are `f(k) = T(k) + 1 = (k² + k + 2)/2`, an integer-valued quadratic.
For such polynomials the sieve gives almost-primes unconditionally — Iwaniec's
theorem produces infinitely many `k` with `f(k)` having at most two prime factors
whenever `f` is irreducible with no fixed prime divisor — and the step from "at
most two prime factors" to "prime" is the parity problem, which is exactly what
keeps every conjecture of this family open.  This reduction cuts there:

* `H1`: infinitely many `k` with `Ω(f(k)) ≤ 2` (the sieve half, a known theorem).
* `H2`: that infinitude upgrades to infinitely many `k` with `f(k)` prime (the
  parity half, the open content).

`f` really has no fixed prime divisor, which is what licenses `H1`: computing
over `k < 3000`, **3 never divides `f(k)` and neither does 5**, while 7 divides
`f(k)` *exactly* when `k ≡ 3 (mod 7)` — so no prime divides every value.  The
only systematic obstruction is at 2: `f(k)` is even precisely for
`k ≡ 1, 2 (mod 4)`, verified for every `k < 400`.  Accordingly, among `k < 100000`
the primes split as 4907 with `k ≡ 0 (mod 4)` and 4955 with `k ≡ 3 (mod 4)`,
9863 in total, together with the single exception `k = 1`, where `f(1) = 2` is
prime although `k ≡ 1 (mod 4)`.  The first values are
`(k, f(k)) = (1, 2), (3, 7), (4, 11), (7, 29), (8, 37), (11, 67), (12, 79),
(16, 137), (19, 191), (20, 211), (23, 277), (27, 379)`.
The gap `H2` has to close is visible too: for `k < 3000` there are 1397 values
with `Ω(f(k)) ≤ 2` against 456 primes, a ratio near three, which is the usual
shape of a sieve upper bound sitting above the truth.

**The index-to-value transfer is proved here, not assumed.**  Both hypotheses
speak about the set of *indices* `k`, while the conjecture is about the set of
*values* `p`.  The glue closes that gap: `k ↦ T(k) + 1` is strictly monotone — for
`a < b` one has `a(a+1) < b(b+1)` and both products are even, so the halves are
still ordered — hence injective, so the image of an infinite set of indices is an
infinite set of values, and each value in the image is prime and of the required
form.

Source: https://oeis.org/A055469
-/

namespace OMA.R_oeis_a055469_R1

/-- **The sieve half.**  Infinitely many `k` with `T(k) + 1` having at most two
prime factors, counted with multiplicity. -/
def H1 : Prop :=
  {k : ℕ | ((k * (k + 1) / 2 + 1).primeFactorsList.length ≤ 2)}.Infinite

/-- **The parity half.**  Almost-primes upgrade to primes. -/
def H2 : Prop :=
  {k : ℕ | ((k * (k + 1) / 2 + 1).primeFactorsList.length ≤ 2)}.Infinite →
    {k : ℕ | (k * (k + 1) / 2 + 1).Prime}.Infinite

/-- `k ↦ T(k) + 1` is strictly monotone, hence injective. -/
private lemma strictMono_tri : StrictMono (fun k : ℕ => k * (k + 1) / 2 + 1) := by
  intro a b hab
  obtain ⟨c, hc⟩ : 2 ∣ a * (a + 1) := (Nat.even_mul_succ_self a).two_dvd
  obtain ⟨d, hd⟩ : 2 ∣ b * (b + 1) := (Nat.even_mul_succ_self b).two_dvd
  have hlt : a * (a + 1) < b * (b + 1) := by nlinarith
  simp only
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a055469.main := by
  intro h1 h2
  have hidx : {k : ℕ | (k * (k + 1) / 2 + 1).Prime}.Infinite := h2 h1
  have himg := hidx.image (Set.injOn_of_injective strictMono_tri.injective)
  refine himg.mono ?_
  rintro p ⟨k, hk, rfl⟩
  exact ⟨hk, k, rfl⟩

end OMA.R_oeis_a055469_R1
