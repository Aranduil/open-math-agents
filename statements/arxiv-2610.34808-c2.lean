-- corrects: arxiv-2610.34808
import Mathlib

/-!
# All solutions of φ(n) = 2^s q

Source: https://arxiv.org/abs/2610.34808 (Tian-Xiao He, Open Problem 16)
Credit: @pankajarm

For an odd prime `q` and `s ≥ 3` the source asks for a complete characterization of
`X_(2^s q) = {n : φ(n) = 2^s q}`, analogous to its master formula for `X_(2 p^s)` (which is
`{r, 2r}` when `r = 2 p^s + 1` is prime and empty otherwise), and in particular: (a) is there
a congruence condition on `q` under which `|X_(2^s q)|` lies in `{0, 2}` for all `s`, and (b) is
`|X_(2^s q)| ≠ 1` for all `q` and `s`?

The answer stated here, for every odd prime `q` and every `s` (in particular every `s ≥ 3`).
Write `F_s` for the set of `a` with `1 ≤ a ≤ s` and `2^a + 1` prime (the Fermat primes that can
occur), `P_T` for the product of `2^a + 1` over `a ∈ T`, and `α(u) = u - 1` (truncated), so
that `φ(2^u) = 2^α(u)`.

1. Master formula. `φ(n) = 2^s q` exactly when `n` is
   - `2^u · P_T · (2^e q + 1)` with `T ⊆ F_s`, `e ≥ 1`, `2^e q + 1` prime and
     `α(u) + ΣT + e = s`, or
   - `2^u · P_T · q` with `T ⊆ F_s`, `q = 2^c + 1` for some `c ∈ T` (so `q²` divides `n`) and
     `α(u) + ΣT = s`.
2. Exact count. Each such `n` has exactly one such representation, so
   `|X_(2^s q)| = Σ_e Σ_T w(s - e - ΣT) + Σ_T' w(s - ΣT')`, the first sum over `e ∈ [1, s]`
   with `2^e q + 1` prime and `T ⊆ F_s` with `ΣT + e ≤ s`, the second over `T' ⊆ F_s`
   containing some `c` with `q = 2^c + 1` and `ΣT' ≤ s`, where `w(0) = 2` (`u = 0` or `1`) and
   `w(m) = 1` for `m ≥ 1` (`u = m + 1`).
3. Emptiness. `X_(2^s q)` is nonempty exactly when `2^e q + 1` is prime for some `1 ≤ e ≤ s`
   or `q = 2^c + 1` with `1 ≤ c ≤ s`.
4. Part (b): no fibre is a singleton; every solution `n` has a second solution `m ≠ n`.
5. Part (a): if some fibre `X_(2^s q)` is nonempty, then some fibre `X_(2^t q)` with `t ≥ 3`
   has at least three elements. So a congruence condition can give `|X_(2^s q)| ∈ {0, 2}`
   for all `s` only by making every fibre empty, and such conditions exist: for the infinitely
   many primes `q ≡ 420381167 (mod 560403480)` every fibre is empty, because `2^e q + 1` is
   divisible by one of 3, 5, 7, 13, 19, 37, 73 for every `e` (Sierpiński's covering) and
   `q ≡ 7 (mod 8)` is not of the form `2^c + 1`.

The set `F_s` is not known in general (it is `{1, 2, 4, 8, 16} ∩ [1, s]` unless a new Fermat
prime exists). The source itself warns (section 5): "A single formula valid for every s would
have to say, in particular, exactly which Fermat numbers are prime, a question unresolved beyond
F4 = 65537." This edition reads the problem as asking for a complete description of the fibre
for given `q` and `s` relative to the finitely many primality facts it names (whether `2^a + 1`
is prime for `a ≤ s`, and whether `2^e q + 1` is prime for `e ≤ s`), just as the source's master
formula is relative to the primality of `2 p^s + 1`. It decides neither which Fermat numbers are
prime nor when `2^e q + 1` is prime.

Earlier work: section 5 of the source already shows that every prime factor of such an `n` is
2, a Fermat prime `2^a + 1`, a prime `2^a q + 1` with `a ≤ s`, or `q`, and that `q` divides `n`
only if `q = 2^c + 1`; this list of possible primes is He's. The merged statement for this problem, by @rleshner (upstream pull request 7336),
describes the fibre through an inductive rule that adds prime factors `2^a q^b + 1` one at a
time with an exponent budget, and states parts (a) and (b) in the form used here (the residue
class, its covering, no singleton fibre, three solutions in some fibre). Its merged Lean proof is
by @caa1982 (pull request 8449); rleshner's own proof is in the open pull request 7344. The
review of 27 November held that the inductive description is the generic one for any totient
value and is not the requested characterization, and noted that part (b) also follows from
Carmichael's classical lemma. Parts 4 and 5 are therefore the results of rleshner and caa1982,
and their proofs here are copied with credit from the merged proof as it now stands in the upstream
repository, which is @kernl's shortened text (pull request 276041, 12 December 2026) of caa1982's
original. What this file adds is
the explicit formula of part 1 with its exponent equation, the uniqueness of the representation
and the exact count of part 2, and the converse half of the emptiness criterion of part 3 (a
nonempty fibre whenever some `2^e q + 1` with `e ≤ s` is prime or `q = 2^c + 1` with `c ≤ s`), all
proved without the inductive description. The other half of part 3 (if no `2^e q + 1` is prime and
`q` is not `2^c + 1`, the fibre is empty) is already rleshner's lemma `noMixed` in pull request
7344. That every solution has the shape of part 1 follows from the
multiplicativity of the totient, as for the inductive description; what is claimed here is the
explicit form with its exponent equation, the uniqueness of the representation and the count.
The covering congruence is Sierpiński's (1960), with modulus and residue
as in the merged statement.
-/

namespace OMA.S_arxiv_2610_34808_c2

/-- The exponents `a ∈ [1, s]` with `2^a + 1` prime. -/
def fermatExps (s : ℕ) : Finset ℕ :=
  (Finset.Icc 1 s).filter fun a => (2 ^ a + 1).Prime

/-- Number of `u` with `u - 1 = m` (truncated subtraction): two for `m = 0`, one otherwise. -/
def w (m : ℕ) : ℕ := if m = 0 then 2 else 1

/-- The count of part 2. -/
def count (s q : ℕ) : ℕ :=
  (∑ e ∈ (Finset.Icc 1 s).filter (fun e => (2 ^ e * q + 1).Prime),
    ∑ T ∈ (fermatExps s).powerset.filter (fun T => (∑ a ∈ T, a) + e ≤ s),
      w (s - e - ∑ a ∈ T, a)) +
  ∑ T ∈ (fermatExps s).powerset.filter
      (fun T => (∃ c ∈ T, q = 2 ^ c + 1) ∧ (∑ a ∈ T, a) ≤ s),
    w (s - ∑ a ∈ T, a)

theorem main :
    (∀ q : ℕ, q.Prime → q ≠ 2 →
      (∀ s n : ℕ, n.totient = 2 ^ s * q ↔
        ∃ u : ℕ, ∃ T ⊆ fermatExps s,
          (∃ e, 1 ≤ e ∧ (2 ^ e * q + 1).Prime ∧ (u - 1) + (∑ a ∈ T, a) + e = s ∧
            n = 2 ^ u * (∏ a ∈ T, (2 ^ a + 1)) * (2 ^ e * q + 1)) ∨
          ((∃ c ∈ T, q = 2 ^ c + 1) ∧ (u - 1) + (∑ a ∈ T, a) = s ∧
            n = 2 ^ u * (∏ a ∈ T, (2 ^ a + 1)) * q)) ∧
      (∀ s : ℕ, Nat.card {n : ℕ // n.totient = 2 ^ s * q} = count s q) ∧
      (∀ s : ℕ, (∃ n : ℕ, n.totient = 2 ^ s * q) ↔
        (∃ e, 1 ≤ e ∧ e ≤ s ∧ (2 ^ e * q + 1).Prime) ∨ (∃ c, 1 ≤ c ∧ c ≤ s ∧ q = 2 ^ c + 1)) ∧
      (∀ s n : ℕ, n.totient = 2 ^ s * q → ∃ m : ℕ, m ≠ n ∧ m.totient = 2 ^ s * q) ∧
      ((∃ s n : ℕ, n.totient = 2 ^ s * q) →
        ∃ t ≥ 3, ∃ x y z : ℕ, x < y ∧ y < z ∧
          x.totient = 2 ^ t * q ∧ y.totient = 2 ^ t * q ∧ z.totient = 2 ^ t * q)) ∧
    {q : ℕ | q.Prime ∧ q % 560403480 = 420381167}.Infinite ∧
    (∀ q : ℕ, q.Prime → q % 560403480 = 420381167 → ∀ s n : ℕ, n.totient ≠ 2 ^ s * q) := by
  sorry

end OMA.S_arxiv_2610_34808_c2
