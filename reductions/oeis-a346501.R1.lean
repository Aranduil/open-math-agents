import OMAStatements.S_oeis_a346501

/-!
# A346501: a searched range and an open tail

`a(n)` is the `sInf` of the set of composite `k` with `sopfr k = p` and `k + p`
prime, where `p = prime(n)`.  Every member is `> 1`, so `a(n) > 0` exactly when
that set is nonempty.  (`sInf ∅ = 0`.)  The file splits the nonemptiness at
`p = 2000`:

* `H1`: every prime `5 ≤ p ≤ 2000` has such a `k`.  A finite statement, settled
  by the search below.
* `H2`: every prime `p > 2000` has such a `k`.  The open tail.

The glue converts nonemptiness into `0 < a(n)`, using `Nat.sInf_mem`.

**Search.**  A smallest-prime-factor sieve computed `sopfr k` for all composite
`k ≤ 2·10⁸` and recorded, for each prime `p ≤ 2000`, the least composite `k`
with `sopfr k = p` and `k + p` prime.  Every prime `5 ≤ p ≤ 2000` has one; the
largest least witness is `k = 1191736`, at `p = 1663`.

**A family that does not suffice.**  The simplest candidates are
`k = 2^j q` with `q = p - 2j` prime, which have `sopfr k = 2j + q = p`.  They
fail: for `p = 67, 73, 83`, checked over every admissible `j`, no `2^j q + p` is
prime.  So a proof of `H2` needs witnesses with more varied factorizations.
-/

namespace OMA.R_oeis_a346501_R1

open OMA.S_oeis_a346501

/-- The searched range. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ 2000 →
  ∃ k : ℕ, 1 < k ∧ ¬ k.Prime ∧ sopfr k = p ∧ (k + p).Prime

/-- The open tail. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 2000 < p →
  ∃ k : ℕ, 1 < k ∧ ¬ k.Prime ∧ sopfr k = p ∧ (k + p).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a346501.main := by
  intro h1 h2 n hn
  set p := Nat.nth Nat.Prime (n - 1) with hp
  have hpp : p.Prime := Nat.prime_nth_prime (n - 1)
  have h5 : 5 ≤ p := by
    have hmono := (Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOf_prime).monotone
      (show 2 ≤ n - 1 by omega)
    rw [Nat.nth_prime_two_eq_five] at hmono
    exact hmono
  have hne : Set.Nonempty {k : ℕ | 1 < k ∧ ¬ k.Prime ∧ sopfr k = p ∧ (k + p).Prime} := by
    rcases le_or_gt p 2000 with hle | hgt
    · exact h1 p hpp h5 hle
    · exact h2 p hpp hgt
  have hmin := Nat.sInf_mem hne
  show 0 < sInf {k : ℕ | 1 < k ∧ ¬ k.Prime ∧ sopfr k = p ∧ (k + p).Prime}
  exact lt_trans Nat.zero_lt_one hmin.1

end OMA.R_oeis_a346501_R1
