import OMAStatements.S_oeis_a393931

/-!
# A393931: a prime is never the first curve with its point count

The conjecture says the least `k` with exactly `n > 3` integral points on
`y² = x³ - kx + 1` (`y ≥ 0`) is never prime.  Equivalently: **whenever a prime `p`
has more than three points, some smaller positive `j` has exactly as many.**
This reduction states that domination property and splits it at `10⁶`:

* `H1` — for primes `p ≤ 10⁶`.  This is a finite statement, the range that the
  OEIS computation covers (the entry records `a(44) > 10⁶`, so every `k ≤ 10⁶`
  was enumerated).
* `H2` — for primes `p > 10⁶`.  This is the open tail.

**Getting from domination to the conjecture is proved below.**  If `k` is prime
and least with `n > 3` points, the hypothesis supplies a positive `j < k` with the
same count.  That `j` lies in the set `k` was supposed to be least in, so `k ≤ j`,
a contradiction.

**Why `H1` needs a rigorous integral-point enumeration, not a search.**  The
points can lie very far out.  Searching `x ≤ 3·10⁶` for every `k ≤ 1000`, I found a
point at `x = 2,257,959` for `k = 289 = 17²`.  That search reproduces the OEIS
values `a(1..17) = 3, 2, 17, 10, 8, 1, 74, 58, 9, 88, 4, 28, 25, 36, 16, 400, 49`
and `a(19), a(20), a(21) = 169, 196, 217`, but it gives `256` for `a(18)` where
OEIS has `784`, and `64` for `a(26)` where OEIS has `14392`.  So `k = 256` and
`k = 64` must carry points beyond `x = 3·10⁶`.  A cruder search with
`x ≤ 2·10⁴` was worse: it produced a spurious "counterexample", `a(19) = 2017`,
which is prime.  Counts of this kind need elliptic-logarithm bounds, so the
finite half `H1` is a certified-computation obligation and not a brute-force one.

Structurally the minimisers are mostly squares (`1, 4, 9, 16, 25, 36, 49, 169,
196, 400, 625, 784, ...`).  For `k = m²` the factorisation
`x(x - m)(x + m) = (y - 1)(y + 1)` gives the three points `x = 0, ±m` with `y = 1`
for free, a head start that a prime `k` never has.  That is the mechanism `H2`
would have to make uniform.

Source: https://oeis.org/A393931
-/

namespace OMA.R_oeis_a393931_R1

open OMA.S_oeis_a393931

/-- **Domination, finite range.**  Every prime `p ≤ 10⁶` with more than three
points is matched in count by a smaller positive `j`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 10 ^ 6 → 3 < (integralPoints p).ncard →
    ∃ j : ℕ, 0 < j ∧ j < p ∧ (integralPoints j).ncard = (integralPoints p).ncard

/-- **Domination, the open tail.**  The same for every prime `p > 10⁶`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 10 ^ 6 < p → 3 < (integralPoints p).ncard →
    ∃ j : ℕ, 0 < j ∧ j < p ∧ (integralPoints j).ncard = (integralPoints p).ncard

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a393931.main := by
  intro h1 h2 n hn k hk hkp
  obtain ⟨⟨_, hkn⟩, hmin⟩ := hk
  have h3 : 3 < (integralPoints k).ncard := by omega
  obtain ⟨j, hj0, hjk, hjn⟩ : ∃ j : ℕ, 0 < j ∧ j < k ∧
      (integralPoints j).ncard = (integralPoints k).ncard := by
    rcases le_or_gt k (10 ^ 6) with h | h
    · exact h1 k hkp h h3
    · exact h2 k hkp h h3
  have hkj : k ≤ j := hmin ⟨hj0, hjn.trans hkn⟩
  omega

end OMA.R_oeis_a393931_R1
