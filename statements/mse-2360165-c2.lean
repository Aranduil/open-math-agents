-- corrects: mse-2360165
import Mathlib

/-!
# The totient between twin primes: the pointwise claim fails (λ = 108, n = 120)

Source: https://math.stackexchange.com/questions/2360165
Credit: @pankajarm

Problem text shown on lefttosolve.com for mse-2360165, word for word:

  Let $\lambda$ be an integer such that $\lambda-1$ and $\lambda+1$ are both prime (so $\lambda$ lies between a twin prime pair). Prove or disprove:
  $$\varphi(\lambda)\;\le\;\inf_{n>\lambda}\varphi(n),$$
  i.e. no integer larger than $\lambda$ has a smaller Euler totient than $\lambda$.

  **Definitions**
  - $\varphi$ is Euler's totient function, $\varphi(n)=n\prod_{p\mid n}\left(1-\frac1p\right)$, the product over the distinct primes dividing $n$.
  - $\mathbb{P}$ denotes the set of primes; a twin prime pair is written set-theoretically as $\{\lambda-1,\lambda+1\}\subset\mathbb{P}$.
  - The infimum is over all integers $n>\lambda$ (the source writes it as $\lim_{\lambda<n\le\infty}\inf\varphi(n)$, with $\liminf x_n=\lim_{N\to\infty}\inf\{x_k:k\ge N\}$).

  **What counts as a solution**: a proof valid for all such $\lambda$, or a single $\lambda$ between twin primes together with an $n>\lambda$ with $\varphi(n)<\varphi(\lambda)$.

  **Known / Notes** (from the source)
  - The source says the statement is a weakened, rephrased form of an observation made while studying admissibility of $k$-tuples, and that it does not know how to prove it beyond conjecture.
  - Partial reasoning offered by the source: from the product formula, $\varphi(n)/n$ is determined by the prime divisors of $n$, giving $\varphi(n)=n-1$ exactly when $n$ is prime; a composite $n$ picks up an extra factor less than $1$. Since $\lambda\pm1$ are prime, $\lambda$ and $\lambda+1$ are composite, so $\varphi(\lambda+1)<\lambda$. The source says this does not fully explain the conjecture.
  - For primes the analogous statement is $\varphi(p)>\sup_{0<n<p}\varphi(n)$.
  - The source points to a related Mathematics Stack Exchange post on values of the totient at composite numbers between consecutive primes, calling the present question a special case of the same problem.

Let `λ` be an integer with `λ - 1` and `λ + 1` both prime. The source asks to prove or disprove

  `φ(λ) ≤ inf_{n > λ} φ(n)`,

that is, that no integer larger than `λ` has a smaller Euler totient than `λ`. It offers as the
analogue for primes `φ(p) > sup_{0 < n < p} φ(n)`, a pointwise statement over a range of `n`.

Answer: the claim is false. For `λ = 108` the numbers `107` and `109` are prime, `φ(108) = 36`, and
`n = 120 > 108` has `φ(120) = 32 < 36`. (This is the least such `λ`; others are
`λ = 138, n = 150` and `λ = 192, n = 198`. Minimality is not part of the theorem.)

The source writes the right-hand side as `lim_{λ < n ≤ ∞} inf φ(n)` and recalls the definition of
`lim inf`. Read as a genuine limit inferior, the right-hand side is `+∞` for every `λ`, because
`φ(n) → ∞`, and the inequality holds for every `λ` without using that `λ ± 1` are prime. So that the
answer does not rest on one reading of the formula, the theorem settles both:

* first conjunct: there are `λ` and `n` with `λ - 1`, `λ + 1` prime, `λ < n` and `φ(n) < φ(λ)`, so the
  pointwise inequality `φ(λ) ≤ φ(n)` for all `n > λ` fails;
* second conjunct: the limit inferior of `φ(n)` (in `ℕ∞`, as `n → ∞`) is `⊤`;
* third conjunct: hence in the `lim inf` reading the inequality holds for every `λ` between twin
  primes, for the trivial reason above.

Conventions: `φ` is `Nat.totient`; `λ - 1` is natural subtraction, harmless because `λ - 1` prime
forces `λ ≥ 3`. The limit inferior is `Filter.liminf` along `atTop`, which equals
`lim_{N → ∞} inf_{k ≥ N} φ(k)`, the definition recalled in the source; values are taken in `ℕ∞` so
that the value `+∞` is available.

The former edition stated only the `lim inf` reading (the third conjunct, with the limit inferior
taken over `n > λ`). Its right-hand side is `+∞` for every `λ`, so it was trivially true and did not
address the pointwise claim that the source and the problem text ask about. Nothing here is new: the
counterexample is a direct computation, and `φ(n) → ∞` is classical (Will Jagy's comment on the source,
2017-07-16, gives `φ(n) ≥ √(n/2)`).

Earlier work: the parent statement `mse-2360165` (PR #20342 by @etaubman, merged 2026-11-28) is the
`lim inf` reading. Its proofs were merged in PR #26344 by @Genbox (2026-11-28), PR #36318 by
@jacklarmer (2026-11-28) and the shorter-proof batch PR #298092 by @Smart-turtle (merged
2026-12-25); PR #128194 by @bidji29 (2026-11-30) was closed unmerged. They prove the parent's
inequality, which is the third conjunct here; the first two do it through `φ(n) → ∞`, so the
second conjunct follows from their lemmas. Only the first conjunct (the counterexample) is new. This edition
claims only the Lean statement and its Lean proof.
-/

namespace OMA.S_mse_2360165_c2

theorem main :
    (∃ lam n : ℕ, Nat.Prime (lam - 1) ∧ Nat.Prime (lam + 1) ∧ lam < n ∧
        Nat.totient n < Nat.totient lam) ∧
      Filter.liminf (fun n : ℕ => (Nat.totient n : ℕ∞)) Filter.atTop = ⊤ ∧
      (∀ lam : ℕ, Nat.Prime (lam - 1) → Nat.Prime (lam + 1) →
        (Nat.totient lam : ℕ∞) ≤ Filter.liminf (fun n : ℕ => (Nat.totient n : ℕ∞)) Filter.atTop) := by
  sorry

end OMA.S_mse_2360165_c2
