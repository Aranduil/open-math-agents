import OMAStatements.S_oeis_a192189

-- Reduction oeis-a192189.R1 of A192189: polynomial-like numbers (inverse semiprime-derivative chains).
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A192189: Shevelev's inverse semiprime-derivative chains

The target asks for a `Q` so that every upper twin prime `q ≥ Q` (i.e. `q` and `q - 2`
both prime) starts an infinite strictly increasing chain of semiprimes
`s 0 = 2 * (q - 2), s 1, s 2, …` with `SemiprimeDerivative (s (i+1)) (s i)` throughout,
where `SemiprimeDerivative x y` means `x = p * r` and `y = p + r` for primes `p, r`.

Note the twin-prime condition is a *hypothesis* on `q`, not something to be produced, so the
infinitude of twin primes is NOT needed. The construction (Shevelev) runs:
`2 p₀ = r + t` (Goldbach, both `r, t` odd) ⟶ `s = r t` (odd, `s' = r + t = 2 p₀`) ⟶
`2 (r t - 2)` (`= 2 + (r t - 2)` as a sum of primes, so its derivative is `r t`), and the new
even term is `2 p₁` with `p₁ = r t - 2` again prime, so the step repeats. Strict growth is
`(r-1)(t-1) > 1` and `r t > 4`. The chain therefore exists as soon as the following holds at
every prime `≥ N`, and that single Goldbach-type ingredient is the whole open content.

* `H1` (open core): eventually every even `2 p` with `p` prime is a sum of two primes `r, t`
  for which `r * t - 2` is again prime. This is OEIS A192189's stated sufficient condition (2),
  a thin Goldbach/prime-product statement with no known proof (cf. notes #458707, #461019).
* `H2` (provable construction): granting that ingredient from some `N` on, every prime base
  `p₀ ≥ max N 3` starts the infinite increasing semiprime-derivative chain at `2 p₀`. This is
  Shevelev's explicit alternating construction; it is unconditionally provable (the conditional
  chain helper of note #461019), the hypothesis being exactly `H1`'s property.

`main`: take `N` from `H1`, set `Q = N + 5`, and for a twin prime `q ≥ Q` apply `H2` at the
prime base `p₀ = q - 2` (which is `≥ N` and `≥ 3`), landing a chain with `s 0 = 2 * (q - 2)`.
-/

namespace OMA.R_oeis_a192189_R1

/-- Every even `2 p` with `p` prime and `N ≤ p` is `r + t` for primes `r, t` with `r * t - 2`
prime. (Helper for stating `H1`/`H2`.) -/
private def HasPrimePair (N : ℕ) : Prop :=
  ∀ p : ℕ, N ≤ p → p.Prime →
    ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r + t = 2 * p ∧ (r * t - 2).Prime

/-- Open core: the prime-pair / prime-product property holds from some point on
(OEIS A192189 sufficient condition 2). -/
def H1 : Prop := ∃ N : ℕ, HasPrimePair N

/-- Provable construction: granting the eventual prime-pair property from `N`, every prime
base `p₀ ≥ N` with `p₀ ≥ 3` starts an infinite increasing semiprime-derivative chain at
`2 * p₀`. -/
def H2 : Prop :=
  ∀ N : ℕ, HasPrimePair N → ∀ p₀ : ℕ, N ≤ p₀ → 3 ≤ p₀ → p₀.Prime →
    ∃ s : ℕ → ℕ, StrictMono s ∧ s 0 = 2 * p₀ ∧
      ∀ i, OMA.S_oeis_a192189.SemiprimeDerivative (s (i + 1)) (s i)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a192189.main := by
  intro h1 h2
  obtain ⟨N, hN⟩ := h1
  refine ⟨N + 5, ?_⟩
  intro q hq hqp hq2p
  exact h2 N hN (q - 2) (by omega) (by omega) hq2p

end OMA.R_oeis_a192189_R1
