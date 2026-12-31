import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H3_R1_H2_R1
import Mathlib

/-!
Split off the counts `ω = 3 l ^ a` (`a ≥ 1`) where `l > 3` is a prime, `2` is a primitive root
modulo `l` and `2 ^ d = -3 (mod l)` for some `(l - 1) / 2 < d < l - 1` (for example `l = 13, 29, 53, 61`;
the parent hypothesis `¬ B` only removes `a = 1`).

`H1` (proved for every squarefree `n`, whatever `K` is): every prime factor of `2 ^ ω + 1` other
than `3` is `1` modulo `l` (its order of `2` is divisible by `l`), and `2 ^ ω + 1 = 9 U` with `3 ∤ U`.
So modulo `l` every multiplier of the prime cycle `2 p' + 1 = d p` is `3 ^ e` with `∑ e = 2`.
Put `y = p + 1`; unit steps halve `y`, and since `2` generates the units modulo `l`, a run of
`l - 1` values forces `y = 0` (else some `p` is divisible by `l`). One multiplier `9` then gives
`8 = 0`. Two multipliers `3` at distance `g` give `y = -2 ^ (-k)` after the first, which forces
`g ≤ (l - 1) / 2` and `2 ^ g = -3`, contradicting the given `d`.

`H2` (open): the parent statement for the other counts.
-/

namespace OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H3_R1_H2_R1_H1_R1

/-- The counts `3 l ^ a` for primes `l` of type B: no squarefree fixed point. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → (∃ l a : ℕ, l.Prime ∧ 3 < l ∧ 0 < a ∧ n.primeFactors.card = 3 * l ^ a ∧ IsPrimitiveRoot (2 : ZMod l) (l - 1) ∧ ∃ d : ℕ, (l - 1) / 2 < d ∧ d < l - 1 ∧ (2 : ZMod l) ^ d = -3) → OeisA245211.a n ≠ n

/-- The parent statement for the other counts. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Squarefree n → 99 ≤ n.primeFactors.card → Odd n.primeFactors.card → (∀ q k : ℕ, q.Prime → 0 < k → n.primeFactors.card ≠ q ^ k) → (∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ n.primeFactors.card + 1 ∧ p % 3 = 2) → n.primeFactors.card ≠ 115 → n.primeFactors.card ≠ 133 → n.primeFactors.card ≠ 161 → n.primeFactors.card ≠ 185 → n.primeFactors.card ≠ 187 → n.primeFactors.card ≠ 205 → n.primeFactors.card ≠ 295 → n.primeFactors.card ≠ 141 → (¬ ( (∃ m t e : ℕ, ∃ L : List ℕ, m.Prime ∧ m ≤ 2 ^ (n.primeFactors.card - 1) ∧ t + 2 ≤ n.primeFactors.card ∧ 2 ^ (n.primeFactors.card - 1) % m = 4 ∧ 2 ^ (n.primeFactors.card - 2) % m = 2 ∧ 2 ^ t % m = 20 ∧ 32 % m ≠ 0 ∧ 20 % m ≠ 0 ∧ (∀ q ∈ (3 :: 3 :: e :: L : List ℕ), q.Prime) ∧ (3 :: 3 :: e :: L : List ℕ).prod = 2 ^ n.primeFactors.card + 1 ∧ e % 3 = 2 ∧ e % m = 1 ∧ (∀ q ∈ L, q % 3 = 1 ∧ q % m = 1)) ∨ (∃ l : ℕ, l.Prime ∧ 3 < l ∧ n.primeFactors.card = 3 * l ∧ IsPrimitiveRoot (2 : ZMod l) (l - 1) ∧ ∃ d : ℕ, (l - 1) / 2 < d ∧ d < l - 1 ∧ (2 : ZMod l) ^ d = -3))) → 300 < n.primeFactors.card →
    (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card = 3 → ¬ (∃ l a : ℕ, l.Prime ∧ 3 < l ∧ 0 < a ∧ n.primeFactors.card = 3 * l ^ a ∧ IsPrimitiveRoot (2 : ZMod l) (l - 1) ∧ ∃ d : ℕ, (l - 1) / 2 < d ∧ d < l - 1 ∧ (2 : ZMod l) ^ d = -3) → OeisA245211.a n ≠ n

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H3_R1_H2_R1.H1 := by
  intro hF hR n h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  by_cases hf : (∃ l a : ℕ, l.Prime ∧ 3 < l ∧ 0 < a ∧ n.primeFactors.card = 3 * l ^ a ∧ IsPrimitiveRoot (2 : ZMod l) (l - 1) ∧ ∃ d : ℕ, (l - 1) / 2 < d ∧ d < l - 1 ∧ (2 : ZMod l) ^ d = -3)
  · exact hF n h1 hf
  · exact hR n h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 hf

end OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H3_R1_H2_R1_H1_R1
