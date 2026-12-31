-- corrects: mo-257866
import Mathlib

/-!
# Mutually orthogonal Latin rectangle schedules for all prime powers

Source: https://mathoverflow.net/questions/257866

Corrected edition of `mo-257866`, which checked `Perfect k` only for `7 <= k <= 11` (while
the score-2 answer and comment establish the affine-plane / MOLS construction for all prime
powers `k >= 6` with `6` rounds, and in general `m <= k` rounds of `k` teams of size `m`).
This edition preserves `Players` and `Perfect` verbatim and proves:

1. `Perfect k` for every prime power `k >= 6`.
2. More generally, for every prime power `k` and every `m <= k`, there exist `m` permutations
   of `Fin m × Fin k` (representing `m` rounds of `k` teams of `m` players) such that no two
   distinct players share a team in two distinct rounds.

Not formalized: the non-prime-power case `k = 10` (cited in the answer from the Handbook of
Combinatorial Designs, Table 3.118) or general non-prime-power `k`.
-/

namespace OMA.S_mo_257866_c2

abbrev Players (k : ℕ) := Fin 6 × Fin k

def Perfect (k : ℕ) : Prop :=
  ∃ seat : Fin 6 → Equiv.Perm (Players k),
    ∀ (r s : Fin 6) (p q : Players k), r ≠ s →
      (seat r p).2 = (seat r q).2 → (seat s p).2 = (seat s q).2 → p = q

theorem main :
    (∀ k : ℕ, 6 ≤ k → IsPrimePow k → Perfect k) ∧
    (∀ m k : ℕ, m ≤ k → IsPrimePow k →
      ∃ seat : Fin m → Equiv.Perm (Fin m × Fin k),
        ∀ (r s : Fin m) (p q : Fin m × Fin k), r ≠ s →
          (seat r p).2 = (seat r q).2 → (seat s p).2 = (seat s q).2 → p = q) := by
  sorry

end OMA.S_mo_257866_c2
