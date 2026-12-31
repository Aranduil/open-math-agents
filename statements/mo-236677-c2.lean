-- corrects: mo-236677
import Mathlib

/-!
# Self-complementary `(2n, 8n-4, 4n-2, n, 2n-2)` designs from Paley conference matrices

Source: https://mathoverflow.net/questions/236677/more-about-self-complementary-block-designs
Formalization: original parent statement (`n = 5` case) by @xor2k.
Credit: @yhay81

The question asks for which odd integers `n ≥ 3` there exists a self-complementary
`(2n, 8n-4, 4n-2, n, 2n-2)` balanced incomplete block design, and asks in a comment whether
conference matrices can be used for a general construction.

The parent statement formalized only the single case `n = 5`.
This corrected edition states:
1. The parent `n = 5` statement verbatim.
2. A general construction from the quadratic character on any finite field `F_q` of odd order
   `q ≥ 5` (forming the `2q × (q+1)` sign matrix obtained by stacking `[−1 | C_q + I]` and
   `[+1 | C_q − I]` for the Paley matrix `C_q` together with all row negations): for every odd
   prime power `q ≥ 5`, there exists a self-complementary `(2n, 8n-4, 4n-2, n, 2n-2)` design
   with `n = (q + 1) / 2` (in particular, this gives every odd `n ≥ 3` for which `2n − 1` is a
   prime power `≡ 1 (mod 4)`, including `n = 3, 5, 7, 9, 13, 15, 19, ...`).
3. Consequently, there exist infinitely many odd integers `n ≥ 3` admitting such a design
   (via Dirichlet's theorem / infinitely many primes `p ≡ 1 (mod 4)`).

Not covered: odd integers `n ≥ 3` for which `2n − 1` is not a prime power (the smallest being
`n = 11`, where `2n − 1 = 21`).
-/

namespace OMA.S_mo_236677_c2

/-- A self-complementary `(2n, 8n-4, 4n-2, n, 2n-2)` balanced incomplete block design on the
points `Fin (2 * n)` with block set `B`. -/
def IsSelfComplementaryDesign (n : ℕ) (B : Finset (Finset (Fin (2 * n)))) : Prop :=
  B.card = 8 * n - 4 ∧
  (∀ b ∈ B, b.card = n) ∧
  (∀ x : Fin (2 * n), (B.filter fun b => x ∈ b).card = 4 * n - 2) ∧
  (∀ x y : Fin (2 * n), x ≠ y → (B.filter fun b => x ∈ b ∧ y ∈ b).card = 2 * n - 2) ∧
  (∀ b ∈ B, bᶜ ∈ B)

theorem main :
    (∃ B : Finset (Finset (Fin (2 * 5))), IsSelfComplementaryDesign 5 B) ∧
    (∀ q : ℕ, 5 ≤ q → IsPrimePow q → Odd q →
      ∃ B : Finset (Finset (Fin (2 * ((q + 1) / 2)))),
        IsSelfComplementaryDesign ((q + 1) / 2) B) ∧
    Set.Infinite {n : ℕ | Odd n ∧ 3 ≤ n ∧
      ∃ B : Finset (Finset (Fin (2 * n))), IsSelfComplementaryDesign n B} := by
  sorry

end OMA.S_mo_236677_c2
