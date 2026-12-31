-- corrects: mo-513069
import Mathlib

/-!
# Scaling criterion and classification of three-cycles for ab mod (a + b)

MathOverflow question 513069 defines the binary operation `a ♥ b := (a * b) mod (a + b)`
(with `0 ♥ 0 = 0`), iterates `u_{n+1} = u_n ♥ u_{n-1}`, notes that 2-cycles cannot exist by
commutativity, and states a 3-cycle classification: for `(a, b, c)` with `gcd(a, b, c) = 1` and
`0 ≤ a ≤ b + c - 1`, `0 ≤ b ≤ a + c - 1`, `0 ≤ c ≤ a + b - 1`, there exists
`1 ≤ λ₀ ≤ lcm(a + b, b + c, a + c)` such that every positive `λ ≡ λ₀ (mod lcm)` yields a
3-cycle `(λ a, λ b, λ c)`, and all 3-cycles have this form. It also defines the primitive basis
of a cycle as the cycle divided by the gcd of all its terms, and conjectures infinitely many
primitive bases of every length `N ≠ 2` (Conjecture 1) and eventual periodicity of every orbit
(Conjecture 2).

The parent statement `mo-513069` (flagged on 2026-11-30 during night review) transcribed the
asker's `gcd(a, b, c) = 1` literally, which is refuted immediately by the primitive triple
`(1, 2, 2)`.

This corrected edition repairs the missing pairwise-coprimality hypothesis and states the full
3-cycle classification together with its immediate consequences:
1. Exact iff criterion: for positive integers `a, b, c` with `gcd(a, b, c) = 1` satisfying the
   strict triangle inequalities `a < b + c`, `b < a + c`, `c < a + b`, the scaling family
   `∃ s₀ ∈ [1, scaleModulus a b c], ∀ s > 0, s ≡ s₀ [MOD scaleModulus a b c] → closesInThree (s*a) (s*b) (s*c)`
   holds if and only if `a, b, c` are pairwise coprime.
2. Complete classification: every positive triple `(x, y, z)` satisfying `closesInThree x y z`
   factors as `(g * a, g * b, g * c)` with `g = gcd(x, gcd(y, z)) > 0` and `(a, b, c)` positive,
   pairwise coprime, and satisfying the strict triangle inequalities.
3. Conjecture 1 for `N = 3`: the pairwise-coprime triples `(2k + 3, 2k + 5, 2k + 7)` (for all
   `k : ℕ`) yield infinitely many distinct primitive bases of length 3 (with strictly distinct
   entries, so the scaled orbits have exact period 3).
4. Impossibility of proper 2-cycles: if `advance a b = a` and `advance b a = b`, then `a = b`.

Not covered: Conjecture 1 for lengths `N ≥ 4`, Conjecture 2 (eventual periodicity of all orbits),
and the general literature question.

Source: https://mathoverflow.net/questions/513069
Parent: statements/mo-513069.lean (submitted by @marcusbuffett).
Credit: @yhay81
-/

namespace OMA.S_mo_513069_c2

def advance (a b : ℕ) : ℕ := (a * b) % (a + b)

def closesInThree (a b c : ℕ) : Prop :=
  advance a b = c ∧ advance b c = a ∧ advance c a = b

def scaleModulus (a b c : ℕ) : ℕ := Nat.lcm (a + b) (Nat.lcm (b + c) (a + c))

theorem main :
    (∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a.gcd (b.gcd c) = 1 →
      a < b + c → b < a + c → c < a + b →
      ((∃ s₀ : ℕ, 1 ≤ s₀ ∧ s₀ ≤ scaleModulus a b c ∧
        ∀ s : ℕ, 0 < s → Nat.ModEq (scaleModulus a b c) s s₀ →
          closesInThree (s * a) (s * b) (s * c)) ↔
      (Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime a c))) ∧
    (∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → closesInThree x y z →
      let g := x.gcd (y.gcd z)
      let a := x / g
      let b := y / g
      let c := z / g
      0 < g ∧ g * a = x ∧ g * b = y ∧ g * c = z ∧
      Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime a c ∧
      a < b + c ∧ b < a + c ∧ c < a + b) ∧
    (∀ k : ℕ, ∃ s₀ : ℕ, 0 < s₀ ∧
      closesInThree (s₀ * (2 * k + 3)) (s₀ * (2 * k + 5)) (s₀ * (2 * k + 7)) ∧
      s₀ * (2 * k + 3) < s₀ * (2 * k + 5) ∧ s₀ * (2 * k + 5) < s₀ * (2 * k + 7)) ∧
    (∀ a b : ℕ, advance a b = a → advance b a = b → a = b) := by
  sorry

end OMA.S_mo_513069_c2
