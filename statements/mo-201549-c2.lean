-- corrects: mo-201549
import Mathlib

/-!
# Equality of Dedekind sums: reciprocity, necessary congruence, and prime characterization

The MathOverflow question (https://mathoverflow.net/questions/201549) considers the classical
Dedekind sum
`s(h, k) = ∑_{r = 1}^{k - 1} (r / k) * (h * r / k - ⌊h * r / k⌋ - 1 / 2)`
for `Nat.Coprime h k`, asks when `s(h₁, k) = s(h₂, k)`, notes the sufficient conditions
`h₁ ≡ h₂ [MOD k]` or `h₁ * h₂ ≡ 1 [MOD k]`, notes that these are also necessary whenever `k` is
prime, and the answer cites the Jabuka–Robins–Wang congruence criterion
`k ∣ (h₁ - h₂) * (h₁ * h₂ - 1)` (derived via Dedekind reciprocity).

The earlier edition `mo-201549` was flagged because it only checked the prime-modulus
equivalence for the 8 hardcoded small primes `k ∈ {2, 3, 5, 7, 11, 13, 17, 19}` via `decide`.
This correction formalizes the full general theory for all moduli `k`:
1. Dedekind reciprocity: for all positive coprime `h, k : ℕ`,
   `12 * h * k * (s(h, k) + s(k, h)) = h^2 + k^2 + 1 - 3 * h * k`.
2. General sufficient conditions: for all `k ≥ 1` and `h₁, h₂` coprime to `k`, if
   `h₁ ≡ h₂ [MOD k]` or `h₁ * h₂ ≡ 1 [MOD k]`, then `s(h₁, k) = s(h₂, k)`.
3. Necessary congruence (Jabuka–Robins–Wang): for all `k ≥ 1` and `h₁, h₂` coprime to `k`, if
   `s(h₁, k) - s(h₂, k) ∈ ℤ` (in particular if `s(h₁, k) = s(h₂, k)`), then
   `(k : ℤ) ∣ ((h₁ : ℤ) - h₂) * ((h₁ : ℤ) * h₂ - 1)`.
4. Complete characterization for all primes `p`: for every prime `p` and all `h₁, h₂ ∈ Ico 1 p`,
   `s(h₁, p) = s(h₂, p) ↔ h₁ ≡ h₂ [MOD p] ∨ h₁ * h₂ ≡ 1 [MOD p]`.

Source: https://mathoverflow.net/questions/201549
-/

namespace OMA.S_mo_201549_c2

/-- The classical Dedekind sum `s(h, k)` over the rationals. -/
def dedekind (h k : ℕ) : ℚ :=
  ∑ r ∈ Finset.Ico 1 k, ((r : ℚ) / k) * ((h * r : ℚ) / k - (⌊(h * r : ℚ) / k⌋ : ℚ) - 1 / 2)

theorem main :
    (∀ h k : ℕ, 0 < h → 0 < k → Nat.Coprime h k →
      12 * (h : ℚ) * (k : ℚ) * (dedekind h k + dedekind k h) =
        (h : ℚ) ^ 2 + (k : ℚ) ^ 2 + 1 - 3 * (h : ℚ) * (k : ℚ)) ∧
    (∀ k h₁ h₂ : ℕ, 0 < k → Nat.Coprime h₁ k → Nat.Coprime h₂ k →
      (h₁ ≡ h₂ [MOD k] ∨ h₁ * h₂ ≡ 1 [MOD k]) → dedekind h₁ k = dedekind h₂ k) ∧
    (∀ k h₁ h₂ : ℕ, 0 < k → Nat.Coprime h₁ k → Nat.Coprime h₂ k →
      (∃ m : ℤ, dedekind h₁ k - dedekind h₂ k = (m : ℚ)) →
      (k : ℤ) ∣ ((h₁ : ℤ) - (h₂ : ℤ)) * ((h₁ : ℤ) * (h₂ : ℤ) - 1)) ∧
    (∀ p : ℕ, Nat.Prime p → ∀ h₁ ∈ Finset.Ico 1 p, ∀ h₂ ∈ Finset.Ico 1 p,
      dedekind h₁ p = dedekind h₂ p ↔ (h₁ ≡ h₂ [MOD p] ∨ h₁ * h₂ ≡ 1 [MOD p])) := by
  sorry

end OMA.S_mo_201549_c2
