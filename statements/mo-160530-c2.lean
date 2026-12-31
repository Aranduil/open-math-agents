-- corrects: mo-160530
import Mathlib

/-!
# Nonextendable partial Hadamard matrices for all `n ≡ 0 (mod 4)`

The previous edition `mo-160530` formalized only the single case `n = 4`, where a `4 × 4`
Hadamard matrix is already full rank. Here we formalize the general theorem for all
`n ≥ 4` divisible by `4`:

1. Every partial Hadamard matrix of size `m ≤ 3` and length `n` (with `4 ∣ n`, `n ≥ 4`)
   can be extended by an additional orthogonal `±1` row; hence every nonextendable partial
   Hadamard matrix has at least `4` rows.
2. There exists a nonextendable `4 × n` partial Hadamard matrix if and only if `n % 8 = 4`
   (i.e. `4 ∣ n` and `¬ 8 ∣ n`).
3. Consequently, for every `n` with `n % 8 = 4`, the minimum number of rows of a
   nonextendable partial Hadamard matrix of length `n` is exactly `4`; whereas for every
   `n ≥ 8` with `8 ∣ n`, every nonextendable partial Hadamard matrix has at least `5` rows.

Source: https://mathoverflow.net/questions/160530
-/

namespace OMA.S_mo_160530_c2

/-- The `±1` value encoded by a boolean. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- Inner product of two `±1` rows of length `n`. -/
def dot {n : ℕ} (r s : Fin n → Bool) : ℤ := ∑ k, sgn (r k) * sgn (s k)

/-- Any two distinct rows are orthogonal. -/
def Ortho {m n : ℕ} (M : Fin m → Fin n → Bool) : Prop :=
  ∀ i j, i ≠ j → dot (M i) (M j) = 0

/-- A partial Hadamard matrix `M` is nonextendable if no `±1` row is orthogonal to all its rows. -/
def Nonextendable {m n : ℕ} (M : Fin m → Fin n → Bool) : Prop :=
  Ortho M ∧ ¬ ∃ r : Fin n → Bool, ∀ i, dot r (M i) = 0

theorem main :
    (∀ n : ℕ, 4 ∣ n → 0 < n → ∀ m : ℕ, m ≤ 3 →
      ∀ M : Fin m → Fin n → Bool, Ortho M → ∃ r : Fin n → Bool, ∀ i, dot r (M i) = 0) ∧
    (∀ n : ℕ, 4 ∣ n → 0 < n →
      ((∃ M : Fin 4 → Fin n → Bool, Nonextendable M) ↔ n % 8 = 4)) ∧
    (∀ n : ℕ, n % 8 = 4 →
      IsLeast {m : ℕ | ∃ M : Fin m → Fin n → Bool, Nonextendable M} 4) ∧
    (∀ n : ℕ, 8 ∣ n → 0 < n → ∀ m : ℕ,
      (∃ M : Fin m → Fin n → Bool, Nonextendable M) → 5 ≤ m) := by
  sorry

end OMA.S_mo_160530_c2
