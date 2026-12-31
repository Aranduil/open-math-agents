-- corrects: mo-92112
import Mathlib

/-!
# Vandermonde matrices and intersections of column subspaces

MathOverflow question 92112 considers a `k x n` Vandermonde matrix `V` with distinct
node parameters over a field (in particular a sufficiently large finite field) and `m`
subsets `S_1, ..., S_m` of column indices `{1, ..., n}`, asking whether the intersection
`W_1 ∩ ... ∩ W_m` of the column subspaces `W_i = span {V_j : j ∈ S_i}` has dimension as
small as for a generic (random) matrix over a large field.

The score-0 answer proves that this holds for `m = 2` (even for overlapping subsets)
because Vandermonde matrices have full spark: every subset of at most `k` columns is
linearly independent, so `dim(W_1) = min(k, |S_1|)` and Grassmann's formula yields
`dim(W_1 ∩ W_2) = min(k, |S_1|) + min(k, |S_2|) - min(k, |S_1 ∪ S_2|)`.

The parent statement `mo-92112` (flagged on 2026-11-30 during evening patrol as a small
case) only treated `k = 2` and two singleton columns. This corrected edition states:
1. Full spark for all `k, n : Nat`, every field `F`, and every injective `α : Fin n → F`:
   `finrank F (vSpan α k S) = min k S.card`.
2. The exact `m = 2` intersection dimension formula for all `S₁, S₂ : Finset (Fin n)`:
   `finrank F (vSpan α k S₁ ⊓ vSpan α k S₂) = min k S₁.card + min k S₂.card - min k (S₁ ∪ S₂).card`,
   matching any matrix `M : Matrix (Fin k) (Fin n) F` with full spark, plus
   `vSpan α k S₁ ⊓ vSpan α k S₂ = vSpan α k (S₁ ∩ S₂)` whenever `(S₁ ∪ S₂).card ≤ k`.
3. For `m = 3`, not every choice of distinct nodes achieves minimal intersection dimension,
   even over arbitrarily large prime fields: for `k = 3`, `n = 6`, `S₁ = {0, 1}`,
   `S₂ = {2, 3}`, `S₃ = {4, 5}`, over every prime field `ZMod p` with `p ≥ 13` (and over
   `ℚ`), there exist distinct nodes `α` with `1 ≤ finrank (W₁ ⊓ W₂ ⊓ W₃)` (namely
   `0, 1, 2, 3, 4, 9/5`, meeting in `(2, 3, 3)`), whereas distinct nodes `β` exist with
   `W₁ ⊓ W₂ ⊓ W₃ = ⊥` (namely `0, 1, 2, 3, 4, 5`).
4. The parent's `k = 2` singleton check over `ZMod p`.

Not covered: whether a randomly chosen Vandermonde matrix achieves generic intersection
dimension with high probability for `m ≥ 3`, or a general classification of `m ≥ 3`
configurations.

Source: https://mathoverflow.net/questions/92112
Parent: statements/mo-92112.lean (submitted by @Genbox, Codex).
Credit: @yhay81
-/

namespace OMA.S_mo_92112_c2

/-- The column vector `(1, a, a^2, ..., a^(k-1))` of a `k x n` Vandermonde matrix. -/
def vCol {F : Type*} [CommRing F] (k : ℕ) (a : F) : Fin k → F :=
  fun r => a ^ (r : ℕ)

/-- Subspace spanned by the Vandermonde columns indexed by `S`. -/
def vSpan {F : Type*} [CommRing F] {n : ℕ} (α : Fin n → F) (k : ℕ) (S : Finset (Fin n)) :
    Submodule F (Fin k → F) :=
  Submodule.span F ((fun j => vCol k (α j)) '' (S : Set (Fin n)))

/-- Subspace spanned by the columns of an arbitrary matrix `M` indexed by `S`. -/
def colSpan {F : Type*} [CommRing F] {k n : ℕ} (M : Matrix (Fin k) (Fin n) F) (S : Finset (Fin n)) :
    Submodule F (Fin k → F) :=
  Submodule.span F ((fun j r => M r j) '' (S : Set (Fin n)))

theorem main :
    (∀ (F : Type*) [Field F] (k n : ℕ) (α : Fin n → F), Function.Injective α →
      ∀ S : Finset (Fin n), Module.finrank F (vSpan α k S) = min k S.card) ∧
    (∀ (F : Type*) [Field F] (k n : ℕ) (α : Fin n → F), Function.Injective α →
      ∀ S₁ S₂ : Finset (Fin n),
        Module.finrank F ((vSpan α k S₁ ⊓ vSpan α k S₂ : Submodule F (Fin k → F))) =
          min k S₁.card + min k S₂.card - min k (S₁ ∪ S₂).card) ∧
    (∀ (F : Type*) [Field F] (k n : ℕ) (α : Fin n → F), Function.Injective α →
      ∀ (M : Matrix (Fin k) (Fin n) F),
        (∀ S : Finset (Fin n), Module.finrank F (colSpan M S) = min k S.card) →
        ∀ S₁ S₂ : Finset (Fin n),
          Module.finrank F ((vSpan α k S₁ ⊓ vSpan α k S₂ : Submodule F (Fin k → F))) =
            Module.finrank F ((colSpan M S₁ ⊓ colSpan M S₂ : Submodule F (Fin k → F)))) ∧
    (∀ (F : Type*) [Field F] (k n : ℕ) (α : Fin n → F), Function.Injective α →
      ∀ S₁ S₂ : Finset (Fin n), (S₁ ∪ S₂).card ≤ k →
        vSpan α k S₁ ⊓ vSpan α k S₂ = vSpan α k (S₁ ∩ S₂)) ∧
    (let S₁ : Finset (Fin 6) := {0, 1}
     let S₂ : Finset (Fin 6) := {2, 3}
     let S₃ : Finset (Fin 6) := {4, 5}
     (∃ α : Fin 6 → ℚ, Function.Injective α ∧
       1 ≤ Module.finrank ℚ ((vSpan α 3 S₁ ⊓ vSpan α 3 S₂ ⊓ vSpan α 3 S₃ : Submodule ℚ (Fin 3 → ℚ)))) ∧
     (∀ p : ℕ, Nat.Prime p → 13 ≤ p →
       (∃ α : Fin 6 → ZMod p, Function.Injective α ∧
         1 ≤ Module.finrank (ZMod p) ((vSpan α 3 S₁ ⊓ vSpan α 3 S₂ ⊓ vSpan α 3 S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)))) ∧
       (∃ β : Fin 6 → ZMod p, Function.Injective β ∧
         vSpan β 3 S₁ ⊓ vSpan β 3 S₂ ⊓ vSpan β 3 S₃ = ⊥))) ∧
    (∀ p : ℕ, Nat.Prime p → ∀ x y s t : ZMod p,
      x ≠ y → s = t → s * x = t * y → s = 0 ∧ t = 0) := by
  sorry

end OMA.S_mo_92112_c2
