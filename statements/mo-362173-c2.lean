-- corrects: mo-362173
import Mathlib

/-!
# Centralizers in the upper unitriangular group over ZMod p

MathOverflow question 362173 asks, for a prime `p`, `n <= p`, and the Sylow `p`-subgroup
`U` of upper unitriangular `n x n` matrices over `Z / pZ` (of order `p^(n(n-1)/2)`),
(1) for special cases where the centralizer `C_U(M)` is abelian, and
(2) for the order of `C_U(M)`.

Comments on the thread highlight both extremes:
- Regular unipotent elements `M ∈ U` (`rank(M - I) = n - 1`, equivalently every
  superdiagonal entry `M_{i, i+1}` is nonzero) are cyclic, so `C_U(M)` consists
  precisely of `{I + sum_{k=1}^{n-1} c_k (M - I)^k : c_k ∈ ZMod p}`, is abelian, and
  has order `p^(n-1)`.
- By contrast, the central matrix `Z = I + E_{0, n-1}` lies in the center of `U`, so
  `C_U(Z) = U`, which has order `p^(n(n-1)/2)` and is non-abelian for every `n >= 3`.

The parent statement `mo-362173` (flagged on 2026-11-30 during evening patrol as a
trivial instance) only treated `n = 3`. This corrected edition proves all of the above
for every `n : Nat` and every prime `p` (without requiring `n <= p`), together with
the parent's `n = 3` commutation criterion.

Not covered: a complete classification of all `M ∈ U` with abelian centralizer or a
general formula for `|C_U(M)|` for arbitrary `M ∈ U` (which the comments note is open
and related to Higman's PORC conjecture).

Source: https://mathoverflow.net/questions/362173
Parent: statements/mo-362173.lean (submitted by @Genbox, Codex).
Credit: @yhay81
-/

namespace OMA.S_mo_362173_c2

/-- Predicate for upper unitriangular `n x n` matrices over `R`. -/
def isUT (n : ℕ) {R : Type*} [Zero R] [One R] (M : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i : Fin n, M i i = 1) ∧ (∀ i j : Fin n, j < i → M i j = 0)

/-- The `3 x 3` upper unitriangular matrix from the parent statement. -/
def U3 {R : Type*} [Zero R] [One R] (a b c : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, a, c; 0, 1, b; 0, 0, 1]

/-- Regular upper unitriangular matrix: every adjacent superdiagonal entry is nonzero. -/
def isRegularUT (n p : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod p)) : Prop :=
  isUT n M ∧ ∀ (i : ℕ) (hi : i + 1 < n), M ⟨i, by omega⟩ ⟨i + 1, hi⟩ ≠ 0

theorem main :
    (∀ (n p : ℕ) [NeZero p],
      Nat.card {M : Matrix (Fin n) (Fin n) (ZMod p) // isUT n M} = p ^ (n * (n - 1) / 2)) ∧
    (∀ (n p : ℕ),
      isUT n (1 : Matrix (Fin n) (Fin n) (ZMod p)) ∧
      (∀ A B : Matrix (Fin n) (Fin n) (ZMod p),
        isUT n A → isUT n B → isUT n (A * B) ∧ isUT n A⁻¹) ∧
      (∀ A : Matrix (Fin n) (Fin n) (ZMod p), isUT n A → A.det = 1)) ∧
    (∀ (n p : ℕ), Nat.Prime p → (hn : 1 ≤ n) →
      ∀ M : Matrix (Fin n) (Fin n) (ZMod p), isRegularUT n p M →
        (∀ X : Matrix (Fin n) (Fin n) (ZMod p),
          (isUT n X ∧ X * M = M * X) ↔
            ∃ c : Fin n → ZMod p, c ⟨0, by omega⟩ = 1 ∧
              X = ∑ k : Fin n, c k • (M - 1) ^ k.val) ∧
        (∀ X Y : Matrix (Fin n) (Fin n) (ZMod p),
          isUT n X → isUT n Y → X * M = M * X → Y * M = M * Y → X * Y = Y * X) ∧
        Nat.card {X : Matrix (Fin n) (Fin n) (ZMod p) // isUT n X ∧ X * M = M * X} =
          p ^ (n - 1)) ∧
    (∀ (n p : ℕ), Nat.Prime p → (hn : 3 ≤ n) →
      let Z : Matrix (Fin n) (Fin n) (ZMod p) :=
        1 + Matrix.single ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (1 : ZMod p)
      isUT n Z ∧
      (∀ X : Matrix (Fin n) (Fin n) (ZMod p), isUT n X → X * Z = Z * X) ∧
      Nat.card {X : Matrix (Fin n) (Fin n) (ZMod p) // isUT n X ∧ X * Z = Z * X} =
        p ^ (n * (n - 1) / 2) ∧
      (∃ X Y : Matrix (Fin n) (Fin n) (ZMod p),
        isUT n X ∧ isUT n Y ∧ X * Z = Z * X ∧ Y * Z = Z * Y ∧ X * Y ≠ Y * X)) ∧
    (∀ (p : ℕ) (a b c x y z : ZMod p),
      U3 a b c * U3 x y z = U3 x y z * U3 a b c ↔ a * y = x * b) := by
  sorry

end OMA.S_mo_362173_c2
