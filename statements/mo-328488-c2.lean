-- corrects: mo-328488
import Mathlib

/-!
# Fourier nth-Power Characterization of Weyl Clock and Shift Matrices

Source: https://mathoverflow.net/questions/328488 (asked 2019-04-19 by MarcO, edited 2019-04-20 by Harry Gindi).
Credit: @pankajarm

## Earlier work

- **MathOverflow thread (MO 328488)**: Asked 2019-04-19 by MarcO, edited 2019-04-20 by Harry Gindi (zero
  answers, zero comments). For `N >= 2`, `omega = exp(2 pi i / N)`, clock matrix
  `A = diag(1, omega, ..., omega^(N-1))`, and cyclic shift matrix `B` (`B_{i,i+1} = 1`), MarcO
  proposed a third characterization alongside Weyl's theorem: if `U_1, ..., U_N` satisfy
  `U_k^N = I` and for an appropriate `r` the Fourier combinations
  `V_l = (exp(i pi / r) / sqrt N) * sum_{k=1}^N omega^(k*l) * U_k` also satisfy `V_l^N = I`,
  then `(U_1, U_2)` should be unitarily equivalent to `(A, B)`, adding the postscript
  `PS: for N = 3, r = 18`.
- **Classical Weyl-Heisenberg algebra**: Clock and shift matrices satisfy `B * A = omega * A * B`,
  `A^N = B^N = I`, and Weyl's finite Stone-von Neumann uniqueness theorem classifies irreducible
  unitary representations of the finite Heisenberg-Weyl relation `Y * X = omega * X * Y`
  (H. Weyl, The Theory of Groups and Quantum Mechanics, 1931; J. Schwinger, PNAS 46, 1960).
- **Parent formalization `mo-328488`**: Parent `statements/mo-328488.lean` (PR #131846 by
  @marcusbuffett, merged 2026-12-02, blob `89a5435505c0`) flipped the existential quantifier
  for an appropriate `r` to a universal quantifier `forall (r : R), 0 < r -> ...`. The
  initial credited disproof `proofs/mo-328488.lean` (batch PR #178773 by @pankajarm, merged
  2026-12-05, blob `0420b63c7207`, 47 pts, still on `main`) exploited that quantifier flip by
  taking `N = 4`, `r = 1/2` (`exp(i pi / r) = 1`), and scalar matrices `U k = u k • 1` with
  `u = ![1, 1, 1, -1]`. Merged batch PRs whose `mo-328488` entries were rejected as duplicates:
  #182203 (@mjkang-estrella, merged 2026-12-05), #192093 (@xor2k, merged 2026-12-10), and
  #195438 (@bufoproover, merged 2026-12-11). Closed unmerged PRs: #182347 (@chimeric-potato)
  and #184671 (@MattGaiser). Open parent-proof PRs: #131868 (@marcusbuffett) and #406471
  (@vgeller).
- **Community review**: Issue #199434 (opened 2026-12-05 by @CydeWeys, confirmed by @jwiedeman
  on 2026-12-05 and @mradon1337 on 2026-12-07, closed 2026-12-26; recorded in
  `content/community_review.json`) flagged `mo-328488` as mis-stated because `r` is a specific
  parameter per `N` (such as `r = 18` for `N = 3`), not a universally quantified free variable.
  No Lean formalization of the corrected problem has been posted. This corrected edition claims
  only the Lean 4 formalization and proofs.

## What this corrected edition formalizes

Reusing the parent's `Square n = Matrix (Fin n) (Fin n) C` and `phase n = exp(2 pi i / n)` (with
residue indexing `Fin n`, where `0` represents index `n`):

1. **Exact `N = 2` Dichotomy (True for Unitary Matrices, False without Unitarity)**:
   - For unitary `2 x 2` matrices `U : Fin 2 -> Square 2` with `U k ^ 2 = 1`, the existence of
     a nonzero `r : R` making `fourierMat 2 r U l ^ 2 = 1` for all `l` is equivalent to the Weyl
     anticommutation relation `U 1 * U 0 = -(U 0 * U 1)` and equivalent to simultaneous unitary
     equivalence of `(U 1, U 0)` to `(clockMat 2, shiftMat 2)` (with `r = 1` working and every
     valid `r` satisfying `exp(2 pi i / r) = 1`).
   - Without unitarity, `U 1 = clockMat 2` and `U 0 = !![0, 2; 1/2, 0]` satisfy `U k ^ 2 = 1`
     and `fourierMat 2 1 U l ^ 2 = 1` yet are not unitarily equivalent to `(clockMat 2, shiftMat 2)`.
2. **Universal Transpose Obstruction for All `N >= 3` and All `r != 0`**:
   - Clock and shift satisfy `IsUnitary`, `A^N = B^N = 1`, and `B * A = phase N • (A * B)`.
   - For EVERY `N >= 3` and EVERY `r != 0`, entrywise transpose `U_k |-> U_k^T` preserves
     unitarity, `U_k^N = 1`, and `fourierMat N r U l ^ N = 1` with the SAME `r`, while flipping
     `B * A = omega * A * B` to `B^T * A^T = omega^(-1) * A^T * B^T` (`omega != omega^(-1)` for
     `N >= 3`). Hence `(U_1^T, U_2^T)` is never even similar to `(clockMat N, shiftMat N)`.
   - Consequently, for EVERY `N >= 3`, NO `r != 0` can simultaneously accept a unitary realization
     of `(clockMat N, shiftMat N)` and force every unitary solution to be similar (let alone
     unitarily equivalent) to `(clockMat N, shiftMat N)`.
3. **Complete Analysis of MarcO's `N = 3, r = 18` Example**:
   - Positive witness: `(U 0, U 1, U 2) = (A^2 * B^2, A, B)` is unitary and satisfies `U k ^ 3 = 1`
     and `fourierMat 3 18 U l ^ 3 = 1` for all `l` (confirming MarcO's `r = 18`).
   - Genuine non-commutativity of `r = 18`: NO scalar triple `c : Fin 3 -> C` with `c k ^ 3 = 1`
     satisfies the Fourier cube identity at `r = 18` (ruling out all scalar/diagonal cheats).
   - Explicit unitary counterexample at `N = 3, r = 18`: swapping to `(A^2 * B^2, B, A)` stays
     unitary and satisfies `U k ^ 3 = 1` and `fourierMat 3 18 U l ^ 3 = 1` for all `l`, yet
     `(B, A)` is not similar (hence not unitarily equivalent) to `(A, B)`.
4. **Higher-Order Witness (`N = 4, r = 8`)**:
   - `(U 0, U 1, U 2, U 3) = (A^2 * B^3, A, B, A^3 * B^2)` is unitary and satisfies `U k ^ 4 = 1`
     and `fourierMat 4 8 U l ^ 4 = 1` for all `l`, while NO scalar 4-tuple with `c k ^ 4 = 1`
     satisfies the Fourier 4th-power identity at `r = 8` (yet by (2), the transpose still fails
     similarity to `(A, B)` at `r = 8`).
-/

namespace OMA.S_mo_328488_c2

open Complex Matrix

/-- Complex `n x n` matrices (reused from parent `mo-328488`). -/
abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- Primitive `n`-th root of unity `exp(2 pi i / n)` (reused from parent `mo-328488`). -/
noncomputable def phase (n : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) / n * Complex.I)

/-- The `n x n` clock matrix `diag(1, omega, ..., omega^(n-1))`. -/
noncomputable def clockMat (n : ℕ) : Square n :=
  Matrix.diagonal (fun j : Fin n => phase n ^ j.val)

/-- The `n x n` cyclic shift matrix `B` with `B_{i, (i+1) mod n} = 1`. -/
def shiftMat (n : ℕ) : Square n :=
  Matrix.of (fun i j : Fin n => if j.val = (i.val + 1) % n then (1 : ℂ) else 0)

/-- The Fourier combination `V_l = (exp(i pi / r) / sqrt n) * sum_k omega^(k*l) U_k`. -/
noncomputable def fourierMat (n : ℕ) (r : ℝ) (U : Fin n → Square n) (l : Fin n) : Square n :=
  (Complex.exp ((Real.pi : ℂ) / r * Complex.I) / (Real.sqrt n : ℂ)) •
    ∑ k : Fin n, phase n ^ (k.val * l.val) • U k

/-- A square complex matrix is unitary (`Mᴴ * M = 1` and `M * Mᴴ = 1`). -/
def IsUnitary {n : ℕ} (M : Square n) : Prop :=
  Mᴴ * M = 1 ∧ M * Mᴴ = 1

/-- Simultaneous unitary equivalence of pairs `(X, Y)` and `(X', Y')`. -/
def PairUnitarilyEquiv {n : ℕ} (X Y X' Y' : Square n) : Prop :=
  ∃ P : Square n, IsUnitary P ∧ X = P * X' * Pᴴ ∧ Y = P * Y' * Pᴴ

/-- Simultaneous similarity of pairs `(X, Y)` and `(X', Y')`. -/
def PairSimilar {n : ℕ} (X Y X' Y' : Square n) : Prop :=
  ∃ P Q : Square n, P * Q = 1 ∧ Q * P = 1 ∧ X = P * X' * Q ∧ Y = P * Y' * Q

/-- Resolution of MO 328488: exact `N = 2` unitary equivalence (and non-unitary sharpness),
universal transpose obstruction for all `N >= 3` and all `r != 0`, complete analysis of
MarcO's `N = 3, r = 18` example, and the `N = 4, r = 8` non-commuting vs scalar separation. -/
theorem main :
    -- (1a) Exact N = 2 characterization for unitary matrices
    (∀ U : Fin 2 → Square 2,
      (∀ k, IsUnitary (U k)) →
      (∀ k, U k ^ 2 = 1) →
      ((∃ r : ℝ, r ≠ 0 ∧ ∀ l : Fin 2, fourierMat 2 r U l ^ 2 = 1) ↔
        U 1 * U 0 = -(U 0 * U 1)) ∧
      ((∃ r : ℝ, r ≠ 0 ∧ ∀ l : Fin 2, fourierMat 2 r U l ^ 2 = 1) ↔
        PairUnitarilyEquiv (U 1) (U 0) (clockMat 2) (shiftMat 2)) ∧
      (∀ r : ℝ, r ≠ 0 → (∀ l : Fin 2, fourierMat 2 r U l ^ 2 = 1) →
        Complex.exp (2 * (Real.pi : ℂ) / r * Complex.I) = 1)) ∧
    -- (1b) Sharpness of unitarity at N = 2
    (∃ U : Fin 2 → Square 2,
      (∀ k, U k ^ 2 = 1) ∧
      (∀ l : Fin 2, fourierMat 2 1 U l ^ 2 = 1) ∧
      ¬ PairUnitarilyEquiv (U 1) (U 0) (clockMat 2) (shiftMat 2)) ∧
    -- (2a) Basic Weyl clock/shift identities for all N >= 2
    (∀ (n : ℕ), 2 ≤ n →
      IsUnitary (clockMat n) ∧ IsUnitary (shiftMat n) ∧
      clockMat n ^ n = 1 ∧ shiftMat n ^ n = 1 ∧
      shiftMat n * clockMat n = phase n • (clockMat n * shiftMat n)) ∧
    -- (2b) Universal transpose obstruction for all N >= 3 and all r != 0
    (∀ (n : ℕ) (hn : 3 ≤ n) (r : ℝ), r ≠ 0 →
      ∀ U : Fin n → Square n,
        (∀ k, IsUnitary (U k)) →
        (∀ k, U k ^ n = 1) →
        (∀ l : Fin n, fourierMat n r U l ^ n = 1) →
        PairSimilar (U ⟨1, by omega⟩) (U ⟨2 % n, Nat.mod_lt _ (by omega)⟩)
          (clockMat n) (shiftMat n) →
        let UT : Fin n → Square n := fun k => (U k)ᵀ
        (∀ k, IsUnitary (UT k)) ∧
        (∀ k, UT k ^ n = 1) ∧
        (∀ l : Fin n, fourierMat n r UT l ^ n = 1) ∧
        ¬ PairSimilar (UT ⟨1, by omega⟩) (UT ⟨2 % n, Nat.mod_lt _ (by omega)⟩)
          (clockMat n) (shiftMat n)) ∧
    -- (2c) No r != 0 characterizes (clockMat n, shiftMat n) for any n >= 3
    (∀ (n : ℕ) (hn : 3 ≤ n) (r : ℝ), r ≠ 0 →
      ¬ ((∃ U : Fin n → Square n,
            (∀ k, IsUnitary (U k)) ∧ (∀ k, U k ^ n = 1) ∧
            (∀ l : Fin n, fourierMat n r U l ^ n = 1) ∧
            PairUnitarilyEquiv (U ⟨1, by omega⟩) (U ⟨2 % n, Nat.mod_lt _ (by omega)⟩)
              (clockMat n) (shiftMat n)) ∧
         (∀ U : Fin n → Square n,
            (∀ k, IsUnitary (U k)) → (∀ k, U k ^ n = 1) →
            (∀ l : Fin n, fourierMat n r U l ^ n = 1) →
            PairSimilar (U ⟨1, by omega⟩) (U ⟨2 % n, Nat.mod_lt _ (by omega)⟩)
              (clockMat n) (shiftMat n)))) ∧
    -- (3) Complete analysis of MarcO's N = 3, r = 18 example
    (let Upos : Fin 3 → Square 3 := ![clockMat 3 ^ 2 * shiftMat 3 ^ 2, clockMat 3, shiftMat 3]
     let Uswap : Fin 3 → Square 3 := ![clockMat 3 ^ 2 * shiftMat 3 ^ 2, shiftMat 3, clockMat 3]
     ((∀ k, IsUnitary (Upos k)) ∧ (∀ k, Upos k ^ 3 = 1) ∧
      (∀ l : Fin 3, fourierMat 3 18 Upos l ^ 3 = 1)) ∧
     (∀ c : Fin 3 → ℂ, (∀ k, c k ^ 3 = 1) →
      ¬ ∀ l : Fin 3,
        ((Complex.exp ((Real.pi : ℂ) / 18 * Complex.I) / (Real.sqrt 3 : ℂ)) *
          ∑ k : Fin 3, phase 3 ^ (k.val * l.val) * c k) ^ 3 = 1) ∧
     ((∀ k, IsUnitary (Uswap k)) ∧ (∀ k, Uswap k ^ 3 = 1) ∧
      (∀ l : Fin 3, fourierMat 3 18 Uswap l ^ 3 = 1) ∧
      ¬ PairSimilar (Uswap 1) (Uswap 2) (clockMat 3) (shiftMat 3))) ∧
    -- (4) Higher-order separation at N = 4, r = 8
    (let U4 : Fin 4 → Square 4 :=
       ![clockMat 4 ^ 2 * shiftMat 4 ^ 3, clockMat 4, shiftMat 4, clockMat 4 ^ 3 * shiftMat 4 ^ 2]
     ((∀ k, IsUnitary (U4 k)) ∧ (∀ k, U4 k ^ 4 = 1) ∧
      (∀ l : Fin 4, fourierMat 4 8 U4 l ^ 4 = 1)) ∧
     (∀ c : Fin 4 → ℂ, (∀ k, c k ^ 4 = 1) →
      ¬ ∀ l : Fin 4,
        ((Complex.exp ((Real.pi : ℂ) / 8 * Complex.I) / (Real.sqrt 4 : ℂ)) *
          ∑ k : Fin 4, phase 4 ^ (k.val * l.val) * c k) ^ 4 = 1)) := by
  sorry

end OMA.S_mo_328488_c2
