-- corrects: mo-360988
import Mathlib

/-!
# Integrality certification of A B^(-1) via Dixon x-adic lifting and quadratic lifting

Source: https://mathoverflow.net/questions/360988 (asked by student on 2020-05-21).

The parent statement `mo-360988` (`statements/mo-360988.lean` blob `6d9de9f848d4`, added in merged
PR #106575 `@max-otc`, 2026-11-29 to 2026-12-02; proof `proofs/mo-360988.lean` blob
`010bc24d9396`, added in merged PR #106789 `@max-otc`, 2026-11-29 to 2026-12-02, holding 47 pts
on the live API; flagged in `content/community_review.json` and review issue #233276) stated only
the elementary Cramer adjugate divisibility criterion `B.det | (A * B.adjugate) i j`, completely
omitting `x`-adic expansions, why multiplying separate `x`-adic expansions of `A` and `B^(-1)`
fails, Dixon's linear `x`-adic lifting for `Y B = A`, and quadratic lifting certification.

This corrected edition reuses the parent's `overRat` map and formalizes the complete `x`-adic
integrality certification theory for nonsingular integer matrices `A, B : Matrix (Fin n) (Fin n) Z`
and any base `x : Z` with `3 <= x` and `IsCoprime B.det x` (equivalently `B` invertible mod `x`):
1. **Dixon's Linear `x`-adic Lifting Certification (`Y B = A`)**:
   Using balanced digits `balMod x a in (-(x/2), x/2]` (`balMod x a = a mod x` if `2 * (a % x) <= x`,
   else `(a % x) - x`) and any modular inverse `B0` of `B` modulo `x` (`forall i j, x | (B * B0 - 1) i j`),
   define the Dixon lifting recurrence starting from `R_0 = A, Y_0 = 0`:
     `C_k = (R_k * B0).map (balMod x)`,
     `R_{k+1} = (R_k - C_k * B).map (fun z => z / x)`,
     `Y_{k+1} = Y_k + (x ^ k) • C_k`.
   - **Exact Lifting Invariant (`forall k`)**: `x ^ k • R_k + Y_k * B = A` (with exact division by `x`
     at every step).
   - **Exact Integrality Equivalence**:
     `(exists Y : Matrix (Fin n) (Fin n) Z, overRat Y = overRat A * (overRat B)^(-1))`
     `<-> (forall i j, B.det | (A * B.adjugate) i j)`
     `<-> (exists k : N, dixonRem x B B0 A k = 0)`
     `<-> (dixonRem x B B0 A K = 0)`
     for EVERY explicit horizon `K : N` satisfying
     `3 * (n * Nat.factorial (n - 1) * M_A * M_B ^ (n - 1) : Z) <= x ^ K - 1`
     whenever `forall i j, |A i j| <= M_A` and `forall i j, |B i j| <= M_B` (`1 <= n`).
     Moreover, whenever `dixonRem x B B0 A k = 0`, `Y_k = dixonPartial x B B0 A k` satisfies
     `Y_k * B = A` and `R_m = 0, C_m = 0` for all `m >= k`.
2. **Quadratic Lifting Certification (`O(log K)` steps, Newton-Hensel / Double-Plus-One spirit)**:
   Starting from `B0` with `B * B0 = 1 (mod x)`, the Hensel-Newton iteration
   `henselInv B x B0 (d + 1) = (2 • B_d - B_d * B * B_d).map (fun z => z % x ^ (2 ^ (d + 1)))`
   maintains `B * B_d = 1 (mod x ^ (2 ^ d))` for all `d : N`. Consequently, setting
   `Y_quad = (A * B_d).map (balMod (x ^ (2 ^ d)))`, whenever `3 * (n * (n - 1)! * M_A * M_B^(n - 1)) <= x ^ (2 ^ d) - 1`:
     `(exists Y, overRat Y = overRat A * (overRat B)^(-1)) <-> Y_quad * B = A`.
3. **Exact Diagnosis of Why the Asker's Separate-Expansion and Nonnegative-Digit Approaches Fail**:
   - **Unimodularity Dichotomy (`B^(-1)` expansion)**: For every `1 <= n`, `3 <= x`, nonsingular `B`
     with `B * B0 = 1 (mod x)`, the balanced `x`-adic expansion of `B^(-1)` (`A = 1`) terminates
     (`exists k, dixonRem x B B0 1 k = 0`) IF AND ONLY IF `IsUnit B.det` (`|B.det| = 1`).
     Whenever `¬ IsUnit B.det` (witnessed concretely by `A = B = (2 : Z) • 1` at `x = 3`),
     `A B^(-1) = 1` IS integral and Dixon lifting for `Y B = A` terminates at `k = 1`, YET the
     `x`-adic expansion of `B^(-1)` has infinitely many nonzero digits (`forall k, exists m >= k, dixonDigit x B B0 1 m != 0`).
   - **Nonnegative-Digit Trap**: Under nonnegative `x`-adic lifting digits `z % x in [0, x - 1]`,
     for `A = -B` (`A B^(-1) = -1`, integral!), every digit for `k >= 0` is `(x - 1) • 1 != 0`
     and every residual equals `-B != 0` forever, explaining why balanced digits (or explicit
     sign/termination handling) are necessary.

Earlier work:
- MathOverflow 360988 (Integrality certification for product of two matrices `A B^(-1)`, asked by
  student on 2020-05-21; comments by darij grinberg on 2020-05-21, student on 2020-05-21 citing
  J. D. Dixon 1982 and C. Pauderis & A. Storjohann 2012, and LSpice on 2020-05-23; 1 unaccepted
  self-answer #361119 by student on 2020-05-23 explaining that the `x`-adic series of `B^(-1)`
  diverges when `B` is not unimodular and switching to Dixon's algorithm for `Y B = A`).
- Published literature formalized here: J. D. Dixon, Exact solution of linear equations using
  `p`-adic expansions, Numer. Math. 40 (1982), 137-141; A. Storjohann, The shifted number system
  for fast linear algebra on integer matrices, J. Complexity 21 (2005), Sec. 11 (Theorems 46 and
  49); C. Pauderis & A. Storjohann, Deterministic unimodularity certification, Proc. ISSAC 2012,
  281-288; classical Hensel-Newton quadratic lifting and Cramer/Leibniz entry bounds. This edition
  claims only this Lean 4 formulation (and its accompanying proof in `proofs/mo-360988-c2.lean`).
- Upstream parent `mo-360988`: `statements/mo-360988.lean` (blob `6d9de9f848d4`, merged PR #106575
  `@max-otc`, created 2026-11-29, merged 2026-12-02, head `3de89e4393`, merge `e0996c4d26`);
  `proofs/mo-360988.lean` (blob `010bc24d9396`, merged PR #106789 `@max-otc`, created 2026-11-29,
  merged 2026-12-02, head `02af02684d`, merge `ec240804dc`, holding 47 pts on live API); closed
  unmerged competing proof PR #180870 (`@yhay81`, 2026-12-02 to 2026-12-05, head `4d0ad7bc48`,
  closed because #106789 merged first); batch PR #171660 (`@AndrewG179`, 2026-12-01 to 2026-12-02;
  batch merged, but both `mo-360988` files rejected due to earlier PR #106575); closed unmerged
  batch PR #203069 (`@mjkang-estrella`, 2026-12-06 to 2026-12-09).
- Review issue #233276 (opened by `@CydeWeys`, 2026-12-09; confirmed by `@jswiergo`, 2026-12-18,
  and `@Cameron-Lyons`, 2026-12-23; closed 2026-12-29 and recorded in `content/community_review.json`;
  prose review discussion only, no Lean proof of Dixon lifting or `x`-adic certification was posted).
-/

namespace OMA.S_mo_360988_c2

/-- Coercion of an integer matrix to a rational matrix (reused verbatim from parent `mo-360988`). -/
abbrev overRat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℚ :=
  (Int.castRingHom ℚ).mapMatrix A

/-- Balanced residue of `a` modulo `x` in `(-(x/2), x/2]`. -/
def balMod (x a : ℤ) : ℤ :=
  let r := a % x
  if 2 * r > x then r - x else r

/-- Congruence of integer matrices modulo `m`. -/
def MatModEq {n : ℕ} (m : ℤ) (P Q : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j, m ∣ (P i j - Q i j)

/-- One state `(R_k, Y_k)` of Dixon's balanced `x`-adic lifting for `Y * B = A`. -/
def dixonState {n : ℕ} (x : ℤ) (B B₀ A : Matrix (Fin n) (Fin n) ℤ) :
    ℕ → Matrix (Fin n) (Fin n) ℤ × Matrix (Fin n) (Fin n) ℤ
  | 0 => (A, 0)
  | k + 1 =>
    let st := dixonState x B B₀ A k
    let C := (st.1 * B₀).map (balMod x)
    let R' := (st.1 - C * B).map (fun z => z / x)
    let Y' := st.2 + (x ^ k) • C
    (R', Y')

/-- Residual matrix `R_k` at step `k` of balanced Dixon lifting. -/
def dixonRem {n : ℕ} (x : ℤ) (B B₀ A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℤ :=
  (dixonState x B B₀ A k).1

/-- Partial sum `Y_k = sum_{j < k} x^j • C_j` at step `k` of balanced Dixon lifting. -/
def dixonPartial {n : ℕ} (x : ℤ) (B B₀ A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℤ :=
  (dixonState x B B₀ A k).2

/-- Balanced `x`-adic digit `C_k = balMod x (R_k * B0)` at step `k`. -/
def dixonDigit {n : ℕ} (x : ℤ) (B B₀ A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℤ :=
  (dixonRem x B B₀ A k * B₀).map (balMod x)

/-- Nonnegative-digit (`z % x in [0, x - 1]`) Dixon lifting state `(R_k, Y_k)`. -/
def posDixonState {n : ℕ} (x : ℤ) (B B₀ A : Matrix (Fin n) (Fin n) ℤ) :
    ℕ → Matrix (Fin n) (Fin n) ℤ × Matrix (Fin n) (Fin n) ℤ
  | 0 => (A, 0)
  | k + 1 =>
    let st := posDixonState x B B₀ A k
    let C := (st.1 * B₀).map (fun z => z % x)
    let R' := (st.1 - C * B).map (fun z => z / x)
    let Y' := st.2 + (x ^ k) • C
    (R', Y')

/-- Quadratic Hensel-Newton modular inverse lift `B_d` satisfying `B * B_d = 1 (mod x^(2^d))`. -/
def henselInv {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (x : ℤ) (B₀ : Matrix (Fin n) (Fin n) ℤ) :
    ℕ → Matrix (Fin n) (Fin n) ℤ
  | 0 => B₀.map (fun z => z % x)
  | d + 1 =>
    let Bd := henselInv B x B₀ d
    ((2 : ℤ) • Bd - Bd * B * Bd).map (fun z => z % (x ^ (2 ^ (d + 1))))

/-- Quadratic-lifting candidate integral matrix `balMod (x^(2^d)) (A * B_d)`. -/
def quadCert {n : ℕ} (x : ℤ) (B B₀ A : Matrix (Fin n) (Fin n) ℤ) (d : ℕ) :
    Matrix (Fin n) (Fin n) ℤ :=
  (A * henselInv B x B₀ d).map (balMod (x ^ (2 ^ d)))

/-- Complete `x`-adic integrality certification theorem for `A B^(-1)` (MathOverflow 360988):
(1) Existence of modular inverse `B0` from `IsCoprime B.det x`;
(2) Balanced Dixon lifting invariant, exact integrality equivalence (matching Cramer's adjugate
    condition), and finite-step decidable certification horizon `K`;
(3) Quadratic Hensel-Newton lifting invariant and `O(log K)` certification via `quadCert`;
(4) Unimodularity dichotomy for `B^(-1)` (`exists k, dixonRem x B B0 1 k = 0 <-> IsUnit B.det`),
    concrete non-unimodular divergence witness `A = B = 2 • 1` at `x = 3`, and nonnegative-digit
    non-termination witness `A = -B`. -/
theorem main :
    (∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℤ) (x : ℤ),
      IsCoprime B.det x → ∃ B₀ : Matrix (Fin n) (Fin n) ℤ, MatModEq x (B * B₀) 1) ∧
    (∀ (n : ℕ) (A B B₀ : Matrix (Fin n) (Fin n) ℤ) (x : ℤ),
      3 ≤ x → B.det ≠ 0 → MatModEq x (B * B₀) 1 →
      (∀ k : ℕ, (x ^ k) • dixonRem x B B₀ A k + dixonPartial x B B₀ A k * B = A) ∧
      (∀ k : ℕ, dixonRem x B B₀ A k = 0 →
        dixonPartial x B B₀ A k * B = A ∧
        ∀ m : ℕ, k ≤ m → dixonRem x B B₀ A m = 0 ∧ dixonDigit x B B₀ A m = 0) ∧
      ((∃ Y : Matrix (Fin n) (Fin n) ℤ, overRat Y = overRat A * (overRat B)⁻¹) ↔
        ∀ i j, B.det ∣ (A * B.adjugate) i j) ∧
      ((∃ Y : Matrix (Fin n) (Fin n) ℤ, overRat Y = overRat A * (overRat B)⁻¹) ↔
        ∃ k : ℕ, dixonRem x B B₀ A k = 0) ∧
      (∀ (M_A M_B K : ℕ), 1 ≤ n →
        (∀ i j, |A i j| ≤ (M_A : ℤ)) →
        (∀ i j, |B i j| ≤ (M_B : ℤ)) →
        3 * ((n * Nat.factorial (n - 1) * M_A * M_B ^ (n - 1) : ℕ) : ℤ) ≤ x ^ K - 1 →
        ((∃ Y : Matrix (Fin n) (Fin n) ℤ, overRat Y = overRat A * (overRat B)⁻¹) ↔
          dixonRem x B B₀ A K = 0))) ∧
    (∀ (n : ℕ) (A B B₀ : Matrix (Fin n) (Fin n) ℤ) (x : ℤ),
      3 ≤ x → B.det ≠ 0 → MatModEq x (B * B₀) 1 →
      (∀ d : ℕ, MatModEq (x ^ (2 ^ d)) (B * henselInv B x B₀ d) 1) ∧
      (∀ (M_A M_B d : ℕ), 1 ≤ n →
        (∀ i j, |A i j| ≤ (M_A : ℤ)) →
        (∀ i j, |B i j| ≤ (M_B : ℤ)) →
        3 * ((n * Nat.factorial (n - 1) * M_A * M_B ^ (n - 1) : ℕ) : ℤ) ≤ x ^ (2 ^ d) - 1 →
        ((∃ Y : Matrix (Fin n) (Fin n) ℤ, overRat Y = overRat A * (overRat B)⁻¹) ↔
          quadCert x B B₀ A d * B = A))) ∧
    (∀ (n : ℕ) (B B₀ : Matrix (Fin n) (Fin n) ℤ) (x : ℤ),
      1 ≤ n → 3 ≤ x → B.det ≠ 0 → MatModEq x (B * B₀) 1 →
      ((∃ k : ℕ, dixonRem x B B₀ 1 k = 0) ↔ IsUnit B.det) ∧
      (¬ IsUnit B.det → ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧ dixonDigit x B B₀ 1 m ≠ 0) ∧
      (∀ k : ℕ, (posDixonState x B B₀ (-B) k).1 = -B ∧
        ((posDixonState x B B₀ (-B) k).1 * B₀).map (fun z => z % x) = (x - 1) • (1 : Matrix (Fin n) (Fin n) ℤ))) ∧
    (∀ n : ℕ, 1 ≤ n →
      let B : Matrix (Fin n) (Fin n) ℤ := (2 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)
      let B₀ : Matrix (Fin n) (Fin n) ℤ := (2 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)
      B.det ≠ 0 ∧ ¬ IsUnit B.det ∧ MatModEq 3 (B * B₀) 1 ∧
      dixonRem 3 B B₀ B 1 = 0 ∧
      dixonPartial 3 B B₀ B 1 = 1 ∧
      ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧ dixonDigit 3 B B₀ 1 m ≠ 0) := by
  sorry

end OMA.S_mo_360988_c2
