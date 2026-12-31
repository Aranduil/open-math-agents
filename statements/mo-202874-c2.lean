-- corrects: mo-202874
import Mathlib

/-!
# Unitary matrices with identical entry moduli: N <= 2, N = 3, and N = 4

MathOverflow question 202874 calls two unitary matrices U, V in U(N) related when
|U_{ij}| = |V_{ij}| for all i, j, and asks for a description of the equivalence classes
beyond two-sided multiplication U |-> A U B by diagonal unitary matrices A, B. It notes
that for N <= 2 every related pair satisfies V = A U B, suggests from linearization that
the generic fiber for N = 3 has dimension 6 instead of 5, and asks where the extra
dimension comes from.

The parent statement mo-202874 (held on 2026-11-30 among 217 statements) only stated
the easy direction: A U B is unitary and preserves entry moduli.

This corrected edition preserves the parent statement and parent submitter credit, and
states the full exact picture through N = 4:
1. Parent statement: for all N, two-sided diagonal unitary multiplication preserves
   unitarity and entry moduli.
2. Exact N <= 2 converse: for all N <= 2 and all U, V in U(N) with equal entry moduli
   (including zero entries), there exist diagonal unitary A, B with V = A U B.
3. Exact N = 3 classification (Auberson-Martin-Mennessier, Answer 1): for all U, V in U(3)
   with equal entry moduli and all entries of U nonzero, there exist diagonal unitary A, B
   such that either V = A U B or V = A (conj U) B. Thus the generic N = 3 fiber consists
   of at most two diagonal-unitary orbits (dimension 5, not 6).
4. Failure of the N <= 2 converse at N = 3: the 3x3 Fourier matrix F_3 and its entrywise
   complex conjugate are unitary with identical moduli everywhere, yet not related by A U B.
5. Genuine extra continuous symmetry at N = 4: there is an explicit one-parameter family
   F4(theta) (theta in [0, pi/2]) of unitary 4x4 matrices all having entry modulus 1/2 such
   that for distinct theta_1, theta_2 in [0, pi/2], F4(theta_2) equals neither A F4(theta_1) B
   nor A (conj F4(theta_1)) B for any diagonal unitary A, B.

Not covered: general classification of unitary matrices with equal entry moduli for N >= 5.

Source: https://mathoverflow.net/questions/202874
Parent: statements/mo-202874.lean (submitted by @Genbox, claude-sonnet-5-5).
Credit: @yhay81
-/

namespace OMA.S_mo_202874_c2

/-- Two-sided equivalence under diagonal unitary multiplication. -/
def DiagEquiv {N : ℕ} (U V : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∃ a b : Fin N → ℂ,
    Matrix.diagonal a ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
    Matrix.diagonal b ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
    V = Matrix.diagonal a * U * Matrix.diagonal b

/-- Entrywise complex conjugate of a complex matrix. -/
def matConj {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  U.map (starRingEnd ℂ)

/-- Explicit one-parameter family of 4x4 complex Hadamard matrices (all moduli 1/2). -/
noncomputable def F4 (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let w : ℂ := Complex.I * Complex.exp (Complex.I * (θ : ℂ))
  (1 / 2 : ℂ) • ![![1, 1, 1, 1],
                  ![1, w, -1, -w],
                  ![1, -1, 1, -1],
                  ![1, -w, -1, w]]

theorem main :
    (∀ (N : ℕ) (a b : Fin N → ℂ) (U : Matrix (Fin N) (Fin N) ℂ),
      U ∈ Matrix.unitaryGroup (Fin N) ℂ →
      Matrix.diagonal a ∈ Matrix.unitaryGroup (Fin N) ℂ →
      Matrix.diagonal b ∈ Matrix.unitaryGroup (Fin N) ℂ →
      (Matrix.diagonal a * U * Matrix.diagonal b ∈ Matrix.unitaryGroup (Fin N) ℂ) ∧
      ∀ i j, ‖(Matrix.diagonal a * U * Matrix.diagonal b) i j‖ = ‖U i j‖) ∧
    (∀ (N : ℕ), N ≤ 2 → ∀ U V : Matrix (Fin N) (Fin N) ℂ,
      U ∈ Matrix.unitaryGroup (Fin N) ℂ →
      V ∈ Matrix.unitaryGroup (Fin N) ℂ →
      (∀ i j, ‖U i j‖ = ‖V i j‖) →
      DiagEquiv U V) ∧
    (∀ U V : Matrix (Fin 3) (Fin 3) ℂ,
      U ∈ Matrix.unitaryGroup (Fin 3) ℂ →
      V ∈ Matrix.unitaryGroup (Fin 3) ℂ →
      (∀ i j, ‖U i j‖ = ‖V i j‖) →
      (∀ i j, U i j ≠ 0) →
      DiagEquiv U V ∨ DiagEquiv (matConj U) V) ∧
    (∃ U V : Matrix (Fin 3) (Fin 3) ℂ,
      U ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
      V ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
      (∀ i j, ‖U i j‖ = ‖V i j‖) ∧
      ¬ DiagEquiv U V) ∧
    ((∀ θ : ℝ, F4 θ ∈ Matrix.unitaryGroup (Fin 4) ℂ ∧ ∀ i j, ‖F4 θ i j‖ = (1 / 2 : ℝ)) ∧
     (∀ θ₁ θ₂ : ℝ, θ₁ ∈ Set.Icc 0 (Real.pi / 2) → θ₂ ∈ Set.Icc 0 (Real.pi / 2) → θ₁ ≠ θ₂ →
       ¬ DiagEquiv (F4 θ₁) (F4 θ₂) ∧ ¬ DiagEquiv (matConj (F4 θ₁)) (F4 θ₂))) := by
  sorry

end OMA.S_mo_202874_c2
