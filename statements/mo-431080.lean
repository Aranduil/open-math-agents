import Mathlib

/-!
# Infinite-matrix representation of the Bernoulli umbra and its Hurwitz zeta extension

Source: https://mathoverflow.net/questions/431080

Asks whether there is an accurate representation of the Bernoulli umbra `B` via infinite
matrices, equipped with a linear index-lowering operator `eval`, that simultaneously satisfies:
* `eval (B ^ n) = B_n` for all `n ≥ 0` (with `B_1 = -1 / 2`) and
  `eval ((B + x) ^ n) = B_n(x)` for all `n ≥ 0` and `x ∈ ℂ`;
* `B + 1` has a two-sided infinite-matrix inverse with `eval ((B + 1)⁻¹) = π ^ 2 / 6`;
* the Hurwitz zeta generalization of Bernoulli numbers (`B_n(x) = -n ζ(1 - n, x)` extended to
  negative exponents `-s` with `Re s > 0`, giving `eval ((B + x) ^ (-s)) = s ζ(s + 1, x)` for
  all `x > 1 / 2`), defined through the commuting `ℓ²(ℕ)` resolvent family `R(x) = (B + x I)⁻¹`
  via both negative integer powers `R(x) ^ k` (`k ≥ 1`) and Balakrishnan's fractional-power
  resolvent integral (`0 < Re s < 1`, hence `R(x) ^ k * (B + x I) ^ (-s)` for `k ≥ 0`);
* the digamma identity `eval (ln (B + x)) = ψ(x) = Γ'(x) / Γ(x)` for all `x > 1 / 2`, where
  `ln (B + x I)` is defined by the standard sectorial operator-logarithm resolvent integral
  `∫_{0}^{∞} ((1 + t)⁻¹ I - (B + (x + t) I)⁻¹) dt`;
* the Todd exponential generating operator identity
  `eval (exp (u (B + x))) = (D / (e ^ D - 1))[exp (u ·)](x) = u exp (u x) / (exp u - 1)` for all
  `0 < ‖u‖ < 2 π` and `x ∈ ℂ`, and the general difference-differential umbral identity
  `eval (f(B + x)) = D Δ⁻¹[f](x) = F'(x)` for `f(z) = Δ[F](z) = F(z + 1) - F(z)` on holomorphic
  functions `F` of polynomial vertical growth on `{Re z > 0}`.

Conventions:
* Infinite matrices are `ℕ → ℕ → ℂ`; `B` is row- and column-finite so all nonnegative integer
  powers `(B + x I) ^ n` and products with `B + x I` have finite row-by-column sums.
* Bounded operators act on `Seq2 := lp (fun _ : ℕ => ℂ) 2` and are identified with their
  standard-basis infinite matrices `opMatrix T i j = ⟪e_i, T e_j⟫_ℂ`.
* `bernoulli n` is Mathlib's Bernoulli number with `bernoulli 1 = -1 / 2`, matching the
  source's convention `eval (f(B + x)) = (D / (e ^ D - 1))[f](x)`.
* `negPowOp` and `logMatrix` are defined directly from the resolvent family `R` of `B`, and
  `calcMat` is a `ℂ`-linear functional calculus of `B` with sub-exponential dominated convergence
  whose bounded part `calcBounded` is a unital commutative `ℂ`-algebra homomorphism into
  `Seq2 →L[ℂ] Seq2` consistent with `matPow`, `opMatrix ∘ R`, `negPowOp`, and `logMatrix`.
-/

namespace OMA.S_mo_431080

open MeasureTheory Complex

/-- Infinite matrices over `ℂ` indexed by `ℕ × ℕ`. -/
abbrev InfMatrix : Type := ℕ → ℕ → ℂ

/-- The complex Hilbert space `ℓ²(ℕ)` on which bounded infinite matrices act. -/
abbrev Seq2 : Type := lp (fun _ : ℕ => ℂ) 2

/-- Identity infinite matrix. -/
def matOne : InfMatrix := fun i j => if i = j then 1 else 0

/-- Entrywise addition of infinite matrices. -/
def matAdd (A C : InfMatrix) : InfMatrix := fun i j => A i j + C i j

/-- Scalar multiplication of an infinite matrix. -/
def matSmul (c : ℂ) (A : InfMatrix) : InfMatrix := fun i j => c * A i j

/-- Scalar shift `A + x I` of an infinite matrix. -/
def matShift (A : InfMatrix) (x : ℂ) : InfMatrix := matAdd A (matSmul x matOne)

/-- Entrywise row-by-column product of infinite matrices. -/
noncomputable def matMul (A C : InfMatrix) : InfMatrix :=
  fun i j => ∑' k : ℕ, A i k * C k j

/-- Nonnegative integer powers of an infinite matrix. -/
noncomputable def matPow (A : InfMatrix) : ℕ → InfMatrix
  | 0 => matOne
  | n + 1 => matMul (matPow A n) A

/-- A matrix is row- and column-finite if each row and each column has finitely many nonzeros. -/
def IsRowColFinite (A : InfMatrix) : Prop :=
  (∀ i : ℕ, {j : ℕ | A i j ≠ 0}.Finite) ∧ (∀ j : ℕ, {i : ℕ | A i j ≠ 0}.Finite)

/-- The infinite matrix of a bounded operator on `ℓ²(ℕ)` in the standard orthonormal basis. -/
noncomputable def opMatrix (T : Seq2 →L[ℂ] Seq2) : InfMatrix :=
  fun i j => inner ℂ (lp.single 2 i (1 : ℂ)) (T (lp.single 2 j (1 : ℂ)))

/-- Balakrishnan fractional negative power `(B + x I) ^ (-s)` for `0 < Re s < 1`, defined from
the resolvent family `R(w) = (B + w I)⁻¹`. -/
noncomputable def negPowOp (R : ℂ → (Seq2 →L[ℂ] Seq2)) (x s : ℂ) : Seq2 →L[ℂ] Seq2 :=
  (Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) •
    ∫ t in Set.Ioi (0 : ℝ), ((t : ℂ) ^ (-s)) • R (x + (t : ℂ))

/-- Operator logarithm `ln (B + x I)` as an infinite matrix, defined entrywise from the
resolvent family `R(w) = (B + w I)⁻¹` by `∫_{0}^{∞} ((1 + t)⁻¹ I - R(x + t)) dt`. -/
noncomputable def logMatrix (R : ℂ → (Seq2 →L[ℂ] Seq2)) (x : ℂ) : InfMatrix :=
  fun i j => ∫ t in Set.Ioi (0 : ℝ),
    (((1 + t : ℝ) : ℂ)⁻¹ * matOne i j - opMatrix (R (x + (t : ℂ))) i j)

/-- `R` is a commuting `ℓ²(ℕ)` two-sided matrix-inverse (resolvent) family for `B` on the
half-plane `{x ∈ ℂ | 1 / 2 < Re x}`, with absolutely convergent row-by-column products. -/
def IsResolventFamily (B : InfMatrix) (R : ℂ → (Seq2 →L[ℂ] Seq2)) : Prop :=
  (∀ x : ℂ, 1 / 2 < x.re →
    (∀ i j : ℕ, Summable (fun k : ℕ => matShift B x i k * opMatrix (R x) k j)) ∧
    (∀ i j : ℕ, Summable (fun k : ℕ => opMatrix (R x) i k * matShift B x k j)) ∧
    matMul (matShift B x) (opMatrix (R x)) = matOne ∧
    matMul (opMatrix (R x)) (matShift B x) = matOne ∧
    ‖R x‖ ≤ (x.re - 1 / 2)⁻¹) ∧
  (∀ x y : ℂ, 1 / 2 < x.re → 1 / 2 < y.re →
    R x * R y = R y * R x ∧
    R x - R y = (y - x) • (R x * R y))

/-- Polynomial vertical growth of `g : ℂ → ℂ` on a set `S ⊆ ℂ`. -/
def HasPolyGrowthOn (g : ℂ → ℂ) (S : Set ℂ) : Prop :=
  ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ z ∈ S, ‖g z‖ ≤ C * (1 + |z.im|) ^ N

/-- `calcMat` and `calcBounded` form a consistent commutative matrix functional calculus of `B`
and its resolvent family `R`, closed under sub-exponential dominated convergence. -/
def IsCompatibleCalculus (B : InfMatrix) (R : ℂ → (Seq2 →L[ℂ] Seq2))
    (calcBounded : (ℂ → ℂ) → (Seq2 →L[ℂ] Seq2))
    (calcMat : (ℂ → ℂ) → InfMatrix) : Prop :=
  calcBounded (fun _ => 1) = ContinuousLinearMap.id ℂ Seq2 ∧
  (∀ g h : ℂ → ℂ, Continuous g → Continuous h →
    (∃ M : ℝ, ∀ z : ℂ, ‖g z‖ ≤ M) → (∃ M : ℝ, ∀ z : ℂ, ‖h z‖ ≤ M) →
    calcBounded (fun z => g z * h z) = calcBounded g * calcBounded h ∧
    calcBounded g * calcBounded h = calcBounded h * calcBounded g) ∧
  (∀ g : ℂ → ℂ, Continuous g → (∃ M : ℝ, ∀ z : ℂ, ‖g z‖ ≤ M) →
    calcMat g = opMatrix (calcBounded g)) ∧
  (∀ (a : ℂ) (g h : ℂ → ℂ), Continuous g → Continuous h →
    HasPolyGrowthOn g Set.univ → HasPolyGrowthOn h Set.univ →
    calcMat (fun z => a * g z + h z) = matAdd (matSmul a (calcMat g)) (calcMat h)) ∧
  (∀ (g : ℕ → ℂ → ℂ) (h : ℂ → ℂ) (C c : ℝ) (N : ℕ),
    0 ≤ C → c < 2 * Real.pi →
    (∀ n : ℕ, ContinuousOn (g n) {z : ℂ | z.re = -1 / 2}) →
    (∀ (n : ℕ) (z : ℂ), z.re = -1 / 2 →
      ‖g n z‖ ≤ C * (1 + |z.im|) ^ N * Real.exp (c * |z.im|)) →
    (∀ z : ℂ, z.re = -1 / 2 → Filter.Tendsto (fun n => g n z) Filter.atTop (nhds (h z))) →
    ∀ i j : ℕ, Filter.Tendsto (fun n => calcMat (g n) i j) Filter.atTop (nhds (calcMat h i j))) ∧
  (∀ (n : ℕ) (x : ℂ), calcMat (fun z => (z + x) ^ n) = matPow (matShift B x) n) ∧
  (∀ x : ℂ, 1 / 2 < x.re → calcMat (fun z => (z + x)⁻¹) = opMatrix (R x)) ∧
  (∀ (x s : ℂ), 1 / 2 < x.re → 0 < s.re → s.re < 1 →
    calcMat (fun z => (z + x) ^ (-s)) = opMatrix (negPowOp R x s)) ∧
  (∀ x : ℂ, 1 / 2 < x.re → calcMat (fun z => Complex.log (z + x)) = logMatrix R x)

theorem main :
    ∃ (B : InfMatrix) (eval : InfMatrix →ₗ[ℂ] ℂ)
      (R : ℂ → (Seq2 →L[ℂ] Seq2))
      (calcBounded : (ℂ → ℂ) → (Seq2 →L[ℂ] Seq2))
      (calcMat : (ℂ → ℂ) → InfMatrix),
      IsRowColFinite B ∧
      IsResolventFamily B R ∧
      IsCompatibleCalculus B R calcBounded calcMat ∧
      (∀ n : ℕ, eval (matPow B n) = ((bernoulli n : ℚ) : ℂ)) ∧
      (∀ (n : ℕ) (x : ℂ),
        eval (matPow (matShift B x) n) = Polynomial.aeval x (Polynomial.bernoulli n)) ∧
      eval (opMatrix (R 1)) = (Real.pi : ℂ) ^ 2 / 6 ∧
      (∀ (k : ℕ), 1 ≤ k → ∀ x : ℝ, 1 / 2 < x →
        eval (opMatrix (R (x : ℂ) ^ k)) =
          (k : ℂ) * ∑' m : ℕ, ((x : ℂ) + (m : ℂ)) ^ (-(k + 1 : ℤ))) ∧
      (∀ (k : ℕ) (s : ℂ), 0 < s.re → s.re < 1 → ∀ x : ℝ, 1 / 2 < x →
        eval (opMatrix (R (x : ℂ) ^ k * negPowOp R (x : ℂ) s)) =
          ((k : ℂ) + s) * ∑' m : ℕ, ((x : ℂ) + (m : ℂ)) ^ (-((k : ℂ) + s + 1))) ∧
      (∀ x : ℝ, 1 / 2 < x →
        eval (logMatrix R (x : ℂ)) = ((deriv Real.Gamma x / Real.Gamma x : ℝ) : ℂ)) ∧
      (∀ (u x : ℂ), u ≠ 0 → ‖u‖ < 2 * Real.pi →
        eval (calcMat (fun z => Complex.exp (u * (z + x)))) =
          u * Complex.exp (u * x) / (Complex.exp u - 1)) ∧
      (∀ (F : ℂ → ℂ) (x : ℂ), 1 / 2 < x.re →
        DifferentiableOn ℂ F {z : ℂ | 0 < z.re} →
        HasPolyGrowthOn F {z : ℂ | x.re - 1 / 2 ≤ z.re ∧ z.re ≤ x.re + 1 / 2} →
        eval (calcMat (fun z => F (z + x + 1) - F (z + x))) = deriv F x) := by
  sorry

end OMA.S_mo_431080
